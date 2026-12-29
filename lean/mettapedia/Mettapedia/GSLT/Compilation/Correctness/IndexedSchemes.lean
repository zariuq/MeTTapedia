module

public import Mettapedia.GSLT.Compilation.Correctness.IndexedSourceAdmission
public import Mettapedia.GSLT.Compilation.Correctness.SortEvidence
public import Mettapedia.GSLT.Compilation.Correctness.FormationLaws
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricScopes

/-!
# Sort schemes in an indexed signature

A sort parameter supplies an initial argument to the operation. Later
fields refer to that argument by name. Indexed declarations keep their
full telescopes, including all dependencies between constructor fields
and the result. The indexed elaborator checks the whole application.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndexedSchemes

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.LanguageDef
open Parametric
open ModuleSource
open InductiveSyntax (Term Family)
open LbnfDecode (Decode)
open ParametricDeclarations (Written IndexedSection)
open ContextualOperationDeclarations (Operation Argument)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern TypeExpr RewriteRule Premise)

abbrev Source := ParametricDeclarations.IndexedSource

def readSection (b : Atom) : Decode IndexedSection := do
  match ← LbnfDecode.node b with
  | ("BInductives",[xs]) => return .inl (← (← LbnfDecode.list xs).mapM LbnfDecode.inductiveFamily)
  | _ => return .inr (← ParametricScopes.sectionOf b)

def grammar (raw : ParametricAssembly.Source Atom) : Decode Source := do
  let (_,p) ← ParametricAssembly.applications raw.spine
  let rows ← (raw.restrict p).blocks.mapM fun (owner,bs) => do
    return (owner,← bs.mapM readSection)
  return ⟨raw.spine,rows⟩

def hasInductives (s : ParametricAssembly.Source Atom) : Bool :=
  s.blocks.any fun (_,bs) => bs.any fun b =>
    match LbnfDecode.node b with
    | .ok ("BInductives",_) => true
    | _ => false

variable {V : Type}

/-- The domain of a sort parameter is the universe. A family with
two parameters has two distinct argument positions. -/
def formal (x : String) : Argument := ⟨x,[],.name "Type"⟩

def sortOperation (f : ParametricDecode.Family) : Operation :=
  ⟨f.head.name,f.names.map formal,.name "Type"⟩

/-- In the declaration telescope the head of a sort family is a
family entry. Its term constructors are supplied by their own rows.
In particular a constructor can have the spelling of its result sort. -/
def familyHeader (f : ParametricDecode.Family) : Family :=
  ⟨f.head.name,f.names.map (fun x => ⟨x,.name "Type"⟩),[],.name "Type",[]⟩

theorem header_signature (f : ParametricDecode.Family) :
    DependentSignatures.declarations (familyHeader f) = [(sortOperation f).declaration] := by
  simp [DependentSignatures.declarations,familyHeader,sortOperation,
    ContextualOperationDeclarations.Operation.declaration,Function.comp_def,formal,
    ContextualOperationDeclarations.Argument.binder,ContextualOperationDeclarations.abstractSort]

mutual
def sortTerm (name : V → String) : SortExpr V → Term
  | .param x => .name (name x)
  | .con c xs => (sortTerms name xs).foldl Term.app (.name c)
  | .arrow (.multiBinder a) b => JudgmentTelescopes.blockType (sortTerm name a) (sortTerm name b)
  | .arrow a b => .arrow (sortTerm name a) (sortTerm name b)
  | .multiBinder a => .app (.name "Multi") (sortTerm name a)
  | .collection k a => .app (.name (JudgmentTelescopes.collTypeName k)) (sortTerm name a)
termination_by structural t => t

def sortTerms (name : V → String) : List (SortExpr V) → List Term
  | [] => []
  | x :: xs => sortTerm name x :: sortTerms name xs
termination_by structural xs => xs
end

def argument (name : V → String) (f : Parametric.Field (SortExpr V)) : Argument :=
  { name := f.name
    locals := f.binders.reverse.map fun (x,t) => InductiveSyntax.Binder.mk (x.getD "") (sortTerm name t)
    result := sortTerm name f.body }

/-- Print the sort and term namespaces in one telescope without
capturing either. Later sort parameters see every earlier choice. -/
def reserve (taken : List String) : List String → List (String × String)
  | [] => []
  | x :: xs =>
    let y := FormationLaws.fresh taken x
    (x,y) :: reserve (y :: taken) xs

theorem reserve_spec (taken names : List String) :
    (reserve taken names).map Prod.fst = names ∧
    ((reserve taken names).map Prod.snd).Nodup ∧
    ∀ x ∈ (reserve taken names).map Prod.snd, x ∉ taken := by
  induction names generalizing taken with
  | nil => simp [reserve]
  | cons x xs ih =>
    let y := FormationLaws.fresh taken x
    obtain ⟨positions,distinct,apart⟩ := ih (y :: taken)
    simp only [reserve,List.map_cons,List.nodup_cons]
    refine ⟨congrArg (List.cons x) positions,⟨fun h => apart y h List.mem_cons_self,distinct⟩,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | mem
    · exact (FormationLaws.fresh_spec taken x).2
    · exact fun present => apart z mem (List.mem_cons_of_mem _ present)

abbrev Names := List (String × String)

def binding (ρ : Names) (x : String) := (ρ.lookup x).getD x

theorem binding_at {names : List String} (ok : names.Nodup) (taken : List String)
    {x y : String} (present : (x,y) ∈ reserve taken names) :
    binding (reserve taken names) x = y := by
  induction names generalizing taken with
  | nil => contradiction
  | cons z zs ih =>
    rw [reserve] at present ⊢
    rcases List.mem_cons.mp present with eq | mem
    · cases eq; simp [binding]
    · have diff : x ≠ z := by
        intro same
        have h := List.mem_map_of_mem (f := Prod.fst) mem
        rw [(reserve_spec ..).1] at h
        exact (List.nodup_cons.mp ok).1 (same ▸ h)
      simpa [binding,List.lookup_cons,beq_eq_false_iff_ne.mpr diff] using
        ih (List.nodup_cons.mp ok).2 _ mem

def slots (s : Written Constructor) :=
  reserve (s.body.fields.map Parametric.Field.name) s.names

def operation (s : Written Constructor) : Operation :=
  let ρ := slots s
  let name := fun x : Parameter s.names => binding ρ x.val
  { name := s.body.label
    arguments := ρ.map (formal ∘ Prod.snd) ++ s.body.fields.map (argument name)
    result := sortTerm name s.body.result }

theorem telescope (s : Written Constructor) :
    (operation s).arguments.map Argument.name =
      (slots s).map Prod.snd ++ s.body.fields.map Parametric.Field.name ∧
    (operation s).declaration.result = sortTerm (fun x => binding (slots s) x.val) s.body.result := by
  simp [operation,argument,formal,Function.comp_def,Operation.declaration]

theorem local_fields (s : Written Constructor) (j : Nat) :
    (operation s).arguments[s.names.length+j]? =
      s.body.fields[j]?.map (argument (fun x => binding (slots s) x.val)) := by
  have count : (slots s).length = s.names.length := by
    simpa [slots] using congrArg List.length
      (reserve_spec (s.body.fields.map Parametric.Field.name) s.names).1
  simp [operation,List.getElem?_append_right,count]

/-- Sort parameters inhabit a separate scope from term variables.
An explicit field of type X sees the earlier sort formal X. -/
def annotation (name : V → String) : SortExpr V → Decode TypeExpr
  | .param x => return .base (name x)
  | .con c [] => return .base c
  | .con c (_ :: _) => throw s!"applied sort {c} needs a dependent rule context"
  | .arrow a b => return .arrow (← annotation name a) (← annotation name b)
  | .multiBinder a => return .multiBinder (← annotation name a)
  | .collection k a => return .collection k (← annotation name a)

mutual
def actual : SortExpr String → Pattern
  | .param x => .fvar x
  | .con c xs => .apply c (actuals xs)
  | .arrow a b => .apply "Arrow" [actual a,actual b]
  | .multiBinder a => .apply "Multi" [actual a]
  | .collection k a => .apply (JudgmentTelescopes.collTypeName k) [actual a]
termination_by structural t => t
def actuals : List (SortExpr String) → List Pattern
  | [] => []
  | t :: ts => actual t :: actuals ts
termination_by structural ts => ts
end

abbrev Supply := StateT SortEvidence.Groups (Except String)

/-- The sort solver records uses in preorder, including nested uses
of the same operation. Consume each vector exactly once. -/
def parameters (poly : List String) (x : String) : Supply (List Pattern) := do
  if x ∉ poly then return []
  let (f,ts) :: tail ← get | throw s!"missing instantiation of {x}"
  unless x == f do throw s!"expected an instantiation of {x}, got {f}"
  set tail
  return actuals ts

mutual
def explicit (poly : List String) : Pattern → Supply Pattern
  | .apply op args => do
    let ps ← parameters poly op
    return .apply op (ps ++ (← explicitList poly args))
  | .fvar x => do
    let ps ← parameters poly x
    return if ps.isEmpty then .fvar x else .apply x ps
  | .bvar i => return .bvar i
  | .lambda x b => return .lambda x (← explicit poly b)
  | .multiLambda n xs b => return .multiLambda n xs (← explicit poly b)
  | .subst b x => return .subst (← explicit poly b) (← explicit poly x)
  | .collection k xs rest => return .collection k (← explicitList poly xs) rest
termination_by structural t => t
def explicitList (poly : List String) : List Pattern → Supply (List Pattern)
  | [] => return []
  | x :: xs => return (← explicit poly x) :: (← explicitList poly xs)
termination_by structural xs => xs
end

def premise (poly : List String) : ParametricDecode.Hypothesis V → Supply Premise
  | .proving (.holds .step) [] none x y => return .congruence (← explicit poly x) (← explicit poly y)
  | _ => throw "expected a step premise in an indexed clause"

def row (poly : List String) (ρ : Names) (r : Written ParametricDecode.Rule) : Supply RewriteRule := do
  let ctx ← r.body.context.mapM fun (x,t) => do
    let .ok ty := annotation (fun x => binding ρ x.val) t | throw s!"dependent domain required at {x}"
    return (x,ty)
  let ps ← r.body.hypotheses.mapM (premise poly)
  let (l,t) ← match r.body.goal with
    | .rewriting l t | .equation l t => pure (l,t)
    | _ => throw "expected an indexed computation"
  let lhs ← explicit poly l
  let rhs ← explicit poly t
  return ⟨r.body.label,ρ.map (fun p => (p.2,TypeExpr.base "Type")) ++ ctx,ps,lhs,rhs,r.body.bindings⟩

/-- A constructor with an ordinary result can supply a domain for
implicit sort inference. No operation with a dependent result is
assigned a constant result in this view. The complete telescope is
always installed in the dependent program. -/
def simple (op : Operation) : Option (Written Constructor) := do
  let .name result := op.result | none
  let fields ← op.arguments.mapM fun arg => do
    guard arg.locals.isEmpty
    let .name t := arg.result | none
    guard (!op.arguments.any (·.name == t))
    return Parametric.Field.mk arg.name [] (SortExpr.con t [])
  guard (!op.arguments.any (·.name == result))
  return ⟨[],.nil,⟨op.name,fields,.con result [],[]⟩⟩

def projection : IndexedSection → List ParametricDeclarations.Section
  | .inr b => [b]
  | .inl fs =>
    let families := fs.map fun f => ParametricDecode.Family.mk (.plain f.name) []
    let ops := (DependentFormation.interfaces fs).filterMap simple
    [.types families,.exports [DependentFormation.universeSort],.terms ops]

def schemes (s : Source) : ParametricDeclarations.Source :=
  ⟨s.spine,s.blocks.map fun (name,bs) => (name,bs.flatMap projection)⟩

def signature (s : Source) (deps : List (String × ParametricAssembly.Dependency)) :
    Decode ParametricDecode.Context := do
  let e ← ParametricDeclarations.assemble (schemes s)
  let result ← ParametricDeclarations.read (ParametricAssembly.sources deps) e
  return result.declarations

def instantiate (c : ParametricDecode.Context) (r : Written ParametricDecode.Rule) :
    Decode RewriteRule := do
  let poly := c.signature.constructors.filterMap fun op =>
    if op.names.isEmpty then none else some op.body.label
  let uses := (ParametricReplacements.operands r.body).flatMap Pattern.constructorRefs
  let needs := !r.body.instances.isEmpty || uses.any fun p => poly.contains p.1
  let supply ← if needs then do
    let scheme ← ParametricDeclarations.check (ParametricDecode.heads c.families)
      ParametricDeclarations.rule r
    pure (SortEvidence.polymorphic (← SortEvidence.ruleGroups c.signature scheme))
  else pure []
  let ρ := reserve (r.body.context.map Prod.fst) r.names
  let renamed := supply.map fun (name,ts) =>
    (name,ts.map fun t => t.subst fun x => .param (binding ρ x))
  let (out,remaining) ← (row poly ρ r).run renamed
  unless remaining.isEmpty do throw s!"unconsumed sort arguments at {r.body.label}"
  return out

/-- The blocks of one section. The order of the operators concerns the notation only and is left out. -/
def lower (c : ParametricDecode.Context) : IndexedSection → Decode (List Block)
  | .inl fs => return [.inductives fs]
  | .inr (.types fs) =>
    return [.types (fs.map (·.head)),.operations (fs.map sortOperation)]
  | .inr (.terms cs [] [] _) => return [.operations (cs.map operation)]
  | .inr (.terms _ _ (_::_) _) => throw "an indexed token needs a carrier interpretation"
  | .inr (.terms _ (_::_) _ _) => throw "a literal operation requires collection formation"
  | .inr (.rewrites rs) => return [.rewrites (← rs.mapM (instantiate c))]
  | .inr (.equations rs) => do
    let rows ← rs.mapM (instantiate c)
    return [.equations (rows.map fun r => ⟨r.name,r.typeContext,r.premises,r.left,r.right,r.bindings⟩)]
  | .inr (.exports rows) => return [.exports rows]
  | .inr (.replacements rows) => return [.replacements rows]
  | .inr (.judgments _) | .inr (.inferences _) => throw "a judgment requires its inference telescope"

theorem indexed (c : ParametricDecode.Context) (fs : List Family) (valid : DependentFormation.ScopedBlock fs) :
    ∃ bs, lower c (.inl fs) = .ok bs ∧
      bs.flatMap (DependentFormation.projection .grammar) =
        DependentFormation.Exposure.sorts .grammar fs ++
          [.operations (DependentFormation.interfaces fs)] := by
  refine ⟨[.inductives fs],rfl,?_⟩
  simp [(DependentFormation.projection_iff .grammar fs).mpr valid]

/-- Retain the application spine. The caller supplies the same
imports, actual arguments, joins and sharing as in the original file. -/
def materialize (s : Source) (c : ParametricDecode.Context) : Decode ModuleData := do
  let theories ← s.spine.theories.mapM fun t => do
    let some bs := s.blocks.lookup t.name | return t
    let rows := (← bs.mapM (lower c)).flatten
    let base := match t.body with
      | .extend none [] => none
      | b => some b
    return {t with body := .extend base rows}
  return {s.spine with theories}

theorem selection {s : Source} {c : ParametricDecode.Context} {m : ModuleData}
    (built : materialize s c = .ok m) : m.entry = s.spine.entry ∧ m.imports = s.spine.imports := by
  unfold materialize at built
  obtain ⟨_,_,done⟩ := Except.bind_eq_ok built
  cases done
  exact ⟨rfl,rfl⟩

structure Program (s : Source) (deps : List (String × ParametricAssembly.Dependency))
    (lib : IndexedSource.Library) where
  context : ParametricDecode.Context
  resolved : signature s deps = .ok context
  source : ModuleData
  lowered : materialize s context = .ok source
  program : IndexedSource.Program
  issued : IndexedSource.prepare lib source none .staticInclusion {} = .ok program

def compile (s : Source) (deps : List (String × ParametricAssembly.Dependency))
    (lib : IndexedSource.Library) : Decode (Program s deps lib) :=
  match step : signature s deps with
  | .error msg => .error msg
  | .ok c =>
    match forms : materialize s c with
    | .error msg => .error msg
    | .ok m =>
      match checked : IndexedSource.prepare lib m none .staticInclusion {} with
      | .error msg => .error msg
      | .ok p => .ok ⟨c,step,m,forms,p,checked⟩

theorem Program.authored {s : Source} {deps lib} (p : Program s deps lib) :
    ∃ path args, s.spine.entry = some (path,args) ∧
      applyTheory (DependentFormation.imports .grammar lib)
        (DependentFormation.asModule .grammar p.source) path
        (DependentFormation.asExpressions .grammar args) .staticInclusion =
        .ok (p.program.entry.owner,p.program.entry.value) := by
  have chosen := (IndexedSource.prepared p.issued).1
  change DependentFormation.select lib p.source .staticInclusion .grammar = _ at chosen
  obtain ⟨path,args,e,h⟩ := DependentFormation.select_iff.mp chosen
  exact ⟨path,args,(selection p.lowered).1.symm.trans e,h⟩

end Mettapedia.GSLT.Compilation.Correctness.IndexedSchemes
