module

public import Mettapedia.GSLT.Compilation.Correctness.ModuleDeclarations
public import Mettapedia.GSLT.Compilation.Correctness.ResolvedEquationUseFormation
public import Mettapedia.GSLT.Compilation.Correctness.BinderDeclarations
public import Mettapedia.Data.Except.BindOk

/-!
# Equations at a declared formation judgment

Resolve each equation at its original source ordinal. A base sort can
designate an ordinary judgment whose first two places are endpoints and
whose remaining places are the indices of formation. Such a law becomes
an inference with two additional premises. Both premises use exactly
the indices of the conclusion. Unmarked sorts retain structural laws.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FormationLaws

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open ModuleGrammar.Proofs (Assembly)
open AuthoredCompilation (Family)
open LbnfDecode (Decode)
open Judgments (Declaration Inference Call Blocks)

structure Header where
  carrier : String
  declaration : Declaration
  deriving DecidableEq, Repr

namespace Header

variable (h : Header)

def fields := h.declaration.inputs ++ h.declaration.outputs

def indices := h.fields.drop 2

def valid : Bool :=
  h.declaration.observation == .ordinary &&
    h.fields.take 2 == [.base h.carrier,.base h.carrier] && !h.indices.isEmpty

theorem valid_iff :
    h.valid ↔ h.declaration.observation = .ordinary ∧
      h.fields = .base h.carrier :: .base h.carrier :: h.indices ∧ h.indices ≠ [] := by
  simp only [valid,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',List.isEmpty_eq_false_iff]
  constructor
  · rintro ⟨⟨ordinary,eq⟩,more⟩
    exact ⟨ordinary,by simpa only [eq,List.cons_append,List.nil_append,indices] using
      (List.take_append_drop 2 h.fields).symm,more⟩
  · rintro ⟨ordinary,fields,more⟩
    exact ⟨⟨ordinary,by rw [fields]; rfl⟩,more⟩

end Header

def declarations (s : Assembly) := s.family.contents.flatMap Blocks.declarations
def annotations (s : Assembly) := s.family.contents.flatMap Blocks.formation

def header (ds : List Declaration) (pair : String × String) : Decode Header := do
  let [d] := ds.filter (·.name == pair.2)
    | throw s!"expected a unique formation judgment {pair.2}"
  let h := Header.mk pair.1 d
  unless h.valid do throw s!"{pair.2} needs two {pair.1} endpoints and at least one index"
  return h

def headers (s : Assembly) : Decode (List Header) := do
  unless (annotations s |>.map Prod.fst).Nodup do throw "duplicate formation for a sort"
  (annotations s).mapM (header (declarations s))

def select (hs : List Header) : TypeExpr → Option Header
  | .base name => hs.find? (·.carrier == name)
  | _ => none

/-- Try index0, index1 and so on. If a name is taken, each successive
candidate has one extra underscore. -/
def fresh (taken : List String) (name : String) : String :=
  if _used : name ∈ taken then fresh (taken.erase name) (name ++ "_") else name
termination_by taken.length
decreasing_by
  have p := List.length_pos_of_mem _used
  rw [List.length_erase_of_mem _used]
  omega

theorem fresh_spec (taken : List String) (name : String) :
    name.length ≤ (fresh taken name).length ∧ fresh taken name ∉ taken := by
  induction taken, name using fresh.induct with
  | case1 taken name used ih =>
    rw [fresh,dite_eq_left used]
    have grow : name.length < (fresh (taken.erase name) (name ++ "_")).length := by
      have longer : name.length < (name ++ "_").length := by simp [show "_".length = 1 from rfl]
      exact longer.trans_le ih.1
    refine ⟨grow.le,fun h => ih.2 ?_⟩
    have ne : fresh (taken.erase name) (name ++ "_") ≠ name :=
      fun same => (Nat.ne_of_lt grow) (congrArg String.length same.symm)
    exact (List.mem_erase_of_ne ne).mpr h
  | case2 taken name unused =>
    rw [fresh,dite_eq_right unused]
    exact ⟨le_rfl,unused⟩

def formals (taken : List String) (i : Nat) : List TypeExpr → List (String × TypeExpr)
  | [] => []
  | a :: as =>
    let key := fresh taken s!"index{i}"
    (key,a) :: formals (key :: taken) (i+1) as

theorem formal_sorts (taken : List String) (i : Nat) (ts : List TypeExpr) :
    (formals taken i ts).map Prod.snd = ts := by
  induction ts generalizing taken i with
  | nil => rfl
  | cons _ _ ih => simp only [formals,List.map_cons,ih]

theorem formal_fresh (taken : List String) (i : Nat) (ts : List TypeExpr) (ok : taken.Nodup) :
    (taken ++ (formals taken i ts).map Prod.fst).Nodup := by
  induction ts generalizing taken i with
  | nil => simpa [formals] using ok
  | cons a ts ih =>
    let key := fresh taken s!"index{i}"
    have h := ih (key :: taken) (i+1) (List.nodup_cons.mpr ⟨(fresh_spec ..).2,ok⟩)
    exact (List.perm_middle.nodup_iff).mpr h

structure Record where
  position : Nat
  carrier : String
  declaration : Declaration
  indices : List (String × TypeExpr)
  rule : RewriteRule
  guards : List Judgments.Premise
  deriving DecidableEq, Repr

namespace Record

variable (r : Record)

def arguments := r.indices.map fun p => Pattern.fvar p.1

def call (x y : Pattern) : Call := ⟨r.declaration.name,x :: y :: r.arguments⟩

def inference : Inference :=
  ⟨r.rule.name,r.rule.typeContext ++ r.indices,
    r.guards ++ [.call (r.call r.rule.left r.rule.left),.call (r.call r.rule.right r.rule.right)],
    r.call r.rule.left r.rule.right⟩

end Record

def guardAt : Premise → TypedOccurrences.Demand → Decode Judgments.Premise
  | .congruence x y,.call [] a b => .ok (.proving (.holds .step) a b x y)
  | .relationQuery j args,.relation ts =>
    if ts.length = args.length then .ok (.call ⟨j,args⟩) else .error s!"wrong guard arity at {j}"
  | _,_ => .error "a scoped or nonrelational guard needs an authored inference"

def guards : List Premise → List TypedOccurrences.Demand → Decode (List Judgments.Premise)
  | [],[] => .ok []
  | p :: ps,d :: ds => return (← guardAt p d) :: (← guards ps ds)
  | _,_ => .error "an equation guard lost its typed position"

variable (s : Assembly) (a : Family) (v : a.LawVisit)

def demands :=
  if (EquationFormation.tests (v.compiled.atSide .forward)).isSome then
    (v.direction .forward).demands else (v.direction .reverse).demands

/-- The selected occurrence telescope supplies the explicit arguments.
Restore the written order before rebuilding binder applications. -/
def explicit : Decode DeclaredApplications.Prepared := do
  let spec ← BinderArguments.equation v.formation
  let forward := match v.first with
    | .forward => spec
    | .reverse => ScopedEquationExecution.exchangeBindings spec
  let rule := ScopedEquationExecution.orientedRule v.law .forward
  DeclaredApplications.prepare {rule with
    typeContext := rule.typeContext ++ v.offer.annotations.extra, bindings := some forward}

def issue (h : Header) : Decode Record := do
  let p ← explicit a v
  let original := p.rule.typeContext.map Prod.fst
  unless original.Nodup do throw s!"duplicate formal in {v.law.name}"
  let gs ← guards p.rule.premises (demands a v)
  return ⟨v.offer.position.val,h.carrier,h.declaration,formals original 0 h.indices,p.rule,gs⟩

def sameSource (s : Assembly) (a : Family) :=
  s.entry.name == a.source.name && Owned.same s.entry.value a.source.value &&
    Owned.same s.family.objects s.entry.value

/-- An annotation changes how a law is executed. Failure to form the
inference is a refusal, with no structural fallback for that sort. -/
def project : Decode (Option Record) := do
  unless sameSource s a do throw "the equation and judgments come from different applications"
  let hs ← headers s
  let t ← ResolvedEquations.Use.endpoint v
  match select hs t with
  | none => return none
  | some h => return some (← issue a v h)

#print axioms Header.valid_iff
#print axioms fresh_spec
#print axioms formal_sorts
#print axioms formal_fresh

end Mettapedia.GSLT.Compilation.Correctness.FormationLaws
