module

public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementPrograms
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.BlockTelescopes

/-!
# Variable-width constructor fields at their actual uses

The finite support of a binder declaration consists of the tuples
of widths in its applications. Uniformly named copies have ordinary
dependent telescopes. A zero-width block contributes its body, one
block of positive width contributes its complete curried telescope.
When the program also mentions a whole block without fixing its width,
it retains a single constructor. Each concrete abstraction is injected
into the common block family at its own width.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Blocks

open Mettapedia.GSLT.LanguageDef
open Mettapedia.OSLF.MeTTaIL.Syntax
open ModuleSource
open MovementTelescopes (Site Statement Selection)
open LbnfDecode (Decode)
open DependentJudgments
open ContextualOperationDeclarations (Operation)
open JudgmentTelescopes (Section blockFamily)

abbrev Shape := List (Option Nat)

def domain : TermParam → Option (TypeExpr × TypeExpr)
  | .multiAbstractionNamed _ _ (.base s) => some (.base s,.base s)
  | .multiAbstractionNamed _ _ (.arrow (.multiBinder a) t) => some (a,t)
  | .abstractionNamed _ _ (.arrow (.multiBinder a) t) => some (a,t)
  | _ => none

def varying (g : GrammarRule) := g.params.any fun p => (domain p).isSome

def width : Pattern → Option Nat
  | .multiLambda k _ _ => some k
  | _ => none

def code (label : String) (shape : Shape) :=
  String.ofList ('$' :: '$' :: 'b' :: (String.intercalate "." (shape.map fun
    | none => "-"
    | some k => Nat.repr k)).toList ++ '/' :: label.toList)

theorem private_head (f : String) (s : Shape) (label : String) :
    code f s ≠ Pattern.literalHead label := by
  intro eq
  have chars := congrArg String.toList eq
  unfold Pattern.literalHead at chars
  split at chars
  · simp [code] at chars
  · rename_i h
    simp [code] at chars
    exact h _ chars.symm

def field (k : Option Nat) (p : TermParam) : Decode TermParam := do
  let some (a,b) := domain p | return p
  let (offered,body) ← match p with
    | .multiAbstractionNamed xs name _ => pure (xs,name)
    | .abstractionNamed x name _ => pure (x.toList,name)
    | _ => throw "expected a variable-width field"
  let some n := k | return .simple body (.arrow (.multiBinder a) b)
  if n = 0 then return .simple body b
  let names := if offered.length = n then offered else
    (List.range n).map fun i => s!"i{i}"
  let t := (List.replicate n a).foldr TypeExpr.arrow b
  return .multiAbstractionNamed names body t

def shape (g : GrammarRule) (xs : List Pattern) : Decode Shape := do
  unless xs.length = g.params.length do throw s!"wrong arity at {g.label}"
  (g.params.zip xs).mapM fun (p,x) => do
    if (domain p).isNone then return none
    let .multiLambda k ns _ := x | throw s!"expected an explicit block at {g.label}"
    unless ns.isEmpty || (ns.length == k && decide ns.Nodup) do throw "malformed binder block"
    return some k

def knownShape (g : GrammarRule) (xs : List Pattern) :=
  (g.params.zip xs).map fun (p,x) => if (domain p).isSome then width x else none

def offered : Pattern → List (String × List Pattern)
  | .apply f xs => (f,xs) :: xs.flatMap offered
  | .lambda _ b | .multiLambda _ _ b => offered b
  | .collection _ xs _ => xs.flatMap offered
  | .subst b x => offered b ++ offered x
  | _ => []

def terms : Statement → List Pattern
  | .movement m =>
    m.left :: m.right :: m.premises.flatMap ParametricReplacements.terms
  | .inference r =>
    r.conclusion.args ++ (r.premises.map JudgmentFormation.premise).flatMap ParametricReplacements.terms

def specialize (uses : List (String × List Pattern)) (g : GrammarRule) :
    Decode (List GrammarRule) := do
  unless varying g do return [g]
  let forms ← (uses.filter (·.1 == g.label)).mapM fun row => shape g row.2
  forms.eraseDups.mapM fun ks => do
    let ps ← (ks.zip g.params).mapM fun (k,p) => field k p
    return {g with label := code g.label ks, params := ps}

def openEmpty : Option Nat × Pattern → Pattern
  | (some 0,.multiLambda 0 [] b) => b
  | (_,x) => x

def needsWhole (uses : List (String × List Pattern)) (g : GrammarRule) : Bool :=
  let calls := uses.filter (·.1 == g.label)
  calls.isEmpty || calls.any fun (_,args) =>
    (g.params.zip args).any fun (p,x) => (domain p).isSome && (width x).isNone

def packed (s : Profile) (p : Pattern) : Pattern :=
  .apply (packName s.count) [s.domain,s.body,openEmpty (some s.count,p)]

def arguments (op : Operation) (xs : List Pattern) : List (String × Pattern) :=
  (op.arguments.zip xs).filterMap fun (a,x) =>
    if a.result == .name "Type" then some (a.name,x) else none

def widths (ops : List Operation) (row : String × List Pattern) : Decode (List Nat) := do
  let some op := ops.find? (·.name == row.1) | return []
  unless op.arguments.length == row.2.length do throw s!"wrong arity at {row.1}"
  let env := arguments op row.2
  let mut result := #[]
  for (field,x) in op.arguments.zip row.2 do
    if (fieldType field.result).isNone then continue
    match x with
    | .multiLambda count names _ =>
      unless names.isEmpty || (names.length == count && decide names.Nodup) do throw "malformed binder block"
      let some p := profile env field.result x | throw "cannot read the sort of a binder block"
      result := result.push p.count
    | .lambda .. | .collection .. => throw s!"expected a binder block at {row.1}"
    | _ => pure ()
  return result.toList

def packFields (op : Operation) (xs : List Pattern) : List Pattern :=
  let env := arguments op xs
  (op.arguments.zip xs).map fun (field,x) =>
    match profile env field.result x with
    | some s => packed s x
    | none => x

def expand (gs : List GrammarRule) (ops : List Operation) : Pattern → Pattern
  | .apply f xs =>
    let ys := xs.map (expand gs ops)
    match ops.find? (·.name == f) with
    | some op => .apply f (packFields op ys)
    | none => match gs.find? (·.label == f) with
      | none => .apply f ys
      | some g =>
        let ks := knownShape g xs
        .apply (code f ks) ((ks.zip ys).map openEmpty)
  | .collection k xs rest => .collection k (xs.map (expand gs ops)) rest
  | .lambda n t => .lambda n (expand gs ops t)
  | .multiLambda k ns t => .multiLambda k ns (expand gs ops t)
  | .subst b x => .subst (expand gs ops b) (expand gs ops x)
  | other => other

def site (f : Change) (s : Site) : Site := {s with statement := match s.statement with
  | .inference r => .inference {r with premises := r.premises.map f.premise, conclusion := f.call r.conclusion}
  | .movement m => .movement {m with premises := m.premises.map (Movements.move f),
                                      left := f.term m.left, right := f.term m.right}}

theorem origin (f : Change) (s : Site) :
    (site f s).origin = s.origin ∧ (site f s).statement.name = s.statement.name := by
  cases h : s.statement <;> simp [site,h,Statement.name]

def usesBlocks (op : Operation) : Bool :=
  op.arguments.any fun arg => (fieldType arg.result).isSome

def install (uses : List (String × List Pattern)) (whole : List String) :
    Section → Decode (Section × List Operation)
  | .objects (.terms rows bare priorities) => do
    let mut groups := #[]
    let mut ops := #[]
    for g in rows do
      if whole.contains g.label then
        let rule := {g with params := ← g.params.mapM (field none)}
        groups := groups.push rule
        ops := ops.push (← JudgmentTelescopes.constructor rule)
      else groups := groups ++ (← specialize uses g).toArray
    return (.objects (.terms groups.toList bare priorities),ops.toList)
  | .objects (.operations ds) => pure (.objects (.operations ds),ds.filter usesBlocks)
  | other => pure (other,[])

theorem place_origin (k : Nat) (f : Change) (s : Site) :
    (MovementTelescopes.shift k (site f s)).origin = s.origin ∧
      (MovementTelescopes.shift k (site f s)).statement.name = s.statement.name :=
  origin f s

/-- A constructor with only explicit widths keeps its distinct width
instances. In a whole-block use, the fields receive the same sort
parameters as the constructor. The width operations require only the
block family, so both can precede the authored declarations. -/
def prepare (src : Selection) (extra : List Pattern := []) : Decode Selection := do
  let gs := src.parts.flatMap fun
    | .objects (.terms rows _ _) => rows.filter varying
    | _ => []
  let indexed := src.parts.any fun
    | .objects (.operations ops) => ops.any usesBlocks
    | _ => false
  if gs.isEmpty && !indexed then return src
  let uses := (extra ++ src.sites.flatMap fun s => terms s.statement).flatMap offered
  let whole := (gs.filter (needsWhole uses)).map GrammarRule.label
  let plan ← src.parts.mapM (install uses whole)
  let ops := plan.flatMap Prod.snd
  let counts := (← uses.mapM (widths ops)).flatten.eraseDups
  let families := if ops.isEmpty then [] else [Section.objects (.operations [blockFamily])]
  let packs := if counts.isEmpty then [] else [Section.objects (.operations (counts.map packing))]
  let pre := families ++ packs
  let parts := pre ++ plan.map Prod.fst
  let f : Change := {name := id, sort := id, term := expand gs ops}
  let add := fun s => MovementTelescopes.shift pre.length (site f s)
  return ⟨⟨JudgmentTelescopes.locate 0 parts,src.sites.map add⟩,src.target,by
    simp only [List.map_map]; exact src.distinct⟩

#print axioms place_origin

end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Blocks
