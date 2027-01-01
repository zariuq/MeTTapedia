module

public import Mettapedia.GSLT.Compilation.Correctness.ResultFormation

/-!
# Type-directed construction of results

The signature fixes the sort of each field and the contexts of binding
fields. A compiled template can construct the typing derivation at the
same time as the object. Its only inputs from the caller are the values
of the locals in their declared contexts.

A synthesis miss leaves an ordinary formation obligation. In particular
it does not reject another reading of an overloaded declaration.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ResultFormation.Sorted

open Mettapedia.OSLF.MeTTaIL Syntax Match
open Mettapedia.GSLT.LanguageDef WellSorted
open TypedOccurrences (Formation Context)
open ScopedPatterns (Template Result emit build buildList)

variable {α : Type} (l : LanguageDef.Source) (free : FreeTypeContext) (locals : Context)
  (reader : Resolver (HasType l free) locals α)

abbrev Body (Δ : List TypeExpr) (u : TypeExpr) (t : Template α) :=
  Plan (HasType l free) locals (atSort (HasType l free) Δ u)
    (fun bs => build (reader.writer bs) t)

abbrev Arguments (Δ : List TypeExpr) (params : List TermParam) (xs : List (Template α)) :=
  Plan (HasType l free) locals (fun Γ vs => ArgumentsHaveTypes l free (Δ ++ Γ) vs params)
    (fun bs => buildList (reader.writer bs) xs)

abbrev Elements (Δ : List TypeExpr) (u : TypeExpr) (xs : List (Template α)) :=
  Plan (HasType l free) locals (fun Γ vs => ElementsHaveType l free (Δ ++ Γ) vs u)
    (fun bs => buildList (reader.writer bs) xs)

def binderShape : TermParam → Template α → Bool
  | .simple ..,_ | .abstractionNamed ..,.bind .. | .multiAbstractionNamed ..,.bindMany .. => true
  | _,_ => false

theorem shape {p : TermParam} {t : Template α} (ok : binderShape p t) (bs : Bindings)
    {x : Pattern} (made : build (reader.writer bs) t = some x) :
    MatchesParameterRepresentation p x := by
  cases p with
  | simple => exact trivial
  | abstractionNamed =>
    cases t <;> try contradiction
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp made
    exact trivial
  | multiAbstractionNamed =>
    cases t <;> try contradiction
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp made
    exact trivial

def boundAt (Δ : List TypeExpr) (u : TypeExpr) (i : Nat)
    (found : Δ[i]? = some u) : Body l free locals reader Δ u (.bound i) :=
  Plan.pure (goal := atSort (HasType l free) Δ u) (Pattern.bvar i) fun _ => HasType.bvar (by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).choose]
    exact found)

def useConstructor {Δ : List TypeExpr} {u : TypeExpr} {c : String} {xs : List (Template α)}
    (r : GrammarRule) (member : r ∈ l.terms)
    (ok : c = r.label ∧ u = .base r.category ∧ usesBareCollection? r = false)
    (args : Arguments l free locals reader Δ r.params xs) : Body l free locals reader Δ u (.node c xs) := by
  obtain ⟨rfl,rfl,ordinary⟩ := ok
  exact args.map (Pattern.apply r.label) fun _ _ h =>
    HasType.constructor member (by simpa [← usesBareCollection?_eq_true_iff] using ordinary) h

def useCollection {Δ : List TypeExpr} {u a : TypeExpr} {k : CollType} {xs : List (Template α)}
    (items : Elements l free locals reader Δ a xs)
    (rule : ∀ Γ terms, ElementsHaveType l free (Δ ++ Γ) terms a →
      HasType l free (Δ ++ Γ) (.collection k terms none) u) :
    Body l free locals reader Δ u (.carrier k xs none) := by
  refine (items.map (fun ts => Pattern.collection k ts none) rule).changeCode ?_
  intro bs
  simp only [build,ScopedPatterns.Writer.suffix]
  cases buildList (reader.writer bs) xs <;> simp

mutual

def synthesize (Δ : List TypeExpr) (u : TypeExpr) :
    (t : Template α) → Option (Body l free locals reader Δ u t)
  | .unknown x => reader.derive Δ u x
  | .bound i =>
    if h : Δ[i]? = some u then some (boundAt l free locals reader Δ u i h) else none
  | .node c xs =>
    l.terms.attach.findSome? fun ⟨r,mem⟩ =>
      if ok : c = r.label ∧ u = .base r.category ∧ usesBareCollection? r = false then
        (arguments Δ r.params xs).map (useConstructor l free locals reader r mem ok)
      else none
  | .bind name t =>
    match u with
    | .arrow a b => (synthesize (a :: Δ) b t).map fun child =>
      child.map (Pattern.lambda name) fun _ _ h => HasType.lambda h
    | _ => none
  | .bindMany n ns t =>
    match u with
    | .arrow (.multiBinder a) b =>
      (synthesize (List.replicate n a ++ Δ) b t).map fun child =>
        child.map (Pattern.multiLambda n ns) fun Γ _ h =>
          HasType.multiLambda (by simpa only [atSort,List.append_assoc] using h)
    | _ => none
  | .carrier k xs none =>
    match u with
    | .collection j a =>
      if h : k = j then (elements Δ a xs).map fun items =>
        useCollection l free locals reader items (by subst j; exact fun _ _ h => .collection h)
      else none
    | .base c => l.terms.attach.findSome? fun ⟨r,mem⟩ =>
      match h : bareCollectionElementType? r k (.base c) with
      | none => none
      | some a => (elements Δ a xs).map fun items =>
        useCollection l free locals reader items (by
          obtain ⟨ty,_,same⟩ := (bareCollectionElementType?_eq_some_iff ..).mp h
          rw [ty]
          exact fun _ _ terms => .collectionConstructor mem same terms)
    | _ => none
  | .carrier _ _ (some _) | .openAt .. => none
termination_by structural t => t

def arguments (Δ : List TypeExpr) : (ps : List TermParam) → (xs : List (Template α)) →
    Option (Arguments l free locals reader Δ ps xs)
  | [],[] => some (.pure [] fun _ => .nil)
  | p :: ps,x :: xs =>
    if ok : binderShape p x then
      match h : parameterType? p with
      | none => none
      | some a => do
        let child ← synthesize Δ a x
        let siblings ← arguments Δ ps xs
        return child.combine siblings List.cons fun _ bs _ _ made hx hxs =>
          .cons (shape l free locals reader ok bs made) h hx hxs
    else none
  | _,_ => none
termination_by structural _ xs => xs

def elements (Δ : List TypeExpr) (a : TypeExpr) :
    (xs : List (Template α)) → Option (Elements l free locals reader Δ a xs)
  | [] => some (.pure [] fun _ => .nil _ _)
  | x :: xs => do
    let child ← synthesize Δ a x
    let siblings ← elements Δ a xs
    return child.combine siblings List.cons fun _ _ _ _ _ hx hxs => .cons hx hxs
termination_by structural xs => xs

end

def derive (f : Formation) : (code : Result) → Option (Instruction (HasType l free) f code)
  | .move t =>
    synthesize l free f.locals (captures _ _) [] f.output t
  | .apply table t =>
    synthesize l free f.locals (applications _ _ table) [] f.output t
  | .compute _ => none

def prepare (f : Formation) (code : Result) : Instruction (HasType l free) f code :=
  (derive l free f code).getD (.residual ..)

theorem erasure (f : Formation) (code : Result) (Γ : List TypeExpr) (bs : Bindings)
    (seen : TypedFirings.available (HasType l free) Γ f.locals bs) :
    ((prepare l free f code).issue Γ bs seen).map Output.value = emit code bs :=
  (prepare l free f code).erases Γ bs seen

#print axioms shape
#print axioms prepare
#print axioms erasure

end Mettapedia.GSLT.Compilation.Correctness.ResultFormation.Sorted
