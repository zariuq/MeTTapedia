module

public import Mettapedia.GSLT.Compilation.Correctness.CarrierChoices

/-!
# When the type recovers a collection constructor

A formation records a choice at each collection, in traversal order.
The primitive collection takes a structural sort. A declared carrier
takes its constructor's result sort. Recovery from the sort alone
requires uniqueness among declarations of that kind at that sort.

For a particular declaration there is a sharper test. Compare the
permitted formations before and after projection. This test takes the
typing check as an argument and ranges over all successful choices.
It includes the premises, both endpoints and the arguments of rests.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CarrierChoices

open Mettapedia.OSLF.MeTTaIL Syntax
open CoreReduction (bareLabels)
open CollectionViews (Choice kind options mem_options)

variable (l : LanguageDef.Source)

def atSort : CollType × TypeExpr → Choice l → Prop
  | (k, .collection h _), none => k = h
  | (k, .base name), some i =>
      kind (l.terms.get i) = some k ∧ (l.terms.get i).category = name
  | _, _ => False

/-- This condition is local to the declarations. It includes the
case of two explicitly bare constructors of the same kind. -/
def separated : Prop :=
  ∀ (i j : Fin l.terms.length) (k : CollType),
    kind (l.terms.get i) = some k → kind (l.terms.get j) = some k →
    (l.terms.get i).category = (l.terms.get j).category → i = j

theorem separated_iff :
    separated l ↔ ∀ site a b, atSort l site a → atSort l site b → a = b := by
  constructor
  · intro h
    rintro ⟨k,t⟩ a b
    cases t <;> cases a <;> cases b <;> simp only [atSort] <;> try tauto
    intro left right
    exact congrArg some (h _ _ k left.1 right.1 (left.2.trans right.2.symm))
  · intro h i j k a b same
    exact Option.some.inj (h (k,.base (l.terms.get j).category) (some i) (some j)
      ⟨a,same⟩ ⟨b,rfl⟩)

/-- The fixed sorts must cover every collection occurrence. The
root sort alone need not supply those of all children. -/
theorem choices_unique (sep : separated l)
    {sites : List (CollType × TypeExpr)} {xs ys : List (Choice l)}
    (left : List.Forall₂ (atSort l) sites xs) (right : List.Forall₂ (atSort l) sites ys) :
    xs = ys := by
  induction left generalizing ys with
  | nil => cases right; rfl
  | cons h _ ih =>
    cases right with
    | cons h' tail => exact congrArg₂ List.cons ((separated_iff l).mp sep _ _ _ h h') (ih tail)

theorem recover (sep : separated l) (raw : Prepared)
    {sites : List (CollType × TypeExpr)} {xs ys : List (Choice l)} {a b : Prepared}
    (left : List.Forall₂ (atSort l) sites xs) (right : List.Forall₂ (atSort l) sites ys)
    (first : CollectionViews.apply raw xs = .ok a)
    (second : CollectionViews.apply raw ys = .ok b) : a = b := by
  rw [choices_unique l sep left right] at first
  exact Except.ok.inj (first.symm.trans second)

variable (allow : List (Choice l) → Prepared → Bool) (source raw : Prepared)

/-- The choice indices remain available to an observer of derivations. -/
def permitted (cs : List (Choice l)) : Bool :=
  (CollectionViews.apply raw cs).toOption.any fun chosen =>
    allow cs chosen && selects (bareLabels l) source raw chosen

def lossless : Bool :=
  (options l raw).all fun cs =>
    permitted l allow source raw cs == permitted l allow raw raw cs

theorem lossless_iff :
    lossless l allow source raw ↔
      ∀ cs, permitted l allow source raw cs = permitted l allow raw raw cs := by
  simp only [lossless,List.all_eq_true,beq_iff_eq]
  constructor
  · intro tested cs
    cases checked : CollectionViews.apply raw cs with
    | error => simp [permitted,checked,Except.toOption]
    | ok chosen => exact tested cs (mem_options checked)
  · exact fun h cs _ => h cs

/-- A failure gives the actual combination of choices and the
formation on which a yes or no answer changes. -/
theorem separates_iff :
    lossless l allow source raw = false ↔
      ∃ cs chosen, CollectionViews.apply (l := l) raw cs = .ok chosen ∧
        allow cs chosen ∧
          selects (bareLabels l) source raw chosen ≠ selects (bareLabels l) raw raw chosen := by
  rw [Bool.eq_false_iff,ne_eq,lossless_iff,not_forall]
  constructor
  · rintro ⟨cs,ne⟩
    cases checked : CollectionViews.apply raw cs with
    | error => simp [permitted,checked,Except.toOption] at ne
    | ok chosen =>
      cases h : allow cs chosen with
      | false => simp [permitted,checked,Except.toOption,h] at ne
      | true =>
        refine ⟨cs,chosen,checked,h,?_⟩
        simpa [permitted,checked,Except.toOption,h] using ne
  · rintro ⟨cs,chosen,checked,h,ne⟩
    exact ⟨cs,by simpa [permitted,checked,Except.toOption,h] using ne⟩

/-- Equality of verdicts is sufficient for arbitrary later proof checks
and preserves repeated choices in their original order. -/
theorem filtered (same : lossless l allow source raw)
    (choices : List (List (Choice l))) :
    choices.filter (permitted l allow source raw) =
      choices.filter (permitted l allow raw raw) := by
  rw [funext ((lossless_iff ..).mp same)]

#print axioms separated_iff
#print axioms recover
#print axioms lossless_iff
#print axioms separates_iff

end Mettapedia.GSLT.Compilation.Correctness.CarrierChoices
