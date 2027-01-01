module

public import Mettapedia.GSLT.Compilation.BottomUp.ColumnBindings
public import Mettapedia.GSLT.Compilation.BottomUp.ColumnCalls

/-!
# Discharging the remaining tests in a shared arm

Tests on a row may change order. A successful list test contributes
two columns. Repeated variables are tested against the values obtained
earlier, including values already in scope. A row is supplied with its
own environment. Once a row has been selected, another row cannot
inherit its new bindings.

The result is stated for arbitrary observations of the bindings by
lookup. Their order in a physical association list is immaterial.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Columns.PeTTa

open Mettapedia.GSLT.LanguageDef.OrderedPatternMatrixCompilation
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Equation matchValue)

universe u
variable {X : Type u}

/-- The two local operations available after each successful list
observation. Exposing columns never weakens equality constraints. -/
inductive Rearranges : List Test → List Test → Prop where
  | reorder {xs ys} (eq : xs.Perm ys) : Rearranges xs ys
  | fields (p ps x : Atom) (xs : List Atom) (rest : List Test) :
      Rearranges ((.expression [.symbol "cons", p, ps], .expression (x :: xs)) :: rest)
        ((p, x) :: (ps, .expression xs) :: rest)
  | trans {xs ys zs} : Rearranges xs ys → Rearranges ys zs → Rearranges xs zs

theorem Equivalent.trans {a b c} (ab : Equivalent a b) (bc : Equivalent b c) : Equivalent a c := by
  cases ab with
  | miss => cases bc; exact .miss
  | hit first =>
    cases bc with
    | hit second => exact .hit fun n => (first n).trans (second n)

theorem Rearranges.exact {xs ys} (h : Rearranges xs ys) (e : Subst) :
    Equivalent (solve e xs) (solve e ys) := by
  induction h with
  | reorder eq => exact exchange e eq
  | fields =>
    rw [decompose]
    exact exchange e (List.Perm.refl _)
  | trans _ _ left right => exact left.trans right

private theorem zip_eq {ps vs : List Atom} (aligned : ps.length = vs.length) :
    (ps.zip vs).map Prod.fst = ps ∧ (ps.zip vs).map Prod.snd = vs := by
  induction ps generalizing vs with
  | nil => cases vs <;> simp_all
  | cons p ps ih =>
    cases vs with
    | nil => simp at aligned
    | cons v vs =>
      obtain ⟨left, right⟩ := ih (vs := vs) (by simpa using aligned)
      simp [left, right]

private theorem fit_length {ps vs : List Atom} {e final : Subst}
    (h : matchValue.matchValues e ps vs = some final) : ps.length = vs.length := by
  induction ps generalizing vs e with
  | nil => cases vs <;> simp_all [matchValue.matchValues]
  | cons p ps ih =>
    cases vs with
    | nil => simp [matchValue.matchValues] at h
    | cons v vs =>
      rw [matchValue.matchValues] at h
      obtain ⟨mid, _, hit⟩ := Option.bind_eq_some_iff.mp h
      exact congrArg Nat.succ (ih hit)

abbrev Observe (X : Type u) := Equation → (String → Option Atom) → List X

def replies (body : Observe X) (eq : Equation) : Option Subst → List X
  | none => []
  | some final => body eq final.lookup

def direct (e : Subst) (vs : List Atom) (body : Observe X) (eq : Equation) : List X :=
  replies body eq (matchValue.matchValues e eq.arguments vs)

def checkedRow (change : Equation → List Test → List Test) (e : Subst) (vs : List Atom)
    (body : Observe X) (eq : Equation) : List X :=
  if eq.arguments.length = vs.length then
    replies body eq (solve e (change eq (eq.arguments.zip vs)))
  else []

theorem row_eq (change : Equation → List Test → List Test)
    (law : ∀ eq tests, Rearranges tests (change eq tests))
    (e : Subst) (vs : List Atom) (body : Observe X) :
    checkedRow change e vs body = direct e vs body := by
  funext eq
  unfold checkedRow direct
  split
  next lengths =>
    obtain ⟨left,right⟩ := zip_eq lengths
    have same := (law eq (eq.arguments.zip vs)).exact e
    unfold solve at same
    rw [left, right] at same
    unfold solve
    generalize matchValue.matchValues e eq.arguments vs = old at same ⊢
    generalize matchValue.matchValues e _ _ = now at same ⊢
    cases same with
    | miss => rfl
    | hit alike => exact congrArg (body eq) (funext alike).symm
  next different =>
    cases result : matchValue.matchValues e eq.arguments vs with
    | none => rfl
    | some => exact (different (fit_length result)).elim

/-- All inferences of this name in source order. The target uses the
chosen matrix column, then the remaining tests in any admissible order. -/
theorem all_answers (pick : Strategy View Equation)
    (change : Equation → List Test → List Test)
    (law : ∀ eq tests, Rearranges tests (change eq tests))
    (e : Subst) (vs : List Atom) (name : String) (rows : List Equation) (body : Observe X) :
    let m := matrix name rows
    (visit pick (fun eq => [eq]) (matrixWork m) m (vs.map inspect)).map
      (List.flatMap (checkedRow change e vs body)) =
        some ((rows.filter (fun eq => eq.head == name)).flatMap (direct e vs body)) := by
  dsimp only
  rw [row_eq _ law, dispatch]
  congr 1
  unfold matrix
  generalize rows.filter _ = selected
  induction selected with
  | nil => rfl
  | cons eq rest ih =>
    simp only [List.map_cons, runMatrixAll, List.flatMap_cons, ih]
    split
    · rfl
    next no =>
      have missed : matchValue.matchValues e eq.arguments vs = none := by
        cases hit : matchValue.matchValues e eq.arguments vs with
        | none => rfl
        | some => exact (no (successful_fields hit)).elim
      simp [direct, missed, replies]

end Mettapedia.GSLT.Compilation.BottomUp.Columns.PeTTa
