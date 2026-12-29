module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.QuantifiedOperations
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.QuantifiedModels

/-!
# A selector on three overlapping sets

Each set omits one voter. Every pair meets, but no voter belongs to all
sets. The operation has nine distinct row objects. Four changes separately
break coverage, functionality, the membership equations and the diagonal.
A guard on the second argument makes the diagonal irrelevant.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.Quantified

open Mettapedia.OSLF.MeTTaIL.Syntax

universe u v w

variable {X : Type u} {Y : Type v} {S : Reading X} {U : Reading Y} {n : ℕ}

namespace Rows.Controls

inductive Value where
  | group (i : Fin 3)
  | voter (i : Fin 3)
  | row (i j : Fin 3)
  deriving DecidableEq

open Value

def groups := TypeExpr.base "Group"
def voters := TypeExpr.base "Voter"
def choices := TypeExpr.base "Choice"

def values : List Value :=
  let ids := List.finRange 3
  ids.map group ++ ids.map voter ++
    ids.flatMap fun i => ids.map fun j => row i j

theorem listed (x : Value) : x ∈ values := by
  cases x with
  | group i => simp [values]
  | voter i => simp [values]
  | row i j =>
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,
      List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩⟩)

abbrev Operation := Fin 3 → Fin 3 → Fin 3 → Bool

def edges (f : Operation) : Value → StepLabel → Value → Bool
  | group i, .rule 0, voter k => i != k
  | row i _, .rule 1, group k => i == k
  | row _ j, .rule 2, group k => j == k
  | row i j, .rule 3, voter k => f i j k
  | _, _, _ => false

def model (f : Operation) : FiniteStructure Value where
  elements := values
  complete := listed
  step := edges f
  typed x sort := sort == (match x with
    | .group _ => groups
    | .voter _ => voters
    | .row .. => choices)
  built x name ps := match x with
    | .group i => name == "Group" && ps == [.voter i]
    | .row i j => name == "Pair" && ps == [.group i,.group j]
    | .voter i => name == toString i.val && ps.isEmpty
  same x y := decide (x = y)
  split _ _ _ _ := false
  empty _ _ := false
  single _ _ _ := false
  body _ _ := false
  multiBody _ _ _ := false
  bound _ _ := false
  named _ _ := false
  apply a _ := a
  inRelation _ _ := false

def op : Table 2 where
  output := voters
  row := choices
  port
    | ⟨0,_⟩ => .rule 3
    | ⟨1,_⟩ => .rule 2
    | ⟨2,_⟩ => .rule 1

def specification := both (.rule 0)
def inputs := Telescope.Copies groups 2

def distinct : Telescope 2 :=
  ((Telescope.empty.bind groups).bind groups (some (.neg (.equal 0 1))))

def theory (f : Operation) := native (model f).native

theorem gives_iff (f : Operation) (i j k : Fin 3) :
    op.Gives (theory f) (pair (group i) (group j)) (voter k) ↔ f i j k = true := by
  constructor
  · rintro ⟨_,r,typed,h⟩
    cases r with
    | group _ => contradiction
    | voter _ => contradiction
    | row a b =>
      have first : (a == i) = true := h 2
      have second : (b == j) = true := h 1
      obtain rfl := beq_iff_eq.mp first
      obtain rfl := beq_iff_eq.mp second
      exact h 0
  · intro h
    refine ⟨rfl,row i j,rfl,?_⟩
    intro n
    match n with
    | ⟨0,_⟩ => exact h
    | ⟨1,_⟩ => exact beq_iff_eq.mpr (Eq.refl j)
    | ⟨2,_⟩ => exact beq_iff_eq.mpr (Eq.refl i)

def elect (i j : Fin 3) : Fin 3 :=
  if i ≠ 0 ∧ j ≠ 0 then 0 else if i ≠ 1 ∧ j ≠ 1 then 1 else 2

def good : Operation := fun i j k => k == elect i j

def missing : Operation := fun i j k => i != 0 && good i j k

def ambiguous : Operation := fun i j k => i != k && j != k

def wrong : Operation := fun i _ k => k == i

def flawedDiagonal : Operation := fun i j k => if i == j then k == i else good i j k

def checkTable (f : Operation) (T : Telescope 2 := inputs) : Bool :=
  ((Survey.fromModel (model f) id values true).evaluate (op.contract T specification) empty).getD false

theorem checks (f : Operation) (T : Telescope 2) :
    checkTable f T = true ↔ op.Satisfies (theory f) T specification := by
  have equivalent := Survey.fromModel_correct (model f) id values
    (fun _ _ => decide_eq_true_iff) (fun _ x _ => ⟨x,listed x,rfl⟩)
    (op.contract T specification) empty
  rw [checkTable, equivalent]
  exact op.finite_iff _ _ _

theorem good_total : op.Satisfies (theory good) inputs specification :=
  (checks _ _).mp (by decide +kernel)

theorem overlap : (theory good).valid (pairwise groups voters (.rule 0)) :=
  op.witnesses good_total

theorem no_global : ¬ (theory good).valid
    (Law.common groups voters (.edge 1 (.rule 0) 0)) :=
  fun h => Bool.false_ne_true ((check_iff (model good) _ _).mpr h)

theorem missing_rejected : ¬ op.Satisfies (theory missing) inputs specification :=
  fun h => Bool.false_ne_true ((checks _ _).mpr h)

theorem several_choices_rejected : ¬ op.Satisfies (theory ambiguous) inputs specification :=
  fun h => Bool.false_ne_true ((checks _ _).mpr h)

theorem wrong_answer_rejected : ¬ op.Satisfies (theory wrong) inputs specification :=
  fun h => Bool.false_ne_true ((checks _ _).mpr h)

theorem dependent_domain :
    op.Satisfies (theory flawedDiagonal) distinct specification ∧
      ¬ op.Satisfies (theory flawedDiagonal) inputs specification :=
  ⟨(checks _ _).mp (by decide +kernel),fun h => Bool.false_ne_true ((checks _ _).mpr h)⟩

/-- Every group and voter is known, but one row has been withheld. Only
the operation table is open. -/
def partialTable (f : Operation) : Survey Value Value where
  key := id
  members t := values.filter fun x => (model f).typed x t && decide (x ≠ row 0 0)
  sealed t := decide (t ≠ choices)
  test p x := some ((model f).check p x)
  step x l y := some (edges f x l y)

theorem partial_compatible (f : Operation) : (partialTable f).Completion (theory f) where
  exactKey _ _ := decide_eq_true_iff
  compatible := restrict_compatible (theory f) id
  present _ _ h := (Bool.and_eq_true_iff.mp (List.mem_filter.mp h).2).1
  cover := by
    intro t closed x hx
    refine ⟨x,List.mem_filter.mpr ⟨listed x,Bool.and_eq_true_iff.mpr ⟨hx,?_⟩⟩,rfl⟩
    apply decide_eq_true
    intro e
    subst x
    have typed : (t == choices) = true := hx
    exact (of_decide_eq_true (p := t ≠ choices) closed) (beq_iff_eq.mp typed)
  tests p _ := Sound.decide ((model f).check_iff p _)
  edges _ _ _ := Sound.decide Iff.rfl

theorem withheld_suspends :
    (partialTable good).evaluate (op.contract inputs specification) empty = none := by
  decide +kernel

end Rows.Controls

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.Quantified

