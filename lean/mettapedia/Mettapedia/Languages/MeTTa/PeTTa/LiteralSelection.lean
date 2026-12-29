module

public import Mettapedia.Languages.MeTTa.PeTTa.MatchValueExtension
public import Mettapedia.Machines.GraphInspection

/-!
# When a PeTTa pattern can be compared by equality

Matching a written pattern may expose a list cell even when the pattern
is ground. A match from empty bindings back to empty bindings either
compares a literal or consumes at least one such cell. In the latter
case the matched value has strictly smaller syntax.

Consequently, a pattern matches itself with empty bindings exactly when
it is a literal. This one observation characterizes the largest uniform
domain of the equality shortcut. The criterion remains exact for ordered
case selection with an arbitrary suffix and arbitrary initial bindings.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.LiteralSelection

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK
open SpaceSemantics (Literal ValueMatch ValueMatches matchValue matchValue_sound matchValue_literal
  selectCase Cases)

private theorem nothing_hidden {b : Subst} (h : Subst.lookupExtends [] b) : b = [] := by
  cases b with
  | nil => rfl
  | cons pair rest =>
    obtain ⟨name, value⟩ := pair
    have := h name value (by simp [Subst.lookup])
    contradiction

/-! A match cannot delete a binding. When the result is empty, the
intermediate bindings after each component must also have been empty. -/
mutual
  theorem matched {p v : Atom} (hit : ValueMatch [] p v []) :
      (Literal p ∧ p = v) ∨ sizeOf v < sizeOf p := by
    cases hit with
    | cons first rest =>
      rename_i mid a b x xs
      have empty := nothing_hidden rest.lookupExtends
      subst mid
      have left := matched first
      have right := matched rest
      right
      have h : sizeOf x ≤ sizeOf a := left.elim (fun h => h.2 ▸ Nat.le_refl _) Nat.le_of_lt
      have t : sizeOf (Atom.expression xs) ≤ sizeOf b :=
        right.elim (fun h => h.2 ▸ Nat.le_refl _) Nat.le_of_lt
      simp only [Atom.expression.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec] at t ⊢
      omega
    | expression plain fields =>
      rcases matchedAll fields with ⟨members, rfl⟩ | shrink
      · exact .inl ⟨.expression _ plain members, rfl⟩
      · exact .inr (by simp only [Atom.expression.sizeOf_spec]; omega)
    | atomic leaf atom =>
      have result := matchAtom_complete atom
      cases p with
      | var => simp [matchAtom, Subst.lookup] at result
      | expression => exact (leaf _ rfl).elim
      | symbol n =>
        left
        refine ⟨.symbol _, ?_⟩
        cases v <;> simp [matchAtom] at result ⊢
        exact result
      | grounded g =>
        left
        refine ⟨.grounded _, ?_⟩
        cases v <;> simp [matchAtom] at result ⊢
        exact result
    termination_by sizeOf p

  theorem matchedAll {ps vs : List Atom} (hits : ValueMatches [] ps vs []) :
      ((∀ item ∈ ps, Literal item) ∧ ps = vs) ∨ sizeOf vs < sizeOf ps := by
    cases hits with
    | nil => exact .inl ⟨by simp, rfl⟩
    | cons first rest =>
      rename_i mid a x ps vs
      have empty := nothing_hidden rest.lookupExtends
      subst mid
      rcases matched first with ⟨literal, rfl⟩ | h <;>
        rcases matchedAll rest with ⟨members, rfl⟩ | t
      · exact .inl ⟨by simpa using And.intro literal members, rfl⟩
      all_goals right; simp only [List.cons.sizeOf_spec]; omega
    termination_by sizeOf ps
end

theorem self_iff (p : Atom) : matchValue [] p p = some [] ↔ Literal p := by
  refine ⟨fun h => ?_, fun h => by simp [matchValue_literal h]⟩
  rcases matched (matchValue_sound h) with ⟨lit, _⟩ | smaller
  · exact lit
  · exact (Nat.lt_irrefl _ smaller).elim

/-- A prepared choice can use any static decision procedure. The action
of an arm and the order of the remaining arms stay the same. -/
def choose (useEq : Atom → Bool) (b : Subst) (v : Atom) : Cases → Option (Subst × Atom)
  | [] => none
  | (p, body) :: rest =>
    let trial := if useEq p then (if p = v then some b else none) else matchValue b p v
    match trial with
    | some bound => some (bound, body)
    | none => choose useEq b v rest

theorem selection_iff (useEq : Atom → Bool) :
    (∀ b v rows, choose useEq b v rows = selectCase b v rows) ↔
      ∀ p, useEq p = true → Literal p := by
  constructor
  · intro allRows p yes
    have atSelf := allRows [] p [(p, p)]
    simp only [choose, yes, ite_true, selectCase] at atSelf
    apply (self_iff p).mp
    cases test : matchValue [] p p <;> simp [test] at atSelf
    exact congrArg some atSelf
  · intro good b v rows
    induction rows with
    | nil => rfl
    | cons row rest ih =>
      obtain ⟨p, body⟩ := row
      by_cases admitted : useEq p = true
      · simp only [choose, selectCase, admitted, ite_true, matchValue_literal (good _ admitted), ih]
        by_cases same : p = v <;> simp [same]
      · simp only [choose, selectCase, admitted, Bool.false_eq_true, ite_false, ih]
        cases matchValue b p v <;> rfl

/-! ## A sufficient test by one inspection of the pattern graph -/

open Mettapedia.Machines.GraphInspection

def children : Atom → List Atom
  | .expression items => items
  | _ => []

def cell : Atom → Bool
  | .expression [.symbol "cons", _, _] => true
  | _ => false

private theorem each_ground {items : List Atom} (ground : isGroundAtom.isGroundList items = true) :
    ∀ a ∈ items, isGroundAtom a = true := by
  induction items with
  | nil => simp
  | cons h t ih =>
    simp only [isGroundAtom.isGroundList, Bool.and_eq_true] at ground
    exact List.forall_mem_cons.mpr ⟨ground.1, ih ground.2⟩

abbrev Part := Reached children (fun _ => false)

/-- A node below the root is selected by *any* path to it. -/
theorem of_inspection {root : Atom} (ordinary : ∀ a, Part root a → cell a = false)
    (p : Atom) (below : Part root p) (ground : isGroundAtom p = true) : Literal p := by
  match p with
  | .var _ => contradiction
  | .symbol _ => exact .symbol _
  | .grounded _ => exact .grounded _
  | .expression items =>
    refine .expression items ?_ fun a h =>
      of_inspection ordinary a (.child below rfl h) (each_ground ground a h)
    intro first rest same
    subst items
    exact Bool.noConfusion (ordinary _ below)
termination_by sizeOf p
decreasing_by exact Nat.lt_trans (List.sizeOf_lt_of_mem h) (by simp)

theorem literal_parts {root p : Atom} (literal : Literal root) (below : Part root p) :
    Literal p := by
  induction below with
  | root => exact literal
  | child _ _ member ih =>
    cases ih with
    | symbol | grounded => simp [children] at member
    | expression _ _ admitted => exact admitted _ member

theorem no_cells {p : Atom} (literal : Literal p) : cell p = false := by
  cases literal with
  | symbol | grounded => rfl
  | expression items ordinary _ =>
    rw [cell]
    exact fun _ _ h => ordinary _ _ (Atom.expression.inj h)

/-- Missing work or storage can only lose an optimization. The full
matcher can still select the first applicable arm. -/
def eligible (canStore : Finset Atom → Atom → Bool) (canExpand : List Atom → Bool)
    (budget fuel : Nat) (p : Atom) : Bool :=
  isGroundAtom p && match run children (fun _ => false) cell canStore canExpand p fuel
      (initial p budget) with
    | .absent _ => true
    | _ => false

theorem inspected_selection (canStore : Finset Atom → Atom → Bool) (canExpand : List Atom → Bool)
    (budget fuel : Nat) (b : Subst) (v : Atom) (rows : Cases) :
    choose (eligible canStore canExpand budget fuel) b v rows = selectCase b v rows := by
  refine (selection_iff _).mpr ?_ b v rows
  intro p accepted
  obtain ⟨ground, verdict⟩ := Bool.and_eq_true_iff.mp accepted
  split at verdict
  · rename_i trace result
    exact of_inspection (fun a reach => absence_sound children (fun _ => false) cell canStore canExpand
      p fuel _ trace (initial_valid _ _ _ _ _) result a reach rfl) p .root ground
  · contradiction

/-- A found cell supplies a concrete separating observation. -/
theorem found_separates (canStore : Finset Atom → Atom → Bool) (canExpand : List Atom → Bool)
    (budget fuel : Nat) (p node : Atom) (seen : List Atom)
    (found : run children (fun _ => false) cell canStore canExpand p fuel (initial p budget) =
      .present node seen) : matchValue [] p p ≠ some [] := by
  obtain ⟨below, _, yes⟩ := presence_sound _ _ _ _ _ _ _ _ _ _ (initial_valid _ _ _ _ _) found
  intro h
  have no := no_cells (literal_parts ((self_iff p).mp h) below)
  exact Bool.noConfusion (yes.symm.trans no)

namespace Examples

def one := Atom.expression [.expression [.symbol "F", .symbol "x"]]
def pair : Atom := .expression [.symbol "cons", .expression [.symbol "F", .symbol "x"], .expression []]
def boxed (v : Atom) := Atom.expression [.symbol "Box", v]
def arms : Cases := [(boxed pair, .symbol "hit"), (.var "other", .symbol "miss")]

/-- An empty substitution succeeds on the one-element list. Treating
groundness alone as the guard would select the fallback instead. -/
theorem skipped :
    selectCase [] (boxed one) arms = some ([], .symbol "hit") ∧
    choose isGroundAtom [] (boxed one) arms =
      some ([("other", boxed one)], .symbol "miss") := by decide +kernel

/-- The opposite error on the very same pattern. -/
theorem spurious :
    selectCase [] (boxed pair) arms = some ([("other", boxed pair)], .symbol "miss") ∧
    choose isGroundAtom [] (boxed pair) arms = some ([], .symbol "hit") := by decide +kernel

theorem sufficient :
    eligible (fun _ _ => true) (fun _ => true) 6 6 (boxed one) = true ∧
    eligible (fun _ _ => true) (fun _ => true) 6 6 (boxed pair) = false ∧
    eligible (fun _ _ => false) (fun _ => true) 6 6 (boxed one) = false ∧
    eligible (fun _ _ => true) (fun _ => true) 2 6 (boxed one) = false := by decide +kernel

end Examples

end Mettapedia.Languages.MeTTa.PeTTa.LiteralSelection
