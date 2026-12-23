module

public import Mettapedia.Languages.MeTTa.PeTTa.LibTransformAbsent

/-!
# The candidates of a transform as a bag

A call proposes one candidate for every way its patterns meet the store.  The
model lists them in the nested order of matching; this module says what the list
is without that order, for a kernel of reads and takes.

* `Fit pats g`: one substitution makes every pattern equal to the atom that the
  candidate `g` has for it.  Nothing in it says which pattern is matched first.
* `count_candidates`: a candidate that fits is proposed as often as its atoms
  can be chosen from the stored copies, the product of their numbers; one that
  does not fit is not proposed.
* `candidates_reordered`: so the patterns may be matched in any order.
* `candidates_of_perm`: and the atoms may be stored in any order.

Atoms may be open: matching is one-way, and a variable in a stored atom is data.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.LibTransformCandidates

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa (SubstitutionAlgebra.subst)
open Mettapedia.Languages.ProcessCalculi.MORK
  (Subst matchAtom MatchAtomRel matchAtom_sound matchAtom_complete)
open LibTransform
open LibTransformStep (kernelOf Agrees rel_agrees rel_of_solution)

/-- The candidates of a call whose kernel reads and takes: what its patterns
meet in the store, each as often as it is met. -/
def Candidates (s : Store) (pats : Footprint) : Multiset Footprint :=
  (proposals s ⟨kernelOf pats, [], none⟩ : Multiset Footprint)

/-- Under the bindings `σ`, one substitution makes every pattern the atom chosen
for it, and the atom is read or taken as the pattern says. -/
def FitUnder (σ : Subst) (pats g : Footprint) : Prop :=
  ∃ ρ : SubstitutionAlgebra.Subst, Agrees ρ σ ∧
    List.Forall₂ (fun e f => e.1 = f.1 ∧ SubstitutionAlgebra.subst ρ e.2 = f.2) pats g

/-- One substitution makes every pattern the atom chosen for it. -/
def Fit (pats g : Footprint) : Prop :=
  ∃ ρ : SubstitutionAlgebra.Subst,
    List.Forall₂ (fun e f => e.1 = f.1 ∧ SubstitutionAlgebra.subst ρ e.2 = f.2) pats g

theorem fitUnder_nil (pats g : Footprint) : FitUnder [] pats g ↔ Fit pats g :=
  ⟨fun ⟨ρ, _, fits⟩ => ⟨ρ, fits⟩, fun ⟨ρ, fits⟩ => ⟨ρ, LibTransformStep.agrees_nil ρ, fits⟩⟩

theorem agrees_of_extends {ρ : SubstitutionAlgebra.Subst} {σ τ : Subst}
    (extends' : Subst.lookupExtends τ σ) (agrees : Agrees ρ τ) : Agrees ρ σ :=
  fun v a found => agrees v a (extends' v a found)

/-- A substitution that agrees with the bindings of a match makes the pattern
the atom it met. -/
theorem subst_of_rel {ρ : SubstitutionAlgebra.Subst} {σ τ : Subst} {p a : Atom}
    (rel : MatchAtomRel σ p a τ) : Agrees ρ τ → SubstitutionAlgebra.subst ρ p = a := by
  induction rel with
  | var_fresh _ => intro agrees; exact agrees _ _ (lookup_cons_self _ _ _)
  | var_bound bound => intro agrees; exact agrees _ _ bound
  | symbol => intro _; rfl
  | grounded => intro _; rfl
  | expr_nil => intro _; rfl
  | expr_cons _ tail headIH tailIH =>
      intro agrees
      have first := headIH (agrees_of_extends (rel_lookupExtends tail) agrees)
      have rest := tailIH agrees
      simp only [SubstitutionAlgebra.subst, Atom.expression.injEq] at rest ⊢
      simp only [SubstitutionAlgebra.subst.substList, first, rest]

/-- The first pattern of a kernel fits with the atom it matches, and the others
under the bindings that gives. -/
theorem fitUnder_cons {σ : Subst} {m m' : Mode} {p a : Atom} {pats g : Footprint} :
    FitUnder σ ((m, p) :: pats) ((m', a) :: g) ↔
      m = m' ∧ ∃ τ, matchAtom σ p a = some τ ∧ FitUnder τ pats g := by
  constructor
  · rintro ⟨ρ, agrees, fits⟩
    obtain ⟨⟨mode, here⟩, rest⟩ := List.forall₂_cons.mp fits
    obtain ⟨τ, rel⟩ := rel_of_solution ρ p σ agrees
    rw [show SubstitutionAlgebra.subst ρ p = a from here] at rel
    exact ⟨mode, τ, matchAtom_complete rel, ρ, rel_agrees rel agrees here, rest⟩
  · rintro ⟨mode, τ, matched, ρ, agrees, rest⟩
    have rel := matchAtom_sound matched
    exact ⟨ρ, agrees_of_extends (rel_lookupExtends rel) agrees,
      List.forall₂_cons.mpr ⟨⟨mode, subst_of_rel rel agrees⟩, rest⟩⟩

theorem count_map_cons {α : Type} [DecidableEq α] [BEq (List α)] [LawfulBEq (List α)] (x y : α)
    (g : List α) (rows : List (List α)) :
    (rows.map (y :: ·)).count (x :: g) = if y = x then rows.count g else 0 := by
  by_cases same : y = x
  · subst same
    rw [ite_eq_left rfl]
    exact List.count_map_of_injective rows (y :: ·) (fun _ _ equal => (List.cons.inj equal).2) g
  · rw [ite_eq_right same, List.count_eq_zero]
    intro member
    obtain ⟨_, _, equal⟩ := List.mem_map.mp member
    exact same (List.cons.inj equal).1

/-- Among the matches of a pattern, each copy of an atom that matches appears
once, with the bindings of its match. -/
theorem sum_matches (s : Store) (σ : Subst) (p a : Atom) (value : Subst → Nat) :
    ((matchesIn s σ p).map fun r => if r.2 = a then value r.1 else 0).sum =
      match matchAtom σ p a with
      | some τ => s.count a * value τ
      | none => 0 := by
  induction s with
  | nil => cases matchAtom σ p a <;> simp [matchesIn]
  | cons b s ih =>
      by_cases same : b = a
      · subst same
        cases matched : matchAtom σ p b with
        | none =>
            have step : matchesIn (b :: s) σ p = matchesIn s σ p := by simp [matchesIn, matched]
            rw [step, ih, matched]
        | some τ =>
            have step : matchesIn (b :: s) σ p = (τ, b) :: matchesIn s σ p := by
              simp [matchesIn, matched]
            rw [step, List.map_cons, List.sum_cons, ih, matched]
            simp [Nat.add_mul, Nat.add_comm]
      · cases matched : matchAtom σ p b with
        | none =>
            have step : matchesIn (b :: s) σ p = matchesIn s σ p := by simp [matchesIn, matched]
            rw [step, ih]
            simp [same]
        | some τ =>
            have step : matchesIn (b :: s) σ p = (τ, b) :: matchesIn s σ p := by
              simp [matchesIn, matched]
            rw [step, List.map_cons, List.sum_cons, ih]
            simp [same]

open Classical in
theorem count_walk (s : Store) (firing : Bool) : ∀ (pats g : Footprint) (σ : Subst),
    ((walk s firing σ (kernelOf pats)).map Prod.snd).count g =
      if FitUnder σ pats g then (g.map fun e => s.count e.2).prod else 0
  | [], [], σ => by
      have fits : FitUnder σ [] [] :=
        ⟨σ.lookup, fun v a found => by simp [SubstitutionAlgebra.subst, found], .nil⟩
      simp [kernelOf, walk, fits]
  | [], e :: g, σ => by
      have not : ¬ FitUnder σ [] (e :: g) := fun ⟨_, _, fits⟩ => nomatch fits
      simp [kernelOf, walk, not]
  | e :: pats, [], σ => by
      have not : ¬ FitUnder σ (e :: pats) [] := fun ⟨_, _, fits⟩ => nomatch fits
      rw [ite_eq_right not, List.count_eq_zero]
      intro member
      obtain ⟨w, inside, empty⟩ := List.mem_map.mp member
      obtain ⟨r, _, v, _, rfl⟩ := mem_walk_pat.mp inside
      simp at empty
  | (m, p) :: pats, (m', a) :: g, σ => by
      have rows : (walk s firing σ (kernelOf ((m, p) :: pats))).map Prod.snd =
          (matchesIn s σ p).flatMap fun r =>
            ((walk s firing r.1 (kernelOf pats)).map Prod.snd).map ((m, r.2) :: ·) := by
        simp only [kernelOf, List.map_cons, walk, List.map_flatMap, List.map_map]
        rfl
      have each : ∀ r : Subst × Atom,
          (((walk s firing r.1 (kernelOf pats)).map Prod.snd).map ((m, r.2) :: ·)).count
              ((m', a) :: g) =
            if r.2 = a then (if m = m' then
              if FitUnder r.1 pats g then (g.map fun e => s.count e.2).prod else 0 else 0)
            else 0 := by
        intro r
        rw [count_map_cons, count_walk s firing pats g r.1]
        by_cases mode : m = m' <;> by_cases atom : r.2 = a <;> simp [mode, atom]
      rw [rows, List.count_flatMap]
      have sums := sum_matches s σ p a fun τ => if m = m' then
        if FitUnder τ pats g then (g.map fun e => s.count e.2).prod else 0 else 0
      rw [show (List.count ((m', a) :: g) ∘ fun r : Subst × Atom =>
          ((walk s firing r.1 (kernelOf pats)).map Prod.snd).map ((m, r.2) :: ·)) =
        fun r => if r.2 = a then (if m = m' then
          if FitUnder r.1 pats g then (g.map fun e => s.count e.2).prod else 0 else 0) else 0
        from funext each, sums]
      cases matched : matchAtom σ p a with
      | none =>
          have not : ¬ FitUnder σ ((m, p) :: pats) ((m', a) :: g) := fun fits => by
            obtain ⟨_, τ, found, _⟩ := fitUnder_cons.mp fits
            rw [matched] at found
            cases found
          simp [not]
      | some τ =>
          have same : FitUnder σ ((m, p) :: pats) ((m', a) :: g) ↔ m = m' ∧ FitUnder τ pats g := by
            rw [fitUnder_cons, matched]
            simp
          dsimp only
          by_cases both : m = m' ∧ FitUnder τ pats g
          · rw [ite_eq_left (same.mpr both), ite_eq_left both.1, ite_eq_left both.2,
              List.map_cons, List.prod_cons]
          · rw [ite_eq_right fun fits => both (same.mp fits)]
            by_cases mode : m = m'
            · rw [ite_eq_left mode, ite_eq_right fun rest => both ⟨mode, rest⟩, Nat.mul_zero]
            · rw [ite_eq_right mode, Nat.mul_zero]

open Classical in
/-- **The candidates, without an order.**  A choice of one atom for each pattern
is proposed exactly when one substitution makes every pattern the atom chosen
for it, and then as often as the atoms can be chosen from the stored copies. -/
theorem count_candidates (s : Store) (pats g : Footprint) :
    (Candidates s pats).count g =
      if Fit pats g then (g.map fun e => s.count e.2).prod else 0 := by
  have counted := count_walk s false pats g []
  simp only [fitUnder_nil] at counted
  rw [Candidates, Multiset.coe_count, ← counted,
    lawful_beq_subsingleton (instBEqOfDecidableEq : BEq Footprint) List.instBEq]
  rfl

/-- **The order of the patterns is free.**  The list `l` pairs each pattern with
the atom chosen for it; however the pairs are ordered, the choice is proposed
equally often. -/
theorem candidates_reordered (s : Store) {l l' : List ((Mode × Atom) × Atom)} (perm : l.Perm l') :
    (Candidates s (l.map Prod.fst)).count (l.map fun e => (e.1.1, e.2)) =
      (Candidates s (l'.map Prod.fst)).count (l'.map fun e => (e.1.1, e.2)) := by
  classical
  have fit (l : List ((Mode × Atom) × Atom)) :
      Fit (l.map Prod.fst) (l.map fun e => (e.1.1, e.2)) ↔
        ∃ ρ : SubstitutionAlgebra.Subst, ∀ e ∈ l, SubstitutionAlgebra.subst ρ e.1.2 = e.2 := by
    unfold Fit
    simp only [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same,
      true_and]
  have fits : Fit (l.map Prod.fst) (l.map fun e => (e.1.1, e.2)) ↔
      Fit (l'.map Prod.fst) (l'.map fun e => (e.1.1, e.2)) := by
    rw [fit, fit]
    simp only [perm.mem_iff]
  have product := ((perm.map fun e => (e.1.1, e.2)).map fun e : Mode × Atom => s.count e.2).prod_eq
  rw [count_candidates, count_candidates, product]
  simp only [fits]

/-- The order of the stored atoms is free. -/
theorem candidates_of_perm {s t : Store} (order : s.Perm t) (pats : Footprint) :
    Candidates s pats = Candidates t pats := by
  classical
  ext g
  simp only [count_candidates, order.count_eq]

namespace Controls

/-- Two copies of one atom and one of another, under one pattern. -/
theorem copies_multiply :
    (Candidates [.symbol "a", .symbol "a", .symbol "b"] [(.read, .var "x"), (.read, .var "y")]).count
      [(.read, .symbol "a"), (.read, .symbol "a")] = 4 := by decide +kernel

/-- Negative: the same variable cannot be two atoms, whatever the copies. -/
theorem shared_variable_does_not_fit :
    (Candidates [.symbol "a", .symbol "b"] [(.read, .var "x"), (.take, .var "x")]).count
      [(.read, .symbol "a"), (.take, .symbol "b")] = 0 := by decide +kernel

end Controls

end Mettapedia.Languages.MeTTa.PeTTa.LibTransformCandidates
