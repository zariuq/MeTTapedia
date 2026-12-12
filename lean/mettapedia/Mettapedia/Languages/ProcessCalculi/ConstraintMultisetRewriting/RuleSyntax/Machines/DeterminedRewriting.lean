module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines.TestedRewriting

/-!
# Rewriting by matching, with unknowns that tells determine

`Machines.TestedRewriting` reads the step on bags for rules whose tells, guards, positive queries, counts and
made rows use only unknowns that a take or read pattern binds (`Bound`). A tell may also bind an unknown: when
one side of an equation is bound, the solver decides it by matching the bound side, as it does for reads. The
variants of a program that reads schematic facts need this: a fact's unknowns are bound only by the tell that
replaces its read (`SchematicFacts.variant`).

## Determined unknowns

* `pairsList l r`: the equation `l = r` decomposed along common formers. Every solution of the equation solves
  each pair (`pairsList_sound`).
* `Determined r`: the unknowns bound by take and read patterns, closed under the pairs of the tells: when every
  unknown of one side of a pair is determined, so is every unknown of the other.
* `RangeRestrictedDetermined r`: no collect pattern, and every unknown of a tell, an equation guard, a positive
  query, a count and a made row is determined. Decided by `determinedFragment` (sound:
  `determinedFragment_sound`). Every rule of the tested fragment is in it (`determined_of_tested`).

## The correspondence

* `ground_determined`, `agree_determined`: every solution of a firing's information reads each determined
  unknown as one ground row.
* `dmatches_of_admitted`: an admitted firing of a rule of the fragment, at a state that reads as rows, is a
  match by occurrences whose checks hold at the entry bag (`DMatches`), and its result reads as the rows after
  it. An absence's own unknowns are the unknowns that are not determined.
* `admitted_of_dmatches`: every such match is an admitted firing, opened beyond the state, with the same result.
* `readsBag_backward_determined`, `readsBag_forward_determined` and `stuck_iff_determined` state the same on
  bags.

Only the rule of the firing needs to be in the fragment; the theorems are stated per rule.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines

open Mettapedia.Logic.LP
open Interface (Frames)
open MeTTaCalculus.OccurrenceCommits (Enabled fire mem_fire)
open OneFrame (frames ext)
open NamesOnTheStep (Expr)
open Presentation (exists_taken exists_read exists_fresh bagOf_split)
open Presentation.Schematic

universe uO

/-! ## Decomposing an equation -/

/-- **The pairs of an equation**: the equation, and recursively the pairs of its arguments where both sides have
one former. -/
def pairsList : Tm → Tm → List (Tm × Tm)
  | .app .app ts, .app .app us => (Term.app .app ts, Term.app .app us) ::
      (pairsList (ts head) (us head) ++ pairsList (ts tail) (us tail))
  | .app .code ts, .app .code us => (Term.app .code ts, Term.app .code us) :: pairsList (ts body) (us body)
  | l, r => [(l, r)]

/-- **Every solution of an equation solves each of its pairs.** -/
theorem pairsList_sound (τ : Subst rowSig) (l r : Tm) :
    τ.applyTerm l = τ.applyTerm r → ∀ p ∈ pairsList l r, τ.applyTerm p.1 = τ.applyTerm p.2 := by
  fun_induction pairsList l r with
  | case1 ts us ih₁ ih₂ =>
      intro equal p inside
      have args := app_inj equal
      rcases List.mem_cons.mp inside with rfl | inside
      · exact equal
      rcases List.mem_append.mp inside with one | two
      · exact ih₁ (congrFun args head) p one
      · exact ih₂ (congrFun args tail) p two
  | case2 ts us ih =>
      intro equal p inside
      have args := code_inj equal
      rcases List.mem_cons.mp inside with rfl | inside
      · exact equal
      · exact ih (congrFun args body) p inside
  | case3 l r _ _ =>
      intro equal p inside
      rw [List.mem_singleton.mp inside]
      exact equal

/-- The sides of a pair use unknowns of the sides of the equation. -/
theorem vars_pairsList (l r : Tm) :
    ∀ p ∈ pairsList l r, (∀ x ∈ unknowns p.1, x ∈ unknowns l) ∧ ∀ x ∈ unknowns p.2, x ∈ unknowns r := by
  fun_induction pairsList l r with
  | case1 ts us ih₁ ih₂ =>
      intro p inside
      rcases List.mem_cons.mp inside with rfl | inside
      · exact ⟨fun _ h => h, fun _ h => h⟩
      rcases List.mem_append.mp inside with one | two
      · obtain ⟨a, b⟩ := ih₁ p one
        exact ⟨fun x h => List.mem_append_left _ (a x h), fun x h => List.mem_append_left _ (b x h)⟩
      · obtain ⟨a, b⟩ := ih₂ p two
        exact ⟨fun x h => List.mem_append_right _ (a x h), fun x h => List.mem_append_right _ (b x h)⟩
  | case2 ts us ih =>
      intro p inside
      rcases List.mem_cons.mp inside with rfl | inside
      · exact ⟨fun _ h => h, fun _ h => h⟩
      · exact ih p inside
  | case3 l r _ _ =>
      intro p inside
      rw [List.mem_singleton.mp inside]
      exact ⟨fun _ h => h, fun _ h => h⟩

/-! ## Determined unknowns -/

/-- A pair of a tell, read in either direction. -/
def TellPair (r : SRule) (p : Tm × Tm) : Prop :=
  ∃ e ∈ r.body.tell, p ∈ pairsList e.1 e.2 ∨ p.swap ∈ pairsList e.1 e.2

/-- **The determined unknowns of a rule**: those bound by take and read patterns, and those of one side of a
pair of a tell whose other side has only determined unknowns. -/
inductive Determined (r : SRule) : ℕ → Prop
  | bound {x : ℕ} : Bound r x → Determined r x
  | told {p : Tm × Tm} {x : ℕ} : TellPair r p → (∀ y ∈ Term.freeVars (σ := rowSig) p.2, Determined r y) →
      x ∈ Term.freeVars (σ := rowSig) p.1 → Determined r x

/-- **The determined fragment**: no collect pattern, and every unknown of a tell, an equation guard, a positive
query, a count and a made row is determined. -/
def RangeRestrictedDetermined (r : SRule) : Prop :=
  r.collect = [] ∧ ∀ t ∈ boundWritten r, ∀ x ∈ Term.freeVars (σ := rowSig) t, Determined r x

section Fragment

variable {r : SRule} (fragment : RangeRestrictedDetermined r)
include fragment

theorem RangeRestrictedDetermined.tell_left {e : Tm × Tm} (member : e ∈ r.body.tell) :
    ∀ x ∈ Term.freeVars (σ := rowSig) e.1, Determined r x :=
  fragment.2 _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map_of_mem member))))

theorem RangeRestrictedDetermined.tell_right {e : Tm × Tm} (member : e ∈ r.body.tell) :
    ∀ x ∈ Term.freeVars (σ := rowSig) e.2, Determined r x :=
  fragment.2 _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map_of_mem member))))

theorem RangeRestrictedDetermined.check {c : Check Tm} (member : c ∈ r.body.checks) {t : Tm}
    (inside : t ∈ boundTerms c) : ∀ x ∈ Term.freeVars (σ := rowSig) t, Determined r x :=
  fragment.2 _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, member, inside⟩)))

theorem RangeRestrictedDetermined.produce {t : Tm} (member : t ∈ r.body.produce) :
    ∀ x ∈ Term.freeVars (σ := rowSig) t, Determined r x :=
  fragment.2 _ (List.mem_append_right _ member)

/-- Every pair of a tell of the fragment has only determined unknowns. -/
theorem RangeRestrictedDetermined.pair {p : Tm × Tm} (pair : TellPair r p) :
    (∀ x ∈ Term.freeVars (σ := rowSig) p.1, Determined r x) ∧
      ∀ x ∈ Term.freeVars (σ := rowSig) p.2, Determined r x := by
  obtain ⟨e, inTell, direct | swapped⟩ := pair
  · obtain ⟨left, right⟩ := vars_pairsList e.1 e.2 p direct
    exact ⟨fun x vars => fragment.tell_left inTell x (vars_of_mem_unknowns _ (left x (mem_unknowns _ vars))),
      fun x vars => fragment.tell_right inTell x (vars_of_mem_unknowns _ (right x (mem_unknowns _ vars)))⟩
  · obtain ⟨left, right⟩ := vars_pairsList e.1 e.2 p.swap swapped
    exact ⟨fun x vars => fragment.tell_right inTell x (vars_of_mem_unknowns _ (right x (mem_unknowns _ vars))),
      fun x vars => fragment.tell_left inTell x (vars_of_mem_unknowns _ (left x (mem_unknowns _ vars)))⟩

end Fragment

/-- **Every rule of the tested fragment is in the determined fragment.** -/
theorem determined_of_tested {r : SRule} (tested : RangeRestrictedTested r) : RangeRestrictedDetermined r :=
  ⟨tested.1, fun t member x vars => .bound (tested.2 t member x vars)⟩

/-! ## The fragment, decided -/

/-- One round of the closure: the unknowns of a side of a pair of a tell whose other side is known. -/
def determinedRound (r : SRule) (known : List ℕ) : List ℕ :=
  known ++ r.body.tell.flatMap fun e => (pairsList e.1 e.2).flatMap fun p =>
    (if (unknowns p.2).all (· ∈ known) then unknowns p.1 else []) ++
      (if (unknowns p.1).all (· ∈ known) then unknowns p.2 else [])

/-- The unknowns of the take and read patterns. -/
def boundList (r : SRule) : List ℕ := (r.body.take ++ r.body.read).flatMap unknowns

/-- **The determined unknowns, computed**: as many rounds as the tells have unknowns. -/
def determinedList (r : SRule) : List ℕ :=
  (determinedRound r)^[(r.body.tell.flatMap fun e => unknowns e.1 ++ unknowns e.2).length + 1] (boundList r)

theorem determined_of_round {r : SRule} {known : List ℕ} (sound : ∀ x ∈ known, Determined r x) :
    ∀ x ∈ determinedRound r known, Determined r x := by
  intro x inside
  rcases List.mem_append.mp inside with old | new
  · exact sound x old
  obtain ⟨e, inTell, inPairs⟩ := List.mem_flatMap.mp new
  obtain ⟨p, inPair, chosen⟩ := List.mem_flatMap.mp inPairs
  rcases List.mem_append.mp chosen with left | right
  · split_ifs at left with known₂
    · refine .told (p := p) ⟨e, inTell, Or.inl inPair⟩ (fun y vars => sound y ?_) (vars_of_mem_unknowns _ left)
      exact List.all_eq_true.mp known₂ y (mem_unknowns _ vars) |> of_decide_eq_true
    · exact absurd left List.not_mem_nil
  · split_ifs at right with known₁
    · refine .told (p := p.swap) ⟨e, inTell, Or.inr inPair⟩ (fun y vars => sound y ?_) (vars_of_mem_unknowns _ right)
      exact List.all_eq_true.mp known₁ y (mem_unknowns _ vars) |> of_decide_eq_true
    · exact absurd right List.not_mem_nil

theorem determined_of_determinedList {r : SRule} {x : ℕ} (inside : x ∈ determinedList r) : Determined r x := by
  have base : ∀ y ∈ boundList r, Determined r y := by
    intro y member
    obtain ⟨t, inPatterns, inUnknowns⟩ := List.mem_flatMap.mp member
    exact .bound ⟨t, inPatterns, vars_of_mem_unknowns t inUnknowns⟩
  have iterate : ∀ k : ℕ, ∀ y ∈ (determinedRound r)^[k] (boundList r), Determined r y := by
    intro k
    induction k with
    | zero => exact base
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact determined_of_round ih
  exact iterate _ x inside

/-- **The determined fragment, decided** (soundly): no collect pattern, and every unknown of a written term is
computed determined. -/
def determinedFragment (r : SRule) : Bool :=
  r.collect.isEmpty && (boundWritten r).all fun t => (unknowns t).all fun x => decide (x ∈ determinedList r)

theorem determinedFragment_sound {r : SRule} (decided : determinedFragment r = true) :
    RangeRestrictedDetermined r := by
  simp only [determinedFragment, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, decide_eq_true_eq]
    at decided
  exact ⟨decided.1, fun t member x vars =>
    determined_of_determinedList (decided.2 t member x (mem_unknowns t vars))⟩

/-! ## Checks and matches with determined unknowns -/

/-- **A check read at a bag**, under a ground instantiation of the rule's unknowns: an absence's own unknowns,
those that are not determined, are read at every value. -/
def DTestHolds (r : SRule) (θ : ℕ → Expr) (bag : Multiset Expr) : Check Tm → Prop
  | .equal l r' => inst θ l = inst θ r'
  | .predicate .any p => inst θ p ∈ bag
  | .predicate .none p => ∀ θ' : ℕ → Expr, (∀ x, Determined r x → θ' x = θ x) → inst θ' p ∉ bag
  | .count p k => bag.count (inst θ p) = k

variable {O : Type uO}

/-- **A match of a rule by occurrences**, its checks read with the determined unknowns. -/
structure DMatches (s : SState O) (rows : O → Expr) (r : SRule) (θ : ℕ → Expr) (taken read : List O) : Prop where
  taken_nodup : taken.Nodup
  taken_present : ∀ o ∈ taken, o ∈ s.present
  read_present : ∀ o ∈ read, o ∈ s.present
  apart : ∀ o ∈ read, o ∉ taken
  takes : r.body.take.map (inst θ) = taken.map rows
  reads : r.body.read.map (inst θ) = read.map rows
  tells : ∀ e ∈ r.body.tell, inst θ e.1 = inst θ e.2
  checks : ∀ c ∈ r.body.checks, DTestHolds r θ (s.present.val.map rows) c

/-! ## Every solution reads the determined unknowns as one row each -/

variable [DecidableEq O] {rules : List SRule}

section Agreement

variable {s : SState O} (g : Firing O E (Program.ofList rules) s.frame)

omit [DecidableEq O] in
/-- A solution that reads every unknown of a term as an instantiation does, reads the opened term as its
instance. -/
theorem written_of_agree {D : ℕ → Prop} {θ : ℕ → Expr} {σ : Subst rowSig}
    (agree : ∀ x, D x → σ.applyTerm (g.opening x) = toTerm (θ x)) {t : Tm}
    (each : ∀ x ∈ t.freeVars, D x) : σ.applyTerm (g.opening.applyTerm t) = toTerm (inst θ t) := by
  exact opened_inst_of_agreement g agree each

omit [DecidableEq O] in
theorem tellPair_solved {σ : Subst rowSig} (solved : A.Models σ (g.information X s)) {p : Tm × Tm}
    (pair : TellPair g.rule p) :
    σ.applyTerm (g.opening.applyTerm p.1) = σ.applyTerm (g.opening.applyTerm p.2) := by
  obtain ⟨e, inTell, inPairs⟩ := pair
  have told : σ.applyTerm (g.opening.applyTerm e.1) = σ.applyTerm (g.opening.applyTerm e.2) :=
    g.tell_solved (b := PUnit.unit) (e := (g.opening.applyTerm e.1, g.opening.applyTerm e.2)) solved
      (List.mem_map_of_mem (f := fun pair => (g.opening.applyTerm pair.1, g.opening.applyTerm pair.2)) inTell)
  rw [← Subst.applyTerm_comp, ← Subst.applyTerm_comp] at told
  rw [← Subst.applyTerm_comp, ← Subst.applyTerm_comp]
  rcases inPairs with direct | swapped
  · exact pairsList_sound _ e.1 e.2 told p direct
  · exact (pairsList_sound _ e.1 e.2 told p.swap swapped).symm

omit [DecidableEq O] in
/-- **One solution reads every determined unknown as a ground row**, its own ground part. -/
theorem ground_determined {σ : Subst rowSig} (solved : A.Models σ (g.information X s))
    (agreeBound : ∀ x, Bound g.rule x → σ.applyTerm (g.opening x) = toTerm (groundPart (σ ∘ₛ g.opening) x)) :
    ∀ x, Determined g.rule x → σ.applyTerm (g.opening x) = toTerm (groundPart (σ ∘ₛ g.opening) x) := by
  intro x determined
  induction determined with
  | bound bound => exact agreeBound _ bound
  | @told p x pair _ vars ih =>
      have other := written_of_agree g (D := fun y => y ∈ Term.freeVars (σ := rowSig) p.2) (t := p.2)
        (fun y inside => ih y inside) (fun y inside => inside)
      have equal := (tellPair_solved g solved pair).trans other
      rw [← Subst.applyTerm_comp] at equal
      exact (inst_groundPart _ _ _ equal).2 _ vars

omit [DecidableEq O] in
/-- **Every solution reads every determined unknown as the instantiation does**, when the instantiation solves
the pairs of the tells. -/
theorem agree_determined {θ : ℕ → Expr} {σ : Subst rowSig} (solved : A.Models σ (g.information X s))
    (agreeBound : ∀ x, Bound g.rule x → σ.applyTerm (g.opening x) = toTerm (θ x))
    (pairs : ∀ p, TellPair g.rule p → inst θ p.1 = inst θ p.2) :
    ∀ x, Determined g.rule x → σ.applyTerm (g.opening x) = toTerm (θ x) := by
  intro x determined
  induction determined with
  | bound bound => exact agreeBound _ bound
  | @told p x pair _ vars ih =>
      have other := written_of_agree g (D := fun y => y ∈ Term.freeVars (σ := rowSig) p.2) (t := p.2)
        (fun y inside => ih y inside) (fun y inside => inside)
      have equal := (tellPair_solved g solved pair).trans other
      rw [← pairs _ pair, ← applyTerm_lift, ← Subst.applyTerm_comp] at equal
      exact agree_of_applyTerm_eq _ equal _ vars

omit [DecidableEq O] in
theorem matchesAt_eq_filter_by {rows : O → Expr} (reads : Reads s rows) {σ : Subst rowSig}
    (solved : A.Models σ (g.information X s)) {D : ℕ → Prop} {θ : ℕ → Expr}
    (agree : ∀ x, D x → σ.applyTerm (g.opening x) = toTerm (θ x)) {p : Tm} (each : ∀ x ∈ p.freeVars, D x) :
    matchesAt X (b := PUnit.unit) σ (g.row X s) s.present (g.opening.applyTerm p) =
      s.present.filter fun o => inst θ p = rows o := by
  exact matching_occurrences_eq_filter g reads solved agree each

/-- The result of an admitted firing reads as the rows after it, when the made rows use only unknowns on which
every solution agrees with the instantiation. -/
theorem result_reads_by {rows : O → Expr} (reads : Reads s rows) (admitted : (schematicStep O rules).Admits (s := s) g)
    (θ : ℕ → Expr) {D : ℕ → Prop} (produceIn : ∀ p ∈ g.rule.body.produce, ∀ x ∈ Term.freeVars (σ := rowSig) p, D x)
    (agree : ∀ σ : Subst rowSig, A.Models σ (g.information X s) → ∀ x, D x → σ.applyTerm (g.opening x) = toTerm (θ x)) :
    Reads ((schematicStep O rules).result g admitted)
      (rowsAfter rows g.selection.made (g.rule.body.produce.map (inst θ))) := by
  exact result_reads_of_agreement g reads admitted θ produceIn agree

end Agreement

/-! ## An admitted firing is a match -/

/-- **An admitted firing of a rule of the determined fragment, at a state that reads as rows, is a match by
occurrences**, whose checks hold at the entry bag, and its result reads as the rows after it. -/
theorem dmatches_of_admitted {s : SState O} {rows : O → Expr} (reads : Reads s rows)
    (g : Firing O E (Program.ofList rules) s.frame) (fragmentRule : RangeRestrictedDetermined g.rule)
    (admitted : (schematicStep O rules).Admits (s := s) g) :
    ∃ θ : ℕ → Expr, DMatches s rows g.rule θ g.selection.taken g.selection.read ∧
      Reads ((schematicStep O rules).result g admitted)
        (rowsAfter rows g.selection.made (g.rule.body.produce.map (inst θ))) := by
  obtain ⟨-, ⟨takenNodup, -, takeLength, readLength, -, -⟩, enabled, solvable, -, -⟩ :=
    (admits_iff g).mp admitted
  obtain ⟨σ, solved⟩ := (Frames.ofSubstitution_solvable_iff A _).mp solvable
  let θ := groundPart (σ ∘ₛ g.opening)
  obtain ⟨takenPresent, readPresent, takesMatch, readsMatch⟩ :=
    selected_occurrence_reads g reads admitted solved
  have agreeBound : ∀ σ' : Subst rowSig, A.Models σ' (g.information X s) →
      ∀ x, Bound g.rule x → σ'.applyTerm (g.opening x) = toTerm (θ x) := fun σ' solved' =>
    agree_of_reads reads g θ takeLength readLength takenPresent readPresent takesMatch readsMatch solved'
  have groundσ := ground_determined g solved (agreeBound σ solved)
  have writesσ : ∀ t : Tm, (∀ x ∈ t.freeVars, Determined g.rule x) →
      σ.applyTerm (g.opening.applyTerm t) = toTerm (inst θ t) := fun t each => written_of_agree g groundσ each
  have pairs : ∀ p, TellPair g.rule p → inst θ p.1 = inst θ p.2 := by
    intro p pair
    obtain ⟨left, right⟩ := fragmentRule.pair pair
    have equal := tellPair_solved g solved pair
    rw [writesσ p.1 left, writesσ p.2 right] at equal
    exact toTerm_injective equal
  have agree : ∀ σ' : Subst rowSig, A.Models σ' (g.information X s) →
      ∀ x, Determined g.rule x → σ'.applyTerm (g.opening x) = toTerm (θ x) := fun σ' solved' =>
    agree_determined g solved' (agreeBound σ' solved') pairs
  have writes : ∀ σ' : Subst rowSig, A.Models σ' (g.information X s) → ∀ t : Tm,
      (∀ x ∈ t.freeVars, Determined g.rule x) → σ'.applyTerm (g.opening.applyTerm t) = toTerm (inst θ t) :=
    fun σ' solved' t each => written_of_agree g (agree σ' solved') each
  have tells : ∀ e ∈ g.rule.body.tell, inst θ e.1 = inst θ e.2 := by
    intro e member
    have equal : σ.applyTerm (g.opening.applyTerm e.1) = σ.applyTerm (g.opening.applyTerm e.2) :=
      g.tell_solved (b := PUnit.unit) (e := (g.opening.applyTerm e.1, g.opening.applyTerm e.2)) solved
        (List.mem_map_of_mem (f := fun pair => (g.opening.applyTerm pair.1, g.opening.applyTerm pair.2)) member)
    rw [writes σ solved e.1 (fragmentRule.tell_left member), writes σ solved e.2 (fragmentRule.tell_right member)]
      at equal
    exact toTerm_injective equal
  refine ⟨θ, ⟨takenNodup, takenPresent, readPresent, fun o inRead inTaken => Finset.disjoint_left.mp
      enabled.apart (List.mem_toFinset.mpr inTaken) (List.mem_toFinset.mpr inRead),
    map_eq_map_of_zip takeLength takesMatch, map_eq_map_of_zip readLength readsMatch, tells, ?_⟩,
    result_reads_by g reads admitted θ (fun p member => fragmentRule.produce member) agree⟩
  intro c member
  change TestHoldsOn (Determined g.rule) θ (s.present.val.map rows) c
  exact checks_of_occurrence_reads g reads admitted solved (D := Determined g.rule) (fun _ h => .bound h)
    fragmentRule.2 (agree σ solved) tells c member

/-! ## A match is an admitted firing -/

/-- **Every match by occurrences of a rule of the determined fragment is an admitted firing**: with the opening
that renames the rule's unknowns beyond a bound at least `stateBound s`, and fresh distinct made identities. Its
result reads as the rows after it. -/
theorem admitted_of_dmatches {s : SState O} {rows : O → Expr} (reads : Reads s rows) {r : SRule}
    (member : (Program.ofList rules).Occurrences r) (fragmentRule : RangeRestrictedDetermined r)
    {θ : ℕ → Expr} {taken read : List O}
    (matched : DMatches s rows r θ taken read) {N : ℕ} (beyond : stateBound s ≤ N) {made : List O}
    (madeNodup : made.Nodup) (madeLength : made.length = r.body.produce.length)
    (madeFresh : ∀ o ∈ made, o ∉ s.present) :
    ∃ admitted : (schematicStep O rules).Admits (s := s)
        (⟨r, member, PUnit.unit, shift N, ⟨taken, read, made⟩, []⟩ : Firing O E (Program.ofList rules) s.frame),
      Reads ((schematicStep O rules).result _ admitted) (rowsAfter rows made (r.body.produce.map (inst θ))) := by
  let g : Firing O E (Program.ofList rules) s.frame := ⟨r, member, PUnit.unit, shift N, ⟨taken, read, made⟩, []⟩
  have takeLength : r.body.take.length = taken.length := by
    rw [← List.length_map (f := inst θ), matched.takes, List.length_map]
  have readLength : r.body.read.length = read.length := by
    rw [← List.length_map (f := inst θ), matched.reads, List.length_map]
  have takesMatch : ∀ x ∈ r.body.take.zip taken, inst θ x.1 = rows x.2 := pairs_of_map_eq matched.takes
  have readsMatch : ∀ x ∈ r.body.read.zip read, inst θ x.1 = rows x.2 := pairs_of_map_eq matched.reads
  have pairs : ∀ p, TellPair g.rule p → inst θ p.1 = inst θ p.2 := by
    rintro p ⟨e, inTell, direct | swapped⟩
    · have equal : (lift θ).applyTerm e.1 = (lift θ).applyTerm e.2 := by
        rw [applyTerm_lift, applyTerm_lift, matched.tells e inTell]
      have paired := pairsList_sound _ e.1 e.2 equal p direct
      rw [applyTerm_lift, applyTerm_lift] at paired
      exact toTerm_injective paired
    · have equal : (lift θ).applyTerm e.1 = (lift θ).applyTerm e.2 := by
        rw [applyTerm_lift, applyTerm_lift, matched.tells e inTell]
      have paired := pairsList_sound _ e.1 e.2 equal p.swap swapped
      rw [applyTerm_lift, applyTerm_lift] at paired
      exact (toTerm_injective paired).symm
  have agree : ∀ σ' : Subst rowSig, A.Models σ' (g.information X s) →
      ∀ x, Determined g.rule x → σ'.applyTerm (g.opening x) = toTerm (θ x) := fun σ' solved' =>
    agree_determined g solved' (agree_of_reads reads g θ takeLength readLength matched.taken_present
      matched.read_present takesMatch readsMatch solved') pairs
  obtain ⟨σ, solved⟩ := solution_of_occurrence_match g reads beyond rfl θ
    matched.taken_present matched.read_present takesMatch readsMatch matched.tells
  have checksHold := entails_checks_of_agreement g reads (D := Determined g.rule)
    fragmentRule.2 agree (fun c inside => matched.checks c inside)
  have admitted : (schematicStep O rules).Admits (s := s) g := by
    refine (admits_iff g).mpr ⟨shift_fresh_of_le g beyond rfl, ⟨matched.taken_nodup, madeNodup, takeLength,
      readLength, madeLength.symm, by show r.collect.length = 0; rw [fragmentRule.1]; rfl⟩, ?_,
      (Frames.ofSubstitution_solvable_iff A _).mpr ⟨σ, solved⟩, checksHold, ?_⟩
    · exact ⟨fun o inside => matched.taken_present o (List.mem_toFinset.mp inside),
        fun o inside => matched.read_present o (List.mem_toFinset.mp inside),
        Finset.disjoint_left.mpr fun o taking reading =>
          matched.apart o (List.mem_toFinset.mp reading) (List.mem_toFinset.mp taking),
        Finset.disjoint_left.mpr fun o inside present => madeFresh o (List.mem_toFinset.mp inside) present,
        fun query inside => by simp [Selection.commit] at inside⟩
    · intro q inside
      have none : (g.collectOpened X).zip g.seen = [] := by
        simp [Firing.collectOpened, g, fragmentRule.1]
      rw [none] at inside
      exact absurd inside List.not_mem_nil
  exact ⟨admitted, result_reads_by g reads admitted θ (fun p inside => fragmentRule.produce inside) agree⟩

/-! ## On bags -/

/-- **One rewrite of a bag by a rule of the list**, its checks read with the determined unknowns. -/
def DRewrites (rules : List SRule) (bag bag' : Multiset Expr) : Prop :=
  ∃ r ∈ rules, ∃ (θ : ℕ → Expr) (rest : Multiset Expr),
    (r.body.take.map (inst θ) : Multiset Expr) + rest = bag ∧
    (∀ q ∈ r.body.read, inst θ q ∈ rest) ∧
    (∀ e ∈ r.body.tell, inst θ e.1 = inst θ e.2) ∧
    (∀ c ∈ r.body.checks, DTestHolds r θ bag c) ∧
    bag' = (r.body.produce.map (inst θ) : Multiset Expr) + rest

/-- **An admitted firing at a state that reads as a bag is one rewrite of the bag**, and its result reads as the
rewritten bag. -/
theorem readsBag_backward_determined {s : SState O} {bag : Multiset Expr} (reads : ReadsBag s bag)
    (g : Firing O E (Program.ofList rules) s.frame) (fragmentRule : RangeRestrictedDetermined g.rule)
    (admitted : (schematicStep O rules).Admits (s := s) g) :
    ∃ bag', DRewrites rules bag bag' ∧ ReadsBag ((schematicStep O rules).result g admitted) bag' := by
  obtain ⟨rows, reads, rfl⟩ := reads
  obtain ⟨θ, matched, after⟩ := dmatches_of_admitted reads g fragmentRule admitted
  obtain ⟨-, ⟨takenNodup, madeNodup, -, readLength, produceLength, -⟩, enabled, -⟩ :=
    (admits_iff g).mp admitted
  have lengths : g.selection.made.length = (g.rule.body.produce.map (inst θ)).length := by
    rw [List.length_map]
    exact produceLength.symm
  refine ⟨_, ⟨g.rule, Program.mem_ofList.mp g.member, θ, (s.present \ g.selection.taken.toFinset).val.map rows,
    ?_, ?_,
    matched.tells, matched.checks, rfl⟩, ⟨_, after,
      (bag_after s.present rows g.selection madeNodup lengths enabled.fresh).trans (add_comm _ _)⟩⟩
  · have whole := bagOf_split rows (C := ⟨[], s.present⟩) takenNodup enabled.taken_subset
    rw [matched.takes]
    exact whole.symm
  · intro q member
    obtain ⟨o, inside⟩ := exists_zip_of_mem readLength member
    have rowOf : inst θ q = rows o := pairs_of_map_eq matched.reads (q, o) inside
    rw [rowOf]
    refine Multiset.mem_map_of_mem _ (Finset.mem_val.mpr (Finset.mem_sdiff.mpr ⟨?_, fun taken => ?_⟩))
    · exact enabled.kept_subset (List.mem_toFinset.mpr (List.of_mem_zip inside).2)
    · exact Finset.disjoint_left.mp enabled.apart taken (List.mem_toFinset.mpr (List.of_mem_zip inside).2)

/-- **Every rewrite of the bag is an admitted firing whose result reads as the rewritten bag**, when identities
are infinitely many and the rules are in the determined fragment. -/
theorem readsBag_forward_determined [Infinite O] (fragment : ∀ r ∈ rules, RangeRestrictedDetermined r)
    {s : SState O} {bag bag' : Multiset Expr} (reads : ReadsBag s bag) (rewrites : DRewrites rules bag bag') :
    ∃ (g : Firing O E (Program.ofList rules) s.frame) (admitted : (schematicStep O rules).Admits (s := s) g),
      ReadsBag ((schematicStep O rules).result g admitted) bag' := by
  obtain ⟨rows, reads, rfl⟩ := reads
  obtain ⟨r, member, θ, rest, split, readsIn, tells, checks, rfl⟩ := rewrites
  obtain ⟨taken, takenNodup, takenIn, takenRows⟩ := exists_taken rows (r.body.take.map (inst θ)) s.present
    (show ((r.body.take.map (inst θ) : List Expr) : Multiset Expr) ≤ s.present.val.map rows from
      (le_add_right le_rfl).trans_eq split)
  have takenSub : taken.toFinset ⊆ s.present := fun o inside => takenIn o (List.mem_toFinset.mp inside)
  have restEq : rest = (s.present \ taken.toFinset).val.map rows := by
    have whole := bagOf_split rows (C := ⟨[], s.present⟩) takenNodup takenSub
    rw [takenRows] at whole
    exact add_left_cancel (split.trans whole)
  obtain ⟨read, readIn, readRows⟩ := exists_read rows (r.body.read.map (inst θ)) (s.present \ taken.toFinset)
    (fun x inside => by
      obtain ⟨q, inRead, rfl⟩ := List.mem_map.mp inside
      rw [← restEq]
      exact readsIn q inRead)
  obtain ⟨made, madeNodup, madeLength, madeFresh⟩ := exists_fresh s.present r.body.produce.length
  have matched : DMatches s rows r θ taken read :=
    ⟨takenNodup, takenIn, fun o inside => (Finset.mem_sdiff.mp (readIn o inside)).1,
      fun o inside taking => (Finset.mem_sdiff.mp (readIn o inside)).2 (List.mem_toFinset.mpr taking),
      takenRows.symm, readRows.symm, tells, checks⟩
  obtain ⟨site⟩ := Program.exists_occurrence_ofList member
  obtain ⟨admitted, after⟩ := admitted_of_dmatches reads site (fragment r member) matched le_rfl madeNodup
    madeLength madeFresh
  have lengths : made.length = (r.body.produce.map (inst θ)).length := by
    rw [List.length_map]
    exact madeLength
  have fresh : Disjoint made.toFinset s.present :=
    Finset.disjoint_left.mpr fun o inside present => madeFresh o (List.mem_toFinset.mp inside) present
  refine ⟨_, admitted, _, after, ?_⟩
  rw [restEq]
  exact (bag_after s.present rows ⟨taken, read, made⟩ madeNodup lengths fresh).trans (add_comm _ _)

/-- **No firing is admitted exactly when the bag has no rewrite.** -/
theorem stuck_iff_determined [Infinite O] (fragment : ∀ r ∈ rules, RangeRestrictedDetermined r)
    {s : SState O} {bag : Multiset Expr} (reads : ReadsBag s bag) :
    (∀ g : Firing O E (Program.ofList rules) s.frame, ¬ (schematicStep O rules).Admits (s := s) g) ↔
      ∀ bag', ¬ DRewrites rules bag bag' := by
  constructor
  · intro stuck bag' rewrites
    obtain ⟨g, admitted, -⟩ := readsBag_forward_determined fragment reads rewrites
    exact stuck g admitted
  · intro none g admitted
    obtain ⟨bag', rewrites, -⟩ := readsBag_backward_determined reads g (fragment g.rule (Program.mem_ofList.mp g.member)) admitted
    exact none bag' rewrites

#print axioms pairsList_sound
#print axioms determinedFragment_sound
#print axioms determined_of_tested
#print axioms ground_determined
#print axioms agree_determined
#print axioms dmatches_of_admitted
#print axioms admitted_of_dmatches
#print axioms readsBag_backward_determined
#print axioms readsBag_forward_determined
#print axioms stuck_iff_determined

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines
