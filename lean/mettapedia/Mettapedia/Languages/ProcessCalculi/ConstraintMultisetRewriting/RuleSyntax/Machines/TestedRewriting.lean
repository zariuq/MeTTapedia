module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines.Rewriting
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines.TermRewriting

/-!
# Rewriting by matching, with absences and counts read at the entry bag

`Machines.Rewriting` reads the step on states that read as bags of rows as rewriting by matching, for rules
whose checks are equation guards. A rule may also ask that no row matches a pattern (an absence), that some
row does (a positive query), or how many rows match one (a count). The step asks every check at every
solution of the firing's information, of the present rows of the entry state, taken rows included
(`checkHolds`). This module states that reading on bags.

## Checks at a bag (`TestHolds`)

Under a ground instantiation `θ` of the rule's unknowns, at a bag:

* an equation guard holds when the instances of its sides are one row;
* a positive query `any p` holds when the instance of `p` is a row of the bag;
* an absence `none p` holds when no instance of `p` that agrees with `θ` on the unknowns bound by
  matching is a row of the bag: the absence's own unknowns are read at every value;
* a count `count p k` holds when the instance of `p` occurs `k` times in the bag.

The bag is the entry bag, the taken rows included.

## The fragment (`RangeRestrictedTested`)

No collect pattern, and every unknown of a tell, an equation guard, a positive query, a count and a made
row is bound by matching. An absence may have unknowns of its own, as `(absent (cell $h $j $w))` does. Every
range-restricted positive rule is in it (`rangeRestrictedTested_of_positive`).

## The correspondence

* `matches_of_admitted`: an admitted firing at a state that reads as rows is a match by occurrences
  (`Matches`) whose checks hold at the entry bag, and its result reads as the rows after it.
* `admitted_of_matches`: conversely every match by occurrences is an admitted firing, with an opening
  that renames the rule's unknowns beyond every unknown the state mentions (any bound at least
  `stateBound`) and fresh made identities, with the same result.
* `readsBag_backward_tested`, `readsBag_forward_tested`: the same on bags (`TestedRewrites`), one rewrite
  for one firing in each direction; `stuck_iff_tested`: no firing is admitted exactly when the bag has no
  rewrite.

An absence's own unknowns are where the fresh opening is used in the first direction: a solution that sends
them to any value is realized beside the solution of the state (`Firing.Fresh`), so an absence that holds at
every solution holds of every value.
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

/-! ## The fragment -/

/-- The terms of a check whose unknowns are bound by matching in the fragment: all but an absence's. -/
def boundTerms : Check Tm → List Tm
  | .equal l r => [l, r]
  | .predicate .any p => [p]
  | .predicate .none _ => []
  | .count p _ => [p]

/-- The terms of a rule whose unknowns are bound by matching in the fragment: its tells, its checks other
than absences, and its made rows. -/
def boundWritten (r : SRule) : List Tm :=
  r.body.tell.map Prod.fst ++ r.body.tell.map Prod.snd ++ r.body.checks.flatMap boundTerms ++ r.body.produce

/-- **The tested fragment**: no collect pattern, and every unknown of a tell, an equation guard, a positive
query, a count and a made row is bound by matching. -/
def RangeRestrictedTested (r : SRule) : Prop :=
  r.collect = [] ∧ ∀ t ∈ boundWritten r, ∀ x ∈ Term.freeVars (σ := rowSig) t, Bound r x

instance (r : SRule) : Decidable (RangeRestrictedTested r) := by
  unfold RangeRestrictedTested
  infer_instance

section Fragment

variable {r : SRule} (fragment : RangeRestrictedTested r)
include fragment

theorem RangeRestrictedTested.tell_left {e : Tm × Tm} (member : e ∈ r.body.tell) :
    ∀ x ∈ Term.freeVars (σ := rowSig) e.1, Bound r x :=
  fragment.2 _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map_of_mem member))))

theorem RangeRestrictedTested.tell_right {e : Tm × Tm} (member : e ∈ r.body.tell) :
    ∀ x ∈ Term.freeVars (σ := rowSig) e.2, Bound r x :=
  fragment.2 _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map_of_mem member))))

theorem RangeRestrictedTested.check {c : Check Tm} (member : c ∈ r.body.checks) {t : Tm}
    (inside : t ∈ boundTerms c) : ∀ x ∈ Term.freeVars (σ := rowSig) t, Bound r x :=
  fragment.2 _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, member, inside⟩)))

theorem RangeRestrictedTested.produce {t : Tm} (member : t ∈ r.body.produce) :
    ∀ x ∈ Term.freeVars (σ := rowSig) t, Bound r x :=
  fragment.2 _ (List.mem_append_right _ member)

end Fragment

/-- **The tested fragment, decided** through the unknowns of the terms (`unknowns`). -/
def testedFragment (r : SRule) : Bool :=
  r.collect.isEmpty && (boundWritten r).all fun t =>
    (unknowns t).all fun x => (r.body.take ++ r.body.read).any fun p => decide (x ∈ unknowns p)

theorem testedFragment_iff (r : SRule) : testedFragment r = true ↔ RangeRestrictedTested r := by
  simp only [testedFragment, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨empty, each⟩
    refine ⟨empty, fun t member x vars => ?_⟩
    obtain ⟨p, inside, has⟩ := each t member x (mem_unknowns t vars)
    exact ⟨p, inside, vars_of_mem_unknowns p has⟩
  · rintro ⟨empty, each⟩
    refine ⟨empty, fun t member x has => ?_⟩
    obtain ⟨p, inside, vars⟩ := each t member x (vars_of_mem_unknowns t has)
    exact ⟨p, inside, mem_unknowns p vars⟩

/-- **Every range-restricted positive rule is in the tested fragment.** -/
theorem rangeRestrictedTested_of_positive {r : SRule} (positive : RangeRestrictedPositive r) :
    RangeRestrictedTested r := by
  refine ⟨positive.1, fun t member x vars => positive.2.2 t ?_ x vars⟩
  simp only [boundWritten, List.mem_append, List.mem_flatMap] at member
  simp only [written, List.mem_append, List.mem_flatMap]
  rcases member with ((first | second) | ⟨c, inChecks, inside⟩) | made
  · exact Or.inl (Or.inl (Or.inl first))
  · exact Or.inl (Or.inl (Or.inr second))
  · refine Or.inl (Or.inr ⟨c, inChecks, ?_⟩)
    cases c with
    | equal l r' => exact inside
    | predicate q p => cases q <;> simp_all [boundTerms, checkTerms]
    | count p k => exact inside
  · exact Or.inr made

/-- A pattern a rule takes or reads binds its unknowns. -/
theorem bound_of_take {r : SRule} {p : Tm} (member : p ∈ r.body.take) :
    ∀ x ∈ Term.freeVars (σ := rowSig) p, Bound r x :=
  fun _ vars => ⟨p, List.mem_append_left _ member, vars⟩

theorem bound_of_read {r : SRule} {p : Tm} (member : p ∈ r.body.read) :
    ∀ x ∈ Term.freeVars (σ := rowSig) p, Bound r x :=
  fun _ vars => ⟨p, List.mem_append_right _ member, vars⟩

/-! ## Checks at a bag -/

/-- Check truth at the entry bag relative to the unknowns fixed by the firing's information. -/
def TestHoldsOn (D : ℕ → Prop) (θ : ℕ → Expr) (bag : Multiset Expr) : Check Tm → Prop
  | .equal l r => inst θ l = inst θ r
  | .predicate .any p => inst θ p ∈ bag
  | .predicate .none p => ∀ θ' : ℕ → Expr, (∀ x, D x → θ' x = θ x) → inst θ' p ∉ bag
  | .count p k => bag.count (inst θ p) = k

/-- **A check read at a bag**, under a ground instantiation of the rule's unknowns. An absence's own
unknowns are read at every value. -/
def TestHolds (r : SRule) (θ : ℕ → Expr) (bag : Multiset Expr) : Check Tm → Prop
  | .equal l r' => inst θ l = inst θ r'
  | .predicate .any p => inst θ p ∈ bag
  | .predicate .none p => ∀ θ' : ℕ → Expr, (∀ x, Bound r x → θ' x = θ x) → inst θ' p ∉ bag
  | .count p k => bag.count (inst θ p) = k

/-- An absence whose pattern is within the bound unknowns asks that its instance is not a row. -/
theorem testHolds_none_of_bound {r : SRule} {θ : ℕ → Expr} {bag : Multiset Expr} {p : Tm}
    (bound : ∀ x ∈ Term.freeVars (σ := rowSig) p, Bound r x) :
    TestHolds r θ bag (.predicate .none p) ↔ inst θ p ∉ bag := by
  constructor
  · exact fun holds => holds θ fun _ _ => rfl
  · intro absent θ' agree inside
    rw [inst_congr p fun x vars => agree x (bound x vars)] at inside
    exact absent inside

/-! ## Matches by occurrences -/

variable {O : Type uO}

/-- **A match of a rule by occurrences** at a state whose present identities carry the given rows: distinct
taken occurrences and read occurrences, all present, none read and taken; the instances of the take and read
patterns are the rows of the selected occurrences; the tells hold; every check holds at the entry bag. -/
structure Matches (s : SState O) (rows : O → Expr) (r : SRule) (θ : ℕ → Expr) (taken read : List O) :
    Prop where
  taken_nodup : taken.Nodup
  taken_present : ∀ o ∈ taken, o ∈ s.present
  read_present : ∀ o ∈ read, o ∈ s.present
  apart : ∀ o ∈ read, o ∉ taken
  takes : r.body.take.map (inst θ) = taken.map rows
  reads : r.body.read.map (inst θ) = read.map rows
  tells : ∀ e ∈ r.body.tell, inst θ e.1 = inst θ e.2
  checks : ∀ c ∈ r.body.checks, TestHolds r θ (s.present.val.map rows) c

/-- **Two instantiations of one match agree on every bound unknown**: matching determines them there. -/
theorem Matches.agree {s : SState O} {rows : O → Expr} {r : SRule} {θ θ' : ℕ → Expr} {taken read : List O}
    (first : Matches s rows r θ taken read) (second : Matches s rows r θ' taken read) :
    ∀ x, Bound r x → θ x = θ' x := by
  rintro x ⟨p, member, vars⟩
  have same : ∀ {patterns : List Tm} {selected : List O}, patterns.map (inst θ) = selected.map rows →
      patterns.map (inst θ') = selected.map rows → p ∈ patterns → inst θ p = inst θ' p := by
    intro patterns selected one two inside
    have equal := one.trans two.symm
    rw [List.map_eq_map_iff] at equal
    exact equal p inside
  rcases List.mem_append.mp member with taken' | read'
  · exact agree_of_inst_eq p (same first.takes second.takes taken') x vars
  · exact agree_of_inst_eq p (same first.reads second.reads read') x vars

/-! ## Helpers at one frame -/

/-- The present rows a pattern's instance matches, counted, is the multiplicity of the instance. -/
theorem card_filter_eq_count (W : Finset O) (rows : O → Expr) (e : Expr) :
    (W.filter fun o => e = rows o).card = (W.val.map rows).count e := by
  rw [Multiset.count_map]
  rfl

theorem mem_terms_of_take {r : SRule} {p : Tm} (member : p ∈ r.body.take) : p ∈ r.terms := by
  unfold Rule.terms
  simp [member]

theorem mem_terms_of_read {r : SRule} {p : Tm} (member : p ∈ r.body.read) : p ∈ r.terms := by
  unfold Rule.terms
  simp [member]

theorem mem_terms_of_tell_left {r : SRule} {e : Tm × Tm} (member : e ∈ r.body.tell) : e.1 ∈ r.terms := by
  have inside : e.1 ∈ r.body.tell.map Prod.fst := List.mem_map_of_mem member
  unfold Rule.terms
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr inside))))

theorem mem_terms_of_tell_right {r : SRule} {e : Tm × Tm} (member : e ∈ r.body.tell) : e.2 ∈ r.terms := by
  have inside : e.2 ∈ r.body.tell.map Prod.snd := List.mem_map_of_mem member
  unfold Rule.terms
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr inside)))

theorem mem_terms_of_check {r : SRule} {c : Check Tm} (member : c ∈ r.body.checks) {t : Tm}
    (inside : t ∈ checkTerms c) : t ∈ r.terms := by
  have listed : t ∈ r.body.checks.flatMap checkTerms := List.mem_flatMap.mpr ⟨c, member, inside⟩
  unfold Rule.terms
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inr listed))

variable [DecidableEq O] {rules : List SRule}

omit [DecidableEq O] in
/-- **Renaming the rule's unknowns beyond `stateBound s` is a fresh opening**, for every bound at least it. -/
theorem shift_fresh_of_le {s : SState O} (g : Firing O E (Program.ofList rules) s.frame) {N : ℕ}
    (beyond : stateBound s ≤ N) (opening : g.opening = shift N) : g.Fresh X s := by
  intro b (g' : Subst rowSig) (h : Subst rowSig)
  let u : Subst rowSig := fun v => if N ≤ v then h (v - N) else g' v
  refine ⟨u, ?_, ?_⟩
  · intro t mentioned
    show Subst.applyTerm u (Subst.applyTerm (Subst.id rowSig) t) = g'.applyTerm t
    rw [Subst.applyTerm_id]
    exact Subst.applyTerm_congr fun v vars =>
      ite_eq_right (Nat.not_le.mpr (lt_of_lt_of_le (lt_stateBound mentioned vars) beyond))
  · intro t _
    show Subst.applyTerm u (Subst.applyTerm g.opening t) = h.applyTerm t
    rw [opening, ← Subst.applyTerm_comp]
    congr 1
    funext x
    show (if N ≤ x + N then h (x + N - N) else g' (x + N)) = h x
    rw [ite_eq_left (Nat.le_add_left _ _), Nat.add_sub_cancel]

private theorem written_check_vars {r : SRule} {D : ℕ → Prop}
    (writtenIn : ∀ t ∈ boundWritten r, ∀ x ∈ t.freeVars, D x)
    {c : Check Tm} (member : c ∈ r.body.checks) {t : Tm} (inside : t ∈ boundTerms c) :
    ∀ x ∈ t.freeVars, D x :=
  writtenIn _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, member, inside⟩)))

section OpeningAgreement

variable {s : SState O} (g : Firing O E (Program.ofList rules) s.frame)

omit [DecidableEq O] in
/-- A solution that reads every unknown of a term as an instantiation does, reads the opened term as its
instance. -/
theorem opened_inst_of_agreement {D : ℕ → Prop} {θ : ℕ → Expr} {σ : Subst rowSig}
    (agree : ∀ x, D x → σ.applyTerm (g.opening x) = toTerm (θ x)) {t : Tm}
    (each : ∀ x ∈ t.freeVars, D x) : σ.applyTerm (g.opening.applyTerm t) = toTerm (inst θ t) := by
  rw [← Subst.applyTerm_comp, ← applyTerm_lift]
  exact Subst.applyTerm_congr fun x vars => agree x (each x vars)

omit [DecidableEq O] in
theorem matching_occurrences_eq_filter {rows : O → Expr} (reads : Reads s rows) {σ : Subst rowSig}
    (solved : A.Models σ (g.information X s)) {D : ℕ → Prop} {θ : ℕ → Expr}
    (agree : ∀ x, D x → σ.applyTerm (g.opening x) = toTerm (θ x)) {p : Tm} (each : ∀ x ∈ p.freeVars, D x) :
    matchesAt X (b := PUnit.unit) σ (g.row X s) s.present (g.opening.applyTerm p) =
      s.present.filter fun o => inst θ p = rows o := by
  ext o
  rw [mem_matchesAt, Finset.mem_filter]
  constructor
  · rintro ⟨present, equation⟩
    refine ⟨present, toTerm_injective ?_⟩
    have equation' : σ.applyTerm (g.opening.applyTerm p) = σ.applyTerm (g.row X s o) := equation
    rw [opened_inst_of_agreement g agree each, row_eq, reads.reads σ (knowledge_of_information g solved) o present]
      at equation'
    exact equation'
  · rintro ⟨present, equation⟩
    refine ⟨present, ?_⟩
    show σ.applyTerm (g.opening.applyTerm p) = σ.applyTerm (g.row X s o)
    rw [opened_inst_of_agreement g agree each, row_eq, reads.reads σ (knowledge_of_information g solved) o present,
      equation]

/-- The result of an admitted firing reads as the rows after it, when the made rows use only unknowns on which
every solution agrees with the instantiation. -/
theorem result_reads_of_agreement {rows : O → Expr} (reads : Reads s rows) (admitted : (schematicStep O rules).Admits (s := s) g)
    (θ : ℕ → Expr) {D : ℕ → Prop} (produceIn : ∀ p ∈ g.rule.body.produce, ∀ x ∈ Term.freeVars (σ := rowSig) p, D x)
    (agree : ∀ σ : Subst rowSig, A.Models σ (g.information X s) → ∀ x, D x → σ.applyTerm (g.opening x) = toTerm (θ x)) :
    Reads ((schematicStep O rules).result g admitted)
      (rowsAfter rows g.selection.made (g.rule.body.produce.map (inst θ))) := by
  obtain ⟨-, ⟨-, -, -, -, produceLength, -⟩, -, solvable, -⟩ := (admits_iff g).mp admitted
  refine ⟨(Frames.ofSubstitution_solvable_iff A _).mp solvable, fun σ solved o present => ?_⟩
  have solved' : A.Models σ (g.information X s) := solved
  have inFire : o ∈ fire s.present (g.selection.commit (T := Unit)) := present
  exact relabel_reads (g.row X s) rows g.opening.applyTerm (inst θ) g.selection.made g.rule.body.produce
    produceLength.symm
    (fun p member => opened_inst_of_agreement g (agree σ solved') (produceIn p member))
    (fun notMade => by
      rcases mem_fire.mp inFire with ⟨inStore, -⟩ | made
      · rw [row_eq]
        exact reads.reads σ (knowledge_of_information g solved') o inStore
      · exact absurd (List.mem_toFinset.mp made) notMade)

/-- A solution of a firing reads the selected take and read occurrences at their entry-state labels. -/
theorem selected_occurrence_reads {rows : O → Expr}
    (reads : Reads s rows) (admitted : (schematicStep O rules).Admits (s := s) g)
    {σ : Subst rowSig} (solved : A.Models σ (g.information X s)) :
    let θ := groundPart (σ.comp g.opening)
    (∀ o ∈ g.selection.taken, o ∈ s.present) ∧
      (∀ o ∈ g.selection.read, o ∈ s.present) ∧
      (∀ x ∈ g.rule.body.take.zip g.selection.taken, inst θ x.1 = rows x.2) ∧
      (∀ x ∈ g.rule.body.read.zip g.selection.read, inst θ x.1 = rows x.2) := by
  obtain ⟨-, -, enabled, -, _, _⟩ := (admits_iff g).mp admitted
  have known := knowledge_of_information g solved
  let θ := groundPart (σ.comp g.opening)
  have takenPresent : ∀ o ∈ g.selection.taken, o ∈ s.present := fun o member =>
    enabled.taken_subset (List.mem_toFinset.mpr member)
  have readPresent : ∀ o ∈ g.selection.read, o ∈ s.present := fun o member =>
    enabled.kept_subset (List.mem_toFinset.mpr member)
  have matchedBy : ∀ {p : Tm} {o : O}, o ∈ s.present →
      σ.applyTerm (g.opening.applyTerm p) = σ.applyTerm (g.row X s o) → inst θ p = rows o := by
    intro p o present equation
    rw [row_eq, reads.reads σ known o present, ← Subst.applyTerm_comp] at equation
    exact (inst_groundPart _ p (rows o) equation).1
  have takesMatch : ∀ x ∈ g.rule.body.take.zip g.selection.taken, inst θ x.1 = rows x.2 := fun x inside =>
    matchedBy (takenPresent x.2 (List.of_mem_zip inside).2)
      (g.take_solved (b := PUnit.unit) solved (mem_zip_map_left inside))
  have readsMatch : ∀ x ∈ g.rule.body.read.zip g.selection.read, inst θ x.1 = rows x.2 := fun x inside =>
    matchedBy (readPresent x.2 (List.of_mem_zip inside).2)
      (g.read_solved (b := PUnit.unit) solved (mem_zip_map_left inside))
  exact ⟨takenPresent, readPresent, takesMatch, readsMatch⟩

/-- A firing reads every admitted check at its entry bag. The fragment supplies the unknowns fixed
by reads and tells. An absence varies the remaining unknowns, using freshness to extend its solution. -/
theorem checks_of_occurrence_reads {rows : O → Expr}
    (reads : Reads s rows) (admitted : (schematicStep O rules).Admits (s := s) g)
    {σ : Subst rowSig} (solved : A.Models σ (g.information X s)) {D : ℕ → Prop}
    (boundIn : ∀ x, Bound g.rule x → D x)
    (writtenIn : ∀ t ∈ boundWritten g.rule, ∀ x ∈ t.freeVars, D x)
    (agree : ∀ x, D x → σ.applyTerm (g.opening x) = toTerm (groundPart (σ.comp g.opening) x))
    (tells : ∀ e ∈ g.rule.body.tell,
      inst (groundPart (σ.comp g.opening)) e.1 = inst (groundPart (σ.comp g.opening)) e.2) :
    ∀ c ∈ g.rule.body.checks, TestHoldsOn D (groundPart (σ.comp g.opening)) (s.present.val.map rows) c := by
  obtain ⟨fresh, -, -, -, checks, -⟩ := (admits_iff g).mp admitted
  have known := knowledge_of_information g solved
  let θ := groundPart (σ.comp g.opening)
  obtain ⟨takenPresent, readPresent, takesMatch, readsMatch⟩ := selected_occurrence_reads g reads admitted solved
  have writes : ∀ t : Tm, (∀ x ∈ t.freeVars, D x) →
      σ.applyTerm (g.opening.applyTerm t) = toTerm (inst θ t) :=
    fun _ each => opened_inst_of_agreement g agree each
  have tellLeftIn {e : Tm × Tm} (member : e ∈ g.rule.body.tell) : ∀ x ∈ e.1.freeVars, D x :=
    writtenIn _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map_of_mem member))))
  have tellRightIn {e : Tm × Tm} (member : e ∈ g.rule.body.tell) : ∀ x ∈ e.2.freeVars, D x :=
    writtenIn _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map_of_mem member))))
  intro c member
  have asked := checks (Check.map g.opening.applyTerm c) (List.mem_map_of_mem member) PUnit.unit σ solved
  cases c with
  | equal l r' =>
      have equal : σ.applyTerm (g.opening.applyTerm l) = σ.applyTerm (g.opening.applyTerm r') := asked
      rw [writes l (written_check_vars writtenIn member (by simp [boundTerms])),
        writes r' (written_check_vars writtenIn member (by simp [boundTerms]))] at equal
      exact toTerm_injective equal
  | predicate q p =>
      cases q with
      | any =>
          obtain ⟨o, present, equation⟩ := asked
          refine Multiset.mem_map.mpr ⟨o, Finset.mem_val.mpr present, ?_⟩
          have equation' : σ.applyTerm (g.opening.applyTerm p) = σ.applyTerm (g.row X s o) := equation
          rw [writes p (written_check_vars writtenIn member (by simp [boundTerms])), row_eq,
            reads.reads σ known o present] at equation'
          exact (toTerm_injective equation').symm
      | none =>
          intro θ' agreeing inBag
          obtain ⟨o, present, rowEq⟩ := Multiset.mem_map.mp inBag
          obtain ⟨u, stateSide, ruleSide⟩ := fresh PUnit.unit σ (lift θ')
          have mentionedLabel : ∀ o' ∈ s.present, u.applyTerm (s.label o') = σ.applyTerm (s.label o') := by
            intro o' present'
            have side : u.applyTerm ((Subst.id rowSig).applyTerm (s.label o')) = σ.applyTerm (s.label o') :=
              stateSide (s.label o') (Or.inr (Or.inr ⟨o', present', rfl⟩))
            rwa [Subst.applyTerm_id] at side
          have opened : ∀ t ∈ g.rule.terms, u.applyTerm (g.opening.applyTerm t) = toTerm (inst θ' t) := by
            intro t inside
            have := ruleSide t inside
            rw [← applyTerm_lift]
            exact this
          have sameOn : ∀ t : Tm, (∀ x ∈ t.freeVars, D x) → inst θ' t = inst θ t :=
            fun t bound => inst_congr t fun x vars => agreeing x (bound x vars)
          have solvedU : A.Models u (g.information X s) := by
            intro e inside
            have knownStore : X.applyStore ((ext A).weaken g.ext) s.knowledge = s.knowledge :=
              Frames.applyStore_id (X := X) s.knowledge
            unfold Firing.information at inside
            rw [knownStore] at inside
            simp only [List.mem_append] at inside
            rcases inside with ((old | taking) | reading) | told
            · show u.applyTerm e.1 = u.applyTerm e.2
              have left : u.applyTerm ((Subst.id rowSig).applyTerm e.1) = σ.applyTerm e.1 :=
                stateSide e.1 (Or.inl (List.mem_map_of_mem old))
              have right : u.applyTerm ((Subst.id rowSig).applyTerm e.2) = σ.applyTerm e.2 :=
                stateSide e.2 (Or.inr (Or.inl (List.mem_map_of_mem old)))
              rw [Subst.applyTerm_id] at left right
              have same : σ.applyTerm e.1 = σ.applyTerm e.2 := known e old
              exact left.trans (same.trans right.symm)
            · obtain ⟨p', o', pair, rfl⟩ := mem_matching g taking
              show u.applyTerm (g.opening.applyTerm p') = u.applyTerm (s.label o')
              have present' := takenPresent o' (List.of_mem_zip pair).2
              rw [opened p' (mem_terms_of_take (List.of_mem_zip pair).1),
                sameOn p' (fun x vars => boundIn x (bound_of_take (List.of_mem_zip pair).1 x vars)), takesMatch _ pair,
                mentionedLabel o' present', reads.reads σ known o' present']
            · obtain ⟨p', o', pair, rfl⟩ := mem_matching g reading
              show u.applyTerm (g.opening.applyTerm p') = u.applyTerm (s.label o')
              have present' := readPresent o' (List.of_mem_zip pair).2
              rw [opened p' (mem_terms_of_read (List.of_mem_zip pair).1),
                sameOn p' (fun x vars => boundIn x (bound_of_read (List.of_mem_zip pair).1 x vars)), readsMatch _ pair,
                mentionedLabel o' present', reads.reads σ known o' present']
            · obtain ⟨pair, inTell, rfl⟩ := List.mem_map.mp told
              show u.applyTerm (g.opening.applyTerm pair.1) = u.applyTerm (g.opening.applyTerm pair.2)
              rw [opened pair.1 (mem_terms_of_tell_left inTell), opened pair.2 (mem_terms_of_tell_right inTell),
                sameOn pair.1 (tellLeftIn inTell), sameOn pair.2 (tellRightIn inTell),
                tells pair inTell]
          have refused := checks (Check.map g.opening.applyTerm (.predicate .none p))
            (List.mem_map_of_mem member) PUnit.unit u solvedU o present
          apply refused
          show u.applyTerm (g.opening.applyTerm p) = u.applyTerm (g.row X s o)
          rw [opened p (mem_terms_of_check member (by simp [checkTerms])), row_eq, mentionedLabel o present,
            reads.reads σ known o present, rowEq]
  | count p k =>
      have bound := written_check_vars writtenIn member (t := p) (by simp [boundTerms])
      have counted : (matchesAt X (b := PUnit.unit) σ (g.row X s) s.present (g.opening.applyTerm p)).card = k :=
        asked
      rw [matching_occurrences_eq_filter g reads solved agree bound, card_filter_eq_count] at counted
      exact counted

omit [DecidableEq O] in
/-- The ground instantiation of a match extends to a solution of a firing opened beyond the state. -/
theorem solution_of_occurrence_match {rows : O → Expr}
    (reads : Reads s rows) {N : ℕ} (beyond : stateBound s ≤ N) (opening : g.opening = shift N)
    (θ : ℕ → Expr)
    (takenPresent : ∀ o ∈ g.selection.taken, o ∈ s.present)
    (readPresent : ∀ o ∈ g.selection.read, o ∈ s.present)
    (takesMatch : ∀ x ∈ g.rule.body.take.zip g.selection.taken, inst θ x.1 = rows x.2)
    (readsMatch : ∀ x ∈ g.rule.body.read.zip g.selection.read, inst θ x.1 = rows x.2)
    (tells : ∀ e ∈ g.rule.body.tell, inst θ e.1 = inst θ e.2) :
    ∃ σ : Subst rowSig, A.Models σ (g.information X s) := by
  have known : X.applyStore ((ext A).weaken g.ext) s.knowledge = s.knowledge :=
    Frames.applyStore_id (X := X) s.knowledge
  obtain ⟨σ₀, solved₀⟩ := reads.solvable
  have below : ∀ {t : Tm}, s.Mentions t → ∀ v ∈ Term.freeVars (σ := rowSig) t, v < N :=
    fun mentioned v vars => lt_of_lt_of_le (lt_stateBound mentioned vars) beyond
  have labelRead : ∀ o ∈ s.present, (mixedSolution N θ σ₀).applyTerm (s.label o) = toTerm (rows o) := by
    intro o present
    rw [mixed_below N θ σ₀ (t := s.label o) (below (Or.inr (Or.inr ⟨o, present, rfl⟩)))]
    exact reads.reads σ₀ solved₀ o present
  refine ⟨mixedSolution N θ σ₀, ?_⟩
  intro e inside
  unfold Firing.information at inside
  rw [known] at inside
  simp only [List.mem_append] at inside
  rcases inside with ((old | taking) | reading) | told
  · show Subst.applyTerm _ e.1 = Subst.applyTerm _ e.2
    rw [mixed_below N θ σ₀ (t := e.1) (below (Or.inl (List.mem_map_of_mem old))),
      mixed_below N θ σ₀ (t := e.2) (below (Or.inr (Or.inl (List.mem_map_of_mem old))))]
    exact solved₀ e old
  · obtain ⟨p, o, pair, rfl⟩ := mem_matching g taking
    show Subst.applyTerm _ (g.opening.applyTerm p) = Subst.applyTerm _ (s.label o)
    rw [opening, mixed_reads, labelRead o (takenPresent o (List.of_mem_zip pair).2), takesMatch _ pair]
  · obtain ⟨p, o, pair, rfl⟩ := mem_matching g reading
    show Subst.applyTerm _ (g.opening.applyTerm p) = Subst.applyTerm _ (s.label o)
    rw [opening, mixed_reads, labelRead o (readPresent o (List.of_mem_zip pair).2), readsMatch _ pair]
  · obtain ⟨pair, inTell, rfl⟩ := List.mem_map.mp told
    show Subst.applyTerm _ (g.opening.applyTerm pair.1) =
      Subst.applyTerm _ (g.opening.applyTerm pair.2)
    rw [opening, mixed_reads, mixed_reads, tells pair inTell]

omit [DecidableEq O] in
/-- Truth at the entry bag entails each opened check in every solution that reads the fixed unknowns. -/
theorem entails_checks_of_agreement {rows : O → Expr}
    (reads : Reads s rows) {D : ℕ → Prop} {θ : ℕ → Expr}
    (writtenIn : ∀ t ∈ boundWritten g.rule, ∀ x ∈ t.freeVars, D x)
    (agree : ∀ σ : Subst rowSig, A.Models σ (g.information X s) →
      ∀ x, D x → σ.applyTerm (g.opening x) = toTerm (θ x))
    (tests : ∀ c ∈ g.rule.body.checks, TestHoldsOn D θ (s.present.val.map rows) c) :
    ∀ c ∈ (g.opened X).checks,
      X.Entails (g.information X s) (fun b σ => checkHolds X (b := b) σ (g.row X s) s.present c) := by
  have writes (σ : Subst rowSig) (solved : A.Models σ (g.information X s)) (t : Tm)
      (each : ∀ x ∈ t.freeVars, D x) :
      σ.applyTerm (g.opening.applyTerm t) = toTerm (inst θ t) :=
    opened_inst_of_agreement g (agree σ solved) each
  intro c inChecks b σ' solved'
  have solvedσ' : A.Models σ' (g.information X s) := solved'
  have knownσ' := knowledge_of_information g solvedσ'
  obtain ⟨c₀, inRule, rfl⟩ := List.mem_map.mp inChecks
  have test := tests c₀ inRule
  cases c₀ with
  | equal l r' =>
      show σ'.applyTerm (g.opening.applyTerm l) = σ'.applyTerm (g.opening.applyTerm r')
      rw [writes σ' solvedσ' l (written_check_vars writtenIn inRule (by simp [boundTerms])),
        writes σ' solvedσ' r' (written_check_vars writtenIn inRule (by simp [boundTerms]))]
      exact congrArg toTerm test
  | predicate q p =>
      cases q with
      | any =>
          obtain ⟨o, present, rowEq⟩ := Multiset.mem_map.mp test
          refine ⟨o, Finset.mem_val.mp present, ?_⟩
          show σ'.applyTerm (g.opening.applyTerm p) = σ'.applyTerm (g.row X s o)
          rw [writes σ' solvedσ' p (written_check_vars writtenIn inRule (by simp [boundTerms])), row_eq,
            reads.reads σ' knownσ' o (Finset.mem_val.mp present), rowEq]
      | none =>
          intro o present equation
          have equation' : σ'.applyTerm (g.opening.applyTerm p) = σ'.applyTerm (g.row X s o) := equation
          rw [row_eq, reads.reads σ' knownσ' o present, ← Subst.applyTerm_comp] at equation'
          obtain ⟨instEq, -⟩ := inst_groundPart (σ'.comp g.opening) p (rows o) equation'
          exact test (groundPart (σ'.comp g.opening))
            (fun x inside => groundPart_spec (agree σ' solvedσ' x inside)) (by
              rw [instEq]
              exact Multiset.mem_map_of_mem rows (Finset.mem_val.mpr present))
  | count p k =>
      show (matchesAt X σ' (g.row X s) s.present (g.opening.applyTerm p)).card = k
      rw [matching_occurrences_eq_filter g reads solvedσ' (agree σ' solvedσ')
        (written_check_vars writtenIn inRule (t := p) (by simp [boundTerms])), card_filter_eq_count]
      exact test

end OpeningAgreement

/-- **The result of an admitted firing reads as the rows after it**, at a state that reads as rows, when
the made rows are within the bound unknowns. -/
theorem result_reads_of_produce {s : SState O} {rows : O → Expr} (reads : Reads s rows)
    (g : Firing O E (Program.ofList rules) s.frame) (admitted : (schematicStep O rules).Admits (s := s) g)
    (θ : ℕ → Expr) (produceBound : ∀ p ∈ g.rule.body.produce, ∀ x ∈ Term.freeVars (σ := rowSig) p, Bound g.rule x)
    (agree : ∀ σ : Subst rowSig, A.Models σ (g.information X s) →
      ∀ x, Bound g.rule x → σ.applyTerm (g.opening x) = toTerm (θ x)) :
    Reads ((schematicStep O rules).result g admitted)
      (rowsAfter rows g.selection.made (g.rule.body.produce.map (inst θ))) := by
  exact result_reads_of_agreement g reads admitted θ produceBound agree

omit [DecidableEq O] in
/-- The present rows a solution equates with a pattern within the bound unknowns are the rows equal to the
pattern's instance. -/
theorem matchesAt_eq_filter {s : SState O} {rows : O → Expr} (reads : Reads s rows)
    (g : Firing O E (Program.ofList rules) s.frame) {σ : Subst rowSig} (solved : A.Models σ (g.information X s))
    {θ : ℕ → Expr} (agree : ∀ x, Bound g.rule x → σ.applyTerm (g.opening x) = toTerm (θ x)) {p : Tm}
    (bound : ∀ x ∈ Term.freeVars (σ := rowSig) p, Bound g.rule x) :
    matchesAt X (b := PUnit.unit) σ (g.row X s) s.present (g.opening.applyTerm p) =
      s.present.filter fun o => inst θ p = rows o := by
  exact matching_occurrences_eq_filter g reads solved agree bound

/-! ## An admitted firing is a match -/

/-- **An admitted firing of a rule of the tested fragment, at a state that reads as rows, is a match by
occurrences**, whose checks hold at the entry bag, and its result reads as the rows after it. -/
theorem matches_of_admitted {s : SState O} {rows : O → Expr} (reads : Reads s rows)
    (fragment : ∀ r ∈ rules, RangeRestrictedTested r)
    (g : Firing O E (Program.ofList rules) s.frame) (admitted : (schematicStep O rules).Admits (s := s) g) :
    ∃ θ : ℕ → Expr, Matches s rows g.rule θ g.selection.taken g.selection.read ∧
      Reads ((schematicStep O rules).result g admitted)
        (rowsAfter rows g.selection.made (g.rule.body.produce.map (inst θ))) := by
  obtain ⟨-, ⟨takenNodup, -, takeLength, readLength, -, -⟩, enabled, solvable, -, -⟩ :=
    (admits_iff g).mp admitted
  have fragmentRule := fragment g.rule g.mem_ofList
  obtain ⟨σ, solved⟩ := (Frames.ofSubstitution_solvable_iff A _).mp solvable
  let θ := groundPart (σ.comp g.opening)
  obtain ⟨takenPresent, readPresent, takesMatch, readsMatch⟩ :=
    selected_occurrence_reads g reads admitted solved
  have agree : ∀ σ' : Subst rowSig, A.Models σ' (g.information X s) →
      ∀ x, Bound g.rule x → σ'.applyTerm (g.opening x) = toTerm (θ x) := fun σ' solved' =>
    agree_of_reads reads g θ takeLength readLength takenPresent readPresent takesMatch readsMatch solved'
  have writes : ∀ σ' : Subst rowSig, A.Models σ' (g.information X s) → ∀ t : Tm,
      (∀ x ∈ t.freeVars, Bound g.rule x) → σ'.applyTerm (g.opening.applyTerm t) = toTerm (inst θ t) :=
    fun σ' solved' t bound => written_reads g (agree σ' solved') bound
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
    result_reads_of_produce reads g admitted θ (fun p member => fragmentRule.produce member) agree⟩
  intro c member
  change TestHoldsOn (Bound g.rule) θ (s.present.val.map rows) c
  exact checks_of_occurrence_reads g reads admitted solved (D := Bound g.rule) (fun _ h => h)
    fragmentRule.2 (agree σ solved) tells c member

/-! ## A match is an admitted firing -/

/-- **Every match by occurrences is an admitted firing**, at every site of the rule: with the opening that
renames the rule's unknowns beyond a bound at least `stateBound s`, and fresh distinct made identities. Its
result reads as the rows after it. -/
theorem admitted_of_matches {s : SState O} {rows : O → Expr} (reads : Reads s rows) {r : SRule}
    (occurrence : (Program.ofList rules).Occurrences r) (fragmentRule : RangeRestrictedTested r)
    {θ : ℕ → Expr} {taken read : List O}
    (matched : Matches s rows r θ taken read) {N : ℕ} (beyond : stateBound s ≤ N) {made : List O}
    (madeNodup : made.Nodup) (madeLength : made.length = r.body.produce.length)
    (madeFresh : ∀ o ∈ made, o ∉ s.present) :
    ∃ admitted : (schematicStep O rules).Admits (s := s)
        (⟨r, occurrence, PUnit.unit, shift N, ⟨taken, read, made⟩, []⟩ :
          Firing O E (Program.ofList rules) s.frame),
      Reads ((schematicStep O rules).result _ admitted) (rowsAfter rows made (r.body.produce.map (inst θ))) := by
  let g : Firing O E (Program.ofList rules) s.frame :=
    ⟨r, occurrence, PUnit.unit, shift N, ⟨taken, read, made⟩, []⟩
  have takeLength : r.body.take.length = taken.length := by
    rw [← List.length_map (f := inst θ), matched.takes, List.length_map]
  have readLength : r.body.read.length = read.length := by
    rw [← List.length_map (f := inst θ), matched.reads, List.length_map]
  have takesMatch : ∀ x ∈ r.body.take.zip taken, inst θ x.1 = rows x.2 := pairs_of_map_eq matched.takes
  have readsMatch : ∀ x ∈ r.body.read.zip read, inst θ x.1 = rows x.2 := pairs_of_map_eq matched.reads
  have agree : ∀ σ' : Subst rowSig, A.Models σ' (g.information X s) →
      ∀ x, Bound g.rule x → σ'.applyTerm (g.opening x) = toTerm (θ x) := fun σ' solved' =>
    agree_of_reads reads g θ takeLength readLength matched.taken_present matched.read_present takesMatch
      readsMatch solved'
  obtain ⟨σ, solved⟩ := solution_of_occurrence_match g reads beyond rfl θ
    matched.taken_present matched.read_present takesMatch readsMatch matched.tells
  have checksHold := entails_checks_of_agreement g reads (D := Bound g.rule)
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
  exact ⟨admitted, result_reads_of_produce reads g admitted θ (fun p inside => fragmentRule.produce inside)
    agree⟩

/-! ## Rewriting of bags with checks -/

/-- **One rewrite of a bag by matching, with checks read at the bag**: a rule of the list, a ground
instantiation of its unknowns and a rest; the takes' instances beside the rest are the bag, each read's
instance is a row of the rest, the tells hold, every check holds at the bag, and the result is the made
rows' instances beside the rest. -/
def TestedRewrites (rules : List SRule) (bag bag' : Multiset Expr) : Prop :=
  ∃ r ∈ rules, ∃ (θ : ℕ → Expr) (rest : Multiset Expr),
    (r.body.take.map (inst θ) : Multiset Expr) + rest = bag ∧
    (∀ q ∈ r.body.read, inst θ q ∈ rest) ∧
    (∀ e ∈ r.body.tell, inst θ e.1 = inst θ e.2) ∧
    (∀ c ∈ r.body.checks, TestHolds r θ bag c) ∧
    bag' = (r.body.produce.map (inst θ) : Multiset Expr) + rest

/-- **An admitted firing at a state that reads as a bag is one rewrite of the bag, and its result reads as
the rewritten bag.** -/
theorem readsBag_backward_tested (fragment : ∀ r ∈ rules, RangeRestrictedTested r) {s : SState O}
    {bag : Multiset Expr} (reads : ReadsBag s bag) (g : Firing O E (Program.ofList rules) s.frame)
    (admitted : (schematicStep O rules).Admits (s := s) g) :
    ∃ bag', TestedRewrites rules bag bag' ∧ ReadsBag ((schematicStep O rules).result g admitted) bag' := by
  obtain ⟨rows, reads, rfl⟩ := reads
  obtain ⟨θ, matched, after⟩ := matches_of_admitted reads fragment g admitted
  obtain ⟨-, ⟨takenNodup, madeNodup, -, readLength, produceLength, -⟩, enabled, -⟩ :=
    (admits_iff g).mp admitted
  have lengths : g.selection.made.length = (g.rule.body.produce.map (inst θ)).length := by
    rw [List.length_map]
    exact produceLength.symm
  refine ⟨_, ⟨g.rule, g.mem_ofList, θ, (s.present \ g.selection.taken.toFinset).val.map rows, ?_, ?_,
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

/-- **Every rewrite of the bag a state reads as is an admitted firing whose result reads as the rewritten
bag**, when identities are infinitely many. -/
theorem readsBag_forward_tested [Infinite O] (fragment : ∀ r ∈ rules, RangeRestrictedTested r)
    {s : SState O} {bag bag' : Multiset Expr} (reads : ReadsBag s bag) (rewrites : TestedRewrites rules bag bag') :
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
  have matched : Matches s rows r θ taken read :=
    ⟨takenNodup, takenIn, fun o inside => (Finset.mem_sdiff.mp (readIn o inside)).1,
      fun o inside taking => (Finset.mem_sdiff.mp (readIn o inside)).2 (List.mem_toFinset.mpr taking),
      takenRows.symm, readRows.symm, tells, checks⟩
  obtain ⟨occurrence⟩ := Program.exists_occurrence_ofList member
  obtain ⟨admitted, after⟩ := admitted_of_matches reads occurrence (fragment r member) matched le_rfl
    madeNodup madeLength madeFresh
  have lengths : made.length = (r.body.produce.map (inst θ)).length := by
    rw [List.length_map]
    exact madeLength
  have fresh : Disjoint made.toFinset s.present :=
    Finset.disjoint_left.mpr fun o inside present => madeFresh o (List.mem_toFinset.mp inside) present
  refine ⟨_, admitted, _, after, ?_⟩
  rw [restEq]
  exact (bag_after s.present rows ⟨taken, read, made⟩ madeNodup lengths fresh).trans (add_comm _ _)

/-- **No firing is admitted exactly when the bag has no rewrite**, at a state that reads as the bag. -/
theorem stuck_iff_tested [Infinite O] (fragment : ∀ r ∈ rules, RangeRestrictedTested r) {s : SState O}
    {bag : Multiset Expr} (reads : ReadsBag s bag) :
    (∀ g : Firing O E (Program.ofList rules) s.frame, ¬ (schematicStep O rules).Admits (s := s) g) ↔
      ∀ bag', ¬ TestedRewrites rules bag bag' := by
  constructor
  · intro stuck bag' rewrites
    obtain ⟨g, admitted, -⟩ := readsBag_forward_tested fragment reads rewrites
    exact stuck g admitted
  · intro none g admitted
    obtain ⟨bag', rewrites, -⟩ := readsBag_backward_tested fragment reads g admitted
    exact none bag' rewrites

#print axioms testedFragment_iff
#print axioms rangeRestrictedTested_of_positive
#print axioms Matches.agree
#print axioms shift_fresh_of_le
#print axioms result_reads_of_produce
#print axioms matches_of_admitted
#print axioms admitted_of_matches
#print axioms readsBag_backward_tested
#print axioms readsBag_forward_tested
#print axioms stuck_iff_tested

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines
