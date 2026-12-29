module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines.CellularAutomata.Rows
public import Mettapedia.Logic.Supervaluation

/-!
# Two readings of a count's own unknowns

A count `(count k P)` whose pattern has an unknown that no take or read binds can be read in two ways, two
points of the binding axis.

* **Existential** (the step of `RuleSyntax.Core`, and the calculus): the unknown is an unknown of the firing's
  information, and the count is asked at every solution. This is supervaluation over the solutions
  (`count_check_iff_settles`: the check holds exactly when the count is settled, `Supervaluation.Settles`).
  Some solution sends the unknown to a term that is no row (`count_unbound_reopen`), so only the count `0` can
  be settled (`count_unbound_settled_zero`) and a rule asking a nonzero count never fires
  (`count_unbound_refused`). The count `0` is the absence (`none_iff_count_zero` of `Core`).
* **Schematic** (`WildcardCount`): the unknown is opened apart at each counted row, so the count is the
  number of present rows that are an instance of the pattern, a finite aggregate over present rows. Where the
  pattern is within the bound unknowns it is the multiplicity count (`wildcard_iff_count`), and its zero is
  the absence (`wildcard_zero_iff_absent`): absences agree under both readings, counts do not.

## The witness, as the calculus runs it

At the rows `(lit a)`, `(lit b)`, `(go)`, the rule `probe k` takes `(go)` and asks `(count k (lit $x))`. Under
the existential reading no firing of `probe 1` or `probe 2` is admitted (`probe_refused`); the calculus fires
none of `probe 0`, `probe 1`, `probe 2` there. Under the schematic reading the count is `2`
(`probe_wildcard`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines

open Mettapedia.Logic.LP
open Interface (Frames)
open MeTTaCalculus.OccurrenceCommits (Enabled fire)
open OneFrame (frames ext)
open NamesOnTheStep (Expr)
open Presentation.Schematic
open Mettapedia.Logic.Supervaluation (Settles settles_iff)

universe uO

variable {O : Type uO} [DecidableEq O] {rules : List SRule}

/-! ## The existential reading is supervaluation -/

section Existential

variable {s : SState O} (g : Firing O E (Program.ofList rules) s.frame)

/-- **The count a solution sees**: the present rows it equates with the opened pattern. -/
noncomputable def seen (p : Tm) (σ : Subst rowSig) : ℕ :=
  (matchesAt X (b := PUnit.unit) σ (g.row X s) s.present (g.opening.applyTerm p)).card

omit [DecidableEq O] in
/-- **A count check holds exactly when the count is settled over the solutions of the information.** -/
theorem count_check_iff_settles (p : Tm) (k : ℕ) :
    X.Entails (g.information X s) (fun b σ => checkHolds X (b := b) σ (g.row X s) s.present
      (Check.count (g.opening.applyTerm p) k)) ↔
      Settles (fun (_ : Unit) (σ : Subst rowSig) => A.Models σ (g.information X s)) (seen g p) () k := by
  rw [settles_iff]
  constructor
  · intro asked σ solved
    exact asked PUnit.unit σ solved
  · intro settled b σ solved
    exact settled σ solved

theorem toTerm_ne_var (e : Expr) (y : ℕ) : toTerm e ≠ Term.var y := by
  cases e <;> simp [toTerm]

/-- **An unknown that nothing binds can be sent anywhere**: beside a solution of the information of a fresh,
enabled firing, another solution reads the state's rows the same way and sends the unknown to a given term. -/
theorem count_unbound_reopen {rows : O → Expr} (reads : Reads s rows) (fresh : g.Fresh X s)
    (enabled : Enabled (fun _ : O => ()) s.present (g.selection.commit (T := Unit)))
    {σ : Subst rowSig} (solved : A.Models σ (g.information X s)) {x : ℕ} (unbound : ¬ Bound g.rule x)
    (tellsFree : ∀ e ∈ g.rule.body.tell, x ∉ Term.freeVars (σ := rowSig) e.1 ∧ x ∉ Term.freeVars (σ := rowSig) e.2)
    {p : Tm} (inTerms : p ∈ g.rule.terms) (vars : x ∈ Term.freeVars (σ := rowSig) p) (v : Tm) :
    ∃ u : Subst rowSig, A.Models u (g.information X s) ∧
      (∀ o ∈ s.present, u.applyTerm (s.label o) = toTerm (rows o)) ∧ u.applyTerm (g.opening x) = v := by
  let h : Subst rowSig := fun y => if y = x then v else σ.applyTerm (g.opening y)
  obtain ⟨u, stateSide, ruleSide⟩ := fresh PUnit.unit σ h
  have known := knowledge_of_information g solved
  have onState : ∀ t, s.Mentions t → u.applyTerm t = σ.applyTerm t := by
    intro t mentioned
    have side : u.applyTerm ((Subst.id rowSig).applyTerm t) = σ.applyTerm t := stateSide t mentioned
    rwa [Subst.applyTerm_id] at side
  have onRule : ∀ t ∈ g.rule.terms, x ∉ Term.freeVars (σ := rowSig) t →
      u.applyTerm (g.opening.applyTerm t) = σ.applyTerm (g.opening.applyTerm t) := by
    intro t inside notIn
    have side : u.applyTerm (g.opening.applyTerm t) = h.applyTerm t := ruleSide t inside
    rw [side, ← Subst.applyTerm_comp]
    exact Subst.applyTerm_congr fun y inT => ite_eq_right fun (same : y = x) => notIn (same ▸ inT)
  have notInPattern : ∀ q ∈ g.rule.body.take ++ g.rule.body.read, x ∉ Term.freeVars (σ := rowSig) q :=
    fun q inside inQ => unbound ⟨q, inside, inQ⟩
  have sides : ∀ e ∈ g.information X s, u.applyTerm e.1 = σ.applyTerm e.1 ∧ u.applyTerm e.2 = σ.applyTerm e.2 := by
    intro e inside
    have knownStore : X.applyStore ((ext A).weaken g.ext) s.knowledge = s.knowledge :=
      Frames.applyStore_id (X := X) s.knowledge
    unfold Firing.information at inside
    rw [knownStore] at inside
    simp only [List.mem_append] at inside
    rcases inside with ((old | taking) | reading) | told
    · exact ⟨onState _ (Or.inl (List.mem_map_of_mem old)), onState _ (Or.inr (Or.inl (List.mem_map_of_mem old)))⟩
    · obtain ⟨q, o, pair, rfl⟩ := mem_matching g taking
      have inTake := (List.of_mem_zip pair).1
      exact ⟨onRule q (mem_terms_of_take inTake) (notInPattern q (List.mem_append_left _ inTake)),
        onState _ (Or.inr (Or.inr ⟨o, enabled.taken_subset (List.mem_toFinset.mpr (List.of_mem_zip pair).2), rfl⟩))⟩
    · obtain ⟨q, o, pair, rfl⟩ := mem_matching g reading
      have inRead := (List.of_mem_zip pair).1
      exact ⟨onRule q (mem_terms_of_read inRead) (notInPattern q (List.mem_append_right _ inRead)),
        onState _ (Or.inr (Or.inr ⟨o, enabled.kept_subset (List.mem_toFinset.mpr (List.of_mem_zip pair).2), rfl⟩))⟩
    · obtain ⟨pair, inTell, rfl⟩ := List.mem_map.mp told
      exact ⟨onRule pair.1 (mem_terms_of_tell_left inTell) (tellsFree pair inTell).1,
        onRule pair.2 (mem_terms_of_tell_right inTell) (tellsFree pair inTell).2⟩
  refine ⟨u, fun e inside => ?_, fun o present => ?_, ?_⟩
  · show u.applyTerm e.1 = u.applyTerm e.2
    rw [(sides e inside).1, (sides e inside).2]
    exact solved e inside
  · rw [onState _ (Or.inr (Or.inr ⟨o, present, rfl⟩))]
    exact reads.reads σ known o present
  · have side : u.applyTerm (g.opening.applyTerm p) = h.applyTerm p := ruleSide p inTerms
    rw [← Subst.applyTerm_comp] at side
    have atX := agree_of_applyTerm_eq p side x vars
    exact atX.trans (ite_eq_left rfl)

/-- **Only the count `0` can be settled**: a solution sees no row matching a pattern with an unknown that
nothing binds. -/
theorem count_unbound_settled_zero {rows : O → Expr} (reads : Reads s rows) (fresh : g.Fresh X s)
    (enabled : Enabled (fun _ : O => ()) s.present (g.selection.commit (T := Unit)))
    (solvable : X.Solvable (g.information X s)) {x : ℕ} (unbound : ¬ Bound g.rule x)
    (tellsFree : ∀ e ∈ g.rule.body.tell, x ∉ Term.freeVars (σ := rowSig) e.1 ∧ x ∉ Term.freeVars (σ := rowSig) e.2)
    {p : Tm} (inTerms : p ∈ g.rule.terms) (vars : x ∈ Term.freeVars (σ := rowSig) p) {k : ℕ}
    (settled : Settles (fun (_ : Unit) (σ : Subst rowSig) => A.Models σ (g.information X s)) (seen g p) () k) :
    k = 0 := by
  obtain ⟨σ, solved⟩ := (Frames.ofSubstitution_solvable_iff A _).mp solvable
  obtain ⟨u, solvedU, labels, atX⟩ :=
    count_unbound_reopen g reads fresh enabled solved unbound tellsFree inTerms vars (Term.var 0 : Tm)
  have empty : matchesAt X (b := PUnit.unit) u (g.row X s) s.present (g.opening.applyTerm p) = ∅ := by
    ext o
    rw [mem_matchesAt]
    simp only [Finset.notMem_empty, iff_false, not_and]
    intro present equation
    have equation' : u.applyTerm (g.opening.applyTerm p) = u.applyTerm (g.row X s o) := equation
    rw [row_eq, labels o present, ← Subst.applyTerm_comp] at equation'
    have assigned := (inst_groundPart _ p (rows o) equation').2 x vars
    have atComp : (u.comp g.opening) x = (Term.var 0 : Tm) := atX
    rw [atComp] at assigned
    exact toTerm_ne_var _ 0 assigned.symm
  have counted := (settles_iff.mp settled) u solvedU
  rw [← counted]
  show (matchesAt X (b := PUnit.unit) u (g.row X s) s.present (g.opening.applyTerm p)).card = 0
  rw [empty, Finset.card_empty]

/-- **A rule asking a nonzero count of a pattern with an unknown that nothing binds never fires.** -/
theorem count_unbound_refused {rows : O → Expr} (reads : Reads s rows) {p : Tm} {k : ℕ}
    (inChecks : Check.count p k ∈ g.rule.body.checks) {x : ℕ} (vars : x ∈ Term.freeVars (σ := rowSig) p)
    (unbound : ¬ Bound g.rule x)
    (tellsFree : ∀ e ∈ g.rule.body.tell, x ∉ Term.freeVars (σ := rowSig) e.1 ∧ x ∉ Term.freeVars (σ := rowSig) e.2)
    (nonzero : k ≠ 0) : ¬ (schematicStep O rules).Admits (s := s) g := by
  intro admitted
  obtain ⟨fresh, -, enabled, solvable, checks, -⟩ := (admits_iff g).mp admitted
  have asked := checks (Check.map g.opening.applyTerm (.count p k)) (List.mem_map_of_mem inChecks)
  have settled := (count_check_iff_settles g p k).mp asked
  exact nonzero (count_unbound_settled_zero g reads fresh enabled solvable unbound tellsFree
    (mem_terms_of_check inChecks (by simp [checkTerms])) vars settled)

end Existential

/-! ## The schematic reading: a wildcard aggregate -/

/-- **A count under the schematic reading**: the present rows that are an instance of the pattern, the
bound unknowns read as the match does and the pattern's own unknowns opened apart at each row. -/
noncomputable def WildcardCount (r : SRule) (θ : ℕ → Expr) (bag : Multiset Expr) (p : Tm) (k : ℕ) : Prop := by
  classical
  exact (bag.filter fun e => ∃ θ' : ℕ → Expr, (∀ x, Bound r x → θ' x = θ x) ∧ inst θ' p = e).card = k

/-- **The schematic zero is the absence.** -/
theorem wildcard_zero_iff_absent (r : SRule) (θ : ℕ → Expr) (bag : Multiset Expr) (p : Tm) :
    WildcardCount r θ bag p 0 ↔ TestHolds r θ bag (.predicate .none p) := by
  classical
  unfold WildcardCount
  rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
  constructor
  · intro none θ' agree inside
    exact none _ inside ⟨θ', agree, rfl⟩
  · rintro absent e inside ⟨θ', agree, rfl⟩
    exact absent θ' agree inside

/-- **Within the bound unknowns the schematic count is the multiplicity.** -/
theorem wildcard_iff_count (r : SRule) (θ : ℕ → Expr) (bag : Multiset Expr) {p : Tm}
    (bound : ∀ x ∈ Term.freeVars (σ := rowSig) p, Bound r x) (k : ℕ) :
    WildcardCount r θ bag p k ↔ TestHolds r θ bag (.count p k) := by
  classical
  unfold WildcardCount
  show _ ↔ bag.count (inst θ p) = k
  rw [Multiset.count_eq_card_filter_eq]
  have same : (bag.filter fun e => ∃ θ' : ℕ → Expr, (∀ x, Bound r x → θ' x = θ x) ∧ inst θ' p = e) =
      bag.filter fun e => inst θ p = e := by
    refine Multiset.filter_congr fun e _ => ⟨?_, fun equal => ⟨θ, fun _ _ => rfl, equal⟩⟩
    rintro ⟨θ', agree, rfl⟩
    exact (inst_congr p fun x vars => agree x (bound x vars)).symm
  rw [same]

/-! ## The witness -/

namespace Probe

open CellularAutomata (tuple tupleP)

/-- `(go)`, `(lit e)` and `(done)`. -/
def goRow : Expr := tuple 6 []
def litRow (e : Expr) : Expr := tuple 7 [e]

/-- **`probe k`**: take `(go)`, ask `(count k (lit $x))`, make `(done)`. -/
def probe (k : ℕ) : SRule :=
  ⟨PUnit.unit, ⟨[tupleP 6 []], [], [], [.count (tupleP 7 [.var 0]) k], [tupleP 8 []]⟩, []⟩

/-- The rows `(lit a)`, `(lit b)`, `(go)`. -/
def rows : List Expr := [litRow (.sym 0), litRow (.sym 1), goRow]

theorem probe_unbound (k : ℕ) (x : ℕ) : ¬ Bound (probe k) x := by
  rintro ⟨t, inside, vars⟩
  have isGo : t = tupleP 6 [] := by simpa [probe] using inside
  rw [isGo] at vars
  exact not_mem_vars_const vars

/-- **Under the existential reading `probe k` never fires for `k ≠ 0`**, at every state that reads as the
rows. -/
theorem probe_refused {O : Type} [DecidableEq O] {s : SState O} (reads : ReadsBag s (rows : Multiset Expr))
    {k : ℕ} (nonzero : k ≠ 0) (g : Firing O E (Program.ofList [probe k]) s.frame) :
    ¬ (schematicStep O [probe k]).Admits (s := s) g := by
  obtain ⟨labels, readsRows, -⟩ := reads
  have isProbe : g.rule = probe k := List.mem_singleton.mp (Program.mem_ofList.mp g.member)
  have inChecks : Check.count (tupleP 7 [.var 0]) k ∈ g.rule.body.checks := by
    rw [isProbe]
    exact List.mem_singleton_self _
  refine count_unbound_refused g readsRows inChecks (x := 0) (vars_of_mem_unknowns _ (by decide))
    (by rw [isProbe]; exact probe_unbound k 0) (fun e inside => ?_) nonzero
  rw [isProbe] at inside
  exact absurd inside List.not_mem_nil

/-- **Under the schematic reading the count is `2`.** -/
theorem probe_wildcard (θ : ℕ → Expr) : WildcardCount (probe 2) θ (rows : Multiset Expr) (tupleP 7 [.var 0]) 2 := by
  classical
  unfold WildcardCount
  have instLit : ∀ θ' : ℕ → Expr, inst θ' (tupleP 7 [.var 0]) = litRow (θ' 0) := fun θ' => by
    simp [litRow, inst]
  have isLit : ∀ e, (∃ θ' : ℕ → Expr, (∀ x, Bound (probe 2) x → θ' x = θ x) ∧ inst θ' (tupleP 7 [.var 0]) = e) ↔
      ∃ a, e = litRow a := by
    intro e
    constructor
    · rintro ⟨θ', -, rfl⟩
      exact ⟨θ' 0, instLit θ'⟩
    · rintro ⟨a, rfl⟩
      exact ⟨fun _ => a, fun x bound => absurd bound (probe_unbound 2 x), instLit _⟩
  have filtered : ((rows : Multiset Expr).filter fun e =>
      ∃ θ' : ℕ → Expr, (∀ x, Bound (probe 2) x → θ' x = θ x) ∧ inst θ' (tupleP 7 [.var 0]) = e) =
      ([litRow (.sym 0), litRow (.sym 1)] : Multiset Expr) := by
    rw [Multiset.filter_coe]
    congr 1
    simp only [rows, List.filter_cons, List.filter_nil]
    simp only [isLit]
    simp [litRow, goRow]
  rw [filtered]
  rfl

end Probe

#print axioms count_check_iff_settles
#print axioms count_unbound_reopen
#print axioms count_unbound_settled_zero
#print axioms count_unbound_refused
#print axioms wildcard_zero_iff_absent
#print axioms wildcard_iff_count
#print axioms Probe.probe_refused
#print axioms Probe.probe_wildcard

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines
