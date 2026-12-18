module

public import Mathlib.Data.Finset.Sum
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.OccurrenceCreations
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.RuleOccurrences.Protection
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.RuleOccurrences.Removal

/-!
# Tracking rows and held rules together

A firing can cite a row and a held rule with the same local number.
Tag each number by its kind. The combined selection accounts for
linear use and explicit removal, including self-removal. It retains
a persistent use as a read when the rule remains held.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.RuleOccurrences

open Interface (Frames)
open MeTTaCalculus.OccurrenceCommits (Enabled fire mem_fire)

universe uO uT uH uE uOcc uR uC uZ

variable {Obj : Type uO} {Tm : Obj → Type uT} {Hom : Obj → Obj → Type uH}
  {X : Frames Tm Hom} {O : Type uOcc} {R : Type uR} {C : Type uC} {Z : Type uZ}
  {E : Extensions.{uO, uH, uE} Hom} {codes : Codes Tm C Z} {ambient : Set C}
  {s : RState Tm O R C Z}

namespace RFiring

variable [DecidableEq R] (f : RFiring O R E codes s)

/-- Explicit removal takes precedence over a persistent read. Using a
linear rule that removes itself consumes exactly one occurrence. -/
def ruleSelection : Selection R where
  taken := match f.use with
    | .ambient _ => f.removedRules
    | .held ρ => if (s.held ρ).mode = Mode.linear then (ρ :: f.removedRules).dedup
                 else f.removedRules
  read := match f.use with
    | .ambient _ => []
    | .held ρ => if ρ ∈ f.kept then [ρ] else []
  made := f.madeRules

theorem mem_ruleTaken {ρ : R} : ρ ∈ f.ruleSelection.taken ↔ f.Takes ρ := by
  cases h : f.use with
  | ambient c => simp [ruleSelection, h, Takes, UsesUp]
  | held r =>
    by_cases same : ρ = r
    · subst ρ
      by_cases linear : (s.held r).mode = Mode.linear <;> simp [ruleSelection, h, Takes, UsesUp, linear]
    · by_cases linear : (s.held r).mode = Mode.linear <;>
        simp [ruleSelection, h, Takes, UsesUp, linear, same, Ne.symm same]

theorem mem_ruleRead {ρ : R} : ρ ∈ f.ruleSelection.read ↔ f.use = .held ρ ∧ ρ ∈ f.kept := by
  cases h : f.use with
  | ambient c => simp [ruleSelection, h]
  | held r =>
    by_cases same : ρ = r
    · subst ρ
      by_cases kept : r ∈ f.kept <;> simp [ruleSelection, h, kept]
    · by_cases kept : r ∈ f.kept <;> simp [ruleSelection, h, same, Ne.symm same, kept]

theorem rules_enabled (shapes : f.RuleShapes ambient) :
    Enabled (fun _ : R => ()) s.rules (f.ruleSelection.commit (T := Unit)) := by
  refine ⟨?_, ?_, Finset.disjoint_left.mpr ?_, Finset.disjoint_left.mpr ?_, fun _ q => nomatch q⟩
  · intro ρ took
    rcases f.mem_ruleTaken.mp (List.mem_toFinset.mp took) with ⟨use, _⟩ | removed
    · have h := shapes.available
      rw [use] at h
      exact h
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem removed
      have inside : i < (f.spec.removes.zip f.removedRules).length := by simp [← shapes.removed, hi]
      have present := (shapes.removedHeld _ (List.getElem_mem inside)).1
      rw [List.getElem_zip] at present
      exact present
  · exact fun _ h => f.kept_subset (f.mem_ruleRead.mp (List.mem_toFinset.mp h)).2
  · intro ρ took read
    have stays := (f.mem_ruleRead.mp (List.mem_toFinset.mp read)).2
    exact (f.mem_kept.mp stays).2 (f.mem_ruleTaken.mp (List.mem_toFinset.mp took))
  · exact fun ρ h => shapes.madeNew ρ (List.mem_toFinset.mp h)

/-- The three ports retain the order of the rows and tag rule uses
separately. The firing itself still records all the roles of a citation. -/
def tagged : Selection (O ⊕ R) where
  taken := f.selection.taken.map Sum.inl ++ f.ruleSelection.taken.map Sum.inr
  read := f.selection.read.map Sum.inl ++ f.ruleSelection.read.map Sum.inr
  made := f.selection.made.map Sum.inl ++ f.ruleSelection.made.map Sum.inr

variable [DecidableEq O]

private theorem enabled_iff {ι : Type*} [DecidableEq ι] (live : Finset ι) (p : Selection ι) :
    Enabled (fun _ : ι => ()) live (p.commit (T := Unit)) ↔
      (∀ i ∈ p.taken, i ∈ live) ∧ (∀ i ∈ p.read, i ∈ live) ∧
      (∀ i ∈ p.taken, i ∉ p.read) ∧ ∀ i ∈ p.made, i ∉ live := by
  constructor
  · intro h
    exact ⟨fun _ a => h.taken_subset (List.mem_toFinset.mpr a),
      fun _ a => h.kept_subset (List.mem_toFinset.mpr a),
      fun _ a b => Finset.disjoint_left.mp h.apart (List.mem_toFinset.mpr a) (List.mem_toFinset.mpr b),
      fun _ a => Finset.disjoint_left.mp h.fresh (List.mem_toFinset.mpr a)⟩
  · rintro ⟨taken,read,apart,fresh⟩
    exact ⟨fun _ a => taken _ (List.mem_toFinset.mp a), fun _ a => read _ (List.mem_toFinset.mp a),
      Finset.disjoint_left.mpr fun _ a b => apart _ (List.mem_toFinset.mp a) (List.mem_toFinset.mp b),
      Finset.disjoint_left.mpr fun _ a => fresh _ (List.mem_toFinset.mp a), fun _ q => nomatch q⟩

theorem enabled_tagged (shapes : f.RuleShapes ambient) :
    Enabled (fun _ : O ⊕ R => ()) (s.present.disjSum s.rules) (f.tagged.commit (T := Unit)) ↔
      Enabled (fun _ : O => ()) s.present (f.selection.commit (T := Unit)) := by
  obtain ⟨rt, rr, ra, rf⟩ := (enabled_iff ..).mp (f.rules_enabled shapes)
  simp [enabled_iff, Sum.forall, tagged]
  constructor
  · rintro ⟨⟨t,_⟩,⟨r,_⟩,⟨a,_⟩,m,_⟩
    exact ⟨t,r,fun x h h' => a x h x h' rfl,m⟩
  · rintro ⟨t,r,a,m⟩
    exact ⟨⟨t,rt⟩,⟨r,rr⟩,⟨fun x h y k e => a x h (e ▸ k),
      fun x h y k e => ra x h (e ▸ k)⟩,m,rf⟩

theorem fire_tagged :
    (f.result X).present.disjSum (f.result X).rules =
      fire (s.present.disjSum s.rules) (f.tagged.commit (T := Unit)) := by
  ext x
  cases x with
  | inl o =>
    rw [Finset.inl_mem_disjSum]
    change o ∈ fire s.present (f.selection.commit (T := Unit)) ↔ _
    simp [mem_fire, tagged, Selection.commit]
  | inr ρ =>
    rw [Finset.inr_mem_disjSum, f.mem_result_rules, f.mem_kept, mem_fire]
    simp [tagged, Selection.commit, mem_ruleTaken, show f.ruleSelection.made = f.madeRules from rfl]

end RFiring

/-- Expose both kinds of occurrence on the very same state and
firing. Only the visible store and the selected identifiers change. -/
def tracked (X : Frames Tm Hom) (O : Type uOcc) [DecidableEq O] (R : Type uR)
    [DecidableEq R] (E : Extensions.{uO, uH, uE} Hom) (codes : Codes Tm C Z) (ambient : Set C) :
    Interface.Step.Standard X (O ⊕ R) (RState Tm O R C Z) (fun s => RFiring O R E codes s) where
  frame s := s.frame
  knowledge s := s.knowledge
  present s := s.present.disjSum s.rules
  selection f := f.tagged
  target f := E.target f.ext
  extension f := E.weaken f.ext
  information f := f.information X
  transported f := (rstep X O R E codes ambient).transported f
  Shapes f := f.Shapes X ambient
  Holds f _ σ := f.Holds X σ
  Admits {s} f := f.Shapes X ambient ∧
    Enabled (fun _ : O ⊕ R => ()) (s.present.disjSum s.rules) (f.tagged.commit (T := Unit)) ∧
    X.Solvable (f.information X) ∧ X.Entails (f.information X) (fun _ σ => f.Holds X σ)
  admits_iff _ := Iff.rfl
  preparedResult f _ := f.result X
  present_preparedResult f _ := f.fire_tagged
  preparedSettle f _ := X.id (E.target f.ext)
  knowledge_preparedResult f _ := (Interface.Frames.applyStore_id (X := X) (f.information X)).symm

variable [DecidableEq O] [DecidableEq R]

/-- Testing joint availability admits exactly the original firings. -/
theorem tracked_iff (f : RFiring O R E codes s) :
    (tracked X O R E codes ambient).Admits f ↔ (rstep X O R E codes ambient).Admits f := by
  rw [(tracked X O R E codes ambient).admits_iff, (rstep X O R E codes ambient).admits_iff]
  exact and_congr_right fun shapes => and_congr_left' (f.enabled_tagged shapes.2.2)

/-- Every original run has the same firing word with both kinds visible. -/
def track : {s : RState Tm O R C Z} → (rstep X O R E codes ambient).toStep.Run s →
    (tracked X O R E codes ambient).toStep.Run s
  | _, .nil s => .nil s
  | _, .cons f h later => .cons f ((tracked_iff f).mpr h) (track later)

def forgetTracking : {s : RState Tm O R C Z} → (tracked X O R E codes ambient).toStep.Run s →
    (rstep X O R E codes ambient).toStep.Run s
  | _, .nil s => .nil s
  | _, .cons f h later => .cons f ((tracked_iff f).mp h) (forgetTracking later)

def trackEquiv : (rstep X O R E codes ambient).toStep.Run s ≃
    (tracked X O R E codes ambient).toStep.Run s where
  toFun := track
  invFun := forgetTracking
  left_inv r := by
    induction r with
    | nil => rfl
    | cons f h rest ih => exact congrArg (Interface.Step.Run.cons f h) ih
  right_inv r := by
    induction r with
    | nil => rfl
    | cons f h rest ih => exact congrArg (Interface.Step.Run.cons f h) ih

theorem track_observations (r : (rstep X O R E codes ambient).toStep.Run s) :
    (track r).word = r.word ∧ (track r).last = r.last := by
  induction r with
  | nil => exact ⟨rfl,rfl⟩
  | @cons t f _ later ih =>
    let head : (a : RState Tm O R C Z) × RFiring O R E codes a := ⟨t, f⟩
    exact ⟨congrArg (List.cons head) ih.1, ih.2⟩

#print axioms tracked_iff
#print axioms trackEquiv
#print axioms track_observations

section Retained

open Interface.Step.Run (replay)
open OccurrenceAllocationRenaming (Cursor finish)

/-- Check dependencies on both kinds using one creation cursor. The
cursor can be initialized at the start of the run or a previous cut. -/
theorem retained_iff {A B : Type} {D : Type*} [DecidableEq A] [DecidableEq B] {t : RState Tm A B C Z}
    (r : (rstep X A B E codes ambient).toStep.Run t) (uses : D → Finset (A ⊕ B))
    (c : Cursor (A ⊕ B)) {ds : List D}
    (initial : ∀ d ∈ ds, uses d ⊆ t.present.disjSum t.rules) (d : D) :
    d ∈ replay uses (track r) ds ↔ d ∈ ds ∧ ∀ x ∈ uses d,
      x ∈ r.last.present.disjSum r.last.rules ∧
        (finish c (track r).allocations).current x = c.current x := by
  rw [Interface.Step.Run.replay_creations uses (track r) c initial d]
  change (_ ∧ ∀ x ∈ uses d, x ∈ (track r).last.present.disjSum (track r).last.rules ∧ _) ↔ _
  rw [(track_observations r).2]

#print axioms retained_iff

end Retained

namespace TrackedExamples

open Interface.Step.Run (replay)
open OccurrenceAllocationRenaming (Cursor finish)

/-- Reuse the consumed message number for the next row produced by
the installed rule. All the previous tests of the rule still hold. -/
def recycled : RFiring ℕ ℕ Examples.E Relay.codes Relay.relayed :=
  { Relay.bumpFiring with selection := ⟨[1], [], [0]⟩ }

theorem recycled_admitted : recycled.Admits Examples.X (∅ : Set ℕ) := by
  obtain ⟨⟨fresh,rows,rules⟩,_,solved,holds⟩ := Relay.bump_admitted
  have same : recycled.RuleShapes ∅ :=
    ⟨rules.available, rules.arguments, rules.installed, rules.madeNodup, rules.madeLength,
      rules.madeNew, rules.removed, rules.removedNodup, rules.removedHeld, rules.published⟩
  refine ⟨⟨fresh, ⟨rows.1, List.nodup_singleton 0, rows.2.2⟩, same⟩, ?_, solved, holds⟩
  refine ⟨?_, ?_, ?_, ?_, fun _ q => nomatch q⟩ <;> decide

def recycledRun : (rstep Examples.X ℕ ℕ Examples.E Relay.codes ∅).toStep.Run (Relay.start 2) :=
  .cons (Relay.relayFiring 2) (Relay.relay_admitted 2) (.cons recycled recycled_admitted (.nil _))

/-- The row and the held rule both bear 0, both before and after the
run. Only the rule is the original occurrence. -/
theorem same_number :
    0 ∈ recycledRun.last.present ∧ 0 ∈ recycledRun.last.rules ∧
    replay (fun x => {x}) (track recycledRun) [Sum.inl 0, Sum.inr 0] = [Sum.inr 0] ∧
    (finish Cursor.initial (track recycledRun).allocations).current (Sum.inl 0) =
      Sum.inr (1, Sum.inl 0) ∧
    (finish Cursor.initial (track recycledRun).allocations).current (Sum.inr 0) =
      Sum.inl (Sum.inr 0) := by
  decide +kernel

/-- A rule used persistently can still remove itself explicitly. Its
reference is spent once, with no simultaneous retained read. -/
theorem self_removed :
    (tracked Examples.X ℕ ℕ Examples.E Removal.codes ∅).Admits (Removal.removeFiring 0 0) ∧
    (Removal.removeFiring 0 0).tagged.taken = [Sum.inl 0, Sum.inr 0] ∧
    (Removal.removeFiring 0 0).tagged.read = [] :=
  ⟨(tracked_iff _).mpr Removal.self_remove_admitted, by decide +kernel, by decide +kernel⟩

#print axioms same_number
#print axioms self_removed

end TrackedExamples

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.RuleOccurrences
