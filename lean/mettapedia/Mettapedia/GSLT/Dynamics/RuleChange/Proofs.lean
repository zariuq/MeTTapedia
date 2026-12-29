module

public import Mettapedia.GSLT.Dynamics.RuleChange.Histories
public import Mettapedia.GSLT.Core.InferenceColimits

/-!
# Which proofs survive a change of inference rules

An inference rule leads from premises to a conclusion. To prove is to run: the state is what has been proved so far, and
a rule that finds its premises there adds its conclusion (`Inferences.proving`). What can be proved from some hypotheses
is what a run can reach from them (`derives_iff_can`). So all that is said about changed rules can be said about proofs.

| about runs | about proofs |
|---|---|
| a run, with the names of its rules | a proof |
| `Can` | this can be proved |
| `Never` | this cannot be proved: for a contradiction, the theory is consistent |
| an invariant that a rule keeps | a model in which the rule holds (`keeps_model_iff`) |

* **A proof survives exactly if it uses shared rules only** (`survives_iff` for `proving`, and
  `derives_iff_exists_proof`).
* **What followed from any hypotheses still does**, exactly if each removed rule can be *derived* in the new theory: its
  conclusion follows from its premises there (`consequences_kept_iff`). These changes are the maps of inference theories
  (`consequences_kept_iff_translation`).
* **What was a theorem still is one**, exactly if each removed rule leads from old theorems which still are theorems to
  such a theorem (`theorems_kept_iff`). Such a rule need not be derivable. It is only *admissible*, and that can end when
  something else is added later: then its premises may become theorems and its conclusion not
  (`Controls.kept_until_more_comes`).
* **What could not be proved still can't**, if the added rules hold in the model that showed it
  (`not_derivable_after`). The shared ones need no second look.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory

namespace Mettapedia.GSLT.Dynamics.RuleChange

open Mettapedia.GSLT.InferenceTheory (Derives Holds Translation)

universe u v

/-- **Inference rules with names**: the rule of each name leads to the conclusion `x` from the premises `ps`. As in
`InferenceTheory.rule`, the conclusion is written first. -/
abbrev Inferences (Rule : Type u) (Judgment : Type v) := Rule → Judgment → List Judgment → Prop

namespace Inferences

variable {Rule : Type u} {Judgment : Type v} (infers : Inferences Rule Judgment)

/-- The inference theory with some of the rules. -/
def theory (A : Set Rule) : InferenceTheory.{v} := ⟨Judgment, fun x ps => ∃ r ∈ A, infers r x ps⟩

/-- **To prove is to run**: a rule that finds its premises among what is proved adds its conclusion. -/
def proving : Book Rule (Set Judgment) := fun r Γ Δ =>
  ∃ x ps, infers r x ps ∧ (∀ p ∈ ps, p ∈ Γ) ∧ Δ = insert x Γ

variable {infers} {A B : Set Rule} {Γ Δ M : Set Judgment} {x : Judgment}

/-- What is proved stays proved. -/
theorem proved_stays (run : infers.proving.Reach A Γ Δ) : Γ ⊆ Δ := by
  induction run with
  | refl => exact subset_rfl
  | tail _ step ih =>
      obtain ⟨_, _, _, _, _, _, rfl⟩ := step
      exact ih.trans (Set.subset_insert _ _)

/-- A proof goes through beside whatever else is proved. -/
theorem prove_beside (run : infers.proving.Reach A Γ Δ) (more : Set Judgment) :
    infers.proving.Reach A (Γ ∪ more) (Δ ∪ more) := by
  induction run with
  | refl => exact .refl
  | tail _ step ih =>
      obtain ⟨r, inA, x, ps, rule, there, rfl⟩ := step
      exact ih.tail ⟨r, inA, x, ps, rule, fun p inPs => .inl (there p inPs), (Set.insert_union ..)⟩

/-- **What follows from the hypotheses is what a run can reach from them.** -/
theorem derives_iff_can : (infers.theory A).Derives (· ∈ Γ) x ↔ infers.proving.Can A (x ∈ ·) Γ := by
  constructor
  · intro derived
    suffices each : ∀ y : (infers.theory A).Judgment, (infers.theory A).Derives (· ∈ Γ) y →
        infers.proving.Can A (y ∈ ·) Γ from each x derived
    intro y derived
    induction derived with
    | hyp known => exact ⟨Γ, .refl, known⟩
    | @infer x ps rule _ ih =>
        obtain ⟨r, inA, rule⟩ := rule
        have all : ∀ qs : List Judgment, (∀ q ∈ qs, infers.proving.Can A (q ∈ ·) Γ) →
            ∃ Δ, infers.proving.Reach A Γ Δ ∧ ∀ q ∈ qs, q ∈ Δ := by
          intro qs
          induction qs with
          | nil => exact fun _ => ⟨Γ, .refl, by simp⟩
          | cons q qs more =>
              intro each
              obtain ⟨Δ, run, there⟩ := more fun q' inQs => each q' (List.mem_cons_of_mem _ inQs)
              obtain ⟨Θ, run', there'⟩ := each q List.mem_cons_self
              have beside := prove_beside run' Δ
              rw [Set.union_eq_self_of_subset_left (proved_stays run)] at beside
              refine ⟨Θ ∪ Δ, run.trans beside, fun q' inList => ?_⟩
              rcases List.mem_cons.mp inList with rfl | inQs
              · exact .inl there'
              · exact .inr (there q' inQs)
        obtain ⟨Δ, run, there⟩ := all ps ih
        exact ⟨_, run.tail ⟨r, inA, x, ps, rule, there, rfl⟩, Set.mem_insert _ _⟩
  · rintro ⟨Δ, run, there⟩
    induction run generalizing x with
    | refl => exact .hyp there
    | tail _ step ih =>
        obtain ⟨r, inA, y, ps, rule, before, rfl⟩ := step
        rcases there with rfl | there
        · exact .infer ⟨r, inA, rule⟩ fun p inPs => ih (before p inPs)
        · exact ih there

/-- **A proof is a word of rules**, and it is a proof of a theory if the theory has all of them. -/
theorem derives_iff_exists_proof : (infers.theory A).Derives (· ∈ Γ) x ↔
    ∃ w : FreeMonoid Rule, (∀ r ∈ w.toList, r ∈ A) ∧ ∃ Δ, infers.proving.Along w.toList Γ Δ ∧ x ∈ Δ := by
  rw [derives_iff_can]
  constructor
  · rintro ⟨Δ, run, there⟩
    obtain ⟨w, run⟩ := (Book.reach_iff_exists_record (v := 1)).mp run
    obtain ⟨w', -, all, along⟩ := Book.recorded_reach_iff.mp run
    exact ⟨w', all, Δ, along, there⟩
  · rintro ⟨w, all, Δ, along, there⟩
    exact ⟨Δ, (Book.reach_iff_exists_record (v := 1)).mpr ⟨w, Book.recorded_reach_iff.mpr ⟨w, rfl, all, along⟩⟩, there⟩

/-! ## What can be proved -/

/-- **Every consequence is kept, from any hypotheses, exactly if each removed rule can be derived**: its conclusion
follows from its premises in the new theory. -/
theorem consequences_kept_iff (c : Change A B) :
    (∀ (Γ : Set Judgment) x, (infers.theory A).Derives (· ∈ Γ) x → (infers.theory B).Derives (· ∈ Γ) x) ↔
      ∀ r ∈ c.removed, ∀ x ps, infers r x ps → (infers.theory B).Derives (· ∈ ps) x := by
  constructor
  · intro kept r goes x ps rule
    exact kept {p | p ∈ ps} x (.infer ⟨r, goes.1, rule⟩ fun p inPs => .hyp inPs)
  · intro derived Γ x proof
    induction proof with
    | hyp known => exact .hyp known
    | @infer x ps rule _ ih =>
        obtain ⟨r, inA, rule⟩ := rule
        by_cases stays : r ∈ c.shared
        · exact .infer ⟨r, c.new stays, rule⟩ ih
        · have cut : ∀ y, (infers.theory B).Derives (· ∈ ps) y → (infers.theory B).Derives (· ∈ Γ) y := by
            intro y proof
            induction proof with
            | hyp inPs => exact ih _ inPs
            | infer rule _ ih' => exact .infer rule ih'
          exact cut x (derived r ⟨inA, stays⟩ x ps rule)

/-- **These changes are the maps of inference theories** that leave the judgments as they are. -/
theorem consequences_kept_iff_translation :
    (∀ (Γ : Set Judgment) x, (infers.theory A).Derives (· ∈ Γ) x → (infers.theory B).Derives (· ∈ Γ) x) ↔
      ∃ f : Translation (infers.theory A) (infers.theory B), f.map = id := by
  constructor
  · intro kept
    refine ⟨⟨id, fun {x ps} rule {Γ} each => ?_⟩, rfl⟩
    have cut : ∀ y, (infers.theory B).Derives (· ∈ ps) y → (infers.theory B).Derives Γ y := by
      intro y proof
      induction proof with
      | hyp inPs => exact each _ inPs
      | infer rule _ ih => exact .infer rule ih
    exact cut x (kept {p | p ∈ ps} x (.infer rule fun p inPs => .hyp inPs))
  · rintro ⟨⟨_, realize⟩, rfl⟩ Γ x proof
    let f : Translation (infers.theory A) (infers.theory B) := ⟨id, realize⟩
    exact f.derives (Δ := (· ∈ Γ)) (fun y known => .hyp known) proof

/-- **Every theorem is kept exactly if each removed rule is admissible**: it leads from old theorems that still are
theorems to one that still is. -/
theorem theorems_kept_iff (c : Change A B) : (∀ x, (infers.theory A).Holds x → (infers.theory B).Holds x) ↔
    ∀ r ∈ c.removed, ∀ x ps, infers r x ps → (∀ p ∈ ps, (infers.theory A).Holds p ∧ (infers.theory B).Holds p) →
      (infers.theory B).Holds x := by
  constructor
  · intro kept r goes x ps rule each
    exact kept x (.infer ⟨r, goes.1, rule⟩ fun p inPs => (each p inPs).1)
  · intro admissible x proof
    induction proof with
    | hyp none => exact none.elim
    | @infer x ps rule premises ih =>
        obtain ⟨r, inA, rule⟩ := rule
        by_cases stays : r ∈ c.shared
        · exact .infer ⟨r, c.new stays, rule⟩ ih
        · exact admissible r ⟨inA, stays⟩ x ps rule fun p inPs => ⟨premises p inPs, ih p inPs⟩

/-! ## What cannot be proved -/

/-- **An invariant of the form "all that is proved is true in `M`" is a model**: a rule keeps it exactly if it holds in
`M`, that is, leads from what is true there to what is true there. -/
theorem keeps_model_iff : infers.proving.Keeps A (· ⊆ M) ↔
    ∀ r ∈ A, ∀ x ps, infers r x ps → (∀ p ∈ ps, p ∈ M) → x ∈ M := by
  constructor
  · intro keeps r inA x ps rule each
    exact keeps r inA (s := {p | p ∈ ps}) ⟨x, ps, rule, fun _ inPs => inPs, rfl⟩ (fun p inPs => each p inPs)
      (Set.mem_insert _ _)
  · rintro holds r inA Γ _ ⟨x, ps, rule, there, rfl⟩ inside
    exact Set.insert_subset (holds r inA x ps rule fun p inPs => inside (there p inPs)) inside

/-- **What could not be proved still can't**, if the added rules hold in the model that showed it. -/
theorem not_derivable_after (c : Change A B) (old : ∀ r ∈ A, ∀ x ps, infers r x ps → (∀ p ∈ ps, p ∈ M) → x ∈ M)
    (added : ∀ r ∈ c.added, ∀ x ps, infers r x ps → (∀ p ∈ ps, p ∈ M) → x ∈ M) (hypotheses : Γ ⊆ M) (out : x ∉ M) :
    ¬ (infers.theory B).Derives (· ∈ Γ) x := fun derived =>
  Book.never_iff_not_can.mp (Book.never_after c (keeps_model_iff.mpr old) (keeps_model_iff.mpr added) hypotheses
    fun _ inside there => out (inside there)) (derives_iff_can.mp derived)

/-! ## Examples -/

namespace Controls

/-- One rule: from the judgment `0` it leads to the judgment `1`. -/
def onward : Inferences Unit ℕ := fun _ x ps => x = 1 ∧ ps = [0]

/-- Without rules only the hypotheses can be proved. -/
theorem no_rules {hypotheses : ℕ → Prop} {x : ℕ} (proof : (onward.theory ∅).Derives hypotheses x) : hypotheses x := by
  suffices all : ∀ y : (onward.theory ∅).Judgment, (onward.theory ∅).Derives hypotheses y → hypotheses y from all x proof
  intro y proof
  cases proof with
  | hyp known => exact known
  | infer rule _ => obtain ⟨_, inNone, _⟩ := rule; exact inNone.elim

/-- **A theorem kept, a consequence lost.** The rule is taken out. There were no theorems, so all of them are kept, and
the rule was admissible in the theory without it. But as soon as `0` is there, `1` followed and doesn't any more. -/
theorem kept_until_more_comes : (∀ x, (onward.theory {()}).Holds x → (onward.theory ∅).Holds x) ∧
    (onward.theory {()}).Derives (· ∈ ({0} : Set ℕ)) (1 : ℕ) ∧
      ¬ (onward.theory ∅).Derives (· ∈ ({0} : Set ℕ)) (1 : ℕ) := by
  refine ⟨(theorems_kept_iff (infers := onward) (.keepAll {()} ∅)).mpr ?_,
    .infer ⟨(), rfl, rfl, rfl⟩ fun p inPs => .hyp (List.mem_singleton.mp inPs),
    fun proof => absurd (Set.mem_singleton_iff.mp (no_rules proof)) (by decide)⟩
  rintro r - x ps ⟨-, rfl⟩ each
  exact (no_rules (each (0 : ℕ) (List.mem_singleton_self _)).2).elim

end Controls

end Inferences

#print axioms Inferences.derives_iff_exists_proof
#print axioms Inferences.consequences_kept_iff
#print axioms Inferences.consequences_kept_iff_translation
#print axioms Inferences.theorems_kept_iff
#print axioms Inferences.not_derivable_after
#print axioms Inferences.Controls.kept_until_more_comes

end Mettapedia.GSLT.Dynamics.RuleChange
