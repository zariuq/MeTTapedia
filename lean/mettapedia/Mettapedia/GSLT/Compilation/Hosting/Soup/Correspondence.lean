module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.Compiler
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.ReflectiveCalculus.ByInstantiation.Bisimulation
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.ReflectiveCalculus.ByInstantiation.Decision
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.ReflectiveCalculus.Encodings.Strict
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.ReflectiveCalculus.Encodings.Congruence
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation.Hosting
public import Mettapedia.GSLT.Compilation.Hosting.Measures
public import Mettapedia.GSLT.Core.Reducts

/-!
# The compiled reflective calculus, hosted

The source is the reflective calculus modulo its equations (`rhoSource`: the equation classes of closed
processes, a step between two classes when members take a step). The target is the step of the compiled program
(`rhoTarget`: the states of `stepOf rhoTyped`, a transition being an admitted firing).

* **The hosting** (`rhoHosting`): a `WeakCorrespondence`. A state hosts a class when it represents a member of it.
  Heating and clearing are silent and lower the potential, the least spine weight of a representation, which is
  the weight of what is still unheated (`administers_silent`). A communication is observed, and the state it
  reaches shows the class of the contractum. Every source step is silent firings and one communication. A state
  shows at most one class (`ByInstantiation.represents_functional`). Every class is hosted
  (`hosts_every_class`), and no run of the target diverges from a source state that terminates
  (`rhoHosting_terminates`).
* **Parallel composition, uniformly** (`rho_uniform`): a uniform translation of the reflective calculus into the
  step with restricted composition (the union of programs and the tensor of states, composable when the joint
  knowledge is solvable), every image carrying the compiled program. Relationally, the tensor of two representing
  states represents the composition (`rho_parallelIsUnion`).
* **The equations are absorbed** (`rho_absorbsEquations`): a state that represents a process represents every
  process equal to it.
* **No firing is spent on an equation** (`rho_quote_drop_in_one_firing`, `rho_inequivalent_refused`): an input at
  `@*@0` and an output at `@0` communicate in one firing, the knowledge identifying the two channels; channels
  that are not equal modulo the equations do not.
* **A heated state holds no residue** (`heated_holds_no_residue`): when every occurrence is labelled by a prime, no
  state with the same knowledge and labels and fewer occurrences represents the same process, and every process is
  held so (`held_without_residue`). Control: an occurrence of `0` is residue (`null_occurrence_is_residue`,
  `nil_holds_residue`). The
  knowledge is not measured here: every communication adds its equations, and no firing removes one.
* **The footprint of a reaction is its matched members**, for every soup presentation (`footprint_of_reaction`):
  an admitted firing of a reaction's rule takes one occurrence per member it takes, reads none, and those occurrences are gone
  from its result (`Hosting.taken_not_mem_result`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Soup

open Mettapedia.GSLT
open Mettapedia.GSLT.IndexedOperational.Reducts (quotientTheory)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily (observe_injective)
open Mettapedia.Languages.ProcessCalculi.RhoCalculus
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.LanguageDefGSLT
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation.Hosting
  (WeakCorrespondence SilentStep)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.ReflectiveCalculus.ByInstantiation

/-! ## Source and target -/

/-- **The source**: the reflective calculus modulo its equations. -/
abbrev rhoSource : GSLT := quotientTheory rhoLanguageDefGSLT

/-- **The target**: the step of the compiled program. -/
abbrev rhoTarget : GSLT := equalityGSLT State (LogicOverTheStep.StepSpan.Succ (stepOf rhoTyped).toStep)

/-- The class of a closed process. -/
abbrev classOf (P : RhoProcess) : rhoSource.Term := Quotient.mk rhoLanguageDefGSLT.equations P

/-- **A state hosts a class** when it represents a member of the class. -/
def Hosts (a : rhoSource.Term) (s : State) : Prop := ∃ P : RhoProcess, classOf P = a ∧ Represents s P

/-- The weights of the representations of a class at a state. -/
def weights (a : rhoSource.Term) (s : State) : Set ℕ :=
  {w | ∃ (P : RhoProcess) (value : ℕ → G [] .pr), classOf P = a ∧ RepresentsBy s P value ∧
    weightOf s.present value = w}

/-- **The potential**: the least spine weight of a representation, the weight of what is still unheated. -/
noncomputable def potential (a : rhoSource.Term) (s : State) : ℕ := sInf (weights a s)

theorem exists_least {a : rhoSource.Term} {s : State} (hosted : Hosts a s) :
    ∃ (P : RhoProcess) (value : ℕ → G [] .pr), classOf P = a ∧ RepresentsBy s P value ∧
      weightOf s.present value = potential a s := by
  obtain ⟨P, same, value, represented⟩ := hosted
  have nonempty : (weights a s).Nonempty := ⟨_, P, value, same, represented, rfl⟩
  exact Nat.sInf_mem nonempty

/-- **The transitions of the target**: communications and housekeeping, of the compiled program. -/
theorem rhoTarget_step {t t' : State} : rhoTarget.Step t t' ↔ Communicates t t' ∨ Administers t t' := by
  show LogicOverTheStep.StepSpan.Succ (stepOf rhoTyped).toStep t t' ↔ _
  rw [rho_step_eq]
  exact succ_iff t t'

theorem rhoSource_step {P P' : RhoProcess} (step : rhoLanguageDefGSLT.Step P P') :
    rhoSource.Step (classOf P) (classOf P') := by
  show ∃ s t, Quotient.mk _ s = classOf P ∧ Quotient.mk _ t = classOf P' ∧ rhoLanguageDefGSLT.Step s t
  exact ⟨P, P', rfl, rfl, step⟩

/-- **Housekeeping is silent**: it keeps the hosted class and lowers the potential. -/
theorem administers_silent {a : rhoSource.Term} {s s' : State} (hosted : Hosts a s) (fires : Administers s s') :
    Hosts a s' ∧ potential a s' < potential a s := by
  obtain ⟨P, value, same, represented, weight⟩ := exists_least hosted
  obtain ⟨value', represented', lower⟩ := administration_decreases represented fires
  refine ⟨⟨P, same, value', represented'⟩, ?_⟩
  calc potential a s' ≤ weightOf s'.present value' := Nat.sInf_le ⟨P, value', same, represented', rfl⟩
    _ < weightOf s.present value := lower
    _ = potential a s := weight

theorem silent_of_administers {a : rhoSource.Term} {s s' : State} (hosted : Hosts a s)
    (fires : Administers s s') : SilentStep rhoTarget Hosts potential a s s' := by
  obtain ⟨hosted', lower⟩ := administers_silent hosted fires
  exact And.intro (rhoTarget_step.mpr (Or.inr fires)) (And.intro hosted' lower)

theorem silent_run {a : rhoSource.Term} {s s₁ : State} (hosted : Hosts a s)
    (run : Relation.ReflTransGen Administers s s₁) :
    Hosts a s₁ ∧ Relation.ReflTransGen (SilentStep rhoTarget Hosts potential a) s s₁ := by
  induction run with
  | refl => exact ⟨hosted, .refl⟩
  | tail _ fires ih =>
      exact ⟨(administers_silent ih.1 fires).1, ih.2.tail (silent_of_administers ih.1 fires)⟩

/-! ## The hosting -/

/-- **The compiled reflective calculus hosts the reflective calculus modulo its equations.** -/
noncomputable def rhoHosting : WeakCorrespondence rhoSource rhoTarget where
  related := Hosts
  shows := Hosts
  shows_unique := by
    rintro a b t ⟨P, rfl, representsP⟩ ⟨Q, rfl, representsQ⟩
    exact Quotient.sound (represents_functional representsP representsQ)
  potential := potential
  readStep := by
    intro a t t' hosted stepped
    rcases rhoTarget_step.mp stepped with fires | fires
    · obtain ⟨P, rfl, value, represented⟩ := hosted
      obtain ⟨P', value', step, represented'⟩ := communication_sound represented fires
      exact Or.inr ⟨classOf P', rhoSource_step step, ⟨P', rfl, value', represented'⟩,
        ⟨P', rfl, value', represented'⟩⟩
    · exact Or.inl (administers_silent hosted fires)
  forward := by
    intro a b t hosted stepped
    obtain ⟨P, rfl, value, represented⟩ := hosted
    obtain ⟨Q, Q', sameQ, rfl, step⟩ :
        ∃ s t, Quotient.mk _ s = classOf P ∧ Quotient.mk _ t = b ∧ rhoLanguageDefGSLT.Step s t := stepped
    obtain ⟨target, step', equal⟩ := rhoProcessRewrites_resp_left (Quotient.exact sameQ) step
    obtain ⟨t₁, t₂, value₂, run, fires, represented₂⟩ := communication_complete represented step'
    have shown : Hosts (classOf Q') t₂ := ⟨target, (Quotient.sound equal).symm, value₂, represented₂⟩
    exact ⟨t₁, t₂, (silent_run ⟨P, rfl, value, represented⟩ run).2, rhoTarget_step.mpr (Or.inl fires), shown,
      shown⟩

/-- **Every class is hosted.** -/
theorem hosts_every_class (a : rhoSource.Term) : ∃ s, rhoHosting.related a s := by
  revert a
  refine Quotient.ind fun P => ?_
  obtain ⟨s, represented⟩ := every_process_represented P
  exact ⟨s, P, rfl, represented⟩

/-- **No added divergence**: from a state hosting a class of a terminating source state, the compiled program
has no infinite run. -/
theorem rhoHosting_terminates {a : rhoSource.Term} {t : State} (hosted : rhoHosting.related a t)
    (accessible : Acc (fun after before => rhoSource.Step before after) a) :
    Acc (fun after before => rhoTarget.Step before after) t :=
  rhoHosting.acc_of_acc accessible hosted

/-! ## Parallel composition and the equations -/

/-- **Uniform on parallel composition, with solvable joint knowledge**: a uniform translation of the reflective
calculus into the step with restricted composition, every image carrying the compiled program. -/
theorem rho_uniform :
    ∃ T : NullsOnTheStep.ParallelClosed.UniformTranslation
        (FragmentsOfTheStep.ReflectiveCalculus.Encodings.rhoParallel nameZero)
        (FragmentsOfTheStep.ReflectiveCalculus.Encodings.stepParallelSolvable nameZero),
      ∀ P, (T.map P).program = compile rhoTyped :=
  ⟨FragmentsOfTheStep.ReflectiveCalculus.Encodings.rhoIntoStepSolvable
      FragmentsOfTheStep.ReflectiveCalculus.Encodings.nameZero_closed, fun _ => rho_program_eq.symm⟩

/-- **Parallel composition is the tensor of states**: the tensor of a state that represents `P` and a state that
represents `Q` represents `P | Q`. -/
theorem rho_parallelIsUnion :
    ParallelIsUnion (fun (P : RhoProcess) (s : State) => Represents s P)
      FragmentsOfTheStep.ReflectiveCalculus.Encodings.par FragmentsOfTheStep.ReflectiveCalculus.Encodings.tensor
      (fun _ _ => True) :=
  fun P Q _ _ ⟨_, onP⟩ ⟨_, onQ⟩ _ =>
    ⟨_, FragmentsOfTheStep.ReflectiveCalculus.Encodings.tensor_represents onP onQ
      (FragmentsOfTheStep.ReflectiveCalculus.Encodings.fromProcess_par P Q)⟩

/-- **The equations are absorbed**: a state that represents a process represents every process equal to it, so an
equation step of the source costs no firing. -/
theorem rho_absorbsEquations :
    AbsorbsEquations (fun (P : RhoProcess) (s : State) => Represents s P) rhoProcessEquations.r :=
  fun P Q _ equal ⟨value, represented⟩ => ⟨value, { represented with
    inventory_eq := represented.inventory_eq.trans
      (congrArg Subtype.val ((CanonicalBag.fromProcess_eq_iff P Q).mpr equal)) }⟩

/-- **No firing is spent on an equation**: at a state representing a process with an input at `@*@0` and an
output at `@0`, the communication of the compiled program fires in one firing; the knowledge identifies the
channels. -/
theorem rho_quote_drop_in_one_firing {s : State} {P : RhoProcess} {value : ℕ → G [] .pr}
    (represented : RepresentsBy s P value) {o₁ o₂ o₃ : ℕ} (present₁ : o₁ ∈ s.present)
    (present₂ : o₂ ∈ s.present) (distinct : o₁ ≠ o₂) (fresh₃ : o₃ ∉ s.present)
    (shape₁ : value o₁ = inputT nameDropZero twinVar) (shape₂ : value o₂ = separatingOutput) :
    ∃ f : RuleSyntax.Firing ℕ (RuleSyntax.Contextual.declarations sig) (compile rhoTyped) s.frame,
      f.rule = rhoTyped.former.reactionRule rhoComm ∧ f.Admits (knowledgeOf rhoTyped.similarity) s :=
  ⟨commFiring s o₁ o₂ o₃, rfl,
    quote_drop_channels_admitted represented present₁ present₂ distinct fresh₃ shape₁ shape₂⟩

/-- **Negative control**: an input on `@(@0!(0))` and an output on `@0` are not equal modulo the equations, and
the communication of the compiled program between them is not admitted. -/
theorem rho_inequivalent_refused {s : State} {P : RhoProcess} {value : ℕ → G [] .pr}
    (represented : RepresentsBy s P value) {o₁ o₂ o₃ : ℕ} (present₁ : o₁ ∈ s.present)
    (present₂ : o₂ ∈ s.present) (distinct : o₁ ≠ o₂) (fresh₃ : o₃ ∉ s.present)
    (shape₁ : value o₁ = mismatchInput) (shape₂ : value o₂ = separatingOutput) :
    ¬ (commFiring s o₁ o₂ o₃ :
        RuleSyntax.Firing ℕ (RuleSyntax.Contextual.declarations sig) (compile rhoTyped) s.frame).Admits
      (knowledgeOf rhoTyped.similarity) s :=
  inequivalent_channels_refused represented present₁ present₂ distinct fresh₃ shape₁ shape₂

/-! ## Residue -/

/-- **A state with fewer occurrences**: the state with a proper subset of its occurrences, its frame, knowledge and
labels. -/
def FewerOccurrences (s' s : State) : Prop := ∃ D ⊂ s.present, s' = { s with present := D }

/-- **A heated state holds no residue**: when every occurrence of a representation is labelled by a prime, no state
with the same knowledge and labels and fewer occurrences represents the same process. -/
theorem heated_holds_no_residue {s : State} {P : RhoProcess} {value : ℕ → G [] .pr}
    (represented : RepresentsBy s P value) (heated : ∀ o ∈ s.present, spine (value o) = 0) :
    ¬ HoldsResidue (fun (P : RhoProcess) (s : State) => Represents s P) FewerOccurrences P s := by
  rintro ⟨_, ⟨D, fewer, rfl⟩, value', represented'⟩
  obtain ⟨g, solved⟩ := represented.solvable
  have same : inventoryOf D value' = inventoryOf D value := by
    unfold inventoryOf
    refine Finset.sum_congr rfl fun o member => ?_
    obtain ⟨u, at', similar⟩ := represented.determined g solved o (fewer.subset member)
    obtain ⟨u', at'', similar'⟩ := represented'.determined g solved o member
    have equal : u = u' := observe_injective (at'.symm.trans at'')
    subst equal
    rw [← FragmentsOfTheStep.ReflectiveCalculus.primes_canonicalize (read (value' o)),
      ← FragmentsOfTheStep.ReflectiveCalculus.primes_canonicalize (read (value o)),
      similar_canonical (similar_trans (similar_symm similar') similar)]
  have equal : inventoryOf s.present value = inventoryOf D value :=
    represented.inventory_eq.trans (represented'.inventory_eq.symm.trans same)
  have cards := congrArg Multiset.card equal
  rw [inventory_heated represented.closed heated,
    inventory_heated (fun o member => represented.closed o (fewer.subset member))
      (fun o member => heated o (fewer.subset member)), Multiset.card_map, Multiset.card_map] at cards
  exact (Finset.card_lt_card fewer).ne' cards

/-- **Every process is held without residue**: heating any representation reaches one whose occurrences are prime. -/
theorem held_without_residue (P : RhoProcess) :
    ∃ s, Represents s P ∧ ¬ HoldsResidue (fun (P : RhoProcess) (s : State) => Represents s P) FewerOccurrences P s := by
  obtain ⟨s, value, represented⟩ := every_process_represented P
  obtain ⟨s', value', -, represented', heated⟩ := heats_to_primes represented
  exact ⟨s', ⟨value', represented'⟩, heated_holds_no_residue represented' heated⟩

/-- **Control: an occurrence of `0` is residue**: the state without it represents the same process. -/
theorem null_occurrence_is_residue {s : State} {P : RhoProcess} {value : ℕ → G [] .pr}
    (represented : RepresentsBy s P value) {o : ℕ} (present : o ∈ s.present) (null : value o = zeroT) :
    HoldsResidue (fun (P : RhoProcess) (s : State) => Represents s P) FewerOccurrences P s := by
  classical
  refine ⟨{ s with present := s.present.erase o }, ⟨_, Finset.erase_ssubset present, rfl⟩, value,
    represented.solvable, fun g solved o' member => represented.determined g solved o' (Finset.mem_of_mem_erase member),
    fun o' member => represented.closed o' (Finset.mem_of_mem_erase member), ?_⟩
  have nothing : FragmentsOfTheStep.ReflectiveCalculus.primes (read (zeroT : G [] .pr)) = 0 :=
    FragmentsOfTheStep.ReflectiveCalculus.primes_zero
  refine Eq.trans ?_ represented.inventory_eq
  show ∑ o' ∈ s.present.erase o, FragmentsOfTheStep.ReflectiveCalculus.primes (read (value o')) =
    ∑ o' ∈ s.present, FragmentsOfTheStep.ReflectiveCalculus.primes (read (value o'))
  rw [← Finset.sum_erase_add s.present (fun o' => FragmentsOfTheStep.ReflectiveCalculus.primes (read (value o')))
    present]
  simp only [null, nothing, add_zero]

/-- The initial state of `0` holds residue: its one occurrence is labelled by `0`. -/
theorem nil_holds_residue :
    HoldsResidue (fun (P : RhoProcess) (s : State) => Represents s P) FewerOccurrences
      FragmentsOfTheStep.ReflectiveCalculus.Encodings.nil (initialState zeroT) :=
  null_occurrence_is_residue (initial_represents _ rfl) (Finset.mem_singleton_self 0) rfl

/-! ## Footprints -/

section Footprints

variable {S : Signature}

/-- **The footprint of a reaction is its matched members**: an admitted firing of the rule of a reaction takes one
occurrence for each member the reaction takes, and reads none. -/
theorem footprint_of_reaction (Pres : Presentation S) {s : RuleSyntax.State (RuleSyntax.Contextual.Terms S) ℕ}
    (f : RuleSyntax.Firing ℕ (RuleSyntax.Contextual.declarations S) (compile Pres) s.frame)
    (admitted : f.Admits (knowledgeOf Pres.similarity) s) (r : Reaction S Pres.former.proc)
    (isReaction : f.rule = Pres.former.reactionRule r) :
    (∀ o, o ∈ footprint (stepOf Pres).toStep f ↔ o ∈ f.selection.taken) ∧
      f.selection.taken.length = r.take.length := by
  obtain ⟨⟨-, -, -, takes, reads, -, -⟩, -⟩ := admitted
  rw [isReaction] at takes reads
  have noRead : f.selection.read = [] := List.eq_nil_of_length_eq_zero (by simpa using reads.symm)
  refine ⟨fun o => ?_, by simpa using takes.symm⟩
  rw [mem_footprint]
  change o ∈ f.selection.taken ∨ o ∈ f.selection.read ↔ o ∈ f.selection.taken
  rw [noRead]
  simp

end Footprints

#print axioms rhoHosting
#print axioms hosts_every_class
#print axioms rhoHosting_terminates
#print axioms rho_uniform
#print axioms rho_parallelIsUnion
#print axioms rho_absorbsEquations
#print axioms rho_quote_drop_in_one_firing
#print axioms rho_inequivalent_refused
#print axioms footprint_of_reaction
#print axioms heated_holds_no_residue
#print axioms held_without_residue
#print axioms nil_holds_residue

end Mettapedia.GSLT.Compilation.Hosting.Soup
