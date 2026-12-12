module

public import Mettapedia.GSLT.Compilation.Hosting.Restriction.Placement
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.NamedStaticAdequacy
public import Mettapedia.GSLT.LanguageDef.RestrictionBlocks.ReplicationLaws
public import Mettapedia.GSLT.LanguageDef.RestrictionBlocks.ReplicationCompleteness
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.PiNamedAdequacy

/-!
# The source with replication: π read modulo the static theory of its presentation

The source system (`Restriction.source`) reads a named process through its key, the canonical form of its translation
into π's presentation. Its congruence is the static theory of the presentation.

* **The key decides the presentation's static theory** (`key_eq_iff`): two processes have one key exactly when the
  declared laws relate their translations. Parallel composition is a bag with unit `0`; binders are nameless, so
  α-conversion is identity; the declared laws are those of restriction (`(νx)0 = 0`, exchange, scope extrusion) and
  of replication: `!P = P | !P`, `!0 = 0`, `!!P = !P`, `!(P | Q) = !P | !Q` and `!P | !P = !P`.
* **The key contains structural congruence** (`key_eq_of_congruent`), the unfolding of a replicated input included
  (`key_unfold`). It is a congruence for parallel composition and restriction (`key_nu`, `key_nuList`).
* **It is strictly coarser**: a replicated input beside a copy of itself has the key of one copy (`key_idempotent`),
  and the two are not structurally congruent (`not_congruent_idempotent`). The replicated inputs outside every prefix,
  counted with multiplicity, are invariant under structural congruence (`servers_congruent`).
* **The coarser theory changes no step** (`source_step_iff`): the steps of a key are the reductions of any one process
  with that key, read through their keys. Which process stands for a key does not matter.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Replication

open Mettapedia.Languages.ProcessCalculi.PiCalculus (Process Name Congruent StructuralCongruence parList nuList
  parList_perm)
open Mettapedia.Languages.ProcessCalculi.PiCalculus.PiCalcInstance (piToPattern piCalc piToPattern_hasType
  piToPattern_admissible)
open Mettapedia.Languages.ProcessCalculi.PiCalculus.Blocks (piRepBlock)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ContextualStep (engineBasePremises)
open Mettapedia.OSLF.MeTTaIL.DerivedContexts (OneHoleContext)
open Mettapedia.GSLT.LanguageDef.EquationSemantics (EquationEquiv equationEquiv_fill)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks (SortedEquiv equationEquiv_iff_canonR_eq
  replicate_idempotent_equivalent)
open Mettapedia.OSLF.NativeTypes.GeneratedLogic.PiPrenexForms (canon canonical names_context)
open Mettapedia.OSLF.NativeTypes.GeneratedLogic.PiPartners (Reduces equivalent_of_canon_eq)
open Mettapedia.OSLF.NativeTypes.GeneratedLogic.PiNamed (translation_process named_reduces reduces_named
  reduces_source)
open Mettapedia.GSLT.Compilation.Hosting.Restriction (key key_eq_of_congruent source)

/-! ## The congruence of the key -/

/-- **Two processes have one key exactly when the laws of π's presentation relate their translations.** -/
theorem key_eq_iff {P Q : Process} :
    key P = key Q ↔ EquationEquiv (engineBasePremises RelationEnv.empty) piCalc (piToPattern P) (piToPattern Q) := by
  unfold key canon
  rw [ite_eq_left (translation_process P), ite_eq_left (translation_process Q)]
  exact (equationEquiv_iff_canonR_eq (block := piRepBlock) names_context (piToPattern_hasType P)
    (piToPattern_hasType Q) (piToPattern_admissible P).object (piToPattern_admissible Q).object).symm

/-- **A replicated input and its unfolding have one key.** -/
theorem key_unfold (x y : Name) (P : Process) :
    key (.replicate x y P) = key (Process.input x y P ||| Process.replicate x y P) :=
  key_eq_of_congruent ⟨.replicate_unfold x y P⟩

/-- **A replicated input beside a copy of itself has the key of one copy**: the presentation declares
`!P | !P = !P`. -/
theorem key_idempotent (x y : Name) (P : Process) :
    key (Process.replicate x y P ||| Process.replicate x y P) = key (.replicate x y P) := by
  rw [key_eq_iff]
  have law := replicate_idempotent_equivalent (language := piCalc) (block := piRepBlock)
    (piToPattern_hasType (.input x y P))
  exact SortedEquiv.toEquationEquiv law

/-- **The key is a congruence for restriction.** -/
theorem key_nu (x : Name) {P Q : Process} (same : key P = key Q) : key (.nu x P) = key (.nu x Q) := by
  rw [key_eq_iff] at same ⊢
  have closed := Mettapedia.Languages.ProcessCalculi.PiCalculus.PrenexForm.close_equivalent x same
  simpa [piToPattern, OneHoleContext.fill] using equationEquiv_fill (.apply "PiNu" [] (.lambda none .hole) []) closed

theorem key_nuList (names : List Name) {P Q : Process} (same : key P = key Q) :
    key (nuList names P) = key (nuList names Q) := by
  induction names with
  | nil => exact same
  | cons name names inner => exact key_nu name inner

/-! ## Replicated inputs outside every prefix -/

/-- **The replicated inputs of a process outside every prefix**, counted with multiplicity. -/
def servers : Process → ℕ
  | .nil => 0
  | .par P Q => servers P + servers Q
  | .input _ _ _ => 0
  | .output _ _ => 0
  | .nu _ P => servers P
  | .replicate _ _ _ => 1

theorem servers_renameFree (P : Process) (y z : Name) : servers (P.renameFree y z) = servers P := by
  induction P with
  | nil => rfl
  | par P Q first second => simp only [Process.renameFree, servers, first, second]
  | input x w P _ => simp only [Process.renameFree, servers]
  | output x w => simp only [Process.renameFree, servers]
  | nu x P inner =>
      simp only [Process.renameFree, servers]
      split_ifs
      · rfl
      · exact inner
  | replicate x w P _ => simp only [Process.renameFree, servers]

theorem servers_substitute : ∀ (size : ℕ) (P : Process), P.nodeCount < size → ∀ y z : Name,
    servers (P.substitute y z) = servers P
  | 0, _, small, _, _ => absurd small (Nat.not_lt_zero _)
  | size + 1, P, small, y, z => by
      cases P with
      | nil => simp [servers]
      | par P Q =>
          simp only [Process.nodeCount] at small
          rw [Process.substitute]
          simp only [servers]
          rw [servers_substitute size P (by omega) y z, servers_substitute size Q (by omega) y z]
      | input x w P =>
          rw [Process.substitute]
          split_ifs <;> rfl
      | output x w =>
          rw [Process.substitute]
          rfl
      | nu x P =>
          simp only [Process.nodeCount] at small
          rw [Process.substitute]
          split_ifs
          · rfl
          · simp only [servers]
            rw [servers_substitute size _ (by rw [Process.nodeCount_renameFree]; omega) y z, servers_renameFree]
          · simp only [servers]
            exact servers_substitute size P (by omega) y z
      | replicate x w P =>
          rw [Process.substitute]
          split_ifs <;> rfl

/-- **Structural congruence keeps the replicated inputs outside every prefix**: unfolding puts its copy under a
prefix. -/
theorem servers_congruent : ∀ {P Q : Process}, StructuralCongruence P Q → servers P = servers Q
  | _, _, .refl _ => rfl
  | _, _, .symm _ _ inner => (servers_congruent inner).symm
  | _, _, .trans _ _ _ first second => (servers_congruent first).trans (servers_congruent second)
  | _, _, .par_cong _ _ _ _ first second => by
      simp only [servers, servers_congruent first, servers_congruent second]
  | _, _, .input_cong _ _ _ _ _ => rfl
  | _, _, .nu_cong _ _ _ inner => by simp only [servers, servers_congruent inner]
  | _, _, .replicate_cong _ _ _ _ _ => rfl
  | _, _, .par_comm _ _ => by simp only [servers]; omega
  | _, _, .par_assoc _ _ _ => by simp only [servers]; omega
  | _, _, .par_nil_left _ => by simp only [servers]; omega
  | _, _, .par_nil_right _ => by simp only [servers]; omega
  | _, _, .nu_nil _ => rfl
  | _, _, .nu_par _ _ _ _ => rfl
  | _, _, .nu_swap _ _ _ => rfl
  | _, _, .alpha_input _ _ _ _ _ _ => rfl
  | _, _, .alpha_nu _ _ P _ => by
      simp only [servers]
      exact (servers_substitute _ P (Nat.lt_succ_self _) _ _).symm
  | _, _, .alpha_replicate _ _ _ _ _ _ => rfl
  | _, _, .replicate_unfold _ _ _ => by simp only [servers, Nat.zero_add]

/-- **Two copies of a replicated input are not structurally congruent to one**, though they have its key: the key
is strictly coarser than structural congruence. -/
theorem not_congruent_idempotent (x y : Name) (P : Process) :
    ¬ Congruent (Process.replicate x y P ||| Process.replicate x y P) (.replicate x y P) := by
  rintro ⟨derivation⟩
  have same := servers_congruent derivation
  simp only [servers] at same
  omega

/-- **The key is strictly coarser than structural congruence**, at every replicated input. -/
theorem key_strictly_coarser (x y : Name) (P : Process) :
    key (Process.replicate x y P ||| Process.replicate x y P) = key (.replicate x y P) ∧
      ¬ Congruent (Process.replicate x y P ||| Process.replicate x y P) (.replicate x y P) :=
  ⟨key_idempotent x y P, not_congruent_idempotent x y P⟩

/-! ## The steps of a key -/

/-- **The steps of a key are the reductions of each process with that key**, read through their keys. -/
theorem source_step_iff {P : Process} {b : Pattern} :
    source.Step (key P) b ↔ ∃ Q : Process, Nonempty (P ⇝ Q) ∧ key Q = b := by
  constructor
  · rintro ⟨P', Q', sameP, rfl, reduction⟩
    have PIn := translation_process P
    have PIn' := translation_process P'
    obtain ⟨T, reducesP', Q'', congruentQ, equivalentQ⟩ := named_reduces reduction
    have reducesP : Reduces (piToPattern P) T :=
      reduces_source PIn' PIn (equivalent_of_canon_eq PIn' PIn sameP) reducesP'
    obtain ⟨Q, reductionQ, equivalent⟩ := reduces_named reducesP
    refine ⟨Q, reductionQ, ?_⟩
    calc key Q = canon T := canonical.same (translation_process Q) equivalent
      _ = key Q'' := (canonical.same (translation_process Q'') equivalentQ).symm
      _ = key Q' := key_eq_of_congruent congruentQ
  · rintro ⟨Q, reduction, rfl⟩
    exact ⟨P, Q, rfl, rfl, reduction⟩

#print axioms key_eq_iff
#print axioms key_unfold
#print axioms key_idempotent
#print axioms key_nuList
#print axioms servers_congruent
#print axioms not_congruent_idempotent
#print axioms key_strictly_coarser
#print axioms source_step_iff

end Mettapedia.GSLT.Compilation.Hosting.Replication
