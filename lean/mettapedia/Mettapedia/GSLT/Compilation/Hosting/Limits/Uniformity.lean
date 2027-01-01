module

public import Mettapedia.GSLT.Compilation.Hosting.Measures
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NullsOnTheStep.ParallelClosed.PositiveTell
public import Mettapedia.GSLT.Compilation.Hosting.Soup.Correspondence
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.ReflectiveCalculus.Encodings.Junk
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.ReflectiveCalculus.Encodings.DividingLine
public import Mettapedia.GSLT.Compilation.Hosting.Bag
public import Mettapedia.GSLT.Compilation.Hosting.Restriction.Measures

/-!
# Uniform translations and parallel composition as union

Two notions of a hosting that respects parallel composition:

* `NullsOnTheStep.ParallelClosed.UniformTranslation`: a map, homomorphic on parallel composition up to the target's
  static equivalence on the pairs the source composes, preserving and reflecting reachable success;
* `Hosting.Measures.ParallelIsUnion`: a relation such that the union of two states related to two source states, when
  the two states compose, is related to the composition of the source states.

**How they are related** (`parallelIsUnion_of_uniform`, `uniform_iff_parallelIsUnion`). The relation of a uniform
translation (a target term is related to a source term when it is equivalent to its image) is parallel-is-union for
the composability that asks every two source terms they are related to to compose, when the static equivalence is
transitive and a congruence for the target's composition. Conversely, a map whose relation is parallel-is-union for
that composability, and which preserves and reflects reachable success, is a uniform translation when the static
equivalence is moreover reflexive and the source's composability holds along equivalent images. Parallel-is-union
alone says nothing of success: from the step under a program with no check into the bag calculus with no rules, the
relation "the bag is empty" relates every source term and is parallel-is-union for every composability, and there is
no uniform translation (`parallelIsUnion_not_uniform`).

**The separation in the hosting theory's terms** (`no_parallelIsUnion_hosting`). A relation from a switchable
calculus into a persistent one that relates every source term and is success sensitive is parallel-is-union for no
composability that lets the states of the switching pair compose, in particular not for the unrestricted one. The step
under a program with no check is switchable through a tell on a shared unknown (`PositiveTell`), so no such hosting
of it on the reduction of a rho rule set (`positiveStep_not_parallelIsUnion_rho`) or on a calculus of positive bag
rules (`positiveStep_not_parallelIsUnion_bag`) is parallel-is-union for the unrestricted composability. A relation
that relates every source term and is success sensitive exists (`characteristic_hosting`): parallel-is-union is what
fails.

**Composability, for three hostings on the step.** Whether parallel-is-union needs composability restricted depends
on the union: a union that keeps the two sides apart needs no restriction, a union that shares occurrences, unknowns or
issued names needs them apart.

* **The soup compiler's rho hosting** (`rho_composability`): the union is the tensor of states, which renames the
  unknowns and identities of the two sides apart, and parallel-is-union holds with every pair of states composable
  (`Soup.rho_parallelIsUnion`). Restricting the composability of the step to solvable joint knowledge is needed for
  something else: with every pair composable, a state whose knowledge has no solution, which represents no process,
  switches off the image of `@0!(0)`; with the restriction, no composable neighbour switches off any image
  (`Encodings.image_never_switched`).
* **The bag compiler's hosting** (`bag_composability`): the union is the side-by-side state, which shares identities
  and unknowns. Parallel-is-union holds for composable states (disjoint occurrences, knowledge solvable together), and
  each condition is needed: it fails when only the occurrences are asked apart (two atoms pinned by one unknown to
  different values), and when only the knowledge is asked empty (one atom beside itself).
* **Restriction as issued names** (`restriction_ledgers_apart`): the union of stores shares ledgers. Parallel-is-union
  holds when occurrences and ledgers are apart, and fails when only the occurrences are asked apart
  (`occurrences_apart_not_enough`): two stores with their occurrences apart that issued one name for two restrictions
  communicate on it in their union.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Limits

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NullsOnTheStep.ParallelClosed

universe u v

/-! ## Uniform translations and parallel-is-union -/

section Relate

/-- **Parallel-is-union is antitone in composability**: it holds for every composability with fewer pairs. -/
theorem parallelIsUnion_mono {S C : Type*} {related : S → C → Prop} {par : S → S → S} {union : C → C → C}
    {composable fewer : C → C → Prop} (smaller : ∀ c c', fewer c c' → composable c c')
    (holds : ParallelIsUnion related par union composable) : ParallelIsUnion related par union fewer :=
  fun _ _ _ _ related related' composes => holds related related' (smaller _ _ composes)

variable {L : ParallelCalculus.{u}} {M : ParallelCalculus.{v}}

/-- **The relation of a uniform translation is parallel-is-union**, for the composability that asks every two source
terms the two states are related to to compose, when the target's static equivalence is transitive and a congruence
for its composition. -/
theorem parallelIsUnion_of_uniform (τ : UniformTranslation L M)
    (trans : ∀ x y z, M.same x y → M.same y z → M.same x z)
    (congr : ∀ x x' y y', M.same x x' → M.same y y' → M.same (M.par x y) (M.par x' y')) :
    ParallelIsUnion (fun s c => M.same (τ.map s) c) L.par M.par
      (fun c c' => ∀ s s', M.same (τ.map s) c → M.same (τ.map s') c' → L.composable s s') :=
  fun s s' _ _ related related' composable =>
    trans _ _ _ (τ.homomorphic s s' (composable s s' related related')) (congr _ _ _ _ related related')

/-- **A map is a uniform translation exactly when its relation is parallel-is-union and it preserves and reflects
reachable success**, when the target's static equivalence is reflexive, transitive and a congruence for its
composition, and the source's composability holds along equivalent images. -/
theorem uniform_iff_parallelIsUnion (map : L.Term → M.Term) (refl : ∀ x, M.same x x)
    (trans : ∀ x y z, M.same x y → M.same y z → M.same x z)
    (congr : ∀ x x' y y', M.same x x' → M.same y y' → M.same (M.par x y) (M.par x' y'))
    (alongImages : ∀ s s' t t', L.composable s s' → M.same (map t) (map s) → M.same (map t') (map s') →
      L.composable t t') :
    (∃ τ : UniformTranslation L M, τ.map = map) ↔
      ParallelIsUnion (fun s c => M.same (map s) c) L.par M.par
          (fun c c' => ∀ s s', M.same (map s) c → M.same (map s') c' → L.composable s s') ∧
        (∀ s, L.Succeeds s → M.Succeeds (map s)) ∧ (∀ s, M.Succeeds (map s) → L.Succeeds s) := by
  constructor
  · rintro ⟨τ, rfl⟩
    exact ⟨parallelIsUnion_of_uniform τ trans congr, τ.preserves, τ.reflects⟩
  · rintro ⟨union, preserves, reflects⟩
    exact ⟨⟨map, fun s s' composable => union (refl (map s)) (refl (map s'))
      (fun t t' first second => alongImages s s' t t' composable first second), preserves, reflects⟩, rfl⟩

/-- **Parallel-is-union says nothing of success.** From the step under a program with no check into the bag calculus
with no rules, the relation "the bag is empty" relates every source term and is parallel-is-union for every
composability, and there is no uniform translation. -/
theorem parallelIsUnion_not_uniform :
    (∀ _ : PositiveTell.tellSource.Term, ∃ c : Multiset NamesOnTheStep.Expr, c = 0) ∧
      ParallelIsUnion (fun (_ : PositiveTell.tellSource.Term) (c : Multiset NamesOnTheStep.Expr) => c = 0)
        PositiveTell.tellSource.par (bagCalculus fun _ => False).par (fun _ _ => True) ∧
      IsEmpty (UniformTranslation PositiveTell.tellSource (bagCalculus fun _ => False)) := by
  refine ⟨fun _ => ⟨0, rfl⟩, fun _ _ c c' empty empty' _ => ?_,
    PositiveTell.no_uniformTranslation_bag fun _ (never : False) => never.elim⟩
  subst empty empty'
  show (0 : Multiset _) + 0 = 0
  rw [add_zero]

end Relate

/-! ## The separation, in the hosting theory's terms -/

section Separation

variable {L : ParallelCalculus.{u}} {M : ParallelCalculus.{v}}

/-- **No success-sensitive hosting of a switchable calculus on a persistent one is parallel-is-union for the
unrestricted composability**: a relation that relates every source term, and relates only terms that both succeed
or both do not, is not parallel-is-union when every two target states compose. -/
theorem no_parallelIsUnion_hosting (switchable : L.Switchable) (persistent : M.Persistent)
    {related : L.Term → M.Term → Prop} (hosted : ∀ s, ∃ c, related s c)
    (sensitive : ∀ s c, related s c → (L.Succeeds s ↔ M.Succeeds c)) :
    ¬ ParallelIsUnion related L.par M.par (fun _ _ => True) := by
  intro union
  obtain ⟨s, s', _, succeeds, blocked⟩ := switchable
  obtain ⟨c, onS⟩ := hosted s
  obtain ⟨c', onS'⟩ := hosted s'
  have composed := union onS onS' trivial
  exact blocked ((sensitive _ _ composed).mpr
    (persistent.succeeds_par c' ((sensitive _ _ onS).mp succeeds)))

section Rho

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open RhoSchema RhoQuotationClassFibres

/-- **No success-sensitive hosting of the step under a program with no check on the reduction of a rho rule set is
parallel-is-union for the unrestricted composability**, for every success component. -/
theorem positiveStep_not_parallelIsUnion_rho {Index : Type*} (rules : Index → RhoScopedParallelEvents.ProcessRule)
    (admitted : Index → Prop) (context : Ctx sig) (c : Process context)
    {related : PositiveTell.tellSource.Term → (rhoCalculus rules admitted context c).Term → Prop}
    (hosted : ∀ s, ∃ t, related s t)
    (sensitive : ∀ s t, related s t →
      (PositiveTell.tellSource.Succeeds s ↔ (rhoCalculus rules admitted context c).Succeeds t)) :
    ¬ ParallelIsUnion related PositiveTell.tellSource.par (rhoCalculus rules admitted context c).par
      (fun _ _ => True) :=
  no_parallelIsUnion_hosting PositiveTell.tellSource_switchable (rhoCalculus_persistent rules admitted context c)
    hosted sensitive

end Rho

/-- **No success-sensitive hosting of the step under a program with no check on a calculus of positive bag rules is
parallel-is-union for the unrestricted composability.** -/
theorem positiveStep_not_parallelIsUnion_bag
    {Γ : Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Equivalence.Rule NamesOnTheStep.Expr →
      Prop}
    (positive : ∀ ρ, Γ ρ → ρ.Positive)
    {related : PositiveTell.tellSource.Term → (bagCalculus Γ).Term → Prop} (hosted : ∀ s, ∃ t, related s t)
    (sensitive : ∀ s t, related s t → (PositiveTell.tellSource.Succeeds s ↔ (bagCalculus Γ).Succeeds t)) :
    ¬ ParallelIsUnion related PositiveTell.tellSource.par (bagCalculus Γ).par (fun _ _ => True) :=
  no_parallelIsUnion_hosting PositiveTell.tellSource_switchable (bagCalculus_persistent positive) hosted sensitive

open Classical in
/-- **Control: success-sensitive hostings exist.** Into the bag calculus with no rules, the relation "both succeed or
both do not" relates every term of the step under a program with no check and is success sensitive; by
`positiveStep_not_parallelIsUnion_bag` it is not parallel-is-union. -/
theorem characteristic_hosting :
    (∀ s, ∃ t : Multiset NamesOnTheStep.Expr,
        (PositiveTell.tellSource.Succeeds s ↔ (bagCalculus fun _ => False).Succeeds t)) ∧
      ¬ ParallelIsUnion
        (fun s (t : Multiset NamesOnTheStep.Expr) =>
          (PositiveTell.tellSource.Succeeds s ↔ (bagCalculus fun _ => False).Succeeds t))
        PositiveTell.tellSource.par (bagCalculus fun _ => False).par (fun _ _ => True) := by
  have hosted : ∀ s, ∃ t : Multiset NamesOnTheStep.Expr,
      (PositiveTell.tellSource.Succeeds s ↔ (bagCalculus fun _ => False).Succeeds t) := by
    intro s
    by_cases succeeds : PositiveTell.tellSource.Succeeds s
    · exact ⟨{NamesOnTheStep.IssuingControls.factT}, iff_of_true succeeds
        ((Controls.inert_succeeds_iff _).mpr (Multiset.mem_singleton_self _))⟩
    · exact ⟨0, iff_of_false succeeds fun empty =>
        Multiset.notMem_zero _ ((Controls.inert_succeeds_iff _).mp empty)⟩
  exact ⟨hosted, positiveStep_not_parallelIsUnion_bag (fun _ (never : False) => never.elim) hosted
    fun _ _ same => same⟩

end Separation

/-! ## Composability, for three hostings on the step -/

section Soup

open Mettapedia.Languages.ProcessCalculi.RhoCalculus
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.LanguageDefGSLT
open FragmentsOfTheStep.ReflectiveCalculus
open FragmentsOfTheStep.ReflectiveCalculus.ByInstantiation (Represents nameZero)

/-- **The soup compiler's rho hosting.** The tensor of two states that represent two processes represents their
composition, with every pair of states composable. With every pair of systems composable, a state whose knowledge
has no solution represents no process and switches off the image of `@0!(0)`; with composability restricted to
solvable joint knowledge, no composable neighbour switches off the image of any process. -/
theorem rho_composability :
    ParallelIsUnion (fun (P : RhoProcess) (s : ByInstantiation.State) => Represents s P) Encodings.par
        Encodings.tensor (fun _ _ => True) ∧
      (∀ P : RhoProcess, ¬ Represents Encodings.junk P) ∧
      ((Encodings.stepParallel nameZero).Succeeds
          ((Encodings.rhoIntoStep (ω := nameZero) (by decide)).map Encodings.outputNil) ∧
        ¬ (Encodings.stepParallel nameZero).Succeeds ((Encodings.stepParallel nameZero).par
          ((Encodings.rhoIntoStep (ω := nameZero) (by decide)).map Encodings.outputNil) Encodings.junkSystem)) ∧
      ∀ (P : RhoProcess) (T : Encodings.System),
        (Encodings.stepParallelSolvable nameZero).composable
          ((Encodings.rhoIntoStepSolvable Encodings.nameZero_closed).map P) T →
        (Encodings.stepParallelSolvable nameZero).Succeeds
          ((Encodings.rhoIntoStepSolvable Encodings.nameZero_closed).map P) →
        (Encodings.stepParallelSolvable nameZero).Succeeds ((Encodings.stepParallelSolvable nameZero).par
          ((Encodings.rhoIntoStepSolvable Encodings.nameZero_closed).map P) T) :=
  ⟨Soup.rho_parallelIsUnion, Encodings.junk_not_represented, Encodings.image_switched_off,
    fun P T composable succeeds => Encodings.image_never_switched Encodings.nameZero_closed P T composable succeeds⟩

end Soup

section BagHosting

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open NamesOnTheStep (Expr)
open RuleSyntax
open RuleSyntax.Presentation.Schematic
open RuleSyntax.Machines
open RootRewritesOnTheStep (encode encode_injective)

variable {relEnv : RelationEnv} {language : LanguageDef.Source} {program : List SRule}

/-- **The bag compiler's hosting.** Two states that host two bags host their sum side by side when their occurrences
are disjoint and their knowledge is solvable together, and each condition is needed: parallel-is-union fails when
only the occurrences are asked apart, and when only the knowledge of both states is asked empty. -/
theorem bag_composability (compiled : BagRewritesOnTheStep.compile language = .ok program) {p p' : Pattern}
    (different : p ≠ p') :
    ParallelIsUnion (fun (a : Multiset Pattern) (s : SState ℕ) => (Bag.stepWeak relEnv compiled).related a s)
        (fun a a' => a + a') Scope.beside Bag.Composable ∧
      ¬ ParallelIsUnion (fun (a : Multiset Pattern) (s : SState ℕ) => (Bag.stepWeak relEnv compiled).related a s)
        (fun a a' => a + a') Scope.beside (fun D C => Disjoint D.present C.present) ∧
      ¬ ParallelIsUnion (fun (a : Multiset Pattern) (s : SState ℕ) => (Bag.stepWeak relEnv compiled).related a s)
        (fun a a' => a + a') Scope.beside (fun D C => D.knowledge = [] ∧ C.knowledge = []) := by
  refine ⟨Bag.parallelIsUnion compiled, fun union => ?_, fun union => ?_⟩
  · obtain ⟨first, second, apart, nothing⟩ :=
      Bag.Controls.pinned_not_union (fun same => different (encode_injective same))
        (({p} + {p'} : Multiset Pattern).map encode)
    have hostsP :
        (Bag.stepWeak relEnv compiled).related ({p} : Multiset Pattern) (Bag.Controls.pinned 0 (encode p)) :=
      (Bag.stepWeak_related_iff compiled).mpr first
    have hostsP' :
        (Bag.stepWeak relEnv compiled).related ({p'} : Multiset Pattern) (Bag.Controls.pinned 1 (encode p')) :=
      (Bag.stepWeak_related_iff compiled).mpr second
    exact nothing ((Bag.stepWeak_related_iff compiled).mp (union hostsP hostsP' apart))
  · obtain ⟨reads, notUnion⟩ := Bag.Controls.overlap_not_union (encode p)
    have hostsP : (Bag.stepWeak relEnv compiled).related ({p} : Multiset Pattern) (rowState (encode p)) :=
      (Bag.stepWeak_related_iff compiled).mpr reads
    have composed := (Bag.stepWeak_related_iff compiled).mp (union hostsP hostsP ⟨rfl, rfl⟩)
    rw [Multiset.map_add, Multiset.map_singleton] at composed
    exact notUnion composed

end BagHosting

section RestrictionHosting

open Mettapedia.GSLT.Compilation.Hosting.Restriction
open Mettapedia.GSLT.Compilation.Hosting.Restriction.Controls (key_rename)
open Mettapedia.GSLT.Compilation.Hosting.Ledger (stateOf)
open Mettapedia.Languages.ProcessCalculi.PiCalculus (Process Name)

/-- **Occurrences apart are not enough.** The one-atom stores of `(νn)n̄a` and `(νn)n(y).0` have their occurrences
apart and both issued `n`; their union communicates on `n`, while `(νn)n̄a | (νn)n(y).0`, which the union of the first
store with the store of `(νm)m(y).0` holds with the ledgers apart, is stuck. -/
theorem occurrences_apart_not_enough {publicNames : Finset Name} {n m a y : Name} (aPublic : a ∈ publicNames)
    (nHidden : n ∉ publicNames) (mHidden : m ∉ publicNames) (different : n ≠ m) (yn : y ≠ n) :
    ¬ ParallelIsUnion (fun (P : Process) (σ : State) => Related publicNames (key P) σ) (· ||| ·) storeUnion
      (fun σ τ => Disjoint σ.1.present τ.1.present) := by
  intro parallel
  have send : Related publicNames (key (.nu n (.output n a))) (stateOf [n] [(.output n a, 0)]) := by
    have related := related_stateOf (sound_stateOf (publicNames := publicNames) (names := [n])
      (occurrences := [(.output n a, 0)]) (by simp [replicationFree]) (by simp [Process.freeNames, aPublic])
      (by simp [nHidden])) (List.nodup_singleton _) (List.nodup_singleton _)
    rwa [key_readback_one] at related
  have receive : Related publicNames (key (.nu n (.input n y .nil))) (stateOf [n] [(.input n y .nil, 1)]) := by
    have related := related_stateOf (sound_stateOf (publicNames := publicNames) (names := [n])
      (occurrences := [(.input n y .nil, 1)]) (by simp [replicationFree]) (by simp [Process.freeNames])
      (by simp [nHidden])) (List.nodup_singleton _) (List.nodup_singleton _)
    rwa [key_readback_one] at related
  have receive' : Related publicNames (key (.nu n (.input n y .nil))) (stateOf [m] [(.input m y .nil, 1)]) := by
    have related := related_stateOf (sound_stateOf (publicNames := publicNames) (names := [m])
      (occurrences := [(.input m y .nil, 1)]) (by simp [replicationFree]) (by simp [Process.freeNames])
      (by simp [mHidden])) (List.nodup_singleton _) (List.nodup_singleton _)
    rwa [key_readback_one, key_rename different yn] at related
  -- the union of the two stores that issued `n`, with their occurrences apart, communicates
  have shared := parallel send receive (by simp [stateOf])
  have admitted := communication_admits shared.sound (input := (.input n y .nil, 1)) (output := (.output n a, 0))
    (x := n) (y := y) (z := a) (R := .nil) (k := 2) rfl rfl (by simp [storeUnion, stateOf])
    (by simp [storeUnion, stateOf]) (by simp [storeUnion, stateOf])
  obtain ⟨b, stepped, -⟩ :=
    communicate_observed shared.shows admitted (x := n) (y := y) (z := a) (R := .nil) rfl rfl
  -- the union with the ledgers apart holds the same process, and is stuck
  have composable : Composable (stateOf [n] [(.output n a, 0)]) (stateOf [m] [(.input m y .nil, 1)]) := by
    refine ⟨by simp [stateOf], Set.disjoint_left.mpr fun k inN inM => different ?_⟩
    simp only [stateOf, Set.mem_ofPred_eq, List.mem_singleton] at inN inM
    exact inN.symm.trans inM
  have apart := parallelIsUnion publicNames send receive' composable
  refine stuck_of_apart apart (fun o member => ?_) (fun i iIn o oIn x y' z R isInput isOutput => ?_) b stepped
  · simp only [storeUnion, stateOf, Finset.mem_union, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
      or_false] at member
    rcases member with rfl | rfl <;> rfl
  · simp only [storeUnion, stateOf, Finset.mem_union, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
      or_false] at iIn oIn
    rcases iIn with rfl | rfl <;> rcases oIn with rfl | rfl <;> simp_all

/-- **Restriction as issued names.** The union of two stores whose occurrences and ledgers are apart holds the
composition of the processes they hold; the union of stores is not parallel-is-union when every pair of stores
composes, nor when only the occurrences are asked apart. -/
theorem restriction_ledgers_apart :
    ParallelIsUnion (fun (P : Process) (σ : State) => Related {"a"} (key P) σ) (· ||| ·) storeUnion Composable ∧
      ¬ ParallelIsUnion (fun (P : Process) (σ : State) => Related {"a"} (key P) σ) (· ||| ·) storeUnion
        (fun _ _ => True) ∧
      ¬ ParallelIsUnion (fun (P : Process) (σ : State) => Related {"a"} (key P) σ) (· ||| ·) storeUnion
        (fun σ τ => Disjoint σ.1.present τ.1.present) :=
  ⟨parallelIsUnion {"a"}, Controls.shared_ledger_at_names,
    occurrences_apart_not_enough (n := "n") (m := "m") (a := "a") (y := "y") Controls.controls_inhabited.1
      Controls.controls_inhabited.2.1 Controls.controls_inhabited.2.2.1 Controls.controls_inhabited.2.2.2.1
      Controls.controls_inhabited.2.2.2.2⟩

end RestrictionHosting

#print axioms parallelIsUnion_of_uniform
#print axioms uniform_iff_parallelIsUnion
#print axioms parallelIsUnion_not_uniform
#print axioms no_parallelIsUnion_hosting
#print axioms positiveStep_not_parallelIsUnion_rho
#print axioms positiveStep_not_parallelIsUnion_bag
#print axioms characteristic_hosting
#print axioms rho_composability
#print axioms bag_composability
#print axioms occurrences_apart_not_enough
#print axioms restriction_ledgers_apart

end Mettapedia.GSLT.Compilation.Hosting.Limits
