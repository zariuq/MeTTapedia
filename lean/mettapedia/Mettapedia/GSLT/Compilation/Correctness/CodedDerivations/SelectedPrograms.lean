module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.PartsOfTexts
public import Mettapedia.GSLT.Compilation.Correctness.FamilyEquality

/-!
# Choosing inferences and library facts in generated proof programs

The observation is the existence of an answer to a particular sequent.
There can be several derivations, with different orders and costs.
A program may restrict the authored inferences and make its own choice
of additional instances. An additional instance may even be discharged
by derivation in the receiving theory. No new answer then appears.

For converse transport it suffices to cover the source inferences and
to discharge the source instances in the selected program. No such
converse is required to justify a positive answer.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Selection

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.GSLT.Compilation.Hosting.Premises
open ParametricDecode (Declarations)
open ParametricSource (objects relations)
open FamilyFormation
open GuardedPremises (Query)

variable {K : Sorts} {d : Declarations K} {V : Type} [DecidableEq V] {B : Frame (objects d V)}
  {C : GuardedPremises.Interpretation B} {I J : Instances (relations d) B}
  {q : Query (relations d) B} {places : List Nat}

def Runs (d : Declarations K) {V : Type} [DecidableEq V] {B : Frame (objects d V)}
    (C : GuardedPremises.Interpretation B) (places : List Nat)
    (I : Instances (relations d) B) (q : Query (relations d) B) : Prop :=
  ∃ e, CallReturn.Evaluation (programWith (reconstructed (withRules d (part d.rules places))) B C I)
    (.call q) () e

variable (read : (readings d).isOk = true) (inside : ∀ i ∈ places, i < d.rules.length)

include read inside in
/-- The selected program closes precisely under the readings at the chosen
positions. Constructors, binders and dependency information are retained. -/
theorem runs_iff :
    Runs d C places I q ↔ ∀ D : Query (relations d) B → Prop,
      (∀ {Γ} {hs : GuardedPremises.Facts (relations d) B Γ} {j}, j ∈ hs → D ⟨Γ, hs, j⟩) →
        (∀ r ∈ part (found d) places, r.Holds B C D) → I.Holds D → D q := by
  rw [Runs, executionWith_iff, derivesWith_iff_readings (readings_part read inside)]
  constructor
  · intro proof D assumption holds
    refine proof D assumption ?_
    rintro r mem
    obtain ⟨a, present, rfl⟩ := List.mem_map.mp mem
    exact holds a present
  · intro proof D assumption holds
    exact proof D assumption (fun _ mem => holds _ (List.mem_map_of_mem mem))

include read inside in
/-- A proof may be reused even when an imported fact has been replaced
by a proof. Every *used* instance must still be admissible. -/
theorem discharge (realize : I.Holds (DerivesWith (reconstructed d) B C J))
    (ran : Runs d C places I q) : DerivesWith (reconstructed d) B C J q := by
  have closed := (closed_iff_readings (readings_found read) B C _).mp
    (derivesWith_closed (reconstructed d) B C J).1
  exact (runs_iff read inside).mp ran _ closed.1 (fun r mem => closed.2 r (mem_of_part mem)) realize

include read inside in
theorem sound (subset : I ≤ J) (ran : Runs d C places I q) :
    DerivesWith (reconstructed d) B C J q :=
  discharge read inside (fun ps j h => (derivesWith_closed (reconstructed d) B C J).2 ps j
    (subset ps j h)) ran

include read inside in
/-- Coverage of *positions* suffices. In the program one may duplicate
or permute those positions. -/
theorem complete (cover : ∀ i < d.rules.length, i ∈ places)
    (realize : J.Holds (DerivesWith (reconstructed (withRules d (part d.rules places))) B C I))
    (proof : DerivesWith (reconstructed d) B C J q) : Runs d C places I q := by
  have use {r} (mem : r ∈ found d) : r ∈ part (found d) places := by
    obtain ⟨i, bound, is⟩ := List.mem_iff_getElem.mp mem
    exact List.mem_filterMap.mpr ⟨i, cover i (bound.trans_eq (found_length read)),
      (List.getElem?_eq_getElem bound).trans (congrArg some is)⟩
  have closed := (closed_iff_readings (readings_part read inside) B C _).mp
    (derivesWith_closed _ B C I).1
  exact (executionWith_iff _ _ _ _ _).mpr
    ((derivesWith_iff_readings (readings_found read) B C J q).mp proof _ closed.1
      (fun r mem => closed.2 _ (List.mem_map_of_mem (use mem))) realize)

include read inside in
theorem agreement (cover : ∀ i < d.rules.length, i ∈ places) :
    Runs d C places I q ↔ DerivesWith (reconstructed d) B C I q :=
  ⟨sound read inside (le_refl _), complete read inside cover (derivesWith_closed _ _ _ _).2⟩

/-- Two searches may be combined using a larger selection. All that
is required is a place for each inference and permission for each
additional instance, even when both searches repeated the same step. -/
theorem extend {more : List Nat} (accepted : (readings d).isOk = true)
    (subset : ∀ i ∈ places, i ∈ more) (bounded : ∀ i ∈ more, i < d.rules.length)
    (keep : I ≤ J) (ran : Runs d C places I q) : Runs d C more J q := by
  refine (runs_iff accepted bounded).mpr fun D assumption holds further =>
    (runs_iff accepted (fun i h => bounded i (subset i h))).mp ran D assumption ?_
      (fun ps j inst => further ps j (keep ps j inst))
  intro r mem
  obtain ⟨i, within, found⟩ := List.mem_filterMap.mp mem
  exact holds r (List.mem_filterMap.mpr ⟨i, subset i within, found⟩)

/-- The existential observation is independent of the order of the
inferences. A failed search of an incomplete selection has no converse. -/
theorem permute {other : List Nat} (accepted : (readings d).isOk = true)
    (bounded : ∀ i ∈ places, i < d.rules.length) (same : ∀ i, i ∈ places ↔ i ∈ other) :
    Runs d C places I q ↔ Runs d C other I q :=
  ⟨extend accepted (fun i => (same i).mp) (fun i m => bounded i ((same i).mpr m)) (le_refl _),
    extend accepted (fun i => (same i).mpr) bounded (le_refl _)⟩

/-- With no additional instances, use the unextended program. -/
def Plain (d : Declarations K) {V : Type} [DecidableEq V] {B : Frame (objects d V)}
    (C : GuardedPremises.Interpretation B) (places : List Nat) (q : Query (relations d) B) : Prop :=
  ∃ e, CallReturn.Evaluation (program (withRules d (part d.rules places)) B C) (.call q) () e

theorem plain_iff : Plain d C places q ↔ Runs d C places ⊥ q := by
  rw [Plain, Runs, execution_iff, executionWith_iff]
  exact ⟨fun h => DerivesWith.of_derives _ _ _ _ h, fun h D c => h D c (fun _ _ never => False.elim never)⟩

include read inside in
theorem plain_sound (ran : Plain d C places q) : FamilyFormation.Derives d B C q :=
  fun D c => sound read inside (le_refl _) (plain_iff.mp ran) D c (fun _ _ never => False.elim never)

include read inside in
theorem plain_agreement (cover : ∀ i < d.rules.length, i ∈ places) :
    Plain d C places q ↔ FamilyFormation.Derives d B C q :=
  ⟨plain_sound read inside, fun h => plain_iff.mpr ((agreement read inside cover).mpr
    (DerivesWith.of_derives _ _ _ _ h))⟩

end Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Selection
