module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Dependence
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.SelectedPrograms

/-!
# Removing unrelated diagnostics

An auxiliary inference may use tests which are unavailable in the
logic. Its premises are irrelevant if none of its conclusions can
contribute to a question of interest. Check the vocabulary of premises
only for the inferences retained by that question. This also applies
to a question after an arbitrary choice of search program.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CodedDerivations

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation (Reading readings ClosedOf DerivesWith EqualityLaw Instances closed_iff_readings
  equality_iff reconstructed)
open GuardedPremises (Query Facts)
open ParametricDecode (Declarations)
open ParametricSource (objects)

variable {K : Sorts} {k : Declarations K} {F : FormerPlaces K}
    {p : Nat → Bool} {places : List Nat}

def inspect (F : FormerPlaces K) (r : Reading k) : InferenceCode × Bool :=
  (clauseOf F r,fitting r)

def relevant (p : Nat → Bool) (x : InferenceCode × Bool) :=
  !x.1.concludes p || (x.2 && x.1.staysIn p)

structure Projection (F : FormerPlaces K) (k : Declarations K) (p : Nat → Bool)
    (places : List Nat) : Prop where
  read : (readings k).isOk = true
  inside : ∀ i ∈ places, i < k.rules.length
  included : ∀ r ∈ found k, (clauseOf F r).concludes p = true →
    fitting r = true ∧ (clauseOf F r).staysIn p = true ∧ r ∈ part (found k) places

namespace Projection

theorem of_tests {codes : List (InferenceCode × Bool)}
    (accepted : (readings k).isOk = true) (items : (found k).map (inspect F) = codes)
    (size : places.all (Nat.blt · codes.length) = true)
    (covered : concludedAt p (codes.map Prod.fst) places = true)
    (closed : codes.all (relevant p) = true) :
    Projection F k p places := by
  have count : codes.length = k.rules.length := by
    rw [← items,List.length_map,found_length accepted]
  refine ⟨accepted,fun i h => count ▸ Nat.blt_eq.mp (List.all_eq_true.mp size i h),?_⟩
  intro r mem active
  have c := List.all_eq_true.mp closed (inspect F r) (items ▸ List.mem_map_of_mem mem)
  simp only [relevant,inspect,active,Bool.not_true,Bool.false_or,Bool.and_eq_true] at c
  obtain ⟨i,atRule⟩ := List.getElem?_of_mem mem
  have located : (codes.map Prod.fst)[i]? = some (clauseOf F r) := by
    rw [← items,List.getElem?_map,List.getElem?_map,atRule]
    rfl
  exact ⟨c.1,c.2,List.mem_filterMap.mpr ⟨i,place_of_concludedAt covered located active,atRule⟩⟩

variable {V : Type} [DecidableEq V] {B : Frame (objects k V)}
    {C : GuardedPremises.Interpretation B}
    {told : Instances (table (declared k.judgments) (claims K)) B}
    {q : Query (table (declared k.judgments) (claims K)) B}
    (cut : Projection F k p places)

include cut

set_option smartUnfolding false in
theorem answers_iff
    (asked : ∀ ps r, told ps r → Concerns F p r → ∀ a ∈ ps, Concerns F p a)
    (here : Concerns F p q) :
    AnswersWith k C told q ↔
      AnswersWith (withRules k (part k.rules places)) C (fun ps r => told ps r ∧ Concerns F p r) q := by
  constructor
  · intro answered D closed further
    obtain ⟨laws,lines⟩ := (Instances.holds_sup _ _ _).mp further
    let restored := fun a => Concerns F p a → D a
    refine answered restored ?_ ((Instances.holds_sup _ _ _).mpr
      ⟨(equality_iff _).mpr (equality_concerning ((equality_iff _).mp laws)),
        fun ps r it given concerned => lines ps r ⟨it,concerned⟩
          fun a mem => given a mem (asked ps r it concerned a mem)⟩) here
    obtain ⟨assumed,holds⟩ := (closed_iff_readings (readings_part cut.read cut.inside) B C D).mp closed
    refine (closed_iff_readings (readings_found cut.read) B C restored).mpr
      ⟨fun mem _ => assumed mem,fun r mem => ?_⟩
    by_cases active : (clauseOf F r).concludes p = true
    · obtain ⟨fit,stays,belongs⟩ := cut.included r mem active
      exact holds_concerning fit stays (fun _ => holds _ (List.mem_map_of_mem belongs))
    · intro Ω σ θ hs premises concerned
      exact (active ((concludes_code r).trans concerned)).elim
  · intro answered D closed further
    obtain ⟨laws,lines⟩ := (Instances.holds_sup _ _ _).mp further
    obtain ⟨assumed,holds⟩ := (closed_iff_readings (readings_found cut.read) B C D).mp closed
    refine answered D ((closed_iff_readings (readings_part cut.read cut.inside) B C D).mpr
      ⟨assumed,fun r mem => ?_⟩) ((Instances.holds_sup _ _ _).mpr ⟨laws,fun ps r h => lines ps r h.1⟩)
    obtain ⟨r,there,rfl⟩ := List.mem_map.mp mem
    exact holds r (mem_of_part there)

set_option smartUnfolding false in
theorem selected {selection : List Nat} (valid : ∀ i ∈ selection, i < k.rules.length)
    (asked : ∀ ps r, told ps r → Concerns F p r → ∀ a ∈ ps, Concerns F p a)
    (here : Concerns F p q)
    (foundAnswer : Selection.Runs k C selection (EqualityLaw ⊔ told) q) :
    AnswersWith (withRules k (part k.rules places)) C (fun ps r => told ps r ∧ Concerns F p r) q :=
  (cut.answers_iff asked here).mp (Selection.sound cut.read valid (le_refl _) foundAnswer)

end Projection
end Mettapedia.GSLT.Compilation.Correctness.CodedDerivations
