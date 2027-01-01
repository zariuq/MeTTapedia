module

public import Mettapedia.GSLT.Core.EnumerableSteps
public import Mettapedia.GSLT.Control.ApproximatingSearch

/-!
# Effective finite paths and their witnesses

At any bound a search may report only some successors. An edge that
appeared at an earlier bound may even disappear. Keeping every earlier
batch makes the existing bounded endpoint construction applicable. The
result lists exactly the endpoints of finite paths over all bounds.

For fixed-input steps, one may also keep the witness. Its code remembers
the selected site, the bindings and the ordered premise witnesses.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.EnumerableSteps

open Mettapedia.Computability
open Control.FairOccurrenceEnumeration
open CodeComputable

section Paths

variable {X : Type} [Coded X] {next : ℕ → X → List X}

/-- A cumulative listing removes any monotonicity requirement on the provider. -/
def cumulative (next : ℕ → X → List X) (budget : ℕ) (x : X) :=
  (List.range (budget + 1)).flatMap fun k => next k x

omit [Coded X] in
theorem cumulative_exact {step : X → X → Prop}
    (exactAt : ∀ x y, step x y ↔ ∃ k, y ∈ next k x) (x : X) :
    Enumerates (fun b => cumulative next b x) (step x) where
  sound _ y h := by
    obtain ⟨k,_,edge⟩ := List.mem_flatMap.mp h
    exact (exactAt x y).mpr ⟨k,edge⟩
  complete y h := by
    obtain ⟨k,edge⟩ := (exactAt x y).mp h
    exact ⟨k,fun b hb => List.mem_flatMap.mpr ⟨k,List.mem_range.mpr (by omega),edge⟩⟩

theorem cumulative_computable (h : CodeComputable₂ next) : CodeComputable₂ (cumulative next) :=
  list_flatMap (list_range (nat_add fst (const 1))) (h.comp (snd.pair (snd.comp fst)))

omit [Coded X] in
private theorem layer_iterate (advance : X → List X) (n : ℕ) (xs : List X) :
    (fun ys : List X => ys.flatMap advance)^[n] xs = layer advance n xs := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, layer]

theorem endpoints_computable (h : CodeComputable₂ next) :
    CodeComputable₂ (boundedEndpoints next) := by
  unfold CodeComputable₂ boundedEndpoints
  refine list_flatMap (list_range (nat_add fst (const 1))) ?_
  let advance (p : (ℕ × X) × ℕ) (ys : List X) := ys.flatMap (next p.1.1)
  have hc : CodeComputable₂ advance :=
    list_flatMap snd (h.comp ((fst.comp (fst.comp (fst.comp fst))).pair snd))
  exact (CodeComputable.iterate snd (list_cons (snd.comp fst) list_nil) hc).of_eq
    fun p => layer_iterate _ _ _

/-- Finite reachability can be enumerated without recognizing a last successor. -/
theorem paths_enumerable {step : X → X → Prop}
    (inj : Function.Injective (code : X → ℕ)) (h : CodeComputable₂ next)
    (exactAt : ∀ x y, step x y ↔ ∃ k, y ∈ next k x) :
    EnumerableOnCodes (Relation.ReflTransGen step) := by
  apply enumerableOnCodes_of_bounded inj (endpoints_computable (cumulative_computable h))
  intro x y
  have e := endpoints_enumerate (cumulative_exact exactAt) x
  constructor
  · intro p
    obtain ⟨k,later⟩ := e.complete y p
    exact ⟨k,later k le_rfl⟩
  · rintro ⟨k,hit⟩
    exact e.sound k y hit

end Paths

open Mettapedia.OSLF.MeTTaIL
open Syntax Engine PatternCode ReferenceStep

theorem reference_paths_enumerable (env : RelationEnv) (relations : CodeComputable₂ env.tuples)
    (language : LanguageDef.Source) :
    EnumerableOnCodes (Relation.ReflTransGen (Fixed.Step env language)) :=
  paths_enumerable patternCode_injective'
    (next := fun n x => (stepsAt env language n x).map Prod.snd)
    (list_map (EngineCoded.stepsAt_computable env language relations) (snd.comp snd))
    fun _ _ => by
      rw [step_iff_exists_mem_stepsAt]
      simp only [List.mem_map, Prod.exists, exists_eq_right]

/-- Coding the evidence is faithful even for witnesses containing
overlapping bindings or repeated premises. -/
private theorem bindings_injective : Function.Injective (code : Match.Bindings → ℕ) := by
  intro xs ys h
  have same := Encodable.encode_injective
    (show Encodable.encode (xs.map Computability.code) = Encodable.encode (ys.map Computability.code) from h)
  refine List.map_injective_iff.mpr ?_ same
  rintro ⟨x,a⟩ ⟨y,b⟩ eq
  have e := Nat.pair_eq_pair.mp eq
  exact Prod.ext (stringCode_injective' e.1) (patternCode_injective' e.2)

open EngineCoded (witnessCode witnessListCode)

mutual
theorem witness_injective : ∀ a b : Witness, witnessCode a = witnessCode b → a = b
  | a,b,h => by
    cases a <;> cases b <;> simp only [witnessCode, Nat.pair_eq_pair] at h <;> try omega
    · exact congrArg Witness.base (bindings_injective h.2)
    · obtain ⟨_,he,hy,hn,ht⟩ := h
      rw [witness_injective _ _ he,patternCode_injective hy,
        bindings_injective hn,bindings_injective ht]
    · obtain ⟨_,hi,hy,he⟩ := h
      rw [hi,bindings_injective hy,witnessList_injective _ _ he]
    · exact congrArg Witness.forAll (witnessList_injective _ _ h.2)
termination_by structural a => a

theorem witnessList_injective : ∀ a b : List Witness, witnessListCode a = witnessListCode b → a = b
  | [],[],_ => rfl
  | [],_::_,h | _::_,[],h => by simp [witnessListCode] at h
  | x::xs,y::ys,h => by
    simp only [witnessListCode, Nat.succ.injEq, Nat.pair_eq_pair] at h
    exact congrArg₂ List.cons (witness_injective x y h.1) (witnessList_injective xs ys h.2)
termination_by structural a => a
end

theorem witnessed_steps_enumerable (env : RelationEnv) (relations : CodeComputable₂ env.tuples)
    (language : LanguageDef.Source) :
    EnumerableOnCodes (fun x (p : Witness × Pattern) => Fixed.StepValid env language x p.1 p.2) := by
  have inj : Function.Injective (code : Witness × Pattern → ℕ) := by
    rintro ⟨w,a⟩ ⟨v,b⟩ h
    obtain ⟨hw,ha⟩ := Nat.pair_eq_pair.mp h
    exact Prod.ext (witness_injective w v hw) (patternCode_injective' ha)
  apply enumerableOnCodes_of_bounded inj (EngineCoded.stepsAt_computable env language relations)
  rintro x ⟨w,y⟩
  exact ⟨fun h => ⟨w.depth,mem_stepsAt_of_stepValid env language h le_rfl⟩,
    fun ⟨_,h⟩ => stepValid_of_mem_stepsAt env language h⟩

end Mettapedia.GSLT.EnumerableSteps
