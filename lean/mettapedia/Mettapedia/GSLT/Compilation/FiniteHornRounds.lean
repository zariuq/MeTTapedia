module

public import Mettapedia.GSLT.Compilation.Uniform.Glue
public import Mettapedia.GSLT.Parsing.HornGroundMatching
public import Mettapedia.GSLT.Parsing.HornCertificateGSLT
public import Mettapedia.Data.List.OptionMapM

/-! # Positive Horn rounds over a finite fact exchange

Each part reads the facts already published. A round covers the immediately
enabled instances, and may also compute further consequences of its own rules.
At a stable round, the two parts give the least model of the whole program.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.FiniteHornRounds

open Mettapedia.GSLT.Parsing
open HornCertificate HornSideAdmission HornGroundMatching
open HornSpecialization (atomVariables)
open Uniform.Glue (relative)

/-- Every output variable must be bound by one of the premise patterns. -/
def rangeRestricted (rule : Rule) : Bool :=
  (atomVariables rule.head).all fun x => (rule.body.flatMap atomVariables).contains x

def conclusions (program : Program) : Set GroundAtom →o Set GroundAtom where
  toFun known := {fact | ∃ rule ∈ program, ∃ bindings : Substitution,
    substitutionValid bindings = true ∧ instantiateAtom bindings rule.head = some fact ∧
      ∀ premise ∈ rule.body, ∃ value ∈ known, instantiateAtom bindings premise = some value}
  monotone' _ _ included _ := by
    rintro ⟨rule, selected, bindings, valid, head, body⟩
    refine ⟨rule, selected, bindings, valid, head, fun premise member => ?_⟩
    obtain ⟨value, present, exactValue⟩ := body premise member
    exact ⟨value, included present, exactValue⟩

theorem conclusions_append (first second : Program) :
    conclusions (first ++ second) = conclusions first ⊔ conclusions second := by
  apply OrderHom.ext
  funext known
  ext value
  change (∃ rule ∈ first ++ second, _) ↔ (∃ rule ∈ first, _) ∨ (∃ rule ∈ second, _)
  constructor
  · rintro ⟨rule, member, rest⟩
    exact (List.mem_append.mp member).elim (fun left => Or.inl ⟨rule, left, rest⟩)
      (fun right => Or.inr ⟨rule, right, rest⟩)
  · rintro (⟨rule, member, rest⟩ | ⟨rule, member, rest⟩)
    · exact ⟨rule, List.mem_append_left _ member, rest⟩
    · exact ⟨rule, List.mem_append_right _ member, rest⟩

/-- The source model includes the extensional facts and is closed under
rule instances of the union of the authored parts. -/
def leastModel (program : Program) (seed : Set GroundAtom) : Set GroundAtom :=
  OrderHom.lfp (conclusions program ⊔ OrderHom.const _ seed)

private theorem mapChildren {program : Program} {first later : Nat}
    (widen : ∀ value, DerivesWithin program first value → DerivesWithin program later value)
    (values : List GroundAtom) (proofs : DerivationsWithin program first values) :
    DerivationsWithin program later values := by
  induction values with
  | nil => exact .nil later
  | cons head tail ih =>
    cases proofs with
    | cons firstProof rest => exact .cons (widen head firstProof) (ih rest)

private theorem widen {program : Program} (fuel : Nat) {value : GroundAtom}
    (proof : DerivesWithin program fuel value) {more : Nat} (enough : fuel ≤ more) :
    DerivesWithin program more value := by
  induction fuel generalizing value more with
  | zero => cases proof
  | succ fuel ih =>
    cases proof with
    | apply prior value rule member bindings valid goals head body children =>
      obtain ⟨later, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : more ≠ 0)
      exact .apply later value rule member bindings valid goals head body
        (mapChildren (fun _ previous => ih previous (by omega)) goals children)

private theorem collect_derivations (program : Program) (bindings : Substitution) (premises : List Atom)
    (proved : ∀ premise ∈ premises, ∃ value, instantiateAtom bindings premise = some value ∧
      ∃ fuel, DerivesWithin program fuel value) :
    ∃ values fuel, instantiateAtoms bindings premises = some values ∧ DerivationsWithin program fuel values := by
  induction premises with
  | nil => exact ⟨[], 0, rfl, .nil 0⟩
  | cons first rest ih =>
    obtain ⟨value, head, headFuel, proof⟩ := proved first List.mem_cons_self
    obtain ⟨values, tailFuel, tail, proofs⟩ := ih fun item present => proved item (List.mem_cons_of_mem _ present)
    refine ⟨value :: values, max headFuel tailFuel, ?_,
      .cons (widen _ proof (Nat.le_max_left _ _))
        (mapChildren (fun _ prior => widen _ prior (Nat.le_max_right _ _)) values proofs)⟩
    have readTail : rest.mapM (instantiateAtom bindings) = some values := tail
    simp [instantiateAtoms, List.mapM_cons, head, readTail]

private theorem child_derives {program : Program} {fuel : Nat} (values : List GroundAtom)
    (proofs : DerivationsWithin program fuel values) (value : GroundAtom) (member : value ∈ values) :
    DerivesWithin program fuel value := by
  induction values with
  | nil => exact absurd member List.not_mem_nil
  | cons head tail ih =>
    cases proofs with
    | cons first rest =>
      rcases List.mem_cons.mp member with rfl | later
      · exact first
      · exact ih rest later

private theorem derivation_in_model {program : Program}
    (closed : conclusions program (leastModel program ∅) ⊆ leastModel program ∅)
    (fuel : Nat) {value : GroundAtom} (proof : DerivesWithin program fuel value) :
    value ∈ leastModel program ∅ := by
  induction fuel generalizing value with
  | zero => cases proof
  | succ fuel ih =>
    cases proof with
    | apply prior value rule member bindings valid goals head body children =>
      apply closed
      refine ⟨rule, member, bindings, valid, head, ?_⟩
      intro premise present
      obtain ⟨index, within, same⟩ := List.getElem_of_mem present
      have pairs := Mettapedia.Data.List.option_mapM_forall₂ _ _ _ body
      have goalWithin : index < goals.length := pairs.length_eq ▸ within
      have instantiated : instantiateAtom bindings rule.body[index] = some goals[index] :=
        pairs.get within goalWithin
      rw [same] at instantiated
      exact ⟨goals[index], ih (child_derives goals children _ (List.getElem_mem _)), instantiated⟩

/-- The independent Horn GSLT can discharge a ground goal exactly when the
goal belongs to the least model. Each success has a finite derivation. -/
theorem leastModel_iff_reachability (program : Program) (value : GroundAtom) :
    value ∈ leastModel program ∅ ↔ ∃ fuel,
      (HornCertificateGSLT.theory program).MultiStep [(fuel, value)] [] := by
  simp only [← HornCertificateGSLT.derivesWithin_iff_terminal_path]
  constructor
  · intro included
    let finiteDerivations : Set GroundAtom := {a | ∃ fuel, DerivesWithin program fuel a}
    have closed : (conclusions program ⊔ OrderHom.const _ ∅) finiteDerivations ≤ finiteDerivations := by
      rintro a (⟨rule, inProgram, bindings, valid, head, premises⟩ | impossible)
      · obtain ⟨values, fuel, body, proofs⟩ := collect_derivations program bindings rule.body (by
          intro premise member
          obtain ⟨item, proof, instantiated⟩ := premises premise member
          exact ⟨item, instantiated, proof⟩)
        exact ⟨fuel + 1, .apply fuel a rule inProgram bindings valid values head body proofs⟩
      · exact impossible.elim
    exact OrderHom.lfp_le _ closed included
  · rintro ⟨_, proof⟩
    let model := leastModel program ∅
    have fixed : conclusions program model ∪ ∅ = (leastModel program ∅) :=
      OrderHom.map_lfp (conclusions program ⊔ OrderHom.const _ ∅)
    refine derivation_in_model (fun item produced => ?_) _ proof
    rw [← fixed]
    exact Or.inl produced

def atSnapshot (pattern : Atom) (fact : GroundAtom) (bindings : Substitution) : Option Substitution :=
  if pattern.relation = fact.relation then matchGroundTerms pattern.arguments fact.arguments bindings else none

def matchBody (known : List GroundAtom) : List Atom → Substitution → List Substitution
  | [], bindings => [bindings]
  | premise :: rest, bindings => known.flatMap fun fact =>
      (atSnapshot premise fact bindings).toList.flatMap (matchBody known rest)

theorem atSnapshot_sound {pattern : Atom} {fact : GroundAtom} {before after : Substitution}
    (matched : atSnapshot pattern fact before = some after) :
    instantiateAtom after pattern = some fact ∧ Extends before after ∧
      (substitutionValid before = true → substitutionValid after = true) := by
  rcases pattern with ⟨relation, args⟩
  rcases fact with ⟨found, values⟩
  by_cases same : relation = found
  · subst found
    obtain ⟨instantiated, kept, valid⟩ := matchGroundTerms_correct args values
      (by simpa [atSnapshot] using matched)
    exact ⟨by simp [instantiateAtom, instantiated], kept, valid⟩
  · simp [atSnapshot, same] at matched

theorem atSnapshot_complete {pattern : Atom} {fact : GroundAtom} {before witness : Substitution}
    (kept : Extends before witness) (instanceAt : instantiateAtom witness pattern = some fact) :
    ∃ after, atSnapshot pattern fact before = some after ∧ Extends after witness := by
  rcases pattern with ⟨relation, args⟩
  cases values : instantiateTerms witness args with
  | none => simp [instantiateAtom, values] at instanceAt
  | some valuesFound =>
    have shape : (⟨relation, valuesFound⟩ : GroundAtom) = fact := by
      simpa [instantiateAtom, values] using instanceAt
    subst fact
    obtain ⟨after, matched, preserved⟩ := matchGroundTerms_complete kept args valuesFound values
    exact ⟨after, by simpa [atSnapshot] using matched, preserved⟩

theorem instantiateAtom_of_extends {before after : Substitution} (kept : Extends before after)
    {pattern : Atom} {fact : GroundAtom} (instantiated : instantiateAtom before pattern = some fact) :
    instantiateAtom after pattern = some fact := by
  cases found : instantiateTerms before pattern.arguments with
  | none => simp [instantiateAtom, found] at instantiated
  | some values =>
    simpa [instantiateAtom, found, instantiateTerms_of_extends kept _ _ found] using instantiated

theorem matchBody_sound (known : List GroundAtom) (body : List Atom) {before after : Substitution}
    (present : after ∈ matchBody known body before) :
    Extends before after ∧ (substitutionValid before = true → substitutionValid after = true) ∧
      ∀ premise ∈ body, ∃ value ∈ known, instantiateAtom after premise = some value := by
  induction body generalizing before with
  | nil =>
    have same : after = before := by simpa [matchBody] using present
    subst after
    exact ⟨.refl _, id, by simp⟩
  | cons premise rest ih =>
    obtain ⟨fact, inKnown, middle⟩ := List.mem_flatMap.mp present
    obtain ⟨extended, matched, later⟩ := List.mem_flatMap.mp middle
    have result : atSnapshot premise fact before = some extended := by simpa using matched
    obtain ⟨head, kept, valid⟩ := atSnapshot_sound result
    obtain ⟨next, stillValid, others⟩ := ih later
    refine ⟨kept.trans next, fun was => stillValid (valid was), ?_⟩
    intro item member
    rcases List.mem_cons.mp member with rfl | inRest
    · exact ⟨fact, inKnown, instantiateAtom_of_extends next head⟩
    · exact others _ inRest

theorem matchBody_complete (known : List GroundAtom) (body : List Atom) {before witness : Substitution}
    (kept : Extends before witness)
    (instances : ∀ premise ∈ body, ∃ value ∈ known, instantiateAtom witness premise = some value) :
    ∃ after ∈ matchBody known body before, Extends after witness := by
  induction body generalizing before with
  | nil => exact ⟨before, by simp [matchBody], kept⟩
  | cons premise rest ih =>
    obtain ⟨fact, present, instanceAt⟩ := instances _ List.mem_cons_self
    obtain ⟨middle, matched, preserved⟩ := atSnapshot_complete kept instanceAt
    obtain ⟨after, found, final⟩ := ih preserved
      fun item inside => instances item (List.mem_cons_of_mem _ inside)
    refine ⟨after, List.mem_flatMap.mpr ⟨fact, present, List.mem_flatMap.mpr ?_⟩, final⟩
    exact ⟨middle, by simp [matched], found⟩

def publish (known : List GroundAtom) (rule : Rule) : List GroundAtom :=
  (matchBody known rule.body []).filterMap (instantiateAtom · rule.head)

def round (program : Program) (known : List GroundAtom) : List GroundAtom :=
  program.flatMap (publish known)

theorem head_is_bound {rule : Rule} (safe : rangeRestricted rule = true) (known : List GroundAtom)
    {before after : Substitution} (matched : after ∈ matchBody known rule.body before) :
    (instantiateAtom after rule.head).isSome = true := by
  have bound := List.all_eq_true.mp safe
  have matchedBody := (matchBody_sound _ _ matched).2.2
  have covers : (instantiateTerms after rule.head.arguments).isSome = true := by
    apply (instantiateTerms_isSome_iff _ _).mpr
    intro unknown inHead
    obtain ⟨premise, inBody, inPremise⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp (bound _ inHead))
    obtain ⟨ground, _, holds⟩ := matchedBody premise inBody
    cases instantiated : instantiateTerms after premise.arguments with
    | none => simp [instantiateAtom, instantiated] at holds
    | some values =>
      exact (instantiateTerms_isSome_iff _ _).mp (by simp [instantiated]) unknown inPremise
  cases value : instantiateTerms after rule.head.arguments with
  | none => simp [value] at covers
  | some args => simp [instantiateAtom, value]

theorem mem_round_iff (program : Program) (known : List GroundAtom)
    (safe : ∀ rule ∈ program, rangeRestricted rule = true) (fact : GroundAtom) :
    fact ∈ round program known ↔ fact ∈ conclusions program {value | value ∈ known} := by
  constructor
  · intro hit
    obtain ⟨rule, selected, produced⟩ := List.mem_flatMap.mp hit
    obtain ⟨bindings, matched, head⟩ := List.mem_filterMap.mp produced
    obtain ⟨_, valid, body⟩ := matchBody_sound _ _ matched
    exact ⟨rule, selected, bindings, valid (by decide), head, body⟩
  · rintro ⟨rule, selected, bindings, _, head, body⟩
    obtain ⟨after, matched, agrees⟩ := matchBody_complete known rule.body (.nil bindings) body
    have covers := head_is_bound (safe rule selected) known matched
    cases value : instantiateAtom after rule.head with
    | none => simp [value] at covers
    | some valueFact =>
      have same := Option.some.inj ((instantiateAtom_of_extends agrees value).symm.trans head)
      exact List.mem_flatMap.mpr ⟨rule, selected, List.mem_filterMap.mpr ⟨after, matched, same ▸ value⟩⟩

theorem mixed_stop_exact (first second : Program) (seed : Set GroundAtom) (known : ℕ → Set GroundAtom) (n : ℕ)
    (start : known 0 = seed) (retained : ∀ k < n, known k ⊆ known (k + 1))
    (delivered : conclusions (first ++ second) (known n) ⊆ known (n + 1))
    (justified : ∀ k < n, known (k + 1) ⊆ known k ∪
      (relative (conclusions first) (known k) ∪ relative (conclusions second) (known k)))
    (stable : known (n + 1) = known n) : known n = leastModel (first ++ second) seed := by
  let model := leastModel (first ++ second) seed
  have fixed : conclusions (first ++ second) model ∪ seed = model :=
    OrderHom.map_lfp (conclusions (first ++ second) ⊔ OrderHom.const _ seed)
  have initial : seed ⊆ model := fun atom present => fixed ▸ Or.inr present
  have closed : conclusions (first ++ second) model ⊆ model := fun atom present => fixed ▸ Or.inl present
  have relative_le (part : Program) (included : conclusions part model ⊆ model) : relative (conclusions part) model ⊆ model := by
    apply OrderHom.lfp_le
    change conclusions part (model ∪ model) ⊆ model
    simpa only [Set.union_self] using included
  have next_sound : ∀ k ≤ n, known k ⊆ model := by
    intro k
    induction k with
    | zero => intro _; simpa [start] using initial
    | succ k ih =>
      intro within atom present
      have prior := ih (Nat.le_trans (Nat.le_succ k) within)
      rcases justified k within present with earlier | left | right
      · exact prior earlier
      · apply relative_le first (fun _ member => closed (by rw [conclusions_append]; exact Or.inl member))
        exact Uniform.Glue.relative_mono _ prior left
      · apply relative_le second (fun _ member => closed (by rw [conclusions_append]; exact Or.inr member))
        exact Uniform.Glue.relative_mono _ prior right
  refine Set.Subset.antisymm (next_sound n le_rfl) (OrderHom.lfp_le _ ?_)
  have seedKept : ∀ k ≤ n, seed ⊆ known k := by
    intro k
    induction k with
    | zero => intro _; rw [start]
    | succ k ih =>
      intro within
      exact (ih (Nat.le_trans (Nat.le_succ k) within)).trans (retained k within)
  intro atom inside
  rcases inside with fired | base
  · exact stable ▸ delivered fired
  · exact seedKept n le_rfl base

end Mettapedia.GSLT.Compilation.FiniteHornRounds
