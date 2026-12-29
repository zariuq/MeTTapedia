module

public import Mettapedia.GSLT.Logic.TaskRelativeMemory

/-!
# Slots: how much memory their names need, and what a search without names can find

1. **`n` one-shot receiver slots, `k` of them armed (`rho_nk_slot_memory_exact`):**
   On `n` named one-shot receiver slots with exactly `k` armed (`S ∈ powersetCard k univ`),
   the anonymous count observer is constant (`= k`, 1 class), whereas supporting all named-slot
   availability queries without rereading requires and suffices with exactly `Nat.choose n k`
   memory states (`TaskRelativeMemory.quotient_card_le_used`), with residual-receiver firing
   transitioning cleanly from slice `(n, k)` to `(n, k - 1)`.
2. **Searching the counts instead of the configurations (`liftQuotientPath_sound`):**
   `n` slots go through `d` phases, one slot at a time, by local steps `localStep p q` that are the
   same for all slots and depend on nothing else.  The transition system of the counts per phase is
   defined without listing the `d ^ n` configurations, and `liftQuotientPath` turns every path of the
   counts into a sequence of moves of single slots that ends with the same counts.
3. **What such a path does not say (`exists_validQuotientPath_iff`, `exists_validConcretePath_iff`):**
   the counts reach a goal exactly when *some permutation* of the slots takes the start to it, and a
   configuration itself is reached exactly when *every slot* reaches its own place in it.  The two
   differ (`changed_over_only_without_names`).

All this is about the model of slots.  That a given program is such a model, that its rules treat the
slots alike and look at nothing else, is a separate claim about the program.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.RevisableMemory

open Mettapedia.GSLT.TaskRelativeMemory

/-! ## 1. Rho `n`-Slot, `k`-Armed Parametric Memory Bound (`C(n, k)`) -/

section RhoSlotMemory

/-- The slice of `n`-slot receiver configurations with exactly `k` named slots armed. -/
abbrev ArmedSlice (n k : ℕ) := { S : Finset (Fin n) // S.card = k }

/-- The observer that sees only how many slots are armed. -/
def anonSlotCount {n k : ℕ} (s : ArmedSlice n k) : ℕ := s.val.card

theorem anonSlotCount_const {n k : ℕ} (s : ArmedSlice n k) : anonSlotCount s = k := s.2

/-- Named-slot availability observer: checks whether named receiver slot `i : Fin n` is armed. -/
def namedSlotObs {n k : ℕ} (i : Fin n) (s : ArmedSlice n k) : Bool := decide (i ∈ s.val)

/-- Cardinality of `ArmedSlice n k` is `Nat.choose n k`. -/
theorem card_armedSlice (n k : ℕ) : Fintype.card (ArmedSlice n k) = Nat.choose n k := by
  have heq : Fintype.card (ArmedSlice n k) =
      ((Finset.univ : Finset (Fin n)).powersetCard k).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨S, hS⟩ => ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩⟩
        invFun := fun ⟨S, hS⟩ => ⟨S, (Finset.mem_powersetCard.mp hS).2⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  rw [heq, Finset.card_powersetCard, Finset.card_fin]

/-- **Exact `C(n, k)` memory theorem for `n`-slot, `k`-armed Rho receivers:**
1. Anonymous count sees only 1 value (`k`) across the entire slice.
2. Under all named availability queries without rereading (`step := fun s _ => s`), every
   sufficient memory uses at least `Nat.choose n k` states (`TaskRelativeMemory`).
3. A matching subset code into `Fin (Nat.choose n k)` achieves exact equality. -/
theorem rho_nk_slot_memory_exact (n k : ℕ) :
    (∀ s₁ s₂ : ArmedSlice n k, anonSlotCount s₁ = anonSlotCount s₂) ∧
    (∀ {Mem : Type} (mem : ArmedSlice n k → Mem) [Finite (Set.range mem)],
      (∀ s₁ s₂, mem s₁ = mem s₂ → ∀ i : Fin n, namedSlotObs i s₁ = namedSlotObs i s₂) →
      Nat.choose n k ≤ Nat.card (Set.range mem)) ∧
    (∃ (enc : ArmedSlice n k → Fin (Nat.choose n k))
       (dec : Fin (Nat.choose n k) → Fin n → Bool),
       ∀ s i, dec (enc s) i = namedSlotObs i s) := by
  refine ⟨fun s₁ s₂ => s₁.2.trans s₂.2.symm, ?_, ?_⟩
  · intro Mem mem _ hsuff
    let step : ArmedSlice n k → Unit → ArmedSlice n k := fun s _ => s
    have hconst : ∀ s₁ s₂, mem s₁ = mem s₂ →
        profile step namedSlotObs s₁ = profile step namedSlotObs s₂ := by
      intro s₁ s₂ hm
      funext w i
      have hfold : ∀ (w : List Unit) (s : ArmedSlice n k), w.foldl step s = s := by
        intro w
        induction w with
        | nil => intro s; rfl
        | cons _ rest ih => intro s; exact ih s
      change namedSlotObs i (w.foldl step s₁) = namedSlotObs i (w.foldl step s₂)
      rw [hfold, hfold]
      exact hsuff s₁ s₂ hm i
    have hq := quotient_card_le_used step namedSlotObs mem hconst
    -- two different sets of armed slots differ on some name, so `classify` is injective
    have hinj : Function.Injective (classify step namedSlotObs) := by
      intro s₁ s₂ hab
      have hp := (classify_eq_iff step namedSlotObs s₁ s₂).mp hab
      apply Subtype.ext
      ext i
      have hi : namedSlotObs i s₁ = namedSlotObs i s₂ := congrFun (congrFun hp []) i
      simpa [namedSlotObs] using hi
    have hcard_q : Nat.card (MemoryQuotient step namedSlotObs) = Nat.choose n k := by
      have hbij : Function.Bijective (classify step namedSlotObs) :=
        ⟨hinj, Quotient.mk_surjective⟩
      rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_eq_fintype_card, card_armedSlice]
    rw [hcard_q] at hq
    exact hq
  · let e : ArmedSlice n k ≃ Fin (Nat.choose n k) :=
      Fintype.equivFinOfCardEq (card_armedSlice n k)
    refine ⟨e, fun code i => namedSlotObs i (e.symm code), fun s i => ?_⟩
    dsimp only
    rw [Equiv.symm_apply_apply]

/-- Firing one armed one-shot receiver `i ∈ S` leaves the residual receivers `S.erase i`
strictly in the `(n, k - 1)` slice (cost of updating residual slice: `C(n, k) → C(n, k - 1)`). -/
def fireArmedSlot {n k : ℕ} (s : ArmedSlice n (k + 1)) (i : Fin n) (hi : i ∈ s.val) :
    ArmedSlice n k :=
  ⟨s.val.erase i, by rw [Finset.card_erase_of_mem hi, s.2]; omega⟩

theorem fireArmedSlot_residual_obs {n k : ℕ} (s : ArmedSlice n (k + 1))
    (i : Fin n) (hi : i ∈ s.val) (j : Fin n) :
    namedSlotObs j (fireArmedSlot s i hi) = (decide (j ≠ i) && namedSlotObs j s) := by
  unfold namedSlotObs fireArmedSlot
  simp only [Finset.mem_erase]
  by_cases hji : j = i <;> by_cases hj : j ∈ s.val <;> simp [hji, hj]

end RhoSlotMemory

/-! ## 2. Exchangeable slots: paths of the counts, and how they are lifted -/

section ExchangeableSymmetryCriterion

/-- Concrete one-position interleaving step on `n` exchangeable slots over `d` phases with
homogeneous local rule relation `localStep : Fin d → Fin d → Prop`:
slot `i` advances from `p = s i` to `q = s' i` with `localStep p q`, leaving all `j ≠ i`
untouched. -/
def concreteSlotStep {n d : ℕ} (localStep : Fin d → Fin d → Prop)
    (s : Fin n → Fin d) (i : Fin n) (q : Fin d) (s' : Fin n → Fin d) : Prop :=
  localStep (s i) q ∧ s' = Function.update s i q

/-- Phase-occupancy count profile `Fin d → ℕ` summing to `n`, derived directly from
`(n, d, localStep)` without enumerating all `d^n` concrete configurations. -/
def slotProfile {n d : ℕ} (s : Fin n → Fin d) (p : Fin d) : ℕ :=
  (Finset.univ.filter fun i : Fin n => s i = p).card

theorem slotProfile_sum {n d : ℕ} (s : Fin n → Fin d) :
    ∑ p : Fin d, slotProfile s p = n := by
  unfold slotProfile
  have h := Finset.card_eq_sum_card_fiberwise (f := s) (s := (Finset.univ : Finset (Fin n)))
    (t := (Finset.univ : Finset (Fin d))) (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_fin] at h
  exact h.symm

/-- Direct quotient transition on count profiles (NO enumeration of `d^n` states!):
if `c p ≥ 1` and `localStep p q`, advancing one anonymous occurrence from `p` to `q` yields
`profileMove c p q`. -/
def profileMove {d : ℕ} (c : Fin d → ℕ) (p q : Fin d) (r : Fin d) : ℕ :=
  if p = q then c r
  else if r = p then c p - 1
  else if r = q then c q + 1
  else c r

def quotientProfileStep {d : ℕ} (localStep : Fin d → Fin d → Prop)
    (c : Fin d → ℕ) (p q : Fin d) (c' : Fin d → ℕ) : Prop :=
  localStep p q ∧ 1 ≤ c p ∧ c' = profileMove c p q

/-- Exact profile update lemma when slot `i` changes from `s i` to `q`. -/
theorem slotProfile_update {n d : ℕ} (s : Fin n → Fin d) (i : Fin n) (q : Fin d) :
    slotProfile (Function.update s i q) = profileMove (slotProfile s) (s i) q := by
  funext r
  unfold slotProfile profileMove
  by_cases hpq : s i = q
  · rw [ite_eq_left hpq]
    have hupd : Function.update s i q = s := by
      funext j
      by_cases hji : j = i
      · subst hji; simp [hpq]
      · simp [Function.update, hji]
    rw [hupd]
  · rw [ite_eq_right hpq]
    by_cases hrp : r = s i
    · rw [ite_eq_left hrp]
      subst hrp
      have hsub : (Finset.univ.filter fun j : Fin n => Function.update s i q j = s i) =
          (Finset.univ.filter fun j : Fin n => s j = s i).erase i := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases hji : j = i
        · subst hji; simp [Function.update, Ne.symm hpq]
        · simp [Function.update, hji]
      rw [hsub, Finset.card_erase_of_mem (by simp)]
    · rw [ite_eq_right hrp]
      by_cases hrq : r = q
      · rw [ite_eq_left hrq]
        have hins : (Finset.univ.filter fun j : Fin n => Function.update s i q j = r) =
            insert i (Finset.univ.filter fun j : Fin n => s j = r) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          by_cases hji : j = i
          · subst hji; simp [Function.update, hrq]
          · simp [Function.update, hji]
        have hnotmem : i ∉ (Finset.univ.filter fun j : Fin n => s j = r) := by
          simp [hrq, hpq]
        rw [hins, Finset.card_insert_of_notMem hnotmem, hrq]
      · rw [ite_eq_right hrq]
        congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hji : j = i
        · subst hji; simp [Function.update, Ne.symm hrq, Ne.symm hrp]
        · simp [Function.update, hji]

/-- **Abstraction soundness (forward simulation):** every concrete one-slot step projects to a
valid direct quotient step `quotientProfileStep`. -/
theorem slotProfile_step_forward {n d : ℕ} (localStep : Fin d → Fin d → Prop)
    {s s' : Fin n → Fin d} {i : Fin n} {q : Fin d}
    (h : concreteSlotStep localStep s i q s') :
    quotientProfileStep localStep (slotProfile s) (s i) q (slotProfile s') := by
  rcases h with ⟨hloc, rfl⟩
  refine ⟨hloc, ?_, slotProfile_update s i q⟩
  exact Finset.card_pos.mpr ⟨i, by simp⟩

/-- The first slot that is in phase `p` at present, if there is one. -/
def findSlotInPhase {n d : ℕ} (s : Fin n → Fin d) (p : Fin d) : Option (Fin n) :=
  (List.finRange n).find? fun i => decide (s i = p)

theorem findSlotInPhase_some_of_pos {n d : ℕ} (s : Fin n → Fin d) (p : Fin d)
    (hpos : 1 ≤ slotProfile s p) :
    ∃ i : Fin n, findSlotInPhase s p = some i ∧ s i = p := by
  have hex : ∃ i : Fin n, s i = p := by
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hpos)
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  cases hf : findSlotInPhase s p with
  | none =>
    exfalso
    rcases hex with ⟨i, hi⟩
    have hnone := List.find?_eq_none.mp hf i (List.mem_finRange i)
    simp [hi] at hnone
  | some i =>
    have hp := List.find?_some hf
    exact ⟨i, rfl, by simpa using hp⟩

/-- **From moves of the counts to moves of the slots.**  Given a start `s` and a sequence of moves
`[(p₁, q₁), ..., (p_L, q_L)]` of the counts, take at each of them the first slot that is in the phase `pⱼ`.
The result is the sequence `[(slot₁, q₁), ..., (slot_L, q_L)]` and the configuration at its end. -/
def liftQuotientPath {n d : ℕ} :
    (Fin n → Fin d) → List (Fin d × Fin d) → Option (List (Fin n × Fin d) × (Fin n → Fin d))
  | s, [] => some ([], s)
  | s, (p, q) :: rest =>
      match findSlotInPhase s p with
      | none => none
      | some i =>
          let s1 := Function.update s i q
          match liftQuotientPath s1 rest with
          | none => none
          | some (moves, sEnd) => some ((i, q) :: moves, sEnd)

/-- Validity of a quotient path `(p, q)` list from profile `c` to `cEnd`. -/
inductive ValidQuotientPath {d : ℕ} (localStep : Fin d → Fin d → Prop) :
    (Fin d → ℕ) → List (Fin d × Fin d) → (Fin d → ℕ) → Prop where
  | nil (c : Fin d → ℕ) : ValidQuotientPath localStep c [] c
  | cons {c c1 cEnd : Fin d → ℕ} {p q : Fin d} {rest : List (Fin d × Fin d)} :
      quotientProfileStep localStep c p q c1 →
      ValidQuotientPath localStep c1 rest cEnd →
      ValidQuotientPath localStep c ((p, q) :: rest) cEnd

/-- Validity of a concrete lifted occurrence-move sequence from `s` to `sEnd`. -/
inductive ValidConcretePath {n d : ℕ} (localStep : Fin d → Fin d → Prop) :
    (Fin n → Fin d) → List (Fin n × Fin d) → (Fin n → Fin d) → Prop where
  | nil (s : Fin n → Fin d) : ValidConcretePath localStep s [] s
  | cons {s s1 sEnd : Fin n → Fin d} {i : Fin n} {q : Fin d} {rest : List (Fin n × Fin d)} :
      concreteSlotStep localStep s i q s1 →
      ValidConcretePath localStep s1 rest sEnd →
      ValidConcretePath localStep s ((i, q) :: rest) sEnd

/-- **Every path of the counts can be lifted.**  `liftQuotientPath s qPath` is a valid sequence of moves of the same
length, and it ends in *some* configuration `sEnd` with the counts `cEnd`.  Which one this is depends on the slots that were
taken; it need not be a configuration that was asked for. -/
theorem liftQuotientPath_sound {n d : ℕ} (localStep : Fin d → Fin d → Prop)
    {s : Fin n → Fin d} {qPath : List (Fin d × Fin d)} {cEnd : Fin d → ℕ}
    (hvalid : ValidQuotientPath localStep (slotProfile s) qPath cEnd) :
    ∃ moves sEnd,
      liftQuotientPath s qPath = some (moves, sEnd) ∧
      ValidConcretePath localStep s moves sEnd ∧
      moves.length = qPath.length ∧
      slotProfile sEnd = cEnd := by
  generalize hc : slotProfile s = c at hvalid
  induction hvalid generalizing s with
  | nil c =>
    exact ⟨[], s, rfl, ValidConcretePath.nil s, rfl, hc⟩
  | @cons c c1 cEnd p q rest hstep hrest ih =>
    rcases hstep with ⟨hloc, hpos, rfl⟩
    rw [← hc] at hpos
    obtain ⟨i, hfind, hsi⟩ := findSlotInPhase_some_of_pos s p hpos
    let s1 := Function.update s i q
    have hprof1 : slotProfile s1 = profileMove c p q := by
      rw [slotProfile_update, hsi, hc]
    obtain ⟨moves', sEnd, hlift', hconc', hlen', hprofEnd⟩ := ih hprof1
    refine ⟨(i, q) :: moves', sEnd, ?_, ?_, ?_, hprofEnd⟩
    · simp only [liftQuotientPath, hfind, s1, hlift']
    · exact ValidConcretePath.cons ⟨hsi.symm ▸ hloc, rfl⟩ hconc'
    · simp [hlen']

end ExchangeableSymmetryCriterion

/-! ## 3. Goals with and without names -/

section ExactGoals

variable {n d : ℕ} {localStep : Fin d → Fin d → Prop}

theorem ValidConcretePath.append {s u t : Fin n → Fin d} {first second : List (Fin n × Fin d)}
    (h : ValidConcretePath localStep s first u) (h' : ValidConcretePath localStep u second t) :
    ValidConcretePath localStep s (first ++ second) t := by
  induction h with
  | nil => exact h'
  | cons step _ ih => exact .cons step (ih h')

/-- One slot can walk along the local steps while the others wait. -/
theorem exists_validConcretePath_update {u : Fin n → Fin d} {i : Fin n} {q : Fin d}
    (reach : Relation.ReflTransGen localStep (u i) q) :
    ∃ moves, ValidConcretePath localStep u moves (Function.update u i q) := by
  induction reach with
  | refl => exact ⟨[], by rw [Function.update_eq_self]; exact .nil u⟩
  | @tail p q _ step ih =>
    obtain ⟨moves, path⟩ := ih
    refine ⟨moves ++ [(i, q)], path.append (.cons ⟨by simpa using step, rfl⟩ ?_)⟩
    rw [Function.update_idem]
    exact .nil _

/-- **A given configuration is reached exactly when every slot reaches its own place in it.** -/
theorem exists_validConcretePath_iff {s t : Fin n → Fin d} :
    (∃ moves, ValidConcretePath localStep s moves t) ↔ ∀ i, Relation.ReflTransGen localStep (s i) (t i) := by
  constructor
  · rintro ⟨moves, path⟩
    induction path with
    | nil => exact fun _ => .refl
    | @cons s _ _ i q _ step _ ih =>
      obtain ⟨local_, rfl⟩ := step
      intro j
      by_cases same : j = i
      · subst same
        exact .head local_ (by simpa using ih j)
      · simpa [Function.update_of_ne same] using ih j
  · intro reach
    have upTo (done : Finset (Fin n)) :
        ∃ moves, ValidConcretePath localStep s moves fun i => if i ∈ done then t i else s i := by
      induction done using Finset.induction_on with
      | empty => exact ⟨[], by simpa using ValidConcretePath.nil s⟩
      | @insert i done new ih =>
        obtain ⟨moves, path⟩ := ih
        obtain ⟨more, path'⟩ := exists_validConcretePath_update (localStep := localStep)
          (u := fun i => if i ∈ done then t i else s i) (i := i) (q := t i) (by simpa [new] using reach i)
        refine ⟨moves ++ more, path.append ?_⟩
        convert path' using 1
        funext j
        by_cases same : j = i
        · subst same
          simp
        · simp [same]
    simpa using upTo Finset.univ

/-- Two configurations have the same counts exactly when a permutation of the slots takes one to the other. -/
theorem slotProfile_eq_iff {s t : Fin n → Fin d} :
    slotProfile s = slotProfile t ↔ ∃ σ : Equiv.Perm (Fin n), ∀ i, t (σ i) = s i := by
  constructor
  · intro same
    have fibres (p : Fin d) : Nonempty ({i // s i = p} ≃ {i // t i = p}) := by
      refine Fintype.card_eq.mp ?_
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact congrFun same p
    exact ⟨Equiv.ofFiberEquiv fun p => (fibres p).some, fun i => Equiv.ofFiberEquiv_map _ i⟩
  · rintro ⟨σ, same⟩
    funext p
    refine Finset.card_equiv σ fun i => ?_
    simp [same]

theorem ValidConcretePath.toQuotient {s t : Fin n → Fin d} {moves : List (Fin n × Fin d)}
    (path : ValidConcretePath localStep s moves t) : ∃ qPath, ValidQuotientPath localStep (slotProfile s) qPath (slotProfile t) := by
  induction path with
  | nil => exact ⟨[], .nil _⟩
  | cons step _ ih =>
    obtain ⟨qPath, rest⟩ := ih
    exact ⟨_ :: qPath, .cons (slotProfile_step_forward localStep step) rest⟩

/-- **A goal without names is reached exactly when some permutation of its slots is.**  A path of the counts therefore finds the
orbit of a configuration, and not the configuration itself. -/
theorem exists_validQuotientPath_iff {s t : Fin n → Fin d} :
    (∃ qPath, ValidQuotientPath localStep (slotProfile s) qPath (slotProfile t)) ↔
      ∃ σ : Equiv.Perm (Fin n), ∀ i, Relation.ReflTransGen localStep (s i) (t (σ i)) := by
  constructor
  · rintro ⟨qPath, valid⟩
    obtain ⟨moves, reached, _, path, _, counts⟩ := liftQuotientPath_sound localStep valid
    obtain ⟨σ, same⟩ := slotProfile_eq_iff.mp counts
    exact ⟨σ, fun i => same i ▸ exists_validConcretePath_iff.mp ⟨moves, path⟩ i⟩
  · rintro ⟨σ, reach⟩
    obtain ⟨moves, path⟩ := exists_validConcretePath_iff.mpr reach
    obtain ⟨qPath, valid⟩ := path.toQuotient
    have same : slotProfile (fun i => t (σ i)) = slotProfile t := slotProfile_eq_iff.mpr ⟨σ, fun _ => rfl⟩
    exact ⟨qPath, by rwa [same] at valid⟩

/-- **The two goals differ.**  One slot waits and one is done, and a slot can only go from waiting to done.  To change the two
over is reached by the counts without a single step, and by no sequence of steps at all. -/
theorem changed_over_only_without_names :
    let finish : Fin 2 → Fin 2 → Prop := fun p q => p = 0 ∧ q = 1
    ValidQuotientPath finish (slotProfile ![0, 1]) [] (slotProfile ![1, 0]) ∧
      ¬ ∃ moves, ValidConcretePath finish ![0, 1] moves ![1, 0] := by
  intro finish
  constructor
  · have same : slotProfile (![0, 1] : Fin 2 → Fin 2) = slotProfile ![1, 0] := by decide
    rw [same]
    exact .nil _
  · rw [exists_validConcretePath_iff]
    intro reach
    have back : Relation.ReflTransGen finish 1 0 := reach 1
    rcases Relation.ReflTransGen.cases_head back with same | ⟨q, ⟨wrong, _⟩, _⟩
    · exact absurd same (by decide)
    · exact absurd wrong (by decide)

end ExactGoals

end Mettapedia.Logic.SaturatedModels.RevisableMemory
