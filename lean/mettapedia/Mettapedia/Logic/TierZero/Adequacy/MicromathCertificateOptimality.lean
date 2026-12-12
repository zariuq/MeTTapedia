module

public import Mettapedia.Languages.Micromath.InstructionSemantics

/-!
# Relative certificate optimality

A receiver fixes an alphabet, its order, and a check for the requested
observation. Length-first enumeration gives a canonical minimum witness
once any accepted certificate supplies a finite bound. Separately, the
Micromath instruction semantics gives an exact lower bound on preserving
a symbol-allocation frontier.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.CertificateSearch

variable {α : Type}

def Uses (alphabet word : List α) : Prop := ∀ a ∈ word, a ∈ alphabet

def wordsOfLength (alphabet : List α) : Nat → List (List α)
  | 0 => [[]]
  | n + 1 => alphabet.flatMap fun a => (wordsOfLength alphabet n).map (a :: ·)

theorem mem_wordsOfLength (alphabet word : List α) (n : Nat) :
    word ∈ wordsOfLength alphabet n ↔ word.length = n ∧ Uses alphabet word := by
  induction n generalizing word with
  | zero => cases word <;> simp [wordsOfLength, Uses]
  | succ n ih =>
    cases word with
    | nil => simp [wordsOfLength]
    | cons a word =>
      simp only [wordsOfLength, List.mem_flatMap, List.mem_map, ih, List.cons.injEq,
        List.length_cons, Nat.succ.injEq]
      constructor
      · rintro ⟨b, hb, tail, ⟨len, used⟩, rfl, rfl⟩
        exact ⟨len, fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ hb) (used x)⟩
      · rintro ⟨len, used⟩
        exact ⟨a, used a (by simp), word, ⟨len, fun x hx => used x (by simp [hx])⟩, rfl, rfl⟩

def wordsUpTo (alphabet : List α) : Nat → List (List α)
  | 0 => wordsOfLength alphabet 0
  | n + 1 => wordsUpTo alphabet n ++ wordsOfLength alphabet (n + 1)

theorem mem_wordsUpTo (alphabet word : List α) (n : Nat) :
    word ∈ wordsUpTo alphabet n ↔ word.length ≤ n ∧ Uses alphabet word := by
  induction n with
  | zero => simp [wordsUpTo, mem_wordsOfLength]
  | succ n ih =>
    simp only [wordsUpTo, List.mem_append, ih, mem_wordsOfLength]
    constructor
    · rintro (⟨le, used⟩ | ⟨eq, used⟩) <;> exact ⟨by omega, used⟩
    · rintro ⟨bound, used⟩
      by_cases le : word.length ≤ n
      · exact Or.inl ⟨le, used⟩
      · exact Or.inr ⟨by omega, used⟩

theorem wordsUpTo_prefix (alphabet : List α) {m n : Nat} (le : m ≤ n) :
    wordsUpTo alphabet m <+: wordsUpTo alphabet n := by
  induction le with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (List.prefix_append _ _)

def shortestWithin (alphabet : List α) (check : List α → Bool) : Nat → Option (List α)
  | 0 => (wordsOfLength alphabet 0).find? check
  | n + 1 => match shortestWithin alphabet check n with
      | some word => some word
      | none => (wordsOfLength alphabet (n + 1)).find? check

private theorem shortest_eq_find (alphabet : List α) (check : List α → Bool) (bound : Nat) :
    shortestWithin alphabet check bound = (wordsUpTo alphabet bound).find? check := by
  induction bound with
  | zero => rfl
  | succ n ih =>
    simp only [shortestWithin, wordsUpTo, List.find?_append, ← ih]
    cases shortestWithin alphabet check n <;> rfl

theorem shortest_sound {alphabet word : List α} {check : List α → Bool} {bound : Nat}
    (found : shortestWithin alphabet check bound = some word) :
    check word = true ∧ word.length ≤ bound ∧ Uses alphabet word := by
  rw [shortest_eq_find] at found
  exact ⟨List.find?_some found, (mem_wordsUpTo ..).mp (List.mem_of_find?_eq_some found)⟩

theorem shortest_exists {alphabet witness : List α} {check : List α → Bool} {bound : Nat}
    (good : check witness = true) (uses : Uses alphabet witness) (le : witness.length ≤ bound) :
    ∃ word, shortestWithin alphabet check bound = some word := by
  cases h : shortestWithin alphabet check bound with
  | none =>
    rw [shortest_eq_find] at h
    exact False.elim ((List.find?_eq_none.mp h) witness ((mem_wordsUpTo ..).mpr ⟨le, uses⟩) good)
  | some word => exact ⟨word, rfl⟩

theorem shortest_stable {alphabet word : List α} {check : List α → Bool} {m n : Nat}
    (le : m ≤ n) (found : shortestWithin alphabet check m = some word) :
    shortestWithin alphabet check n = some word := by
  rw [shortest_eq_find] at found ⊢
  exact (wordsUpTo_prefix alphabet le).find?_eq_some found

theorem shortest_minimal {alphabet word other : List α} {check : List α → Bool} {bound : Nat}
    (found : shortestWithin alphabet check bound = some word)
    (accepted : check other = true) (uses : Uses alphabet other) : word.length ≤ other.length := by
  by_cases le : other.length ≤ bound
  · obtain ⟨candidate, small⟩ := shortest_exists accepted uses (Nat.le_refl other.length)
    have same := Option.some.inj ((shortest_stable le small).symm.trans found)
    exact same ▸ (shortest_sound small).2.1
  · exact (shortest_sound found).2.1.trans (Nat.le_of_lt (Nat.lt_of_not_ge le))

/-- A checked source witness supplies only a search bound. Two producers
of accepted witnesses for the same receiving check have the same normal form. -/
theorem producers_agree {alphabet first second : List α} {check : List α → Bool}
    (acceptFirst : check first = true) (acceptSecond : check second = true)
    (usesFirst : Uses alphabet first) (usesSecond : Uses alphabet second) :
    ∃ word, shortestWithin alphabet check first.length = some word ∧
      shortestWithin alphabet check second.length = some word := by
  rcases Nat.le_total first.length second.length with le | le
  · obtain ⟨word, found⟩ := shortest_exists acceptFirst usesFirst (Nat.le_refl first.length)
    exact ⟨word, found, shortest_stable le found⟩
  · obtain ⟨word, found⟩ := shortest_exists acceptSecond usesSecond (Nat.le_refl second.length)
    exact ⟨word, shortest_stable le found, found⟩

/-- Dropping an observation enlarges the range of acceptable certificates. -/
theorem shortest_after_weakening {alphabet word : List α} {full reduced : List α → Bool}
    {bound : Nat} (weaken : ∀ code, full code = true → reduced code = true)
    (found : shortestWithin alphabet full bound = some word) :
    ∃ best, shortestWithin alphabet reduced bound = some best ∧ best.length ≤ word.length := by
  obtain ⟨accepted, le, uses⟩ := shortest_sound found
  have stillAccepted := weaken word accepted
  obtain ⟨best, bestFound⟩ := shortest_exists stillAccepted uses le
  exact ⟨best, bestFound, shortest_minimal bestFound stillAccepted uses⟩

end Mettapedia.Logic.TierZero.CertificateSearch

namespace Mettapedia.Logic.TierZero.Adequacy.MicromathCertificateOptimality

open Mettapedia.Languages.Micromath
open InstructionSemantics
open CertificateSearch

/-- A physical permutation retains the selected definition when its chosen
witness still precedes every other matching occurrence. The permutation
identifies source occurrences even when equal claims occupy distinct slots. -/
theorem first_witness_after_permutation {α : Type} (select : α → Bool) (before after : List α)
    (slot : Fin before.length ≃ Fin after.length)
    (same : ∀ i, after.get (slot i) = before.get i) (chosen : Fin before.length)
    (accept : select (before.get chosen) = true)
    (anchor : ∀ i, select (before.get i) = true → (slot chosen).val ≤ (slot i).val) :
    after.find? select = some (before.get chosen) := by
  refine List.find?_eq_some_iff_getElem.mpr
    ⟨accept, (slot chosen).val, (slot chosen).isLt, same chosen, ?_⟩
  intro j hj
  let k : Fin after.length := ⟨j, Nat.lt_trans hj (slot chosen).isLt⟩
  have contents : after.get k = before.get (slot.symm k) := by simpa using same (slot.symm k)
  have rejected : select (after.get k) = false := by
    cases accepted : select (after.get k) with
    | false => rfl
    | true =>
      have later : (slot chosen).val ≤ k.val := by
        simpa using anchor (slot.symm k) (contents ▸ accepted)
      exact False.elim ((Nat.not_le_of_lt hj) later)
  change (!select (after.get k)) = true
  exact congrArg (fun accepted => !accepted) rejected

private theorem step_frontier_bound (s t : State) (op : Instruction)
    (ok : step s op = some t) : t.frontier ≤ s.frontier + 1 := by
  cases op with
  | «opaque» =>
    cases Option.some.inj ok
    exact Nat.le_refl _
  | infer op dest =>
    cases result : op.result s.slot <;> simp [step, result] at ok
    subst t
    exact Nat.le_succ _
  | define f x y dest =>
    by_cases inScope : f ≤ s.frontier ∧ x ≤ s.frontier ∧ y ≤ s.frontier <;>
      simp [step, inScope] at ok
    subst t
    exact Nat.le_refl _

theorem frontier_bound (s t : State) (ops : List Instruction)
    (ok : ops.foldlM step s = some t) : t.frontier ≤ s.frontier + ops.length := by
  induction ops generalizing s with
  | nil =>
    cases Option.some.inj ok
    simp
  | cons op rest ih =>
    cases h : step s op with
    | none => simp [List.foldlM, h] at ok
    | some mid =>
      have tail : rest.foldlM step mid = some t := by simpa [List.foldlM, h] using ok
      have first := step_frontier_bound s mid op h
      have later := ih mid tail
      simp only [List.length_cons]
      omega

theorem opaque_batch (s : State) (count : Nat) :
    (List.replicate count Instruction.opaque).foldlM step s =
      some { s with frontier := s.frontier + count } := by
  induction count generalizing s with
  | zero => rfl
  | succ n ih =>
    change (List.replicate n Instruction.opaque).foldlM step {s with frontier := s.frontier + 1} = _
    rw [ih]
    change some ({s with frontier := s.frontier + 1 + n} : State) =
      some {s with frontier := s.frontier + (n + 1)}
    congr 2
    omega

/-- Every explicit stream that preserves an allocation batch's frontier
must pay for as many instructions as that batch allocated symbols. -/
theorem batch_minimal (s t : State) (count : Nat) (ops : List Instruction)
    (ok : ops.foldlM step s = some t) (same : t.frontier = s.frontier + count) :
    count ≤ ops.length := by
  have h := frontier_bound s t ops ok
  omega

private def checkZero (code : List Bool) : Bool :=
  let ops := code.map fun reflexive =>
    Instruction.infer (if reflexive then Inference.refl 0 else Inference.proj1 0 1) 0
  !code.isEmpty &&
    match ops.foldlM step initial with
    | some state => decide (state.slot 0 = reflexivity 0)
    | none => false

-- Distinct one-instruction proofs have the same cheapest representative.
example : checkZero [false] = true ∧ checkZero [true] = true ∧
    shortestWithin [false, true] checkZero 1 = some [false] := by decide

example : shortestWithin [false, true] checkZero 0 = none := by decide

private def definesSeven (c : Claim) : Bool :=
  decide (c.out = 7 ∧ c.f < 7 ∧ c.x < 7 ∧ c.y < 7)

private def firstDefinition : Claim := ⟨7, 0, 1, 1⟩
private def otherDefinition : Claim := ⟨7, 1, 1, 1⟩

example :
    [firstDefinition, otherDefinition, reflexivity 9].find? definesSeven = some firstDefinition ∧
    [reflexivity 9, firstDefinition, otherDefinition].find? definesSeven = some firstDefinition ∧
    [otherDefinition, firstDefinition, reflexivity 9].find? definesSeven = some otherDefinition := by
  decide

end Mettapedia.Logic.TierZero.Adequacy.MicromathCertificateOptimality
