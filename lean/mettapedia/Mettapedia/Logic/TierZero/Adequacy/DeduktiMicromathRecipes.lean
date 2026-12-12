module

public import Mettapedia.Languages.Micromath.InstructionSemantics

/-!
# Lowering pointwise equality recipes to Micromath

The source fragment uses reflexivity, symmetry, transitivity, and congruence
for binary superposition. Congruence cites equations for its two named
compositions. These recipes correspond to pointwise Leibniz proof terms in
the Dedukti curriculum. The checked source facts are an ordered acyclic
sequence. A reference can cite any previous fact, including a snapshot fact.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiMicromathRecipes

open Mettapedia.Languages.Micromath
open InstructionSemantics

inductive Recipe where
  | refl (a : Symbol)
  | sym (a b : Symbol) (proof : Nat)
  | trans (a b c : Symbol) (ab bc : Nat)
  | congr (f left right left₁ right₁ left₂ right₂ : Symbol)
      (leftDefinition rightDefinition eq₁ eq₂ : Nat)

def Recipe.premises : Recipe → List (Nat × Claim)
  | .refl _ => []
  | .sym a b proof => [(proof, symbolEquality a b)]
  | .trans a b c ab bc => [(ab, symbolEquality a b), (bc, symbolEquality b c)]
  | .congr f left right left₁ right₁ left₂ right₂ ld rd eq₁ eq₂ =>
    [(ld, ⟨left, f, left₁, left₂⟩), (rd, ⟨right, f, right₁, right₂⟩),
      (eq₁, symbolEquality left₁ right₁), (eq₂, symbolEquality left₂ right₂)]

def Recipe.conclusion : Recipe → Claim
  | .refl a => reflexivity a
  | .sym a b _ => symbolEquality b a
  | .trans a _ c _ _ => symbolEquality a c
  | .congr _ left right _ _ _ _ _ _ _ _ => symbolEquality left right

def Recipe.check (facts : Array Claim) (r : Recipe) : Bool :=
  r.premises.all fun (i, c) => decide (facts[i]? = some c)

def checkFrom (facts : Array Claim) : List Recipe → Option (Array Claim)
  | [] => some facts
  | r :: rs => if r.check facts then checkFrom (facts.push r.conclusion) rs else none

/-- Leave the exact snapshot slots in place. The three following slots hold
two shared reflexivities and a private scratch result for symmetry. -/
def address (base i : Nat) : Nat := if i < base then i else i + 3

private theorem address_mono {base i j : Nat} (lt : i < j) : address base i < address base j := by
  unfold address
  split <;> split <;> omega

private theorem address_private (base i : Nat) :
    address base i ≠ base ∧ address base i ≠ base + 1 ∧ address base i ≠ base + 2 := by
  unfold address
  split <;> omega

def Recipe.lower (base dest : Nat) : Recipe → List Instruction
  | .refl a => [.infer (.refl a) dest]
  | .sym _ b p =>
    [.infer (.refl b) (base + 2),
      .infer (.subst2 (address base p) base (base + 1) (base + 2)) dest]
  | .trans _ _ _ ab bc =>
    [.infer (.subst1 (address base bc) base (base + 1) (address base ab)) dest]
  | .congr _ _ _ _ _ _ _ ld rd eq₁ eq₂ =>
    [.infer (.subst2 (address base rd) (address base eq₁)
      (address base eq₂) (address base ld)) dest]

def lowerFrom (base next : Nat) : List Recipe → List Instruction
  | [] => []
  | r :: rs => r.lower base (address base next) ++ lowerFrom base (next + 1) rs

def prepare (base : Nat) : List Instruction :=
  [.infer (.refl 0) base, .infer (.refl 1) (base + 1)]

def lower (base : Nat) (rs : List Recipe) : List Instruction :=
  prepare base ++ lowerFrom base base rs

structure Layout (base : Nat) (facts : Array Claim) (s : State) : Prop where
  first : s.slot base = reflexivity 0
  second : s.slot (base + 1) = reflexivity 1
  value : ∀ (i : Nat) (c : Claim), facts[i]? = some c → s.slot (address base i) = c

private def Recipe.writeState (r : Recipe) (base dest : Nat) (s : State) : State :=
  let scratch := match r with
    | .sym _ b _ => Function.update s.slot (base + 2) (reflexivity b)
    | _ => s.slot
  { s with slot := Function.update scratch dest r.conclusion }

private theorem lower_recipe {base dest : Nat} {facts : Array Claim} {s : State}
    (layout : Layout base facts s) (r : Recipe) (accepted : r.check facts = true) :
    (r.lower base dest).foldlM step s = some (r.writeState base dest s) := by
  have premise (i : Nat) (c : Claim) (member : (i,c) ∈ r.premises) :
      s.slot (address base i) = c :=
    layout.value i c (of_decide_eq_true ((List.all_eq_true.mp accepted) _ member))
  cases r with
  | refl => rfl
  | sym a b p =>
    have old := premise p (symbolEquality a b) (by simp [Recipe.premises])
    simp [Recipe.lower, List.foldlM, step, Inference.result, Recipe.writeState,
      Function.update_of_ne (address_private base p).2.2,
      layout.first, layout.second, old, substitute2?, Substitute2Guard,
      symbolEquality, reflexivity, Recipe.conclusion]
  | trans a b c ab bc =>
    have first := premise ab (symbolEquality a b) (by simp [Recipe.premises])
    have second := premise bc (symbolEquality b c) (by simp [Recipe.premises])
    simp [Recipe.lower, List.foldlM, step, Inference.result, Recipe.writeState,
      layout.first, layout.second, first, second, substitute1?, Substitute1Guard,
      symbolEquality, reflexivity, Recipe.conclusion]
  | congr f left right left₁ right₁ left₂ right₂ ld rd eq₁ eq₂ =>
    have leftDef := premise ld ⟨left,f,left₁,left₂⟩ (by simp [Recipe.premises])
    have rightDef := premise rd ⟨right,f,right₁,right₂⟩ (by simp [Recipe.premises])
    have arg₁ := premise eq₁ (symbolEquality left₁ right₁) (by simp [Recipe.premises])
    have arg₂ := premise eq₂ (symbolEquality left₂ right₂) (by simp [Recipe.premises])
    simp [Recipe.lower, List.foldlM, step, Inference.result, Recipe.writeState,
      leftDef, rightDef, arg₁, arg₂, substitute2?, Substitute2Guard,
      symbolEquality, Recipe.conclusion]

private theorem written_slot (r : Recipe) (base dest : Nat) (s : State) :
    (r.writeState base dest s).slot dest = r.conclusion := by
  cases r <;> simp [Recipe.writeState]

private theorem other_slot (r : Recipe) (base dest i : Nat) (s : State)
    (neDest : i ≠ dest) (neScratch : i ≠ base + 2) :
    (r.writeState base dest s).slot i = s.slot i := by
  cases r <;> simp [Recipe.writeState, Function.update_of_ne neDest, Function.update_of_ne neScratch]

private theorem after_recipe {base : Nat} {facts : Array Claim} {s : State}
    (layout : Layout base facts s) (r : Recipe) :
    Layout base (facts.push r.conclusion) (r.writeState base (address base facts.size) s) := by
  have excluded := address_private base facts.size
  refine ⟨?_, ?_, ?_⟩
  · rw [other_slot _ _ _ _ _ excluded.1.symm (by omega)]
    exact layout.first
  · rw [other_slot _ _ _ _ _ excluded.2.1.symm (by omega)]
    exact layout.second
  · intro i c found
    rw [Array.getElem?_push] at found
    split at found
    next eq =>
      subst i
      cases Option.some.inj found
      exact written_slot r base _ s
    next _ =>
      have lt := (Array.getElem?_eq_some_iff.mp found).1
      rw [other_slot _ _ _ _ _ (Nat.ne_of_lt (address_mono lt)) (address_private base i).2.2]
      exact layout.value i c found

theorem lowerFrom_sound {base : Nat} {facts out : Array Claim} {s : State}
    (layout : Layout base facts s) (rs : List Recipe) (ok : checkFrom facts rs = some out) :
    ∃ final, (lowerFrom base facts.size rs).foldlM step s = some final ∧
      Layout base out final ∧ final.frontier = s.frontier := by
  induction rs generalizing facts s with
  | nil =>
    cases Option.some.inj ok
    exact ⟨s, rfl, layout, rfl⟩
  | cons r rs ih =>
    cases check : r.check facts with
    | false => simp [checkFrom, check] at ok
    | true =>
      have tail : checkFrom (facts.push r.conclusion) rs = some out := by
        simpa [checkFrom, check] using ok
      obtain ⟨final, ran, labels, frontier⟩ := ih (after_recipe layout r) tail
      refine ⟨final, ?_, labels, frontier⟩
      simpa [lowerFrom, List.foldlM_append, lower_recipe layout r check] using ran

theorem lower_sound {facts out : Array Claim} {s : State} (rs : List Recipe)
    (seed : ∀ i c, facts[i]? = some c → s.slot i = c) (ok : checkFrom facts rs = some out) :
    ∃ final, (lower facts.size rs).foldlM step s = some final ∧
      Layout facts.size out final ∧ final.frontier = s.frontier := by
  let base := facts.size
  let prepared : State := ⟨s.frontier,
    Function.update (Function.update s.slot base (reflexivity 0)) (base + 1) (reflexivity 1)⟩
  have ready : Layout base facts prepared := by
    refine ⟨?_, ?_, ?_⟩
    · simp [prepared]
    · simp [prepared]
    · intro i c found
      have lt : i < base := (Array.getElem?_eq_some_iff.mp found).1
      simp [prepared, address, lt, Function.update_of_ne (show i ≠ base + 1 by omega),
        Function.update_of_ne (Nat.ne_of_lt lt), seed i c found]
  obtain ⟨final, ran, realized, frontier⟩ := lowerFrom_sound ready rs ok
  exact ⟨final, by simpa [lower, List.foldlM_append, prepare, step, Inference.result, prepared] using ran,
    realized, frontier⟩

theorem lowerFrom_length (base next : Nat) (rs : List Recipe) :
    (lowerFrom base next rs).length ≤ 2 * rs.length := by
  induction rs generalizing next with
  | nil => simp [lowerFrom]
  | cons r rs ih =>
    have tail := ih (next + 1)
    cases r <;> simp [lowerFrom, Recipe.lower] <;> omega

theorem lower_length (base : Nat) (rs : List Recipe) :
    (lower base rs).length ≤ 2 * rs.length + 2 := by
  have bound := lowerFrom_length base base rs
  simp [lower, prepare]
  omega

def Recipe.isSymmetry : Recipe → Bool
  | .sym .. => true
  | _ => false

private theorem lowerFrom_length_exact (base next : Nat) (rs : List Recipe) :
    (lowerFrom base next rs).length = rs.length + rs.countP Recipe.isSymmetry := by
  induction rs generalizing next with
  | nil => rfl
  | cons r rs ih =>
    cases r <;> simp [lowerFrom, Recipe.lower, List.countP_cons, Recipe.isSymmetry, ih] <;> omega

theorem lower_length_exact (base : Nat) (rs : List Recipe) :
    (lower base rs).length = rs.length + rs.countP Recipe.isSymmetry + 2 := by
  simp [lower, prepare, lowerFrom_length_exact]

/-- Source checking visits at most four prior facts for each recipe. -/
theorem premise_checks_bound (rs : List Recipe) :
    (rs.map fun r => r.premises.length).sum ≤ 4 * rs.length := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have reads : r.premises.length ≤ 4 := by cases r <;> simp [Recipe.premises]
    omega

end Mettapedia.Logic.TierZero.Adequacy.DeduktiMicromathRecipes
