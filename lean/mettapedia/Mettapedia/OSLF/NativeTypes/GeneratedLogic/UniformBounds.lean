module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.Invariance
public import Mettapedia.Logic.Relation.KeyedInterleaving

/-!
# Uniform tests on an invariant region

A single pass over a formula sometimes decides it on an entire set of
states. The set may be infinite and the graph can branch arbitrarily.
The inputs are partial observations of names and types. The certificate
obligations are forward closure and agreement of those observations
throughout the set. The test makes no assertion about predecessors,
contexts or the multiplicity of steps leading to the same target.

Least fixed points start at false everywhere in the region. Uniform
failure gives a pre-fixed set by including everything outside the region.
Uniform success is witnessed already at the empty set. The greatest
fixed point calculation is dual.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.UniformBounds

open Mettapedia.OSLF.MeTTaIL.Syntax

universe u v
variable {X : Type u}

/-- The two partial observations can be obtained from constructor
invariants. Unknown is admissible at every atom. -/
structure Observations where
  named : Pattern → Option Bool
  typed : TypeExpr → Option Bool

/-- All the local obligations, including all the non-contextual labels. -/
structure Valid (S : NativeStructure X) (U : Set X) (a : Observations) : Prop where
  closed : ∀ ⦃x label y⦄, x ∈ U → label.isContext = false → S.step x label y → y ∈ U
  named : ∀ ⦃x name b⦄, x ∈ U → a.named name = some b → (S.named x name ↔ b = true)
  typed : ∀ ⦃x type b⦄, x ∈ U → a.typed type = some b → (S.typed x type ↔ b = true)

/-- Test whether the evidence is sufficient for the requested polarity.
Two failures leave the question open. -/
def check (a : Observations) : {n : ℕ} → Formula n → (Fin n → Bool) → Bool → Bool
  | _, .top, _, b => b
  | _, .bot, _, b => !b
  | _, .var i, bits, b => bits i == b
  | _, .is p, _, b => a.named p == some b
  | _, .isNot p, _, b => a.named p == some (!b)
  | _, .typed t, _, b => a.typed t == some b
  | _, .untyped t, _, b => a.typed t == some (!b)
  | _, .and p q, bits, b =>
      if b then check a p bits b && check a q bits b else check a p bits b || check a q bits b
  | _, .or p q, bits, b =>
      if b then check a p bits b || check a q bits b else check a p bits b && check a q bits b
  | _, .mu body, bits, b => check a body (Fin.cons false bits) b
  | _, .nu body, bits, b => check a body (Fin.cons true bits) b
  | _, .possibly l body, bits, b => !b && !l.isContext && check a body bits false
  | _, .necessarily l body, bits, b => b && !l.isContext && check a body bits true
  | _, .atLeast 0 _ _ _, _, b => b
  | _, .allButFewer 0 _ _ _, _, b => !b
  | _, .atLeast (_+1) .forward l body, bits, b => !b && !l.isContext && check a body bits false
  | _, .allButFewer (_+1) .forward l body, bits, b => b && !l.isContext && check a body bits true
  | _, _, _, _ => false

def answer (a : Observations) (p : Formula 0) : Option Bool :=
  if check a p Fin.elim0 true then some true
  else if check a p Fin.elim0 false then some false else none

private def Agrees (U : Set X) {n : ℕ} (bits : Fin n → Bool) (env : Env X n) :=
  ∀ i, ∀ x ∈ U, x ∈ env i ↔ bits i = true

private theorem Agrees.push {U : Set X} {n : ℕ} {bits : Fin n → Bool} {env : Env X n}
    (h : Agrees U bits env) {T : Set X} {b : Bool} (one : ∀ x ∈ U, x ∈ T ↔ b = true) :
    Agrees U (Fin.cons b bits) (env.extend T) := by
  intro i
  exact Fin.cases one (fun j => h j) i

variable {S : NativeStructure X} {U : Set X} {a : Observations} (ok : Valid S U a)

section Soundness

include ok

private theorem sound {n : ℕ} (p : Formula n) {bits : Fin n → Bool} {env : Env X n}
    (ag : Agrees U bits env) {x : X} (hx : x ∈ U) :
    (check a p bits true = true → S.sat env p x) ∧
    (check a p bits false = true → ¬ S.sat env p x) := by
  cases shape : p with
  | top | bot => simp [check, NativeStructure.sat]
  | var i => simp [check, NativeStructure.sat, ag i x hx]
  | is p => simp only [check, NativeStructure.sat, beq_iff_eq]
            exact ⟨fun e => (ok.named hx e).2 rfl, fun e h => Bool.false_ne_true ((ok.named hx e).1 h)⟩
  | isNot p =>
    simp only [check, NativeStructure.sat, beq_iff_eq, Bool.not_true, Bool.not_false]
    exact ⟨fun e h => Bool.false_ne_true ((ok.named hx e).1 h), fun e nh => nh ((ok.named hx e).2 rfl)⟩
  | typed t =>
    simp only [check, NativeStructure.sat, beq_iff_eq]
    exact ⟨fun e => (ok.typed hx e).2 rfl, fun e h => Bool.false_ne_true ((ok.typed hx e).1 h)⟩
  | untyped t =>
    simp only [check, NativeStructure.sat, beq_iff_eq, Bool.not_true, Bool.not_false]
    exact ⟨fun e h => Bool.false_ne_true ((ok.typed hx e).1 h), fun e nh => nh ((ok.typed hx e).2 rfl)⟩
  | and left right =>
    have l := sound left ag hx
    have r := sound right ag hx
    simp only [check, NativeStructure.sat, ↓reduceIte, Bool.false_eq_true,
      Bool.and_eq_true, Bool.or_eq_true]
    exact ⟨fun h => ⟨l.1 h.1,r.1 h.2⟩, fun h pair => h.elim (l.2 · pair.1) (r.2 · pair.2)⟩
  | or left right =>
    have l := sound left ag hx
    have r := sound right ag hx
    simp only [check, NativeStructure.sat, ↓reduceIte, Bool.false_eq_true,
      Bool.and_eq_true, Bool.or_eq_true]
    exact ⟨fun h => h.imp l.1 r.1, fun h choice => choice.elim (l.2 h.1) (r.2 h.2)⟩
  | mu body =>
    simp only [check, NativeStructure.sat]
    constructor
    · intro yes closed prefixed
      have empty := ag.push (T := ∅) (b := false) (by simp)
      exact prefixed x (S.sat_mono body (env.extend_sub (Set.empty_subset closed)) x
        ((sound body empty hx).1 yes))
    · intro no least
      have outside := ag.push (T := Uᶜ) (b := false) (by simp)
      exact least Uᶜ (fun _ holds hy => (sound body outside hy).2 no holds) hx
  | nu body =>
    simp only [check, NativeStructure.sat]
    constructor
    · intro yes
      have inside := ag.push (T := U) (b := true) (by simp)
      exact ⟨U, hx, fun _ hy => (sound body inside hy).1 yes⟩
    · rintro no ⟨inv, inInv, preserved⟩
      have full := ag.push (T := Set.univ) (b := true) (by simp)
      exact (sound body full hx).2 no
        (S.sat_mono body (env.extend_sub (Set.subset_univ inv)) x (preserved x inInv))
  | possibly label body =>
    simp only [check, NativeStructure.sat, Bool.not_true, Bool.not_false, Bool.false_and,
      Bool.true_and, Bool.and_eq_true, Bool.not_eq_true', Bool.false_eq_true, false_implies, true_and]
    rintro ⟨plain, no⟩ ⟨y, step, holds⟩
    exact (sound body ag (ok.closed hx plain step)).2 no holds
  | necessarily label body =>
    simp only [check, NativeStructure.sat, Bool.false_and, Bool.true_and, Bool.and_eq_true,
      Bool.not_eq_true', Bool.false_eq_true, false_implies, and_true]
    rintro ⟨plain, yes⟩ y step
    exact (sound body ag (ok.closed hx plain step)).1 yes
  | atLeast k d label body =>
    cases k with
    | zero => simp [check, NativeStructure.sat, NativeStructure.atLeast_zero]
    | succ k =>
      cases d with
      | backward => simp [check]
      | forward =>
        simp only [check, NativeStructure.sat, NativeStructure.stepIn, Bool.not_true, Bool.not_false,
          Bool.false_and, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true', Bool.false_eq_true,
          false_implies, true_and]
        intro h many
        obtain ⟨y, ⟨step, holds⟩, _⟩ := (NativeStructure.atLeast_succ _ _).mp many
        exact (sound body ag (ok.closed hx h.1 step)).2 h.2 holds
  | allButFewer k d label body =>
    cases k with
    | zero => simp [check, NativeStructure.sat, NativeStructure.atLeast_zero]
    | succ k =>
      cases d with
      | backward => simp [check]
      | forward =>
        simp only [check, NativeStructure.sat, NativeStructure.stepIn, Bool.false_and, Bool.true_and,
          Bool.and_eq_true, Bool.not_eq_true', Bool.false_eq_true, false_implies, and_true]
        intro h many
        obtain ⟨y, ⟨step, fails⟩, _⟩ := (NativeStructure.atLeast_succ _ _).mp many
        exact fails ((sound body ag (ok.closed hx h.1 step)).1 h.2)
  | _ => simp [check]
termination_by sizeOf p
decreasing_by
  all_goals (subst_vars; simp_wf)
  all_goals omega

/-- A returned bit gives both directions of the semantic answer. -/
theorem answer_iff (p : Formula 0) {b : Bool} (found : answer a p = some b) {x : X} (hx : x ∈ U) :
    S.sat Env.closed p x ↔ b = true := by
  have pair := sound ok p (bits := Fin.elim0) (env := Env.closed) (fun i => i.elim0) hx
  unfold answer at found
  split at found
  · cases found
    exact iff_of_true (pair.1 (by assumption)) rfl
  · split at found
    · cases found
      exact iff_of_false (pair.2 (by assumption)) Bool.false_ne_true
    · cases found

end Soundness

/-! A closed region of a family of stores may be proved per coordinate.
A transition may change many coordinates and inspect any of them.
Each proposal is justified against the common pre-state. -/
section Parallel

variable {Key : Type u} {Cell : Key → Type v} {S : NativeStructure (∀ i, Cell i)}

def region (I : ∀ i, Set (Cell i)) : Set (∀ i, Cell i) :=
  {s | ∀ i, s i ∈ I i}

theorem parallel_closed {I : ∀ i, Set (Cell i)}
    {proposal : ∀ i, (∀ j, Cell j) → Cell i → Prop}
    (writes : ∀ ⦃s l t⦄, l.isContext = false → S.step s l t →
      ∀ i, t i = s i ∨ proposal i s (t i))
    (preserves : ∀ ⦃s⦄, s ∈ region I → ∀ ⦃i y⦄, proposal i s y → y ∈ I i)
    ⦃s l t⦄ (inside : s ∈ region I) (plain : l.isContext = false) (edge : S.step s l t) :
    t ∈ region I := by
  intro i
  rcases writes plain edge i with same | changed
  · rw [same]
    exact inside i
  · exact preserves inside changed

open Mettapedia.Logic.Relation.KeyedInterleaving (update fibre)

/-- In an interleaving it suffices to check each projected transition.
This works even when a read from another cell prevents commutation. -/
theorem interleaving_closed {I : ∀ i, Set (Cell i)}
    {proposal : ∀ i, (∀ j, Cell j) → Cell i → Prop}
    (moves : ∀ ⦃s l t⦄, l.isContext = false → S.step s l t → update proposal s t)
    (preserves : ∀ i, ∀ ⦃x y⦄, x ∈ I i → fibre proposal i x y → y ∈ I i)
    ⦃s l t⦄ (inside : s ∈ region I) (plain : l.isContext = false) (edge : S.step s l t) :
    t ∈ region I := by
  apply parallel_closed (proposal := proposal) _ _ inside plain edge
  · intro p label q noContext step j
    obtain ⟨i, changed, frame⟩ := moves noContext step
    by_cases same : j = i
    · subst j
      exact .inr changed
    · exact .inl (frame j same)
  · intro p each i y step
    exact preserves i (each i) ⟨p, rfl, step⟩

end Parallel

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.UniformBounds
