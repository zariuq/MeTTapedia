module

public import Mathlib.Logic.Relation
public import Mathlib.Logic.Function.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Basic

/-!
# Pattern-respecting sealing

A restriction on what an observer may *say* is not a restriction on what an
observer may *do*. A logic can forbid its observers to open a constructor, and
still every program that observes by rewriting carries patterns, and a pattern
can open anything. This module makes that gap exact on a small core of terms,
patterns and rewrite rules, and gives the condition that closes it.

**The core.** Terms are atoms, pairs and capsules; a capsule has a brand, an
identity and a payload (`Tm`). A program is a list of rules, a pattern and a
template (`Rule`); a step rewrites a whole term by a rule whose pattern matches
(`Step`). A repeated pattern variable compares terms with the runtime's
equality, which is a parameter: content equality (`contentEq`) or identity
equality (`identityEq`), which compares capsules by brand and identity and
never looks at payloads. A program accepts a term when it rewrites it to the
atom `1` (`Accepts`).

**What the restricted observer can say.** The structural formulas `SFormula`
test atoms, pairs and the brand of a capsule, and cannot open one. Two terms
that differ only in the payloads of the capsules of a brand `b` (`Blind b`)
satisfy the same formulas (`sat_iff_of_blind`).

**The leaks.**
* **A destructuring pattern** (`destructuring_leaks`): one rule whose pattern
  opens the capsules of `b` accepts the capsule of payload `1` and rejects the
  capsule of payload `2`. So indistinguishability for the restricted observer
  is not preserved once the observer is a program
  (`observer_restriction_not_preserved`), under either equality.
* **Content equality** (`contentEquality_leaks`): a rule that mentions no
  capsule at all, `(pair $x $x) → 1`, tells the pair of one capsule with itself
  from the pair of two capsules with the same identity and different payloads,
  when repeated variables compare content.

**The condition that closes them** (`accepts_iff_of_respects`). If no pattern
or template of the program mentions the brand (`Respects`) and repeated
variables compare by identity, the program does not tell apart terms that
differ only in the payloads of that brand: such terms are related by a
simulation of the program's steps (`step_blind`).

**What it costs code that does not use seals: nothing.** A program that mentions
no capsule respects every brand (`respects_of_capsuleFree`), and on terms
without capsules identity equality is content equality
(`identityEq_eq_contentEq`), so such a program takes exactly the same steps
under both runtimes (`step_identity_iff_content`).

CeTTa's seal primitive realizes the condition: a capsule is an opaque leaf that
no pattern opens and whose equality is its identity. A seal by convention, a
data constructor that observers promise not to open, has both leaks.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Seal.PatternRespect

/-! ## Terms -/

/-- Terms: atoms, pairs, and capsules with a brand, an identity and a payload. -/
inductive Tm (Brand : Type) where
  | atom (n : ℕ)
  | pair (left right : Tm Brand)
  | capsule (brand : Brand) (id : ℕ) (payload : Tm Brand)
  deriving DecidableEq

variable {Brand : Type} [DecidableEq Brand]

/-- Replace the payloads of the capsules of brand `b` by the atom `0`. -/
def erase (b : Brand) : Tm Brand → Tm Brand
  | .atom n => .atom n
  | .pair left right => .pair (erase b left) (erase b right)
  | .capsule c i payload => if c = b then .capsule c i (.atom 0) else .capsule c i (erase b payload)

/-- Replace every payload by the atom `0`: what identity can see. -/
def eraseAll : Tm Brand → Tm Brand
  | .atom n => .atom n
  | .pair left right => .pair (eraseAll left) (eraseAll right)
  | .capsule c i _ => .capsule c i (.atom 0)

theorem eraseAll_erase (b : Brand) : ∀ t : Tm Brand, eraseAll (erase b t) = eraseAll t
  | .atom _ => rfl
  | .pair left right => by
      simp only [erase, eraseAll, eraseAll_erase b left, eraseAll_erase b right]
  | .capsule c i payload => by
      by_cases same : c = b <;> simp [erase, eraseAll, same]

/-- Two terms that differ at most in the payloads of the capsules of brand
`b`. -/
def Blind (b : Brand) (t u : Tm Brand) : Prop := erase b t = erase b u

theorem Blind.symm {b : Brand} {t u : Tm Brand} (blind : Blind b t u) : Blind b u t :=
  Eq.symm blind

theorem Blind.eraseAll_eq {b : Brand} {t u : Tm Brand} (blind : Blind b t u) :
    eraseAll t = eraseAll u := by
  rw [← eraseAll_erase b t, ← eraseAll_erase b u, blind]

theorem blind_atom_iff {b : Brand} {n : ℕ} {u : Tm Brand} :
    Blind b (.atom n) u ↔ u = .atom n := by
  constructor
  · intro blind
    cases u with
    | atom m => simpa [Blind, erase, eq_comm] using blind
    | pair _ _ => simp [Blind, erase] at blind
    | capsule c i payload => by_cases same : c = b <;> simp [Blind, erase, same] at blind
  · rintro rfl
    rfl

theorem blind_capsule {b : Brand} {c₁ c₂ : Brand} {i₁ i₂ : ℕ} {p₁ p₂ : Tm Brand}
    (blind : Blind b (.capsule c₁ i₁ p₁) (.capsule c₂ i₂ p₂)) :
    c₁ = c₂ ∧ i₁ = i₂ ∧ (c₁ ≠ b → Blind b p₁ p₂) := by
  by_cases first : c₁ = b <;> by_cases second : c₂ = b <;> simp_all [Blind, erase]

/-! ## The runtime's equality -/

/-- Content equality: payloads included. -/
def contentEq (s t : Tm Brand) : Bool := decide (s = t)

/-- Identity equality: capsules by brand and identity, payloads never read. -/
def identityEq (s t : Tm Brand) : Bool := decide (eraseAll s = eraseAll t)

theorem identityEq_blind {b : Brand} {s s' t t' : Tm Brand} (first : Blind b s s')
    (second : Blind b t t') : identityEq s t = identityEq s' t' := by
  simp [identityEq, first.eraseAll_eq, second.eraseAll_eq]

/-! ## Patterns, matching and steps -/

/-- Patterns and templates. A capsule pattern opens a capsule of its brand,
whatever its identity; a capsule template builds a capsule of identity `0`. -/
inductive Pat (Brand : Type) where
  | var (i : ℕ)
  | atom (n : ℕ)
  | pair (left right : Pat Brand)
  | capsule (brand : Brand) (payload : Pat Brand)

/-- Bindings of pattern variables. -/
abbrev Env (Brand : Type) := ℕ → Option (Tm Brand)

/-- Matching against a term, extending the bindings. A repeated variable
compares its terms with `eqv`. -/
def matchPat (eqv : Tm Brand → Tm Brand → Bool) :
    Pat Brand → Tm Brand → Env Brand → Option (Env Brand)
  | .var i, t, σ =>
      match σ i with
      | none => some (Function.update σ i (some t))
      | some s => if eqv s t then some σ else none
  | .atom n, .atom m, σ => if n = m then some σ else none
  | .pair p q, .pair left right, σ =>
      (matchPat eqv p left σ).bind fun σ' => matchPat eqv q right σ'
  | .capsule c p, .capsule c' _ payload, σ => if c = c' then matchPat eqv p payload σ else none
  | _, _, _ => none

/-- Instantiating a template. -/
def inst (σ : Env Brand) : Pat Brand → Tm Brand
  | .var i => (σ i).getD (.atom 0)
  | .atom n => .atom n
  | .pair p q => .pair (inst σ p) (inst σ q)
  | .capsule c p => .capsule c 0 (inst σ p)

/-- A rewrite rule. -/
structure Rule (Brand : Type) where
  lhs : Pat Brand
  rhs : Pat Brand

/-- One step: a rule whose pattern matches the whole term rewrites it. -/
def Step (eqv : Tm Brand → Tm Brand → Bool) (P : List (Rule Brand)) (t u : Tm Brand) : Prop :=
  ∃ r ∈ P, ∃ σ, matchPat eqv r.lhs t (fun _ => none) = some σ ∧ u = inst σ r.rhs

/-- A program accepts a term when it rewrites it to the atom `1`. -/
def Accepts (eqv : Tm Brand → Tm Brand → Bool) (P : List (Rule Brand)) (t : Tm Brand) : Prop :=
  Relation.ReflTransGen (Step eqv P) t (.atom 1)

/-! ## What the restricted observer can say -/

/-- Structural formulas that test atoms, pairs and brands, and open no
capsule. -/
inductive SFormula (Brand : Type) where
  | any
  | atom (n : ℕ)
  | pair (left right : SFormula Brand)
  | sealedBy (brand : Brand)

def SFormula.sat : SFormula Brand → Tm Brand → Prop
  | .any, _ => True
  | .atom n, t => t = .atom n
  | .pair φ ψ, .pair left right => φ.sat left ∧ ψ.sat right
  | .pair _ _, _ => False
  | .sealedBy c, .capsule c' _ _ => c = c'
  | .sealedBy _, _ => False

/-- **The restricted observer cannot tell payloads apart.** -/
theorem sat_iff_of_blind {b : Brand} : ∀ (φ : SFormula Brand) {t u : Tm Brand},
    Blind b t u → (φ.sat t ↔ φ.sat u)
  | .any, _, _, _ => Iff.rfl
  | .atom n, t, u, blind => by
      cases t with
      | atom m =>
          have := blind_atom_iff.mp blind
          subst this
          exact Iff.rfl
      | pair l r =>
          cases u with
          | atom m =>
              have := blind_atom_iff.mp blind.symm
              exact absurd this (by simp)
          | pair _ _ => simp [SFormula.sat]
          | capsule _ _ _ => simp [SFormula.sat]
      | capsule c i p =>
          cases u with
          | atom m =>
              have := blind_atom_iff.mp blind.symm
              exact absurd this (by simp)
          | pair _ _ => simp [SFormula.sat]
          | capsule _ _ _ => simp [SFormula.sat]
  | .pair φ ψ, t, u, blind => by
      cases t with
      | pair l r =>
          cases u with
          | pair l' r' =>
              simp only [Blind, erase, Tm.pair.injEq] at blind
              exact and_congr (sat_iff_of_blind φ blind.1) (sat_iff_of_blind ψ blind.2)
          | atom _ => simp [Blind, erase] at blind
          | capsule c i p => by_cases same : c = b <;> simp [Blind, erase, same] at blind
      | atom m =>
          have := blind_atom_iff.mp blind
          subst this
          exact Iff.rfl
      | capsule c i p =>
          cases u with
          | capsule _ _ _ => simp [SFormula.sat]
          | atom _ => by_cases same : c = b <;> simp [Blind, erase, same] at blind
          | pair _ _ => by_cases same : c = b <;> simp [Blind, erase, same] at blind
  | .sealedBy c, t, u, blind => by
      cases t with
      | capsule c₁ i₁ p₁ =>
          cases u with
          | capsule c₂ i₂ p₂ =>
              simp [SFormula.sat, (blind_capsule blind).1]
          | atom _ => by_cases same : c₁ = b <;> simp [Blind, erase, same] at blind
          | pair _ _ => by_cases same : c₁ = b <;> simp [Blind, erase, same] at blind
      | atom m =>
          have := blind_atom_iff.mp blind
          subst this
          exact Iff.rfl
      | pair l r =>
          cases u with
          | pair _ _ => simp [SFormula.sat]
          | atom _ => simp [Blind, erase] at blind
          | capsule c' _ _ => by_cases same : c' = b <;> simp [Blind, erase, same] at blind

/-! ## The leaks -/

section Leaks

variable (b : Brand)

/-- The rule that opens the capsules of `b` and returns their payload. -/
def opener : List (Rule Brand) := [⟨.capsule b (.var 0), .var 0⟩]

/-- The capsule of brand `b`, identity `0` and payload `n`. -/
def box (n : ℕ) : Tm Brand := .capsule b 0 (.atom n)

theorem box_blind (m n : ℕ) : Blind b (box b m) (box b n) := by
  simp [Blind, box, erase]

/-- Every step of `opener` from a capsule of `b` returns its payload. -/
theorem opener_step {eqv : Tm Brand → Tm Brand → Bool} {n : ℕ} {u : Tm Brand}
    (step : Step eqv (opener b) (box b n) u) : u = .atom n := by
  obtain ⟨r, member, σ, matched, rfl⟩ := step
  simp only [opener, List.mem_singleton] at member
  subst member
  simp [matchPat, box] at matched
  subst matched
  simp [inst]

/-- No step of `opener` leaves an atom. -/
theorem opener_atom_stuck {eqv : Tm Brand → Tm Brand → Bool} {n : ℕ} {u : Tm Brand} :
    ¬ Step eqv (opener b) (.atom n) u := by
  rintro ⟨r, member, σ, matched, _⟩
  simp only [opener, List.mem_singleton] at member
  subst member
  simp [matchPat] at matched

theorem opener_accepts (eqv : Tm Brand → Tm Brand → Bool) : Accepts eqv (opener b) (box b 1) :=
  Relation.ReflTransGen.single ⟨_, List.mem_singleton_self _,
    Function.update (fun _ => none) 0 (some (.atom 1)), by simp [matchPat, box], by simp [inst]⟩

theorem opener_rejects (eqv : Tm Brand → Tm Brand → Bool) :
    ¬ Accepts eqv (opener b) (box b 2) := by
  intro accepted
  have invariant : ∀ x, Relation.ReflTransGen (Step eqv (opener b)) (box b 2) x →
      x = box b 2 ∨ x = .atom 2 := by
    intro x reached
    induction reached with
    | refl => exact Or.inl rfl
    | tail _ step previous =>
        rcases previous with rfl | rfl
        · exact Or.inr (opener_step b step)
        · exact absurd step (opener_atom_stuck b)
  rcases invariant _ accepted with same | same
  · simp [box] at same
  · simp at same

/-- **A destructuring pattern leaks**, under either equality. -/
theorem destructuring_leaks (eqv : Tm Brand → Tm Brand → Bool) :
    Blind b (box b 1) (box b 2) ∧
      Accepts eqv (opener b) (box b 1) ∧ ¬ Accepts eqv (opener b) (box b 2) :=
  ⟨box_blind b 1 2, opener_accepts b eqv, opener_rejects b eqv⟩

/-- **Indistinguishability for the restricted observer is not preserved once
the observer is a program whose patterns ignore the restriction.** -/
theorem observer_restriction_not_preserved (brand : Brand) (eqv : Tm Brand → Tm Brand → Bool) :
    ∃ (t u : Tm Brand) (P : List (Rule Brand)),
      (∀ φ : SFormula Brand, φ.sat t ↔ φ.sat u) ∧ Accepts eqv P t ∧ ¬ Accepts eqv P u :=
  ⟨box brand 1, box brand 2, opener brand, fun φ => sat_iff_of_blind φ (box_blind brand 1 2),
    opener_accepts brand eqv, opener_rejects brand eqv⟩

/-- The rule `(pair $x $x) → 1`: it mentions no capsule. -/
def twins : List (Rule (Brand)) := [⟨.pair (.var 0) (.var 0), .atom 1⟩]

theorem twins_step {eqv : Tm Brand → Tm Brand → Bool} {t u : Tm Brand}
    (step : Step eqv twins t u) : u = .atom 1 ∧ ∃ x y, t = .pair x y ∧ eqv x y = true := by
  obtain ⟨r, member, σ, matched, rfl⟩ := step
  simp only [twins, List.mem_singleton] at member
  subst member
  cases t with
  | pair x y =>
      refine ⟨rfl, x, y, rfl, ?_⟩
      by_contra different
      simp [matchPat, different] at matched
  | atom _ => simp [matchPat] at matched
  | capsule _ _ _ => simp [matchPat] at matched

/-- **Content equality leaks through a repeated variable**, with a rule that
mentions no capsule. -/
theorem contentEquality_leaks :
    Blind b (.pair (box b 1) (box b 1)) (.pair (box b 1) (box b 2)) ∧
      Accepts contentEq twins (.pair (box b 1) (box b 1)) ∧
        ¬ Accepts contentEq twins (.pair (box b 1) (box b 2)) := by
  refine ⟨by simp [Blind, box, erase], ?_, ?_⟩
  · exact Relation.ReflTransGen.single ⟨_, List.mem_singleton_self _,
      Function.update (fun _ => none) 0 (some (box b 1)), by simp [matchPat, contentEq],
      by simp [inst]⟩
  · intro accepted
    rcases Relation.ReflTransGen.cases_head accepted with same | ⟨middle, step, _⟩
    · simp at same
    · obtain ⟨_, x, y, same, equal⟩ := twins_step step
      simp only [Tm.pair.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      simp [contentEq, box] at equal

end Leaks

/-! ## The condition that closes the leaks -/

/-- A pattern or template mentions the brand `b`. -/
def Pat.Mentions (b : Brand) : Pat Brand → Prop
  | .var _ => False
  | .atom _ => False
  | .pair p q => p.Mentions b ∨ q.Mentions b
  | .capsule c p => c = b ∨ p.Mentions b

/-- **Pattern-respecting**: no pattern or template of the program mentions the
brand. -/
def Respects (b : Brand) (P : List (Rule Brand)) : Prop :=
  ∀ r ∈ P, ¬ r.lhs.Mentions b ∧ ¬ r.rhs.Mentions b

/-- Related bindings: bound at the same variables, to blind terms. -/
def EnvBlind (b : Brand) (σ τ : Env Brand) : Prop :=
  ∀ i, (σ i = none ∧ τ i = none) ∨ ∃ s s', σ i = some s ∧ τ i = some s' ∧ Blind b s s'

/-- Related results of matching: both fail, or both succeed with related
bindings. -/
def OptBlind (b : Brand) (first second : Option (Env Brand)) : Prop :=
  (first = none ∧ second = none) ∨
    ∃ σ τ, first = some σ ∧ second = some τ ∧ EnvBlind b σ τ

theorem envBlind_update {b : Brand} {σ τ : Env Brand} (related : EnvBlind b σ τ) (i : ℕ)
    {t u : Tm Brand} (blind : Blind b t u) :
    EnvBlind b (Function.update σ i (some t)) (Function.update τ i (some u)) := by
  intro j
  by_cases same : j = i
  · subst same
    exact Or.inr ⟨t, u, by simp, by simp, blind⟩
  · simpa [Function.update_of_ne same] using related j

/-- **Matching a pattern that does not mention the brand cannot tell payloads
of the brand apart**, when repeated variables compare by identity. -/
theorem matchPat_blind {b : Brand} : ∀ (p : Pat Brand), ¬ p.Mentions b →
    ∀ {t u : Tm Brand} {σ τ : Env Brand}, Blind b t u → EnvBlind b σ τ →
      OptBlind b (matchPat identityEq p t σ) (matchPat identityEq p u τ)
  | .var i, _, t, u, σ, τ, blind, related => by
      rcases related i with ⟨none₁, none₂⟩ | ⟨s, s', some₁, some₂, blind'⟩
      · exact Or.inr ⟨_, _, by simp [matchPat, none₁], by simp [matchPat, none₂],
          envBlind_update related i blind⟩
      · have same := identityEq_blind blind' blind
        by_cases equal : identityEq s t = true
        · exact Or.inr ⟨σ, τ, by simp [matchPat, some₁, equal],
            by simp [matchPat, some₂, ← same, equal], related⟩
        · exact Or.inl ⟨by simp [matchPat, some₁, equal],
            by simp [matchPat, some₂, ← same, equal]⟩
  | .atom n, _, t, u, σ, τ, blind, related => by
      cases t with
      | atom m =>
          have := blind_atom_iff.mp blind
          subst this
          by_cases same : n = m
          · exact Or.inr ⟨σ, τ, by simp [matchPat, same], by simp [matchPat, same], related⟩
          · exact Or.inl ⟨by simp [matchPat, same], by simp [matchPat, same]⟩
      | pair l r =>
          refine Or.inl ⟨by simp [matchPat], ?_⟩
          cases u with
          | atom m => exact absurd (blind_atom_iff.mp blind.symm) (by simp)
          | pair _ _ => simp [matchPat]
          | capsule _ _ _ => simp [matchPat]
      | capsule c i p =>
          refine Or.inl ⟨by simp [matchPat], ?_⟩
          cases u with
          | atom m => exact absurd (blind_atom_iff.mp blind.symm) (by simp)
          | pair _ _ => simp [matchPat]
          | capsule _ _ _ => simp [matchPat]
  | .pair p q, unmentioned, t, u, σ, τ, blind, related => by
      simp only [Pat.Mentions, not_or] at unmentioned
      cases t with
      | pair l r =>
          cases u with
          | pair l' r' =>
              simp only [Blind, erase, Tm.pair.injEq] at blind
              rcases matchPat_blind p unmentioned.1 blind.1 related with
                ⟨none₁, none₂⟩ | ⟨σ', τ', some₁, some₂, related'⟩
              · exact Or.inl ⟨by simp [matchPat, none₁], by simp [matchPat, none₂]⟩
              · have rest := matchPat_blind q unmentioned.2 blind.2 related'
                simpa [matchPat, some₁, some₂] using rest
          | atom _ => simp [Blind, erase] at blind
          | capsule c i p' => by_cases same : c = b <;> simp [Blind, erase, same] at blind
      | atom m =>
          have := blind_atom_iff.mp blind
          subst this
          exact Or.inl ⟨by simp [matchPat], by simp [matchPat]⟩
      | capsule c i p' =>
          refine Or.inl ⟨by simp [matchPat], ?_⟩
          cases u with
          | atom m => simp [matchPat]
          | pair _ _ => by_cases same : c = b <;> simp [Blind, erase, same] at blind
          | capsule _ _ _ => simp [matchPat]
  | .capsule c p, unmentioned, t, u, σ, τ, blind, related => by
      simp only [Pat.Mentions, not_or] at unmentioned
      cases t with
      | capsule c₁ i₁ p₁ =>
          cases u with
          | capsule c₂ i₂ p₂ =>
              obtain ⟨rfl, rfl, payloads⟩ := blind_capsule blind
              by_cases same : c = c₁
              · subst same
                simpa [matchPat] using
                  matchPat_blind p unmentioned.2 (payloads unmentioned.1) related
              · exact Or.inl ⟨by simp [matchPat, same], by simp [matchPat, same]⟩
          | atom _ => by_cases same : c₁ = b <;> simp [Blind, erase, same] at blind
          | pair _ _ => by_cases same : c₁ = b <;> simp [Blind, erase, same] at blind
      | atom m =>
          have := blind_atom_iff.mp blind
          subst this
          exact Or.inl ⟨by simp [matchPat], by simp [matchPat]⟩
      | pair l r =>
          refine Or.inl ⟨by simp [matchPat], ?_⟩
          cases u with
          | atom m => simp [matchPat]
          | pair _ _ => simp [matchPat]
          | capsule c' _ _ => by_cases same : c' = b <;> simp [Blind, erase, same] at blind

/-- **Instantiating a template that does not mention the brand keeps payloads
of the brand apart from everything else.** -/
theorem inst_blind {b : Brand} {σ τ : Env Brand} (related : EnvBlind b σ τ) :
    ∀ (p : Pat Brand), ¬ p.Mentions b → Blind b (inst σ p) (inst τ p)
  | .var i, _ => by
      rcases related i with ⟨none₁, none₂⟩ | ⟨s, s', some₁, some₂, blind⟩
      · simp [Blind, inst, none₁, none₂]
      · simpa [inst, some₁, some₂] using blind
  | .atom n, _ => rfl
  | .pair p q, unmentioned => by
      simp only [Pat.Mentions, not_or] at unmentioned
      simp only [Blind, inst, erase] at *
      rw [inst_blind related p unmentioned.1, inst_blind related q unmentioned.2]
  | .capsule c p, unmentioned => by
      simp only [Pat.Mentions, not_or] at unmentioned
      have different : c ≠ b := unmentioned.1
      have payloads := inst_blind related p unmentioned.2
      simp only [Blind, inst, erase, different, ite_false] at *
      rw [payloads]

/-- **A respecting program simulates itself across payloads of the brand.** -/
theorem step_blind {b : Brand} {P : List (Rule Brand)} (respects : Respects b P)
    {t t' u : Tm Brand} (blind : Blind b t u) (step : Step identityEq P t t') :
    ∃ u', Step identityEq P u u' ∧ Blind b t' u' := by
  obtain ⟨r, member, σ, matched, rfl⟩ := step
  have empty : EnvBlind b (fun _ => none) (fun _ => none) := fun _ => Or.inl ⟨rfl, rfl⟩
  rcases matchPat_blind r.lhs (respects r member).1 blind empty with
    ⟨none₁, _⟩ | ⟨σ', τ', some₁, some₂, related⟩
  · rw [matched] at none₁
    exact absurd none₁ (by simp)
  · rw [matched] at some₁
    obtain rfl := Option.some.inj some₁
    exact ⟨inst τ' r.rhs, ⟨r, member, τ', some₂, rfl⟩,
      inst_blind related r.rhs (respects r member).2⟩

theorem accepts_of_blind {b : Brand} {P : List (Rule Brand)} (respects : Respects b P)
    {t u : Tm Brand} (blind : Blind b t u) (accepted : Accepts identityEq P t) :
    Accepts identityEq P u := by
  have run : ∀ x, Relation.ReflTransGen (Step identityEq P) t x → ∀ u, Blind b t u →
      ∃ u', Relation.ReflTransGen (Step identityEq P) u u' ∧ Blind b x u' := by
    intro x reached
    induction reached with
    | refl => exact fun u blind => ⟨u, .refl, blind⟩
    | tail _ step previous =>
        intro u blind
        obtain ⟨u', run', blind'⟩ := previous u blind
        obtain ⟨u'', step', blind''⟩ := step_blind respects blind' step
        exact ⟨u'', run'.tail step', blind''⟩
  obtain ⟨u', run', blind'⟩ := run _ accepted u blind
  rw [blind_atom_iff.mp blind'] at run'
  exact run'

/-- **The condition closes the leaks**: a program whose patterns and templates
respect the brand, with repeated variables compared by identity, accepts terms
that differ only in the payloads of the brand alike. -/
theorem accepts_iff_of_respects {b : Brand} {P : List (Rule Brand)} (respects : Respects b P)
    {t u : Tm Brand} (blind : Blind b t u) :
    Accepts identityEq P t ↔ Accepts identityEq P u :=
  ⟨accepts_of_blind respects blind, accepts_of_blind respects blind.symm⟩

/-- Positive control: under identity equality the twin rule, which respects
every brand, no longer tells the two pairs apart. -/
theorem twins_identity (b : Brand) :
    Accepts identityEq twins (.pair (box b 1) (box b 1)) ∧
      Accepts identityEq twins (.pair (box b 1) (box b 2)) := by
  have respects : Respects b (twins (Brand := Brand)) := by
    simp [Respects, twins, Pat.Mentions]
  have accepted : Accepts identityEq twins (.pair (box b 1) (box b 1)) :=
    Relation.ReflTransGen.single ⟨_, List.mem_singleton_self _,
      Function.update (fun _ => none) 0 (some (box b 1)), by simp [matchPat, identityEq],
      by simp [inst]⟩
  exact ⟨accepted, (accepts_iff_of_respects respects (by simp [Blind, box, erase])).mp accepted⟩

/-! ## What it costs code without seals -/

/-- A term without capsules. -/
def Tm.CapsuleFree : Tm Brand → Prop
  | .atom _ => True
  | .pair left right => left.CapsuleFree ∧ right.CapsuleFree
  | .capsule _ _ _ => False

/-- A pattern or template without capsules. -/
def Pat.CapsuleFree : Pat Brand → Prop
  | .var _ => True
  | .atom _ => True
  | .pair p q => p.CapsuleFree ∧ q.CapsuleFree
  | .capsule _ _ => False

omit [DecidableEq Brand] in
theorem Pat.not_mentions_of_capsuleFree (b : Brand) : ∀ p : Pat Brand, p.CapsuleFree → ¬ p.Mentions b
  | .var _, _ => id
  | .atom _, _ => id
  | .pair p q, ⟨first, second⟩ => by
      simp only [Pat.Mentions, not_or]
      exact ⟨Pat.not_mentions_of_capsuleFree b p first, Pat.not_mentions_of_capsuleFree b q second⟩
  | .capsule _ _, free => free.elim

omit [DecidableEq Brand] in
/-- **A program that mentions no capsule respects every brand.** -/
theorem respects_of_capsuleFree {P : List (Rule Brand)}
    (free : ∀ r ∈ P, r.lhs.CapsuleFree ∧ r.rhs.CapsuleFree) (b : Brand) : Respects b P :=
  fun r member => ⟨Pat.not_mentions_of_capsuleFree b _ (free r member).1,
    Pat.not_mentions_of_capsuleFree b _ (free r member).2⟩

omit [DecidableEq Brand] in
theorem eraseAll_of_capsuleFree : ∀ t : Tm Brand, t.CapsuleFree → eraseAll t = t
  | .atom _, _ => rfl
  | .pair left right, ⟨first, second⟩ => by
      simp [eraseAll, eraseAll_of_capsuleFree left first, eraseAll_of_capsuleFree right second]
  | .capsule _ _ _, free => free.elim

/-- **On terms without capsules identity equality is content equality.** -/
theorem identityEq_eq_contentEq {s t : Tm Brand} (first : s.CapsuleFree) (second : t.CapsuleFree) :
    identityEq s t = contentEq s t := by
  simp [identityEq, contentEq, eraseAll_of_capsuleFree s first, eraseAll_of_capsuleFree t second]

/-- Bindings to terms without capsules. -/
def Env.CapsuleFree (σ : Env Brand) : Prop := ∀ i s, σ i = some s → s.CapsuleFree

theorem matchPat_identity_eq_content : ∀ (p : Pat Brand) {t : Tm Brand} {σ : Env Brand},
    t.CapsuleFree → σ.CapsuleFree →
      matchPat identityEq p t σ = matchPat contentEq p t σ ∧
        ∀ σ', matchPat contentEq p t σ = some σ' → σ'.CapsuleFree
  | .var i, t, σ, free, bound => by
      cases lookup : σ i with
      | none =>
          refine ⟨by simp [matchPat, lookup], ?_⟩
          intro σ' matched
          simp only [matchPat, lookup, Option.some.injEq] at matched
          subst matched
          intro j s found
          by_cases same : j = i
          · subst same
            simp at found
            exact found ▸ free
          · exact bound j s (by simpa [Function.update_of_ne same] using found)
      | some s =>
          have equal := identityEq_eq_contentEq (bound i s lookup) free
          refine ⟨by simp [matchPat, lookup, equal], ?_⟩
          intro σ' matched
          by_cases agree : contentEq s t = true
          · simp only [matchPat, lookup, agree, ite_true, Option.some.injEq] at matched
            exact matched ▸ bound
          · simp [matchPat, lookup, agree] at matched
  | .atom n, t, σ, _, bound => by
      cases t with
      | atom m =>
          by_cases same : n = m
          · refine ⟨by simp [matchPat], ?_⟩
            intro σ' matched
            simp only [matchPat, same, ite_true, Option.some.injEq] at matched
            exact matched ▸ bound
          · exact ⟨by simp [matchPat], fun σ' matched => by simp [matchPat, same] at matched⟩
      | pair _ _ => exact ⟨by simp [matchPat], fun σ' matched => by simp [matchPat] at matched⟩
      | capsule _ _ _ => exact ⟨by simp [matchPat], fun σ' matched => by simp [matchPat] at matched⟩
  | .pair p q, t, σ, free, bound => by
      cases t with
      | pair l r =>
          obtain ⟨first, firstFree⟩ := matchPat_identity_eq_content p free.1 bound
          refine ⟨?_, ?_⟩
          · simp only [matchPat, first]
            cases found : matchPat contentEq p l σ with
            | none => rfl
            | some σ' =>
                simp only [Option.bind_some]
                exact (matchPat_identity_eq_content q free.2 (firstFree σ' found)).1
          · intro σ'' matched
            simp only [matchPat] at matched
            cases found : matchPat contentEq p l σ with
            | none => simp [found] at matched
            | some σ' =>
                simp only [found, Option.bind_some] at matched
                exact (matchPat_identity_eq_content q free.2 (firstFree σ' found)).2 σ'' matched
      | atom _ => exact ⟨by simp [matchPat], fun σ' matched => by simp [matchPat] at matched⟩
      | capsule _ _ _ => exact free.elim
  | .capsule c p, t, σ, free, _ => by
      cases t with
      | capsule _ _ _ => exact free.elim
      | atom _ => exact ⟨by simp [matchPat], fun σ' matched => by simp [matchPat] at matched⟩
      | pair _ _ => exact ⟨by simp [matchPat], fun σ' matched => by simp [matchPat] at matched⟩

/-- **A program without capsules takes exactly the same steps under both
runtimes** on terms without capsules: the condition costs such code nothing. -/
theorem step_identity_iff_content {P : List (Rule Brand)} {t u : Tm Brand}
    (free : t.CapsuleFree) : Step identityEq P t u ↔ Step contentEq P t u := by
  have empty : Env.CapsuleFree (fun _ => none : Env Brand) := fun _ _ found => by
    simp at found
  constructor
  · rintro ⟨r, member, σ, matched, rfl⟩
    refine ⟨r, member, σ, ?_, rfl⟩
    rw [← (matchPat_identity_eq_content r.lhs free empty).1]
    exact matched
  · rintro ⟨r, member, σ, matched, rfl⟩
    refine ⟨r, member, σ, ?_, rfl⟩
    rw [(matchPat_identity_eq_content r.lhs free empty).1]
    exact matched

end Mettapedia.Languages.MeTTa.Seal.PatternRespect
