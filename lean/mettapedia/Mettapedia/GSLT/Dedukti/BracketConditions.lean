module

public import Mettapedia.GSLT.Dedukti.PatternConditions

/-!
# Bracketed positions in a rewrite pattern

A bracket introduces two questions. Does the expected type of a
pattern variable mention that same variable through a placeholder?
Does a proposed match meet the bracket at the assignment in force
at this position? The first is a syntactic restriction. Only the
second is a premise of type preservation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dedukti.BracketConditions

open Mettapedia.GSLT.LanguageDef LF
open LFTyping (Ctx subst lift)
open Commutativity (occurs)
open Mettapedia.Logic.Relation (Confluent IsNormalFormOf)

variable {θ ρ : Theory} {fixed : String → Prop} {Γ : Ctx}
  {i j : Nat} {s t a b u v : Term}

theorem shifted (t : Term) (i j : Nat) (after : j ≤ i) :
    occurs (i+1) (lift 1 j t) = occurs i t := by
  induction t generalizing i j with
  | var k =>
    rw [lift,occurs,occurs]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    split <;> omega
  | con | srt => rfl
  | pi _ _ left right | lam _ _ left right =>
    rw [lift,occurs,occurs,left _ _ after,right _ _ (Nat.succ_le_succ after)]
  | app _ _ left right => rw [lift,occurs,occurs,left _ _ after,right _ _ after]

/-- At or outside the replaced position, an occurrence either comes
from the value put into the placeholder or survives from the body. -/
theorem occurrence (s t : Term) (after : j ≤ i) :
    occurs i (subst j s t) = true ↔
      (occurs j t = true ∧ occurs i s = true) ∨ occurs (i+1) t = true := by
  induction t generalizing i j s with
  | var k =>
    rw [subst]
    split
    · next eq =>
      subst k
      simp [occurs,show j ≠ i+1 by omega]
    · next other =>
      split <;> simp only [occurs,beq_iff_eq] <;> omega
  | con | srt => simp [subst,occurs]
  | pi _ _ left right | lam _ _ left right =>
    simp only [subst,occurs,Bool.or_eq_true,left s after,
      right (lift 1 0 s) (Nat.succ_le_succ after), shifted s i 0 (Nat.zero_le _)]
    tauto
  | app _ _ left right =>
    simp only [subst,occurs,Bool.or_eq_true,left s after,right s after]
    tauto

theorem circular (place : occurs j t = true) (uses : occurs i s = true) (after : j ≤ i) :
    occurs i (subst j s t) = true :=
  (occurrence s t after).mpr (.inl ⟨place,uses⟩)

theorem fresh (original : occurs (i+1) t = false) (after : j ≤ i) :
    occurs i (subst j s t) = true ↔ occurs j t = true ∧ occurs i s = true := by
  rw [occurrence s t after,original]
  simp

/-- Syntactic circularity need not persist through conversion. -/
theorem erased (θ : Theory) :
    let discard := Term.lam (.con "A") (.con "c")
    let body := subst 0 (.var 0) (.app discard (.var 0))
    occurs 0 body = true ∧ occurs 0 (.con "c") = false ∧ Conv θ body (.con "c") := by
  exact ⟨rfl,rfl,Conv.beta _ _ _⟩

structure Match where
  left : Term
  right : Term
  checks : List (Term × Term)

def Match.permits (θ : Theory) (r : Match) :=
  ∀ c ∈ r.checks, Conv θ c.1 c.2

def Match.before (r : Match) (actual expected : Term) : Match :=
  { r with checks := (actual,expected) :: r.checks }

theorem Match.before_iff (r : Match) :
    (r.before a b).permits θ ↔ Conv θ a b ∧ r.permits θ := by
  simp [before,permits]

/-- Supply variables in outermost-first order. The expected term in
each test sees exactly the earlier assignments. -/
def collect : RuleForm → (Nat → Term) → List Term → Option Match
  | .arrow p q, σ, [] => some ⟨inst σ p,inst σ q,[]⟩
  | .variable R, σ, a :: xs => collect R (consAssignment a σ) xs
  | .guarded t R, σ, a :: xs =>
    (collect R (consAssignment a σ) xs).map fun rest => rest.before a (inst σ t)
  | _,_,_ => none


def width : RuleForm → Nat
  | .arrow _ _ => 0
  | .variable R | .guarded _ R => width R + 1

def checks : RuleForm → Nat
  | .arrow _ _ => 0
  | .variable R => checks R
  | .guarded _ R => checks R + 1

variable {R : RuleForm} {σ : Nat → Term} {xs : List Term} {r : Match}

theorem complete (R : RuleForm) (σ : Nat → Term) (xs : List Term) :
    (collect R σ xs).isSome = true ↔ xs.length = width R := by
  induction R generalizing xs σ with
  | arrow => cases xs <;> simp [collect,width]
  | «variable» R ih | guarded t R ih =>
    cases xs <;> simp [collect,width,ih]

theorem count (given : collect R σ xs = some r) : r.checks.length = checks R := by
  induction R generalizing σ xs r with
  | arrow =>
    cases xs <;> simp [collect] at given
    subst r
    rfl
  | «variable» R ih =>
    cases xs with
    | nil => cases given
    | cons _ _ => exact ih given
  | guarded t R ih =>
    cases xs with
    | nil => cases given
    | cons _ _ =>
      rw [collect,Option.map_eq_some_iff] at given
      obtain ⟨rest,eq,rfl⟩ := given
      exact congrArg Nat.succ (ih eq)

variable (laws : RuleTypingLaws ρ θ fixed)

def Common (Γ : Ctx) (r : Match) :=
  ∀ T, laws.Entries Γ → laws.Ty Γ r.left T →
    ∃ B, laws.Ty Γ r.left B ∧ laws.Ty Γ r.right B

theorem common (keeps : R.Keeps laws Γ σ) (given : collect R σ xs = some r)
    (passes : r.permits θ) : Common laws Γ r := by
  induction R generalizing σ xs r with
  | arrow =>
    cases xs <;> simp [collect] at given
    subst r
    exact keeps
  | «variable» R ih =>
    cases xs with
    | nil => cases given
    | cons a xs => exact ih (keeps a) given passes
  | guarded t R ih =>
    cases xs with
    | nil => cases given
    | cons a xs =>
      rw [collect,Option.map_eq_some_iff] at given
      obtain ⟨rest,found,rfl⟩ := given
      have guard := rest.before_iff.mp passes
      exact ih (r := rest) (keeps a guard.1) found guard.2

/-- An independent characterization by finite matched applications.
Every earlier bracket is tested in the context in which it was bound. -/
theorem keeps_iff (R : RuleForm) (Γ : Ctx) (σ : Nat → Term) :
    R.Keeps laws Γ σ ↔
      ∀ xs r, collect R σ xs = some r → r.permits θ → Common laws Γ r := by
  refine ⟨fun ok _ _ => common laws ok, ?_⟩
  induction R generalizing σ with
  | arrow p q =>
    intro h
    exact h [] _ rfl (by simp [Match.permits])
  | «variable» R ih =>
    intro h a
    exact ih _ (fun ys r => h (a :: ys) r)
  | guarded t R ih =>
    intro h a guard
    apply ih
    intro ys r collected passed
    exact h (a :: ys) (r.before a (inst σ t)) (by rw [collect,collected]; rfl) (r.before_iff.mpr ⟨guard,passed⟩)

/-- Different normal forms rule out a match under confluence.
The mere absence of a proposed computation has no such force. -/
theorem denied (stable : Confluent (Step θ)) (member : (a,b) ∈ r.checks)
    (left : IsNormalFormOf (Step θ) a u) (right : IsNormalFormOf (Step θ) b v)
    (different : u ≠ v) : ¬ r.permits θ := by
  intro valid
  have other := PatternConflict.transport stable (valid _ member) left
  exact different (normal_form_unique stable other.1 other.2 right.1 right.2)

/-- Guards are compared by conversion. Testing the values by
syntactic equality would already lose a single beta step. -/
theorem computation (θ : Theory) (A c : Term) :
    let same := Term.app (.lam A (.var 0)) c
    let r := Match.mk c c [(same,c)]
    r.permits θ := by
  intro same r
  simp only [Match.permits,r,List.mem_singleton,forall_eq]
  exact Conv.beta _ _ _

theorem later : collect (.variable (.guarded (.var 0) (.arrow (.var 1) (.var 0))))
    Term.var [a,b] = some ⟨a,b,[(b,a)]⟩ := by
  simp [collect,Match.before,consAssignment]

end Mettapedia.GSLT.Dedukti.BracketConditions
