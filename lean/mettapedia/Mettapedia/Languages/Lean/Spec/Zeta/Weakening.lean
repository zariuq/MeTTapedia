module

public import Mettapedia.Languages.Lean.Spec.Zeta.Environment

/-!
# Weakening before and after let elimination

An insertion may move by different depths in the source and target.
Crossing a lambda changes both depths. Crossing a let changes just the
source depth. The associated obligations move by the target insertion.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Zeta


variable {ρ τ : Values} {Γ Δ : List Expr} {P Q : Test} {e x f A v b : Expr}
  {n k m j : Nat}


def skip (n k i : Nat) := if i < k then i else i + n

theorem skip_succ (n k i : Nat) : skip n (k+1) (i+1) = skip n k i + 1 := by
  unfold skip
  split <;> split <;> omega

/-- A commuting square for variable lookup. -/
def Square (ρ τ : Values) (n k m j : Nat) :=
  ∀ i, τ (skip n k i) = (ρ i).liftN m j

theorem Square.identity (n k : Nat) : Square Expr.bvar Expr.bvar n k n k :=
  fun i => (Expr.liftN_bvar n i k).symm

theorem Square.beneath (sq : Square ρ τ n k m j) :
    Square (beneath ρ) (beneath τ) n (k+1) m (j+1) := by
  intro i
  cases i with
  | zero =>
    change Zeta.beneath τ (skip n (k+1) 0) = (Expr.bvar 0).liftN m (j+1)
    rw [Expr.liftN_bvar_lt (by omega)]
    simp [skip,Zeta.beneath,extend]
  | succ i =>
    rw [skip_succ]
    change (τ (skip n k i)).liftN 1 = ((ρ i).liftN 1).liftN m (j+1)
    rw [sq i,Expr.liftN_liftN_comm _ 1 m 0 j (Nat.zero_le _)]

theorem Square.extend (sq : Square ρ τ n k m j) (v : Expr) :
    Square (extend v ρ) (extend (v.liftN m j) τ) n (k+1) m j := by
  intro i
  cases i with
  | zero => simp [skip,Zeta.extend]
  | succ i =>
    rw [skip_succ]
    exact sq i

theorem Square.expand (sq : Square ρ τ n k m j) (e : Expr) :
    expand τ (e.liftN n k) = (expand ρ e).liftN m j := by
  induction e generalizing ρ τ k j with
  | bvar i => rw [Expr.liftN_bvar]; exact sq i
  | app _ _ l r => rw [Expr.liftN,Zeta.expand,l sq,r sq,Zeta.expand,Expr.liftN]
  | lam _ _ l r | forallE _ _ l r =>
    rw [Expr.liftN,Zeta.expand,l sq,r sq.beneath,Zeta.expand,Expr.liftN]
  | letE _ v _ _ val body =>
    rw [Expr.liftN,Zeta.expand,val sq,body (sq.extend _),Zeta.expand]
  | proj _ _ _ ih => rw [Expr.liftN,Zeta.expand,ih sq,Zeta.expand,Expr.liftN]
  | sort | lit | const => rfl

theorem normal_lift (e : Expr) (n k : Nat) :
    normal (e.liftN n k) = (normal e).liftN n k :=
  (Square.identity n k).expand e

def Stable (P Q : Test) :=
  ∀ {Γ Δ : List Expr} {m j : Nat} {v T : Expr},
    LiftCtx m j (Γ.map LocalDecl.cdecl) (Δ.map LocalDecl.cdecl) →
    P Γ v T → Q Δ (v.liftN m j) (T.liftN m j)

theorem Meets.weaken (older : Meets P ρ Γ e) (sq : Square ρ τ n k m j)
    (lift : LiftCtx m j (Γ.map LocalDecl.cdecl) (Δ.map LocalDecl.cdecl))
    (stable : Stable P Q) : Meets Q τ Δ (e.liftN n k) := by
  induction e generalizing ρ τ Γ Δ k j with
  | bvar | sort | const | lit => simp [Meets,Expr.liftN,requests]
  | app _ _ l r =>
    rw [Expr.liftN,application]
    exact ⟨l (application.mp older).1 sq lift,r (application.mp older).2 sq lift⟩
  | lam A b l r | forallE A b l r =>
    simp only [Expr.liftN,abstraction,product] at older ⊢
    rw [sq.expand]
    exact ⟨l older.1 sq lift,r older.2 sq.beneath (LiftCtx.succ (d := .cdecl _) lift)⟩
  | letE _ _ _ l val body =>
    obtain ⟨ty,present,checked,tail⟩ := binding.mp older
    rw [Expr.liftN,binding,sq.expand,sq.expand]
    exact ⟨l ty sq lift,val present sq lift,stable lift checked,
      body tail (sq.extend _) lift⟩
  | proj _ _ _ ih =>
    rw [Expr.liftN]
    exact ih older sq lift

theorem Meets.insert (prior : Meets P Expr.bvar Γ e)
    (lift : LiftCtx n k (Γ.map LocalDecl.cdecl) (Δ.map LocalDecl.cdecl))
    (stable : Stable P P) : Meets P Expr.bvar Δ (e.liftN n k) :=
  prior.weaken (Square.identity n k) lift stable

end Mettapedia.Languages.Lean.Spec.Zeta

