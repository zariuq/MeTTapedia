module

public import Mettapedia.Languages.Lean.Spec.TelescopeBeta

/-!
# Let elimination with explicit assumptions

Expansion computes two things. The expression uses each let by value.
A separate list records every annotation to check, including the ones
that disappear from the expression. Environments distinguish keeping a
binder in the target context from substituting a value for it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Zeta


abbrev Values := Nat → Expr

def extend (x : Expr) (ρ : Values) : Values
  | 0 => x
  | i + 1 => ρ i

def beneath (ρ : Values) : Values :=
  extend (.bvar 0) fun i => (ρ i).liftN 1

theorem beneath_id : beneath Expr.bvar = Expr.bvar := by
  funext i
  cases i with
  | zero => rfl
  | succ i => simp [beneath,extend,Expr.liftN_bvar]

def expand (ρ : Values) : Expr → Expr
  | .bvar i => ρ i
  | .sort u => .sort u
  | .const c ls => .const c ls
  | .lit l => .lit l
  | .app f x => .app (expand ρ f) (expand ρ x)
  | .lam A b => .lam (expand ρ A) (expand (beneath ρ) b)
  | .forallE A b => .forallE (expand ρ A) (expand (beneath ρ) b)
  | .letE _ v b => expand (extend (expand ρ v) ρ) b
  | .proj c i x => .proj c i (expand ρ x)

structure Request where
  context : List Expr
  value : Expr
  type : Expr

def requests (ρ : Values) (Γ : List Expr) : Expr → List Request
  | .app f x => requests ρ Γ f ++ requests ρ Γ x
  | .lam A b | .forallE A b =>
    requests ρ Γ A ++ requests (beneath ρ) (expand ρ A :: Γ) b
  | .letE A v b =>
    requests ρ Γ A ++ requests ρ Γ v ++ [⟨Γ,expand ρ v,expand ρ A⟩] ++
      requests (extend (expand ρ v) ρ) Γ b
  | .proj _ _ x => requests ρ Γ x
  | _ => []

abbrev Test := List Expr → Expr → Expr → Prop

def Meets (P : Test) (ρ : Values) (Γ : List Expr) (e : Expr) :=
  ∀ r ∈ requests ρ Γ e, P r.context r.value r.type

abbrev normal (e : Expr) := expand Expr.bvar e

def clear : Expr → Bool
  | .letE _ _ _ => false
  | .app f x => clear f && clear x
  | .lam A b | .forallE A b => clear A && clear b
  | .proj _ _ x => clear x
  | _ => true

variable {ρ τ : Values} {Γ : List Expr} {P Q : Test} {e x f A v b : Expr}

theorem Meets.monotone (h : Meets P ρ Γ e)
    (strengthen : ∀ {Γ v T}, P Γ v T → Q Γ v T) : Meets Q ρ Γ e :=
  fun _ occurs => strengthen (h _ occurs)

theorem application : Meets P ρ Γ (.app f x) ↔ Meets P ρ Γ f ∧ Meets P ρ Γ x := by
  simp only [Meets,requests,List.forall_mem_append]

theorem abstraction : Meets P ρ Γ (.lam A b) ↔
    Meets P ρ Γ A ∧ Meets P (beneath ρ) (expand ρ A :: Γ) b := by
  simp only [Meets,requests,List.forall_mem_append]

theorem product : Meets P ρ Γ (.forallE A b) ↔
    Meets P ρ Γ A ∧ Meets P (beneath ρ) (expand ρ A :: Γ) b := by
  simp only [Meets,requests,List.forall_mem_append]

theorem binding : Meets P ρ Γ (.letE A v b) ↔
    Meets P ρ Γ A ∧ Meets P ρ Γ v ∧ P Γ (expand ρ v) (expand ρ A) ∧
      Meets P (extend (expand ρ v) ρ) Γ b := by
  simp only [Meets,requests,List.forall_mem_append,List.forall_mem_singleton,and_assoc]

theorem clear_lift (e : Expr) (n k : Nat) : clear (e.liftN n k) = clear e := by
  induction e generalizing k <;> simp [Expr.liftN,clear, *]

theorem expanded (inputs : ∀ i, clear (ρ i) = true) (e : Expr) :
    clear (expand ρ e) = true := by
  induction e generalizing ρ with
  | bvar => apply inputs
  | app _ _ l r => simp [expand,clear,l inputs,r inputs]
  | lam _ _ l r | forallE _ _ l r =>
    have next : ∀ i, clear (beneath ρ i) = true := by
      intro i
      cases i with
      | zero => rfl
      | succ i => exact (clear_lift _ _ _).trans (inputs i)
    simp [expand,clear,l inputs,r next]
  | letE _ v _ _ val body =>
    rw [expand]
    apply body
    intro i
    cases i with
    | zero => exact val inputs
    | succ i => exact inputs i
  | proj _ _ _ ih => exact ih inputs
  | sort | lit | const => rfl

theorem clear_normal (e : Expr) : clear (normal e) = true :=
  expanded (ρ := Expr.bvar) (fun _ => rfl) e

theorem fixed (ok : clear e = true) : expand Expr.bvar e = e := by
  induction e with
  | app _ _ l r => rw [expand,l (Bool.and_eq_true_iff.mp ok).1,r (Bool.and_eq_true_iff.mp ok).2]
  | lam _ _ l r | forallE _ _ l r =>
    rw [expand,beneath_id,l (Bool.and_eq_true_iff.mp ok).1,r (Bool.and_eq_true_iff.mp ok).2]
  | letE => cases ok
  | proj _ _ _ ih => rw [expand,ih ok]
  | _ => rfl

theorem clear_requests (ok : clear e = true) (ρ : Values) (Γ : List Expr) :
    requests ρ Γ e = [] := by
  induction e generalizing ρ Γ with
  | lam _ _ l r | forallE _ _ l r | app _ _ l r =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp ok
    simp [requests,l hl,r hr]
  | letE => cases ok
  | proj _ _ _ ih => exact ih ok _ _
  | _ => rfl

theorem unused (A v b : Expr) (free : clear A = true) (val : clear v = true)
    (body : clear b = true) :
    requests Expr.bvar [] (.letE A v b) = [⟨[],v,A⟩] := by
  simp only [requests,clear_requests free,clear_requests val,clear_requests body,
    List.nil_append,List.append_nil]
  rw [fixed val,fixed free]

end Mettapedia.Languages.Lean.Spec.Zeta

