module

public import Mettapedia.Languages.Lean.Spec.Zeta.Weakening

/-!
# Expansion after simultaneous substitution

The values supplied to simultaneous substitution have already been
expanded. Under this condition the lookup operation commutes with
expansion and preserves the exact list of annotation checks, even
when a substituted variable has several occurrences.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Zeta


variable {ρ τ : Values} {Γ Δ : List Expr} {P Q : Test} {e x f A v b : Expr}
  {n k m j : Nat}

variable {args : List Expr}

/-- Raising the old syntax past a binder also raises its interpretation. -/
theorem moveUnder (ρ : Values) (e : Expr) :
    expand (beneath ρ) (e.liftN 1) = (expand ρ e).liftN 1 := by
  apply Square.expand
  intro i
  simp [skip,beneath,extend]

theorem moveInto (ρ : Values) (v e : Expr) :
    expand (extend v ρ) (e.liftN 1) = expand ρ e := by
  have sq : Square ρ (extend v ρ) 1 0 0 0 := by
    intro i
    simp [skip,extend,Expr.liftN_zero]
  rw [sq.expand,Expr.liftN_zero]

theorem past (args : List Expr) (m j i : Nat) :
    (Expr.bvar (i+1)).substAll args m (j+1) =
      ((Expr.bvar i).substAll args m j).liftN 1 := by
  rw [Expr.substAll_bvar,Expr.substAll_bvar]
  by_cases lt : i < j
  · rw [ite_eq_left (by omega),ite_eq_left lt,Expr.liftN_bvar]
    simp
  rw [ite_eq_right (by omega),ite_eq_right lt, Nat.add_sub_add_right]
  cases found : args[i-j]? with
  | none =>
    have short := List.getElem?_eq_none_iff.mp found
    simp only [Option.map_none,Option.getD_none,Expr.liftN_bvar]
    rw [ite_eq_right (by omega)]
    congr 1
    omega
  | some v =>
    simp only [Option.map_some,Option.getD_some]
    rw [Expr.liftN_liftN_merge _ j 1 0 0 (Nat.zero_le _) (Nat.zero_le _)]

structure Composition (ρ τ : Values) (args : List Expr) (m j : Nat) : Prop where
  clean : ∀ i, clear ((Expr.bvar i).substAll args m j) = true
  read : ∀ i, expand τ ((Expr.bvar i).substAll args m j) = ρ i

theorem Composition.again (sq : Composition ρ τ args m j) (i : Nat) :
    clear ((Expr.bvar i).substAll args m (j+1)) = true := by
  cases i with
  | zero => rw [Expr.substAll_bvar,ite_eq_left (by omega)]; rfl
  | succ i => rw [past,clear_lift,sq.clean]

theorem Composition.binder (sq : Composition ρ τ args m j) :
    Composition (beneath ρ) (beneath τ) args m (j+1) := by
  refine ⟨sq.again,?_⟩
  intro i
  cases i with
  | zero => rw [Expr.substAll_bvar,ite_eq_left (by omega)]; rfl
  | succ i => rw [past,moveUnder,sq.read]; rfl

theorem Composition.binding (sq : Composition ρ τ args m j) (v : Expr) :
    Composition (extend v ρ) (extend v τ) args m (j+1) := by
  refine ⟨sq.again,?_⟩
  intro i
  cases i with
  | zero => rw [Expr.substAll_bvar,ite_eq_left (by omega)]; rfl
  | succ i => rw [past,moveInto,sq.read]; rfl

theorem Composition.apply (sq : Composition ρ τ args m j) (e : Expr) (Γ : List Expr) :
    expand τ (e.substAll args m j) = expand ρ e ∧
    requests τ Γ (e.substAll args m j) = requests ρ Γ e := by
  induction e generalizing ρ τ j Γ with
  | bvar i => exact ⟨sq.read i,clear_requests (sq.clean i) _ _⟩
  | app _ _ l r =>
    obtain ⟨le,lc⟩ := l sq Γ
    obtain ⟨re,rc⟩ := r sq Γ
    simp only [Expr.substAll,expand,requests,le,lc,re,rc,and_self]
  | lam A _ l r | forallE A _ l r =>
    obtain ⟨le,lc⟩ := l sq Γ
    obtain ⟨re,rc⟩ := r sq.binder (expand ρ A :: Γ)
    simp only [Expr.substAll,expand,requests,le,lc,re,rc,and_self]
  | letE _ v _ ty val body =>
    obtain ⟨te,tc⟩ := ty sq Γ
    obtain ⟨ve,vc⟩ := val sq Γ
    obtain ⟨be,bc⟩ := body (sq.binding (expand ρ v)) Γ
    simp only [Expr.substAll,expand,requests,te,tc,ve,vc,be,bc,and_self]
  | proj _ _ _ ih =>
    obtain ⟨eqv,eqc⟩ := ih sq Γ
    simp only [Expr.substAll,expand,requests,eqv,eqc,and_self]
  | sort | lit | const => exact ⟨rfl,rfl⟩

def assign : List Expr → Values
  | [] => Expr.bvar
  | x :: xs => extend x (assign xs)

theorem assign_eq (args : List Expr) (i : Nat) :
    (Expr.bvar i).substAll args 0 0 = assign args i := by
  induction args generalizing i with
  | nil => rw [Expr.substAll_nil,Expr.liftN_zero]; rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      change _ = assign xs i
      rw [← ih,Expr.substAll_bvar,Expr.substAll_bvar]
      simp

theorem assign_clear (ok : ∀ x ∈ args, clear x = true) (i : Nat) : clear (assign args i) = true := by
  induction args generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => exact ok x List.mem_cons_self
    | succ i => exact ih (fun x mem => ok x (.tail _ mem)) i

theorem Composition.assignments (ok : ∀ x ∈ args, clear x = true) :
    Composition (assign args) Expr.bvar args 0 0 :=
  ⟨fun i => (congrArg clear (assign_eq args i)).trans (assign_clear ok i),
    fun i => by rw [assign_eq,fixed (assign_clear ok i)]⟩

theorem fill (ok : ∀ x ∈ args, clear x = true) (e : Expr) (Γ : List Expr) :
    normal (e.substAll args 0) = expand (assign args) e ∧
    requests Expr.bvar Γ (e.substAll args 0) = requests (assign args) Γ e :=
  (Composition.assignments ok).apply _ _

end Mettapedia.Languages.Lean.Spec.Zeta

