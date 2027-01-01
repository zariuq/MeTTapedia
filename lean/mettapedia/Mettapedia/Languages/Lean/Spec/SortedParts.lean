module

public import Mettapedia.Languages.Lean.Spec.SortedRows

/-!
# Comparing text by its immediate children

A child offers the representative of its own code and the ranks of
its surrounding variables in the parent. Inside a binder the new
variable has rank zero. A parent uses this information without reading
the child's descendants again.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Closures.Sorted

open NatWeakHead OpenTerms

variable {e f : Expr} {ρ : Nat → Nat}

theorem restrict (inc : Increasing (ascending e) ρ)
    (part : ∀ i, f.hasLooseBVar i = true → e.hasLooseBVar i = true) :
    Increasing (ascending f) ρ := by
  simp only [Increasing,ascending_iff] at inc ⊢
  exact fun i hi j hj => inc i (part i hi) j (part j hj)

theorem restrictBinder (inc : Increasing (ascending e) ρ)
    (part : ∀ i, f.hasLooseBVar (i+1) = true → e.hasLooseBVar i = true) :
    Increasing (ascending f) (up ρ) := by
  simp only [Increasing,ascending_iff] at inc ⊢
  intro i hi j hj lt
  cases i with
  | zero =>
    cases j with
    | zero => contradiction
    | succ j => exact Nat.zero_lt_succ _
  | succ i =>
    cases j with
    | zero => contradiction
    | succ j =>
      exact Nat.succ_lt_succ (inc i (part i hi) j (part j hj) (Nat.lt_of_succ_lt_succ lt))

/-- The immediate constructor with each child in its own coordinates. -/
inductive Parts where
  | var (rank : Nat)
  | sort (l : Lean4Lean.VLevel)
  | const (name : _root_.Lean.Name) (levels : List Lean4Lean.VLevel)
  | lit (value : _root_.Lean.Literal)
  | app (fn arg : Closure Nat)
  | lam (dom body : Closure Nat)
  | pi (dom body : Closure Nat)
  | letE (dom value body : Closure Nat)
  | proj (name : _root_.Lean.Name) (field : Nat) (target : Closure Nat)

def parts (ρ : Nat → Nat) : Expr → Parts
  | .bvar i => .var (ρ i)
  | .sort l => .sort l
  | .const c ls => .const c ls
  | .lit v => .lit v
  | .app a b => .app (pack a ρ) (pack b ρ)
  | .lam a b => .lam (pack a ρ) (pack b (up ρ))
  | .forallE a b => .pi (pack a ρ) (pack b (up ρ))
  | .letE a v b => .letE (pack a ρ) (pack v ρ) (pack b (up ρ))
  | .proj c i s => .proj c i (pack s ρ)

def Parts.read : Parts → Expr
  | .var i => .bvar i
  | .sort l => .sort l
  | .const c ls => .const c ls
  | .lit v => .lit v
  | .app a b => .app (a.read Expr.bvar) (b.read Expr.bvar)
  | .lam a b => .lam (a.read Expr.bvar) (b.read Expr.bvar)
  | .pi a b => .forallE (a.read Expr.bvar) (b.read Expr.bvar)
  | .letE a v b => .letE (a.read Expr.bvar) (v.read Expr.bvar) (b.read Expr.bvar)
  | .proj c i s => .proj c i (s.read Expr.bvar)

theorem peel (ρ : Nat → Nat) (e : Expr) : (parts ρ e).read = ren ρ e := by
  cases e <;> simp only [parts,Parts.read,ranks_read,OpenTerms.lam,OpenTerms.pi,OpenTerms.letE] <;> rfl

theorem same_part (inc : Increasing (ascending e) ρ) :
    parts ρ e = parts id (ren ρ e) := by
  have upId : up id = id := by funext i; cases i <;> rfl
  cases e with
  | bvar | const | sort | lit => rfl
  | proj name i target =>
    rw [OpenTerms.proj,parts,parts,literal (restrict inc (f := target) (fun _ h => h))]
  | app a b =>
    rw [OpenTerms.app,parts,parts,literal (restrict inc (f := a) ?_),
      literal (restrict inc (f := b) ?_)] <;> simp [Expr.hasLooseBVar] <;> grind
  | lam a b | forallE a b =>
    simp only [OpenTerms.lam,OpenTerms.pi,parts,upId]
    rw [literal (restrict inc (f := a) ?_),literal (restrictBinder inc (f := b) ?_)]
      <;> simp [Expr.hasLooseBVar] <;> grind
  | letE a v b =>
    rw [OpenTerms.letE,parts,parts,upId,literal (restrict inc (f := a) ?_),
      literal (restrict inc (f := v) ?_),literal (restrictBinder inc (f := b) ?_)]
      <;> simp [Expr.hasLooseBVar] <;> grind

def key (e : Expr) := parts (position (ascending e)) e

theorem canonical (e : Expr) : key e = parts id (code e) := same_part (ranks (ordered e))

theorem exact_key : key e = key f ↔ code e = code f := by
  constructor
  · intro h
    simpa only [key,peel,code] using congrArg Parts.read h
  · intro h
    rw [canonical,canonical,h]

theorem exact_class :
    key e = key f ↔ ∃ ρ, Increasing (ascending e) ρ ∧ ren ρ e = f :=
  exact_key.trans orbit

theorem scopes :
    let a := Expr.letE (.bvar 5) (.bvar 2) (.app (.bvar 0) (.bvar 6))
    key a = .letE ⟨.bvar 0,[1]⟩ ⟨.bvar 0,[0]⟩ ⟨.app (.bvar 0) (.bvar 1),[0,2]⟩ := by
  rfl

theorem changed_child :
    let a := Expr.app (.bvar 2) (.bvar 4)
    let b := Expr.app (.bvar 4) (.bvar 2)
    code (.bvar 2) = code (.bvar 4) ∧ key a ≠ key b := by
  exact ⟨rfl,fun equal => (show code (.app (.bvar 2) (.bvar 4)) ≠
    code (.app (.bvar 4) (.bvar 2)) by decide +kernel) (exact_key.mp equal)⟩

end Mettapedia.Languages.Lean.Spec.Closures.Sorted
