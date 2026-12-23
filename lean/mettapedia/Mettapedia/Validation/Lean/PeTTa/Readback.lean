module

public import Mettapedia.Validation.Lean.PeTTa.Scopes
public import Mettapedia.Validation.Lean.PeTTa.OpenTraverse

/-!
# Reading graph terms in a mathematical telescope

Bound variables use relative indices. Free locals are shared between
scopes and carry absolute levels plus a reference to their type. To
interpret one, the corresponding entry of the ordered scope must name
the same local node. Passing a binder shifts the mathematical reading
of such a local without changing the stored term.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.PeTTa

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Program)
open Serial (form Returns Applies Definition)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)

open Serial (Gives Invokes Computes Finishes FunctionAt)
open SpaceSemantics (Cases matchValue matchBinding)
open Serial (casesOn singletonPattern)

namespace Terms

open Mettapedia.Languages.Lean.Spec (Expr)
open Lean4Lean (VLevel)

/-- Read a syntax tree under `d` ordinary binders followed by the
locals of the proof line, nearest first. -/
inductive Meaning (h : Heap) (Γ : Scope.Context) : Nat → Tree → Expr → Prop
  | bound {d i} : i < d → Meaning h Γ d (.leaf (.bound i)) (.bvar i)
  | free {d i n j a} : Γ[i]? = some ⟨n,j⟩ → Read h.nodes j (.leaf (.localAt n a)) →
      Meaning h Γ d (.leaf (.localAt n a)) (.bvar (d+i))
  | sort {d l} : Meaning h Γ d (.leaf (.sort (Universe.term l))) (.sort l)
  | const {d i c ls} : Intern.Path h.pairs (Intern.parts c) (number i) →
      Meaning h Γ d (.leaf (.const i (ls.map Universe.term))) (.const c ls)
  | nat {d n} : Meaning h Γ d (.leaf (.nat n)) (.lit (.natVal n))
  | str {d} {str : String} : Meaning h Γ d (.leaf (.str (str.toList.map Char.toNat)))
      (.lit (.strVal str))
  | app {d x y f a} : Meaning h Γ d x f → Meaning h Γ d y a →
      Meaning h Γ d (.fork .app x y) (.app f a)
  | lam {d x y a b} : Meaning h Γ d x a → Meaning h Γ (d+1) y b →
      Meaning h Γ d (.fork .lam x y) (.lam a b)
  | pi {d x y a b} : Meaning h Γ d x a → Meaning h Γ (d+1) y b →
      Meaning h Γ d (.fork .pi x y) (.forallE a b)
  | letE {d x y z a v b} : Meaning h Γ d x a → Meaning h Γ d y v →
      Meaning h Γ (d+1) z b →
      Meaning h Γ d (.fork .letE (.fork .typed x y) z) (.letE a v b)
  | proj {d n c i x a} : Intern.Path h.pairs (Intern.parts c) (number n) →
      Meaning h Γ d x a →
      Meaning h Γ d (.fork .app (.leaf (.proj n i)) x) (.proj c i a)

variable {h j : Heap} {Γ : Scope.Context} {d : Nat} {x : Tree} {e : Expr}
  {p : Program} {s t : State} {law : ImageLaw}

theorem Meaning.more (m : Meaning h Γ d x e) (pairs : Intern.Grows h.pairs j.pairs)
    (nodes : List.IsPrefix h.nodes j.nodes) : Meaning j Γ d x e := by
  induction m with
  | bound lt => exact .bound lt
  | free here ref => exact .free here (ref.more nodes)
  | sort => exact .sort
  | const known => exact .const (known.more pairs)
  | nat => exact .nat
  | str => exact .str
  | app _ _ f a => exact .app f a
  | lam _ _ a b => exact .lam a b
  | pi _ _ a b => exact .pi a b
  | letE _ _ _ a v b => exact .letE a v b
  | proj known _ a => exact .proj (known.more pairs) a

theorem Meaning.stays (m : Meaning h Γ d x e) (grow : Growth p law s h t j) :
    Meaning j Γ d x e := m.more grow.pairs grow.nodes

theorem Meaning.scoped (m : Meaning h Γ d x e) :
    x.extent ≤ d ∧ e.ClosedN (d + Γ.length) := by
  induction m with
  | bound lt => exact ⟨lt,lt_of_lt_of_le lt (Nat.le_add_right _ _)⟩
  | free here _ => exact ⟨Nat.zero_le _,Nat.add_lt_add_left (List.getElem?_eq_some_iff.mp here).choose _⟩
  | sort | const | nat | str => exact ⟨Nat.zero_le _,trivial⟩
  | app _ _ a b | lam _ _ a b | pi _ _ a b =>
    simp only [Tree.extent,Branch.under,Expr.ClosedN,max_le_iff,Nat.sub_le_iff_le_add]
    grind [Nat.add_comm]
  | letE _ _ _ a v b =>
    simp only [Tree.extent,Branch.under,Expr.ClosedN,max_le_iff,Nat.sub_le_iff_le_add]
    grind [Nat.add_comm]
  | proj _ _ a =>
    exact ⟨max_le (Nat.zero_le _) (by simpa [Branch.under] using a.1),a.2⟩

theorem Meaning.lift (m : Meaning h Γ d x e) (n : Nat) :
    Meaning h Γ (d+n) x (e.liftN n d) := by
  induction m with
  | bound lt =>
    rw [Expr.liftN_bvar_lt lt]
    exact .bound (lt_of_lt_of_le lt (Nat.le_add_right _ _))
  | @free d i level id a here ref =>
    rw [Expr.liftN_bvar,ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)),
      show d+i+n = d+n+i by omega]
    exact .free here ref
  | sort => exact .sort
  | const known => exact .const known
  | nat => exact .nat
  | str => exact .str
  | app _ _ f a => exact .app f a
  | lam _ _ a b =>
    rw [Nat.add_right_comm] at b
    exact .lam a b
  | pi _ _ a b =>
    rw [Nat.add_right_comm] at b
    exact .pi a b
  | letE _ _ _ a v b =>
    rw [Nat.add_right_comm] at b
    exact .letE a v b
  | proj known _ a => exact .proj known a

end Terms

end Mettapedia.Validation.Lean.PeTTa
