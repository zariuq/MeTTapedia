module

public import Mettapedia.Languages.Lean.Spec.Metatheory
public import Mettapedia.Validation.Lean.PeTTa.ReadbackUnique

/-!
# Inserting missing locals between the dependencies of a line

A line can refer to levels 7 and 2, while another line refers to 9, 7
and 4. Inserting a local can therefore change an arbitrary suffix of
the relative indices. The stored nodes remain unchanged. The theorem
relates one insertion to the mathematical lift under any number of
ordinary binders.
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

open Mettapedia.Languages.Lean.Spec
open Scope (Free Context Ordered)


inductive Insert : Nat → Context → Context → Prop
  | here {Γ x} : Insert 0 Γ (x :: Γ)
  | there {k Γ Δ x} : Insert k Γ Δ → Insert (k+1) (x :: Γ) (x :: Δ)

variable {h j : Heap} {Γ Δ : Context} {k d : Nat} {x : Tree} {e : Expr} {id : Atom}
  {p : Program} {s t : State} {law : ImageLaw}

theorem Insert.position (inc : Insert k Γ Δ) {i : Nat} {v : Free} (pos : Γ[i]? = some v) :
    Δ[if i < k then i else i+1]? = some v := by
  induction inc generalizing i with
  | here => simpa using pos
  | @there k Γ Δ x _ ih =>
    cases i with
    | zero => simpa using pos
    | succ i =>
      change Γ[i]? = _ at pos
      have index := ih pos
      by_cases small : i < k
      · rw [ite_eq_left small] at index
        rw [ite_eq_left (Nat.succ_lt_succ small)]
        exact index
      · rw [ite_eq_right small] at index
        rw [ite_eq_right (by omega : ¬ i+1 < k+1)]
        exact index

theorem Meaning.insert (m : Meaning h Γ d x e) (inc : Insert k Γ Δ) :
    Meaning h Δ d x (e.liftN 1 (d+k)) := by
  induction m with
  | bound lt =>
    rw [Expr.liftN_bvar_lt (lt_of_lt_of_le lt (Nat.le_add_right _ _))]
    exact .bound lt
  | @free d i level v ty atI seen =>
    have here := inc.position atI
    rw [Expr.liftN_bvar]
    by_cases small : i < k
    · rw [ite_eq_left small] at here
      rw [ite_eq_left (Nat.add_lt_add_left small d)]
      exact .free here seen
    · rw [ite_eq_right small] at here
      rw [ite_eq_right (by omega : ¬ d+i < d+k),Nat.add_assoc]
      exact .free here seen
  | sort => exact .sort
  | const known => exact .const known
  | nat => exact .nat
  | str => exact .str
  | app _ _ f a => exact .app f a
  | lam _ _ a b => rw [Nat.add_right_comm] at b; exact .lam a b
  | pi _ _ a b => rw [Nat.add_right_comm] at b; exact .pi a b
  | letE _ _ _ a v b => rw [Nat.add_right_comm] at b; exact .letE a v b
  | proj known _ a => exact .proj known a

theorem Denotes.insert (rel : Denotes h Γ d id e) (inc : Insert k Γ Δ) :
    Denotes h Δ d id (e.liftN 1 (d+k)) := by
  obtain ⟨i,x,rfl,read,meaning⟩ := rel
  exact ⟨_,_,rfl,read,meaning.insert inc⟩

theorem Denotes.insert0 (m : Denotes h Γ 0 id e) (inc : Insert k Γ Δ) :
    Denotes h Δ 0 id (e.liftN 1 k) := by
  simpa only [Nat.zero_add] using m.insert inc

/-- A telescope reads each local's type in the scope outside that
variable. Most recent declarations occur first. -/
inductive Telescope (h : Heap) : Context → List Expr → Prop
  | empty : Telescope h [] []
  | next {n i a Γ types A} :
      Ordered (⟨n,i⟩ :: Γ) → Telescope h Γ types →
      Read h.nodes i (.leaf (.localAt n a)) → Denotes h Γ 0 (number a) A →
      Telescope h (⟨n,i⟩ :: Γ) (A :: types)

variable {types more : List Expr}

theorem Telescope.ordered (tel : Telescope h Γ types) : Ordered Γ := by
  cases tel with
  | empty => exact .nil
  | next ok _ _ _ => exact ok

theorem Telescope.length (tel : Telescope h Γ types) : Γ.length = types.length := by
  induction tel <;> simp_all

theorem Telescope.stays (tel : Telescope h Γ types) (grow : Growth p law s h t j) :
    Telescope j Γ types := by
  induction tel with
  | empty => exact .empty
  | next ok _ seen ty ih => exact .next ok ih (seen.more grow.nodes) (ty.stays grow)

theorem Telescope.unique (l : Telescope h Γ types) (r : Telescope h Γ more)
    (store : Store p s h.pairs h.nodes) : types = more := by
  induction l generalizing more with
  | empty => cases r; rfl
  | next _ prior seen ty ih =>
    cases r with
    | next _ tail found other =>
      cases seen.unique found store
      rw [ty.unique other store prior.ordered,ih tail]

end Terms

end Mettapedia.Validation.Lean.PeTTa
