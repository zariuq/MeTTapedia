module

public import Mettapedia.Validation.Lean.PeTTa.OpeningSound

/-!
# Uniqueness of the mathematical reading of a reference

The telescope determines the position of each level. A projection head
can occur only as the left child of its application. Its internal
encoding therefore cannot also read back as an ordinary application.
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

variable {h : Heap} {Γ : Scope.Context} {d : Nat} {x : Tree} {e f : Expr}
  {p : Program} {s : State} {ref : Atom}

theorem position_unique (ordered : Scope.Ordered Γ)
    {i j n a b : Nat} (left : Γ[i]? = some ⟨n,a⟩) (right : Γ[j]? = some ⟨n,b⟩) :
    i = j := by
  induction Γ generalizing i j with
  | nil => simp at left
  | cons x Γ ih =>
    obtain ⟨first,tail⟩ := Scope.ordered_cons.mp ordered
    cases i <;> cases j
    · rfl
    · simp only [List.getElem?_cons_zero,Option.some.injEq] at left
      subst x
      exact (Nat.lt_irrefl n (first _ (List.mem_of_getElem? right))).elim
    · simp only [List.getElem?_cons_zero,Option.some.injEq] at right
      subst x
      exact (Nat.lt_irrefl n (first _ (List.mem_of_getElem? left))).elim
    · exact congrArg Nat.succ (ih tail left right)

theorem Meaning.unique (l : Meaning h Γ d x e) (r : Meaning h Γ d x f)
    (valid : Intern.Valid h.pairs) (ordered : Scope.Ordered Γ) : e = f := by
  induction l generalizing f with
  | bound => cases r; rfl
  | free here _ =>
    cases r with
    | free there _ => rw [position_unique ordered here there]
  | sort =>
    generalize eq : Tree.leaf _ = t at r
    cases r <;> simp only [Tree.leaf.injEq, Leaf.sort.injEq, reduceCtorEq] at eq
    rw [Universe.term_injective eq]
  | const known =>
    generalize eq : Tree.leaf _ = t at r
    cases r <;> simp only [Tree.leaf.injEq, Leaf.const.injEq, reduceCtorEq] at eq
    rename_i _ _ _ other
    obtain ⟨rfl,same⟩ := eq
    rw [known.name_equal valid other,List.map_injective_iff.mpr Universe.term_injective same]
  | nat => cases r; rfl
  | str =>
    generalize eq : Tree.leaf _ = t at r
    cases r <;> simp only [Tree.leaf.injEq, Leaf.str.injEq, reduceCtorEq] at eq
    have inj : Function.Injective Char.toNat := fun _ _ h => Char.toNat_inj.mp h
    rw [String.toList_injective (List.map_injective_iff.mpr inj eq)]
  | app funPart _ left right =>
    cases r with
    | app a b => rw [left a,right b]
    | proj => cases funPart
  | lam _ _ a b => cases r with | lam c d => rw [a c,b d]
  | pi _ _ a b => cases r with | pi c d => rw [a c,b d]
  | letE _ _ _ a v b => cases r with | letE c w d => rw [a c,v w,b d]
  | proj known _ arg =>
    cases r with
    | app a _ => cases a
    | proj other u => rw [known.name_equal valid other,arg u]

theorem Denotes.unique (l : Denotes h Γ d ref e) (r : Denotes h Γ d ref f)
    (store : Store p s h.pairs h.nodes) (ordered : Scope.Ordered Γ) : e = f := by
  obtain ⟨i,x,rfl,seen,first⟩ := l
  obtain ⟨j,y,same,read,second⟩ := r
  cases Intern.number_inj.mp same
  cases seen.unique read store
  exact first.unique second store.pairs.toValid ordered

/-- A fixed expression cannot be represented by two different graphs
of constructors in the same scope. The distinction between a bound
index and a local level is recovered from the binder depth. -/
theorem Meaning.injective {y : Tree} (l : Meaning h Γ d x e) (r : Meaning h Γ d y e)
    (store : Store p s h.pairs h.nodes) : x = y := by
  induction l generalizing y with
  | @bound d i small =>
    generalize eq : Expr.bvar i = a at r
    cases r <;> try contradiction
    · cases eq; rfl
    · cases eq; omega
  | @free d i level id ty atI left =>
    generalize eq : Expr.bvar (d+i) = a at r
    cases r with
    | bound => cases eq; omega
    | free atJ right =>
      have same := Nat.add_left_cancel (Expr.bvar.inj eq)
      subst_vars
      rw [atI] at atJ
      cases atJ
      exact left.unique right store
    | _ => contradiction
  | sort => cases r; rfl
  | const known =>
    cases r with
    | const other => cases Intern.number_inj.mp (known.unique store.pairs.toValid other); rfl
  | nat => cases r; rfl
  | str => cases r; rfl
  | app _ _ a b => cases r with | app c d => rw [a c,b d]
  | lam _ _ a b => cases r with | lam c d => rw [a c,b d]
  | pi _ _ a b => cases r with | pi c d => rw [a c,b d]
  | letE _ _ _ a v b => cases r with | letE c w d => rw [a c,v w,b d]
  | proj known _ arg =>
    cases r with
    | proj other u =>
      cases Intern.number_inj.mp (known.unique store.pairs.toValid other)
      rw [arg u]

theorem Denotes.shared {other : Atom}
    (l : Denotes h Γ d ref e) (r : Denotes h Γ d other e)
    (store : Store p s h.pairs h.nodes) : ref = other := by
  obtain ⟨i,x,rfl,seen,first⟩ := l
  obtain ⟨j,y,rfl,read,second⟩ := r
  cases first.injective second store
  exact congrArg number (seen.shared read store)

/-- Identifier comparison decides syntactic equality in this one heap
and scope. Definitional equality has additional rules. -/
theorem Denotes.same_iff {other : Atom}
    (l : Denotes h Γ d ref e) (r : Denotes h Γ d other f)
    (store : Store p s h.pairs h.nodes) (ordered : Scope.Ordered Γ) :
    ref = other ↔ e = f :=
  ⟨fun eq => l.unique (eq.symm ▸ r) store ordered, fun eq => l.shared (eq.symm ▸ r) store⟩

/-- Even ordered contexts cannot be dropped from the identity test.
Inserting a new innermost variable changes the mathematical expression
represented by an old reference. -/
theorem scope_sensitive {id n a next : Nat}
    (seen : Read h.nodes id (.leaf (.localAt n a))) :
    Scope.Ordered [⟨n,id⟩] ∧ Scope.Ordered [⟨n+1,next⟩,⟨n,id⟩] ∧
    Denotes h [⟨n,id⟩] 0 (number id) (.bvar 0) ∧
    Denotes h [⟨n+1,next⟩,⟨n,id⟩] 0 (number id) (.bvar 1) ∧
    Expr.bvar 0 ≠ Expr.bvar 1 := by
  refine ⟨?_,?_,⟨_,_,rfl,seen,.free (i := 0) rfl seen⟩,
    ⟨_,_,rfl,seen,.free (i := 1) rfl seen⟩,by simp⟩ <;> simp [Scope.Ordered]

end Terms

end Mettapedia.Validation.Lean.PeTTa
