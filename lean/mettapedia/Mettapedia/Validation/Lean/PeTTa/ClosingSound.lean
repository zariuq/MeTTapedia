module

public import Mettapedia.Validation.Lean.PeTTa.ScopeEmbedding
public import Mettapedia.Validation.Lean.PeTTa.CloseTraverse

/-!
# Discharging the innermost local

Closing removes the newest free level from the scope and adds one
ordinary binder. Its mathematical index is unchanged. The proof
accounts for the previously bound variables and the older locals
independently, including under annotations and projections.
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


variable {p : Program} {s t : State} {h : Heap} {Γ : Context}
  {id n ty d i : Nat} {x : Tree} {e : Expr} {ref value : Atom}

theorem Meaning.close (m : Meaning h (⟨n,id⟩ :: Γ) d x e)
    (store : Store p s h.pairs h.nodes) (ordered : Ordered (⟨n,id⟩ :: Γ))
    (target : Read h.nodes id (.leaf (.localAt n ty))) :
    Meaning h Γ (d+1) (x.close n ty d) e := by
  induction m with
  | bound lt => exact .bound (Nat.lt_succ_of_lt lt)
  | @free d i level j a found read =>
    cases i with
    | zero =>
      have same : (⟨n,id⟩ : Free) = ⟨level,j⟩ := Option.some.inj found
      cases same
      cases read.unique target store
      rw [Tree.close_local]
      exact .bound (Nat.lt_succ_self _)
    | succ i =>
      change Γ[i]? = some ⟨level,j⟩ at found
      have small : level < n := (Scope.ordered_cons.mp ordered).1 _ (List.mem_of_getElem? found)
      rw [Tree.close,ite_eq_right (by simp [Nat.ne_of_lt small] : ¬ (level = n ∧ a = ty)),
        show d+i.succ = d+1+i by omega]
      exact .free found read
  | sort => exact .sort
  | const known => exact .const known
  | nat => exact .nat
  | str => exact .str
  | app _ _ f a => exact .app f a
  | lam _ _ a b => exact .lam a b
  | pi _ _ a b => exact .pi a b
  | letE _ _ _ a v b => exact .letE a v b
  | proj known _ a => exact .proj known a

theorem Closing.Code.sound (code : Closing.Code p) (memory : Memory p substitution s h)
    (ordered : Ordered (⟨n,id⟩ :: Γ)) (target : Read h.nodes id (.leaf (.localAt n ty)))
    (body : Denotes h (⟨n,id⟩ :: Γ) 0 ref e)
    (run : Invokes p s "kernel:image" [closeOp n id,ref] t [value]) :
    ∃ j, Growth p substitution s h t j ∧ Denotes j Γ 1 value e := by
  obtain ⟨i,x,rfl,seen,reading⟩ := body
  obtain ⟨j,out,grow,rfl,read⟩ := code.image memory target seen run
  exact ⟨_,grow,out,_,rfl,read,(reading.close memory.toStore ordered target).stays grow⟩

/-- Abstracting a variable and immediately supplying its original
reference yields the original tree. -/
theorem Tree.close_open (target : Nat) (typeId d : Nat) (closed : x.extent ≤ d) :
    (x.close target typeId d).opened [.leaf (.localAt target typeId)] d = some x := by
  induction x generalizing d with
  | leaf l =>
    cases l with
    | bound j =>
      exact Tree.opened_skip closed _
    | localAt m t =>
      rw [Tree.close]
      split
      · rename_i eq
        obtain ⟨rfl,rfl⟩ := eq
        simp [Tree.opened]
      · rfl
    | _ => rfl
  | fork k a b l r =>
    rw [Tree.extent,max_le_iff] at closed
    have right : b.extent ≤ d + k.under := Nat.sub_le_iff_le_add.mp closed.2
    rw [Tree.close,Tree.opened,l d closed.1,r (d+k.under) right]
    rfl

/-- The round trip on the actual operations preserves the shared
identifier, including when either operation uses existing images. -/
theorem Closing.Code.roundTrip (closing : Closing.Code p) (opening : Opening.Code p)
    (memory : Memory p substitution s h)
    (target : Read h.nodes id (.leaf (.localAt n ty)))
    (initial : Read h.nodes i x) (closed : x.extent ≤ 0) {mid : State} {body : Atom}
    (first : Invokes p s "kernel:image" [closeOp n id,number i] mid [body])
    (second : Invokes p mid "kernel:open" [body,.expression [number id]] t [value]) :
    value = number i ∧ ∃ j, Growth p substitution s h t j := by
  obtain ⟨_,_,g1,rfl,form⟩ := closing.image memory target initial first
  let args : Opening.Args := [(id,.leaf (.localAt n ty))]
  have available : Opening.Present h.nodes args := by
    intro entry found
    obtain rfl := List.mem_singleton.mp found
    exact target
  obtain ⟨j,g2,a,y,rfl,result,read⟩ := opening.run g1.memory (available.more g1.nodes) form second
  have grow := g1.trans g2
  rw [show Opening.values args = [.leaf (.localAt n ty)] from rfl,Tree.close_open n ty 0 closed] at result
  cases result
  exact ⟨congrArg number (read.shared (initial.more grow.nodes) g2.memory.toStore),_,grow⟩

/-- An unrelated loose index would be captured by this round trip. -/
theorem loose_captured (n ty : Nat) :
    ((Tree.leaf (.bound 0)).close n ty 0).opened [.leaf (.localAt n ty)] 0 ≠
      some (.leaf (.bound 0)) := by
  simp [Tree.close,Tree.opened]

end Terms

end Mettapedia.Validation.Lean.PeTTa
