module

public import Mettapedia.Validation.Lean.PeTTa.ScopeInsertion
public import Mettapedia.Validation.Lean.PeTTa.TelescopeImage

/-!
# Replacing the locals of a telescope

A domain cannot mention its own variable or any later one. Their
entries can therefore be dropped from a simultaneous lookup in the
domain, independently of how the arguments themselves are scoped.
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

namespace Abstraction

open Mettapedia.Languages.Lean.Spec (Expr)
open Scope (Ordered Context)
open Opening (Present Args)

variable {h j : Heap} {Γ Δ : Context} {xs : List Slot} {ys : List Tree}
  {d m i : Nat} {x y : Tree} {e : Expr} {v : Slot} {p : Program} {s t : State}

theorem put_later (small : x.localBound ≤ v.level) (more : List Tree)
    (floor : Int) (y : Tree) (ys : List Tree) :
    x.put floor (v.tree :: more) (y :: ys) = x.put floor more ys := by
  induction x with
  | leaf l =>
    have diff : Tree.leaf l ≠ v.tree := by
      intro eq
      rw [eq] at small
      exact Nat.not_succ_le_self _ small
    rw [Tree.put,Tree.put,atPlace,ite_eq_right diff]
  | fork k a b l r =>
    rw [Tree.localBound,max_le_iff] at small
    have diff : Tree.fork k a b ≠ v.tree := by simp [Slot.tree]
    rw [Tree.put,Tree.put,atPlace,ite_eq_right diff,l small.1,r small.2]

theorem local_bound (meaning : Meaning h Γ d x e) (low : ∀ f ∈ Γ, f.level < m) :
    x.localBound ≤ m := by
  induction meaning with
  | free atI _ => exact low _ (List.mem_of_getElem? atI)
  | bound | sort | const | nat | str => exact Nat.zero_le _
  | app _ _ a b | lam _ _ a b | pi _ _ a b => exact max_le a b
  | letE _ _ _ a v b => exact max_le (max_le a v) b
  | proj _ _ a => exact max_le (Nat.zero_le _) a

theorem close_many (store : Store p s h.pairs h.nodes)
    (ordered : Ordered (xs.map Slot.entry ++ Γ)) (present : Present h.nodes (xs.map Slot.ref))
    (reading : Meaning h (xs.map Slot.entry ++ Γ) d x e) :
    Meaning h Γ (d + xs.length) (close xs d x) e := by
  induction xs generalizing x d with
  | nil => exact reading
  | cons v xs ih =>
    have seen : Read h.nodes v.id v.tree := present _ (List.mem_map_of_mem List.mem_cons_self)
    have tail : Present h.nodes (xs.map Slot.ref) := fun _ hv => present _ (.tail _ hv)
    have one := reading.close store ordered seen
    rw [close,List.length_cons,show d + (xs.length + 1) = d+1+xs.length by omega]
    exact ih (Scope.ordered_cons.mp ordered).2 tail one

/-- An open tree interpreted through a fixed sequence of locals. The
original tree stays available to the program for simultaneous replacement. -/
structure Template (h : Heap) (Γ : Context) (xs : List Slot) (x : Tree) (e : Expr) : Prop where
  closed : x.extent ≤ 0
  reading : Meaning h Γ xs.length (close xs 0 x) e

theorem Template.of_scope (store : Store p s h.pairs h.nodes)
    (ordered : Ordered (xs.map Slot.entry ++ Γ)) (present : Present h.nodes (xs.map Slot.ref))
    (meaning : Meaning h (xs.map Slot.entry ++ Γ) 0 x e) : Template h Γ xs x e :=
  ⟨meaning.scoped.1,by simpa only [Nat.zero_add] using close_many store ordered present meaning⟩

theorem Template.stays {law : ImageLaw} (known : Template h Γ xs x e)
    (growth : Growth p law s h t j) : Template j Γ xs x e :=
  ⟨known.closed,known.reading.stays growth⟩

theorem Template.insert (known : Template h Γ xs x e) (inc : Insert i Γ Δ) :
    Template h Δ xs x (e.liftN 1 (xs.length+i)) :=
  ⟨known.closed,known.reading.insert inc⟩

theorem Template.replace (known : Template h Γ xs x e) (high : ∀ v ∈ xs, m ≤ v.level)
    {σ : List Expr} (arguments : List.Forall₂ (Meaning h Γ 0) ys σ)
    (length : ys.length = xs.length) :
    Meaning h Γ 0 (x.put m (xs.map Slot.tree) ys) (e.substAll σ 0) := by
  have source : Meaning h Γ (0+σ.length) (close xs 0 x) e := by
    rw [Nat.zero_add,← arguments.length_eq,length]
    exact known.reading
  exact source.opened arguments (close_open high length known.closed)

theorem Template.put (known : Template h Γ xs x e) (high : ∀ v ∈ xs, m ≤ v.level)
    {args : Args} {σ : List Expr} {value : Atom}
    (arguments : List.Forall₂ (Meaning h Γ 0) (Opening.values args) σ) (length : args.length = xs.length)
    (code : Putting.Code p) (memory : Memory p substitution s h)
    (keys : Present h.nodes (xs.map Slot.ref)) (elements : Present h.nodes args)
    (input : Read h.nodes i x)
    (call : Invokes p s "kernel:image" [putOp m (xs.map Slot.ref) args,number i] t [value]) :
    ∃ j, Growth p substitution s h t j ∧ Denotes j Γ 0 value (e.substAll σ 0) := by
  obtain ⟨_,_,grow,rfl,out⟩ := code.image memory keys elements input call
  have actual := known.replace high arguments (by simpa [Opening.values] using length)
  rw [show Opening.values (xs.map Slot.ref) = xs.map Slot.tree from by
    rw [Opening.values,List.map_map]; rfl] at out
  exact ⟨_,grow,_,_,rfl,out,actual.stays grow⟩

end Abstraction

end Terms

end Mettapedia.Validation.Lean.PeTTa

