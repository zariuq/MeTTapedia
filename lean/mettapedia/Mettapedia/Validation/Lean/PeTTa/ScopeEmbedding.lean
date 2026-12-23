module

public import Mettapedia.Validation.Lean.PeTTa.ScopeInsertion

/-!
# Embedding one proof line into the telescope of another

A subsequence of a valid larger telescope determines where to insert
the additional local declarations. At each insertion the variables read
from the table and the dependent mathematical types are lifted at the
same cutoff. The result transports the full typed equality judgment.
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


/-- An ordered sequence of compatible single insertions. -/
inductive Embeds (Γ : Context) (A : List Expr) : Context → List Expr → Prop
  | refl : Embeds Γ A Γ A
  | insert {Δ B Ω C k} : Embeds Γ A Δ B → Insert k Δ Ω →
      LiftCtx 1 k (B.map .cdecl) (C.map .cdecl) → Embeds Γ A Ω C

variable {h : Heap} {Γ Δ Ω : Context} {A B C : List Expr}
  {p : Program} {s : State} {ref : Atom} {e : Expr}

theorem Embeds.raise (mapping : Embeds Γ A Δ B) {d : Nat} (input : Denotes h Γ d ref e) :
    ∃ e', Denotes h Δ d ref e' := by
  induction mapping with
  | refl => exact ⟨_,input⟩
  | insert _ step _ ih => obtain ⟨_,known⟩ := ih; exact ⟨_,known.insert step⟩

theorem Embeds.under (mapping : Embeds Γ A Δ B) (v : Free)
    (input : Denotes h Γ 0 ref e) :
    ∃ e', Denotes h Δ 0 ref e' ∧ Embeds (v::Γ) (e::A) (v::Δ) (e'::B) := by
  induction mapping with
  | refl => exact ⟨_,input,.refl⟩
  | @insert Δ B Ω C k _ step lift ih =>
    obtain ⟨e',known,inside⟩ := ih
    refine ⟨_,known.insert0 step, .insert inside (.there step) ?_⟩
    exact LiftCtx.succ (d := .cdecl e') lift

theorem Embeds.typed (mapping : Embeds Γ A Δ B) {ext : Bool} {guard : ProjGuardPolicy}
    {E : Env} {eqs : Equation → Prop} {u : Nat} {safety : _root_.Lean.DefinitionSafety}
    {a b T : Expr} {left right ty : Atom}
    (closed : EnvClosed E eqs)
    (l : Denotes h Γ 0 left a) (r : Denotes h Γ 0 right b) (t : Denotes h Γ 0 ty T)
    (valid : TypedDefEq ext guard E eqs u safety (A.map .cdecl) a b T) :
    ∃ a' b' T', Denotes h Δ 0 left a' ∧ Denotes h Δ 0 right b' ∧ Denotes h Δ 0 ty T' ∧
      TypedDefEq ext guard E eqs u safety (B.map .cdecl) a' b' T' := by
  induction mapping with
  | refl => exact ⟨_,_,_,l,r,t,valid⟩
  | insert _ step lift ih =>
    obtain ⟨_,_,_,l,r,t,v⟩ := ih
    exact ⟨_,_,_,l.insert0 step,r.insert0 step,t.insert0 step,v.weakN closed lift⟩

theorem Telescope.sublist (left : Telescope h Γ A) (right : Telescope h Δ B)
    (store : Store p s h.pairs h.nodes) (incl : List.Sublist Γ Δ) : Embeds Γ A Δ B := by
  induction incl generalizing A B with
  | slnil => cases left; cases right; exact .refl
  | cons _ _ ih =>
    cases right with
    | next _ prior _ _ =>
      exact .insert (ih left prior) .here LiftCtx.one
  | cons_cons _ _ ih =>
    cases left with
    | next _ before seen input =>
      cases right with
      | next _ after read target =>
        cases seen.unique read store
        obtain ⟨_,aligned,under⟩ := (ih before after).under _ input
        rw [aligned.unique target store after.ordered] at under
        exact under

theorem ordered_sublist (left : Ordered Γ) (right : Ordered Δ) (incl : Γ ⊆ Δ) :
    List.Sublist Γ Δ := by
  have sub := List.filter_sublist (l := Δ) (p := fun v => decide (v ∈ Γ))
  have eq := left.unique (right.sublist sub) (by
    intro x
    simp only [List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => ⟨incl h,h⟩,And.right⟩)
  rwa [← eq] at sub

theorem Telescope.embeds (left : Telescope h Γ A) (right : Telescope h Δ B)
    (store : Store p s h.pairs h.nodes) (incl : Γ ⊆ Δ) : Embeds Γ A Δ B :=
  left.sublist right store (ordered_sublist left.ordered right.ordered incl)

theorem Telescope.tail {v : Free} (tel : Telescope h (v::Γ) A) :
    Telescope h Γ A.tail := by
  cases tel with
  | next _ prior _ _ => exact prior

private theorem Telescope.moveHead {v : Free} (left : Telescope h (v::Γ) A)
    (tail : Telescope h Δ B) (store : Store p s h.pairs h.nodes) (incl : Γ ⊆ Δ)
    (ordered : Ordered (v::Δ)) : ∃ C, Telescope h (v::Δ) C := by
  cases left with
  | next _ prior seen input =>
    obtain ⟨_,out⟩ := (prior.embeds tail store incl).raise input
    exact ⟨_,.next ordered tail seen out⟩

private theorem Telescope.mergeTypes (left : Telescope h Γ A) (right : Telescope h Δ B)
    (store : Store p s h.pairs h.nodes) (result : Scope.join Γ Δ = some Ω) :
    ∃ C, Telescope h Ω C := by
  have order := (Scope.join_union left.ordered right.ordered result).ordered
  induction Γ,Δ using Scope.join.induct generalizing A B Ω with
  | case1 => rw [Scope.join] at result; cases result; exact ⟨_,right⟩
  | case2 ctx nonempty =>
    cases ctx with
    | nil => contradiction
    | cons => rw [Scope.join] at result; cases result; exact ⟨_,left⟩; exact nonempty
  | case3 a α b β lt ih =>
    rw [Scope.join,ite_eq_left lt] at result
    obtain ⟨_,recurs,rfl⟩ := Option.map_eq_some_iff.mp result
    have tail := right.tail
    have known := Scope.join_union left.ordered tail.ordered recurs
    obtain ⟨_,out⟩ := ih left tail recurs known.ordered
    exact right.moveHead out store (fun x mem => (known.mem x).mpr (.inr mem)) order
  | case4 a α b β nlt lt ih =>
    rw [Scope.join,ite_eq_right nlt,ite_eq_left lt] at result
    obtain ⟨_,recurs,rfl⟩ := Option.map_eq_some_iff.mp result
    have tail := left.tail
    have known := Scope.join_union tail.ordered right.ordered recurs
    obtain ⟨_,out⟩ := ih tail right recurs known.ordered
    exact left.moveHead out store (fun x mem => (known.mem x).mpr (.inl mem)) order
  | case5 a α b β nlt ngt same ih =>
    rw [Scope.join,ite_eq_right nlt,ite_eq_right ngt,ite_eq_left same] at result
    obtain ⟨_,recurs,rfl⟩ := Option.map_eq_some_iff.mp result
    have lt := left.tail
    have rt := right.tail
    have known := Scope.join_union lt.ordered rt.ordered recurs
    obtain ⟨_,out⟩ := ih lt rt recurs known.ordered
    exact left.moveHead out store (fun x mem => (known.mem x).mpr (.inl mem)) order
  | case6 a α b β nlt ngt diff =>
    rw [Scope.join,ite_eq_right nlt,ite_eq_right ngt,ite_eq_right diff] at result
    contradiction

theorem Telescope.merge (left : Telescope h Γ A) (right : Telescope h Δ B)
    (store : Store p s h.pairs h.nodes) (result : Scope.join Γ Δ = some Ω) :
    ∃ C, Telescope h Ω C ∧ Embeds Γ A Ω C ∧ Embeds Δ B Ω C := by
  obtain ⟨C,out⟩ := left.mergeTypes right store result
  have u := Scope.join_union left.ordered right.ordered result
  exact ⟨C,out,left.embeds out store (fun x mem => (u.mem x).mpr (.inl mem)),
    right.embeds out store (fun x mem => (u.mem x).mpr (.inr mem))⟩

end Terms

end Mettapedia.Validation.Lean.PeTTa
