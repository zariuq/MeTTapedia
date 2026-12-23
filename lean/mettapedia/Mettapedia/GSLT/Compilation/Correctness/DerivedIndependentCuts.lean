module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedIndependentReader

/-!
# Cutting the list of instructions at an input boundary

Exactly one key is consumed for every source event. Cutting the
input word therefore forces a cut in its key list. The corresponding
output cut depends on the blocks these keys select.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)
open Online (Output RelationAt)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace Reader

variable {κ : Type} (r : Reader f κ)

/-- Include the empty cut for reasoning about successive pieces.
Externally visible blocks still have a positive number of steps. -/
def Sends (ks : List κ) (xs ys : List Event) :=
  ∃ rs : List (Row f), source rs = xs ∧ target rs = ys ∧ List.Forall₂ (reads r) ks rs

theorem sent {ks : List κ} {xs ys : List Event} (hit : Sends r ks xs ys) :
    Run (permits r) xs ys := by
  obtain ⟨rs,h,t,ok⟩ := hit
  exact ⟨rs,h,t,(possible ..).mp ⟨_,ok⟩⟩

theorem size {ks : List κ} {xs ys : List Event} (hit : Sends r ks xs ys) :
    ks.length = xs.length := by
  obtain ⟨rs,rfl,_,ok⟩ := hit
  rw [source,List.length_map,ok.length_eq]

theorem empty (xs ys : List Event) :
    Sends r [] xs ys ↔ xs = [] ∧ ys = [] := by
  constructor
  · rintro ⟨rs,rfl,rfl,ok⟩
    cases ok;exact ⟨rfl,rfl⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨[],rfl,rfl,.nil⟩

theorem first (k : κ) (ks : List κ) (xs ys : List Event) :
    Sends r (k::ks) xs ys ↔
      ∃ (e : Firing A) (b : Output f e) (lefts rights : List Event), r e k = some b ∧
        xs = e.val :: lefts ∧ ys = word b.val ++ rights ∧ Sends r ks lefts rights := by
  constructor
  · rintro ⟨rs,rfl,rfl,h⟩
    cases h with
    | @cons _ row _ rest ok more =>
      exact ⟨row.input,row.output,_,_,ok,rfl,rfl,rest,rfl,rfl,more⟩
  · rintro ⟨e,b,_,_,ok,rfl,rfl,rs,rfl,rfl,more⟩
    exact ⟨⟨e,b⟩::rs,rfl,rfl,.cons ok more⟩

theorem cut (keys : List κ) (xs xs' ys : List Event) :
    Sends r keys (xs ++ xs') ys ↔
      ∃ ks ls lefts rights, keys = ks ++ ls ∧ ys = lefts ++ rights ∧ Sends r ks xs lefts ∧ Sends r ls xs' rights := by
  constructor
  · intro step
    induction xs generalizing keys ys with
    | nil => exact ⟨[],keys,[],ys,rfl,rfl,(empty ..).mpr ⟨rfl,rfl⟩,step⟩
    | cons x xs ih =>
      cases keys with
      | nil => cases ((empty ..).mp step).1
      | cons k ks =>
        obtain ⟨e,b,a,y,ok,h,rfl,more⟩ := (first ..).mp step
        obtain ⟨rfl,rfl⟩ := List.cons.inj h
        obtain ⟨l,r,u,v,rfl,rfl,left,right⟩ := ih ks y more
        exact ⟨k::l,r,word b.val ++ u,v,rfl,(List.append_assoc ..).symm,
          (first ..).mpr ⟨e,b,xs,u,ok,rfl,rfl,left⟩,right⟩
  · rintro ⟨_,_,_,_,rfl,rfl,⟨ls,rfl,rfl,left⟩,rs,rfl,rfl,right⟩
    exact ⟨ls++rs,by simp [source],by simp [target],List.rel_append left right⟩

theorem play_iff (p : History A) (ks : List κ) (q : History B) :
    play r p ks = some q ↔ Sends r ks (word p.block.val) (word q.block.val) := by
  rw [played]
  refine ⟨fun ⟨rs,seg,h⟩ => ⟨rs,seg.2.2.1,seg.2.2.2,h⟩,?_⟩
  intro step
  obtain ⟨l,t,_⟩ := (path_iff (permits r) p q).mpr (sent _ step)
  obtain ⟨rs,old,new,each⟩ := step
  exact ⟨rs,⟨l,t,old,new⟩,each⟩

theorem obtain_block {x y : State A} (p : Block A x y) (ks : List κ) (ys : List Event)
    (step : Sends r ks (word p.val) ys) :
    ∃ b : Block B (f x) (f y), play r ⟨_,_,p⟩ ks = some ⟨_,_,b⟩ ∧ word b.val = ys := by
  obtain ⟨b,rfl⟩ := Independent.read _ p ys (sent _ step)
  exact ⟨b,(play_iff ..).mpr step,rfl⟩

end Reader

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent
