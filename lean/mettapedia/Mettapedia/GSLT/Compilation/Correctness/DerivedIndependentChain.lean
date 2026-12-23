module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedIndependentCuts

/-!
# Connecting two proof readers with their exact key streams

The second reader consumes one key per committed event of the first.
Grouping the second stream by the corresponding receiving blocks is
necessary. Existence of a grouping follows from consecutive successful
runs, even when the intermediate proofs have equal endpoints.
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

variable {κ ι : Type} (r : Reader f κ) (s : Reader g ι)

def carry {x y : State A} (p : Block A x y) (ks : List κ) : Option (Block B (f x) (f y)) :=
  ((controller r).carry ks p).bind fun data =>
    match data.1 with
    | [] => some data.2
    | _::_ => none

theorem carry_iff {x y : State A} (p : Block A x y) (ks : List κ) (q : Block B (f x) (f y)) :
    carry r p ks = some q ↔ Sends r ks (word p.val) (word q.val) := by
  refine Iff.trans ?_ (play_iff r ⟨_,_,p⟩ ks ⟨_,_,q⟩)
  unfold carry play
  change _ ↔ ((controller r).carry ks p).bind _ = _
  cases (controller r).carry ks p with
  | none => constructor <;> intro hit <;> contradiction
  | some h =>
    obtain ⟨ls,b⟩ := h
    change List κ at ls
    cases ls with
    | nil =>
      change some b = some q ↔ some (History.mk _ _ b) = some (History.mk _ _ q)
      constructor
      · intro same;cases same;rfl
      intro yes;cases yes;rfl
    | cons => constructor <;> intro hit <;> contradiction

def chain : Reader (g ∘ f) (κ × List ι) :=
  fun e k => (r e k.1).bind fun b => carry s b k.2

theorem next_iff (e : Firing A) (key : κ × List ι) (q : Output (g ∘ f) e) :
    chain r s e key = some q ↔
      ∃ b, r e key.1 = some b ∧ Sends s key.2 (word b.val) (word q.val) := by
  rw [chain,Option.bind_eq_some_iff]
  exact exists_congr fun b => and_congr_right (fun _ => carry_iff ..)

theorem composition : permits (chain r s) = substitute (permits r) (permits s) := by
  funext row
  obtain ⟨e,b⟩ := row
  apply propext
  constructor
  · rintro ⟨⟨k,ks⟩,ok⟩
    obtain ⟨d,h,tail⟩ := (next_iff ..).mp ok
    exact ⟨d,⟨k,h⟩,sent _ tail⟩
  · rintro ⟨d,⟨k,h⟩,rs,old,new,each⟩
    obtain ⟨ks,checked⟩ := (possible ..).mpr each
    exact ⟨(k,ks),(next_iff ..).mpr ⟨d,h,rs,old,new,checked⟩⟩

theorem lifted : lift (permits (chain r s)) = Derived.compose (lift (permits r)) (lift (permits s)) := by
  rw [composition,lift_comp]

theorem ungroup {ks : List (κ × List ι)} {xs zs : List Event}
    (ok : Sends (chain r s) ks xs zs) :
    ∃ ys, Sends r (ks.map Prod.fst) xs ys ∧ Sends s (ks.flatMap Prod.snd) ys zs := by
  induction ks generalizing xs zs with
  | nil =>
    obtain ⟨rfl,rfl⟩ := (empty ..).mp ok
    exact ⟨[],(empty ..).mpr ⟨rfl,rfl⟩,(empty ..).mpr ⟨rfl,rfl⟩⟩
  | cons k ks ih =>
    obtain ⟨e,b,ds,ts,firstStep,rfl,rfl,more⟩ := (first ..).mp ok
    obtain ⟨c,left,right⟩ := (next_iff ..).mp firstStep
    obtain ⟨ys,l,t⟩ := ih more
    exact ⟨word c.val ++ ys,(first ..).mpr ⟨e,c,_,_,left,rfl,rfl,l⟩,
      (cut ..).mpr ⟨_,_,_,_,rfl,rfl,right,t⟩⟩

theorem group {ks : List κ} {ls : List ι} {xs ys zs : List Event}
    (left : Sends r ks xs ys) (right : Sends s ls ys zs) :
    ∃ us, List.map Prod.fst us = ks ∧ List.flatMap Prod.snd us = ls ∧
      Sends (chain r s) us xs zs := by
  induction ks generalizing ls xs ys zs with
  | nil =>
    obtain ⟨rfl,rfl⟩ := (empty ..).mp left
    obtain rfl : ls = [] := List.length_eq_zero_iff.mp (size _ right)
    obtain ⟨_,rfl⟩ := (empty ..).mp right
    exact ⟨[],rfl,rfl,(empty ..).mpr ⟨rfl,rfl⟩⟩
  | cons k ks ih =>
    obtain ⟨e,b,ds,ts,firstStep,rfl,rfl,more⟩ := (first ..).mp left
    obtain ⟨is,js,old,new,rfl,rfl,initial,tail⟩ := (cut ..).mp right
    obtain ⟨d,_,rfl⟩ := obtain_block s b is old initial
    obtain ⟨us,rfl,rfl,all⟩ := ih more tail
    exact ⟨(k,is)::us,rfl,rfl,(first ..).mpr
      ⟨e,d,_,_,(next_iff ..).mpr ⟨b,firstStep,initial⟩,rfl,rfl,all⟩⟩

end Reader

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent
