module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedIndependentChain

/-!
# Unique grouping of two and three proof readers

The boundaries come from the selected first computation. The flattened
key lists determine a unique valid grouping whenever the programs
succeed in sequence. Reassociation preserves this information.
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

theorem unique_grouping {us vs : List (κ × List ι)} {xs ys zs : List Event}
    (l : Sends (chain r s) us xs ys) (t : Sends (chain r s) vs xs zs)
    (keys : us.map Prod.fst = vs.map Prod.fst)
    (other : us.flatMap Prod.snd = vs.flatMap Prod.snd) : us = vs := by
  induction us generalizing vs xs ys zs with
  | nil => cases vs <;> first | rfl | contradiction
  | cons u us ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      obtain ⟨k,ks⟩ := u
      obtain ⟨j,js⟩ := v
      obtain ⟨eq,next⟩ := List.cons.inj keys
      change k = j at eq
      subst j
      obtain ⟨e,b,ds,ps,a,rfl,rfl,more⟩ := (first ..).mp l
      obtain ⟨e',b',ds',ts,c,inputs,rfl,rest⟩ := (first ..).mp t
      obtain ⟨same,rfl⟩ := List.cons.inj inputs
      have one : e = e' := Subtype.ext same
      subst e'
      obtain ⟨d,x,left⟩ := (next_iff ..).mp a
      obtain ⟨w,y,right⟩ := (next_iff ..).mp c
      have mid : d = w := Option.some.inj (x.symm.trans y)
      subst w
      rw [List.flatMap_cons,List.flatMap_cons] at other
      obtain ⟨front,tail⟩ := List.append_inj other ((size _ left).trans (size _ right).symm)
      change ks = js at front
      subst js
      exact congrArg (_ :: ·) (ih more rest next tail)

/-- An intermediate history includes its event positions, substitutions
and declarations. The second consumer runs on precisely that history. -/
theorem serial (p : History A) (us : List (κ × List ι)) (q : History C)
    (used : play (chain r s) p us = some q) :
    ∃ b, play r p (us.map Prod.fst) = some b ∧ play s b (us.flatMap Prod.snd) = some q := by
  obtain ⟨ys,left,right⟩ := ungroup _ _ ((play_iff ..).mp used)
  obtain ⟨b,run,rfl⟩ := obtain_block r p.block _ ys left
  exact ⟨_,run,(play_iff ..).mpr right⟩

theorem serial_iff (p : History A) (ks : List κ) (ls : List ι) (q : History C) :
    (∃ h, play r p ks = some h ∧ play s h ls = some q) ↔
      ∃! us : List (κ × List ι), us.map Prod.fst = ks ∧ us.flatMap Prod.snd = ls ∧
        play (chain r s) p us = some q := by
  constructor
  · rintro ⟨h,one,two⟩
    obtain ⟨us,old,new,run⟩ := group _ _ ((play_iff ..).mp one) ((play_iff ..).mp two)
    refine ⟨us,⟨old,new,(play_iff ..).mpr run⟩,?_⟩
    rintro vs ⟨left,right,ok⟩
    exact unique_grouping _ _ ((play_iff ..).mp ok) run (left.trans old.symm) (right.trans new.symm)
  · rintro ⟨us,⟨rfl,rfl,seen⟩,_⟩
    exact serial r s p us q seen

variable {D : Stage} {h : State C → State D} {μ : Type}

/-- Rebracketing always preserves a valid key. The inverse grouping is
unique on successful keys, even if several keys reach the same proof. -/
def reassociate (u : κ × List (ι × List μ)) : (κ × List ι) × List μ :=
  ((u.1,u.2.map Prod.fst),u.2.flatMap Prod.snd)

theorem assoc_iff (t : Reader h μ) (e : Firing A) (u : (κ × List ι) × List μ)
    (b : Output (h ∘ (g ∘ f)) e) :
    chain (chain r s) t e u = some b ↔
      ∃! v, reassociate v = u ∧ chain r (chain s t) e v = some b := by
  rcases u with ⟨⟨k,is⟩,js⟩
  simp only [chain,Option.bind_assoc]
  cases hit : r e k with
  | none =>
    simp only [Option.bind_none,reduceCtorEq,false_iff]
    rintro ⟨⟨y,z⟩,⟨eq,ok⟩,_⟩
    obtain ⟨a,_⟩ := Prod.mk.inj eq
    obtain ⟨same,_⟩ := Prod.mk.inj a
    change y = k at same
    subst y
    rw [hit] at ok
    contradiction
  | some d =>
    simp only [Option.bind_some,Option.bind_eq_some_iff,carry_iff]
    constructor
    · rintro ⟨mid,one,two⟩
      obtain ⟨zs,first,second,all⟩ := group s t one two
      refine ⟨(k,zs),⟨by simp [reassociate,first,second],d,hit,all⟩,?_⟩
      rintro ⟨a,l⟩ ⟨eq,x,got,success⟩
      obtain ⟨ab,c⟩ := Prod.mk.inj eq
      obtain ⟨rfl,m⟩ := Prod.mk.inj ab
      obtain rfl := Option.some.inj (got.symm.trans hit)
      exact Prod.ext rfl (unique_grouping s t success all (m.trans first.symm) (c.trans second.symm))
    · rintro ⟨⟨a,l⟩,⟨eq,x,got,success⟩,_⟩
      obtain ⟨ab,c⟩ := Prod.mk.inj eq
      obtain ⟨rfl,m⟩ := Prod.mk.inj ab
      obtain rfl := Option.some.inj (got.symm.trans hit)
      obtain ⟨zs,lft,rgt⟩ := ungroup s t success
      obtain ⟨mid,_,rfl⟩ := obtain_block s x _ zs lft
      exact ⟨mid,m ▸ lft,c ▸ rgt⟩

end Reader

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent
