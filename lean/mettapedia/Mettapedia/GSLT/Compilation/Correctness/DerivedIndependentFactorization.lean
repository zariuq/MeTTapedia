module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedIndependentComposition

/-!
# Recognition from observed proof histories

A translation comes from independent local choices exactly when it
respects splitting and pasting histories. This characterizes the region
without mentioning the implementation. Each of its allowed pairs can
then be served by a controller covering the full input domain.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)
open Online (Output RelationAt)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

open _root_.CategoryTheory

variable {K L M : Language}

/-- An observable law on entire histories, with no reference to a set
of permitted local blocks. Cutting the input gives exactly the outputs
obtained by independently translating the two pieces. -/
def Factors (a : K ⟶ L) : Prop :=
  ∀ p l r : History K.stage, word p.block.val = word l.block.val ++ word r.block.val →
    ∀ q : History L.stage, a.carries p q ↔
      ∃ s t, a.carries l s ∧ a.carries r t ∧
        word q.block.val = word s.block.val ++ word t.block.val

theorem path_iff (R : Policy f) (p : History A) (q : History B) :
    policy R p q ↔ Run R (word p.block.val) (word q.block.val) := by
  refine ⟨fun h => h.2.2,?_⟩
  intro hit
  obtain ⟨b,eq⟩ := read R p.block _ hit
  obtain ⟨x,y⟩ := same_endpoints q.block b eq.symm
  exact ⟨x,y,hit⟩

theorem factors (R : Policy f) : Factors (lift R) := by
  intro p l r input q
  change policy R p q ↔ ∃ s t, policy R l s ∧ policy R r t ∧ _
  rw [path_iff,input,split]
  constructor
  · rintro ⟨xs,ys,left,right,eq⟩
    obtain ⟨b,rfl⟩ := read R l.block _ left
    obtain ⟨c,rfl⟩ := read R r.block _ right
    exact ⟨⟨_,_,b⟩,⟨_,_,c⟩,⟨rfl,rfl,left⟩,⟨rfl,rfl,right⟩,eq⟩
  · rintro ⟨s,t,b,c,eq⟩
    exact ⟨_,_,b.2.2,c.2.2,eq⟩

theorem agree_on_one (a : K ⟶ L) (e : Firing K.stage) (q : History L.stage) :
    policy (restrict a) (Exchange.unit e) q ↔ a.carries (Exchange.unit e) q := by
  constructor
  · intro step
    obtain ⟨r,input,admitted,output⟩ :=
      (one (restrict a) e.val _).mp ((path_iff ..).mp step)
    have src : r.input = e := Subtype.ext input
    have dest := same_history (⟨_,_,r.output⟩ : History L.stage) q output
    unfold restrict at admitted
    rw [dest,src] at admitted
    exact admitted
  · intro yes
    obtain ⟨x,y,b⟩ := q
    obtain ⟨first,last,_⟩ := carries_endpoints a yes
    change x = a.term e.val.start at first
    change y = a.term e.val.finish at last
    subst x y
    exact (row (restrict a) ⟨e,b⟩).mpr yes

theorem Factors.determine (a b : K ⟶ L) (x : Factors a) (y : Factors b)
    (same : ∀ e q, a.carries (Exchange.unit e) q ↔ b.carries (Exchange.unit e) q)
    (p : History K.stage) (q : History L.stage) :
    a.carries p q ↔ b.carries p q := by
  obtain ⟨left,right,t,positive⟩ := p
  induction t generalizing q with
  | nil => exact False.elim (Nat.lt_irrefl _ positive)
  | @cons i j k e h rest ih =>
    let full : History K.stage := ⟨i,k,.cons (site := e) h rest,positive⟩
    change a.carries full q ↔ b.carries full q
    by_cases nonempty : 0 < rest.pathLength _
    · let tail : History K.stage := ⟨j,k,rest,nonempty⟩
      have cuts : word full.block.val = word (Exchange.unit e).block.val ++ word tail.block.val := rfl
      rw [x full _ _ cuts q,y full _ _ cuts q]
      have shorter (v : History L.stage) : a.carries tail v ↔ b.carries tail v :=
        ih v nonempty
      constructor
      · rintro ⟨s,t,u,v,eq⟩
        exact ⟨s,t,(same e s).mp u,(shorter t).mp v,eq⟩
      · rintro ⟨s,t,u,v,eq⟩
        exact ⟨s,t,(same e s).mpr u,(shorter t).mpr v,eq⟩
    · have eq : full = Exchange.unit e := by
        apply same_history
        change e.val :: word rest = [e.val]
        have empty : word rest = [] := by
          apply List.length_eq_zero_iff.mp
          rw [word,List.length_map,sites_length]
          omega
        rw [empty]
      rw [eq]
      exact same _ _

theorem recognized (a : K ⟶ L) :
    Factors a ↔ lift (restrict a) = a := by
  constructor
  · intro h
    refine Arrow.ext rfl ?_
    funext p q
    exact propext (Factors.determine (lift (restrict a)) a (factors _) h (agree_on_one a) p q)
  · intro eq
    rw [← eq]
    exact factors _

theorem Factors.sustainable {a : K ⟶ L} (h : Factors a) : Online.Sustainable a := by
  rw [← (recognized a).mp h]
  exact Independent.sustainable _

theorem Factors.compose {a : K ⟶ L} {b : L ⟶ M} (h : Factors a) (k : Factors b) :
    Factors (a ≫ b) := by
  rw [← (recognized a).mp h,← (recognized b).mp k]
  change Factors (Derived.compose (lift (restrict a)) (lift (restrict b)))
  rw [← lift_comp]
  exact factors _

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent
