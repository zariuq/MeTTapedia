module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedOnlineService

/-!
# Independent choices of firing images

A local policy permits one or several receiving blocks for each
source proof. A later source event may make its own choice. The
extension to histories retains the exact order and number of rows.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)
open Online (Output RelationAt)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

abbrev Policy (f : State A → State B) := Row f → Prop

variable (R : Policy f)

/-- A run chooses an allowed block for each source firing in order.
The firing includes its entire proof, even when it has many premises.
Adjacency will follow from adjacency of the caller's checked word. -/
def Run (xs ys : List Event) :=
  ∃ rs : List (Row f), source rs = xs ∧ target rs = ys ∧ ∀ r ∈ rs, R r

theorem nil (ys : List Event) : Run R [] ys ↔ ys = [] := by
  constructor
  · rintro ⟨rs,empty,output,_⟩
    cases rs with
    | nil => exact output.symm
    | cons => cases empty
  · rintro rfl
    exact ⟨[],rfl,rfl,by simp⟩

theorem cons (x : Event) (xs ys : List Event) :
    Run R (x::xs) ys ↔ ∃ r : Row f, r.input.val = x ∧ R r ∧
      ∃ rest, Run R xs rest ∧ ys = word r.output.val ++ rest := by
  constructor
  · rintro ⟨rs,input,output,ok⟩
    cases rs with
    | nil => cases input
    | cons r rs =>
      obtain ⟨head,more⟩ := List.cons.inj input
      exact ⟨r,head,ok _ List.mem_cons_self,target rs,
        ⟨rs,more,rfl,fun _ m => ok _ (List.mem_cons_of_mem _ m)⟩,output.symm⟩
  · rintro ⟨r,rfl,yes,_,⟨rs,rfl,rfl,ok⟩,rfl⟩
    refine ⟨r :: rs,rfl,rfl,?_⟩
    intro t h
    rcases List.mem_cons.mp h with rfl|m
    · exact yes
    exact ok _ m

theorem split (xs zs ys : List Event) :
    Run R (xs ++ zs) ys ↔ ∃ a b, Run R xs a ∧ Run R zs b ∧ ys = a ++ b := by
  constructor
  · induction xs generalizing ys with
    | nil => exact fun left => ⟨[],ys,(nil ..).mpr rfl,left,rfl⟩
    | cons x xs ih =>
      rw [List.cons_append,cons]
      rintro ⟨r,head,yes,rest,next,rfl⟩
      obtain ⟨a,b,left,right,rfl⟩ := ih _ next
      exact ⟨_,b,(cons ..).mpr ⟨r,head,yes,a,left,rfl⟩,right,(List.append_assoc ..).symm⟩
  · rintro ⟨_,_,⟨u,rfl,rfl,left⟩,⟨v,rfl,rfl,right⟩,rfl⟩
    refine ⟨u ++ v,by simp [source],by simp [target],?_⟩
    intro r m
    exact (List.mem_append.mp m).elim (left r) (right r)

theorem one (x : Event) (ys : List Event) :
    Run R [x] ys ↔ ∃ r : Row f, r.input.val = x ∧ R r ∧ word r.output.val = ys := by
  simp only [cons,nil,exists_eq_left,List.append_nil]
  simp [eq_comm]

/-- Every checked input with a successful substitution yields a
checked path at precisely the displayed boundaries. -/
theorem read {x y : State A} (p : Block A x y) (ys : List Event)
    (step : Run R (word p.val) ys) :
    ∃ b : Block B (f x) (f y), word b.val = ys := by
  obtain ⟨rs,src,tgt,_⟩ := step
  have full : Follows (player rs) rs rs [] :=
    (follows_iff ..).mpr (List.append_nil _).symm
  have written := (record (player rs) rs [] (word p.val) ys).mpr ⟨_,full,src,tgt⟩
  obtain ⟨path,run,eq⟩ := (Live.substitute_iff (player rs) p.val rs [] ys).mp written
  exact ⟨⟨path,lt_of_lt_of_le p.property ((player rs).grows run)⟩,eq⟩

def policy (p : History A) (q : History B) :=
  q.start = f p.start ∧ q.finish = f p.finish ∧ Run R (word p.block.val) (word q.block.val)

theorem words (p : History A) (q : History B) :
    policy R p q ↔ ∃ rs : List (Row f), Segments p q rs ∧ ∀ r ∈ rs, R r := by
  constructor
  · rintro ⟨a,b,rs,h,k,ok⟩
    exact ⟨rs,⟨a,b,h,k⟩,ok⟩
  · rintro ⟨rs,⟨a,b,h,k⟩,ok⟩
    exact ⟨a,b,rs,h,k,ok⟩

theorem row (r : Row f) :
    policy R (Exchange.unit r.input) ⟨_,_,r.output⟩ ↔ R r := by
  constructor
  · rintro ⟨_,_,run⟩
    obtain ⟨⟨e,b⟩,same,yes,eq⟩ := (one R r.input.val _).mp run
    have same' : e = r.input := Subtype.ext same
    subst e
    have out : b = r.output := Subtype.ext (Live.injective _ _ eq)
    subst b
    exact yes
  · intro yes
    exact ⟨rfl,rfl,(one R _ _).mpr ⟨r,rfl,yes,rfl⟩⟩

theorem past : Segmented (policy R) f := by
  intro p q good
  obtain ⟨rs,seg,yes⟩ := (words ..).mp good
  refine ⟨rs,?_,seg⟩
  intro piece pre x y cuts
  exact (words ..).mpr ⟨_,cuts,fun r h => yes r (pre.subset h)⟩

def lift : Arrow ⟨A⟩ ⟨B⟩ := arrow (policy R) f (past R)

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent
