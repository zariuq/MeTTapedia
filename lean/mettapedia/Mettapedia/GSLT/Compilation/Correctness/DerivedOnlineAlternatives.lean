module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedOnlineChoices

/-!
# Which alternatives can an online interpreter retain?

A commitment must have both a licensed past and a future response
to every legal source challenge. The empty prefix has its own check.
Their combination gives the exact union of all online implementations.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

variable (R : RelationAt A B) (f : State A → State B)

/-- The union of the graphs of all controllers meeting the full
input obligation. A choice can contribute only if it belongs to a
controller which covers every alternative continuation. -/
def admitted (p : History A) (q : History B) : Prop :=
  ∃ u : Controller A B f, Selects R u ∧ u.image p = some q

def unrestricted : Arrow ⟨A⟩ ⟨B⟩ :=
  controllers f {u | Selects R u}

/-- The largest relation with the continuation property. This need
not by itself have any licensed route from the empty prefix. -/
def viable (p : History A) (q : History B) : Prop :=
  ∃ W, Closed R W f ∧ W p q

theorem viable_closed : Closed R (viable R f) f where
  allowed _ _ := by
    rintro ⟨W,h,ok⟩
    exact h.allowed _ _ ok
  forward _ _ := by
    rintro ⟨W,h,ok⟩
    exact (h.forward _ _ ok).enlarge (fun _ _ h' => ⟨W,h,h'⟩)

theorem at_start :
    Ready R (viable R f) f [] [] ↔ ∃ u : Controller A B f, Selects R u := by
  rw [closed_iff]
  constructor
  · exact fun h => ⟨_,viable_closed R f,h⟩
  · rintro ⟨W,h,start⟩
    exact start.enlarge (fun _ _ ok => ⟨W,h,ok⟩)

theorem future : Closed R (admitted R f) f where
  allowed p q := by
    rintro ⟨u,h,sent⟩
    exact h.sound _ _ sent
  forward p q := by
    rintro ⟨u,h,sent⟩
    obtain ⟨rs,t,ok,cuts⟩ := (realizes ..).mp sent
    have read : visible (reached u) p q := ⟨rs,⟨t,ok⟩,cuts⟩
    refine ((closed_visible h.invariant).forward p q read).enlarge ?_
    rintro p' q' ⟨ss,⟨v,ran⟩,eq⟩
    exact ⟨u,h,(realizes ..).mpr ⟨_,v,ran,eq⟩⟩

theorem past : Segmented (admitted R f) f := every (unrestricted R f)

theorem survivors_iff (t : Table A B) (p : History A) (q : History B) :
    (p,q) ∈ survivors f t ↔ viable (allows t) f p q := by
  constructor
  · exact fun h => ⟨_,closed f t,h⟩
  · rintro ⟨W,h,inW⟩
    exact greatest f t h p q inW

/-- Solve the future commitments first, then require a permitted past.
The test at the empty prefix is necessary even if a particular
input can be translated with every one of its own continuations. -/
theorem admissible_iff (p : History A) (q : History B) :
    admitted R f p q ↔
      Ready R (viable R f) f [] [] ∧ (interior (viable R f) f).carries p q := by
  constructor
  · intro step
    obtain ⟨u,h,hit⟩ := step
    refine ⟨(at_start R f).mpr ⟨u,h⟩,?_⟩
    exact Prefixes.greatest (viable R f) (unrestricted R f)
      (fun _ _ k => ⟨_,future R f,k⟩) ⟨u,h,hit⟩
  · rintro ⟨start,found⟩
    obtain ⟨plan,licensed,fit⟩ := (interior_iff ..).mp found
    have legal := general f (viable R f)
    exact ⟨_,legal.implements plan (viable_closed R f) start,legal.exact fit licensed⟩

theorem exact_past_future :
    admitted R f = R ↔ Segmented R f ∧ Closed R R f := by
  constructor
  · intro eq
    have h := past R f
    have k := future R f
    rw [eq] at h k
    exact ⟨h,k⟩
  · rintro ⟨plans,closedR⟩
    have start : Ready R R f [] [] := by
      intro e need
      obtain ⟨p,q,m,pre⟩ := need
      obtain ⟨rs,yes,seg⟩ := plans p q m
      rw [← seg.2.2.1] at pre
      cases rs with
      | nil => cases pre with | intro t e => cases e
      | cons r rs =>
        have same : e = r.input := by
          obtain ⟨t,eq⟩ := pre
          exact Subtype.ext (List.cons.inj eq).1
        subst e
        have d : Demand R (source [r]) := ⟨p,q,m,source rs,by rw [← seg.2.2.1];rfl⟩
        obtain ⟨x,y,cuts⟩ := connected [r] (by simp) d
        refine ⟨r.output,x,y,yes _ ⟨rs,rfl⟩ x y cuts,cuts.2.2.1.symm,?_⟩
        simpa [target] using cuts.2.2.2.symm
    funext p q
    apply propext
    refine ⟨(future R f).allowed _ _,?_⟩
    intro m
    obtain ⟨plan,yes,cuts⟩ := plans p q m
    have ok := general f R
    exact ⟨_,ok.implements plan closedR start,ok.exact cuts yes⟩

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online
