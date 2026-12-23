module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedIndependentDomain

/-!
# Substitution of nondeterministic proof blocks

Substituting the alternative blocks before or after passage to complete
histories gives the same relation. The history translation remembers
all the original local choices, which are recovered on one-event inputs.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)
open Online (Output RelationAt)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

variable (R : Policy f) (S : Policy g)

/-- Apply the second policy independently to every event in the
receiving block chosen by the first. -/
def substitute : Policy (g ∘ f) := fun r =>
  ∃ b : Output f r.input, R ⟨r.input,b⟩ ∧ Run S (word b.val) (word r.output.val)

theorem substitute_run (xs zs : List Event) :
    Run (substitute R S) xs zs ↔ ∃ ys, Run R xs ys ∧ Run S ys zs := by
  induction xs generalizing zs with
  | nil => simp only [nil,exists_eq_left]
  | cons x xs ih =>
    rw [cons]
    constructor
    · rintro ⟨⟨e,d⟩,atSource,⟨b,allowed,middle⟩,rest,next,rfl⟩
      obtain ⟨ys,l,r⟩ := (ih rest).mp next
      exact ⟨_,(cons R x xs _).mpr ⟨⟨e,b⟩,atSource,allowed,ys,l,rfl⟩,
        (split S _ _ _).mpr ⟨_,_,middle,r,rfl⟩⟩
    · rintro ⟨ys,l,r⟩
      obtain ⟨⟨e,b⟩,atSource,allowed,tail,next,rfl⟩ := (cons ..).mp l
      obtain ⟨z,rest,middle,last,rfl⟩ := (split ..).mp r
      obtain ⟨d,rfl⟩ := read S b z middle
      exact ⟨⟨e,d⟩,atSource,⟨b,allowed,middle⟩,rest,(ih rest).mpr ⟨tail,next,last⟩,rfl⟩

theorem substitute_iff (p : History A) (q : History C) :
    policy (substitute R S) p q ↔ ∃ h, policy R p h ∧ policy S h q := by
  constructor
  · rintro ⟨start,finish,run⟩
    obtain ⟨ys,left,right⟩ := (substitute_run ..).mp run
    obtain ⟨b,rfl⟩ := read R p.block ys left
    exact ⟨⟨_,_,b⟩,⟨rfl,rfl,left⟩,start,finish,right⟩
  · rintro ⟨h,⟨sx,sy,left⟩,tx,ty,right⟩
    exact ⟨tx.trans (congrArg g sx),ty.trans (congrArg g sy),
      (substitute_run ..).mpr ⟨_,left,right⟩⟩

open _root_.CategoryTheory

theorem lift_comp : lift (substitute R S) = Derived.compose (lift R) (lift S) := by
  refine Arrow.ext rfl ?_
  funext p q
  exact propext (substitute_iff R S p q)

/-- Restrict any translation of histories to single checked events.
The output may consist of several receiving commitments. -/
def restrict {K L : Language} (a : K ⟶ L) : Policy a.term :=
  fun r => a.carries (Exchange.unit r.input) ⟨_,_,r.output⟩

theorem restrict_lift : restrict (lift R) = R := by
  funext r
  exact propext (row R r)

theorem reflects {T : Policy f} (same : lift R = lift T) : R = T := by
  funext r
  have h := congrArg (fun a : Arrow ⟨A⟩ ⟨B⟩ =>
    a.carries (Exchange.unit r.input) ⟨_,_,r.output⟩) same
  exact (propext (row R r)).symm.trans (h.trans (propext (row T r)))

/-- A fixed assignment to every occurrence is the deterministic case. -/
def fixed (u : Action A B f) : Policy f :=
  fun r => u r.input ⟨rfl⟩ = some r.output

theorem fixed_follows (u : Action A B f) (rs : List (Row f)) :
    Follows (Controller.fixed u) () rs () ↔ ∀ r ∈ rs, fixed u r := by
  induction rs with
  | nil => exact ⟨fun _ _ h => (List.not_mem_nil h).elim,fun _ => rfl⟩
  | cons r rs ih =>
    rw [List.forall_mem_cons,← ih]
    constructor
    · rintro ⟨⟨⟩,h,tail⟩
      change (u r.input ⟨rfl⟩).map (fun b => ((),b)) = some ((),r.output) at h
      obtain ⟨b,eq,seen⟩ := Option.map_eq_some_iff.mp h
      exact ⟨eq.trans (congrArg some (Prod.mk.inj seen).2),tail⟩
    · rintro ⟨head,tail⟩
      refine ⟨(),?_,tail⟩
      exact Option.map_eq_some_iff.mpr ⟨_,head,rfl⟩

theorem fixed_iff (u : Action A B f) (p : History A) (q : History B) :
    policy (fixed u) p q ↔ imageOf u p = some q := by
  rw [← Controller.image_fixed,realizes,words]
  constructor
  · rintro ⟨rs,seg,h⟩
    exact ⟨rs,(),(fixed_follows ..).mpr h,seg⟩
  · rintro ⟨rs,⟨⟩,follow,seg⟩
    exact ⟨rs,seg,(fixed_follows ..).mp follow⟩

theorem fixed_lift (u : Action A B f) :
    lift (fixed u) = Derived.one (X := ⟨A⟩) (Y := ⟨B⟩) f u := by
  refine Arrow.ext rfl ?_
  funext p q
  exact propext (fixed_iff ..)

theorem identity (A : Stage) : lift (fixed (Action.identity A)) = 𝟙 (⟨A⟩ : Language) :=
  fixed_lift _

theorem associative {D : Stage} {h : State C → State D} (T : Policy h) :
    substitute (substitute R S) T = substitute R (substitute S T) := by
  apply reflects
  rw [lift_comp,lift_comp,lift_comp,lift_comp]
  exact Category.assoc (W := (⟨A⟩ : Language)) (X := ⟨B⟩) (Y := ⟨C⟩) (Z := ⟨D⟩) (lift R) (lift S) (lift T)

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent
