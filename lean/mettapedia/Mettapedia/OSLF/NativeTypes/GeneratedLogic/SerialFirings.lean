module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.SerialOrder
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.RaceReadouts

/-!
# Serial schedules of scoped constraint multiset firings

Locality is a one-step requirement. An admitted firing acts at its
domain and preserves every other domain. Conversely every local
transition can be realized by an admitted firing in the present frame.
This permits competing firings within one domain.

The schedule constrains actual dependent runs, including their chosen
firings. The resulting equality concerns completed views. When those
views distinguish state classes it also holds for the usual complete
classes of the step, allowing fresh occurrence names to differ.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.Scheduling.SerialOrder

open _root_.Relation
open Mettapedia.Logic.Relation
open StrategyNeed (results)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search

universe uO uT uH uOcc uS uF uI u v
variable {Obj : Type uO} {Tm : Obj → Type uT} {Hom : Obj → Obj → Type uH}
  {X : Frames Tm Hom} {O : Type uOcc} [DecidableEq O] {State : Type uS}
  {Firing : State → Type uF} {Key : Type u} {Cell : Key → Type v}

/-- Separating the effects of individual firings into independent cells.
The local transition may refine a frame, choose a match or be a self-loop. -/
structure Domains (P : Step X O State Firing) (Cell : Key → Type v) where
  key : {s : State} → Firing s → Key
  view : State → ∀ i, Cell i
  move : ∀ i, Cell i → Cell i → Prop
  acts : ∀ {s : State} (f : Firing s) (h : P.Admits f),
    move (key f) (view s (key f)) (view (P.result f h) (key f))
  frame : ∀ {s : State} (f : Firing s) (h : P.Admits f) (j : Key), j ≠ key f →
    view (P.result f h) j = view s j
  enabled : ∀ (s : State) (i : Key) (x : Cell i), move i (view s i) x →
    ∃ (f : Firing s) (h : P.Admits f), key f = i ∧ view (P.result f h) i = x

namespace Domains

variable {P : Step X O State Firing} (D : Domains P Cell)

/-- The chosen firing must itself be at the first enabled location.
Endpoint coincidence alone cannot satisfy this condition. -/
def first {s : State} (f : Firing s) : List Key → Prop
  | [] => False
  | i :: rest => D.key f = i ∨
    ((∀ g : Firing s, D.key g = i → ¬ P.Admits g) ∧ first f rest)

inductive Ordered (keys : List Key) : {s : State} → P.Run s → Prop
  | nil (s : State) : Ordered keys (.nil s)
  | cons {s : State} (f : Firing s) (h : P.Admits f) {rest : P.Run (P.result f h)} :
    D.first f keys → Ordered keys rest → Ordered keys (.cons f h rest)

def edge (i : Key) (s t : State) : Prop :=
  ∃ (f : Firing s) (h : P.Admits f), D.key f = i ∧ P.result f h = t

theorem at_key (i : Key) : FunctionalBisimulation (D.edge i) (atKey D.move i) D.view where
  map := by
    rintro s _ ⟨f,h,rfl,rfl⟩
    exact ⟨D.acts f h,D.frame f h⟩
  lift := by
    rintro s y ⟨act,frame⟩
    obtain ⟨f,h,key,dest⟩ := D.enabled s i (y i) act
    refine ⟨P.result f h,⟨f,h,key,rfl⟩,?_⟩
    funext j
    by_cases same : j = i
    · subst j
      exact dest
    · exact (D.frame f h j (by rwa [key])).trans (frame j same).symm

theorem disabled {s : State} {i : Key} :
    IsNormal (D.edge i) s ↔ ∀ f : Firing s, D.key f = i → ¬ P.Admits f := by
  constructor
  · intro idle f key h
    exact idle _ ⟨f,h,key,rfl⟩
  · rintro idle t ⟨f,h,key,_⟩
    exact idle f key h

theorem halted {s : State} : Halted P s ↔ IsNormal (anyKey D.edge) s := by
  constructor
  · rintro stop t ⟨_,f,h,_,_⟩
    exact stop f h
  · intro stop f h
    exact stop _ ⟨D.key f,f,h,rfl,rfl⟩

theorem halted_iff {s : State} :
    Halted P s ↔ ∀ i, IsNormal (D.move i) (D.view s i) := by
  rw [D.halted, ← (any_bisimulation D.at_key).normal_iff]
  exact KeyedInterleaving.normal_iff

theorem priority_iff {s t : State} (keys : List Key) :
    priority D.edge keys s t ↔
      ∃ (f : Firing s) (h : P.Admits f), D.first f keys ∧ P.result f h = t := by
  induction keys with
  | nil => simp [priority,first]
  | cons i keys ih =>
    rw [priority,ih,D.disabled]
    constructor
    · rintro (⟨f,h,key,rfl⟩ | ⟨stop,f,h,selected,rfl⟩)
      · exact ⟨f,h,.inl key,rfl⟩
      · exact ⟨f,h,.inr ⟨stop,selected⟩,rfl⟩
    · rintro ⟨f,h,selected,rfl⟩
      rcases selected with key | ⟨stop,later⟩
      · exact .inl ⟨f,h,key,rfl⟩
      · exact .inr ⟨stop,f,h,later,rfl⟩

theorem path {s : State} (r : P.Run s) :
    ReflTransGen (anyKey D.edge) s r.last := by
  induction r with
  | nil => exact .refl
  | cons f h _ ih => exact .head ⟨D.key f,f,h,rfl,rfl⟩ ih

theorem ordered_path {keys : List Key} {s : State} {r : P.Run s} (ordered : D.Ordered keys r) :
    ReflTransGen (priority D.edge keys) s r.last := by
  induction ordered with
  | nil => exact .refl
  | cons f h first _ ih => exact .head ((D.priority_iff keys).mpr ⟨f,h,first,rfl⟩) ih

theorem ordered_run {keys : List Key} {s t : State} (steps : ReflTransGen (priority D.edge keys) s t) :
    ∃ r : P.Run s, D.Ordered keys r ∧ r.last = t := by
  induction steps using ReflTransGen.head_induction_on with
  | refl => exact ⟨.nil _,.nil _,rfl⟩
  | head edge _ ih =>
    obtain ⟨f,h,first,rfl⟩ := (D.priority_iff keys).mp edge
    obtain ⟨r,ok,last⟩ := ih
    exact ⟨.cons f h r,.cons f h first ok,last⟩

/-- Every independently chosen tuple of final cells is realized by an
ordered dependent run, and every such run produces local normal forms. -/
theorem ordered_iff {keys : List Key} (covers : ∀ i, i ∈ keys) (s : State) (target : ∀ i, Cell i) :
    (∃ r : P.Run s, D.Ordered keys r ∧ Halted P r.last ∧ D.view r.last = target) ↔
      ∀ i, target i ∈ results (D.move i) (D.view s i) := by
  rw [← serial_factorization covers]
  let ordered := priority_bisimulation D.at_key keys
  constructor
  · rintro ⟨r,ok,stop,rfl⟩
    exact ⟨ordered.reach (D.ordered_path ok),serial_normal.mpr fun i _ => D.halted_iff.mp stop i⟩
  · rintro ⟨steps,halt⟩
    obtain ⟨t,path,eq⟩ := ordered.lift_reach steps
    obtain ⟨r,ok,rfl⟩ := D.ordered_run path
    subst target
    exact ⟨r,ok,D.halted_iff.mpr fun i => serial_normal.mp halt i (covers i),rfl⟩

/-- Starting with a completed run imposes no global termination premise. -/
theorem serialize {keys : List Key} (covers : ∀ i, i ∈ keys) {s : State} (r : P.Run s)
    (stop : Halted P r.last) :
    ∃ q : P.Run s, D.Ordered keys q ∧ Halted P q.last ∧ D.view q.last = D.view r.last := by
  apply (D.ordered_iff covers _ _).mpr
  have reached := (any_bisimulation D.at_key).reach (D.path r)
  intro i
  exact ⟨(KeyedInterleaving.reachable_iff.mp reached).2 i,D.halted_iff.mp stop i⟩

/-- Restricting to ordered runs leaves the complete classes unchanged
when a final view determines its state class. -/
theorem complete_classes (T : Transport.{uO, uT, uH, uOcc, uS, uF, uI} P)
    (faithful : ∀ s t, Halted P s → Halted P t → D.view s = D.view t → T.Same s t)
    {keys : List Key} (covers : ∀ i, i ∈ keys) (s : State) :
    completeClasses T s =
      {c | ∃ r : P.Run s, D.Ordered keys r ∧ Halted P r.last ∧ Transport.StateClass.mk T r.last = c} := by
  ext c
  constructor
  · rintro ⟨r,stop,rfl⟩
    obtain ⟨q,ok,done,eq⟩ := D.serialize covers r stop
    exact ⟨q,ok,done,(Transport.StateClass.mk_eq_mk_iff T).mpr (faithful _ _ done stop eq)⟩
  · rintro ⟨r,_,stop,rfl⟩
    exact ⟨r,stop,rfl⟩

end Domains
end Mettapedia.OSLF.NativeTypes.GeneratedLogic.Scheduling.SerialOrder
