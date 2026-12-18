module

public import Mettapedia.Logic.HOL.Embedding.ZFSetTraceProofDecoding

/-!
# Based path induction over material sets

Keep the path sets and the range of motive codes independent.
The operation itself is a material graph. Existence asks for
sections with the right initial value; uniqueness asks whether
evaluation at that point already determines those sections.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Models.MaterialPathInduction

open Mettapedia.Logic.HOL.Embedding
open ZFSetDependentProducts ZFSetTraceProducts
open ZFSetTraceProofDecoding (truthCode mem_truthCode)

universe u

variable {a x y q p d U V : ZFSet.{u}}

noncomputable def lam (a : ZFSet.{u}) (f : ZFSet.{u} → ZFSet.{u}) :=
  traceLam (graph a f)

theorem intro {b f : ZFSet.{u} → ZFSet.{u}}
    (ok : ∀ x ∈ a, f x ∈ b x) : lam a f ∈ tracePiSet a b :=
  mem_tracePiSet.mpr ⟨_,graph_mem_piSet ok,rfl⟩

theorem beta (f : ZFSet.{u} → ZFSet.{u}) (h : x ∈ a) :
    traceApp (lam a f) x = f x :=
  traceApp_graph_beta _ h

theorem eta {b : ZFSet.{u} → ZFSet.{u}} (hp : p ∈ tracePiSet a b) :
    lam a (traceApp p) = p := by
  have eq := congrArg Subtype.val (trace_eta (a := a) (b := b) ⟨p,hp⟩)
  refine Eq.trans ?_ eq
  apply congrArg traceLam
  apply graph_congr
  intro t ht
  exact (extendFunction_at (traceValue ⟨p,hp⟩) ⟨t,ht⟩).symm

theorem app {b : ZFSet.{u} → ZFSet.{u}} (hp : p ∈ tracePiSet a b)
    (hx : x ∈ a) : traceApp p x ∈ b x :=
  traceApp_mem (a := a) (b := b) ⟨p,hp⟩ ⟨x,hx⟩

theorem eq_lam {b f : ZFSet.{u} → ZFSet.{u}} (hp : p ∈ tracePiSet a b)
    (eq : ∀ x ∈ a, traceApp p x = f x) : p = lam a f :=
  (eta hp).symm.trans (congrArg traceLam (graph_congr eq))

theorem ext {b : ZFSet.{u} → ZFSet.{u}} (hp : p ∈ tracePiSet a b)
    (hq : q ∈ tracePiSet a b) (agree : ∀ x ∈ a, traceApp p x = traceApp q x) : p = q :=
  (eq_lam hp agree).trans (eta hq)

structure Frame where
  space : ZFSet.{u}
  start : Elements space
  path : ZFSet.{u} → ZFSet.{u}
  base : Elements (path start.1)

noncomputable def fibre (p y q : ZFSet.{u}) := traceApp (traceApp p y) q

namespace Frame

variable (f : Frame.{u})

noncomputable def motives (V : ZFSet.{u}) :=
  tracePiSet f.space fun y => tracePiSet (f.path y) fun _ => V

noncomputable def method (p : ZFSet.{u}) := fibre p f.start.1 f.base.1

noncomputable def sections (p : ZFSet.{u}) :=
  tracePiSet f.space fun y => tracePiSet (f.path y) fun q => fibre p y q

noncomputable def operators (M : ZFSet.{u}) :=
  tracePiSet M fun p => tracePiSet (f.method p) fun _ => f.sections p

variable {M j : ZFSet.{u}}

noncomputable def act (j p d y q : ZFSet.{u}) := fibre (fibre j p d) y q

def Admits (M j : ZFSet.{u}) :=
  j ∈ f.operators M ∧ ∀ p ∈ M, ∀ d ∈ f.method p, act j p d f.start.1 f.base.1 = d

def Safe (p : ZFSet.{u}) :=
  ∀ d ∈ f.method p, ∀ y ∈ f.space, ∀ q ∈ f.path y, ∃ z, z ∈ fibre p y q

theorem in_fibre (h : j ∈ f.operators M) (hp : p ∈ M) (hd : d ∈ f.method p)
    (hy : y ∈ f.space) (hq : q ∈ f.path y) : act j p d y q ∈ fibre p y q := by
  unfold operators at h
  have op := app h hp
  have result := app op hd
  unfold sections at result
  have atY := app result hy
  have final := app atY hq
  exact final

theorem necessary (h : j ∈ f.operators M) (hp : p ∈ M) : f.Safe p :=
  fun _ hd _ hy _ hq => ⟨_,f.in_fibre h hp hd hy hq⟩

theorem initial_allowed (hp : p ∈ f.motives V) : f.method p ∈ V := by
  unfold motives at hp
  have atX := app hp f.start.2
  have first := app atX f.base.2
  exact first

theorem fibre_allowed (hp : p ∈ f.motives V) (hy : y ∈ f.space) (hq : q ∈ f.path y) :
    fibre p y q ∈ V := by
  unfold motives at hp
  have atY := app hp hy
  have val := app atY hq
  exact val

/-- An operation on every *safe* motive, with arbitrary specified
fallback for escaping the initial point. -/
noncomputable def build (M : ZFSet.{u}) (pick : ZFSet.{u} → ZFSet.{u}) :=
  lam M fun p => lam (f.method p) fun d => lam f.space fun y => lam (f.path y) fun q =>
    by
      classical
      exact if y = f.start.1 ∧ q = f.base.1 then d else pick (fibre p y q)

theorem implements (ok : ∀ p ∈ M, f.Safe p)
    {pick : ZFSet.{u} → ZFSet.{u}} (select : ∀ X, (∃ z, z ∈ X) → pick X ∈ X) :
    f.Admits M (f.build M pick) := by
  classical
  constructor
  · refine intro fun p hp => intro fun d hd => intro fun y hy => intro fun q hq => ?_
    split
    · obtain ⟨rfl,rfl⟩ := ‹y = f.start.1 ∧ q = f.base.1›
      exact hd
    exact select _ (ok p hp d hd y hy q hq)
  · intro p hp d hd
    unfold act fibre build
    rw [beta _ hp,beta _ hd,beta _ f.start.2,beta _ f.base.2]
    simp

noncomputable def pick (X : ZFSet.{u}) : ZFSet.{u} := by
  classical
  exact if h : ∃ t, t ∈ X then Classical.choose h else ∅

theorem pick_mem (X : ZFSet.{u}) (h : ∃ t, t ∈ X) : pick X ∈ X := by
  rw [pick,dite_eq_left h]
  exact Classical.choose_spec h

theorem admits_iff :
    (∃ j, f.Admits M j) ↔ ∀ p ∈ M, f.Safe p :=
  ⟨fun ⟨_,h⟩ _ hp => f.necessary h.1 hp,fun ok => ⟨_,f.implements ok pick_mem⟩⟩

noncomputable def permitted (M : ZFSet.{u}) := ZFSet.sep f.Safe M

theorem greatest {L : ZFSet.{u}} (within : L ⊆ M) :
    (∃ j, f.Admits L j) ↔ L ⊆ f.permitted M := by
  rw [admits_iff]
  exact ⟨fun ok _ hp => ZFSet.mem_sep.mpr ⟨within hp,ok _ hp⟩,
    fun sub _ hp => (ZFSet.mem_sep.mp (sub hp)).2⟩

theorem permitted_admits (M : ZFSet.{u}) :
    f.Admits (f.permitted M) (f.build (f.permitted M) pick) :=
  f.implements (fun _ hp => (ZFSet.mem_sep.mp hp).2) pick_mem

def Rigid := ∀ y ∈ f.space, ∀ q ∈ f.path y, y = f.start.1 ∧ q = f.base.1

def Uniform (V : ZFSet.{u}) :=
  ∀ C ∈ V, ∀ D ∈ V, (∃ x, x ∈ C) → ∃ y, y ∈ D

def Thin (V : ZFSet.{u}) :=
  ∀ C ∈ V, ∀ x ∈ C, ∀ y ∈ C, x = y

theorem allowed (h : f.Rigid ∨ Uniform V) (hp : p ∈ f.motives V) : f.Safe p := by
  intro d hd y hy q hq
  rcases h with rigid|uniform
  · obtain ⟨rfl,rfl⟩ := rigid _ hy _ hq
    exact ⟨d,hd⟩
  exact uniform _ (f.initial_allowed hp) _ (f.fibre_allowed hp hy hq) ⟨d,hd⟩

noncomputable def splitMotive (C D : ZFSet.{u}) :=
  lam f.space fun y => lam (f.path y) fun q => by
    classical
    exact if y = f.start.1 ∧ q = f.base.1 then C else D

variable {C D : ZFSet.{u}}

theorem split_mem (left : C ∈ V) (right : D ∈ V) : f.splitMotive C D ∈ f.motives V := by
  refine intro fun y _ => intro fun q _ => ?_
  split <;> assumption

theorem split_method (C D : ZFSet.{u}) : f.method (f.splitMotive C D) = C := by
  unfold method fibre splitMotive
  rw [beta _ f.start.2,beta _ f.base.2]
  simp

theorem split_away (hy : y ∈ f.space) (hq : q ∈ f.path y)
    (diff : ¬ (y = f.start.1 ∧ q = f.base.1)) (C D : ZFSet.{u}) :
    fibre (f.splitMotive C D) y q = D := by
  unfold fibre splitMotive
  rw [beta _ hy,beta _ hq,ite_eq_right diff]

theorem off_base (h : ¬ f.Rigid) :
    ∃ y ∈ f.space, ∃ q ∈ f.path y, ¬ (y = f.start.1 ∧ q = f.base.1) := by
  classical
  by_contra neg
  exact h fun y hy q hq => by
    by_contra neq
    exact neg ⟨y,hy,q,hq,neq⟩

/-- All raw motives admit based induction iff either the only based
point is reflexivity or the allowed codes do not distinguish emptiness. -/
theorem full_iff :
    (∃ j, f.Admits (f.motives V) j) ↔ f.Rigid ∨ Uniform V := by
  rw [admits_iff]
  refine ⟨fun all => ?_,fun h _ => f.allowed h⟩
  by_cases rigid : f.Rigid
  · exact .inl rigid
  obtain ⟨y,hy,q,hq,neq⟩ := f.off_base rigid
  right
  rintro C left D right ⟨d,hd⟩
  rw [← f.split_away hy hq neq C D]
  exact all _ (f.split_mem left right) d (by rwa [split_method]) y hy q hq

theorem operator_ext {k : ZFSet.{u}} (hj : j ∈ f.operators M) (hk : k ∈ f.operators M)
    (same : ∀ p ∈ M, ∀ d ∈ f.method p, ∀ y ∈ f.space, ∀ q ∈ f.path y,
      act j p d y q = act k p d y q) : j = k := by
  unfold operators at hj hk
  refine ext hj hk fun p hp => ?_
  have l := app hj hp
  have r := app hk hp
  refine ext l r fun d hd => ?_
  have l' := app l hd
  have r' := app r hd
  unfold sections at l' r'
  refine ext l' r' fun y hy => ?_
  have ll := app l' hy
  have rr := app r' hy
  refine ext ll rr fun q hq => ?_
  unfold act fibre at same
  exact same p hp d hd y hy q hq

def Determined (p : ZFSet.{u}) :=
  ∀ d ∈ f.method p, ∀ y ∈ f.space, ∀ q ∈ f.path y,
    ¬ (y = f.start.1 ∧ q = f.base.1) →
    ∀ x ∈ fibre p y q, ∀ z ∈ fibre p y q, x = z

theorem at_most_one (force : ∀ p ∈ M, f.Determined p)
    {k : ZFSet.{u}} (hj : f.Admits M j) (hk : f.Admits M k) : j = k := by
  refine f.operator_ext hj.1 hk.1 fun p hp d hd y hy q hq => ?_
  by_cases h : y = f.start.1 ∧ q = f.base.1
  · obtain ⟨rfl,rfl⟩ := h
    exact (hj.2 p hp d hd).trans (hk.2 p hp d hd).symm
  exact force p hp d hd y hy q hq h _ (f.in_fibre hj.1 hp hd hy hq)
    _ (f.in_fibre hk.1 hp hd hy hq)

noncomputable def prefer (z X : ZFSet.{u}) : ZFSet.{u} := by
  classical
  exact if z ∈ X then z else pick X

theorem prefer_mem (z X : ZFSet.{u}) (h : ∃ t, t ∈ X) : prefer z X ∈ X := by
  unfold prefer
  split
  · assumption
  exact pick_mem X h

theorem prescribe (ok : ∀ p ∈ M, f.Safe p) (hp : p ∈ M) (hd : d ∈ f.method p)
    (hy : y ∈ f.space) (hq : q ∈ f.path y) (diff : ¬ (y = f.start.1 ∧ q = f.base.1))
    (hx : x ∈ fibre p y q) : ∃ j, f.Admits M j ∧ act j p d y q = x := by
  refine ⟨_,f.implements ok (prefer_mem x),?_⟩
  unfold act fibre build
  rw [beta _ hp,beta _ hd,beta _ hy,beta _ hq,ite_eq_right diff,prefer,ite_eq_left hx]

theorem unique_iff :
    (∃! j, f.Admits M j) ↔ (∀ p ∈ M, f.Safe p) ∧ (∀ p ∈ M, f.Determined p) := by
  constructor
  · rintro ⟨j,admits,only⟩
    have ok := (f.admits_iff (M := M)).mp ⟨j,admits⟩
    refine ⟨ok,fun p hp d hd y hy q hq diff x hx z hz => ?_⟩
    obtain ⟨l,u,rfl⟩ := f.prescribe ok hp hd hy hq diff hx
    obtain ⟨r,v,rfl⟩ := f.prescribe ok hp hd hy hq diff hz
    rw [only l u,only r v]
  · rintro ⟨ok,force⟩
    obtain ⟨j,h⟩ := (f.admits_iff).mpr ok
    exact ⟨j,h,fun _ e => f.at_most_one force e h⟩

noncomputable def canonical (M : ZFSet.{u}) :=
  ZFSet.sep f.Determined (f.permitted M)

theorem greatest_unique {L : ZFSet.{u}} (within : L ⊆ M) :
    (∃! j, f.Admits L j) ↔ L ⊆ f.canonical M := by
  rw [unique_iff,← admits_iff,greatest f within]
  exact ⟨fun h _ hp => ZFSet.mem_sep.mpr ⟨h.1 hp,h.2 _ hp⟩,
    fun sub => ⟨fun _ hp => (ZFSet.mem_sep.mp (sub hp)).1,
      fun _ hp => (ZFSet.mem_sep.mp (sub hp)).2⟩⟩

theorem full_unique_iff :
    (∃! j, f.Admits (f.motives V) j) ↔ f.Rigid ∨ (Uniform V ∧ Thin V) := by
  rw [unique_iff,← admits_iff,full_iff]
  constructor
  · rintro ⟨h,all⟩
    by_cases rigid : f.Rigid
    · exact .inl rigid
    obtain ⟨y,hy,q,hq,diff⟩ := f.off_base rigid
    refine .inr ⟨h.resolve_left rigid,?_⟩
    intro C hc x hx z hz
    have forced := all _ (f.split_mem hc hc) x (by rwa [split_method]) y hy q hq diff
    rw [split_away f hy hq diff] at forced
    exact forced _ hx _ hz
  · rintro (rigid|⟨uniform,thin⟩)
    · exact ⟨.inl rigid,fun _ _ _ _ _ hy _ hq diff => (diff (rigid _ hy _ hq)).elim⟩
    · exact ⟨.inr uniform,fun _ hp _ _ _ hy _ hq _ => thin _ (f.fibre_allowed hp hy hq)⟩

end Frame

namespace Controls

open ZFSetDependentProducts.Controls
theorem different : (∅ : ZFSet.{u}) ≠ ZFSet.powerset ∅ := by
  intro eq
  have h : (∅ : ZFSet.{u}) ∈ ZFSet.powerset ∅ :=
    ZFSet.mem_powerset.mpr (ZFSet.empty_subset _)
  rw [← eq] at h
  exact ZFSet.notMem_empty _ h

def fork : Frame.{u} :=
  ⟨two,⟨∅,empty_mem_two⟩,fun _ => two,⟨∅,empty_mem_two⟩⟩

theorem fork_loops : ¬ fork.{u}.Rigid := by
  intro rigid
  have wrong := (rigid ∅ empty_mem_two _ power_empty_mem_two).2
  exact different wrong.symm

theorem no_raw : ¬ ∃ j, fork.{u}.Admits (fork.motives two) j := by
  intro yes
  have uniform := (fork.full_iff.mp yes).resolve_left fork_loops
  obtain ⟨z,hz⟩ := uniform _ power_empty_mem_two _ empty_mem_two
    ⟨∅,ZFSet.mem_powerset.mpr (ZFSet.empty_subset _)⟩
  exact ZFSet.notMem_empty z hz

theorem several :
    (∃ j, fork.{u}.Admits (fork.motives {two}) j) ∧
    ¬ (∃! j, fork.{u}.Admits (fork.motives {two}) j) := by
  constructor
  · apply (fork.full_iff).mpr
    right
    intro C hc D hd
    rw [ZFSet.mem_singleton.mp hc,ZFSet.mem_singleton.mp hd]
    exact id
  intro unique
  have thin := ((fork.full_unique_iff.mp unique).resolve_left fork_loops).2
  exact different (thin two (ZFSet.mem_singleton.mpr rfl)
    _ empty_mem_two _ power_empty_mem_two)

def colors : ZFSet.{u} := {{∅}, {ZFSet.powerset ∅}}

theorem determined : ∃! j, fork.{u}.Admits (fork.motives colors) j := by
  apply fork.full_unique_iff.mpr
  right
  have each (C : ZFSet.{u}) (hc : C ∈ colors) : ∃ z, C = {z} := by
    rcases (show C = {∅} ∨ C = {ZFSet.powerset ∅} by simpa [colors] using hc) with h|h
    · exact ⟨_,h⟩
    · exact ⟨_,h⟩
  constructor
  · intro _ _ D hd _
    obtain ⟨t,rfl⟩ := each _ hd
    exact ⟨t,ZFSet.mem_singleton.mpr rfl⟩
  · intro C hc x hx y hy
    obtain ⟨t,rfl⟩ := each C hc
    exact (ZFSet.mem_singleton.mp hx).trans (ZFSet.mem_singleton.mp hy).symm

theorem changes {j : ZFSet.{u}} (ok : fork.Admits (fork.motives colors) j) :
    let p := fork.splitMotive {∅} {ZFSet.powerset ∅}
    Frame.act j p ∅ ∅ ∅ = ∅ ∧ Frame.act j p ∅ ∅ (ZFSet.powerset ∅) = ZFSet.powerset ∅ := by
  intro p
  have hp : p ∈ fork.motives colors :=
    fork.split_mem (by simp [colors]) (by simp [colors])
  have hd : ∅ ∈ fork.method p := by simp [p,Frame.split_method]
  refine ⟨ok.2 p hp _ hd,?_⟩
  have alt := fork.in_fibre ok.1 hp hd (y := ∅) empty_mem_two
    (q := ZFSet.powerset ∅) power_empty_mem_two
  unfold p at alt
  rw [fork.split_away empty_mem_two power_empty_mem_two (fun h => different h.2.symm)] at alt
  exact ZFSet.mem_singleton.mp alt

end Controls

end Mettapedia.TypeTheory.Models.MaterialPathInduction
