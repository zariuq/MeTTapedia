module

public import Mettapedia.GSLT.Compilation.Correctness.GuardProjection

/-!
# Transporting the calls of a named rule

A label-free observation remembers the chosen declaration and its
entire witness tree. Given another spelling of the caller, a matching
child can return a different spelling of the same captured arguments.
Only inputs missing at the caller are taken from the old witness.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.BinderProjection

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep RuleBinding
open Pattern (eraseBinderMetadata)
open MatchProjection (project)
open Engine (RelationEnv)

def witness : Witness → Witness
  | .base bs => .base (project bs)
  | .premiseStep w t ms bs => .premiseStep (witness w) t.eraseBinderMetadata (project ms) (project bs)
  | .rule i bs ws => .rule i (project bs) (ws.map witness)
  | .forAll ws => .forAll (ws.map witness)

def Lifts (E F : Setoid Pattern) : Prop :=
  ∀ {s t}, E.r s t → ∀ {u : Pattern}, s.eraseBinderMetadata = u.eraseBinderMetadata →
    ∃ v, F.r u v ∧ t.eraseBinderMetadata = v.eraseBinderMetadata

theorem lifts_eq : Lifts ⊥ ⊥ := by
  intro s t e u h
  change s = t at e
  exact ⟨u,rfl,e ▸ h⟩

theorem liftMember {α β : Type} {f : α → β} {xs ys : List α} (eq : xs.map f = ys.map f)
    {x} (mem : x ∈ xs) : ∃ y ∈ ys, f x = f y := by
  have found := List.mem_map_of_mem (f := f) mem
  rw [eq] at found
  obtain ⟨y,hit,h⟩ := List.mem_map.mp found
  exact ⟨y,hit,h.symm⟩

theorem liftSome {α β : Type} {f : α → β} {a b : Option α} (eq : a.map f = b.map f)
    {x} (found : a = some x) : ∃ y, b = some y ∧ f x = f y := by
  rw [found,Option.map_some] at eq
  obtain ⟨y,hit,h⟩ := Option.map_eq_some_iff.mp eq.symm
  exact ⟨y,hit,h.symm⟩

structure Simulation (env : RelationEnv) (l k : LanguageDef.Source) (E F : Setoid Pattern) : Prop where
  provider : Independent env
  rules : l.rewrites.map rule = k.rewrites.map rule
  equations : Lifts E F

variable {env : RelationEnv} {l k : LanguageDef.Source} {E F : Setoid Pattern}

theorem Lifts.tuple {xs ys zs : List Pattern} (h : Lifts E F)
    (pairs : List.Forall₂ E.r xs ys) (eq : BinderProjection.tuple xs = BinderProjection.tuple zs) :
    ∃ us, List.Forall₂ F.r zs us ∧ BinderProjection.tuple ys = BinderProjection.tuple us := by
  induction pairs generalizing zs with
  | nil => cases zs <;> first | exact ⟨[],.nil,rfl⟩ | contradiction
  | cons xy _ ih =>
    cases zs with
    | nil => contradiction
    | cons z zs =>
      obtain ⟨v₁,v₂⟩ := List.cons.inj eq
      obtain ⟨u,edge,value⟩ := h xy v₁
      obtain ⟨us,rest,values⟩ := ih v₂
      exact ⟨u::us,.cons edge rest,congrArg₂ List.cons value values⟩

theorem relation {f g : Frame} {bs cs out : Bindings} {args params : List Pattern} {n : String}
    (sim : Simulation env l k E F) (frameEq : frame f = frame g) (bindings : project bs = project cs)
    (inputs : tuple args = tuple params)
    (seen : PresentedQuery E env l bs n args out (some f)) :
    ∃ more, PresentedQuery F env k cs n params more (some g) ∧ project out = project more := by
  obtain ⟨ts,mem,us,eq,x,got,merged⟩ := seen
  have table : (Guard.provided (some f) env l bs n args).map tuple =
      (Guard.provided (some g) env k cs n params).map tuple := by
    rw [← provided sim.provider l k,← provided sim.provider k k,frameEq,bindings,inputs]
  obtain ⟨vs,mem',image⟩ := liftMember table mem
  obtain ⟨ws,view,answer⟩ := Lifts.tuple sim.equations eq image
  have read : (f.readFields bs 0 args us).map project = (g.readFields cs 0 params ws).map project := by
    unfold tuple at inputs answer
    rw [← fields,← fields,frameEq,bindings,inputs,answer]
  obtain ⟨y,ret,got'⟩ := liftMember read got
  have join : (mergeBindings bs x).map project = (mergeBindings cs y).map project := by
    rw [← (Fits.fields _ _ _ _ got).project_merge,
        ← (Fits.fields _ _ _ _ ret).project_merge,bindings,got']
  obtain ⟨w,ok,same⟩ := liftSome join merged
  exact ⟨w,⟨vs,mem',ws,view,y,ret,ok⟩,same⟩

theorem endpoints {p q : Premise} {s t : Pattern}
    (same : p.eraseBinderMetadata = q.eraseBinderMetadata) (h : stepEndpoints p = some (s,t)) :
    ∃ u v, stepEndpoints q = some (u,v) ∧
      s.eraseBinderMetadata = u.eraseBinderMetadata ∧ t.eraseBinderMetadata = v.eraseBinderMetadata := by
  cases p <;> cases q <;> simp only [Premise.eraseBinderMetadata, stepEndpoints,
    reduceCtorEq,Option.some.injEq,Prod.mk.injEq] at h same ⊢
  all_goals
    obtain ⟨rfl,rfl⟩ := h
    simp at same ⊢
    first | exact same | exact same.2.2

/-- A new proposal needs values only for the variables absent from the caller.
We can use the first witness for those entries. -/
theorem input {f g : Frame} {a c proposal : Bindings} {p q : Premise} {s u actual : Pattern}
    (hf : frame f = frame g) (ha : project a = project c)
    (hp : p.eraseBinderMetadata = q.eraseBinderMetadata) (hs : s.eraseBinderMetadata = u.eraseBinderMetadata)
    (moved : Inputs.schematic.request? f a (Inputs.schematic.level f p) s proposal = some actual) :
    ∃ other, Inputs.schematic.request? g c (Inputs.schematic.level g q) u proposal = some other ∧
      actual.eraseBinderMetadata = other.eraseBinderMetadata := by
  refine liftSome ?_ moved
  rw [← ask,← ask,← level f p,← level g q,hf,ha,hp,hs]

theorem outputAt {f g : Frame} {a c b m : Bindings} {p q : Premise} {s t u v x y : Pattern}
    (hf : frame f = frame g) (ha : project a = project c)
    (hp : p.eraseBinderMetadata = q.eraseBinderMetadata) (hs : s.eraseBinderMetadata = u.eraseBinderMetadata)
    (ht : t.eraseBinderMetadata = v.eraseBinderMetadata) (hx : x.eraseBinderMetadata = y.eraseBinderMetadata)
    (got : m ∈ Inputs.schematic.outputs f (Inputs.schematic.level f p) t x (Inputs.schematic.enter? a s b))
    (ok : Inputs.schematic.resolve? a s m b = some b) :
    ∃ n d, Inputs.schematic.resolve? c u n d = some d ∧
      Inputs.schematic.enter? c u b = Inputs.schematic.enter? c u d ∧
      n ∈ Inputs.schematic.outputs g (Inputs.schematic.level g q) v y (Inputs.schematic.enter? c u d) ∧
      project m = project n ∧ project b = project d := by
  have eq : (Inputs.schematic.outputs f (Inputs.schematic.level f p) t x
        (Inputs.schematic.enter? a s b)).map project =
      (Inputs.schematic.outputs g (Inputs.schematic.level g q) v y
        (Inputs.schematic.enter? c u b)).map project := by
    rw [← outputs,← outputs,← enter,← enter,← level f p,← level g q,hf,ha,hp,hs,ht,hx]
  obtain ⟨n,found,hn⟩ := liftMember eq got
  have done : (Inputs.schematic.resolve? a s m b).map project =
      (Inputs.schematic.resolve? c u n b).map project := by rw [← resolve,← resolve,ha,hs,hn]
  obtain ⟨d,hd,hb⟩ := liftSome done ok
  have same : Inputs.schematic.enter? c u b = Inputs.schematic.enter? c u d := by
    obtain ⟨known,entered,joined⟩ := Option.bind_eq_some_iff.mp hd
    exact entered.trans (ScopedInputs.recover (inputs := .schematic) entered joined).symm
  rw [same] at found
  exact ⟨n,d,by simpa only [Inputs.resolve?,← same] using hd,same,found,hn,hb⟩

#print axioms relation
#print axioms outputAt

end Mettapedia.GSLT.Compilation.Correctness.BinderProjection
