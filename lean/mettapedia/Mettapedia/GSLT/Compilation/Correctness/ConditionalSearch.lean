module

public import Mettapedia.GSLT.Compilation.Correctness.ConditionalExecution
public import Mettapedia.GSLT.Compilation.Correctness.EffectivePaths

/-!
# Enumerating higher-order computations with recursive conditions

Each finite search calls the compiled tests at a finite level of the
equation theory. The conditions may use all representatives found at
the preceding level. Both the level and the local search depth grow.
No decidability hypothesis on equality, finiteness of an equation class,
or uniform bound on the number of calls is needed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ConditionalSearch

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Control.FairOccurrenceEnumeration (Enumerates boundedEndpoints endpoints_enumerate)
open Hosting.Premises.CallReturn
open Enumeration (bodyAnswers)
open EquationFirings (Reading)
open PathsModulo (Library)
open ScopedPatterns (build useBindings)
open ScopedPremiseCorrespondence (Response)
open ScopedPremiseCorrespondence.ToTransform
open ScopedSearch (Supply)
open ConditionalClosure (Theory)
open ConditionalExecution (fires)
open Mettapedia.GSLT.LanguageDef.EquationSemantics (closedRoot extendClosed)
open EquationSearch (Stream Covers initial covered both mem_replaceAt)
open scoped EquationSearch

variable {size : Nat} {T : Theory} {supply : Supply}
  (cover : ∀ t, Enumerates (fun n => supply n t) (T.r t))
  (image : Image size)

def finish (supply : Supply) (n : Nat) (tests : List Test) (initial : Bindings) : List Bindings :=
  (bodyAnswers (fun q => ScopedSearch.level image supply n (.inr q))
    (CallFirings.visit perform tests initial fun _ final => .yield (.inr final))).filterMap Sum.getRight?

include cover in
theorem finished (tests : List Test) (ini : Bindings) :
    Enumerates (fun n => finish image supply n tests ini) (ConditionalExecution.finish T image tests ini) := by
  let k := CallFirings.visit perform tests ini fun _ f => .yield (.inr f)
  let A := CallFirings.Returns (CallConversion.compile T image)
  have every := ScopedSearch.returns cover image
  constructor
  · intro n final mem
    obtain ⟨v,h,r⟩ := List.mem_filterMap.mp mem
    cases v with
    | inl => cases r
    | inr bs =>
      cases r
      exact ScopedSearch.body_sound A _ (fun q v => (every q).sound n v) k _ h
  · intro final valid
    have sound : A ≤ ScopedSearch.Eventually (ScopedSearch.level image supply) :=
      fun q v h => (every q).complete v h
    obtain ⟨m,hit⟩ := ScopedSearch.body_complete (ScopedSearch.level image supply) k (.inr final)
      (Body.holdsIn_mono sound _ _ valid)
    exact ⟨m, fun n le => List.mem_filterMap.mpr ⟨_,hit n le,rfl⟩⟩

def outputs (supply : Supply) (n d : Nat) (s : Pattern) : Reading → List Pattern
  | .disabled => []
  | .ordinary left tests right =>
      (ScopedPatterns.run left s).flatMap fun bs =>
        (finish image supply n tests bs).filterMap fun f => build (useBindings f) right
  | .scoped left tests right =>
      if s.isWellScopedAt d then
        (EquationPatterns.collect d [] left s).flatMap fun captured =>
          let assignments := if tests.isEmpty then [captured] else
            (finish image supply n tests (closedRoot captured)).map (extendClosed d captured)
          (assignments.filterMap (EquationPatterns.instantiate right d)).filter fun t =>
            t.isWellScopedAt d
      else []

include cover in
theorem outputs_exact (d : Nat) (s : Pattern) (reading : Reading) :
    Enumerates (fun n => outputs image supply n d s reading)
      (fun t => fires T image d s t reading) := by
  cases reading with
  | disabled => exact ⟨fun _ _ h => False.elim (List.not_mem_nil h), fun _ h => False.elim h⟩
  | ordinary left tests right =>
    constructor
    · intro n t mem
      obtain ⟨a,m,other⟩ := List.mem_flatMap.mp mem
      obtain ⟨b,h,e⟩ := List.mem_filterMap.mp other
      exact ⟨a,m,b,(finished cover image tests a).sound n b h,e⟩
    · rintro t ⟨a,m,b,h,e⟩
      obtain ⟨k,all⟩ := (finished cover image tests a).complete b h
      exact ⟨k,fun n le => List.mem_flatMap.mpr ⟨a,m,List.mem_filterMap.mpr ⟨b,all n le,e⟩⟩⟩
  | «scoped» left tests right =>
    by_cases well : s.isWellScopedAt d = true
    · constructor
      · intro n t mem
        simp only [outputs,well,ite_true,List.mem_flatMap,List.mem_filter,List.mem_filterMap] at mem
        obtain ⟨cap,m,⟨a,choice,out⟩,valid⟩ := mem
        refine ⟨well,valid,cap,m,a,?_,out⟩
        split at choice
        next empty => rw [ite_eq_left empty]; exact List.mem_singleton.mp choice
        next nonempty =>
          rw [ite_eq_right nonempty]
          obtain ⟨g,f,e⟩ := List.mem_map.mp choice
          exact ⟨g,(finished cover image tests _).sound n _ f,e.symm⟩
      · rintro t ⟨_,valid,cap,m,a,choice,out⟩
        simp only [outputs,well,ite_true,List.mem_flatMap,List.mem_filter,List.mem_filterMap]
        split at choice
        next empty =>
          simp only [empty,ite_true,List.mem_singleton]
          exact ⟨0,fun _ _ => ⟨cap,m,⟨a,choice,out⟩,valid⟩⟩
        next nonempty =>
          obtain ⟨g,h,e⟩ := choice
          obtain ⟨k,all⟩ := (finished cover image tests _).complete g h
          simp only [ite_eq_right nonempty,List.mem_map]
          exact ⟨k,fun n le => ⟨cap,m,⟨a,⟨g,all n le,e.symm⟩,out⟩,valid⟩⟩
    · constructor
      · intro n t h
        simp [outputs,well] at h
      · intro t h
        exact False.elim (well h.1)

#print axioms outputs_exact

open ScopedEquationExecution (Orientation)
open ConditionalExecution (root edge layer)

variable (lib : Library size) (hints : List Pattern) (structural : Stream)

/-- Try both sides as matchers. A successful instance may subsequently
be traversed backwards even when only one side determines its variables. -/
def pairs (supply : Supply) (n : Nat) : List (Pattern × Pattern) :=
  structural n ++ lib.laws.flatMap fun law =>
    [Orientation.forward,.reverse].flatMap fun dir =>
      (List.range (n+1)).flatMap fun d =>
        (hints ++ initial Pattern n).flatMap fun x =>
          (outputs lib.image supply n d x (law.atSide dir)).map (x, ·)

variable (laws : Covers structural lib.structural)

include laws cover in
theorem pairs_exact : Covers (pairs lib hints structural supply) (root T lib) := by
  constructor
  · intro n p mem
    rcases List.mem_append.mp mem with prim | given
    · exact .inl (laws.sound n p prim)
    simp only [List.mem_flatMap,List.mem_map] at given
    obtain ⟨law,m,dir,_,d,_,x,_,y,hit,rfl⟩ := given
    exact .inr ⟨law,m,dir,d,(outputs_exact cover _ _ _ _).sound n y hit⟩
  · rintro ⟨x,y⟩ (prim | ⟨law,m,dir,d,valid⟩)
    · obtain ⟨n,h⟩ := laws.complete (x,y) prim
      exact ⟨n,fun b hb => List.mem_append.mpr (.inl (h b hb))⟩
    obtain ⟨k,all⟩ := (outputs_exact cover lib.image d x (law.atSide dir)).complete y valid
    refine ⟨max (max k d) (Encodable.encode x),fun n le => List.mem_append.mpr (.inr ?_)⟩
    simp only [List.mem_flatMap,List.mem_map]
    exact ⟨law,m,dir,by cases dir <;> simp,d,List.mem_range.mpr (by omega),
      x,List.mem_append.mpr (.inr (covered x (by omega))),y,all n (by omega),rfl⟩

def travel (T : Theory) (x y : Pattern) := edge T lib x y ∨ edge T lib y x

include laws cover in
theorem travel_exact (x : Pattern) :
    Enumerates (fun n => both (pairs lib hints structural supply) n x) (travel lib T x) := by
  have found := pairs_exact cover lib hints structural laws
  constructor
  · intro n y mem
    obtain ⟨⟨a,b⟩,seen,step⟩ := List.mem_flatMap.mp mem
    rcases List.mem_append.mp step with f | r
    · obtain ⟨c,left,right⟩ := (mem_replaceAt x y a b).mp f
      exact .inl ⟨c,a,b,left,right,found.sound n _ seen⟩
    · obtain ⟨c,right,left⟩ := (mem_replaceAt x y b a).mp r
      exact .inr ⟨c,a,b,left,right,found.sound n _ seen⟩
  · rintro y (⟨c,a,b,left,right,ok⟩ | ⟨c,a,b,left,right,ok⟩)
    · obtain ⟨n,all⟩ := found.complete (a,b) ok
      exact ⟨n,fun k le => List.mem_flatMap.mpr ⟨(a,b),all k le,List.mem_append.mpr
        (.inl ((mem_replaceAt x y a b).mpr ⟨c,left,right⟩))⟩⟩
    · obtain ⟨n,all⟩ := found.complete (a,b) ok
      exact ⟨n,fun k le => List.mem_flatMap.mpr ⟨(a,b),all k le,List.mem_append.mpr
        (.inr ((mem_replaceAt x y b a).mpr ⟨c,right,left⟩))⟩⟩

theorem travel_iff (x y : Pattern) :
    Relation.ReflTransGen (travel lib T) x y ↔ Relation.EqvGen (edge T lib) x y := by
  constructor
  · intro p
    induction p with
    | refl => exact .refl _
    | tail _ e ih =>
      apply Relation.EqvGen.trans _ _ _ ih
      exact e.elim (fun h => .rel _ _ h) fun h => .symm _ _ (.rel _ _ h)
  · intro p
    induction p with
    | rel _ _ h => exact .single (.inl h)
    | refl => exact .refl
    | trans _ _ _ _ _ ih jk => exact ih.trans jk
    | symm _ _ forward ih =>
      clear forward
      induction ih with
      | refl => exact .refl
      | tail _ e back => exact .head e.symm back

def atLevel : Nat → Supply
  | 0 => fun _ x => [x]
  | k+1 => boundedEndpoints (both (pairs lib hints structural (atLevel k)))

include laws in
theorem level_exact (k : Nat) :
    ∀ x, Enumerates (fun n => atLevel lib hints structural k n x) ((layer lib k).r x) := by
  induction k with
  | zero =>
    intro x
    exact ⟨fun _ _ h => (List.mem_singleton.mp h).symm,
      fun y eq => ⟨0,fun _ _ => List.mem_singleton.mpr (Eq.symm eq)⟩⟩
  | succ k ih =>
    intro x
    have e := endpoints_enumerate (travel_exact ih lib hints structural laws) x
    exact ⟨fun b y h => (travel_iff (T := layer lib k) lib x y).mp (e.sound b y h),
      fun y h => e.complete y ((travel_iff (T := layer lib k) lib x y).mpr h)⟩

/-- Increase the nesting level and the local allowance together.
Every fixed level receives arbitrarily much work. -/
def presentations (n : Nat) (x : Pattern) :=
  (List.range (n+1)).flatMap fun k => atLevel lib hints structural k n x

include laws in
theorem presentations_exact (x : Pattern) :
    Enumerates (fun n => presentations lib hints structural n x) (ConditionalExecution.conversion lib x) := by
  constructor
  · intro n y h
    obtain ⟨k,_,hit⟩ := List.mem_flatMap.mp h
    exact ⟨k,(level_exact lib hints structural laws k x).sound n y hit⟩
  · rintro y ⟨k,valid⟩
    obtain ⟨m,all⟩ := (level_exact lib hints structural laws k x).complete y valid
    exact ⟨max m k, fun n le =>
      List.mem_flatMap.mpr ⟨k,List.mem_range.mpr (by omega),all n (by omega)⟩⟩

#print axioms presentations_exact

open ConditionalClosure (equality)
open FilteredExecution (Reading)
open Mettapedia.GSLT.IndexedOperational

variable (env : Engine.RelationEnv) (lang : LanguageDef)
  (mode : FilteredExecution.Reading)

def policy : InternalBoundaryPolicy :=
  match mode with
  | .presentation => .presentation
  | .equational => .equational (equality env lang)

/-- The equation theory is independent of the outer rewrite observation. -/
abbrev source : GSLT where
  Term := Pattern
  equations := equality env lang
  rewrites x y := ∃ a b, (equality env lang).r x a ∧
    StepWith (policy env lang mode) env lang a b ∧ (equality env lang).r b y
  rewrites_resp_left := by
    rintro a b t same ⟨redex, target, first, step, last⟩
    have e := (equality env lang).iseqv
    exact ⟨t, ⟨redex,target,e.trans (e.symm same) first,step,last⟩,e.refl _⟩
  rewrites_resp_right := by
    rintro a b c ⟨redex,target,first,step,last⟩ same
    exact ⟨redex,target,first,step,(equality env lang).iseqv.trans last same⟩

/-- All schedules here consume the same compiled declaration vector.
Bare steps can use the literal or equational interpreter. -/
def representatives : Supply :=
  presentations (PathsModulo.compile env lang) hints (CollectionSearch.instances lang)

theorem representatives_exact (x : Pattern) :
    Enumerates (fun n => representatives hints env lang n x) ((equality env lang).r x) := by
  have hits := presentations_exact (PathsModulo.compile env lang) hints _
    (CollectionSearch.covers lang) x
  exact ⟨fun n y h => (ConditionalExecution.conversion_iff env lang x y).mp (hits.sound n y h),
    fun y h => hits.complete y ((ConditionalExecution.conversion_iff env lang x y).mpr h)⟩

def contractions : Supply :=
  match mode with
  | .presentation => ScopedSearch.literal (PathsModulo.compile env lang).image
  | .equational => ScopedSearch.endpoints (PathsModulo.compile env lang).image
      (representatives hints env lang)

theorem contractions_exact (x : Pattern) :
    Enumerates (fun n => contractions hints env lang mode n x)
      (StepWith (policy env lang mode) env lang x) := by
  cases mode with
  | presentation => exact ScopedSearch.literal_enumerate env lang x
  | equational =>
    have hits := ScopedSearch.endpoints_enumerate (representatives_exact hints env lang)
      (translate env lang) x
    have eq := CallConversion.returns_iff_step (equality env lang) env lang x
    exact ⟨fun n y h => (eq y).mp (hits.sound n y h), fun y h => hits.complete y ((eq y).mpr h)⟩

def steps (n : Nat) (x : Pattern) :=
  (representatives hints env lang n x).flatMap fun a =>
    (contractions hints env lang mode n a).flatMap (representatives hints env lang n)

theorem steps_exact (x : Pattern) :
    Enumerates (fun n => steps hints env lang mode n x) ((source env lang mode).Step x) := by
  constructor
  · intro n y h
    obtain ⟨a,ma,cont⟩ := List.mem_flatMap.mp h
    obtain ⟨b,mb,post⟩ := List.mem_flatMap.mp cont
    exact ⟨a,b,(representatives_exact hints env lang x).sound n a ma,
      (contractions_exact hints env lang mode a).sound n b mb,
      (representatives_exact hints env lang b).sound n y post⟩
  · rintro y ⟨a,b,pre,fire,post⟩
    obtain ⟨i,u⟩ := (representatives_exact hints env lang x).complete a pre
    obtain ⟨j,v⟩ := (contractions_exact hints env lang mode a).complete b fire
    obtain ⟨k,w⟩ := (representatives_exact hints env lang b).complete y post
    exact ⟨max (max i j) k,fun n le => List.mem_flatMap.mpr ⟨a,u n (by omega),
      List.mem_flatMap.mpr ⟨b,v n (by omega),w n (by omega)⟩⟩⟩

def paths (n : Nat) (x : Pattern) :=
  (boundedEndpoints (steps hints env lang mode) n x).flatMap (representatives hints env lang n)

theorem paths_exact (x : Pattern) :
    Enumerates (fun n => paths hints env lang mode n x) ((source env lang mode).closure.Step x) := by
  let S := source env lang mode
  have reaches := endpoints_enumerate (step := S.Step)
    (next := steps hints env lang mode) (steps_exact hints env lang mode) x
  constructor
  · intro n y h
    obtain ⟨a,ma,rest⟩ := List.mem_flatMap.mp h
    refine ⟨a,?_,(representatives_exact hints env lang a).sound n y rest⟩
    have p := reaches.sound n a ma
    clear ma rest
    induction p with
    | refl => exact .refl _
    | tail _ e ih => exact PathsModulo.snoc ih e
  · rintro y ⟨a,p,post⟩
    have r : Relation.ReflTransGen S.Step x a :=
      GSLT.MultiStep.rec (S := S)
        (motive := fun a b _ => Relation.ReflTransGen S.Step a b)
        (fun _ => .refl) (fun e _ ih => .head e ih) p
    obtain ⟨i,u⟩ := reaches.complete a r
    obtain ⟨j,v⟩ := (representatives_exact hints env lang a).complete y post
    exact ⟨max i j,fun n le => List.mem_flatMap.mpr ⟨a,u n (by omega),v n (by omega)⟩⟩

/-- Plug into common-stage path and OSLF observation search. -/
def search : EffectivePaths.Search (source env lang mode).closure :=
  EffectivePaths.ofClosure _ (paths hints env lang mode) (paths_exact hints env lang mode)

#print axioms representatives_exact
#print axioms steps_exact
#print axioms paths_exact
#print axioms search

end Mettapedia.GSLT.Compilation.Correctness.ConditionalSearch
