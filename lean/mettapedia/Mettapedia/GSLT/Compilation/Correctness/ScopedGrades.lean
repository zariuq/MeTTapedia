module

public import Mettapedia.GSLT.Compilation.Correctness.IndWeights
public import Mettapedia.GSLT.LanguageDef.GradedLanguageDef

/-!
# Authored grades on scoped Transform firings

Only a rule occurrence incurs its declared charge. Its address supplies
the declaration, even when distinct occurrences have equal endpoints.
Endpoint conversions can justify a use of the occurrence at another
representative. They create no additional outgoing weight.

Partial readings keep a missing declaration distinct from a written
zero. A free reading charges the monoid unit for the missing case.
The two readings agree on every declared occurrence exactly when the
grade table covers the rewrite list.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ScopedGrades

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (EquationPredicate)
open Mettapedia.GSLT.LanguageDef (GradedLanguageDef WeightedRuleDecl)
open IndExecution (Language)
open ScopedHistories (Instance Fired Source fired_iff written executed histories)
open Core.InteractionComposition (EventPath)
open ScopedWeights (Decoration Occurrence)
open WeightedAdequacy (WeightedSpan Formula)

variable {V : Type}

/-- What to do with a present site that lacks a grade. An absent site
is always unavailable. -/
inductive Missing (V : Type)
  | inert
  | charge (value : V)

def Missing.free [One V] : Missing V := .charge 1

def evaluate (p : Missing V) (x : Option V) : Option V :=
  match x, p with
  | some v, _ => some v
  | none, .charge amount => some amount
  | none, .inert => none

variable (G : GradedLanguageDef V) (policy : Missing V)

def lookup (i : Nat) : Option V :=
  G.rewrites[i]?.bind (fun rule => evaluate policy (G.ruleGrade? rule))

theorem absent {i : Nat} (h : G.rewrites[i]? = none) : lookup G policy i = none := by
  simp [lookup,h]

theorem specified {i : Nat} {r : RewriteRule} {v : V}
    (h : G.rewrites[i]? = some r) (g : G.ruleGrade? r = some v) :
    lookup G policy i = some v := by
  simp [lookup,h,g,evaluate]

theorem ungraded {i : Nat} {r : RewriteRule} (h : G.rewrites[i]? = some r)
    (g : G.ruleGrade? r = none) (v : V) :
    lookup G .inert i = none ∧ lookup G (.charge v) i = some v := by
  simp [lookup,h,g,evaluate]

theorem free_at [One V] {i : Nat} {r : RewriteRule} (h : G.rewrites[i]? = some r) :
    lookup G .free i = some (G.freeRuleGrade r) := by
  cases g : G.ruleGrade? r <;>
    simp [lookup,Missing.free,h,GradedLanguageDef.freeRuleGrade,g,evaluate]

theorem covers_iff (defaultCost : V) :
    G.Covers ↔ lookup G .inert = lookup G (.charge defaultCost) := by
  constructor
  · intro cover
    funext i
    cases h : G.rewrites[i]? with
    | none => simp [lookup,h]
    | some r =>
      obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (cover r (List.mem_of_getElem? h))
      exact (specified G _ h hv).trans (specified G _ h hv).symm
  · intro eq r hr
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hr
    cases hg : G.ruleGrade? r with
    | some v => rfl
    | none =>
      obtain ⟨a,b⟩ := ungraded G hi hg defaultCost
      have impossible := congrFun eq i
      rw [a,b] at impossible
      contradiction

/-- The order and multiplicity of the interactions are observable. -/
def charges (sites : List Nat) := sites.mapM (lookup G policy)

/-- Missing evidence identifies an actual used site. -/
theorem charges_none_iff (sites : List Nat) :
    charges G policy sites = none ↔ ∃ i ∈ sites, lookup G policy i = none := by
  induction sites with
  | nil => simp [charges]
  | cons i rest ih =>
    cases h : lookup G policy i with
    | none =>
      constructor
      · exact fun _ => ⟨i,List.mem_cons_self,h⟩
      · intro _
        simp [charges,h]
    | some v =>
      have eq : charges G policy (i :: rest) = none ↔ charges G policy rest = none := by
        unfold charges
        rw [List.mapM_cons,h]
        cases rest.mapM (lookup G policy) <;> simp
      rw [eq,ih]
      constructor
      · rintro ⟨j,hj,hg⟩
        exact ⟨j,List.mem_cons_of_mem _ hj,hg⟩
      · rintro ⟨j,hj,hg⟩
        rcases List.mem_cons.mp hj with rfl | hj
        · rw [h] at hg
          contradiction
        · exact ⟨j,hj,hg⟩

theorem charges_append {a b : List Nat} {u v : List V}
    (hu : charges G policy a = some u) (hv : charges G policy b = some v) :
    charges G policy (a ++ b) = some (u ++ v) := by
  unfold charges at *
  rw [List.mapM_append,hu,hv]
  rfl

def cost [Monoid V] (sites : List Nat) :=
  (charges G policy sites).map List.prod

theorem cost_append [Monoid V] (a b : List Nat) :
    cost G policy (a ++ b) = (cost G policy a).bind fun u =>
      (cost G policy b).map fun v => u * v := by
  unfold cost charges
  rw [List.mapM_append]
  cases a.mapM (lookup G policy) <;> cases b.mapM (lookup G policy) <;> simp

section Scoped

variable (A : Language) (weights : List (WeightedRuleDecl V))

def authored : GradedLanguageDef V := ⟨A.stage.language,weights⟩

private theorem reads_occurrence {env : Engine.RelationEnv} {L : LanguageDef.Source}
    {x i initial premises y p}
    (h : StepValid env L x (.rule i initial premises) y p) :
    ∃ r, L.rewrites[i]? = some r := by
  cases h with
  | rule site | equationalRule site | presentedRule site => exact ⟨_,site⟩

theorem declared {i x y e} (h : Fired A i x y e) :
    ∃ r, A.stage.language.rewrites[i]? = some r :=
  reads_occurrence ((fired_iff A i x y e).mp h).2.1

theorem on_history {x y : Pattern} (p : EventPath (executed A) x y) :
    ∀ i : Nat, i ∈ p.sites _ → ∃ r, A.stage.language.rewrites[i]? = some r := by
  refine EventPath.rec (presentation := executed A)
    (motive := fun _ _ q => ∀ i : Nat, i ∈ q.sites _ → ∃ r, A.stage.language.rewrites[i]? = some r)
    (fun _ => ?_) (fun event rest ih => ?_) p
  · intro _ h
    cases h
  · intro i hi
    rcases List.mem_cons.mp hi with rfl | m
    · exact declared A event.property
    · exact ih i m

/-- If a run cannot be charged under the inert policy, the fault lies
at a cited declaration that has no weight in the authored language. -/
theorem missing_iff {x y : Pattern} (p : EventPath (executed A) x y) :
    charges (authored A weights) .inert (p.sites _) = none ↔
      ∃ i : Nat, i ∈ p.sites _ ∧ ∃ r, A.stage.language.rewrites[i]? = some r ∧
        (authored A weights).ruleGrade? r = none := by
  erw [charges_none_iff]
  refine exists_congr fun i => ?_
  refine and_congr_right fun hi => ?_
  obtain ⟨r,hr⟩ := on_history A p i hi
  change (authored A weights).rewrites[i]? = _ at hr
  rw [lookup,hr,Option.bind_some]
  constructor
  · intro h
    refine ⟨r,hr,?_⟩
    cases g : (authored A weights).ruleGrade? r with
    | none => rfl
    | some v => rw [g] at h; contradiction
  · rintro ⟨s,hs,g⟩
    have eq : r = s := Option.some.inj (hr.symm.trans hs)
    subst s
    rw [g]
    rfl

theorem chargeable {x y : Pattern} (p : EventPath (executed A) x y)
    (cover : (authored A weights).Covers) :
    ∃ values, charges (authored A weights) .inert (p.sites _) = some values := by
  apply Option.isSome_iff_exists.mp
  apply Option.isSome_iff_ne_none.mpr
  intro missing
  obtain ⟨_,_,r,atSite,none⟩ := (missing_iff A weights p).mp missing
  have known := cover r (List.mem_of_getElem? atSite)
  rw [none] at known
  contradiction

/-- Every checked run carries precisely the charge sequence of its
source history, including any genuinely missing entry. -/
theorem history_charges {x y : Pattern} (p : EventPath (written A) x y) :
    charges (authored A weights) policy ((histories A x y p).sites _) =
      charges (authored A weights) policy (p.sites _) := by
  rw [ScopedHistories.history_sites]

theorem history_cost [Monoid V] {x y : Pattern} (p : EventPath (written A) x y) :
    cost (authored A weights) policy ((histories A x y p).sites _) =
      cost (authored A weights) policy (p.sites _) := by
  rw [ScopedHistories.history_sites]

/-- Every successful charge sequence on the compiled side is attained
on the source side with the same endpoints, and conversely. -/
theorem charged_iff {x y : Pattern} (values : List V) :
    (∃ p : EventPath (executed A) x y,
      charges (authored A weights) policy (p.sites _) = some values) ↔
    ∃ p : EventPath (written A) x y,
      charges (authored A weights) policy (p.sites _) = some values := by
  constructor
  · rintro ⟨q,h⟩
    obtain ⟨p,rfl⟩ := (histories A x y).surjective q
    exact ⟨p,(history_charges policy A weights p).symm.trans h⟩
  · rintro ⟨p,h⟩
    exact ⟨histories A x y p,(history_charges policy A weights p).trans h⟩

end Scoped

section Observation

variable {Atom Label Θ : Type} (A : Language) (weights : List (WeightedRuleDecl V))
  (atoms : Atom → EquationPredicate A.stage.source) (labels : Nat → Instance → Label)

/-- The enabledness test precedes the weight projection. A zero
coefficient is observable as an available event, unlike an absent site. -/
def observation [Zero V] : Decoration A Atom Label V where
  atom := atoms
  label := labels
  weight i _ := (lookup (authored A weights) policy i).getD 0
  outputs := .contractum (fun i _ => (lookup (authored A weights) policy i).isSome)

variable [Zero V]

theorem observed_iff {i : Nat} {x y : Pattern} {e : Instance} :
    (observation policy A weights atoms labels).observed (Fired A) i x y e ↔
      Source A i x y e ∧ y = e.contractum ∧
        ∃ v, lookup (authored A weights) policy i = some v := by
  exact and_congr (fired_iff A i x y e) (and_congr Iff.rfl Option.isSome_iff_exists)

/-- Quotienting the output spelling creates no new weight. -/
theorem once {i x y e} {v : V} (h : Fired A i x y e)
    (active : lookup (authored A weights) policy i = some v) :
    ∃! z, (observation policy A weights atoms labels).observed (Fired A) i x z e ∧
      (observation policy A weights atoms labels).weight i e = v := by
  refine ⟨e.contractum,⟨?_,?_⟩,fun z hz => hz.1.2.1⟩
  · have s := (fired_iff A i x y e).mp h
    exact (observed_iff policy A weights atoms labels).mpr
      ⟨⟨s.1,s.2.1,A.stage.source.equations.iseqv.refl _⟩,rfl,v,active⟩
  · exact show (lookup _ _ _).getD 0 = v by rw [active]; rfl

theorem omitted {i : Nat} (missing : lookup (authored A weights) policy i = none)
    (x y : Pattern) (e : Instance) :
    ¬ (observation policy A weights atoms labels).observed (Fired A) i x y e := by
  intro h
  obtain ⟨_,_,v,hv⟩ := (observed_iff policy A weights atoms labels).mp h
  rw [missing] at hv
  contradiction

theorem covered (defaultCost : V) (h : (authored A weights).Covers) :
    observation .inert A weights atoms labels =
      observation (.charge defaultCost) A weights atoms labels := by
  unfold observation
  rw [(covers_iff _ _).mp h]

end Observation


section Support

open WeightedAdequacy (supportTest)
open Mettapedia.CategoryTheory (IndDiagram)
open IndexedOperational.OperationalColimits (theory)
open ScopedMaps.Forward (atStage data system)
open _root_.CategoryTheory

variable [AddCommMonoid V]

/-- A nonzero charge attached to a valid source occurrence. -/
def Enabled (A : Language) (weights : List (WeightedRuleDecl V)) (x : Pattern) : Prop :=
  ∃ i e v, Source A i x e.contractum e ∧
    lookup (authored A weights) policy i = some v ∧ v ≠ 0

def test (A : Language) (weights : List (WeightedRuleDecl V)) : Decoration A Empty Unit V :=
  observation policy A weights Empty.elim (fun _ _ => ())

abbrev positive : Formula Empty Unit Unit := .test () () .top

theorem positive_iff (A : Language) (weights : List (WeightedRuleDecl V)) (x : Pattern) :
    (test policy A weights).computed.sat supportTest positive x ↔ Enabled policy A weights x := by
  let d := test policy A weights
  change d.computed.Reaches supportTest () x (d.computed.sat supportTest .top) () ↔ _
  erw [d.computed.reaches_supportTest_iff]
  constructor
  · rintro ⟨⟨⟨a,b,i,e⟩,h⟩,_,hx,_,nz⟩
    change a = x at hx
    subst a
    obtain ⟨s,rfl,v,hv⟩ := (observed_iff policy A weights Empty.elim (fun _ _ => ())
      (Atom := Empty) (i := i) (x := x) (y := b) (e := e)).mp h
    change (lookup (authored A weights) policy i).getD 0 ≠ 0 at nz
    rw [hv] at nz
    exact ⟨i,e,v,s,hv,nz⟩
  · rintro ⟨i,e,v,h,hv,nz⟩
    have admitted := (observed_iff policy A weights Empty.elim (fun _ _ => ())
      (Atom := Empty)).mpr ⟨h,rfl,v,hv⟩
    refine ⟨⟨⟨x,e.contractum,i,e⟩,admitted⟩,rfl,rfl,trivial,?_⟩
    change (lookup (authored A weights) policy i).getD 0 ≠ 0
    rw [hv]
    exact nz


theorem enabled_free_iff (A : Language) (x : Pattern) :
    Enabled (.free (V := ℕ)) A [] x ↔ (ScopedObservations.steps A).IsRedex x := by
  constructor
  · rintro ⟨i,e,v,source,_,_⟩
    exact ⟨_,ScopedHistories.fired_step A ((fired_iff _ _ _ _ _).mpr source)⟩
  · rintro ⟨y,h⟩
    obtain ⟨⟨i,e⟩⟩ := ScopedHistories.complete_execution A h
    obtain ⟨r,hr⟩ := declared A e.property
    have read := (fired_iff _ _ _ _ _).mp e.property
    refine ⟨i,e.val,1,⟨read.1, read.2.1, A.stage.source.equations.iseqv.refl _⟩,?_,one_ne_zero⟩
    exact (free_at (authored A []) hr).trans
      (congrArg some ((authored A []).freeRuleGrade_of_no_weights rfl r))


/-- Which source-level condition allows this observation on a growing
family? A new declaration may enable a charge at an old representative,
so one-way preservation of positive answers does not suffice. -/
theorem support_descends_iff (X : IndDiagram ScopedMaps.Forward.Language)
    (weights : X.I → List (WeightedRuleDecl V)) :
    (∃! Q : EquationPredicate (theory (system X)), ∀ i x,
      Q.val (atStage X i x) ↔ Enabled policy (data (X.F.obj i)) (weights i) x) ↔
      ∀ {i j : X.I} (f : i ⟶ j) x,
        Enabled policy (data (X.F.obj i)) (weights i) x ↔
          Enabled policy (data (X.F.obj j)) (weights j) ((X.F.map f).hom.mapTerm x) := by
  have active (A : Language) (w : List (WeightedRuleDecl V)) : Enabled policy A w =
      (test policy A w).computed.sat supportTest positive :=
    funext fun x => propext (positive_iff policy A w x).symm
  simp only [active]
  exact IndWeights.descends_iff supportTest X
    (fun i => test policy (data (X.F.obj i)) (weights i)) positive

end Support

end Mettapedia.GSLT.Compilation.Correctness.ScopedGrades
