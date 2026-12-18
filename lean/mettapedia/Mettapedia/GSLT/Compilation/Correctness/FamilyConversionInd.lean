module

public import Mettapedia.GSLT.Compilation.Correctness.FamilyConversionGraph
public import Mettapedia.GSLT.Compilation.Correctness.AuthoredCoverage

/-!
# Checked conversions and firings in a filtered language

A finite network has one receiving stage and one declaration table
at each sufficiently large level. Only visited declarations need a
reading. Coverage of the entire table has its separate criterion.

The transported history keeps the central proof at each step. Lifting
an arbitrary extra step of the receiver up to endpoint conversion is
a stronger condition. It gives the corresponding modal and infinite
observations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation.Family.Conversion

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (canonical realize ι_realize Represents mapDiagram mapHom)
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (EquationPredicate semanticDiamond semanticReach semanticBox)
open ContextualReduction (Judgment)
open IndexedOperational (EventSpan allNext mustReach)
open IndexedOperational.OperationalColimits (inject transport transport_inject simultaneous project
  Equivalent Reduction Term StageTerm)
open EventualCoverage (Witnesses)
open ResolvedEquations (Tables level)
open TypedFirings (visits)

variable {A : Stage}

/-- One fixed support suffices in every larger table, including
tables that reorder, repeat or introduce more uses at an ordinal. -/
theorem finite_support {j : Judgment} {s : Pattern} {x : Record A} (ok : Observed A j s x) :
    ∃ D : Table A, ∀ E, D.Included E → Executed A j s x E := by
  obtain ⟨ta,tb,⟨B,pre⟩,⟨C,post⟩,tr,data⟩ := ok
  let D := B.join C
  let K : Table A := ⟨[],visits tr⟩
  refine ⟨D.join K,fun E inside => ?_⟩
  have grow := inside.conversion A.provider
  have both := (D.left K).conversion A.provider
  have left := grow _ _ (both _ _ ((B.left C).conversion A.provider _ _ pre))
  have right := grow _ _ (both _ _ ((B.right C).conversion A.provider _ _ post))
  have ran := TypedFirings.issue tr
  obtain ⟨w,step,back,trace⟩ := DeclarationFamilies.replay A.family.source.literals A.family.reading
    ran E (fun _ h => inside.2 ((D.right K).2 h))
  exact ⟨ta,tb,(ConditionalExecution.conversion_iff ..).mpr left,
    (ConditionalExecution.conversion_iff ..).mpr right,_,w,trace,back,data,ran,
    fun select => (ScopedContexts.fires_iff _ _ .presentation select _ _ _).mpr
      ((checkStep_eq_some_iff ..).mp step)⟩

def confirmed (x y : Point A) (z : Record A) (n : ℕ) :=
  scope x y ∧ z.target = y.val.term ∧
  z ∈ answers A (ask x y) x.val.term n ∧
  (replay A (ask x y) x.val.term z).run n ∧
  Executed A (ask x y) x.val.term z (level A.family.source.literals A.family.reading n)

structure Receipt (x y : Point A) where
  record : Record A
  bound : ℕ
  persists : ∀ n ≥ bound, confirmed x y record n

theorem receipt_iff (x y : Point A) :
    Nonempty (Receipt x y) ↔ (theory root .program A).Step x y := by
  rw [root_iff]
  constructor
  · rintro ⟨r⟩
    obtain ⟨sc,last,_,_,run⟩ := r.persists r.bound le_rfl
    exact ⟨sc,r.record,last,ResolvedSteps.reflected _ _ _ _ _ _ _ _ run⟩
  · rintro ⟨sc,z,last,ok⟩
    obtain ⟨D,all⟩ := finite_support ok
    obtain ⟨k,large⟩ := ResolvedEquations.sufficient _ _ D
    obtain ⟨m,search⟩ := observed_iff.mp ok
    refine ⟨⟨z,max k m,fun n le => ?_⟩⟩
    obtain ⟨found,seen⟩ := search n ((Nat.le_max_right ..).trans le)
    exact ⟨sc,last,found,seen,all _ (large n ((Nat.le_max_left ..).trans le))⟩

structure Change (x y : Point A) where
  context : scope x y
  sort : x.val.sort = y.val.sort
  table : Table A
  proof : ConditionalExecution.conversion (ScopedContexts.compile A.provider table.language)
    x.val.term y.val.term

theorem change_iff (x y : Point A) : Nonempty (Change x y) ↔ same x y :=
  ⟨fun ⟨r⟩ => ⟨r.context,r.sort,r.table,(ConditionalExecution.conversion_iff ..).mp r.proof⟩,
    fun ⟨sc,sort,B,h⟩ => ⟨⟨sc,sort,B,(ConditionalExecution.conversion_iff ..).mpr h⟩⟩⟩

abbrev program := system root .program

def witnesses : Witnesses program where
  steps A := ⟨Receipt (A := A.obj),receipt_iff⟩
  Conversion A := Change (A := A.obj)
  converts _ := change_iff

universe u v

section Batch

variable {E : Type u} [Finite E]

theorem together (x y : E → Point A) :
    (∀ e, (theory root .program A).Step (x e) (y e)) ↔
      ∃ (zs : E → Record A) (k : ℕ), ∀ n ≥ k, ∀ e, confirmed (x e) (y e) (zs e) n := by
  constructor
  · intro valid
    let r := fun e => Classical.choice ((receipt_iff ..).mpr (valid e))
    let _ := Fintype.ofFinite E
    refine ⟨fun e => (r e).record,Finset.univ.sup (fun e => (r e).bound),fun n le e => ?_⟩
    exact (r e).persists n ((Finset.le_sup (f := fun e => (r e).bound) (Finset.mem_univ e)).trans le)
  · rintro ⟨zs,k,ok⟩ e
    exact (receipt_iff ..).mp ⟨⟨zs e,k,fun n le => ok n le e⟩⟩

variable (X : IndDiagram Language) {V : Type v} [Finite V] (atSite : V → X.I)
  (x : ∀ v, Point (X.F.obj (atSite v)).obj) (src dst : E → V)

def Batch :=
  ∃ (j : X.I) (legs : ∀ i, i ∈ Set.range atSite → (i ⟶ j)),
    let arrived := fun v => point (X.F.map (legs _ (Set.mem_range_self v))).hom (x v)
    ∃ (zs : E → Record (X.F.obj j).obj) (k : ℕ), ∀ n ≥ k, ∀ e,
      confirmed (arrived (src e)) (arrived (dst e)) (zs e) n

theorem common_iff :
    (∀ e, Reduction (X.F ⋙ program)
      (inject _ _ (x (src e))) (inject _ _ (x (dst e)))) ↔ Batch X atSite x src dst := by
  apply Iff.trans (simultaneous (X.F ⋙ program) atSite x src dst (fun _ => .contraction))
  exact exists_congr fun j => exists_congr fun legs =>
    together (A := (X.F.obj j).obj)
      (fun e => point (X.F.map (legs _ (Set.mem_range_self (src e)))).hom (x (src e)))
      (fun e => point (X.F.map (legs _ (Set.mem_range_self (dst e)))).hom (x (dst e)))

theorem receive {Y : IndDiagram Language} (f : X.value ⟶ Y.value)
    (toSite : V → Y.I) (a : ∀ v, X.F.obj (atSite v) ⟶ Y.F.obj (toSite v))
    (rep : ∀ v, Represents f (atSite v) (toSite v) (a v))
    (given : Batch X atSite x src dst) :
    Batch Y toSite (fun v => point (a v).hom (x v)) src dst := by
  apply (common_iff Y ..).mp
  intro e
  have yes := (transport program f).mapStep ((common_iff X ..).mpr given e)
  erw [transport_inject program (rep (src e)),transport_inject program (rep (dst e))] at yes
  exact yes

end Batch

noncomputable section

variable {X Y : IndDiagram Language} (f : X.value ⟶ Y.value) (keep : Policy)

abbrev plain (X : IndDiagram Language) := mapDiagram (wideSubcategoryInclusion supported) X

def coreAt (X : IndDiagram Language) :
    (evidence keep .program).Event X → (span .program).Event (plain X) :=
  realize (canonical _) (canonical _) (central keep .program) X

theorem core_stage (i : X.I) (p : Occurrence keep .program (X.F.obj i).obj) :
    coreAt keep X ((evidence keep .program).atStage X i p) =
      (span .program).atStage (plain X) i p.central :=
  ConcreteCategory.congr_hom (ι_realize (canonical _) (canonical _) (central keep .program) X i) p

theorem core_natural (p : (evidence keep .program).Event X) :
    coreAt keep Y ((evidence keep .program).carry f p) =
      (span .program).carry (mapHom (wideSubcategoryInclusion supported) f) (coreAt keep X p) := by
  obtain ⟨i,p,rfl⟩ := (evidence keep .program).representative X p
  obtain ⟨j,a,h⟩ := IndDiagram.exists_rep f i
  erw [EventSpan.carry_at _ h,core_stage,core_stage,
    EventSpan.carry_at _ (h.map (wideSubcategoryInclusion supported))]
  rfl

/-- Removing boundary conversions from a history produces an ordered
list of central firings. Adjacent central firings can have different
representatives of their shared state. -/
theorem core_history {x y} (p : (evidence keep .program).History X x y) :
    (((evidence keep .program).carryPath f p).sites _).map (coreAt keep Y) =
      ((p.sites _).map (coreAt keep X)).map
        ((span .program).carry (mapHom (wideSubcategoryInclusion supported) f)) := by
  erw [EventSpan.sites_carryPath,List.map_map,List.map_map]
  exact List.map_congr_left (fun e _ => core_natural f keep e)

abbrev ambient (X : IndDiagram Language) := IndexedOperational.OperationalColimits.theory (X.F ⋙ program)

/-- Forward transport preserves possibility. Lifting extra outgoing
records up to checked conversion characterizes exact successor tests.
Incoming records control the right adjoint separately. -/
theorem modal_iff :
    let m := transport program f
    (witnesses.Lifts .outgoing f ↔ ∀ (P : EquationPredicate (ambient Y)) x,
      semanticDiamond (ambient Y) P (m.mapTerm x) ↔
        semanticDiamond (ambient X) (m.equationMap.pullback P) x) ∧
    (witnesses.Lifts .outgoing f ↔ ∀ (P : EquationPredicate (ambient Y)) x,
      allNext (m.equationMap.pullback P) x ↔ allNext P (m.mapTerm x)) ∧
    (witnesses.Lifts .incoming f ↔ ∀ (P : EquationPredicate (ambient Y)) x,
      semanticBox (ambient X) (m.equationMap.pullback P) x ↔ semanticBox (ambient Y) P (m.mapTerm x)) :=
  ⟨(witnesses.modal_iff f).1,(witnesses.modal_iff f).2,witnesses.box_iff f⟩

theorem eventual (h : witnesses.Lifts .outgoing f) (P : EquationPredicate (ambient Y)) (x : (ambient X).Term) :
    let m := transport program f
    (semanticReach (ambient X) (m.equationMap.pullback P) x ↔ semanticReach (ambient Y) P (m.mapTerm x)) ∧
      (mustReach (m.equationMap.pullback P) x ↔ mustReach P (m.mapTerm x)) :=
  ⟨(witnesses.covered h).reach P x,(witnesses.covered h).must P x⟩

theorem infinite (h : witnesses.Lifts .outgoing f)
    (x : StageTerm (X.F ⋙ program)) (path : ℕ → Term (Y.F ⋙ program)) :
    (Equivalent (Y.F ⋙ program) ((transport program f).mapTerm (project (X.F ⋙ program) x)) (path 0) ∧
      ∀ n, Reduction (Y.F ⋙ program) (path n) (path (n+1))) ↔
    ∃ run : witnesses.Paired f, run.left.state 0 = x ∧
      ∀ n, project (Y.F ⋙ program) (run.right.state n) = path n :=
  witnesses.paired_iff h x path

end

#print axioms finite_support
#print axioms witnesses
#print axioms common_iff
#print axioms receive
#print axioms core_history
#print axioms modal_iff
#print axioms eventual
#print axioms infinite

end Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation.Family.Conversion
