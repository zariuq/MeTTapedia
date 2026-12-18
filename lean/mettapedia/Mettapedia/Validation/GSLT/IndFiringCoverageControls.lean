module

public import Mettapedia.GSLT.Compilation.Correctness.IndFiringCoverage
public import Mettapedia.Validation.GSLT.DependentCollectionStages

/-!
# A new successor at a later dependent declaration

The two forms of zero are separated at the intermediate stage. A set
containing both becomes a singleton when the receiving equation is added.
The intermediate state has no successor at all. The new proof therefore
has no lift even up to conversion of its result.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentGuardStageTransport.S7ThreeStage

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.LanguageDef (mapPattern_id)
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open ModuleGrammar (Files)
open SharedStage

variable {f₀ f₁ f₂ : Files Atom}

/-- Every way to consume a CheckSet must ask the closed judgment about
each member. Other constructors are irrelevant to this test. -/
def protectedRoot (r : RewriteRule) : Bool :=
  match r.left with
  | .apply f xs =>
    if f = "CheckSet" then
      decide (xs = [.fvar "a",.collection .hashSet [] (some "xs")] ∧
        r.premises = [.forAll "xs" "x" (.relationQuery "closed" [.fvar "a",.fvar "x"])] ∧
        r.bindings = none)
    else true
  | _ => false

theorem protectedRoot_spec {r : RewriteRule} (ok : protectedRoot r) :
    (∃ h xs, h ≠ "CheckSet" ∧ r.left = .apply h xs) ∨
    (r.left = .apply "CheckSet" [.fvar "a",.collection .hashSet [] (some "xs")] ∧
      r.premises = [.forAll "xs" "x" (.relationQuery "closed" [.fvar "a",.fvar "x"])] ∧
      r.bindings = none) := by
  unfold protectedRoot at ok
  split at ok
  · rename_i h xs left
    split at ok
    · rename_i same
      obtain ⟨eq,rest⟩ := of_decide_eq_true ok
      exact .inr ⟨by rw [left,same,eq],rest⟩
    · exact .inl ⟨h,xs,by assumption,left⟩
  · contradiction

/-- The source evidence quantifies over all formed alternatives. -/
structure Barrier (A : SharedStage 0) where
  empty : A.assumptions = []
  ambient : A.env = .empty
  laws : AliasOnly A.reading.entry.literals A.program.signature A.program.reading
  closed : Fin A.reading.language.judgments.length
  position : A.reading.language.judgments.findIdx (fun d => d.header.name == "closed") = closed.val
  width : (A.reading.language.judgments.get closed).count = 2
  blocked : cannotConcludeConst A.reading.language closed.val 0 (.mkSimple "ZeroAlias") = true
  literal : DependentJudgments.expressionAt A.reading.language.entry (n := 0)
    none (fun _ => none) pZeroAlias = some (.const (.mkSimple "ZeroAlias"))
  visits : ∀ v : A.program.Visit, protectedRoot v.result.source

theorem Barrier.terminal {A : SharedStage 0} (b : Barrier A) {x : A.State}
    (pair : x.term = pPair01) (y : A.State) : ¬ A.Step x y := by
  refine not_step_checkSet_zeroAlias A b.empty b.ambient b.laws b.closed
    b.position b.width b.blocked ?_ (fun v => protectedRoot_spec (b.visits v)) ?_
  · intro expected
    have same := b.literal
    rw [pZeroAlias,DependentJudgments.expressionAt] at same
    rw [DependentJudgments.expressionAt]
    exact same
  · rw [pair]
    rfl

def barrier (s : StageVisits f₀ f₁ f₂)
    (laws : AliasOnly s.S1.reading.entry.literals s.S1.program.signature s.S1.program.reading) :
    Decode (Barrier s.S1) := do
  let l := s.S1.reading.language
  let j := l.judgments.findIdx (fun d => d.header.name == "closed")
  let ⟨inside⟩ ← checkProp (j < l.judgments.length) "missing closed judgment"
  let ⟨width⟩ ← checkProp ((l.judgments.get ⟨j,inside⟩).count = 2) "unexpected closed arity"
  let ⟨blocked⟩ ← checkProp (cannotConcludeConst l j 0 (.mkSimple "ZeroAlias") = true)
    "a rule can conclude closed at the alias"
  let ⟨literal⟩ ← checkProp (DependentJudgments.expressionAt l.entry (n := 0) none
    (fun _ => none) pZeroAlias = some (.const (.mkSimple "ZeroAlias"))) "unexpected alias reading"
  let rows := [s.v1_0,s.v1_1,s.v1_2,s.v1_3]
  let ⟨protectedRows⟩ ← checkProp (rows.all (fun v => protectedRoot v.result.source) = true)
    "a CheckSet rule omits the member check"
  have exhaustive (v : s.S1.program.Visit) : v ∈ rows := by
    have bound : v.offer.position.val < 4 :=
      Nat.lt_of_lt_of_eq v.offer.position.isLt s.rw1Len
    match eq : v.offer.position.val with
    | 0 => rw [s.u1_0 v eq]; simp [rows]
    | 1 => rw [s.u1_1 v eq]; simp [rows]
    | 2 => rw [s.u1_2 v eq]; simp [rows]
    | 3 => rw [s.u1_3 v eq]; simp [rows]
    | _ + 4 => omega
  return ⟨s.assump1_nil,s.env1_empty,laws,⟨j,inside⟩,rfl,width,blocked,literal,
    fun v => List.all_eq_true.mp protectedRows v (exhaustive v)⟩

/-- The image is the actual typed source of the new movement. Its
representative may use a different written set but retains the index. -/
structure Change (f₀ f₁ f₂ : Files Atom) where
  stages : StageVisits f₀ f₁ f₂
  first : stages.S0 ⟶ stages.S1
  next : stages.S1 ⟶ stages.S2
  unchanged : next.symbols = .id
  prior : Barrier stages.S1
  start : stages.S1.State
  pair : start.term = pPair01
  startType : start.ty = tAnswer
  focus : stages.S2.State
  focusTerm : focus.term = onceSetSite.focus
  sameType : (next.mapState start).ty = focus.ty
  finish : stages.S2.State
  result : finish.term = pDone
  resultType : finish.ty = tAnswer
  supply : stages.S2.reading.Supply stages.S2.caller
  occurrence : stages.S2.program.MemberStep (stages.S2.boundary focus finish)
    stages.S2.env stages.S2.domain supply [pZero,pZeroAlias] onceSetSite
  target : occurrence.event.target = finish.term
  cited : ∃ bs w, occurrence.event.proof = .rule 3 bs [.forAll [w]]

theorem Change.step (c : Change f₀ f₁ f₂) : c.stages.S2.Step (c.next.mapState c.start) c.finish := by
  refine c.stages.S2.step_of_memberStep ?_ c.focusTerm c.sameType (by decide) (by decide)
    c.occurrence c.target
  change Mettapedia.GSLT.LanguageDef.mapPattern c.next.symbols c.start.term = pPair01
  rw [c.unchanged,mapPattern_id,c.pair]

/-- Read the example using the same stage and morphism decoders as the
three-stage history. Keep the full source obstruction and check the
dependent type at the image of the supplied start state. -/
def readChange (f₀ f₁ f₂ : Files Atom) : Decode (Change f₀ f₁ f₂) := do
  let s ← buildVisits f₀ f₁ f₂
  let ⟨first,_,_,_,laws⟩ ← buildHom01 s
  let ⟨next,_,same⟩ ← buildHom12 s
  let prior ← barrier s laws
  let ⟨x,origin,typed⟩ ← mkState s.S1 tAnswer pPair01 (.base "Answer") s.fuel1
  let ⟨y,focus,_⟩ ← mkState s.S2 tAnswer onceSetSite.focus (.base "Answer") s.fuel2
  let ⟨z,result,zty⟩ ← mkState s.S2 tAnswer pDone (.base "Answer") s.fuel2
  let ⟨index⟩ ← checkProp ((next.mapState x).ty = y.ty) "map changed the answer type"
  let r := s.S2.reading
  let p := s.S2.program
  let zero ← chosenRule r.language s.fuel2 "ClosedZero"
  let reply : r.Reply := ⟨⟨"closed",[pNat,pZero],[pNat,pZero]⟩,leafRecord r.language zero⟩
  let some supply := r.submit s.S2.caller s.ctx2 [reply] | throw "missing ClosedZero reply"
  let hint := DependentJudgments.propose r.language.entry s.fuel2
  let some formed := DependentJudgments.Objects.admitWith r.language.entry s.S2.context
    (SharedJudgments.Reading.ObjectProgram.original [pZero,pZeroAlias] onceSetSite) y.ty hint
    | throw "the written set did not form"
  let marks : MemberConversion.Marks := p.signature.terms.map fun g h => h == g.label
  let visits := p.memberSteps (s.S2.boundary y z) s.S2.env s.S2.domain supply
    [pZero,pZeroAlias] onceSetSite (formed.advice z.ty s.fuel2) marks formed hint hint hint 1
  let ⟨visit,seen⟩ ← findWithProof visits (fun m =>
    m.event.target == z.term && match m.event.proof with
      | .rule 3 _ [.forAll [_]] => true
      | _ => false) "missing singleton EachSet step"
  let ⟨target,one⟩ := Bool.and_eq_true_iff.mp seen
  return ⟨s,first,next,same,prior,x,origin,typed,y,focus,index,z,result,zty,supply,visit,
    beq_iff_eq.mp target,by
      split at one
      · exact ⟨_,_,by assumption⟩
      · cases one⟩

namespace Change

open Mettapedia.GSLT.IndexedOperational
open OperationalColimits (inject transport_inject inclusion reduction_from_stage_iff)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open Movement (Outgoing Incoming)

noncomputable section

/-- In the constant presentation no later arrow can repair a dead end. -/
abbrev stationary (A : SharedStage 0) : IndDiagram (SharedStage 0) where
  I := ℕ
  F := (Functor.const ℕ).obj A

def legs {A B : SharedStage 0} (f : A ⟶ B) :
    IndDiagram.Family (stationary A) (stationary B) where
  stage := id
  leg _ := f
  commutes := by
    intro i j g
    refine ⟨j,𝟙 _,g,?_⟩
    change (𝟙 A ≫ f) ≫ 𝟙 B = f ≫ 𝟙 B
    rw [Category.id_comp]

variable (c : Change f₀ f₁ f₂)

abbrev before := stationary c.stages.S1
abbrev after := stationary c.stages.S2
abbrev transfer := (legs c.next).hom
abbrev origin := Movement.point c.before 0 c.start
abbrev resultPoint := Movement.point c.after 0 c.finish

theorem blocked (y : (indAmbient c.before).Term) :
    ¬ (indAmbient c.before).Step c.origin y := by
  intro edge
  obtain ⟨_,route,z,move,_⟩ := (reduction_from_stage_iff
    (c.before.F ⋙ sharedOperational 0) (site := 0) c.start y).mp edge
  apply c.prior.terminal c.pair z
  exact (congrArg (fun x => c.stages.S1.Step x z)
    (Hom.mapState_id c.stages.S1 c.start)).mp move

theorem enabled :
    (indAmbient c.after).Step ((indCarry c.transfer).mapTerm c.origin) c.resultPoint := by
  have point : (indCarry c.transfer).mapTerm c.origin =
      Movement.point c.after 0 (c.next.mapState c.start) :=
    transport_inject (sharedOperational 0) ((legs c.next).rep 0) c.start
  rw [point]
  exact (inclusion (c.after.F ⋙ sharedOperational 0) 0).mapStep c.step

/-- The changed step has no lift even with an arbitrary choice of
representative for the answer. -/
theorem no_coverage : ¬ Outgoing c.transfer := by
  intro cover
  obtain ⟨y,h,_⟩ := ((Movement.witnesses 0).outgoing_iff c.transfer).mp cover
    c.origin c.resultPoint c.enabled
  exact c.blocked y h

/-- A concrete separating observation is a step into the class of Done. -/
theorem new_possibility :
    let m := indCarry c.transfer
    let P := saturatePredicate (indAmbient c.after) (· = c.resultPoint)
    semanticDiamond (indAmbient c.after) P (m.mapTerm c.origin) ∧
      ¬ semanticDiamond (indAmbient c.before) (m.equationMap.pullback P) c.origin := by
  intro m P
  constructor
  · exact (gsltDiamond_spec ..).mpr ⟨c.resultPoint,c.enabled,
      c.resultPoint,(indAmbient c.after).equations.iseqv.refl _,rfl⟩
  · intro step
    obtain ⟨y,h,_⟩ := (gsltDiamond_spec ..).mp step
    exact c.blocked y h

abbrev growth := mkThreeStageDiagram c.stages.S0 c.stages.S1 c.stages.S2 c.first c.next

/-- The point can still be named at stage one of the growing language.
The step becomes available on its continuation to stage two. -/
theorem enabled_in_growth :
    (indAmbient c.growth).Step (Movement.point c.growth (1 : Fin 3) c.start)
      (Movement.point c.growth (2 : Fin 3) c.finish) := by
  let route : (1 : Fin 3) ⟶ (2 : Fin 3) := homOfLE (by decide)
  let D := c.growth.F ⋙ sharedOperational 0
  have point : Movement.point c.growth (1 : Fin 3) c.start =
      Movement.point c.growth (2 : Fin 3) (c.next.mapState c.start) :=
    OperationalColimits.inject_along D route c.start
  rw [point]
  exact (inclusion D (2 : Fin 3)).mapStep c.step

theorem last_mono : Monotone (fun _ : ℕ => (2 : Fin 3)) := monotone_const

abbrev last : ℕ ⥤ c.growth.I := last_mono.functor

instance lastFinal : c.last.Final :=
  last_mono.final_functor_iff.mpr (fun x => ⟨0,(by decide : ∀ i : Fin 3, i ≤ 2) x⟩)

/-- In the growing presentation the very same leg represents the map
to the final stage. Its effect on the colimit lifts in both directions. -/
theorem cofinal :
    IndDiagram.Represents (c.growth.reindexIso c.last).inv
      (1 : Fin 3) (0 : ℕ) c.next ∧
    Outgoing (c.growth.reindexIso c.last).inv ∧ Incoming (c.growth.reindexIso c.last).inv := by
  refine ⟨?_,(Movement.cofinal_coverage c.growth c.last).2.2⟩
  have back : (c.growth.reindex c.last).ι (0 : ℕ) ≫ (c.growth.reindexIso c.last).hom =
      c.growth.ι (2 : Fin 3) := by
    simpa [IndDiagram.Represents] using (c.growth.reindex_rep c.last (0 : ℕ)).symm
  unfold IndDiagram.Represents
  apply (cancel_mono (c.growth.reindexIso c.last).hom).mp
  rw [Category.assoc,Category.assoc,back,Iso.inv_hom_id,Category.comp_id]
  let route : (1 : Fin 3) ⟶ (2 : Fin 3) := homOfLE (by decide)
  exact c.growth.ι_naturality route

end
end Change

#print axioms Barrier.terminal
#print axioms readChange
#print axioms Change.step
#print axioms Change.no_coverage
#print axioms Change.new_possibility
#print axioms Change.enabled_in_growth
#print axioms Change.cofinal

end Mettapedia.GSLT.Compilation.Correctness.DependentGuardStageTransport.S7ThreeStage
