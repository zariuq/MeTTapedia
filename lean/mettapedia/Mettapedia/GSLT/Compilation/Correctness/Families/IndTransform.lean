module

public import Mettapedia.GSLT.Compilation.Correctness.Families.CompiledQuestions
public import Mettapedia.GSLT.Compilation.Correctness.Families.PathEndpoints
public import Mettapedia.GSLT.Compilation.Correctness.Families.ReceivedBatches

/-!
# From a growing presentation to one Transform program

A batch can ask for typed sequents and for paths between states of
different languages. The four-rule program of a family receives a batch,
chooses representatives and a common receiver, and searches for all the
proofs. This includes families with infinitely many stages.

There are two logical issues. First, the colimit of the positive facts
always gives the meaning of this search. Second, to mix local inference
rules using hypotheses learned only later, the rules must still apply
after a suitable continuation. A checked cone supplies this condition
even when an action of the source becomes two actions or none.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation.Positive.Family

open _root_.CategoryTheory
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open PresentedRoutes IndCompiler IndCompiler.Contextual DependentJudgments
open Receiving (ActionOf PositiveImages positive positive_image positive_observed)
open Program (Reads Reading)
open Motion (observe)

open OperationalColimits (inject theory Test inject_along)
open Receiving (Plain plain_image)

variable {J : Type} [SmallCategory J] [DecidableEq J] {P : Presentation J}
    (F : Family P) (free : P.Free) (cert : P.Supported)

/-- Points introduced at different stages may meet for the first time
in a later presentation. Neither path has to be chosen in advance. -/
theorem operational_path {i j : J} (x : (F.input i).program.State) (y : (F.input j).program.State) :
    let L := F.system free F.carries_paths cert
    Test.contraction.holds (theory L) (inject L (P.project.obj i) x) (inject L (P.project.obj j) y) ↔
      ∃ (k : J) (f : i ⟶ k) (g : j ⟶ k),
        (F.input k).program.Reaches ((F.action f).state x) ((F.action g).state y) := by
  intro L
  constructor
  · intro step
    obtain ⟨k,_,legs,_⟩ := cert {i,j} [] (by simp [Presentation.Inside])
    obtain ⟨f,_⟩ := legs i (by simp)
    obtain ⟨g,_⟩ := legs j (by simp)
    rw [inject_along L (P.project.map f) x,inject_along L (P.project.map g) y] at step
    obtain ⟨l,u,later⟩ := (F.later_test free cert F.carries_paths .contraction
      ((F.action f).state x) ((F.action g).state y)).mp step
    refine ⟨l,f ≫ u,g ≫ u,?_⟩
    rw [F.state_comp,F.state_comp]
    exact later
  · rintro ⟨k,f,g,step⟩
    rw [inject_along L (P.project.map f) x,inject_along L (P.project.map g) y]
    apply (F.later_test free cert F.carries_paths .contraction
      ((F.action f).state x) ((F.action g).state y)).mpr
    refine ⟨k,𝟙 k,?_⟩
    rw [F.state_unit,F.state_unit]
    exact step

variable {m : Nat} {stage : Fin m → Submission}

/-- When both endpoints are introduced at the same stage, their
statement is a *single* sequent so that they share a context. Its
two states include that context with the original free names. -/
def pathStates {A : Program} (q : A.Claim) : Option (A.State × A.State) :=
  match seen : observe q.val with
  | .path x y =>
    let typed := (Motion.path_points seen).mp q.property
    some (⟨x,typed.1⟩,⟨y,typed.2⟩)
  | _ => none

theorem pathStates_spec {A : Program} {q : A.Claim} {x y : A.State}
    (found : pathStates q = some (x,y)) : observe q.val = .path x.val y.val := by
  unfold pathStates at found
  split at found
  · cases Option.some.inj found
    assumption
  · contradiction

theorem pathStates_none {A : Program} {q : A.Claim} (absent : pathStates q = none) (x y) :
    observe q.val ≠ .path x y := by
  intro seen
  unfold pathStates at absent
  split at absent
  · cases absent
  · rename_i other
    exact other _ _ seen

def asksForPath : Ask stage → Bool
  | .sequent _ q => (pathStates q).isSome
  | .between .. => true

/-- The arrow is a path in the operational colimit, regardless of
which stages introduced the endpoints. -/
def Connected {i j : J} (x : (F.input i).program.State) (y : (F.input j).program.State) : Prop :=
  let L := F.system free F.carries_paths cert
  Test.contraction.holds (theory L) (inject L (P.project.obj i) x) (inject L (P.project.obj j) y)

/-- Use the operational graph for paths and the rules of the stages
for logical consequences. -/
def InLanguage (a : ∀ i, F.Offer (stage i)) : Ask stage → Prop
  | .sequent i q =>
    match pathStates q with
    | some (x,y) => F.Connected free cert ((a i).leg.state x) ((a i).leg.state y)
    | none => F.InLimit (a i).landing ((a i).leg.claim q)
  | .between i j x y => F.Connected free cert ((a i).leg.state x) ((a j).leg.state y)

theorem meaning (a : ∀ i, F.Offer (stage i)) (q : Ask stage) (whole : Settled q)
    (support : asksForPath q = false → F.CofinalSupport) :
    F.Meaning free cert a q ↔ F.InLanguage free cert a q := by
  cases whole with
  | @sequent i q pos path =>
    simp only [InLanguage]
    cases h : pathStates q with
    | some ends =>
      obtain ⟨x,y⟩ := ends
      have image : observe ((a i).leg.claim q).val =
          .path ((a i).leg.state x).val ((a i).leg.state y).val := by
        rw [ActionOf.shape,pathStates_spec h]
        rfl
      exact F.path_in_limit free cert (x := (a i).leg.state x) (y := (a i).leg.state y) image
    | none =>
      exact (F.rules_at_common_stages free cert (support (by simp [asksForPath,h])) _
        ((plain_image (a i).leg q).mpr ⟨pos,path⟩)
        (.of_other (Receiving.image_kind (pathStates_none h)))).symm
  | between i j x y =>
    exact (F.operational_path free cert ((a i).leg.state x) ((a j).leg.state y)).symm

/-- The images can differ at first. Each square has to commute
eventually, on all declarations. A single finite derivation can use
rules and hypotheses from any of the stages. -/
def Derivable (b : F.Batch) : Prop :=
  ∃ a : b.toSupport.Choice, (∀ i, ∃ n, a i ∈ b.offered i n) ∧
    (∀ l ∈ b.links, ∃ k r, F.Commutes a l k r) ∧
    ∀ q ∈ b.asks, F.InLanguage free cert a q

/-- For paths the statement is about the graph at the limit. The
additional hypothesis for mixing rules across stages is needed only
when there are also judgments. -/
def Batch.onlyPaths {F : Family P} (b : F.Batch) : Bool :=
  b.asks.all asksForPath

/-- A finite batch is derivable in the growing language if and only
if the breadth-first execution of its finite program eventually answers. -/
theorem compile_iff_derivable (b : F.Batch) (whole : ∀ q ∈ b.asks, Settled q)
    (support : b.onlyPaths = false → F.CofinalSupport) :
    (∃ n, F.fourRules.search (.batch b) n) ↔ F.Derivable free cert b := by
  refine (batch_compile F.fourRules_read free b cert).trans ?_
  refine exists_congr fun a => and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun q => imp_congr_right fun mem => F.meaning free cert a q (whole q mem) ?_
  intro logical
  apply support
  exact Bool.eq_false_iff.mpr fun ok => Bool.noConfusion ((List.all_eq_true.mp ok _ mem).symm.trans logical)

variable {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Interface.Frames Tm Hom) (o : Obj) (prior : G)

/-- The same criterion characterizes an answer on the live machine.
The initial frame is arbitrary. -/
theorem executes_iff_derivable (b : F.Batch) (whole : ∀ q ∈ b.asks, Settled q)
    (support : b.onlyPaths = false → F.CofinalSupport) :
    CallFirings.Live.Answers F.fourRules.entry X o prior (.batch b) () ↔
      F.Derivable free cert b :=
  (batch_executes F.fourRules b X o prior).trans
    (F.compile_iff_derivable free cert b whole support)

/-- Even when different stages first supply the individual answers,
one installation handles the whole list in order. -/
theorem common_execution (b : F.Batch) :
    (∃ n, F.fourRules.search (.batch b) n) ↔
    ∃ v : b.toSupport.Reception, (F.input v.stage).Witnessed ∧
      ∃ cs : Fin b.asks.length → (F.input v.stage).Claim,
        (∀ e, F.Received v.images (b.asks.get e) v.stage v.maps (cs e) ∧
          positive (F.input v.stage).program (cs e)) ∧
        (F.input v.stage).program.executePlans X o prior cs := by
  refine (F.fourRules.search_theory F.fourRules_read _).trans ((batch_iff b).trans ?_)
  refine exists_congr fun v => ?_
  rw [and_iff_right (F.input v.stage).witnessed]
  exact F.answered_by_execution v.images X o prior b.asks v.stage v.maps

#print axioms operational_path
#print axioms compile_iff_derivable
#print axioms executes_iff_derivable
#print axioms common_execution

end Mettapedia.GSLT.FamilyInterpretation.Positive.Family

namespace Mettapedia.GSLT.FamilyInterpretation

open _root_.CategoryTheory
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open PresentedRoutes IndCompiler IndCompiler.Contextual

variable {r : ModuleGrammar.Reader} {lookup : String → Option Doc} {q : Inquiry}

namespace Problem

variable (p : Problem r lookup q)

/-- Fair program execution and the search over stages agree. Neither
particular search histories nor derivations have to agree. -/
theorem finite_search {qs : p.Batch} (ok : p.read = .ok qs) {k : Nat} (yes : p.verified k) :
    let S := p.plan.square.shape
    (∃ n, (p.program ok yes).search (p.asked ok yes) n) ↔
      ∃ rank, (p.family ok yes).search S.graph.free S.objects S.nonempty S.edges
        (fun _ : Fin qs.length => p.site) (fun u => (qs.get u).val) rank :=
  (p.program_compile ok yes).trans ((p.family ok yes).compile_iff p.plan.square.shape.graph.free
    p.plan.square.shape.objects p.plan.square.shape.nonempty p.plan.square.shape.edges
    (fun _ : Fin qs.length => p.site) (fun u => (qs.get u).val)
    (p.plan.square.supported p.diagram.source.cone) p.plan.square.shape.inside).symm

/-- A named batch in the file, the rules of the growing language,
and the finite program installed in Transform. The two additional
tests are only needed to identify the rule closure. The first is about the
rules of the stages. The second is about the questions for paths alone. -/
theorem ind_transform {qs : p.Batch} (ok : p.read = .ok qs) {k : Nat} (yes : p.verified k)
    (rules : p.diagram.supportsRules k) (sorts : p.composable qs)
    {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Interface.Frames Tm Hom) (o : Obj) (prior : G) :
    let S := p.plan.square.shape
    let F := p.family ok yes
    let E := p.entrance (p.accepted ok).1 (p.images yes)
    let target := p.program ok yes
    let ask := p.asked ok yes
    ∃ ws, E.batch q.question = .ok ws ∧
      let atLimit := ∀ w ∈ ws, E.Satisfies F.InLimit w
      (atLimit ↔ ∃ n, target.search ask n) ∧
      (atLimit ↔ CallFirings.Live.Answers target.entry X o prior ask ()) ∧
      (atLimit ↔ ∃ z word legs, S.index.Certified S.objects.toFinset S.edges z word legs ∧
        load r lookup p.plan.square.vertices.entries[z.name].site = .ok (F.input z).stage ∧
        (F.input z).Witnessed ∧ (F.input z).program.executePlans X o prior
          (fun i => (F.action (legs _ p.site.property)).claim (qs.get i).val)) := by
  obtain ⟨ws,read,truth,execution⟩ := p.compile_rules ok yes rules sorts X o prior
  have found := ((p.finite_search ok yes).trans truth).symm
  exact ⟨ws,read,found,found.trans ((p.program ok yes).executes X o prior _),execution⟩

#print axioms ind_transform

end Problem
end Mettapedia.GSLT.FamilyInterpretation

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Accepted

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.FamilyInterpretation
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting

variable {r : ModuleGrammar.Reader} {lookup : String → Option Document}
  {file family request : String} {p : Posed r lookup file family request} {c : Component}
  (a : Accepted p c)

/-- Generated families use the same four entry rules. The reader
settles the kind of each request before the search begins. -/
theorem ind_transform
    (support : a.problem.batch.onlyPaths = false →
      a.diagram.receiver.family.CofinalSupport) :
    let R := a.diagram.receiver
    (∃ n, a.program.search (.batch a.problem.batch) n) ↔
      R.family.Derivable R.free a.diagram.cones a.problem.batch :=
  a.diagram.receiver.family.compile_iff_derivable a.diagram.receiver.free
    a.diagram.cones _ (Receiver.problem_settled a.reads) support

/-- For generators checked as open interpretations, each composite
supports the local rules. Nothing is asked of the sorts of the stages. -/
theorem strict_support (strict : a.diagram.strict) :
    a.diagram.receiver.family.CofinalSupport :=
  a.diagram.receiver.family.open_support (a.diagram.family_open strict)

/-- Mixed stages and maps of indices are allowed even for questions
that only ask for paths. No display or strictness test is required. -/
theorem paths (only : a.problem.batch.onlyPaths) :
    let R := a.diagram.receiver
    (∃ n, a.program.search (.batch a.problem.batch) n) ↔
      R.family.Derivable R.free a.diagram.cones a.problem.batch :=
  a.ind_transform (fun has => by simp [only] at has)

/-- The positive semantics of an effective family needs no choice of a
common stage in advance and no additional display hypotheses. -/
theorem live_answers {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Interface.Frames Tm Hom) (o : Obj) (prior : G) :
    CallFirings.Live.Answers a.program.entry X o prior (.batch a.problem.batch) () ↔ a.Holds :=
  (a.program.executes X o prior _).symm.trans a.program_compile

#print axioms ind_transform
#print axioms strict_support
#print axioms paths
#print axioms live_answers

end Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Accepted
