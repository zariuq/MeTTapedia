module

public import Mettapedia.GSLT.Compilation.Correctness.Observations.SuccessorCoverage
public import Mettapedia.GSLT.Compilation.Correctness.Families.RouteReading

/-!
# From generator interpretations to observations at a common stage

A parsed diagram establishes the index data. An interpretation must
also give images of every open rule instance and satisfy the equations
of the diagram. Forward and backward coverage, step preservation and
reflection of equality are separate conditions on those images.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation

open _root_.CategoryTheory
open Mettapedia.GSLT
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.GSLT.IndexedOperational.OperationalColimits (Test)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open _root_.Mettapedia.GSLT.Control.ListedStageRoutes (listed)
open PresentedRoutes IndCompiler IndCompiler.Contextual
open LbnfDecode (Decode)
open DependentJudgments

/-- A scoped endpoint in a presentation. The context and the requirements
of the endpoint are those of the state being described. -/
def displaysPoint (P : Program) (raw : Atom) (x : P.State) : Prop :=
  match raw with
  | .expression [.symbol "endpoint", s, v] =>
    ∃ names : List (Option String), ∃ p, names.length = x.val.depth ∧
      SourceOperands.typeOf P.root x.val.depth names s = .ok x.val.endpoint.type ∧
      SourceOperands.endpoint P.root x.val.context names x.val.endpoint.type v =
        .ok (p, x.val.endpoint)
  | _ => False

/-- Ordinary relation fields are interpreted by the same typed call
reader as the provider tables. Computed observations use endpoints. -/
def displaysFact (P : Program) (raw : Atom) (q : P.Claim) : Prop :=
  match raw with
  | .expression (.symbol pred :: args) =>
    ∃ env sorts, ProviderTables.fact P env pred sorts (.expression (.symbol "tuple" :: args)) = .ok q
  | _ => False

/-- Agreement of the semantic functions with the actual sort, operator
and judgment images. This is a separate obligation from admissibility
of rule images. In particular it quantifies over unused declarations. -/
structure FieldAction (A B : Submission) (h : Receiving.Hop)
    (claim : A.Claim → B.Claim) (point : A.program.State → B.program.State) : Prop where
  endpoints : ∀ a x, displaysPoint A.program a x →
    ∃ b, hopStep h a = .ok b ∧ displaysPoint B.program b (point x)
  facts : ∀ a q, displaysFact A.program a q →
    ∃ b, hopStep h a = .ok b ∧ displaysFact B.program b (claim q)

/-- A verified declared stage edge tying a syntactic `Receiving.Hop` and `parseMap` to
typed `claim`/`point` actions and `RuleObligations` + equation preservation. -/
structure DeclaredEdge (parseMap : Interpret) (A B : Submission) (label : Atom) where
  hop : Receiving.Hop
  sameLabel : hop.label = label
  claim : A.Claim → B.Claim
  point : A.program.State → B.program.State
  syntaxAction : FieldAction A B hop claim point
  written : ∀ x, parseMap A B label x = .ok (claim x)
  rules : RuleObligations A B claim
  law : ∀ q x y, Motion.observe q.val = .equation x.val y.val →
    Motion.observe (claim q).val = .equation (point x).val (point y).val

def DeclaredEdge.toProjection {parseMap : Interpret} {A B : Submission} {label : Atom}
    (e : DeclaredEdge parseMap A B label) : Projection A B where
  claim := e.claim
  images := e.rules.toImages
  point := e.point
  law := e.law

section DeclaredFamilyBridge

variable {r : ModuleGrammar.Reader} {lookup : String → Option Doc}
  {parseMap : Interpret}

/-- A `Square n` equipped with verified `DeclaredEdge`s on every generating arrow and
the diagram commutation laws (`GeneratorImages.Laws`). State-level commutation
(`ObservationAction.agree`) is derived automatically from `laws` via `reflClaim`. -/
structure DeclaredSquare (r : ModuleGrammar.Reader) (lookup : String → Option Doc)
    (parseMap : Interpret) {n : Nat} (d : Square n) where
  cone : d.check = true
  readings : d.readings r lookup
  edges : ∀ {i j : d.shape.graph.Index} (u : d.shape.graph.Link i j),
    DeclaredEdge parseMap (readings.input i.name) (readings.input j.name) u.payload
  parsed : ∀ {i j : d.shape.graph.Index} (u : d.shape.graph.Link i j),
    Receiving.readHop r d.vertices.entries[i.name] d.vertices.entries[j.name]
      (readings.input i.name).program (readings.input j.name).program u.payload = .ok (edges u).hop
  laws : (Readings.GeneratorImages.mk
    (R := readings) (parseMap := parseMap)
    (send := fun u => (edges u).claim)
    (written := fun u => (edges u).written)
    (instances := fun u => (edges u).rules.toIssued)).Laws

namespace DeclaredSquare

variable {n : Nat} {d : Square n} (D : DeclaredSquare r lookup parseMap d)

/-- The semantic action uses the very hop selected at this generator position,
even when parallel arrows have indistinguishable labels. -/
theorem parsed_generator {plan : Receiving.Plan n} (w : DiagramWitness r lookup n plan)
    (action : DeclaredSquare r lookup parseMap plan.square)
    {i j : plan.square.shape.graph.Index} (u : plan.square.shape.graph.Link i j) :
    plan.maps[u.site]? = some (action.edges u).hop := by
  obtain ⟨h,atSite,src,dst,_,ok⟩ := w.maps_parsed u
  have eq (k : Fin (n+1)) : w.readings.input k = action.readings.input k :=
    Except.ok.inj ((w.readings.selected k).symm.trans (action.readings.selected k))
  rw [src,dst,eq,eq,action.parsed u] at ok
  exact atSite.trans (congrArg some (Except.ok.inj ok).symm)

/-- Assemble `Readings.GeneratorImages` directly from the generating `DeclaredEdge`s. -/
def generatorImages : D.readings.GeneratorImages parseMap where
  send u := (D.edges u).claim
  written u := (D.edges u).written
  instances u := (D.edges u).rules.toIssued

/-- Assemble `IndCompiler.Contextual.Actions` on `d.shape.index`. -/
def actions : Actions d.shape.index :=
  D.generatorImages.actions D.laws

/-- Action of a path in the free path category `d.shape.graph.Index` on states, built
strictly by composing the generating state maps. -/
def applyPoint {i j : d.shape.graph.Index} (u : i ⟶ j) :
    (D.readings.input i.name).program.State → (D.readings.input j.name).program.State :=
  Quiver.Path.rec
    (motive := fun k _ =>
      (D.readings.input i.name).program.State → (D.readings.input k.name).program.State)
    _root_.id
    (fun _ e ih x => (D.edges e).point (ih x))
    u

theorem applyPoint_id (i : d.shape.graph.Index) (x : (D.readings.input i.name).program.State) :
    D.applyPoint (𝟙 i) x = x := rfl

theorem applyPoint_comp {i j k : d.shape.graph.Index} (u : i ⟶ j) (v : j ⟶ k)
    (x : (D.readings.input i.name).program.State) :
    D.applyPoint (u ≫ v) x = D.applyPoint v (D.applyPoint u x) := by
  exact @Quiver.Path.rec d.shape.graph.Vertex d.shape.graph.instQuiverVertex j
    (fun t (p : j ⟶ t) =>
      D.applyPoint (u ≫ p) x = D.applyPoint p (D.applyPoint u x))
    rfl
    (fun p e ih => by
      change (D.edges e).point (D.applyPoint (u ≫ p) x) =
        (D.edges e).point (D.applyPoint p (D.applyPoint u x))
      rw [ih])
    k v

theorem applyPoint_generator {i j : d.shape.graph.Index} (u : d.shape.graph.Link i j)
    (x : (D.readings.input i.name).program.State) :
    D.applyPoint ((Paths.of d.shape.graph.Vertex).map u) x = (D.edges u).point x := rfl

theorem applyClaim_generator {i j : d.shape.graph.Index} (u : d.shape.graph.Link i j)
    (q : (D.readings.input i.name).Claim) :
    D.actions.act ((Paths.of d.shape.graph.Vertex).map u) q = (D.edges u).claim q := by
  change D.generatorImages.applyPath ((Paths.of d.shape.graph.Vertex).map u) q = (D.edges u).claim q
  unfold Readings.GeneratorImages.applyPath Readings.GeneratorImages.paths
  erw [d.shape.graph.at_arrow (fun i => (D.readings.input i).language)
    (fun u => D.generatorImages.onLink u) u]
  rfl

private theorem listed_is_generator {i j : d.shape.graph.Index} {u : i ⟶ j}
    (hu : listed d.shape.index.arrows u) :
    ∃ e : d.shape.graph.Link i j, u = (Paths.of d.shape.graph.Vertex).map e := by
  obtain ⟨k, hk⟩ := hu
  change (Encodable.decode₂ (PresentedRoutes.Edge (NamedGraph.Vertex d.shape.graph)) k).map
    PresentedRoutes.Edge.lift = some ⟨i, j, u⟩ at hk
  obtain ⟨⟨a, b, e⟩, _, eq⟩ := Option.map_eq_some_iff.mp hk
  cases eq
  exact ⟨e, rfl⟩

theorem applyPath_law {i j : d.shape.graph.Index} (u : i ⟶ j)
    (q : (D.readings.input i.name).Claim) (x y : (D.readings.input i.name).program.State)
    (h : Motion.observe q.val = .equation x.val y.val) :
    Motion.observe (D.actions.act u q).val =
      .equation (D.applyPoint u x).val (D.applyPoint u y).val := by
  induction d.shape.graph.free.generated u with
  | of u hu =>
    obtain ⟨e, rfl⟩ := listed_is_generator (d := d) hu
    erw [D.applyClaim_generator, D.applyPoint_generator, D.applyPoint_generator]
    exact (D.edges e).law q x y h
  | id a =>
    erw [D.actions.unit, D.applyPoint_id, D.applyPoint_id]
    exact h
  | comp_of u v _ hv ih =>
    obtain ⟨e, rfl⟩ := listed_is_generator (d := d) hv
    erw [D.actions.join, D.applyPoint_comp, D.applyPoint_comp,
      D.applyClaim_generator, D.applyPoint_generator, D.applyPoint_generator]
    exact (D.edges e).law _ _ _ (ih q x y h)

/-- Build `ObservationAction D.actions` automatically from `DeclaredSquare`, deriving
state-level diagram commutation `agree` directly from `D.laws` via `reflClaim`. -/
def observationAction : ObservationAction D.actions where
  point u := D.applyPoint u
  unit := D.applyPoint_id
  join := D.applyPoint_comp
  agree u v rel x :=
    point_eq_of_claim_eq (D.applyPath_law u) (D.applyPath_law v) (D.actions.agree u v rel) x
  law u _ q x y h := D.applyPath_law u q x y h

/-- Full `Square.compiler` correspondence (`IndCompiler.Contextual` colimit soundness and
eventual Transform discovery at a single certified receiving stage). -/
theorem compiler {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Interface.Frames Tm Hom) (a : Obj) (prior : G)
    {Q : Type} {m : Nat} (src : Q → d.shape.objects.toFinset)
    (claim : ∀ q, (D.readings.input (d.shape.graph.name (src q).val)).Claim)
    (hs : Fin m → List Q) (goals : Fin m → Q) :
    let P := d.shape.index
    let s := D.actions
    let F := s.diagram d.shape.graph.free
    let E := (P.diagram d.shape.graph.free (d.supported D.cone) F
      (s.respects d.shape.graph.free)).F ⋙ systems
    let atLimit := fun v => InferenceTheory.inject E (P.project.obj (src v).val) (claim v)
    let holds := ∀ i, (InferenceTheory.ambient E).Derives (· ∈ (hs i).map atLimit)
      (atLimit (goals i))
    ((∃ k answer, issue P F d.shape.objects d.shape.nonempty d.shape.edges src claim hs goals k
        = some answer) ↔ holds) ∧
    (holds ↔ ∃ k word legs, P.Certified d.shape.objects.toFinset d.shape.edges k word legs ∧
       load r lookup (d.vertices.entries[d.shape.graph.name k]).site = .ok (s.input k).stage ∧
       (s.input k).Witnessed ∧
       Code.execute X a prior
         (Diagrams.receive (F ⋙ systems) d.shape.objects src claim hs goals k legs)) :=
  d.compiler X a prior D.cone D.readings D.generatorImages D.laws src claim hs goals

/-- Generating 1-step preservation implies `ObservationAction.single`. -/
theorem single_of_generators
    (genStep : ∀ {i j : d.shape.graph.Index} (u : d.shape.graph.Link i j),
      (D.edges u).toProjection.preservesSteps) :
    D.observationAction.single d.shape.graph.free := by
  intro i j u hu q x y hstep
  obtain ⟨e, rfl⟩ := listed_is_generator (d := d) hu
  change Motion.observe (D.actions.act ((Paths.of d.shape.graph.Vertex).map e) q).val =
    .step (D.applyPoint ((Paths.of d.shape.graph.Vertex).map e) x).val
      (D.applyPoint ((Paths.of d.shape.graph.Vertex).map e) y).val
  erw [D.applyClaim_generator, D.applyPoint_generator, D.applyPoint_generator]
  exact genStep e q x y hstep

/-- Generating open step expansions imply `ObservationAction.expansions`. -/
theorem expansions_of_generators
    (genExp : ∀ {i j : d.shape.graph.Index} (u : d.shape.graph.Link i j),
      (D.edges u).toProjection.expands) :
    D.observationAction.expansions d.shape.graph.free := by
  intro i j u hu q x y hstep
  obtain ⟨e, rfl⟩ := listed_is_generator (d := d) hu
  change ((D.readings.input j.name).program.dynamics
    ((D.readings.input j.name).program.given
      (D.actions.act ((Paths.of d.shape.graph.Vertex).map e) q))).closure.Step
    (D.applyPoint ((Paths.of d.shape.graph.Vertex).map e) x)
    (D.applyPoint ((Paths.of d.shape.graph.Vertex).map e) y)
  erw [D.applyClaim_generator, D.applyPoint_generator, D.applyPoint_generator]
  exact genExp e q x y hstep

/-- Descend the 1-step operational diagram to the filtered quotient category
`Quotient d.shape.index.relation`. -/
def quotientStages (exactly : D.observationAction.single d.shape.graph.free) :
    Quotient d.shape.index.relation ⥤ OperationalTheory :=
  CategoryTheory.Quotient.lift d.shape.index.relation
    (D.observationAction.stages d.shape.graph.free exactly)
    (D.observationAction.respects d.shape.graph.free exactly)

/-- Descend the path-expanding diagram to the filtered quotient category
`Quotient d.shape.index.relation`. -/
def quotientPaths (many : D.observationAction.expansions d.shape.graph.free) :
    Quotient d.shape.index.relation ⥤ PathTheory :=
  CategoryTheory.Quotient.lift d.shape.index.relation
    (D.observationAction.paths d.shape.graph.free many)
    (D.observationAction.paths_respect d.shape.graph.free many)

/-- **Filtered Simultaneous Tests Theorem for `Square`:**
When every generating `DeclaredEdge` preserves steps, any finite graph of positive `Test`s
holds in the filtered operational colimit iff there is a single common receiving stage in
the quotient category where every test has a checked `Program.verify` certificate and the
stage is `Witnessed` and installed via `load`. -/
theorem simultaneous_tests (exactly : D.observationAction.single d.shape.graph.free)
    {V E : Type*} [Finite V] [Finite E]
    (site : V → d.shape.graph.Index)
    (x : ∀ v, (D.readings.input (site v).name).program.State)
    (start finish : E → V) (tests : E → Test) :
    letI : IsFiltered (Quotient d.shape.index.relation) := d.filtered D.cone
    let Q := D.quotientStages exactly
    let atSite : V → Quotient d.shape.index.relation := fun v => d.shape.index.project.obj (site v)
    (∀ e, (tests e).holds (OperationalColimits.theory Q)
      (OperationalColimits.inject Q (atSite (start e)) (x (start e)))
      (OperationalColimits.inject Q (atSite (finish e)) (x (finish e)))) ↔
      ∃ (j : Quotient d.shape.index.relation)
        (leg : ∀ i, i ∈ Set.range atSite → (i ⟶ j)),
        load r lookup (d.vertices.entries[j.as.name]).site = .ok (D.readings.input j.as.name).stage ∧
        (D.readings.input j.as.name).Witnessed ∧
        ∀ e, ∃ w, (D.readings.input j.as.name).program.verify
          ((Q.map (leg _ (Set.mem_range_self (start e)))).mapTerm (x (start e)))
          ((Q.map (leg _ (Set.mem_range_self (finish e)))).mapTerm (x (finish e)))
          (tests e) w := by
  let : IsFiltered (Quotient d.shape.index.relation) := d.filtered D.cone
  let Q := D.quotientStages exactly
  let atSite : V → Quotient d.shape.index.relation := fun v => d.shape.index.project.obj (site v)
  refine (OperationalColimits.simultaneous Q atSite x start finish tests).trans ?_
  refine exists_congr fun j => exists_congr fun leg => ?_
  have hload : load r lookup (d.vertices.entries[j.as.name]).site =
      .ok (D.readings.input j.as.name).stage := D.readings.installed j.as.name
  have hwit : (D.readings.input j.as.name).Witnessed := (D.readings.input j.as.name).witnessed
  refine ⟨fun h => ⟨hload, hwit, fun e => ((D.readings.input j.as.name).program.verifies (tests e) _ _).mpr (h e)⟩,
    fun ⟨_, _, h⟩ e => ((D.readings.input j.as.name).program.verifies (tests e) _ _).mp (h e)⟩

/-- **Filtered Simultaneous Paths Theorem for `Square`:**
When generating `DeclaredEdge`s may split or erase steps (`expands`), any finite graph of
closure paths holds in the filtered path colimit iff there is a common receiving stage
with checked `.modulo` certificates, `Witnessed` provenance, and verified `load`. -/
theorem simultaneous_paths (many : D.observationAction.expansions d.shape.graph.free)
    {V E : Type*} [Finite V] [Finite E]
    (site : V → d.shape.graph.Index)
    (x : ∀ v, (D.readings.input (site v).name).program.State)
    (start finish : E → V) :
    letI : IsFiltered (Quotient d.shape.index.relation) := d.filtered D.cone
    let Q := D.quotientPaths many ⋙ PathTheory.closure
    let atSite : V → Quotient d.shape.index.relation := fun v => d.shape.index.project.obj (site v)
    (∀ e, (OperationalColimits.theory Q).closure.Step
      (OperationalColimits.inject Q (atSite (start e)) (x (start e)))
      (OperationalColimits.inject Q (atSite (finish e)) (x (finish e)))) ↔
      ∃ (j : Quotient d.shape.index.relation)
        (leg : ∀ i, i ∈ Set.range atSite → (i ⟶ j)),
        load r lookup (d.vertices.entries[j.as.name]).site = .ok (D.readings.input j.as.name).stage ∧
        (D.readings.input j.as.name).Witnessed ∧
        ∀ e, ∃ w, (D.readings.input j.as.name).program.verify
          ((Q.map (leg _ (Set.mem_range_self (start e)))).mapTerm (x (start e)))
          ((Q.map (leg _ (Set.mem_range_self (finish e)))).mapTerm (x (finish e)))
          .modulo w := by
  let : IsFiltered (Quotient d.shape.index.relation) := d.filtered D.cone
  let Q := D.quotientPaths many ⋙ PathTheory.closure
  let atSite : V → Quotient d.shape.index.relation := fun v => d.shape.index.project.obj (site v)
  refine (OperationalColimits.simultaneous Q atSite x start finish (fun _ => .modulo)).trans ?_
  refine exists_congr fun j => exists_congr fun leg => ?_
  have hload : load r lookup (d.vertices.entries[j.as.name]).site =
      .ok (D.readings.input j.as.name).stage := D.readings.installed j.as.name
  have hwit : (D.readings.input j.as.name).Witnessed := (D.readings.input j.as.name).witnessed
  have hStepEquiv : ∀ (a b : (D.readings.input j.as.name).program.State),
      Test.holds (D.readings.input j.as.name).program.sourceGraph.closure a b .modulo ↔
      Test.holds (D.readings.input j.as.name).program.sourceGraph a b .modulo := by
    intro a b
    change (D.readings.input j.as.name).program.sourceGraph.closure.closure.Step a b ↔
      (D.readings.input j.as.name).program.sourceGraph.closure.Step a b
    constructor
    · rintro ⟨z, ms, eqv⟩
      have flat : ∀ {u v : (D.readings.input j.as.name).program.State},
          (D.readings.input j.as.name).program.sourceGraph.closure.MultiStep u v →
          (D.readings.input j.as.name).program.sourceGraph.closure.Step u v := by
        intro u v m
        exact GSLT.MultiStep.rec (S := (D.readings.input j.as.name).program.sourceGraph.closure)
          (motive := fun s t _ => (D.readings.input j.as.name).program.sourceGraph.closure.Step s t)
          (fun s => ⟨s, GSLT.MultiStep.refl (S := (D.readings.input j.as.name).program.sourceGraph) s, Relation.EqvGen.refl s⟩)
          (fun st _ ih => GSLT.closure_step_trans st ih)
          m
      exact (D.readings.input j.as.name).program.sourceGraph.closure.rewrites_resp_right
        (flat ms) eqv
    · intro h
      exact GSLT.closure_step_of_step h
  refine ⟨fun h => ⟨hload, hwit, fun e =>
      ((D.readings.input j.as.name).program.verifies .modulo _ _).mpr ((hStepEquiv _ _).mp (h e))⟩,
    fun ⟨_, _, h⟩ e =>
      (hStepEquiv _ _).mpr (((D.readings.input j.as.name).program.verifies .modulo _ _).mp (h e))⟩

include D in
theorem reachesTip (i : Fin (n + 1)) :
    (d.shape.index.read (d.shape.graph.point i) (d.route i)).map Sigma.fst =
      some (d.shape.graph.point d.tip) := by
  have checked := D.cone
  simp only [Square.check, Bool.and_eq_true, beq_iff_eq] at checked
  exact (d.shape.index.routes_iff _ d.shape.nonempty _ _).mp checked.1.1
    (d.shape.graph.point i) (List.mem_toFinset.mp (d.shape.member _))

/-- The arrow is decoded from the written word, including its indices
when several edges share the same source, target or label. -/
def tipLeg (i : Fin (n + 1)) :
    d.shape.graph.point i ⟶ d.shape.graph.point d.tip :=
  d.shape.index.leg _ _ (d.route i) (D.reachesTip i)

theorem tipLeg_read (i : Fin (n + 1)) :
    d.shape.index.read (d.shape.graph.point i) (d.route i) =
      some ⟨d.shape.graph.point d.tip, D.tipLeg i⟩ :=
  d.shape.index.leg_read (D.reachesTip i)

def toTip (i : Fin (n + 1)) :
    Projection (D.readings.input i) (D.readings.input d.tip) :=
  D.observationAction.project d.shape.graph.free (D.tipLeg i)

/-- The typed projection and the syntax reader select the same route
after the change of index, even for an empty prefix. -/
theorem plan_words {plan : Receiving.Plan n} (action : DeclaredSquare r lookup parseMap plan.square)
    {start leg : Atom} {actions : List Receiving.Hop} (ok : planRoute plan start leg = .ok actions) :
    ∃ (source : Vertex) (i : Fin (n + 1)) (lead path : List Receiving.Hop),
      (source, i, lead) ∈ plan.origins ∧
      plan.square.shape.index.read (plan.square.shape.graph.point i) (plan.square.route i) =
        some ⟨plan.square.shape.graph.point plan.square.tip, action.tipLeg i⟩ ∧
      (plan.square.route i).mapM (fun j => match plan.maps[j]? with
        | some link => (pure link : Decode Receiving.Hop)
        | none => throw "missing generator") = .ok path ∧
      actions = lead ++ path := by
  obtain ⟨_,orig,i,lead,path,_,found,rows,split,_⟩ := route_through_split plan ok
  exact ⟨orig,i,lead,path,List.mem_of_find?_eq_some found,action.tipLeg_read i,rows,split⟩

/-- All the local observations in a batch can be asked at the written
tip when each generating action preserves a single step. -/
theorem tests_at_tip (one : D.observationAction.single d.shape.graph.free)
    {m : Nat} (site : Fin m → Fin (n+1)) (t : Fin m → Test)
    (x y : ∀ k, (D.readings.input (site k)).program.State)
    (valid : ∀ k, ∃ w, (D.readings.input (site k)).program.verify (x k) (y k) (t k) w) :
    ∀ k, ∃ w, (D.readings.input d.tip).program.verify
      ((D.toTip (site k)).point (x k)) ((D.toTip (site k)).point (y k)) (t k) w := by
  intro k
  obtain ⟨w,ok⟩ := valid k
  exact (D.toTip (site k)).fresh (D.observationAction.one _ one (D.tipLeg (site k))) _ _ _ w ok

theorem paths_at_tip (many : D.observationAction.expansions d.shape.graph.free)
    {m : Nat} (site : Fin m → Fin (n+1))
    (x y : ∀ k, (D.readings.input (site k)).program.State)
    (valid : ∀ k, ∃ w, (D.readings.input (site k)).program.verify (x k) (y k) .modulo w) :
    ∀ k, ∃ w, (D.readings.input d.tip).program.verify
      ((D.toTip (site k)).point (x k)) ((D.toTip (site k)).point (y k)) .modulo w := by
  intro k
  obtain ⟨w,ok⟩ := valid k
  exact (D.toTip (site k)).fresh_path
    (obsAllExpands D.observationAction _ many (D.tipLeg (site k))) _ _ w ok

end DeclaredSquare

/-- A verified chain of declared `Receiving.Hop`s along a reindexing (`along`) leg,
connecting an origin `Submission` through intermediate stages to a target `Submission`. -/
inductive VerifiedHopChain (parseMap : Interpret) :
    Submission → Submission → List Receiving.Hop → Type where
  | nil (A : Submission) : VerifiedHopChain parseMap A A []
  | cons {A B C : Submission} {label : Atom} {hs : List Receiving.Hop}
      (edge : DeclaredEdge parseMap A B label)
      (rest : VerifiedHopChain parseMap B C hs) :
      VerifiedHopChain parseMap A C (edge.hop :: hs)

namespace VerifiedHopChain

variable {parseMap : Interpret}

def toProjection {A B : Submission} {hs : List Receiving.Hop} :
    VerifiedHopChain parseMap A B hs → Projection A B
  | .nil A => projId A
  | .cons edge rest => projComp edge.toProjection rest.toProjection

def allPreservesSteps {A B : Submission} {hs : List Receiving.Hop} :
    VerifiedHopChain parseMap A B hs → Prop
  | .nil _ => True
  | .cons edge rest => edge.toProjection.preservesSteps ∧ rest.allPreservesSteps

def allExpands {A B : Submission} {hs : List Receiving.Hop} :
    VerifiedHopChain parseMap A B hs → Prop
  | .nil _ => True
  | .cons edge rest => edge.toProjection.expands ∧ rest.allExpands

def allOutgoing {A B : Submission} {hs : List Receiving.Hop} :
    VerifiedHopChain parseMap A B hs → Prop
  | .nil _ => True
  | .cons edge rest => (∀ x, edge.toProjection.outgoing x) ∧ rest.allOutgoing

def allIncoming {A B : Submission} {hs : List Receiving.Hop} :
    VerifiedHopChain parseMap A B hs → Prop
  | .nil _ => True
  | .cons edge rest => (∀ x, edge.toProjection.incoming x) ∧ rest.allIncoming

def allReflectsEquations {A B : Submission} {hs : List Receiving.Hop} :
    VerifiedHopChain parseMap A B hs → Prop
  | .nil _ => True
  | .cons edge rest => reflectsEquations edge.toProjection ∧ rest.allReflectsEquations

theorem preservesSteps {A B : Submission} {hs : List Receiving.Hop}
    (c : VerifiedHopChain parseMap A B hs) (ok : c.allPreservesSteps) :
    c.toProjection.preservesSteps := by
  induction c with
  | nil A => exact preservesSteps_id A
  | cons edge rest ih => exact preservesSteps_comp ok.1 (ih ok.2)

theorem expands {A B : Submission} {hs : List Receiving.Hop}
    (c : VerifiedHopChain parseMap A B hs) (ok : c.allExpands) :
    c.toProjection.expands := by
  induction c with
  | nil A => exact expands_id A
  | cons edge rest ih => exact expands_comp ok.1 (ih ok.2)

theorem outgoing {A B : Submission} {hs : List Receiving.Hop}
    (c : VerifiedHopChain parseMap A B hs) (ok : c.allOutgoing) (x : A.program.State) :
    c.toProjection.outgoing x := by
  induction c with
  | nil A => exact outgoing_id A x
  | cons edge rest ih => exact outgoing_comp (ok.1 x) (ih ok.2 (edge.point x))

theorem incoming {A B : Submission} {hs : List Receiving.Hop}
    (c : VerifiedHopChain parseMap A B hs) (ok : c.allIncoming) (x : A.program.State) :
    c.toProjection.incoming x := by
  induction c with
  | nil A => exact incoming_id A x
  | cons edge rest ih => exact incoming_comp (ok.1 x) (ih ok.2 (edge.point x))

theorem reflectsEquations {A B : Submission} {hs : List Receiving.Hop}
    (c : VerifiedHopChain parseMap A B hs) (ok : c.allReflectsEquations) :
    FamilyInterpretation.reflectsEquations c.toProjection := by
  induction c with
  | nil A => exact reflectsEquations_id A
  | cons edge rest ih => exact reflectsEquations_comp ok.1 (ih ok.2)

theorem point_image {A B : Submission} {hs : List Receiving.Hop}
    (c : VerifiedHopChain parseMap A B hs)
    {a : Atom} {x : A.program.State} (inA : displaysPoint A.program a x) :
    ∃ b, throughHops hs a = .ok b ∧ displaysPoint B.program b (c.toProjection.point x) := by
  induction c generalizing a with
  | nil => exact ⟨a,rfl,inA⟩
  | cons edge rest ih =>
    obtain ⟨mid,hm,atMid⟩ := edge.syntaxAction.endpoints a x inA
    obtain ⟨b,hb,atB⟩ := ih atMid
    exact ⟨b,by rw [through_cons,hm]; exact hb,atB⟩

theorem fact_image {A B : Submission} {hs : List Receiving.Hop}
    (c : VerifiedHopChain parseMap A B hs)
    {a : Atom} {q : A.Claim} (inA : displaysFact A.program a q) :
    ∃ b, throughHops hs a = .ok b ∧ displaysFact B.program b (c.toProjection.claim q) := by
  induction c generalizing a with
  | nil => exact ⟨a,rfl,inA⟩
  | cons edge rest ih =>
    obtain ⟨mid,hm,atMid⟩ := edge.syntaxAction.facts a q inA
    obtain ⟨b,hb,atB⟩ := ih atMid
    exact ⟨b,by rw [through_cons,hm]; exact hb,atB⟩

end VerifiedHopChain

/-- The incoming leg must be one of the declarations of this plan,
with the actual submission of the selected origin. -/
structure OriginLeg {n : Nat} (plan : Receiving.Plan n)
    (D : DeclaredSquare r lookup parseMap plan.square)
    (S₀ : Submission) (i : Fin (n + 1)) where
  source : Vertex
  lead : List Receiving.Hop
  declared : (source,i,lead) ∈ plan.origins
  selected : submit r lookup source.site = .ok S₀
  chain : VerifiedHopChain parseMap S₀ (D.readings.input i) lead

/-- Compose a declared change of index with an internal path. -/
def reindexedProjection {n : Nat} (plan : Receiving.Plan n)
    (D : DeclaredSquare r lookup parseMap plan.square)
    {S₀ : Submission} {i j : Fin (n + 1)}
    (leg : OriginLeg plan D S₀ i)
    (u : plan.square.shape.graph.point i ⟶ plan.square.shape.graph.point j) :
    Projection S₀ (D.readings.input j) :=
  projComp leg.chain.toProjection (D.observationAction.project plan.square.shape.graph.free u)

theorem reindexed_preserves_and_fresh {n : Nat} (plan : Receiving.Plan n)
    (D : DeclaredSquare r lookup parseMap plan.square)
    {S₀ : Submission} {i j : Fin (n + 1)}
    (leg : OriginLeg plan D S₀ i)
    (u : plan.square.shape.graph.point i ⟶ plan.square.shape.graph.point j)
    (hChain : leg.chain.allPreservesSteps)
    (hSq : D.observationAction.single plan.square.shape.graph.free) :
    let P := reindexedProjection plan D leg u
    P.preservesSteps ∧
    (∀ (t : Test) (x y : S₀.program.State) (w : S₀.program.Evidence t),
      S₀.program.verify x y t w →
        ∃ v, (D.readings.input j).program.verify (P.point x) (P.point y) t v) := by
  have hStep : (reindexedProjection plan D leg u).preservesSteps :=
    preservesSteps_comp (leg.chain.preservesSteps hChain)
      (D.observationAction.one plan.square.shape.graph.free hSq u)
  exact ⟨hStep, fun t x y w ok => (reindexedProjection plan D leg u).fresh hStep t x y w ok⟩

theorem reindexed_expands_and_fresh_path {n : Nat} (plan : Receiving.Plan n)
    (D : DeclaredSquare r lookup parseMap plan.square)
    {S₀ : Submission} {i j : Fin (n + 1)}
    (leg : OriginLeg plan D S₀ i)
    (u : plan.square.shape.graph.point i ⟶ plan.square.shape.graph.point j)
    (hChain : leg.chain.allExpands)
    (hSq : D.observationAction.expansions plan.square.shape.graph.free) :
    let P := reindexedProjection plan D leg u
    P.expands ∧
    (∀ (x y : S₀.program.State) (w : S₀.program.Evidence .modulo),
      S₀.program.verify x y .modulo w →
        ∃ v, (D.readings.input j).program.verify (P.point x) (P.point y) .modulo v) := by
  have hExp : (reindexedProjection plan D leg u).expands :=
    expands_comp (leg.chain.expands hChain)
      (obsAllExpands D.observationAction plan.square.shape.graph.free hSq u)
  exact ⟨hExp, fun x y w ok => (reindexedProjection plan D leg u).fresh_path hExp x y w ok⟩

theorem reindexed_modal {Atom : Type*} {n : Nat} (plan : Receiving.Plan n)
    (D : DeclaredSquare r lookup parseMap plan.square)
    {S₀ : Submission} {i j : Fin (n + 1)}
    (leg : OriginLeg plan D S₀ i)
    (u : plan.square.shape.graph.point i ⟶ plan.square.shape.graph.point j)
    (hChainStep : leg.chain.allPreservesSteps)
    (hSqStep : D.observationAction.single plan.square.shape.graph.free)
    (hChainOut : leg.chain.allOutgoing)
    (hSqOut : ∀ {a b} (e : a ⟶ b), listed plan.square.shape.index.arrows e →
      ∀ x, (D.observationAction.project plan.square.shape.graph.free e).outgoing x)
    (V : Atom → EquationPredicate (D.readings.input j).program.sourceGraph)
    (Q : EquationPredicate (D.readings.input j).program.sourceGraph)
    (φ : HennessyMilner.Formula Atom Unit)
    (x y : S₀.program.State) :
    let P := reindexedProjection plan D leg u
    let one := preservesSteps_comp (leg.chain.preservesSteps hChainStep)
      (D.observationAction.one plan.square.shape.graph.free hSqStep u)
    let pull := (P.operational one).equationMap.pullback
    let fromTarget := fun a => pull (V a)
    (allNext (pull Q) x → allNext Q (P.point x)) ∧
    ((logic V).sat φ (P.point x) ↔ (logic fromTarget).sat φ x) ∧
    ((observed V).Bisimilar (P.point x) (P.point y) ↔ (observed fromTarget).Bisimilar x y) ∧
    (semanticReach S₀.program.sourceGraph (pull Q) x ↔
      semanticReach (D.readings.input j).program.sourceGraph Q (P.point x)) ∧
    (mustReach (pull Q) x ↔ mustReach Q (P.point x)) := by
  let P := reindexedProjection plan D leg u
  let one := preservesSteps_comp (leg.chain.preservesSteps hChainStep)
    (D.observationAction.one plan.square.shape.graph.free hSqStep u)
  have hout : ∀ z, P.outgoing z := fun z =>
    outgoing_comp (leg.chain.outgoing hChainOut z)
      (obsAllOutgoing D.observationAction plan.square.shape.graph.free hSqOut u
        (leg.chain.toProjection.point z))
  have obs := P.observations one hout V φ x y
  have reach := P.reachability one hout Q x
  exact ⟨(P.boxes one).1.mp hout Q x, obs.1, obs.2, reach.1, reach.2⟩

theorem reindexed_incoming {n : Nat} (plan : Receiving.Plan n)
    (D : DeclaredSquare r lookup parseMap plan.square)
    {S₀ : Submission} {i j : Fin (n + 1)}
    (leg : OriginLeg plan D S₀ i)
    (u : plan.square.shape.graph.point i ⟶ plan.square.shape.graph.point j)
    (hChainIn : leg.chain.allIncoming)
    (hSqIn : ∀ {a b} (e : a ⟶ b), listed plan.square.shape.index.arrows e →
      ∀ x, (D.observationAction.project plan.square.shape.graph.free e).incoming x)
    (x : S₀.program.State) : (reindexedProjection plan D leg u).incoming x :=
  incoming_comp (leg.chain.incoming hChainIn x)
    (obsAllIncoming D.observationAction plan.square.shape.graph.free hSqIn u
      (leg.chain.toProjection.point x))

theorem reindexed_reflects {n : Nat} (plan : Receiving.Plan n)
    (D : DeclaredSquare r lookup parseMap plan.square)
    {S₀ : Submission} {i j : Fin (n + 1)}
    (leg : OriginLeg plan D S₀ i)
    (u : plan.square.shape.graph.point i ⟶ plan.square.shape.graph.point j)
    (hChainRefl : leg.chain.allReflectsEquations)
    (hSqRefl : ∀ {a b} (e : a ⟶ b), listed plan.square.shape.index.arrows e →
      reflectsEquations (D.observationAction.project plan.square.shape.graph.free e))
    : reflectsEquations (reindexedProjection plan D leg u) :=
  reflectsEquations_comp (leg.chain.reflectsEquations hChainRefl)
    (obsAllReflectsEquations D.observationAction plan.square.shape.graph.free hSqRefl u)

end DeclaredFamilyBridge

end Mettapedia.GSLT.FamilyInterpretation
