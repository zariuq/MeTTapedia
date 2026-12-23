module

public import Mettapedia.GSLT.Compilation.Correctness.Families.GraphFamilies
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.PathComposition
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.StrictRules
public import Mettapedia.GSLT.Compilation.Correctness.Observations.PathsAtSorts

/-!
# The limit of the rule systems of a family

A family of positive facts has a limit in which every true statement of
a stage is an axiom. If each generating arrow also acts on open
derivations, the family has the limit of its rule systems. A derivation
there can combine rules of different stages and can use hypotheses.

Both limits give the same answer to a question at the stage where it was
written, unless the question is about a single step. In the limit of the
facts a step means a path, in the limit of the rules it means one step.
The parts of an answer about a path make one path only if they compose,
so this is assumed for the first state of each question about a path. It
holds at every sort that has one display up to conversion.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation.Positive

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (Represents)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.GSLT.Control.ListedStageRoutes (listed)
open PresentedRoutes IndCompiler IndCompiler.Contextual DependentJudgments
open Receiving (ActionOf OpenInterpretation positive positive_image)
open Program (Reads)
open Motion (observe)

/-- The images of single rules determine the action on open derivations. -/
theorem open_iff_images {s t : Submission} (u : ActionOf s.program t.program) :
    OpenInterpretation u ↔ Images s t u.claim := by
  refine ⟨fun act => act.obligations.toImages,fun rules ps x proof => ?_⟩
  obtain ⟨f,same⟩ := (images_iff s t u.claim).mp rules
  have moved := (systems.map f).derives (Δ := (· ∈ ps.map u.claim))
    (fun y member => by rw [same]; exact .hyp (List.mem_map_of_mem member)) proof
  rwa [same] at moved

/-- At one stage the two readings of a question differ only for steps,
and for a path whose parts do not compose. -/
theorem closed_iff_answers {A : Program} {q : A.Claim} (visible : positive A q)
    (still : ∀ x y, observe q.val ≠ .step x y) (sorts : A.Composable q) :
    A.closed q ↔ Family.answers A q := by
  refine ⟨fun proof => ⟨visible,.proved proof⟩,fun known => ?_⟩
  cases known.2 with
  | step seen _ => exact absurd seen (still _ _)
  | path seen go => exact ((sorts _ _ seen).path_answer seen).mp go
  | proved proof => exact proof

namespace Family

variable {K : Type} [SmallCategory K] [DecidableEq K] {Q : Presentation K} (t : Family Q)

/-- Every generating arrow acts on open derivations. -/
def Open : Prop :=
  ∀ {i j : K} (u : i ⟶ j), listed Q.arrows u → OpenInterpretation (t.action u)

variable {t} (opens : t.Open)

/-- The same languages and maps of questions, now between rule systems. -/
def ruleActions : Actions Q where
  input := t.input
  act u := (t.action u).claim
  unit := t.unit
  join := t.compose
  images u given := (open_iff_images _).mp (opens u given)
  agree := t.agree

variable (free : Q.Free) (certs : Q.Supported)

/-- The rule systems of all stages, with routes identified by the equations. -/
noncomputable abbrev installed : IndDiagram Contextual.Language :=
  Q.diagram free certs ((ruleActions opens).diagram free) ((ruleActions opens).respects free)

/-- The rules of all stages together. -/
noncomputable abbrev ruleLimit : InferenceTheory.{0} :=
  InferenceTheory.ambient ((installed opens free certs).F ⋙ systems)

/-- A question at its own stage, as a judgment of the limit. -/
noncomputable abbrev placed {k : K} (q : (t.input k).Claim) :
    (ruleLimit opens free certs).Judgment :=
  InferenceTheory.inject ((installed opens free certs).F ⋙ systems) (Q.project.obj k) q

/-- The rules of all stages prove a question exactly when some later
stage proves its image. -/
theorem rules_iff {k : K} (q : (t.input k).Claim) :
    (ruleLimit opens free certs).Holds (placed opens free certs q) ↔
      ∃ (l : K) (u : k ⟶ l), (t.input l).program.closed ((t.action u).claim q) := by
  refine (InferenceTheory.holds_iff ((installed opens free certs).F ⋙ systems)
    (i := Q.project.obj k) q).trans ?_
  constructor
  · rintro ⟨⟨l⟩,f,proof⟩
    obtain ⟨u,rfl⟩ := Q.project.map_surjective (X := k) (Y := l) f
    exact ⟨l,u,(Program.closed_iff _ _).mpr proof⟩
  · rintro ⟨l,u,proof⟩
    exact ⟨Q.project.obj l,Q.project.map u,(Program.closed_iff _ _).mp proof⟩

theorem facts_iff {k : K} (q : (t.input k).Claim) :
    (InferenceTheory.ambient (t.whole free certs).F).Holds
        (InferenceTheory.inject (t.whole free certs).F (Q.project.obj k) q) ↔
      ∃ (l : K) (u : k ⟶ l), answers (t.input l).program ((t.action u).claim q) := by
  refine (InferenceTheory.holds_iff (t.whole free certs).F (i := Q.project.obj k) q).trans ?_
  constructor
  · rintro ⟨⟨l⟩,f,proof⟩
    obtain ⟨u,rfl⟩ := Q.project.map_surjective (X := k) (Y := l) f
    exact ⟨l,u,(statements_iff _ _).mp proof⟩
  · rintro ⟨l,u,known⟩
    exact ⟨Q.project.obj l,Q.project.map u,(statements_iff _ _).mpr known⟩

/-- A positive question that is not about a single step has one meaning
in both limits. For a path, the answers of each later stage have to
compose from its first state. -/
theorem limits_agree {k : K} {q : (t.input k).Claim} (visible : positive (t.input k).program q)
    (still : ∀ x y, observe q.val ≠ .step x y)
    (sorts : ∀ (l : K) (u : k ⟶ l), (t.input l).program.Composable ((t.action u).claim q)) :
    (ruleLimit opens free certs).Holds (placed opens free certs q) ↔
      (InferenceTheory.ambient (t.whole free certs).F).Holds
        (InferenceTheory.inject (t.whole free certs).F (Q.project.obj k) q) := by
  refine (rules_iff opens free certs q).trans ((facts_iff free certs q).trans ?_).symm
  refine exists_congr fun l => exists_congr fun u =>
    (closed_iff_answers ((positive_image _ _).trans visible) ?_ (sorts l u)).symm
  intro x y seen
  rw [ActionOf.shape] at seen
  cases own : observe q.val with
  | step a b => exact still _ _ own
  | _ => rw [own] at seen; cases seen

/-- An image at a later stage is the same judgment of the limit. -/
theorem placed_later {k l : K} (u : k ⟶ l) (q : (t.input k).Claim) :
    placed opens free certs ((t.action u).claim q) = placed opens free certs q :=
  InferenceTheory.along ((installed opens free certs).F ⋙ systems) (Q.project.map u) q

/-! ### Searching and running -/

section Batch

variable {m : Nat} (sites : List K) (ne : sites ≠ []) (links : List Nat)

/-- The search for positive facts decides derivability from the rules of
all stages. -/
theorem search_in_rules (src : Fin m → sites.toFinset) (q : ∀ i, (t.input (src i).val).Claim)
    (inside : Q.Inside sites.toFinset links)
    (visible : ∀ i, positive (t.input (src i).val).program (q i))
    (still : ∀ i x y, observe (q i).val ≠ .step x y)
    (sorts : ∀ i (l : K) (u : (src i).val ⟶ l),
      (t.input l).program.Composable ((t.action u).claim (q i))) :
    (∃ n, t.search free sites ne links src q n) ↔
      ∀ i, (ruleLimit opens free certs).Holds (placed opens free certs (q i)) :=
  (t.compile_iff free sites ne links src q certs inside).trans (forall_congr' fun i =>
    (limits_agree opens free certs (visible i) (still i) (sorts i)).symm)

/-- Questions with hypotheses from several stages. All rules, including
those for single steps, act at one stage in one execution. -/
theorem compile_open {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Interface.Frames Tm Hom) (a : Obj) (prior : G)
    {V : Type} (src : V → sites.toFinset) (claim : ∀ v, (t.input (src v).val).Claim)
    (hs : Fin m → List V) (goals : Fin m → V) (inside : Q.Inside sites.toFinset links) :
    let F := (ruleActions opens).diagram free
    let here v := placed opens free certs (claim v)
    let holds := ∀ i, (ruleLimit opens free certs).Derives (· ∈ (hs i).map here) (here (goals i))
    ((∃ n answer, issue Q F sites ne links src claim hs goals n = some answer) ↔ holds) ∧
    (holds ↔ ∃ k word legs, Q.Certified sites.toFinset links k word legs ∧
      (t.input k).Witnessed ∧
      Code.execute X a prior (Diagrams.receive (F ⋙ systems) sites src claim hs goals k legs)) :=
  (ruleActions opens).correspondence X a prior free certs sites ne links src claim hs goals inside

end Batch

/-! ### Questions as they are written -/

section Written

variable {s : Nat} {stage : Fin s → Submission}

/-- A positive question that is not about a single step. -/
inductive Settled : Ask stage → Prop
  | between (i j x y) : Settled (.between i j x y)
  | sequent {i : Fin s} {q : (stage i).Claim} (visible : positive (stage i).program q)
      (still : ∀ x y, observe q.val ≠ .step x y) : Settled (.sequent i q)

variable (a : ∀ i, t.Offer (stage i))

/-- At each later stage path answers compose from the state at which the
question starts. This says nothing about a question that is not about a
path. -/
def Composable : Ask stage → Prop
  | .sequent i q => ∀ (l : K) (u : (a i).landing ⟶ l),
      (t.input l).program.Composable ((t.action u).claim ((a i).leg.claim q))
  | .between i _ x _ => ∀ (l : K) (u : (a i).landing ⟶ l),
      (t.input l).program.Composes ((t.action u).state ((a i).leg.state x))

variable {a} in
theorem Composable.of_retypes (sorts : ∀ l, (t.input l).program.Retypes) :
    ∀ q : Ask stage, Composable a q
  | .sequent _ _ => fun l _ => Program.Retypes.composable (sorts l) _
  | .between _ _ _ _ => fun l _ => Program.Retypes.composes (sorts l) _

/-- What a question says about the rules of all stages. The images of two
states are connected when these rules prove a path between them. -/
def Provable : Ask stage → Prop
  | .sequent i q =>
    (ruleLimit opens free certs).Holds (placed opens free certs ((a i).leg.claim q))
  | .between i j x y => ∃ (k : K) (f : (a i).landing ⟶ k) (g : (a j).landing ⟶ k)
      (c : (t.input k).Claim), observe c.val = .path ((t.action f).state ((a i).leg.state x)).val
        ((t.action g).state ((a j).leg.state y)).val ∧
      (ruleLimit opens free certs).Holds (placed opens free certs c)

/-- The meaning of a written question in the limit of the facts is its
derivability from the rules of all stages. -/
theorem provable_iff {q : Ask stage} (settled : Settled q) (sorts : Composable a q) :
    Provable opens free certs a q ↔ t.Meaning free certs a q := by
  cases settled with
  | @sequent i q visible still =>
    refine limits_agree opens free certs ((positive_image _ _).trans visible) ?_ sorts
    intro x y seen
    rw [ActionOf.shape] at seen
    cases own : observe q.val with
    | step a b => exact still _ _ own
    | _ => rw [own] at seen; cases seen
  | between i j x y =>
    constructor
    · rintro ⟨k,f,g,c,seen,proof⟩
      obtain ⟨l,u,done⟩ := (rules_iff opens free certs c).mp proof
      have go : (t.input l).program.Reaches
          ((t.action u).state ((t.action f).state ((a i).leg.state x)))
          ((t.action u).state ((t.action g).state ((a j).leg.state y))) := by
        refine .of_path ?_ done
        rw [ActionOf.shape,seen]
        rfl
      rw [← t.state_comp,← t.state_comp] at go
      exact ⟨l,f ≫ u,g ≫ u,go⟩
    · rintro ⟨k,f,g,go⟩
      obtain ⟨depth,context,given⟩ := go.same_context
      obtain ⟨c,seen⟩ := Program.path_question depth context given
      refine ⟨k,f,g,c,seen,(rules_iff opens free certs c).mpr ⟨k,𝟙 k,?_⟩⟩
      rw [t.unit]
      exact ((sorts k f).path_answer seen).mp go

end Written

/-! ### A client diagram with rules of its own -/

section Morphism

variable {E : Type} {n : Nat} {G : NamedGraph (Fin n) E} {d : Family G.presentation}
  (own : d.Open) (certs' : G.presentation.Supported) (a : ∀ i, t.Offer (d.sources i))
  (legs : ∀ i, OpenInterpretation (a i).leg)

/-- The image of a stage as a map of its rule system. -/
def legRules (i : G.Index) :
    ((ruleActions own).diagram G.free).obj i ⟶
      ((ruleActions opens).diagram free).obj (a (G.name i)).landing :=
  arrow (s := d.input i) (t := t.input (a (G.name i)).landing) (a (G.name i)).leg.claim
    ((open_iff_images _).mp (legs _))

/-- A commuting square of images commutes for the rule systems. -/
theorem rule_square {links : List (Link d.sources)} (all : d.Lists links)
    (ok : ∀ l ∈ links, ∃ k r, t.Commutes a l k r) {i j : G.Index} (u : i ⟶ j)
    (given : listed G.presentation.arrows u) :
    (installed opens free certs).EventuallyEqual
      (j := Q.project.obj (a (G.name j)).landing) (k := Q.project.obj (a (G.name i)).landing)
      (((ruleActions own).diagram G.free).map u ≫ legRules opens free own a legs j)
      (legRules opens free own a legs i) := by
  obtain ⟨k,l,r,agree⟩ := (changeOf all a ok).later u given
  refine ⟨Q.project.obj k,Q.project.map l,Q.project.map r,?_⟩
  apply InducedCategory.hom_ext
  apply InferenceTheory.Translation.ext
  funext q
  exact agree q

/-- Images that commute with the arrows of the client give one map from
its rules to the rules of the receiving family. -/
theorem rule_map {links : List (Link d.sources)} (all : d.Lists links)
    (ok : ∀ l ∈ links, ∃ k r, t.Commutes a l k r) :
    ∃! f : (installed own G.free certs').value ⟶ (installed opens free certs).value,
      ∀ i : G.Index, Represents f (G.presentation.project.obj i)
        (Q.project.obj (a (G.name i)).landing) (legRules opens free own a legs i) :=
  one_map_of_generators G.presentation Q ((ruleActions own).diagram G.free)
    ((ruleActions opens).diagram free) (fun i => (a (G.name i)).landing)
    (legRules opens free own a legs) G.free certs' ((ruleActions own).respects G.free)
    free certs ((ruleActions opens).respects free) fun {i j} u given =>
      ((installed opens free certs).eq_iff (j := Q.project.obj (a (G.name j)).landing)
        (k := Q.project.obj (a (G.name i)).landing)
        (((ruleActions own).diagram G.free).map u ≫ legRules opens free own a legs j)
        (legRules opens free own a legs i)).mpr
          (rule_square opens free certs own a legs all ok u given)

/-- A question written at a stage of the client keeps its place in the
limit of the client. After the map it is derivable from the rules of the
receiving family exactly when its image is. -/
theorem provable_after {f : (installed own G.free certs').value ⟶ (installed opens free certs).value}
    (rep : ∀ i : G.Index, Represents f (G.presentation.project.obj i)
      (Q.project.obj (a (G.name i)).landing) (legRules opens free own a legs i))
    (i : Fin n) (q : (d.sources i).Claim) :
    Provable opens free certs a (.sequent i q) ↔ (ruleLimit opens free certs).Holds
      ((InferenceTheory.transport (IndDiagram.mapHom systems f)).map
        (placed own G.free certs' (k := G.point i) q)) := by
  have moved := InferenceTheory.transport_inject ((rep (G.point i)).map systems) q
  unfold Provable
  exact iff_of_eq (congrArg _ moved.symm)

end Morphism

end Family

/-- For a family over a graph the arrows of the graph are the generators. -/
theorem GraphFamily.family_open {V E : Type} [DecidableEq V] {G : NamedGraph V E}
    (d : GraphFamily G) (laws : ∀ {i j : G.Index} (u v : i ⟶ j), G.presentation.relation u v →
      ∀ q, (d.along u).claim q = (d.along v).claim q)
    (each : ∀ {i j : G.Index} (e : G.Link i j), OpenInterpretation (d.act e)) :
    (d.family laws).Open := by
  rintro i j u ⟨k,hk⟩
  change (Encodable.decode₂ (PresentedRoutes.Edge (NamedGraph.Vertex G)) k).map
    PresentedRoutes.Edge.lift = some ⟨i,j,u⟩ at hk
  obtain ⟨⟨a,b,e⟩,_,eq⟩ := Option.map_eq_some_iff.mp hk
  cases eq
  change OpenInterpretation (d.along ((Paths.of _).map e))
  rw [d.along_arrow e]
  exact each e

#print axioms open_iff_images
#print axioms closed_iff_answers
#print axioms Family.rules_iff
#print axioms Family.facts_iff
#print axioms Family.limits_agree
#print axioms Family.search_in_rules
#print axioms Family.compile_open
#print axioms Family.provable_iff
#print axioms Family.rule_map
#print axioms Family.provable_after
#print axioms GraphFamily.family_open

end Mettapedia.GSLT.FamilyInterpretation.Positive
