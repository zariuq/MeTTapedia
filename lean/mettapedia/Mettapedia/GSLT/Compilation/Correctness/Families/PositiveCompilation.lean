module

public import Mettapedia.GSLT.Compilation.Correctness.Families.CommutingActions
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.PositiveImages

/-!
# Compiling the positive observations of a presented family

A local guard can have a negative answer after a change of language.
Only positive statements enter this colimit. A step at this observation
scale asks for a path, so an interpretation may expand it or identify
its ends. For individual steps use the stronger action on rules.

The search dovetails finite words with lists of local requests. Its
execution at the selected receiver uses the unmodified contextual rule
program, with the original enquiring contexts and endpoint sorts.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation

open _root_.CategoryTheory
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Computability.PrefixEnumeration (Enumeration)
open PresentedRoutes IndCompiler IndCompiler.Contextual
open FamilyReading.Receiving (Plan ActionOf PositiveImages positive positive_image)
open Program (Reads)

namespace Positive

def statements (A : Program) : InferenceTheory.{0} where
  Judgment := A.Claim
  rule q ps := ps = [] ∧ positive A q ∧ Reads (.any A) q

theorem statements_iff (A : Program) (q : (statements A).Judgment) :
    (statements A).Holds q ↔ positive A q ∧ Reads (.any A) q := by
  constructor
  · intro proof
    cases proof with
    | hyp none => exact none.elim
    | infer rule _ => exact rule.2
  · exact fun known => .infer (ps := []) ⟨rfl,known⟩ (by simp)

def code (A : Program) : Code (statements A) where
  Label := List A.Claim × Nat
  claims := A.code.claims
  labels := A.code.claims.lists.product (Enumeration.encodable Nat)
  read q input := if positive A q then A.pathRead q input else none
  presents q ps := by
    change ps = [] ∧ positive A q ∧ Reads (.any A) q ↔ _
    by_cases ok : positive A q
    · simp only [ok,true_and]
      exact A.pathRead_iff q ps
    · simp [ok]

open Mettapedia.GSLT.Control.ListedStageRoutes (listed)

variable {J : Type} [SmallCategory J] [DecidableEq J]

/-- Only generating links need local rule proofs. The syntax tables
determine the action of a composite. -/
structure Family (P : Presentation J) where
  input : J → Submission
  action : ∀ {i j : J}, (i ⟶ j) → ActionOf (input i).program (input j).program
  unit : ∀ i q, (action (𝟙 i)).claim q = q
  compose : ∀ {i j k : J} (u : i ⟶ j) (v : j ⟶ k) q,
    (action (u ≫ v)).claim q = (action v).claim ((action u).claim q)
  agree : ∀ {i j : J} (u v : i ⟶ j), P.relation u v → ∀ q, (action u).claim q = (action v).claim q
  localImages : ∀ {i j} (u : i ⟶ j), listed P.arrows u →
    PositiveImages (action u) (.any (input j).program)

namespace Family

variable {P : Presentation J} (d : Family P) (free : P.Free)

def answers (A : Program) (q : A.Claim) : Prop := positive A q ∧ Reads (.any A) q

include free in
theorem carry {i j : J} (u : i ⟶ j) (q : (d.input i).Claim)
    (ok : answers (d.input i).program q) :
    answers (d.input j).program ((d.action u).claim q) := by
  induction free.generated u with
  | of u hu =>
    exact ⟨(positive_image _ _).trans ok.1,(d.localImages u hu).carry ok.1 ok.2⟩
  | id => rwa [d.unit]
  | comp_of u v _ hv ih =>
    rw [d.compose]
    obtain ⟨admissible,known⟩ := ih q ok
    exact ⟨(positive_image _ _).trans admissible,(d.localImages v hv).carry admissible known⟩

def stages : J ⥤ InferenceTheory.{0} where
  obj i := statements (d.input i).program
  map u :=
    { map := (d.action u).claim
      realize := fun rule _ _ => .infer (ps := []) ⟨rfl,d.carry free u _ rule.2⟩ (by simp) }
  map_id i := InferenceTheory.Translation.ext (funext (d.unit i))
  map_comp u v := InferenceTheory.Translation.ext (funext (d.compose u v))

theorem respects : P.Respects (d.stages free) :=
  fun _ _ u v h => InferenceTheory.Translation.ext (funext (d.agree u v h))

variable {m : Nat} (sites : List J) (nonempty : sites ≠ []) (links : List Nat)
    (src : Fin m → sites.toFinset)
    (q : ∀ i, (d.input (src i).val).Claim)

local instance statementEq (A : Program) : DecidableEq (statements A).Judgment :=
  inferInstanceAs (DecidableEq A.Claim)

local instance claimEq (j : J) : DecidableEq ((d.stages free).obj j).Judgment :=
  statementEq (d.input j).program

def search (rank : Nat) : Bool :=
  Diagrams.search P (d.stages free) (fun j => code (d.input j).program)
    sites nonempty links src q (fun _ : Fin m => []) id rank

open InferenceTheory (ambient inject)

theorem compile_iff (support : P.Supported) (inside : P.Inside sites.toFinset links) :
    let D := (P.diagram free support (d.stages free) (d.respects free)).F
    (∃ n, d.search free sites nonempty links src q n) ↔
      ∀ i, (ambient D).Holds (inject D (P.project.obj (src i).val) (q i)) := by
  have found := Diagrams.compile_iff P (d.stages free) (fun j => code (d.input j).program)
    sites nonempty links src q (fun _ : Fin m => []) id free support (d.respects free) inside
  exact found.trans (forall_congr' fun _ => PathStages.from_empty _ _)

include nonempty in
theorem execution_iff {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Interface.Frames Tm Hom) (a : Obj) (prior : G)
    (support : P.Supported) (inside : P.Inside sites.toFinset links)
    (publicQuestions : ∀ i, positive (d.input (src i).val).program (q i)) :
    let D := (P.diagram free support (d.stages free) (d.respects free)).F
    (∀ i, (ambient D).Holds (inject D (P.project.obj (src i).val) (q i))) ↔
      ∃ k word legs, P.Certified sites.toFinset links k word legs ∧
        (d.input k).Witnessed ∧ (d.input k).program.executePlans X a prior
          (fun i => (d.action (legs _ (src i).property)).claim (q i)) := by
  refine (d.compile_iff free sites nonempty links src q support inside).symm.trans ?_
  unfold search Diagrams.search
  rw [P.search_iff, and_iff_right inside]
  refine exists_congr fun k => exists_congr fun word => exists_congr fun legs => ?_
  rw [and_iff_right (d.input k).witnessed]
  apply and_congr_right
  intro _
  let target := (d.input k).program
  let queries : Fin m → target.Claim := fun i =>
    (d.action (legs _ (src i).property)).claim (q i)
  refine ((code target).all_iff (fun i => ([],queries i))).trans ?_
  refine Iff.trans ?_ (target.executePlans_iff X a prior queries).symm
  refine forall_congr' fun i => (PathStages.from_empty _ _).trans
    ((statements_iff target (queries i)).trans ?_)
  exact and_iff_right ((positive_image _ _).trans (publicQuestions i))

end Family
end Positive

namespace TypedDiagram

variable {r : ModuleGrammar.Reader} {lookup : String → Option Doc} {n : Nat}
    {plan : Plan n} (D : TypedDiagram r lookup plan)

def PathsAllowed : Prop :=
  ∀ {i j : plan.square.shape.graph.Index} (u : plan.square.shape.graph.Link i j),
    PositiveImages (D.atLink u) (.any (D.stage j))

/-- A condition on each typed generator holds at every occurrence
in the presentation's enumeration. The enumeration retains the
arrow address, including parallel arrows with the same endpoints. -/
theorem at_listed (property : ∀ {A B : Program}, ActionOf A B → Prop)
    (edges : ∀ {i j : plan.square.shape.graph.Index}
      (e : plan.square.shape.graph.Link i j), property (D.atLink e))
    {i j : plan.square.shape.graph.Index} (u : i ⟶ j)
    (hu : Mettapedia.GSLT.Control.ListedStageRoutes.listed plan.square.shape.index.arrows u) :
    property (D.path u) := by
  obtain ⟨k,hk⟩ := hu
  change (Encodable.decode₂ (PresentedRoutes.Edge (NamedGraph.Vertex plan.square.shape.graph)) k).map
    PresentedRoutes.Edge.lift = some ⟨i,j,u⟩ at hk
  obtain ⟨⟨a,b,e⟩,_,eq⟩ := Option.map_eq_some_iff.mp hk
  cases eq
  have same : D.path ((Paths.of _).map e) = D.atLink e := Subtype.ext (D.generator e)
  rw [same]
  exact edges e

def positiveFamily (ok : D.commutes) (images : D.PathsAllowed) :
    Positive.Family plan.square.shape.index where
  input i := D.source.readings.input i.name
  action := D.path
  unit i q := Subtype.ext (D.unit i q.val)
  compose := D.path_comp
  agree := D.descends ok
  localImages := fun u hu => D.at_listed
    (fun {_ B} a => PositiveImages a (.any B)) images u hu

end TypedDiagram

#print axioms Positive.Family.carry
#print axioms Positive.Family.compile_iff
#print axioms Positive.Family.execution_iff
#print axioms TypedDiagram.positiveFamily

end Mettapedia.GSLT.FamilyInterpretation
