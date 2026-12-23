module

public import Mettapedia.GSLT.Compilation.Correctness.Families.DeclaredCompilation
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.StrictRules

/-!
# Families containing both scoped rules and path interpretations

A map may split one transition into a path while taking another rule
directly to a receiving declaration. Positions of rules which disappear
from the root theory are checked among the permissions. A prescribed
path is never replaced by an arbitrarily chosen declaration.

For strict maps the open-derivation theorem gives the stronger action
on arbitrary hypotheses, and hence the observation map on states.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving

open DependentJudgments IndCompiler.Contextual
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Program (Reads)

variable {A B : Program} {a : ActionOf A B}

/-- Direct rule interpretation is available at an implicit site or at
the receiving declaration expressly named in the file. -/
def authorized (rows : List (String × Atom)) (i : A.root.Index) (t : RootTarget a i) : Bool :=
  match (rewriteName (A.root.original i)).bind (fun name => rows.lookup name) with
  | none => true
  | some (.grounded (.string name)) =>
    decide ((B.root.original t.target).statement.name = name)
  | _ => false

/-- The list of rows comes from the actual interpretation at this edge.
The two alternatives concern a single position, independently of the
other rule positions and independently of the calling substitution. -/
structure RuleActions (a : ActionOf A B) (h : Hop) where
  rows : List (String × Atom)
  written : rewritePairs A h = .ok rows
  site : ∀ i, ((∃ k, checkAt a rows k i) ∧ PremiseDomains a i) ∨
    ∃ t : DirectRule a i (Known a (.any B)) (Motion.Established B), authorized rows i t.toRootTarget
  permissions : Permissions a

theorem RuleActions.images {h : Hop} (acts : RuleActions a h) (formed : B.root.Formed) :
    PositiveImages a (.any B) where
  site i := by
    rcases acts.site i with ⟨⟨_,checked⟩,domains⟩ | ⟨target,_⟩
    · exact (at_site checked).specialize formed domains
    · exact target.specialize
  extra := acts.permissions.grant

/-- At the strict scale the target of an open rule must respect
the same written choice. The logical action of the map is established
by the structural rules, substitution and grant lemmas. -/
structure ExactRules (a : ActionOf A B) (h : Hop) extends StrictRules a where
  rows : List (String × Atom)
  written : rewritePairs A h = .ok rows
  targets : ∀ i, authorized rows i (atSite i)

end Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving

namespace Mettapedia.GSLT.FamilyInterpretation.TypedDiagram

open _root_.CategoryTheory
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open PresentedRoutes IndCompiler IndCompiler.Contextual
open Receiving (Plan Hop RuleActions ExactRules)

variable {r : ModuleGrammar.Reader} {lookup : String → Option Doc} {n : Nat}
    {plan : Plan n} (D : TypedDiagram r lookup plan)

/-- Supplying images at the generators suffices. Every composite and
every representative of an imposed equation then has the same action. -/
def rootActions : Prop :=
  ∀ {i j : plan.square.shape.graph.Index} (u : plan.square.shape.graph.Link i j),
    ∃ h, plan.maps[u.site]? = some h ∧ Nonempty (RuleActions (D.atLink u) h)

def exactActions : Prop :=
  ∀ {i j : plan.square.shape.graph.Index} (u : plan.square.shape.graph.Link i j),
    ∃ h, plan.maps[u.site]? = some h ∧ Nonempty (ExactRules (D.atLink u) h)

theorem fromRoots (given : D.rootActions) : D.PathsAllowed := by
  intro i j u
  obtain ⟨_,_,⟨act⟩⟩ := given u
  exact act.images (D.source.readings.input j.name).stage.formed

theorem fromExact (given : D.exactActions) : D.Strict := by
  intro i j u
  obtain ⟨_,_,⟨act⟩⟩ := given u
  exact act.toStrictRules.obligations

theorem compile_exact (given : D.exactActions) (agreement : D.commutes)
    {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Interface.Frames Tm Hom) (a : Obj) (prior : G)
    {Q : Type} {m : Nat} (src : Q → plan.square.shape.objects.toFinset)
    (claim : ∀ q, (D.stage (src q).val).Claim)
    (hs : Fin m → List Q) (goals : Fin m → Q) :
    let d := plan.square
    let P := d.shape.index
    let s := actions (D.fromExact given) agreement
    let F := s.diagram d.shape.graph.free
    let L := (P.diagram d.shape.graph.free (d.supported D.source.cone) F
      (s.respects d.shape.graph.free)).F ⋙ systems
    let atLimit := fun v => InferenceTheory.inject L (P.project.obj (src v).val) (claim v)
    let holds := ∀ i, (InferenceTheory.ambient L).Derives (· ∈ (hs i).map atLimit) (atLimit (goals i))
    ((∃ k answer, issue P F d.shape.objects d.shape.nonempty d.shape.edges src claim hs goals k =
        some answer) ↔ holds) ∧
    (holds ↔ ∃ k word legs, P.Certified d.shape.objects.toFinset d.shape.edges k word legs ∧
      load r lookup d.vertices.entries[k.name].site = .ok (s.input k).stage ∧
      (s.input k).Witnessed ∧ Code.execute X a prior
        (Diagrams.receive (F ⋙ systems) d.shape.objects src claim hs goals k legs)) :=
  plan.square.compiler X a prior D.source.cone D.source.readings (generators (D.fromExact given))
    (laws (D.fromExact given) agreement) src claim hs goals

#print axioms Receiving.RuleActions.images
#print axioms fromRoots
#print axioms fromExact
#print axioms compile_exact

end Mettapedia.GSLT.FamilyInterpretation.TypedDiagram
