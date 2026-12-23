module

public import Mettapedia.GSLT.Compilation.Correctness.Families.PositiveCompilation
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.ReadRuleActions
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.PermissionImages

/-!
# Filtered compilation from open rule interpretations

The registered objects and judgment ports fix an action on sequents.
The action on rules is read separately, at each occurrence in the list
of generating arrows. A declared path can replace one source step by
any number of receiving steps. Positions, providers and displays have
their own local obligations. The index equations are tested on *all*
registered syntax, independently of the questions being asked.

The conclusion includes the installation selected by the file reader
at the common receiver. The execution uses the same program for all
requests, including those with distinct contexts and result sorts.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation.TypedDiagram

open _root_.CategoryTheory
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open PresentedRoutes IndCompiler IndCompiler.Contextual
open Receiving (Plan ActionOf Permissions PremiseDomains checkedRoots positive)

variable {r : ModuleGrammar.Reader} {lookup : String → Option Doc} {n : Nat}
    {plan : Plan n} (D : TypedDiagram r lookup plan)

abbrev Test := ∀ {A B : Program}, ActionOf A B → Receiving.Hop → Nat → Bool

def testAt (test : Test) (k site : Nat) (i j : Fin (n+1)) : Bool :=
  plan.maps[site]?.any fun h =>
    (D.source.edge D.rank site i j).any fun a => test a h k

def allLinks (test : Test) (k : Nat) : Bool :=
  (List.finRange plan.square.shape.arrows.length).all fun p =>
    let e := plan.square.shape.arrows.get p
    D.testAt test k p.val e.source e.target

abbrev rulesAt := D.testAt checkedRoots
abbrev rulesChecked := D.allLinks checkedRoots

theorem at_arrow {test : Test} {k : Nat} (done : D.allLinks test k)
    {i j : plan.square.shape.graph.Index} (u : plan.square.shape.graph.Link i j) :
    ∃ h, plan.maps[u.site]? = some h ∧ test (D.atLink u) h k := by
  obtain ⟨index,same⟩ := List.getElem?_eq_some_iff.mp
    (show plan.square.shape.arrows[u.site]? = some ⟨i.name,j.name,u.payload⟩ from u.declared)
  have read := List.all_eq_true.mp done ⟨u.site,index⟩ (List.mem_finRange _)
  change D.testAt test k u.site plan.square.shape.arrows[u.site].source
    plan.square.shape.arrows[u.site].target at read
  rw [same] at read
  obtain ⟨h,listed,found⟩ := (Option.any_eq_true _ _).mp read
  have own : D.source.edge D.rank u.site i.name j.name = some (D.atLink u) :=
    (Option.some_get _).symm
  exact ⟨h,listed,by simpa only [own,Option.any_some] using found⟩

/-- Conditions outside the search for formal root images. Path
conditions apply to premises of inferences such as Finish. -/
structure LocalLaws : Prop where
  permissions : ∀ {i j : plan.square.shape.graph.Index} (u : plan.square.shape.graph.Link i j),
    Permissions (D.atLink u)
  domains : ∀ {i j : plan.square.shape.graph.Index} (u : plan.square.shape.graph.Link i j),
    ∀ site, PremiseDomains (D.atLink u) site

theorem paths {k : Nat} (done : D.rulesChecked k) (laws : D.LocalLaws) : D.PathsAllowed := by
  intro i j u
  obtain ⟨_,_,accepted⟩ := D.at_arrow done u
  exact Receiving.PositiveImages.ofRoots (D.source.readings.input j.name).stage.formed
    (Receiving.all_sites accepted) (laws.domains u) (laws.permissions u).grant

theorem carry {k : Nat} (done : D.rulesChecked k) (laws : D.LocalLaws) (agree : D.commutes)
    {i j : plan.square.shape.graph.Index} (u : i ⟶ j) (p : (D.stage i).Claim)
    (proof : Positive.Family.answers (D.stage i) p) :
    Positive.Family.answers (D.stage j) ((D.path u).claim p) :=
  (D.positiveFamily agree (D.paths done laws)).carry plan.square.shape.graph.free u p proof

theorem correspondence (images : D.PathsAllowed)
    (agree : D.commutes) (cone : plan.square.check)
    {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Interface.Frames Tm Hom) (a : Obj) (prior : G)
    {m : Nat} (src : Fin m → plan.square.shape.objects.toFinset)
    (ask : ∀ i, (D.stage (src i).val).Claim)
    (pos : ∀ i, positive (D.stage (src i).val) (ask i)) :
    let d := plan.square
    let P := d.shape.index
    let free := d.shape.graph.free
    let s := D.positiveFamily agree images
    let F := (P.diagram free (d.supported cone) (s.stages free) (s.respects free)).F
    let holds := ∀ i, (InferenceTheory.ambient F).Holds
      (InferenceTheory.inject F (P.project.obj (src i).val) (ask i))
    ((∃ rank, s.search free d.shape.objects d.shape.nonempty d.shape.edges src ask rank) ↔ holds) ∧
    (holds ↔ ∃ z word legs, P.Certified d.shape.objects.toFinset d.shape.edges z word legs ∧
      load r lookup d.vertices.entries[z.name].site = .ok (s.input z).stage ∧
      (s.input z).Witnessed ∧ (D.stage z).executePlans X a prior
        (fun i => (D.path (legs _ (src i).property)).claim (ask i))) := by
  let d := plan.square
  let s := D.positiveFamily agree images
  refine ⟨s.compile_iff d.shape.graph.free d.shape.objects d.shape.nonempty d.shape.edges src ask
      (d.supported cone) d.shape.inside,?_⟩
  apply Iff.trans (s.execution_iff d.shape.graph.free d.shape.objects d.shape.nonempty
    d.shape.edges src ask X a prior (d.supported cone) d.shape.inside pos)
  constructor
  · rintro ⟨z,word,legs,ok,origin,run⟩
    exact ⟨z,word,legs,ok,D.source.readings.installed z.name,origin,run⟩
  · rintro ⟨z,word,legs,ok,_,origin,run⟩
    exact ⟨z,word,legs,ok,origin,run⟩

#print axioms paths
#print axioms carry
#print axioms correspondence

end Mettapedia.GSLT.FamilyInterpretation.TypedDiagram
