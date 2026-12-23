module

public import Mettapedia.GSLT.Compilation.Correctness.Families.RulesAtCommonStages
public import Mettapedia.GSLT.Compilation.Correctness.Families.WrittenQuestions
public import Mettapedia.GSLT.Compilation.Correctness.Families.CheckedAnswers

/-!
# An interpretation of the rules at a common stage

The declarations of an arrow can sometimes interpret a whole leg of the
written cone. The domain and codomain of the composite can differ from
those of the arrow. Check the proposed declarations again at these actual
endpoints, including their rule bodies. Compare the resulting actions on
all symbols and judgment ports.

This supplies a finite sufficient condition for the closure theorem even
when a rule becomes a path of a different length. No choice of a particular
derivation is transported around a triangle.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation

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

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Receiving (Plan Hop Acts PathInputs Plain)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)

section

variable {A B : Program} {f g : ActionOf A B}

/-- Two actions which give the same question for each sequent act on
answers in the same way, irrespective of how these are proved. -/
theorem acts_of_agree (same : ∀ q, f.claim q = g.claim q) (ok : Acts g) : Acts f := by
  intro ps x facts kind proof ready
  rw [same]
  exact ok ps x facts kind proof fun p hp => same p ▸ ready p hp

end

theorem Positive.Family.cone_support {K : Type} [SmallCategory K] [DecidableEq K]
    {P : Presentation K} (F : Positive.Family P) (free : P.Free) {tip : K}
    {legs : ∀ i, i ⟶ tip} (cone : Positive.Family.Cone P legs)
    (act : ∀ i, Acts (F.action (legs i))) : F.CofinalSupport :=
  .inr fun {i j} u => ⟨tip,legs j,acts_of_agree (F.same_claims free (cone i j u)) (act i)⟩

variable {K : Type} [SmallCategory K] [DecidableEq K] {P : Presentation K}
    {F : Positive.Family P} in
/-- After any map the route to the common stage leads back to a question
that arrived there. -/
theorem Positive.Family.LaterComposable.at_tip (free : P.Free) {tip : K} {legs : ∀ i, i ⟶ tip}
    (cone : Positive.Family.Cone P legs) {q : (F.input tip).Claim}
    (fixed : (F.action (legs tip)).claim q = q) (sorts : (F.input tip).program.Composable q) :
    F.LaterComposable tip q := by
  intro j u
  refine ⟨tip,legs j,?_⟩
  rwa [F.same_claims free (cone _ _ u),fixed]

namespace TypedDiagram

variable {r : ModuleGrammar.Reader} {lookup : String → Option Doc} {n : Nat}
    {plan : Plan n} (D : TypedDiagram r lookup plan)

/-- A proposed interpretation has to typecheck between the specified
endpoints, agree with the whole route and realize all rule images. -/
def presents {i j : plan.square.shape.graph.Index} (u : i ⟶ j) (h : Hop) (k : Nat) : Bool :=
  (Receiving.atRank h (D.stage i) (D.stage j) D.rank).any fun a =>
    OpenAction.agree (D.stage i).root.entry (D.along u) a.val && Receiving.admits a h k

theorem presents_acts {i j : plan.square.shape.graph.Index} {u : i ⟶ j}
    {h : Hop} {k : Nat} (ok : D.presents u h k) (paths : PathInputs (D.path u)) :
    Acts (D.path u) := by
  obtain ⟨a,read,both⟩ := (Option.any_eq_true _ _).mp ok
  obtain ⟨same,yes⟩ := Bool.and_eq_true_iff.mp both
  have agree (q : (D.stage i).Claim) : (D.path u).claim q = a.claim q :=
    Subtype.ext (OpenAction.Agreement.sequent same q.property)
  refine acts_of_agree (g := a) agree
    (Receiving.admitted_acts (Receiving.atRank_iff.mp read).1
      (D.source.readings.input i.name).stage.formed
      (D.source.readings.input j.name).stage.formed ?_ yes)
  intro s m Γ hs σ q mem
  rw [← agree]
  exact paths s Γ hs σ q mem

abbrev summit := plan.square.shape.graph.point plan.square.tip

/-- The rules of a stage act at the summit. Each path that one of them asks
for has to be at a sort where the paths of the summit compose. -/
def atSummit (i : plan.square.shape.graph.Index) (k : Nat) (extra : List Hop) : Bool :=
  (route plan.square.shape.index i (summit (plan := plan)) (plan.square.words i)).any fun u =>
    Receiving.pathInputs (D.path u) &&
    if eq : i = summit (plan := plan) then
      OpenAction.agree (D.stage i).root.entry (D.along u) (D.along (eqToHom eq)) ||
        (plan.maps ++ extra).any (fun h => D.presents u h k)
    else (plan.maps ++ extra).any (fun h => D.presents u h k)

def ruleCone (k : Nat) (extra : List Hop := []) : Bool :=
  (List.finRange (n+1)).all fun i => D.atSummit (plan.square.shape.graph.point i) k extra

theorem identity_acts {i : plan.square.shape.graph.Index} {u : i ⟶ i}
    (same : OpenAction.agree (D.stage i).root.entry (D.along u) (D.along (𝟙 i)))
    (paths : PathInputs (D.path u)) : Acts (D.path u) := by
  have act : (D.path u).claim = id := funext fun a =>
    (D.path_law _ _ same a).trans (Subtype.ext (D.unit i a.val))
  refine Receiving.OpenInterpretation.acts (fun ps q proof => ?_) (fun x y shown => ?_) paths
  · rwa [act,List.map_id]
  · rwa [act]

theorem leg_acts {k : Nat} {extra : List Hop} (ok : D.ruleCone k extra)
    {i : plan.square.shape.graph.Index} {u : i ⟶ summit (plan := plan)}
    (read : plan.square.shape.index.read i (plan.square.words i) = some ⟨_,u⟩) :
    Acts (D.path u) := by
  have at_i : D.atSummit i k extra := List.all_eq_true.mp ok i.name (List.mem_finRange _)
  rw [atSummit,route_iff.mpr read,Option.any_some] at at_i
  obtain ⟨fits,at_i⟩ := Bool.and_eq_true_iff.mp at_i
  have paths := Receiving.path_inputs (D.source.readings.input (summit (plan := plan)).name).stage.formed fits
  have from_map (tested : (plan.maps ++ extra).any (fun h => D.presents u h k)) :
      Acts (D.path u) := by
    obtain ⟨_,_,test⟩ := List.any_eq_true.mp tested
    exact D.presents_acts test paths
  split at at_i
  · rename_i eq
    rcases Bool.or_eq_true_iff.mp at_i with same | found
    · subst i
      exact D.identity_acts same paths
    · exact from_map found
  · exact from_map at_i

/-- Either every arrow acts on open derivations, or each leg of the cone
acts on answers. -/
def supportsRules (k : Nat) (extra : List Hop := []) : Bool :=
  D.allLinks Receiving.openAt k || D.ruleCone k extra

theorem rules_supported (agree : D.commutes) (images : D.PathsAllowed)
    {k : Nat} {extra : List Hop} (ok : D.supportsRules k extra) :
    (D.positiveFamily agree images).CofinalSupport := by
  rcases Bool.or_eq_true_iff.mp ok with strict | acts
  · exact .inl (D.open_family (D.open_actions strict) agree)
  · obtain ⟨legs,written,cone⟩ := plan.square.legs D.source.cone
    exact (D.positiveFamily agree images).cone_support plan.square.shape.graph.free
      (legs := legs) cone fun i => D.leg_acts acts (written i)

#print axioms rules_supported

end TypedDiagram

namespace Problem

variable {r : ModuleGrammar.Reader} {lookup : String → Option Doc} {q : Inquiry}
    (p : Problem r lookup q)

theorem whole_batch {qs : p.Batch} (ok : p.read = .ok qs) (i : Fin qs.length) :
    Plain p.diagram.receiver.program (qs.get i).val :=
  ⟨(qs.get i).property,p.never_step ok i⟩

theorem batch_composable {qs : p.Batch} (ok : p.read = .ok qs) (images : p.diagram.PathsAllowed)
    (sorts : p.composable qs) (i : Fin qs.length) :
    (p.diagram.positiveFamily (p.accepted ok).1 images).LaterComposable p.site.val
      (qs.get i).val := by
  obtain ⟨way,reads,cone⟩ := p.plan.square.legs p.diagram.source.cone
  obtain ⟨_,_,all⟩ := p.arrive ok images reads
  have h := lt_of_lt_of_eq i.isLt all.length_eq.symm
  exact .at_tip p.plan.square.shape.graph.free cone
    (((List.forall₂_iff_get.mp all).2 i.val h i.isLt).fixed p.plan.square.shape.graph.free cone)
    (p.composable_of_test sorts i)

/-- The questions are read at their written stages, before any choice
of routes. Inputs to one rule can be supplied by several stages
and both steps of the receiving implementation of a rule may be needed.
All questions of the batch use the same installation. A question about a
path has to be at a sort where the paths of the common stage compose. -/
theorem compile_rules {qs : p.Batch} (ok : p.read = .ok qs) {k : Nat}
    (yes : p.verified k) {extra : List Hop} (rules : p.diagram.supportsRules k extra)
    (sorts : p.composable qs)
    {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Interface.Frames Tm Hom) (a : Obj) (prior : G) :
    let d := p.plan.square
    let P := d.shape.index
    let free := d.shape.graph.free
    let s := p.diagram.positiveFamily (p.accepted ok).1 (p.images yes)
    let origin := fun _ : Fin qs.length => p.site
    let claim := fun i : Fin qs.length => (qs.get i).val
    let E := p.entrance (p.accepted ok).1 (p.images yes)
    ∃ ws, E.batch q.question = .ok ws ∧
      let provable := ∀ w ∈ ws, E.Satisfies s.InLimit w
      ((∃ rank, s.search free d.shape.objects d.shape.nonempty d.shape.edges origin claim rank) ↔
        provable) ∧
      (provable ↔ ∃ z word legs, P.Certified d.shape.objects.toFinset d.shape.edges z word legs ∧
        load r lookup d.vertices.entries[z.name].site = .ok (s.input z).stage ∧
        (s.input z).Witnessed ∧ (p.diagram.stage z).executePlans X a prior
          (fun i => (p.diagram.path (legs _ p.site.property)).claim (claim i))) := by
  let d := p.plan.square
  let s := p.diagram.positiveFamily (p.accepted ok).1 (p.images yes)
  have supported : s.CofinalSupport := p.diagram.rules_supported _ _ rules
  have limits : (∀ i, s.InLimit p.site.val (qs.get i).val) ↔
      ∀ i, s.Holds d.shape.graph.free (d.supported p.diagram.source.cone)
        p.site.val (qs.get i).val :=
    forall_congr' fun i => s.rules_at_common_stages d.shape.graph.free
      (d.supported p.diagram.source.cone) supported _ (p.whole_batch ok i)
      (p.batch_composable ok (p.images yes) sorts i)
  obtain ⟨found,run⟩ := p.compile ok yes X a prior
  obtain ⟨ws,read,same⟩ := p.as_written ok (p.images yes)
  have here := same s.InLimit ⟨fun u _ => ⟨.back u,.forth u⟩⟩
  exact ⟨ws,read,found.trans (limits.symm.trans here),here.symm.trans (limits.trans run)⟩

#print axioms compile_rules

end Problem
end Mettapedia.GSLT.FamilyInterpretation
