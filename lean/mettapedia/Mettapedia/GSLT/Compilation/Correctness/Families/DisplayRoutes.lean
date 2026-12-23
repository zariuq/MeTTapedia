module

public import Mettapedia.GSLT.Compilation.Correctness.Families.CheckedAnswers
public import Mettapedia.GSLT.Compilation.Correctness.Families.QuestionRoutes
public import Mettapedia.GSLT.Compilation.Correctness.Observations.ConservativeGrowth

/-!
# Displays along a route

A point has many displays. Its sort and its value can be written as any
term with the same normal form, and its assumptions can be listed in any
order. Every map that passes the finite tests sends two displays of one
point to two displays of its image. The map may replace an operator by a
term, and it may turn one step into a path. The same holds for a route
through several languages, so the points of an observation can be compared
up to display before and after the route.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving

open Mettapedia.GSLT.FamilyInterpretation (Positive.Preserves)
open DependentJudgments IndCompiler.Contextual
open Motion.Display (agrees_iff agrees_complete related_iff)
open Observations.ConservativeGrowth (DisplayPointRelated displayGraph
  sourceEquiv_to_displayEquiv displayPointRelated_to_displayEquiv)

variable {A B C : Program} {a : ActionOf A B} {h : Hop} {k : Nat}

/-- A display of a question is sent to a display of its image. -/
def KeepsDisplays (a : ActionOf A B) : Prop :=
  ∀ x y : A.Claim, Program.Shows y x → Program.Shows (a.claim y) (a.claim x)

namespace KeepsDisplays

theorem unit {a : ActionOf A A} (same : a.val = OpenAction.identity A.root.judgments) :
    KeepsDisplays a := by
  have fixed (q : A.Claim) : a.claim q = q := Subtype.ext
    ((congrArg (fun b : MapOf A A => b.sequent q.val) same).trans (OpenAction.identity_sequent _))
  intro x y shown
  rwa [fixed,fixed]

theorem join {b : ActionOf B C} {c : ActionOf A C} (first : KeepsDisplays a)
    (last : KeepsDisplays b) (joined : c.val = a.val.thenMap b.val) : KeepsDisplays c := by
  have both (q : A.Claim) : c.claim q = b.claim (a.claim q) := Subtype.ext (by
    change c.val.sequent _ = _
    rw [joined,OpenAction.composite_sequent]
    rfl)
  intro x y shown
  rw [both,both]
  exact last _ _ (first _ _ shown)

variable (keeps : KeepsDisplays a) {x y : A.State}
include keeps

/-- A point is displayed by the equation of the point with itself. -/
theorem point (same : DisplayPointRelated A x y) :
    DisplayPointRelated B (a.state x) (a.state y) := by
  obtain ⟨n,Γ,hs,ks,e,f,hx,hy,facts,sorts,values⟩ := same
  obtain ⟨left,_⟩ := Program.equation_question (x := x) (y := x) hx hx rfl
  obtain ⟨right,_⟩ := Program.equation_question (x := y) (y := y) hy hy rfl
  obtain ⟨_,shown⟩ := agrees_complete (T := A.root) (Γ := Γ)
    (g := .equation e.type e.value e.value) (h := .equation f.type f.value f.value) facts rfl
    (by simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
        exact ⟨sorts,values,values⟩)
  obtain ⟨_,image⟩ := keeps ⟨_,right⟩ ⟨_,left⟩ ⟨_,shown⟩
  obtain ⟨_,listed,ps,seen,all⟩ := agrees_iff.mp image
  cases seen
  exact ⟨n,_,_,_,a.val.endpoint e,a.val.endpoint f,congrArg a.val.point hx,
    congrArg a.val.point hy,listed,related_iff.mpr ⟨_,all _ (.head _)⟩,
    related_iff.mpr ⟨_,all _ (.tail _ (.head _))⟩⟩

theorem equation {R : Program.Reading B} (maps : Positive.Preserves a R)
    (same : (displayGraph A).Equiv x y) : (displayGraph B).Equiv (a.state x) (a.state y) := by
  change Relation.EqvGen _ x y at same
  induction same with
  | rel _ _ e =>
    exact e.elim (fun e => sourceEquiv_to_displayEquiv (maps.conversion e))
      fun e => displayPointRelated_to_displayEquiv (keeps.point e)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ l r => exact .trans _ _ _ l r

end KeepsDisplays

/-- Each alternative of the test keeps displays. No condition beyond the
test is needed. -/
theorem admitted_displays (read : action h A B = some a.val) (source : A.root.Formed)
    (yes : admits a h k) : KeepsDisplays a := by
  simp only [admits,Bool.and_eq_true,Bool.or_eq_true] at yes
  rcases yes with ((exact | ⟨⟨_,checks⟩,_⟩) | ⟨checks,_⟩) | ⟨⟨direct,_⟩,_⟩
  · exact open_displays read exact
  · exact (strict_services read checks).display
  · exact (sequence_data read source checks).display
  · exact (direct_services read source direct).display

#print axioms KeepsDisplays.point
#print axioms KeepsDisplays.equation
#print axioms admitted_displays

end Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving

namespace Mettapedia.GSLT.FamilyInterpretation

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open IndCompiler.Contextual
open Receiving (Plan Hop ActionOf KeepsDisplays)

namespace Reindexing

theorem Link.displays {l : Link} (laws : l.Laws) : KeepsDisplays l.action := by
  unfold Laws at laws
  rcases laws with ⟨⟨acts⟩⟩ | ⟨_,admitted⟩
  · exact acts.permissions.display
  · exact Receiving.admitted_displays l.read l.src.stage.formed admitted

variable {r : ModuleGrammar.Reader} {lookup : String → Option Doc} {k : Nat}
  {w : Vertex} {y : Submission} (last : submit r lookup w.site = .ok y)

/-- A property of identities and of composites holds for a route when it
holds for each of its links. -/
theorem along {M : ∀ {x z : Submission}, ActionOf x.program z.program → Prop}
    (unit : ∀ x, M (stay x).action)
    (join : ∀ {x m z : Submission} (a : ActionOf x.program m.program)
      (b : ActionOf m.program z.program), M a → M b → M ⟨_,a.property.compose b.property⟩) :
    ∀ (hops : List Hop) (v : Vertex) (x : Submission) (start : submit r lookup v.site = .ok x)
      (p : Passage x y), follow r lookup k w y last v x start hops = some p →
      (∀ l ∈ p.links, M l.action) → M p.action := by
  intro hops
  induction hops with
  | nil =>
    intro v x start p found _
    unfold follow at found
    split at found
    · rename_i same
      subst same
      cases Except.ok.inj (start.symm.trans last)
      cases Option.some.inj found
      exact unit _
    · cases found
  | cons h rest ih =>
    intro v x start p found each
    unfold follow at found
    simp only [guard] at found
    split at found
    swap
    · cases found
    simp only [bind,pure,Option.bind_some] at found
    split at found
    · cases found
    · rename_i mid chosen
      obtain ⟨hop,_,found⟩ := Option.bind_eq_some_iff.mp found
      split at found
      · cases found
      · obtain ⟨tail,going,eq⟩ := Option.bind_eq_some_iff.mp found
        cases Option.some.inj eq
        exact join _ _ (each _ List.mem_cons_self)
          (ih _ _ chosen tail going fun l mem => each l (List.mem_cons_of_mem _ mem))

#print axioms along

end Reindexing

theorem TypedDiagram.Visit.displays {r : ModuleGrammar.Reader} {lookup : String → Option Doc}
    {n : Nat} {plan : Plan n} {D : TypedDiagram r lookup plan} (v : D.Visit) {k : Nat}
    (yes : v.certified k) : KeepsDisplays v.via.action :=
  Reindexing.along _ (M := KeepsDisplays) (fun _ => .unit rfl) (fun _ _ f g => f.join g rfl)
    _ _ _ _ _ v.selected fun l mem =>
      Reindexing.Link.displays (.inr ⟨k,List.all_eq_true.mp yes l mem⟩)

#print axioms TypedDiagram.Visit.displays

end Mettapedia.GSLT.FamilyInterpretation
