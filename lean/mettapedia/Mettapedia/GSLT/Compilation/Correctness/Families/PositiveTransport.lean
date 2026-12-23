module

public import Mettapedia.GSLT.Compilation.Correctness.Families.DeclaredCompilation
public import Mettapedia.GSLT.Compilation.Correctness.ListedDiagramMaps

/-!
# Changing the index of a family of positive questions

A representative ends at some receiving stage. Two sides of a square
may reach different stages. Each source generator has two continuations
to a common stage at which their entire interpretations agree. The
choice of that stage can depend on the generator.

The resulting map of filtered diagrams takes a finite batch to a new
batch. A search at the target supplies fresh proofs, including when a
step has become a path of length zero or of length greater than one.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation.Positive

open _root_.CategoryTheory
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.CategoryTheory.IndDiagram (Represents)
open Mettapedia.GSLT.Control.ListedStageRoutes (listed)
open DependentJudgments PresentedRoutes IndCompiler IndCompiler.Contextual
open Receiving (ActionOf PositiveImages positive positive_image)

/-- A finite word of locally justified actions. Intermediate languages
are retained even when the composite has a shorter spelling. -/
inductive Route : {A B : Program} → ActionOf A B → Prop where
  | stay {A} (f : ActionOf A A) (same : f.val = OpenAction.identity A.root.judgments) : Route f
  | one {A B} {f : ActionOf A B} (checked : PositiveImages f (.any B)) : Route f
  | join {A B C} {f : ActionOf A B} {g : ActionOf B C} (first : Route f) (last : Route g)
      (h : ActionOf A C) (joined : h.val = f.val.thenMap g.val) : Route h

namespace Route

variable {A B : Program} {f : ActionOf A B} (d : Route f)

include d in
theorem send (q : A.Claim) (ok : Family.answers A q) : Family.answers B (f.claim q) := by
  induction d with
  | stay g same =>
    have eq : g.claim q = q := Subtype.ext (by
      change g.val.sequent _ = _
      rw [same,OpenAction.identity_sequent])
    rwa [eq]
  | one checked =>
    exact ⟨(positive_image _ _).trans ok.1,checked.carry ok.1 ok.2⟩
  | @join _ _ _ a b first last h same ih ix =>
    have eq : h.claim q = b.claim (a.claim q) := Subtype.ext (by
      change h.val.sequent _ = _
      rw [same,OpenAction.composite_sequent]
      rfl)
    rw [eq]
    exact ix _ (ih _ ok)

def translation : statements A ⟶ statements B where
  map := f.claim
  realize := fun rule _ _ => .infer (ps := []) ⟨rfl,d.send _ rule.2⟩ (by simp)

end Route

open Motion (observe)

theorem maps_equation {A B : Program} (a : ActionOf A B) (q : A.Claim) (x y : A.State)
    (h : observe q.val = .equation x.val y.val) :
    observe (a.claim q).val = .equation (a.state x).val (a.state y).val := by
  rw [ActionOf.shape,h]
  rfl

namespace Family

variable {J : Type} [SmallCategory J] [DecidableEq J] {P : Presentation J} (F : Family P)

theorem state_unit (i : J) (x : (F.input i).program.State) :
    (F.action (𝟙 i)).state x = x :=
  point_eq_of_claim_eq (A := F.input i) (B := F.input i) (claim₂ := id) (point₂ := id)
    (maps_equation _) (fun _ _ _ h => h) (F.unit i) x

theorem state_comp {i j k : J} (u : i ⟶ j) (v : j ⟶ k) (x : (F.input i).program.State) :
    (F.action (u ≫ v)).state x = (F.action v).state ((F.action u).state x) :=
  point_eq_of_claim_eq (A := F.input i) (B := F.input k)
    (claim₂ := (F.action v).claim ∘ (F.action u).claim)
    (point₂ := (F.action v).state ∘ (F.action u).state)
    (maps_equation _) (fun _ _ _ h => maps_equation _ _ _ _ (maps_equation _ _ _ _ h))
    (F.compose u v) x

theorem state_agree {i j : J} (u v : i ⟶ j) (h : P.relation u v) (x : (F.input i).program.State) :
    (F.action u).state x = (F.action v).state x :=
  point_eq_of_claim_eq (A := F.input i) (B := F.input j)
    (maps_equation _) (maps_equation _) (F.agree u v h) x

end Family

namespace Family

variable {J K : Type} [SmallCategory J] [SmallCategory K] [DecidableEq J] [DecidableEq K]
    {P : Presentation J} {Q : Presentation K}
    (d : Family P) (t : Family Q)

/-- A leg for each source vertex and a comparison of both composites
at a later vertex. The comparison includes unused operation names. -/
structure Change where
  landing : J → K
  leg : ∀ i, ActionOf (d.input i).program (t.input (landing i)).program
  justified : ∀ i, Route (leg i)
  square : ∀ {i j : J} (u : i ⟶ j), listed P.arrows u →
    ∃ (k : K) (l : landing j ⟶ k) (r : landing i ⟶ k),
      OpenAction.agree (d.input i).program.root.entry
        (((d.action u).val.thenMap (leg j).val).thenMap (t.action l).val)
        ((leg i).val.thenMap (t.action r).val)

variable {d t} (c : d.Change t)

theorem Change.later {i j : J} (u : i ⟶ j) (given : listed P.arrows u) :
    ∃ (k : K) (l : c.landing j ⟶ k) (r : c.landing i ⟶ k), ∀ q,
      (t.action l).claim ((c.leg j).claim ((d.action u).claim q)) =
        (t.action r).claim ((c.leg i).claim q) := by
  obtain ⟨k,l,r,seen⟩ := c.square u given
  refine ⟨k,l,r,fun q => Subtype.ext ?_⟩
  have eq := OpenAction.Agreement.sequent seen q.property
  simp only [OpenAction.composite_sequent] at eq
  exact eq

variable (p : P.Free) (s : P.Supported) (p' : Q.Free) (s' : Q.Supported)

theorem Change.unique :
    let X := P.diagram p s (d.stages p) (d.respects p)
    let Y := Q.diagram p' s' (t.stages p') (t.respects p')
    ∃! f : X.value ⟶ Y.value, ∀ i : J,
      Represents f (P.project.obj i) (Q.project.obj (c.landing i))
        (c.justified i).translation := by
  apply one_map_of_generators P Q (d.stages p) (t.stages p') c.landing
    (fun i => (c.justified i).translation) p s (d.respects p) p' s' (t.respects p')
  intro i j u given
  let Y := Q.diagram p' s' (t.stages p') (t.respects p')
  obtain ⟨k,l,r,agree⟩ := c.later u given
  refine (Y.eq_iff _ _).mpr ⟨Q.project.obj k,Q.project.map l,Q.project.map r,?_⟩
  exact InferenceTheory.Translation.ext (funext agree)

variable {m : Nat} (sites : List J) (ne : sites ≠ []) (links : List Nat)
    (src : Fin m → sites.toFinset)
    (q : ∀ i, (d.input (src i).val).Claim)
    (targets : List K) (nonempty : targets ≠ []) (edges : List Nat)
    (dest : Fin m → targets.toFinset)

/-- The chosen legs need only represent the same ind-morphism. A
different occurrence of the same question can choose a different leg. -/
theorem transported
    (inside : P.Inside sites.toFinset links) (included : Q.Inside targets.toFinset edges)
    (f : (P.diagram p s (d.stages p) (d.respects p)).value ⟶
      (Q.diagram p' s' (t.stages p') (t.respects p')).value)
    (a : ∀ i, ActionOf (d.input (src i).val).program (t.input (dest i).val).program)
    (legs : ∀ i, Route (a i))
    (rep : ∀ i, Represents f (P.project.obj (src i).val) (Q.project.obj (dest i).val)
      (legs i).translation)
    (found : ∃ n, d.search p sites ne links src q n) :
    ∃ n, t.search p' targets nonempty edges dest (fun i => (a i).claim (q i)) n := by
  apply (t.compile_iff p' targets nonempty edges dest _ s' included).mpr
  intro i
  have given := (d.compile_iff p sites ne links src q s inside).mp found i
  have moved := (InferenceTheory.transport f).holds given
  erw [InferenceTheory.transport_inject (rep i) (q i)] at moved
  exact moved

include s s' in
/-- A common receiver for the transported batch. The first search
need never have recorded how it found its own answers. -/
theorem Change.receive
    {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Interface.Frames Tm Hom) (a : Obj) (prior : G)
    (inside : P.Inside sites.toFinset links) (included : Q.Inside targets.toFinset edges)
    (land : ∀ i, c.landing (src i).val ∈ targets.toFinset)
    (asked : ∀ i, positive (d.input (src i).val).program (q i))
    (found : ∃ n, d.search p sites ne links src q n) :
    let dest i : targets.toFinset := ⟨c.landing (src i).val,land i⟩
    let received i := (c.leg (src i).val).claim (q i)
    (∃ n, t.search p' targets nonempty edges dest received n) ∧
    ∃ k word legs, Q.Certified targets.toFinset edges k word legs ∧
      (t.input k).Witnessed ∧ (t.input k).program.executePlans X a prior
        (fun i => (t.action (legs _ (dest i).property)).claim (received i)) := by
  intro dest received
  obtain ⟨f,rep,_⟩ := c.unique p s p' s'
  have next := transported p s p' s' sites ne links src q targets nonempty edges dest
    inside included f (fun i => c.leg (src i).val) (fun i => c.justified (src i).val)
    (fun i => rep (src i).val) found
  exact ⟨next,(t.execution_iff p' targets nonempty edges dest received X a prior s' included
    (fun i => (positive_image _ _).trans (asked i))).mp
      ((t.compile_iff p' targets nonempty edges dest received s' included).mp next)⟩

#print axioms Change.receive
#print axioms Change.unique
#print axioms transported

end Family
end Mettapedia.GSLT.FamilyInterpretation.Positive
