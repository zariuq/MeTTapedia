module

public import Mettapedia.GSLT.Compilation.Correctness.Families.OpenCompilation
public import Mettapedia.GSLT.Compilation.Correctness.Families.QuestionImages

/-!
# Questions with parts at several stages

A question names the stages at which it is written. If both ends of a
path stand at one stage, the question is a statement of that stage.
Otherwise its parts are statements of their own stages. Two objects with
one name are the same object where their sorts agree.

Such parts have no question in common yet. They form one at every stage
that all of them reach. A property of questions that interpretations
neither add nor remove holds of the parts if it holds of the question
they form, from some stage on. If all routes lead to one stage, it is
enough to look there.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation.Positive.Family

open _root_.CategoryTheory
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open PresentedRoutes IndCompiler IndCompiler.Contextual DependentJudgments
open Receiving (ActionOf positive)
open Motion (observe)
open QuestionContexts (Statement Combined)
open TypedDiagram (Part InquiryForm pathNames questions)
open LbnfDecode (Decode)

variable {K : Type} [SmallCategory K] [DecidableEq K] {Q : Presentation K} {t : Family Q}

/-- Routes to one stage that commute with every path. -/
def Cone (Q : Presentation K) {tip : K} (r : ∀ i : K, i ⟶ tip) : Prop :=
  ∀ (i j : K) (u : i ⟶ j), Q.project.map (u ≫ r j) = Q.project.map (r i)

theorem closed_along (free : Q.Free) (opens : t.Open) {i j : K} (u : i ⟶ j)
    {q : (t.input i).Claim} (proof : (t.input i).program.closed q) :
    (t.input j).program.closed ((t.action u).claim q) :=
  (Program.closed_iff _ _).mpr
    (InferenceTheory.Translation.holds (((ruleActions opens).diagram free ⋙ systems).map u)
      ((Program.closed_iff _ _).mp proof))

/-- A property of questions that is the same before and after every map of
the family. It is a property of the limit. -/
structure Invariant (t : Family Q) (H : ∀ k, (t.input k).Claim → Prop) : Prop where
  along : ∀ {k l : K} (u : k ⟶ l) (q : (t.input k).Claim),
    H l ((t.action u).claim q) ↔ H k q

/-- The declarations in which each part of a question is written.
The reader needs only these stages and their names. -/
structure Origins where
  size : Nat
  name : Fin size → Vertex
  stage : Fin size → Submission

namespace Origins

variable (E : Origins)

/-- A statement of one stage, or statements of several stages with names
for their objects. -/
inductive Written
  | whole (i : Fin E.size) (ask : (E.stage i).Claim)
  | parts (ps : List (Σ i, Statement (E.stage i).program))

/-! ### Reading a question at the stages it names -/

def find (site : Atom) : Decode (Fin E.size) := do
  let v ← vertex site
  let some i := (List.finRange E.size).find? fun i => E.name i == v
    | throw "no such origin in the selected family"
  return i

def part (p : Part) : Decode (Σ i, Statement (E.stage i).program) := do
  let i ← E.find p.site
  let claim ← p.read (E.stage i)
  let tags ← p.labels (E.stage i)
  if measured : tags.length = claim.val.depth then return ⟨i,claim,tags,measured⟩
  else throw "the local telescope and its labels differ"

/-- Both ends of a path stand at one stage, and no two objects there have
the same name. -/
def whole (input : InquiryForm) : Decode (Option E.Written) := do
  let .between (.endpoint s a x) (.endpoint s' b y) := input | .ok none
  if s = s' then
    let i ← E.find s
    if (pathNames (E.stage i).program a x b y).Nodup then
      return some (.whole i (← Questions.between (E.stage i).program a x b y))
    else .ok none
  else .ok none

def read (q : Atom) : Decode E.Written := do
  let input ← InquiryForm.parse q
  if let some w ← E.whole input then return w
  return .parts (← input.pieces.mapM E.part)

/-- The questions of a batch in their written order. -/
def batch (q : Atom) : Decode (List E.Written) := (questions q).mapM E.read

end Origins

/-- An interpretation of each original stage in a receiving family.
Changing the family keeps the reading of the question intact. -/
structure Entrance (t : Family Q) extends Origins where
  landing : Fin size → K
  leg : ∀ i, ActionOf (stage i).program (t.input (landing i)).program

namespace Entrance

variable (E : t.Entrance)

/-! ### What holds of a written question -/

/-- The parts at a stage that is reached from all of theirs. -/
def received {k : K} (u : ∀ i, E.landing i ⟶ k)
    (ps : List (Σ i, Statement (E.stage i).program)) : List (Statement (t.input k).program) :=
  ps.map fun x => (x.2.image (E.leg x.1)).image (t.action (u x.1))

/-- A property holds of a statement if it holds of its image. It holds of
parts if it holds of the question they form, from some stage on. -/
def Satisfies (H : ∀ k, (t.input k).Claim → Prop) : E.Written → Prop
  | .whole i ask => H (E.landing i) ((E.leg i).claim ask)
  | .parts ps => ∃ (k : K) (u : ∀ i, E.landing i ⟶ k), ∀ (l : K) (v : k ⟶ l),
      ∃ c : (t.input l).Claim, Combined (E.received (fun i => u i ≫ v) ps) c.val ∧ H l c

/-- The question as it arrives at the end of the routes. -/
inductive Arrives {tip : K} (r : ∀ i : K, i ⟶ tip) : E.Written → (t.input tip).Claim → Prop
  | whole (i : Fin E.size) (ask : (E.stage i).Claim) :
      Arrives r (.whole i ask) ((t.action (r (E.landing i))).claim ((E.leg i).claim ask))
  | parts {ps : List (Σ i, Statement (E.stage i).program)} {q : (t.input tip).Claim}
      (formed : Combined (E.received (fun i => r (E.landing i)) ps) q.val) :
      Arrives r (.parts ps) q

variable {E}

theorem received_congr (free : Q.Free) {k : K} {u v : ∀ i, E.landing i ⟶ k}
    (same : ∀ i, Q.project.map (u i) = Q.project.map (v i))
    (ps : List (Σ i, Statement (E.stage i).program)) : E.received u ps = E.received v ps :=
  List.map_congr_left fun x _ => Statement.ext (t.same_claims free (same x.1) _) rfl

theorem received_later {k l : K} (u : ∀ i, E.landing i ⟶ k) (v : k ⟶ l)
    (ps : List (Σ i, Statement (E.stage i).program)) :
    (E.received u ps).map (Statement.image (t.action v)) = E.received (fun i => u i ≫ v) ps := by
  unfold received
  rw [List.map_map]
  exact List.map_congr_left fun x _ => Statement.ext (t.compose _ _ _).symm rfl

variable {tip : K} {r : ∀ i : K, i ⟶ tip} (free : Q.Free) (cone : Cone Q r)

include free cone in
/-- Every later stage has a way back for the parts at the common stage. -/
theorem returned {l : K} (v : tip ⟶ l) {ps : List (Σ i, Statement (E.stage i).program)} :
    ∀ x ∈ E.received (fun i => r (E.landing i)) ps,
      (t.action (r l)).claim ((t.action v).claim x.claim) = x.claim := by
  intro x mem
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp mem
  change (t.action (r l)).claim ((t.action v).claim ((t.action (r _)).claim _)) =
    (t.action (r _)).claim _
  rw [← t.compose,← t.compose]
  refine t.same_claims free ?_ _
  rw [Functor.map_comp,cone,← Functor.map_comp]
  exact cone _ _ _

include free cone in
/-- What holds of a written question holds of the question that arrives
at the common stage, and conversely. -/
theorem satisfies_iff {H : ∀ k, (t.input k).Claim → Prop} (same : t.Invariant H)
    {w : E.Written} {q : (t.input tip).Claim} (here : E.Arrives r w q) :
    E.Satisfies H w ↔ H tip q := by
  cases here with
  | whole i ask => exact (same.along (r _) _).symm
  | @parts ps q formed =>
    constructor
    · rintro ⟨k,u,later⟩
      obtain ⟨c,here,holds⟩ := later tip (r k)
      rw [received_congr free (v := fun i => r (E.landing i)) (fun i => cone _ _ _)] at here
      exact Subtype.ext (here.unique formed) ▸ holds
    · intro holds
      refine ⟨tip,fun i => r (E.landing i),fun l v =>
        ⟨(t.action v).claim q,?_,(same.along v q).mpr holds⟩⟩
      rw [← received_later]
      exact formed.image (returned free cone v)

include free cone in
/-- The route from the common stage to itself fixes every question that
arrives there. -/
theorem Arrives.fixed {w : E.Written} {q : (t.input tip).Claim} (here : E.Arrives r w q) :
    (t.action (r tip)).claim q = q := by
  cases here with
  | whole i ask =>
    rw [← t.compose]
    exact t.same_claims free (cone _ _ _) _
  | parts formed =>
    have moved := formed.image (returned free cone (r tip))
    rw [received_later,received_congr free (v := fun i => r (E.landing i))
      (fun i => cone _ _ _)] at moved
    exact Subtype.ext (moved.unique formed)

end Entrance

/-! ### Properties of the limits -/

section Limits

variable (free : Q.Free) (certs : Q.Supported)

/-- Truth in the limit of the positive facts. -/
theorem facts_invariant : t.Invariant fun k q =>
    (InferenceTheory.ambient (t.whole free certs).F).Holds
      (InferenceTheory.inject (t.whole free certs).F (Q.project.obj k) q) :=
  ⟨fun u q =>
    iff_of_eq (congrArg _ (InferenceTheory.along (t.whole free certs).F (Q.project.map u) q))⟩

variable (opens : t.Open)

/-- Derivability from the rules of all stages. -/
theorem rules_invariant : t.Invariant fun _ q =>
    (ruleLimit opens free certs).Holds (placed opens free certs q) :=
  ⟨fun u q => iff_of_eq (congrArg _ (placed_later opens free certs u q))⟩

/-- Being one particular judgment of the limit. -/
theorem judgment_invariant (J : (ruleLimit opens free certs).Judgment) :
    t.Invariant fun _ q => placed opens free certs q = J :=
  ⟨fun u q => iff_of_eq (congrArg (· = J) (placed_later opens free certs u q))⟩

variable {tip : K} {r : ∀ i : K, i ⟶ tip} (cone : Cone Q r)

include cone in
/-- A written question denotes one judgment of the limit. It is that of
the question which arrives at the common stage. -/
theorem denotes {E : t.Entrance} {w : E.Written} {q : (t.input tip).Claim}
    (here : E.Arrives r w q) (J : (ruleLimit opens free certs).Judgment) :
    E.Satisfies (fun _ q => placed opens free certs q = J) w ↔ placed opens free certs q = J :=
  Entrance.satisfies_iff free cone (judgment_invariant free certs opens J) here

variable {q : (t.input tip).Claim} (fixed : (t.action (r tip)).claim q = q)

include cone fixed in
/-- The rules of all stages prove a question that arrives at the common
stage exactly when the rules of this stage do. -/
theorem holds_at_tip : (ruleLimit opens free certs).Holds (placed opens free certs q) ↔
    (t.input tip).program.closed q := by
  refine (rules_iff opens free certs q).trans ⟨?_,fun proof => ⟨tip,𝟙 tip,by rwa [t.unit]⟩⟩
  rintro ⟨l,u,proof⟩
  have back := closed_along free opens (r l) proof
  rwa [← t.compose,t.same_claims free (cone _ _ u),fixed] at back

include cone fixed in
/-- The same for the positive facts. -/
theorem facts_at_tip : (InferenceTheory.ambient (t.whole free certs).F).Holds
      (InferenceTheory.inject (t.whole free certs).F (Q.project.obj tip) q) ↔
    answers (t.input tip).program q := by
  refine (facts_iff free certs q).trans ⟨?_,fun known => ⟨tip,𝟙 tip,by rwa [t.unit]⟩⟩
  rintro ⟨l,u,known⟩
  have back := t.carry free (r l) _ known
  rwa [← t.compose,t.same_claims free (cone _ _ u),fixed] at back

include cone fixed in
/-- With a common stage the two limits agree on a question that is not
about a single step. For a path only the answers of this stage have to
compose from its first state. -/
theorem agree_at_tip (visible : positive (t.input tip).program q)
    (still : ∀ x y, observe q.val ≠ .step x y) (sorts : (t.input tip).program.Composable q) :
    (ruleLimit opens free certs).Holds (placed opens free certs q) ↔
      (InferenceTheory.ambient (t.whole free certs).F).Holds
        (InferenceTheory.inject (t.whole free certs).F (Q.project.obj tip) q) :=
  (holds_at_tip free certs opens cone fixed).trans
    ((closed_iff_answers visible still sorts).trans (facts_at_tip free certs cone fixed).symm)

end Limits

#print axioms Entrance.satisfies_iff
#print axioms agree_at_tip

end Mettapedia.GSLT.FamilyInterpretation.Positive.Family
