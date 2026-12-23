module

public import Mettapedia.GSLT.Compilation.Correctness.Families.EffectiveRepresentatives
public import Mettapedia.GSLT.Compilation.Correctness.Observations.PositiveMovements

/-!
# Questions about offered interpretations

A client diagram has finitely many stages and generating arrows. Its
stages are interpreted in a receiving diagram without a last stage, by
representatives from an effective supply. The two sides of each square
are compared on every declaration of the source, whether or not a
question mentions it.

A question can be a sequent with its own local context. It can also ask
for a path whose two ends come from different source stages. Both ends
are sent along the routes that were found for the whole batch.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation.Positive

open _root_.CategoryTheory
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open DependentJudgments PresentedRoutes IndCompiler IndCompiler.Contextual
open Receiving (ActionOf PositiveImages positive positive_image)
open Program (Reads)

/-! ### An action is determined by the sequents it sends -/

section Actions

variable {A : Submission} {B C : Program}

private theorem lift_closed (a : Term 0) : (liftClosed a : Term 0) = a := by
  have same : (Fin.elim0 : Ren 0 0) = id := funext fun i => i.elim0
  change rename Fin.elim0 a = a
  rw [same]
  exact rename_id a

/-- Comparing the two tables is the same as comparing the images of all
well-formed sequents. A constant occurs in a reflexive equation of its
type, a judgment at the variables of its own telescope. -/
theorem agree_iff_claims (f g : ActionOf A.program B) :
    OpenAction.agree A.program.root.entry f.val g.val ↔ ∀ q, f.claim q = g.claim q := by
  refine ⟨fun same q => Subtype.ext (OpenAction.Agreement.sequent same q.property),fun each => ?_⟩
  refine OpenAction.agree_iff.mpr ⟨fun p known => ?_,fun i => ?_⟩
  · have scope := A.stage.formed.constants p known
    have here := OperatorSubstitution.identity_checked A.stage.formed _ (List.mem_map_of_mem known)
    rw [ConstantExpansion.expand_identity] at here
    have ok : Motion.Typed A.program.root
        ⟨0,.nil,[],.equation p.2.type (.const p.1) (.const p.1)⟩ := by
      intro c mem
      simp only [Motion.Sequent.requirements,Motion.Goal.requirements,List.flatMap_nil,List.nil_append,
        List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl | rfl
      · simp only [Check.answer,DependentFormation.answers_iff]
        exact scope
      · exact here
      · exact here
    have eq := congrArg Subtype.val (each ⟨_,ok⟩)
    simp only [ActionOf.claim,OpenAction.sequent,OpenAction.goal,ConstantExpansion.expand,
      Motion.Sequent.mk.injEq,Motion.Goal.equation.injEq,heq_eq_eq] at eq
    simpa only [lift_closed] using eq.2.2.2.2.1
  · have ok : Motion.Typed A.program.root ⟨_,(A.program.root.judgments.get i).telescope,[],
        .judgment ⟨i,ids⟩⟩ := by
      refine (slots_iff _ _ _ _).mpr ⟨A.stage.formed.judgments _ (List.get_mem _ i),fun j => ?_⟩
      simpa [ids] using (FormationSensitive.Typing.var (R := rules A.program.root.entry)
        (Γ := (A.program.root.judgments.get i).telescope) j)
    have eq := congrArg Subtype.val (each ⟨_,ok⟩)
    simp only [ActionOf.claim,OpenAction.sequent,OpenAction.goal,OpenAction.generic_call,
      Motion.Sequent.mk.injEq,Motion.Goal.judgment.injEq,heq_eq_eq] at eq
    exact eq.2.2.2

def followedBy {A : Program} (f : ActionOf A B) (g : ActionOf B C) : ActionOf A C :=
  ⟨f.val.thenMap g.val,f.property.compose g.property⟩

theorem followed_claim {A : Program} (f : ActionOf A B) (g : ActionOf B C) (q : A.Claim) :
    (followedBy f g).claim q = g.claim (f.claim q) :=
  Subtype.ext (OpenAction.composite_sequent _ _ _)

end Actions

def proves (A : Program) (q : A.Claim) (rank : Nat) : Bool :=
  let _ : DecidableEq (statements A).Judgment := inferInstanceAs (DecidableEq A.Claim)
  (code A).tryAll (fun _ : Fin 1 => ([],q)) rank

theorem proves_iff {A : Program} (q : A.Claim) : (∃ n, proves A q n) ↔ Family.answers A q := by
  let _ : DecidableEq (statements A).Judgment := inferInstanceAs (DecidableEq A.Claim)
  refine ((code A).all_iff _).trans ⟨fun all => ?_,fun one _ => ?_⟩
  · exact (statements_iff A q).mp ((PathStages.from_empty _ _).mp (all 0))
  · exact (PathStages.from_empty _ _).mpr ((statements_iff A q).mpr one)

namespace Family

variable {K : Type} [SmallCategory K] [DecidableEq K] {Q : Presentation K} (t : Family Q)

section Routes

variable (free : Q.Free) {i j k : K}

include free in
/-- Two routes with the same class in the presented category give the
same image of every question. -/
theorem same_claims {u v : i ⟶ j} (same : Q.project.map u = Q.project.map v)
    (q : (t.input i).Claim) : (t.action u).claim q = (t.action v).claim q := by
  let L := _root_.CategoryTheory.Quotient.lift Q.relation (t.stages free) (t.respects free)
  have eq : (t.stages free).map u = (t.stages free).map v := congrArg (fun w => L.map w) same
  exact congrArg (fun w => w.map q) eq

include free in
theorem same_state {u v : i ⟶ j} (same : Q.project.map u = Q.project.map v)
    (x : (t.input i).program.State) : (t.action u).state x = (t.action v).state x :=
  point_eq_of_claim_eq (A := t.input i) (B := t.input j)
    (maps_equation _) (maps_equation _) (t.same_claims free same) x

end Routes

/-! ### Finitely many source stages with offered images -/

/-- One image of a source stage. The interpretation can pass through
intermediate languages, at each of which its declarations were checked. -/
structure Offer (A : Submission) where
  landing : K
  leg : ActionOf A.program (t.input landing).program
  justified : Route leg

end Family

section Source

variable {s : Nat} (stage : Fin s → Submission)

/-- A generating arrow of the client diagram. -/
structure Link where
  source : Fin s
  target : Fin s
  action : ActionOf (stage source).program (stage target).program

inductive Ask where
  | sequent (i : Fin s) (q : (stage i).Claim)
  | between (i j : Fin s) (x : (stage i).program.State) (y : (stage j).program.State)

end Source

namespace Family

variable {K : Type} [SmallCategory K] [DecidableEq K] {Q : Presentation K} (t : Family Q)
  {s : Nat} {stage : Fin s → Submission} (a : ∀ i, t.Offer (stage i))

/-- The two sides of the square over one generating arrow, continued to
a receiver, send every sequent of its source to the same sequent. -/
def Commutes (l : Link stage) (k : K) (r : ∀ i, (a i).landing ⟶ k) : Prop :=
  ∀ q, (t.action (r l.target)).claim ((a l.target).leg.claim (l.action.claim q)) =
    (t.action (r l.source)).claim ((a l.source).leg.claim q)

/-- The comparison reads the two finite tables of declarations. -/
def compared (l : Link stage) (k : K) (r : ∀ i, (a i).landing ⟶ k) : Bool :=
  OpenAction.agree (stage l.source).program.root.entry
    ((l.action.val.thenMap (a l.target).leg.val).thenMap (t.action (r l.target)).val)
    ((a l.source).leg.val.thenMap (t.action (r l.source)).val)

theorem compared_iff (l : Link stage) (k : K) (r : ∀ i, (a i).landing ⟶ k) :
    t.compared a l k r ↔ t.Commutes a l k r := by
  refine (agree_iff_claims
    (followedBy (followedBy l.action (a l.target).leg) (t.action (r l.target)))
    (followedBy (a l.source).leg (t.action (r l.source)))).trans (forall_congr' fun q => ?_)
  rw [followed_claim,followed_claim,followed_claim]

def Answered : Ask stage → (k : K) → (∀ i, (a i).landing ⟶ k) → Prop
  | .sequent i q,k,r => answers (t.input k).program ((t.action (r i)).claim ((a i).leg.claim q))
  | .between i j x y,k,r => (t.input k).program.Reaches
      ((t.action (r i)).state ((a i).leg.state x)) ((t.action (r j)).state ((a j).leg.state y))

def tried : Ask stage → (k : K) → (∀ i, (a i).landing ⟶ k) → Nat → Bool
  | .sequent i q,k,r => proves (t.input k).program ((t.action (r i)).claim ((a i).leg.claim q))
  | .between i j x y,k,r => (t.input k).program.joins
      ((t.action (r i)).state ((a i).leg.state x)) ((t.action (r j)).state ((a j).leg.state y))

variable (free : Q.Free)

def square (l : Link stage) : Q.Observation (fun i => (a i).landing) where
  holds := t.Commutes a l
  test k r _ := t.compared a l k r
  found k r := by simp [t.compared_iff]
  later r p ok q := by rw [t.compose,t.compose,ok q]
  alike r v same ok q := by
    rw [← t.same_claims free (same l.target),← t.same_claims free (same l.source)]
    exact ok q

def inquiry (q : Ask stage) : Q.Observation (fun i => (a i).landing) where
  holds := t.Answered a q
  test := t.tried a q
  found k r := by
    cases q with
    | sequent => exact proves_iff _
    | between => exact Program.joins_iff _ _ _
  later r p ok := by
    cases q with
    | sequent =>
      simp only [Answered,t.compose] at ok ⊢
      exact t.carry free p _ ok
    | between =>
      simp only [Answered,t.state_comp] at ok ⊢
      exact (t.preserves free p).path ok
  alike r v same ok := by
    cases q with
    | sequent i q =>
      simp only [Answered] at ok ⊢
      rwa [← t.same_claims free (same i)]
    | between i j x y =>
      simp only [Answered] at ok ⊢
      rwa [← t.same_state free (same i),← t.same_state free (same j)]

/-- All the squares of the client diagram and all the questions are
tested at one receiver. -/
def tasks (links : List (Link stage)) (asks : List (Ask stage)) :
    Fin (links.length + asks.length) → Q.Observation (fun i => (a i).landing) :=
  Fin.append (fun l => t.square a free (links.get l)) (fun q => t.inquiry a free (asks.get q))

theorem tasks_all (links : List (Link stage)) (asks : List (Ask stage))
    (P : Q.Observation (fun i => (a i).landing) → Prop) :
    (∀ e, P (t.tasks a free links asks e)) ↔
      (∀ l ∈ links, P (t.square a free l)) ∧ ∀ q ∈ asks, P (t.inquiry a free q) := by
  unfold tasks
  constructor
  · intro all
    constructor
    · intro l mem
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
      simpa using all (Fin.castAdd _ i)
    · intro q mem
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
      simpa using all (Fin.natAdd _ i)
  · rintro ⟨first,last⟩ e
    refine Fin.addCases (fun i => ?_) (fun i => ?_) e
    · simpa using first _ (List.get_mem links i)
    · simpa using last _ (List.get_mem asks i)

variable {a}

def supply (offered : ∀ i, Nat → List (t.Offer (stage i))) : Supply K s where
  Alternative i := t.Offer (stage i)
  landing _ x := x.landing
  offered := offered

variable (offered : ∀ i, Nat → List (t.Offer (stage i))) (some : 0 < s)
  (extra : List K) (edges : List Nat) (links : List (Link stage)) (asks : List (Ask stage))

/-- Candidates for the images, a candidate cone in the receiving diagram
and proofs of all the questions are guessed at one natural number. -/
def offeredSearch (rank : Nat) : Bool :=
  (t.supply offered).search (Q := Q) some extra edges
    (fun a => t.tasks a free links asks) rank

/-- Success means that a family of offered images makes each square of
the client diagram commute at some stage and that each question is
answered at some stage. The receivers need not have been related. -/
theorem offered_iff (certs : Q.Supported) (good : Q.Inside extra.toFinset edges) :
    (∃ n, t.offeredSearch free offered some extra edges links asks n = true) ↔
      ∃ a : ∀ i, t.Offer (stage i), (∀ i, ∃ n, a i ∈ offered i n) ∧
        (∀ l ∈ links, ∃ k r, t.Commutes a l k r) ∧ ∀ q ∈ asks, ∃ k r, t.Answered a q k r := by
  refine ((t.supply offered).search_iff some extra edges _ free certs good).trans ?_
  refine exists_congr fun a => and_congr_right fun _ => ?_
  exact t.tasks_all a free links asks fun o => ∃ k r, o.holds k r

/-- The receiver that ends a successful search serves the whole batch. -/
theorem offered_receiver (good : Q.Inside extra.toFinset edges) :
    (∃ n, t.offeredSearch free offered some extra edges links asks n = true) ↔
      ∃ a : ∀ i, t.Offer (stage i), (∀ i, ∃ n, a i ∈ offered i n) ∧ ∃ k word legs,
        Q.Certified ((t.supply offered).origins extra a).toFinset edges k word legs ∧
        (∀ l ∈ links, t.Commutes a l k fun i => legs _ ((t.supply offered).landed extra a i)) ∧
        ∀ q ∈ asks, t.Answered a q k fun i => legs _ ((t.supply offered).landed extra a i) := by
  refine ((t.supply offered).search_receiver some extra edges _ good).trans ?_
  refine exists_congr fun a => and_congr_right fun _ => exists_congr fun k =>
    exists_congr fun word => exists_congr fun legs => and_congr_right fun _ => ?_
  exact t.tasks_all a free links asks fun o =>
    o.holds k fun i => legs _ ((t.supply offered).landed extra a i)

end Family

#print axioms agree_iff_claims
#print axioms proves_iff
#print axioms Family.offered_iff
#print axioms Family.offered_receiver

end Mettapedia.GSLT.FamilyInterpretation.Positive
