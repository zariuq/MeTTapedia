module

public import Mettapedia.GSLT.Compilation.Correctness.Families.IndTransform

/-!
# Transporting a successful batch across an ind-morphism

A client of a family offers maps of finitely many stages. After a
change of family, each offer is composed with the corresponding leg.
The new batch is defined before running either search. A comparison
at one stage of the old family need only become true eventually in
the new one. All comparisons can nevertheless be made at a single
receiver, uniformly in the terms and statements submitted later.

Only success is transported. The target may have other solutions and
can make its own choices of proofs.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation.Positive.Family.Change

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

variable {J K : Type} [SmallCategory J] [SmallCategory K] [DecidableEq J] [DecidableEq K]
    {P : Presentation J} {Q : Presentation K}
    {F : Family P} {T : Family Q} (c : F.Change T)
    (source : P.Free) (provided : P.Supported) (target : Q.Free) (supported : Q.Supported)

include source provided target supported in
/-- For each of finitely many routes, compare going to the old common
stage and then applying the change with applying the change immediately.
The comparisons at the new common stage agree on every sequent. -/
theorem align {I : Type} [Fintype I] (origin : I → J) {z : J}
    (arrows : ∀ i, origin i ⟶ z) :
    ∃ (k : K) (h : c.landing z ⟶ k) (v : ∀ i, c.landing (origin i) ⟶ k), ∀ i q,
      (T.action h).claim ((c.leg z).claim ((F.action (arrows i)).claim q)) =
        (T.action (v i)).claim ((c.leg (origin i)).claim q) := by
  let S := insert (c.landing z) (Finset.univ.image (c.landing ∘ origin))
  have top : c.landing z ∈ S := Finset.mem_insert_self _ _
  have mem (i : I) : c.landing (origin i) ∈ S :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem (c.landing ∘ origin) (Finset.mem_univ i))
  let compare (i : I) : Presentation.Pair (T.stages target) S :=
    { domain := (F.stages source).obj (origin i)
      left := ⟨_,top⟩
      right := ⟨_,mem i⟩
      first := (F.stages source).map (arrows i) ≫ (c.justified z).translation
      second := (c.justified (origin i)).translation }
  obtain ⟨_,rep,_⟩ := c.unique source provided target supported
  have good (i : I) : (compare i).agrees target supported (T.respects target) :=
    ((T.whole target supported).eq_iff (compare i).first (compare i).second).mpr
      (square_of_represents (rep (origin i)) (rep z) (P.project.map (arrows i)))
  have inside : Q.Inside S [] := by simp [Presentation.Inside]
  obtain ⟨k,_,r,_,together⟩ := (Q.comparisons target supported inside (T.stages target)
    (T.respects target) compare).mp good
  exact ⟨k,r _ top,fun i => r _ (mem i),fun i q => congrArg (fun f => f.map q) (together i)⟩

/-- Each slot and every intermediate declaration check is retained. -/
def send {A : Submission} (a : F.Offer A) : T.Offer A where
  landing := c.landing a.landing
  leg := followedBy a.leg (c.leg a.landing)
  justified := .join a.justified (c.justified a.landing) _ rfl

/-- Postcomposition acts on the supplied legs. A receiver may require
an additional finite diagram of its own. The client languages, their
links and the order of the offers stay fixed. -/
def push (b : F.Support) (extra : List K) (edges : List Nat)
    (inside : Q.Inside extra.toFinset edges) : T.Support where
  size := b.size
  stage := b.stage
  pos := b.pos
  offered i n := (b.offered i n).map c.send
  links := b.links
  extra := extra
  edges := edges
  inside := inside

include source provided target supported in
/-- Align all the origin maps with the image of the original reception.
One stage and one family of legs work for every claim of every origin. -/
theorem align_origins {b : F.Support} (v : b.Reception) :
    let a := fun i => c.send (v.images i)
    ∃ (k : K) (h : c.landing v.stage ⟶ k) (r : ∀ i, (a i).landing ⟶ k),
      (∀ l ∈ b.links, T.Commutes a l k r) ∧ ∀ i (q : (b.stage i).Claim),
        (T.action h).claim ((c.leg v.stage).claim
          ((F.action (v.maps i)).claim ((v.images i).leg.claim q))) =
          (T.action (r i)).claim ((a i).leg.claim q) := by
  intro a
  obtain ⟨k,h,r,aligned⟩ :=
    c.align source provided target supported (fun i => (v.images i).landing) v.maps
  have claims i (q : (b.stage i).Claim) :
      (T.action h).claim ((c.leg v.stage).claim
        ((F.action (v.maps i)).claim ((v.images i).leg.claim q))) =
        (T.action (r i)).claim ((a i).leg.claim q) := by
    change _ = (T.action (r i)).claim ((followedBy _ _).claim _)
    rw [followed_claim]
    exact aligned i _
  refine ⟨k,h,r,?_,claims⟩
  intro l listed q
  erw [← claims l.target,← claims l.source]
  exact congrArg ((T.action h).claim ∘ (c.leg v.stage).claim) (v.squares l listed q)

variable (b : F.Batch) (extra : List K) (edges : List Nat)
    (inside : Q.Inside extra.toFinset edges)

def move : T.Batch where
  toSupport := c.push b.toSupport extra edges inside
  asks := b.asks

include source provided target supported in
theorem transport_to (v : b.toSupport.Reception) (answers : ∀ q ∈ b.asks, F.Answered v.images q v.stage v.maps) :
    let a := fun i => c.send (v.images i)
    ∃ (k : K) (r : ∀ i, (a i).landing ⟶ k),
      (∀ l ∈ b.links, T.Commutes a l k r) ∧ ∀ q ∈ b.asks, T.Answered a q k r := by
  intro a
  obtain ⟨k,h,r,squares,claims⟩ := c.align_origins source provided target supported v
  have points i (x : (b.stage i).program.State) :
      (T.action h).state ((c.leg v.stage).state
        ((F.action (v.maps i)).state ((v.images i).leg.state x))) =
        (T.action (r i)).state ((a i).leg.state x) :=
    point_eq_of_claim_eq (A := b.stage i) (B := T.input k)
      (claim₁ := (T.action h).claim ∘ (c.leg v.stage).claim ∘
        (F.action (v.maps i)).claim ∘ (v.images i).leg.claim)
      (claim₂ := (T.action (r i)).claim ∘ (a i).leg.claim)
      (point₁ := (T.action h).state ∘ (c.leg v.stage).state ∘
        (F.action (v.maps i)).state ∘ (v.images i).leg.state)
      (point₂ := (T.action (r i)).state ∘ (a i).leg.state)
      (fun _ _ _ e => maps_equation _ _ _ _ (maps_equation _ _ _ _
        (maps_equation _ _ _ _ (maps_equation _ _ _ _ e))))
      (fun _ _ _ e => maps_equation _ _ _ _ (maps_equation _ _ _ _ e))
      (claims i) x
  refine ⟨k,r,squares,fun q member => ?_⟩
  · have old := answers q member
    cases q with
    | sequent i q =>
      simp only [Answered] at old ⊢
      erw [← claims i]
      exact T.carry target h _ ((c.justified v.stage).send _ old)
    | between i j x y =>
      simp only [Answered] at old ⊢
      erw [← points i x,← points j y]
      exact (T.preserves target h).path ((c.justified v.stage).preserves.path old)

include source provided target supported in
/-- No two images need agree at the first receiving stage, and no
proof search rank of the source is reused at the target. -/
theorem carry (found : ∃ n, F.fourRules.search (.batch b) n) :
    ∃ n, T.fourRules.search (.batch (c.move b extra edges inside)) n := by
  obtain ⟨v,answers⟩ := (batch_iff b).mp
    ((F.fourRules.search_theory F.fourRules_read _).mp found)
  obtain ⟨k,r,squares,done⟩ := c.transport_to source provided target supported b v answers
  apply (batch_search T.fourRules_read target (c.move b extra edges inside)).mpr
  apply (T.offered_iff target _ _ _ _ _ _ supported inside).mpr
  refine ⟨fun i => c.send (v.images i),fun i => ?_,
    fun l mem => ⟨k,r,squares l mem⟩,fun q mem => ⟨k,r,done q mem⟩⟩
  obtain ⟨n,here⟩ := v.offered i
  exact ⟨n,List.mem_map_of_mem here⟩

#print axioms align
#print axioms align_origins
#print axioms transport_to
#print axioms carry

end Mettapedia.GSLT.FamilyInterpretation.Positive.Family.Change
