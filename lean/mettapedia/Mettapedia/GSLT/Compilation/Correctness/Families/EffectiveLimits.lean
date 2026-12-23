module

public import Mettapedia.GSLT.Compilation.Correctness.Families.EffectiveChanges

/-!
# Offered images and maps between whole diagrams

A choice of images passes the comparison of its squares exactly when it
represents a map from the limit of the client diagram to the limit of
the receiving one. There is then only one such map. A question holds
after this map when some receiver has a proof of it, and the search
finds a receiver for all the questions together.

The limits are those of the positive statements. A step of the client
language can thus become a path, and an inequality between names need
not be preserved.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation.Positive.Family

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (Represents)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.GSLT.Control.ListedStageRoutes (listed)
open PresentedRoutes IndCompiler IndCompiler.Contextual DependentJudgments

variable {K : Type} [SmallCategory K] [DecidableEq K] {Q : Presentation K} (t : Family Q)
  (free : Q.Free) (certs : Q.Supported)

/-- The diagram of all stages, with routes identified by the equations. -/
noncomputable abbrev whole : IndDiagram InferenceTheory.{0} :=
  Q.diagram free certs (t.stages free) (t.respects free)

section Meaning

variable {s : Nat} {stage : Fin s → Submission} (a : ∀ i, t.Offer (stage i))

include free certs in
/-- Two routes to one stage can be completed to routes from all the
images. The new routes continue the given ones. -/
theorem completed {i j : Fin s} {k : K} (f : (a i).landing ⟶ k) (g : (a j).landing ⟶ k) :
    ∃ (l : K) (r : ∀ i, (a i).landing ⟶ l) (p : k ⟶ l),
      Q.project.map (f ≫ p) = Q.project.map (r i) ∧
      Q.project.map (g ≫ p) = Q.project.map (r j) := by
  let _ : IsFiltered (Quotient Q.relation) := Q.filtered free certs
  obtain ⟨m,u,w,one⟩ := ListedRepresentatives.extend_leg
    (fun i => Q.project.obj (a i).landing) (i := i) (Q.project.map f)
  obtain ⟨⟨l⟩,h,two⟩ := IsFilteredOrEmpty.cocone_maps (Q.project.map g ≫ w) (u j)
  have lifted v : ∃ r : (a v).landing ⟶ l, Q.project.map r = u v ≫ h :=
    Q.project.map_surjective (X := (a v).landing) (Y := l) (u v ≫ h)
  choose r hr using lifted
  obtain ⟨p,hp⟩ := Q.project.map_surjective (X := k) (Y := l) (w ≫ h)
  refine ⟨l,r,p,?_,?_⟩
  · rw [Q.project.map_comp,hp,hr,← one,Category.assoc]
  · rw [Q.project.map_comp,hp,hr,← two,Category.assoc]

/-- What a question about the images says about the whole diagram. A
sequent holds in the limit of the inference systems. Two states from
different stages are connected when some stage has a path between their
images. -/
def Meaning : Ask stage → Prop
  | .sequent i q => (InferenceTheory.ambient (t.whole free certs).F).Holds
      (InferenceTheory.inject (t.whole free certs).F (Q.project.obj (a i).landing)
        ((a i).leg.claim q))
  | .between i j x y => ∃ (k : K) (f : (a i).landing ⟶ k) (g : (a j).landing ⟶ k),
      (t.input k).program.Reaches ((t.action f).state ((a i).leg.state x))
        ((t.action g).state ((a j).leg.state y))

theorem meaning_iff (q : Ask stage) :
    (∃ k r, t.Answered a q k r) ↔ t.Meaning free certs a q := by
  cases q with
  | sequent i q =>
    refine Iff.trans ?_ (InferenceTheory.holds_iff (t.whole free certs).F
      (i := Q.project.obj (a i).landing) ((a i).leg.claim q)).symm
    constructor
    · rintro ⟨k,r,ok⟩
      exact ⟨Q.project.obj k,Q.project.map (r i),(statements_iff _ _).mpr ok⟩
    · rintro ⟨⟨k⟩,f,ok⟩
      obtain ⟨f,rfl⟩ := Q.project.map_surjective (X := (a i).landing) (Y := k) f
      obtain ⟨l,r,p,one,_⟩ := t.completed free certs a f f
      have here : answers (t.input k).program ((t.action f).claim ((a i).leg.claim q)) :=
        (statements_iff _ _).mp ok
      have moved := t.carry free p _ here
      rw [← t.compose,t.same_claims free one] at moved
      exact ⟨l,r,moved⟩
  | between i j x y =>
    constructor
    · rintro ⟨k,r,ok⟩
      exact ⟨k,r i,r j,ok⟩
    · rintro ⟨k,f,g,ok⟩
      obtain ⟨l,r,p,one,two⟩ := t.completed free certs a f g
      have moved := (t.preserves free p).path ok
      rw [← t.state_comp,← t.state_comp,t.same_state free one,t.same_state free two] at moved
      exact ⟨l,r,moved⟩

/-- The request that a question becomes at a receiver. -/
def Received : (q : Ask stage) → (k : K) → (∀ i, (a i).landing ⟶ k) → (t.input k).Claim → Prop
  | .sequent i q,_,r,c => c = (t.action (r i)).claim ((a i).leg.claim q)
  | .between i j x y,_,r,c => Motion.observe c.val =
      .path ((t.action (r i)).state ((a i).leg.state x)).val
        ((t.action (r j)).state ((a j).leg.state y)).val

theorem answered_iff (q : Ask stage) (k : K) (r : ∀ i, (a i).landing ⟶ k) :
    t.Answered a q k r ↔ ∃ c, t.Received a q k r c ∧ answers (t.input k).program c := by
  cases q with
  | sequent i q =>
    refine ⟨fun ok => ⟨_,rfl,ok⟩,?_⟩
    rintro ⟨c,same,ok⟩
    change c = (t.action (r i)).claim ((a i).leg.claim q) at same
    subst same
    exact ok
  | between i j x y =>
    constructor
    · intro go
      obtain ⟨d,c,h⟩ := go.same_context
      obtain ⟨p,seen⟩ := Program.path_question d c h
      exact ⟨p,seen,Receiving.positive_observed (by rw [seen]; nofun),.path seen go⟩
    · rintro ⟨p,seen,_,known⟩
      exact (Program.Reads.path_iff seen).mp known

/-- The contextual program of the receiving stage runs the derivations
for the whole batch in one ordered execution. -/
theorem answered_by_execution {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {H : Type}
    (X : Interface.Frames Tm Hom) (o : Obj) (prior : H) (asks : List (Ask stage))
    (k : K) (r : ∀ i, (a i).landing ⟶ k) :
    (∀ q ∈ asks, t.Answered a q k r) ↔ ∃ cs : Fin asks.length → (t.input k).Claim,
      (∀ e, t.Received a (asks.get e) k r (cs e) ∧ Receiving.positive (t.input k).program (cs e)) ∧
      (t.input k).program.executePlans X o prior cs := by
  constructor
  · intro all
    have each e := (t.answered_iff a (asks.get e) k r).mp (all _ (List.get_mem asks e))
    choose cs got known using each
    exact ⟨cs,fun e => ⟨got e,(known e).1⟩,
      (Program.executePlans_iff _ X o prior cs).mpr fun e => (known e).2⟩
  · rintro ⟨cs,got,run⟩ q mem
    obtain ⟨e,rfl⟩ := List.mem_iff_get.mp mem
    exact (t.answered_iff a _ k r).mpr ⟨cs e,(got e).1,(got e).2,
      (Program.executePlans_iff _ X o prior cs).mp run e⟩

end Meaning

/-! ### The client diagram -/

section Morphism

variable {E : Type} {n : Nat} {G : NamedGraph (Fin n) E} (d : Family G.presentation)
  (certs' : G.presentation.Supported)

abbrev sources (i : Fin n) : Submission := d.input (G.point i)

/-- The compared squares are those over the written arrows. -/
def Lists (links : List (Link d.sources)) : Prop :=
  ∀ l, l ∈ links ↔ ∃ (i j : G.Index) (u : i ⟶ j), listed G.presentation.arrows u ∧
    l = ⟨G.name i,G.name j,d.action u⟩

variable {d} {links : List (Link d.sources)} {t}

def changeOf (all : d.Lists links) (a : ∀ i, t.Offer (d.sources i))
    (ok : ∀ l ∈ links, ∃ k r, t.Commutes a l k r) : d.Change t where
  landing i := (a (G.name i)).landing
  leg i := (a (G.name i)).leg
  justified i := (a (G.name i)).justified
  square {i j} u given := by
    obtain ⟨k,r,h⟩ := ok ⟨G.name i,G.name j,d.action u⟩ ((all _).mpr ⟨i,j,u,given,rfl⟩)
    exact ⟨k,r _,r _,(t.compared_iff a _ k r).mpr h⟩

/-- Representatives of one map at two stages agree after an arrow
between the stages, at some later stage of the target. -/
theorem square_of_represents {C : Type*} [Category C] {X Y : IndDiagram C}
    {f : X.value ⟶ Y.value} {i j : X.I} {p q : Y.I} {a : X.F.obj i ⟶ Y.F.obj p}
    {b : X.F.obj j ⟶ Y.F.obj q} (one : Represents f i p a) (two : Represents f j q b)
    (u : i ⟶ j) : Y.EventuallyEqual (X.F.map u ≫ b) a := by
  refine (Y.eq_iff _ _).mp ?_
  rw [Ind.yoneda.map_comp,Category.assoc]
  exact (congrArg (Ind.yoneda.map (X.F.map u) ≫ ·) two).trans
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ f) (X.ι_naturality u)).trans one.symm))

variable (d t)

/-- The squares of a choice commute, each at a stage of its own, just
when the choice represents a map between the two limits. -/
theorem squares_iff (all : d.Lists links) (a : ∀ i, t.Offer (d.sources i)) :
    (∀ l ∈ links, ∃ k r, t.Commutes a l k r) ↔
      ∃ f : (d.whole G.free certs').value ⟶ (t.whole free certs).value, ∀ i : G.Index,
        Represents f (G.presentation.project.obj i) (Q.project.obj (a (G.name i)).landing)
          (a (G.name i)).justified.translation := by
  constructor
  · intro ok
    exact ((changeOf all a ok).unique G.free certs' free certs).exists
  · rintro ⟨f,rep⟩ l mem
    obtain ⟨i,j,u,_,rfl⟩ := (all l).mp mem
    obtain ⟨⟨k⟩,p,q,eq⟩ := square_of_represents (rep i) (rep j) (G.presentation.project.map u)
    obtain ⟨p,rfl⟩ := Q.project.map_surjective (X := (a (G.name j)).landing) (Y := k) p
    obtain ⟨q,rfl⟩ := Q.project.map_surjective (X := (a (G.name i)).landing) (Y := k) q
    obtain ⟨m,r,w,first,last⟩ := t.completed free certs a p q
    refine ⟨m,r,fun x => ?_⟩
    have here : (t.action p).claim ((a (G.name j)).leg.claim ((d.action u).claim x)) =
        (t.action q).claim ((a (G.name i)).leg.claim x) :=
      congrArg (fun g => g.map x) eq
    have moved := congrArg (t.action w).claim here
    rw [← t.compose,← t.compose,t.same_claims free first,t.same_claims free last] at moved
    exact moved

theorem represented_once (a : ∀ i, t.Offer (d.sources i))
    {f g : (d.whole G.free certs').value ⟶ (t.whole free certs).value}
    (hf : ∀ i : G.Index, Represents f (G.presentation.project.obj i)
      (Q.project.obj (a (G.name i)).landing) (a (G.name i)).justified.translation)
    (hg : ∀ i : G.Index, Represents g (G.presentation.project.obj i)
      (Q.project.obj (a (G.name i)).landing) (a (G.name i)).justified.translation) : f = g :=
  IndDiagram.hom_ext fun i => (hf i.as).symm.trans (hg i.as)

/-- A sequent of the client holds after the map if and only if its
chosen image holds in the receiving limit. -/
theorem meaning_after (a : ∀ i, t.Offer (d.sources i))
    {f : (d.whole G.free certs').value ⟶ (t.whole free certs).value}
    (rep : ∀ i : G.Index, Represents f (G.presentation.project.obj i)
      (Q.project.obj (a (G.name i)).landing) (a (G.name i)).justified.translation)
    (i : Fin n) (q : (d.sources i).Claim) :
    t.Meaning free certs a (.sequent i q) ↔
      (InferenceTheory.ambient (t.whole free certs).F).Holds ((InferenceTheory.transport f).map
        (InferenceTheory.inject (d.whole G.free certs').F (G.presentation.project.obj (G.point i)) q)) := by
  have moved := InferenceTheory.transport_inject (rep (G.point i)) q
  unfold Meaning
  exact iff_of_eq (congrArg _ moved.symm)

variable (offered : ∀ i, Nat → List (t.Offer (d.sources i))) (some : 0 < n)
  (extra : List K) (edges : List Nat) (asks : List (Ask d.sources))

/-- The search over images, cones and proofs succeeds exactly when some
offered family of images represents a map between the limits after which
all the questions hold. -/
theorem offered_map (all : d.Lists links) (good : Q.Inside extra.toFinset edges) :
    (∃ m, t.offeredSearch free offered some extra edges links asks m = true) ↔
      ∃ a : ∀ i, t.Offer (d.sources i), (∀ i, ∃ m, a i ∈ offered i m) ∧
        (∃ f : (d.whole G.free certs').value ⟶ (t.whole free certs).value, ∀ i : G.Index,
          Represents f (G.presentation.project.obj i) (Q.project.obj (a (G.name i)).landing)
            (a (G.name i)).justified.translation) ∧
        ∀ q ∈ asks, t.Meaning free certs a q := by
  rw [t.offered_iff free offered some extra edges links asks certs good]
  refine exists_congr fun a => and_congr_right fun _ => and_congr ?_ ?_
  · exact squares_iff t free certs d certs' all a
  · exact forall_congr' fun q => imp_congr_right fun _ => t.meaning_iff free certs a q

end Morphism

#print axioms meaning_iff
#print axioms answered_by_execution
#print axioms squares_iff
#print axioms meaning_after
#print axioms offered_map

end Mettapedia.GSLT.FamilyInterpretation.Positive.Family
