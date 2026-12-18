module

public import Mettapedia.GSLT.Compilation.Correctness.DependentProofResolution
public import Mettapedia.GSLT.Compilation.Correctness.CollectionProofTransport

/-!
# Collection matches carrying open dependent derivations

The receiving proof at a slot must work for all its uses. Compare the
full records of the dependent interpreter after one common change of
stage. This permits copying, erasure and identification of slots.

When a map carries proof choices, those choices determine the action.
For a map of the underlying languages alone, pointwise agreement lets
the reader take the first checked plan. It can always rerun the chosen
plan on a finite match. All source children are checked, including
those without a receiving occurrence.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Graft

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (Represents)
open CollectionSelections.Descent (Alignment Matching)
open CollectionSelections.Descent.Alignment (relabel)
open Choices (Map Pointwise)
open Resolve (Ready issue Input Selects)

namespace Matches

variable {I J K L M N : Type} {D E F : IndDiagram Stage}
    (s : Alignment I J K L) (t : Alignment K L M N)
    {d : Matching I J (Evidence D)} {w : Matching M N (Evidence F)}

theorem exact_at (f : D.value ⟶ E.value) :
    (∃ v, s.Sends (fun p y => transport f p = y) d v) ↔ s.Fits (transport f) d :=
  s.exists_iff (transport f) id (fun _ _ => Iff.rfl)

/-- The intermediate pairing is necessary even if all its output
positions are subsequently erased. -/
theorem factor (f : D.value ⟶ E.value) (g : E.value ⟶ F.value) :
    (∃ v, s.Sends (fun p y => transport f p = y) d v ∧ t.Sends (fun p y => transport g p = y) v w) ↔
      s.Fits (transport f) d ∧ s.Joins t ∧ (s.comp t).Sends (fun p y => transport (f ≫ g) p = y) d w := by
  rw [← exact_at s f]
  apply Alignment.through_iff
  rintro x _ rfl z
  rw [transport_comp]

theorem public_factor (f : Map D E) (g : Map E F) (last : Pointwise g) (direct : Pointwise (f ≫ g)) :
    (∃ v, s.Sends (Choices.Carries f) d v ∧ t.Sends (Choices.Carries g) v w) ↔
      (∃ v, s.Sends (Choices.Carries f) d v) ∧ s.Joins t ∧ (s.comp t).Sends (Choices.Carries (f ≫ g)) d w := by
  apply Alignment.through_iff
  intro x y first z
  constructor
  · intro second
    exact (Choices.compose f g last direct _ _).mpr ⟨_,first,second⟩
  · intro h
    obtain ⟨y',hy⟩ := Choices.total g y
    have sent := (Choices.compose f g last direct _ _).mpr ⟨_,first,hy⟩
    exact ((Choices.pointwise_iff _).mp direct x).unique sent h ▸ hy

#print axioms factor
#print axioms public_factor

variable {i : D.I} {j k : E.I}

theorem put_along {m : E.I} (u : j ⟶ m) (x : RecordAt (E.F.obj j)) :
    put E m ((E.F.map u).send x) = put E j x :=
  (Choices.chosen E).ι_step u x

/-- All the records concerned may be compared on the same pair of
routes, with exact equality of the logs after transport. -/
theorem records_iff [Finite s.Use] {A : Type}
    (x : Matching I J A) (y : Matching K L (RecordAt (E.F.obj k)))
    (send : A → RecordAt (E.F.obj j)) :
    s.Sends (fun p q => put E j (send p) = put E k q) x y ↔
      ∃ (l : E.I) (u : j ⟶ l) (v : k ⟶ l),
        s.Sends (fun p q => (E.F.map u).send (send p) = (E.F.map v).send q) x y := by
  constructor
  · intro h
    let stages (b : Bool) : E.I := if b then j else k
    obtain ⟨l,u,_,all⟩ := IndDiagram.detects (E := s.Use) (fun _ => E.F ⋙ logs) stages []
      (fun _ => true) (fun _ => false) (fun r => send (x.child (s.pat r))) (fun r => y.child (s.left r))
    refine ⟨l,u true,u false,fun r => ⟨(h r).1,(h r).2.1,?_⟩⟩
    have eq := (all r l (𝟙 l)).mp (h r).2.2
    rw [Category.comp_id,Category.comp_id] at eq
    exact eq
  · rintro ⟨l,u,v,h⟩ r
    refine ⟨(h r).1,(h r).2.1,?_⟩
    exact (put_along u _).symm.trans ((congrArg (put E l) (h r).2.2).trans (put_along v _))

theorem lifted [Finite s.Use] {f : D.value ⟶ E.value} {a : D.F.obj i ⟶ E.F.obj j}
    (leg : Represents f i j a) (x : Matching I J (RecordAt (D.F.obj i)))
    (y : Matching K L (RecordAt (E.F.obj k))) :
    s.Sends (fun p q => transport f p = q) (relabel x (put D i)) (relabel y (put E k)) ↔
      ∃ (l : E.I) (u : j ⟶ l) (v : k ⟶ l),
        s.Sends (fun p q => (E.F.map u).send (a.send p) = (E.F.map v).send q) x y := by
  rw [← records_iff s x y a.send]
  exact forall_congr' fun r => by simp only [relabel,Function.comp_apply,from_leg leg]

#print axioms lifted

variable {f : Map D E} {a : (D.F.obj i).source ⟶ (E.F.obj j).source}

theorem image (leg : Represents f i j a) (plan : Plan (D.F.obj i).lang (E.F.obj j).lang a.val)
    (x : RecordAt (D.F.obj i)) :
    Choices.Carries f (put D i x) (put E j (issue (a := a) plan x)) :=
  ⟨i,j,a,x,_,leg,rfl,rfl,_,.expand plan,rfl⟩

/-- The same function supplies proposals at all occurrences. Every original
child is checked, even if it is later erased. A collision of two
receiving slots is legal only with equal records at a common stage. -/
def Batch (a : (D.F.obj i).source ⟶ (E.F.obj j).source)
    (x : Matching I J (RecordAt (D.F.obj i))) (y : Matching K L (RecordAt (E.F.obj k)))
    (advice : Ticket (D.F.obj i).lang → Option (Record (E.F.obj j).lang)) :=
  ∃ (l : E.I) (u : j ⟶ l) (v : k ⟶ l) (bound : ℕ), ∀ n ≥ bound,
    ∃ out : I → RecordAt (E.F.obj j),
      (∀ h, Ready a (x.child h) (out h) n advice) ∧
      s.Sends (fun p q => (E.F.map u).send p = (E.F.map v).send q)
        ⟨x.position,out⟩ y

variable [Finite I] [Finite s.Use] (x : Matching I J (RecordAt (D.F.obj i)))
    (y : Matching K L (RecordAt (E.F.obj k)))

theorem selected_iff {advice : Ticket (D.F.obj i).lang → Option (Record (E.F.obj j).lang)}
    {plan : Plan (D.F.obj i).lang (E.F.obj j).lang a.val}
    (chosen : Selects a.val advice plan) :
    s.Sends (fun p q => put E j (issue (a := a) plan p) = put E k q) x y ↔
      Batch s a x y advice := by
  let send : RecordAt (D.F.obj i) → RecordAt (E.F.obj j) := issue (a := a) plan
  rw [records_iff s x y send]
  constructor
  · rintro ⟨l,u,v,eq⟩
    choose bounds shows using fun h => Resolve.ready (a := a) chosen (x.child h)
    obtain ⟨b,above⟩ := (Set.finite_range bounds).bddAbove
    exact ⟨l,u,v,b,fun n le => ⟨send ∘ x.child,
      fun h => shows h n ((above ⟨h,rfl⟩).trans le),eq⟩⟩
  · rintro ⟨l,u,v,b,atB⟩
    obtain ⟨out,ready,eq⟩ := atB b le_rfl
    have same : out = send ∘ x.child :=
      funext fun r => Resolve.determines chosen (ready r)
    subst out
    exact ⟨l,u,v,eq⟩

/-- No uniqueness hypothesis. Each possible coherent choice can be
requested, and any successful batch extends to a choice valid on
every checked log for this interpretation. -/
theorem possible_iff (a : (D.F.obj i).source ⟶ (E.F.obj j).source) :
    (∃ plan : Plan (D.F.obj i).lang (E.F.obj j).lang a.val,
      s.Sends (fun p q => put E j (issue (a := a) plan p) = put E k q) x y) ↔
      ∃ advice, Batch s a x y advice := by
  constructor
  · rintro ⟨plan,ok⟩
    exact ⟨_,(selected_iff s x y (Resolve.specified a.val plan)).mp ok⟩
  · rintro ⟨advice,h⟩
    obtain ⟨plan,chosen⟩ := Resolve.selects a.val advice a.property
    exact ⟨plan,(selected_iff s x y (a := a) chosen).mpr h⟩

/-- With local agreement, the ordinary reader recovers the full
action from any representative without a supplied proof choice. -/
theorem run_iff (leg : Represents f i j a) (ok : Pointwise f) :
    s.Sends (Choices.Carries f) (relabel x (put D i)) (relabel y (put E k)) ↔
      Batch s a x y (fun _ => none) := by
  obtain ⟨plan,chosen⟩ := Resolve.selects a.val (fun _ => none) a.property
  rw [← selected_iff s x y (a := a) chosen]
  constructor
  · intro h r
    exact ⟨(h r).1,(h r).2.1,((Choices.pointwise_iff f).mp ok _).unique
      (image leg plan (x.child (s.pat r))) (h r).2.2⟩
  · intro h r
    have one := image leg plan (x.child (s.pat r))
    have same : put E j (issue (a := a) plan (x.child (s.pat r))) =
        put E k (y.child (s.left r)) := (h r).2.2
    rw [same] at one
    exact ⟨(h r).1,(h r).2.1,one⟩

#print axioms possible_iff
#print axioms run_iff

end Matches

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Graft
