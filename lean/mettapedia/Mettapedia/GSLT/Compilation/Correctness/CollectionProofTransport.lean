module

public import Mettapedia.GSLT.Compilation.Correctness.FamilyMapReplayInd
public import Mettapedia.GSLT.Compilation.Correctness.CollectionMatchDescent

/-!
# Collection matches with dependent declaration proofs

A contribution pairs a pattern member with a subject member at both
ends of an interpretation. Its source may contribute zero times (a
unit), once, or several times. Distinct contributions can meet at a
single slot in the receiver. In that case the proof reader must accept
one and the same record there.

The match retains the two addresses separately from the ordered
declaration visits of the child proof. A change of shape supplies the
addresses. A map of declaration families interprets the proofs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CollectionSelections.Descent

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open AuthoredCompilation.Family (Stage)
open AuthoredCompilation.Family.MapReplay.Checked
open AuthoredCompilation.Family.MapReplay.Checked (compare)
open AuthoredCompilation.Family.Conversion (Language supported)
open Mettapedia.CategoryTheory.LaxRelFunctor.Presentation (Act)
open Mettapedia.CategoryTheory.IndDiagram (Represents)

variable {I J K L M N A B C : Type}

/-- The address projections cover all receiving slots. No such
restriction is made on the old slots. -/
structure Alignment (I J K L : Type) where
  Use : Type
  pat : Use → I
  subj : Use → J
  left : Use → K
  right : Use → L
  patterns : Function.Surjective left
  subjects : Function.Surjective right

namespace Alignment

variable (s : Alignment I J K L) (t : Alignment K L M N)
  {a : Matching I J A} {b : Matching K L B} {c : Matching M N C}

def Sends (R : A → B → Prop) (a : Matching I J A) (b : Matching K L B) :=
  ∀ x, a.position (s.pat x) = s.subj x ∧ b.position (s.left x) = s.right x ∧
    R (a.child (s.pat x)) (b.child (s.left x))

/-- The receiving permutation must exist, and all proofs sharing a
receiving slot must agree at the specified observation. -/
def Fits (see : A → C) (a : Matching I J A) :=
  (∀ x, a.position (s.pat x) = s.subj x) ∧
  (∀ x y, s.left x = s.left y ↔ s.right x = s.right y) ∧
  (∀ x y, s.left x = s.left y → see (a.child (s.pat x)) = see (a.child (s.pat y)))

theorem exists_iff {R : A → B → Prop} (send : A → B) (see : B → C)
    (law : ∀ x y, R x y ↔ see (send x) = see y) :
    (∃ b, s.Sends R a b) ↔ s.Fits (see ∘ send) a := by
  constructor
  · rintro ⟨b,h⟩
    refine ⟨fun x => (h x).1,fun x y => ?_,fun x y e => ?_⟩
    · rw [← (h x).2.1,← (h y).2.1,b.position.injective.eq_iff]
    · exact ((law ..).mp (h x).2.2).trans
        ((congrArg (see ∘ b.child) e).trans ((law ..).mp (h y).2.2).symm)
  · rintro ⟨source,perm,agree⟩
    let contributions : Matching s.Use s.Use C :=
      ⟨Equiv.refl _,fun x => see (send (a.child (s.pat x)))⟩
    have ok : contributions.Compatible s.left s.right := ⟨perm,agree⟩
    obtain ⟨dest,keeps,_⟩ := (Matching.descent_iff s.patterns s.subjects).mpr ok
    obtain ⟨rep,atSlot⟩ := Function.surjective_iff_hasRightInverse.mp s.patterns
    refine ⟨⟨dest.position,fun i => send (a.child (s.pat (rep i)))⟩,
      fun x => ⟨source x,(keeps x).1,(law ..).mpr ?_⟩⟩
    exact agree x (rep (s.left x)) (atSlot _).symm

/-- Composition counts every route of a surviving contribution. -/
def comp : Alignment I J M N where
  Use := {z : s.Use × t.Use // s.left z.1 = t.pat z.2}
  pat z := s.pat z.val.1
  subj z := s.subj z.val.1
  left z := t.left z.val.2
  right z := t.right z.val.2
  patterns i := by
    obtain ⟨y,rfl⟩ := t.patterns i
    obtain ⟨x,h⟩ := s.patterns (t.pat y)
    exact ⟨⟨(x,y),h⟩,rfl⟩
  subjects i := by
    obtain ⟨y,rfl⟩ := t.subjects i
    obtain ⟨x,h⟩ := s.patterns (t.pat y)
    exact ⟨⟨(x,y),h⟩,rfl⟩

def Joins := ∀ x y, s.left x = t.pat y → s.right x = t.subj y

variable {s t} {R : A → B → Prop} {S : B → C → Prop} {T : A → C → Prop}

/-- Once the first match is fixed, every permissible continuation
is obtained by checking the joined addresses and the direct image. -/
theorem next (first : s.Sends R a b)
    (continue_iff : ∀ {x y}, R x y → ∀ z, S y z ↔ T x z) :
    t.Sends S b c ↔ s.Joins t ∧ (s.comp t).Sends T a c := by
  constructor
  · intro second
    constructor
    · intro x y e
      exact (first x).2.1.symm.trans ((congrArg b.position e).trans (second y).1)
    · rintro ⟨⟨x,y⟩,e⟩
      change s.left x = t.pat y at e
      refine ⟨(first x).1,(second y).2.1,(continue_iff (first x).2.2 _).mp ?_⟩
      rw [e]
      exact (second y).2.2
  · rintro ⟨links,direct⟩ y
    obtain ⟨x,e⟩ := s.patterns (t.pat y)
    have h := direct ⟨(x,y),e⟩
    refine ⟨(congrArg b.position e.symm).trans ((first x).2.1.trans (links x y e)),h.2.1,?_⟩
    rw [← e]
    exact (continue_iff (first x).2.2 _).mpr h.2.2

theorem through_iff (continue_iff : ∀ {x y}, R x y → ∀ z, S y z ↔ T x z) :
    (∃ b, s.Sends R a b ∧ t.Sends S b c) ↔
      (∃ b, s.Sends R a b) ∧ s.Joins t ∧ (s.comp t).Sends T a c :=
  ⟨fun ⟨b,h,k⟩ => ⟨⟨b,h⟩,(next h continue_iff).mp k⟩,
   fun ⟨⟨b,h⟩,links,direct⟩ => ⟨b,h,(next h continue_iff).mpr ⟨links,direct⟩⟩⟩

section Families

variable {X Y Z : Stage} {f : X ⟶ Y} {g : Y ⟶ Z}
    {d : Matching I J (Reading X)} {v : Matching K L (Reading Y)}
    {w : Matching M N (Reading Z)}

theorem reading_iff (safe : supported f) (x : Reading X) (y : Reading Y) :
    Related f x y ↔ (push safe x).view = y.view := by
  rw [← identity_iff,Related.next (pushed safe x),Category.comp_id]

theorem stage (safe : supported f) :
    (∃ v, s.Sends (Related f) d v) ↔ s.Fits (Reading.view ∘ push safe) d :=
  s.exists_iff _ _ (reading_iff safe)

/-- Even when one leg drops a slot, its origin must have had a valid
proof in the middle language. -/
theorem stage_factor (safe : supported f) :
    (∃ v, s.Sends (Related f) d v ∧ t.Sends (Related g) v w) ↔
      s.Fits (Reading.view ∘ push safe) d ∧ s.Joins t ∧ (s.comp t).Sends (Related (f ≫ g)) d w := by
  rw [← stage safe]
  exact through_iff (fun h _ => Related.next h)

variable [DecidableEq J] [DecidableEq L]

/-- Validate a finite table of proposed placements. All occurrences
referring to the same target slot read the same receipt. -/
def check (names : List String) (s : Alignment I J K L) (us : List s.Use)
    (f : X ⟶ Y) (d : Matching I J (Reading X)) (v : Matching K L (Reading Y)) :=
  us.all fun x =>
    decide (d.position (s.pat x) = s.subj x ∧ v.position (s.left x) = s.right x) &&
    compare names f (d.child (s.pat x)) (v.child (s.left x))

theorem check_iff {names : List String} {us : List s.Use}
    (listing : ∀ i, i ∈ us)
    (left : ∀ i, Supported names (d.child i).ask.free)
    (right : ∀ i, Supported names (v.child i).ask.free) :
    check names s us f d v = true ↔ s.Sends (Related f) d v := by
  unfold check
  simp only [List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    compare_iff (left _) (right _),and_assoc]
  exact ⟨fun h i => h i (listing i),fun h i _ => h i⟩

#print axioms stage_factor
#print axioms check_iff

end Families

section Limits

variable {X Y Z : IndDiagram Language} {f : X.value ⟶ Y.value} {g : Y.value ⟶ Z.value}
    {d : Matching I J (routes X).Evidence} {w : Matching M N (routes Z).Evidence}

def visible (Y : IndDiagram Language) (y : (routes Y).Evidence) : Class (routes Y) :=
  Quotient.mk _ y

theorem limit :
    (∃ v, s.Sends (images f) d v) ↔ s.Fits (carry f ∘ visible X) d := by
  have law (x : (routes X).Evidence) (y : (routes Y).Evidence) :
      images f x y ↔ visible Y (total f x).choose = visible Y y :=
    fibre _ _ (total f x).choose_spec y
  exact s.exists_iff _ _ law

/-- All morphisms are ind-morphisms of equation-preserving family
maps. No stage indices or choices of formation representatives occur
in the condition. -/
theorem limit_factor :
    (∃ v, s.Sends (images f) d v ∧ t.Sends (images g) v w) ↔
      s.Fits (carry f ∘ visible X) d ∧ s.Joins t ∧ (s.comp t).Sends (images (f ≫ g)) d w := by
  rw [← limit]
  apply through_iff
  intro x y h z
  rw [← carry_iff,← carry_iff,carry_comp,Function.comp_apply,(carry_iff ..).mpr h]

#print axioms limit_factor

end Limits

theorem finite_of_listing {U : Type} {us : List U} (covers : ∀ i, i ∈ us) : Finite U :=
  List.finite_toSet us |>.of_surjective (fun x => x.val) (fun x => ⟨⟨x,covers x⟩,rfl⟩)

theorem replay_together {X Y : Stage} {f : X ⟶ Y} {d : Matching I J (Reading X)}
    {v : Matching K L (Reading Y)} [Finite s.Use] (h : s.Sends (Related f) d v) :
    ∃ k, ∀ n ≥ k, s.Sends (fun x y => Returns f x y n) d v := by
  choose bound ready using fun x => (returns_iff ..).mp (h x).2.2
  obtain ⟨k,le⟩ := (Set.finite_range bound).bddAbove
  exact ⟨k,fun r hkr x => ⟨(h x).1,(h x).2.1,ready x r ((le ⟨x,rfl⟩).trans hkr)⟩⟩

section Common

open Mettapedia.CategoryTheory.LaxRelFunctor (represents_transition)
open Control.FilteredEvaluationSearch (Probe Cofinal)
open Control.ListedStageRoutes (StageArrow routeProbes_cofinal_of_generates)
open OpenTypingSearch (Test)
open AuthoredCompilation.Family.MapReplay.Checked (relation)
variable {X Y : IndDiagram Stage} (P : Routes X) (Q : Routes Y)
    {f : X.value ⟶ Y.value} {i : X.I} {j k : Y.I}
    {a : X.F.obj i ⟶ Y.F.obj j}
    (d : Matching I J (Reading (X.F.obj i))) (v : Matching K L (Reading (Y.F.obj k)))

def relabel {A B : Type} (a : Matching I J A) (f : A → B) : Matching I J B :=
  ⟨a.position, f ∘ a.child⟩

/-- All obligations are checked on one pair of routes. Neither the
originating stage nor any of its selected proofs needs to change. -/
theorem common (leg : Represents f i j a) [Finite s.Use] :
    s.Sends (Act P Q f) (relabel d (P.ι i)) (relabel v (Q.ι k)) ↔
      ∃ (l : Y.I) (p : j ⟶ l) (q : k ⟶ l),
        s.Sends (Related (a ≫ Y.F.map p)) d (relabel v (Q.step q)) := by
  constructor
  · intro h
    have obligations (x : s.Use) := (P.act_iff Q (cocartesian P) leg
      (d.child (s.pat x)) (Q.ι k (v.child (s.left x)))).mp (h x).2.2
    unfold Mettapedia.CategoryTheory.LaxRelFunctor.Presentation.Along at obligations
    choose stages legs records ok same using obligations
    obtain ⟨m,through,extend,eq⟩ := IsFiltered.wideSpan legs
    let l := IsFiltered.max m k
    let u : m ⟶ l := IsFiltered.leftToMax m k
    let w : k ⟶ l := IsFiltered.rightToMax m k
    let first (x : s.Use) := Q.step (extend x ≫ u) (records x)
    let other (x : s.Use) := Q.step w (v.child (s.left x))
    obtain ⟨n,e,detect⟩ := IndDiagram.detects_at (E := s.Use)
      (fun _ => Q.functor) l first other
    refine ⟨n,through ≫ u ≫ e,w ≫ e,fun x => ⟨(h x).1,(h x).2.1,?_⟩⟩
    have equal : Q.ι l (first x) = Q.ι l (other x) := by
      unfold first other
      erw [Q.ι_step,Q.ι_step]
      exact same x
    have meet : Q.step e (first x) = Q.step e (other x) := by
      have r := (detect x n (𝟙 n)).mp equal
      rw [Category.comp_id] at r
      exact r
    change Related _ _ (Q.step (w ≫ e) (v.child (s.left x)))
    erw [Q.step_comp w e,← meet]
    have sent := relation.rel_comp _ _ (ok x) (Q.rel_step ((extend x ≫ u) ≫ e) (records x))
    rw [← eq x,Category.assoc,Y.F.map_comp,← Category.assoc]
    simp only [Category.assoc,Functor.map_comp,first,Q.step_comp] at sent ⊢
    exact sent
  · rintro ⟨l,p,q,h⟩ x
    exact ⟨(h x).1,(h x).2.1,i,l,_,d.child (s.pat x),_,represents_transition leg p,
      rfl,Q.ι_step q (v.child (s.left x)),(h x).2.2⟩

#print axioms common

/-- The receiving record at a shared slot occurs in every required
replay and firing table, at the same level. -/
theorem runs (leg : Represents f i j a) [Finite s.Use] :
    s.Sends (Act P Q f) (relabel d (P.ι i)) (relabel v (Q.ι k)) ↔
      ∃ (l : Y.I) (p : j ⟶ l) (q : k ⟶ l) (n : ℕ), ∀ r ≥ n,
        s.Sends (fun e e' => Returns (a ≫ Y.F.map p) e e' r) d (relabel v (Q.step q)) := by
  rw [common P Q d v leg]
  constructor
  · rintro ⟨l,p,q,h⟩
    exact ⟨l,p,q,replay_together h⟩
  · rintro ⟨l,p,q,n,h⟩
    exact ⟨l,p,q,fun x => ⟨(h n le_rfl x).1,(h n le_rfl x).2.1,
      (returns_iff ..).mpr ⟨n,fun r le => (h r le x).2.2⟩⟩⟩

#print axioms runs

variable [DecidableEq J] [DecidableEq L] (s : Alignment I J K L)
    (us : List s.Use) (listing : ∀ i, i ∈ us) (names : List String)
    (left : ∀ i, Supported names (d.child i).ask.free)
    (right : ∀ i, Supported names (v.child i).ask.free)

def probe (a : X.F.obj i ⟶ Y.F.obj j) (p : Probe j k) :
    Test (s.Sends (Related (a ≫ Y.F.map p.first)) d (relabel v (Q.step p.second))) := by
  have scope (x : K) :
      Supported names ((relabel v (Q.step p.second)).child x).ask.free := by
    have rel : Related (Y.F.map p.second) (v.child x) ((relabel v (Q.step p.second)).child x) :=
      Q.rel_step p.second _
    rw [rel.1]
    exact (right x).map _
  have ok := check_iff (s := s) (f := a ≫ Y.F.map p.first)
    (v := relabel v (Q.step p.second)) listing left scope
  exact ⟨fun _ => check names s us (a ≫ Y.F.map p.first) d (relabel v (Q.step p.second)),
    fun _ h => ok.mp h,fun h => ⟨0,fun _ _ => ok.mpr h⟩⟩

/-- A single diagonal visits routes for the whole match. No equality
decision on colimit elements or complete table of derivations is used. -/
def search (leg : Represents f i j a) {ps : ℕ → Option (Probe j k)} (covers : Cofinal ps) :
    Test (s.Sends (Act P Q f) (relabel d (P.ι i)) (relabel v (Q.ι k))) := by
  have : Finite s.Use := finite_of_listing listing
  apply (FairExecution.visit ps (probe Q d v s us listing names left right a)).via
  rw [common P Q d v leg]
  constructor
  · rintro ⟨n,p,_,h⟩
    exact ⟨p.stage,p.first,p.second,h⟩
  · rintro ⟨l,u,w,h⟩
    obtain ⟨n,p,listed,g,hu,hw⟩ := covers ⟨l,u,w⟩
    refine ⟨n,p,listed,fun x => ⟨(h x).1,(h x).2.1,?_⟩⟩
    change u ≫ g = p.first at hu
    change w ≫ g = p.second at hw
    change Related _ _ (Q.step p.second (v.child (s.left x)))
    rw [← hu,← hw,Y.F.map_comp,← Category.assoc]
    erw [Q.step_comp w g]
    exact relation.rel_comp _ _ (h x).2.2 (Q.rel_step g _)

def generated (leg : Represents f i j a) [DecidableEq Y.I]
    {arrows : ℕ → Option (StageArrow Y.I)}
    (generates : ∀ {i j : Y.I} (f : i ⟶ j),
      (Control.ListedStageRoutes.listed arrows).multiplicativeClosure f) :=
  search P Q d v s us listing names left right leg (routeProbes_cofinal_of_generates generates j k)

#print axioms generated

end Common

section Generate

open AuthoredCompilation.Family (question)
open AuthoredCompilation.Family.MapReplay.Checked (read)
open AuthoredCompilation.Family.MapReplay (run sound)

variable {X Y : Stage} {f : X ⟶ Y} {n m : ℕ}

/-- A finite product in slot order. No decidable equality on the
dependent judgments of the replies is needed. -/
def product : {k : ℕ} → (Fin k → List A) → List (Fin k → A)
  | 0, _ => [Fin.elim0]
  | k+1, values =>
    (values 0).flatMap fun head =>
      (product (k := k) (fun i => values i.succ)).map fun tail =>
        Fin.cons (α := fun _ => A) head tail

theorem product_iff {k : ℕ} {a : Fin k → A} {values : Fin k → List A} :
    a ∈ product values ↔ ∀ i, a i ∈ values i := by
  induction k with
  | zero =>
    exact ⟨fun _ i => i.elim0,fun _ => List.mem_singleton.mpr (funext fun i => i.elim0)⟩
  | succ k ih =>
    rw [product,List.mem_flatMap]
    constructor
    · rintro ⟨x,hx,h⟩
      obtain ⟨xs,hs,rfl⟩ := List.mem_map.mp h
      intro i
      cases i using Fin.cases with
      | zero => exact hx
      | succ i => exact ih.mp hs i
    · intro h
      refine ⟨a 0,h 0,List.mem_map.mpr ⟨fun i => a i.succ,ih.mpr (fun i => h i.succ),?_⟩⟩
      funext i
      cases i using Fin.cases <;> rfl

/-- Select one source of a slot from an enumeration of contributions. -/
def pick {U V : Type} [DecidableEq V] (g : U → V) (onto : Function.Surjective g)
    (us : List U) (covers : ∀ i, i ∈ us) (v : V) : {u // g u = v} := by
  let found := us.find? (fun u => decide (g u = v))
  have ok : found.isSome := by
    obtain ⟨i,rfl⟩ := onto v
    exact List.find?_isSome.mpr ⟨i,covers i,decide_eq_true rfl⟩
  have eq : us.find? (fun u => decide (g u = v)) = some (found.get ok) := Option.some_get ok |>.symm
  have selected := List.find?_some eq
  exact ⟨found.get ok,of_decide_eq_true selected⟩

variable (s : Alignment I J (Fin n) (Fin m)) (us : List s.Use) (covers : ∀ x, x ∈ us)

/-- Compute a proposed permutation in both directions. The subsequent
test must still compare the other sources at each slot. -/
def permutation (dst : Fin n → Fin m) (src : Fin m → Fin n) : Option (Fin n ≃ Fin m) :=
  if valid : (∀ i, src (dst i) = i) ∧ (∀ j, dst (src j) = j) then
    some ⟨dst,src,valid.1,valid.2⟩
  else none

def arrange : Option (Fin n ≃ Fin m) :=
  permutation (fun i => s.right (pick s.left s.patterns us covers i).val)
    (fun j => s.left (pick s.right s.subjects us covers j).val)

theorem arrange_of_positions {p : Fin n ≃ Fin m} (legal : ∀ x, p (s.left x) = s.right x) :
    arrange s us covers = some p := by
  have toRight : (fun i => s.right (pick s.left s.patterns us covers i).val) = p := by
    funext i
    exact (legal _).symm.trans (congrArg p (pick s.left s.patterns us covers i).property)
  have toLeft : (fun j => s.left (pick s.right s.subjects us covers j).val) = p.symm := by
    funext j
    apply p.injective
    rw [p.apply_symm_apply]
    exact (legal _).trans (pick s.right s.subjects us covers j).property
  unfold arrange
  rw [toRight,toLeft,permutation]
  split
  · exact congrArg some (Equiv.ext (fun _ => rfl))
  · exact False.elim (by apply ‹¬ _›; exact ⟨p.symm_apply_apply,p.apply_symm_apply⟩)

def candidates (f : X ⟶ Y) (d : Reading X) (r : ℕ) :=
  let a := f.syntaxMap
  (run a d.ask d.input d.record r).filterMap fun u =>
    read Y (question a.symbols d.ask) (a.term d.input) u r

theorem candidate {d : Reading X} {v : Reading Y} {r : ℕ} :
    v ∈ candidates f d r → Related f d v := by
  intro seen
  obtain ⟨u,yes,h⟩ := List.mem_filterMap.mp seen
  unfold AuthoredCompilation.Family.MapReplay.Checked.read at h
  split at h
  · split at h
    · contradiction
    · cases h
      exact ⟨rfl,rfl,sound yes⟩
  · contradiction

theorem candidates_complete {d : Reading X} {v : Reading Y} {r : ℕ} (h : Returns f d v r) :
    v ∈ candidates f d r := by
  refine List.mem_filterMap.mpr ⟨_,h.2.2.1,?_⟩
  rw [← h.1,← h.2.1,read_at]
  exact h.2.2.2.2.1

variable [DecidableEq J] {s : Alignment I J (Fin n) (Fin m)} {us : List s.Use}
    {d : Matching I J (Reading X)} {v : Matching (Fin n) (Fin m) (Reading Y)}
    {names : List String}

/-- Enumerate one list of readings per receiving slot and compare
every contribution to the chosen reply. This avoids forming a product
across copies which have already been identified. -/
def emit (names : List String) (s : Alignment I J (Fin n) (Fin m))
    (us : List s.Use) (covers : ∀ i, i ∈ us) (f : X ⟶ Y)
    (d : Matching I J (Reading X)) (r : ℕ) : List (Matching (Fin n) (Fin m) (Reading Y)) :=
  match arrange s us covers with
  | none => []
  | some p =>
    let atSlot := fun i =>
      candidates f (d.child (s.pat (pick s.left s.patterns us covers i).val)) r
    ((product atSlot).map fun replies => ⟨p,replies⟩).filter (check names s us f d)

theorem emitted {r : ℕ} (covers : ∀ i, i ∈ us) (scope : ∀ i, Supported names (d.child i).ask.free)
    (seen : v ∈ emit names s us covers f d r) : s.Sends (Related f) d v := by
  unfold emit at seen
  split at seen
  · contradiction
  · obtain ⟨proposed,checked⟩ := List.mem_filter.mp seen
    obtain ⟨replies,each,rfl⟩ := List.mem_map.mp proposed
    refine (check_iff covers scope ?_).mp checked
    intro i
    have moved := candidate (product_iff.mp each i)
    change Supported names (replies i).ask.free
    rw [moved.1]
    exact (scope _).map _

theorem emit_all {r : ℕ} (names : List String) (covers : ∀ i, i ∈ us)
    (scope : ∀ i, Supported names (d.child i).ask.free)
    (hit : s.Sends (fun x y => Returns f x y r) d v) :
    v ∈ emit names s us covers f d r := by
  have sent : s.Sends (Related f) d v := by
    intro x
    exact ⟨(hit x).1,(hit x).2.1,candidate (candidates_complete (hit x).2.2)⟩
  have range (i : Fin n) : Supported names (v.child i).ask.free := by
    obtain ⟨x,rfl⟩ := s.patterns i
    rw [(sent x).2.2.1]
    exact (scope _).map _
  unfold emit
  rw [arrange_of_positions s us covers (p := v.position) (fun x => (hit x).2.1)]
  refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨v.child,product_iff.mpr ?_,rfl⟩,
    (check_iff covers scope range).mpr sent⟩
  intro i
  have h := (hit (pick s.left s.patterns us covers i).val).2.2
  rw [(pick s.left s.patterns us covers i).property] at h
  exact candidates_complete h

theorem emit_iff (covers : ∀ i, i ∈ us) (scope : ∀ i, Supported names (d.child i).ask.free) :
    s.Sends (Related f) d v ↔ ∃ k, ∀ n ≥ k, v ∈ emit names s us covers f d n := by
  constructor
  · intro h
    have : Finite s.Use := finite_of_listing covers
    obtain ⟨k,ready⟩ := replay_together h
    exact ⟨k,fun r hkr => emit_all names covers scope (ready r hkr)⟩
  · rintro ⟨k,h⟩
    exact emitted covers scope (h k le_rfl)

#print axioms emit_iff

end Generate

namespace Stream

open AuthoredCompilation.Family.MapReplay.Checked.Enumeration (Index visit through)
open AuthoredCompilation.Family.Conversion (Record)
open AuthoredCompilation.Family (question)
open Control.ResumableSearch (Cursor Schedule batchOf)

variable [DecidableEq J] {n m : ℕ} {X Y : IndDiagram Stage} {i : X.I} {j : Y.I}

def table {Z : Stage} (v : Matching (Fin n) (Fin m) (Reading Z)) :=
  fun i => (v.position i,(v.child i).record)

abbrev Output (Y : IndDiagram Stage) (n m : ℕ) {j : Y.I} (list : ℕ → List (EffectivePaths.Visit j)) :=
  Σ p : Index list, Fin n → Fin m × Record (Y.F.obj (visit list p).stage)

variable (s : Alignment I J (Fin n) (Fin m)) (us : List s.Use) (covers : ∀ i, i ∈ us)
  (d : Matching I J (Reading (X.F.obj i))) (names : List String)
  (scope : ∀ i, Supported names (d.child i).ask.free)
  (a : X.F.obj i ⟶ Y.F.obj j) (list : ℕ → List (EffectivePaths.Visit j))

def Valid (o : Output Y n m list) :=
  ∃ v, s.Sends (Related (through a list o.1)) d v ∧ table v = o.2

def offer (rank work : ℕ) : List (Output Y n m list) :=
  (List.finRange (list rank).length).flatMap fun pos =>
    let p : Index list := ⟨rank,pos⟩
    (emit names s us covers (through a list p) d work).map fun v => ⟨p,table v⟩

def menu : Control.ResumableSearch.Presentation ℕ (Output Y n m list) (Valid s d a list) where
  offer := offer s us covers d names a list
  sound := by
    intro rank level o h
    obtain ⟨t,_,here⟩ := List.mem_flatMap.mp h
    obtain ⟨v,hit,rfl⟩ := List.mem_map.mp here
    exact ⟨v,emitted covers scope hit,rfl⟩
  complete := by
    rintro ⟨p,tab⟩ h
    change ∃ v, s.Sends (Related (through a list p)) d v ∧ table v = tab at h
    obtain ⟨v,admitted,rfl⟩ := h
    obtain ⟨r,h⟩ := (emit_iff covers scope).mp admitted
    exact ⟨p.1,r,List.mem_flatMap.mpr ⟨p.2,List.mem_finRange _,
      List.mem_map.mpr ⟨v,h _ le_rfl,rfl⟩⟩⟩

abbrev State := Cursor (batchOf (menu s us covers d names scope a list) (Schedule.diagonal some))

def start : State s us covers d names scope a list := Cursor.start

theorem eventual (c : State s us covers d names scope a list) (o : Output Y n m list) :
    (∃ k, o ∈ (c.resume k).published) ↔ Valid s d a list o :=
  ⟨fun ⟨_,h⟩ => (menu s us covers d names scope a list).published_valid _ _ h,fun yes =>
    (menu s us covers d names scope a list).eventually
      (Schedule.diagonal_covers (fun k => ⟨k,rfl⟩)) c yes⟩

#print axioms eventual

omit [DecidableEq J] in
/-- The receiving permutation and raw records together determine a whole admitted
reply. Distinct reading offers cannot collide in the cursor. -/
theorem faithful {Z : Stage} {f : X.F.obj i ⟶ Z}
    {v w : Matching (Fin n) (Fin m) (Reading Z)}
    (sent : s.Sends (Related f) d v)
    (queries : ∀ x, (w.child (s.left x)).ask = question f.syntaxMap.symbols (d.child (s.pat x)).ask ∧
      (w.child (s.left x)).input = f.syntaxMap.term (d.child (s.pat x)).input)
    (same : table v = table w) : v = w := by
  apply Matching.ext
  · exact Equiv.ext fun u => congrArg Prod.fst (congrFun same u)
  · funext u
    obtain ⟨x,rfl⟩ := s.patterns u
    have h := (sent x).2.2
    have r : (v.child (s.left x)).record = (w.child (s.left x)).record :=
      congrArg Prod.snd (congrFun same (s.left x))
    refine Reading.ext (h.1.trans (queries x).1.symm) (h.2.1.trans (queries x).2.symm) r ?_
    exact Z.family.decoded.mp ((v.child _).read.trans
      ((congrArg ResolvedSteps.Record.data r).trans (w.child _).read.symm))

variable (P : Routes X) (Q : Routes Y)
  {f : X.value ⟶ Y.value} {a : X.F.obj i ⟶ Y.F.obj j}

def Displays (o : Output Y n m list) (w : Matching (Fin n) (Fin m) Q.Evidence) :=
  let map := (through a list o.1).syntaxMap
  ∃ v : Matching (Fin n) (Fin m) (Reading (Y.F.obj (visit list o.1).stage)),
    (∀ x, (v.child (s.left x)).ask = question map.symbols (d.child (s.pat x)).ask ∧
      (v.child (s.left x)).input = map.term (d.child (s.pat x)).input) ∧
    table v = o.2 ∧ relabel v (Q.ι (visit list o.1).stage) = w

theorem finite_stage (w : Matching (Fin n) (Fin m) Q.Evidence) :
    ∃ (l : Y.I) (v : Matching (Fin n) (Fin m) (Reading (Y.F.obj l))),
      relabel v (Q.ι l) = w := by
  obtain ⟨l,t,_,same⟩ := Q.finite_classes _ (Set.finite_range w.child)
  have pick (i : Fin n) : ∃ z, Q.ι l z = w.child i := by
    have here : w.child i ∈ Q.ι l '' t := same.symm ▸ Set.mem_range_self i
    obtain ⟨z,_,e⟩ := here
    exact ⟨z,e⟩
  choose z hz using pick
  exact ⟨l,⟨w.position,z⟩,Matching.ext rfl (funext hz)⟩

/-- Dovetailing whole matches computes their action on the actual
ind-category. The source leg and the cursor's current pause point
are arbitrary. -/
theorem images_iff (leg : Represents f i j a) (complete : EffectivePaths.Covers list)
    (c : State s us covers d names scope a list) (w : Matching (Fin n) (Fin m) Q.Evidence) :
    s.Sends (Act P Q f) (relabel d (P.ι i)) w ↔
      ∃ k, ∃ o ∈ (c.resume k).published, Displays s d list Q (a := a) o w := by
  constructor
  · intro h
    obtain ⟨l,v,rfl⟩ := finite_stage Q w
    have : Finite s.Use := finite_of_listing covers
    obtain ⟨e,u,b,sent⟩ := (common P Q d v leg).mp h
    obtain ⟨r,z,mem,t,eq⟩ := complete e u
    obtain ⟨pos,atZ⟩ := List.mem_iff_get.mp mem
    let p : Index list := ⟨r,pos⟩
    have reach : ∃ t : e ⟶ (visit list p).stage, u ≫ t = (visit list p).route := by
      change ∃ t : e ⟶ ((list r).get pos).stage, u ≫ t = ((list r).get pos).route
      rw [atZ]
      exact ⟨t,eq⟩
    obtain ⟨r',along⟩ := reach
    let y := relabel v (Q.step (b ≫ r'))
    have delivered : s.Sends (Related (through a list p)) d y := by
      intro x
      refine ⟨(sent x).1,(sent x).2.1,?_⟩
      change Related _ _ (Q.step (b ≫ r') (v.child (s.left x)))
      rw [through,← along,Y.F.map_comp,← Category.assoc]
      erw [Q.step_comp b r']
      exact relation.rel_comp _ _ (sent x).2.2 (Q.rel_step r' _)
    let o : Output Y n m list := ⟨p,table y⟩
    obtain ⟨k,seen⟩ := (eventual s us covers d names scope a list c o).mpr ⟨y,delivered,rfl⟩
    refine ⟨k,o,seen,y,fun x => ⟨(delivered x).2.2.1,(delivered x).2.2.2.1⟩,rfl,
      Matching.ext rfl (funext fun l => ?_)⟩
    exact Q.ι_step (b ≫ r') (v.child l)
  · rintro ⟨k,o,found,w,queries,eq,rfl⟩
    obtain ⟨v,sent,tableEq⟩ := (eventual s us covers d names scope a list c o).mp ⟨k,found⟩
    have same := faithful s d sent queries (tableEq.trans eq.symm)
    subst w
    intro x
    exact ⟨(sent x).1,(sent x).2.1,i,_,_,_,_,Mettapedia.CategoryTheory.LaxRelFunctor.represents_transition
      leg (visit list o.1).route,rfl,rfl,(sent x).2.2⟩

open Control.ListedStageRoutes (StageArrow routeProbes_cofinal_of_generates)
open AuthoredCompilation.Family.MapReplay.Checked.Enumeration (visits)

theorem generated_iff [DecidableEq Y.I] (arrows : ℕ → Option (StageArrow Y.I))
    (leg : Represents f i j a)
    (generates : ∀ {i j : Y.I} (u : i ⟶ j),
      (Control.ListedStageRoutes.listed arrows).multiplicativeClosure u)
    (c : State s us covers d names scope a (visits arrows j)) (w : Matching (Fin n) (Fin m) Q.Evidence) :
    s.Sends (Act P Q f) (relabel d (P.ι i)) w ↔
      ∃ k, ∃ o ∈ (c.resume k).published, Displays s d (visits arrows j) Q (a := a) o w :=
  images_iff s us covers d names scope (visits arrows j) P Q leg
    (EffectivePaths.covers_of_common (EffectivePaths.common_of_cofinal
      (routeProbes_cofinal_of_generates generates j j))) c w

#print axioms faithful
#print axioms images_iff
#print axioms generated_iff

open Mettapedia.CategoryTheory.LaxRelFunctor (represents_transition)

/-- A positive test of whether any intermediate reading exists.
Only the receipt itself needs to be found. -/
theorem nonempty_iff (leg : Represents f i j a) (complete : EffectivePaths.Covers list)
    (c : State s us covers d names scope a list) :
    (∃ w, s.Sends (Act P Q f) (relabel d (P.ι i)) w) ↔
      ∃ k o, o ∈ (c.resume k).published := by
  constructor
  · rintro ⟨w,ok⟩
    obtain ⟨k,o,h,_⟩ := (images_iff s us covers d names scope list P Q leg complete c w).mp ok
    exact ⟨k,o,h⟩
  · rintro ⟨k,o,h⟩
    obtain ⟨v,seen,_⟩ := (eventual s us covers d names scope a list c o).mp ⟨k,h⟩
    exact ⟨relabel v (Q.ι (visit list o.1).stage),fun x => ⟨(seen x).1,(seen x).2.1,i,_,_,_,_,
      represents_transition leg (visit list o.1).route,rfl,rfl,(seen x).2.2⟩⟩

/-- Two searches suffice for a fixed pair of shape changes. The first
may stop at its first publication. The direct search retains every
final answer. No test of equality at the intermediate colimit is required. -/
theorem via_iff {Z : IndDiagram Stage} (R : Routes Z) (g : Y.value ⟶ Z.value)
    {r l : ℕ} (t : Alignment (Fin n) (Fin m) (Fin r) (Fin l))
    (all : List (s.comp t).Use) (full : ∀ i, i ∈ all)
    (leg : Represents f i j a) (complete : EffectivePaths.Covers list)
    (first : State s us covers d names scope a list)
    {k : Z.I} {b : X.F.obj i ⟶ Z.F.obj k} (direct : Represents (f ≫ g) i k b)
    {visits : ℕ → List (EffectivePaths.Visit k)} (whole : EffectivePaths.Covers visits)
    (last : State (s.comp t) all full d names scope b visits)
    (w : Matching (Fin r) (Fin l) R.Evidence) :
    (∃ v, s.Sends (Act P Q f) (relabel d (P.ι i)) v ∧ t.Sends (Act Q R g) v w) ↔
      (∃ k o, o ∈ (first.resume k).published) ∧ s.Joins t ∧
        ∃ k, ∃ o ∈ (last.resume k).published, Displays (s.comp t) d visits R (a := b) o w := by
  rw [← nonempty_iff s us covers d names scope list P Q leg complete first,
    ← images_iff (s.comp t) all full d names scope visits P R direct whole last]
  exact through_iff (fun h z => next_record P Q R h z)

#print axioms via_iff

end Stream

/-- When all live members have already been exposed by flattening,
their own permutations determine which subject rank each one needs. -/
def ranks (a : Matching I J A) (p : I → K) (q : J → L)
    (hp : Function.Surjective p) (hq : Function.Surjective q) : Alignment I J K L where
  Use := I
  pat := id
  subj := a.position
  left := p
  right := q ∘ a.position
  patterns := hp
  subjects := hq.comp a.position.surjective

theorem ranks_iff {p : I → K} {q : J → L} (hp : Function.Surjective p)
    (hq : Function.Surjective q) :
    (ranks a p q hp hq).Sends R a b ↔ a.Transfers p q (fun _ => R) b :=
  ⟨fun h x => (h x).2,fun h x => ⟨rfl,h x⟩⟩

/-- The receiving table uses exactly the child proofs selected by the
spliced permutation, including dependent fibres of size zero. -/
theorem splice_iff {P : I → Type} {Q : J → Type} {X Y : Stage}
    (parent : I ≃ J) (parts : (i : I) → Matching (P i) (Q (parent i)) (Reading X))
    {n m : ℕ} {p : Sigma P → Fin n} {q : Sigma Q → Fin m}
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    [DecidableEq (Sigma Q)] (us : List (Sigma P)) (all : ∀ i, i ∈ us)
    (names : List String) (scope : ∀ i k, Supported names ((parts i).child k).ask.free)
    (f : X ⟶ Y) (v : Matching (Fin n) (Fin m) (Reading Y)) :
    (∃ b, ∀ n ≥ b, v ∈ emit names (ranks (Matching.splice parent parts) p q hp hq)
      us all f (Matching.splice parent parts) n) ↔
    ∀ i k, v.position (p ⟨i,k⟩) = q ⟨parent i,(parts i).position k⟩ ∧
      Related f ((parts i).child k) (v.child (p ⟨i,k⟩)) := by
  refine (emit_iff (s := ranks (Matching.splice parent parts) p q hp hq) (us := us)
    (d := Matching.splice parent parts) (f := f) (v := v) (names := names)
    all (fun i => scope i.1 i.2)).symm.trans ((ranks_iff hp hq).trans ?_)
  exact ⟨fun h i k => h ⟨i,k⟩,fun h i => h i.1 i.2⟩

#print axioms splice_iff

namespace Examples

def merge : Alignment Bool Bool (Fin 1) (Fin 1) where
  Use := Bool
  pat := id
  subj := id
  left _ := 0
  right _ := 0
  patterns _ := ⟨false,Subsingleton.elim ..⟩
  subjects _ := ⟨false,Subsingleton.elim ..⟩

def erase : Alignment (Fin 1) (Fin 1) (Fin 0) (Fin 0) where
  Use := Fin 0
  pat _ := 0
  subj _ := 0
  left := id
  right := id
  patterns := Function.surjective_id
  subjects := Function.surjective_id

def duplicate : Alignment Bool Bool (Fin 2) (Fin 2) where
  Use := Fin 2
  pat _ := false
  subj _ := false
  left := id
  right := Fin.rev
  patterns := Function.surjective_id
  subjects i := ⟨i.rev,Fin.rev_rev i⟩

def two (x y : A) : Matching Bool Bool A := ⟨Equiv.refl _,fun i => if i then y else x⟩
def empty (A : Type) : Matching (Fin 0) (Fin 0) A := ⟨Equiv.refl _,Fin.elim0⟩

variable {X : Stage}

/-- The direct match after erasure has no demands. -/
theorem direct (x y : Reading X) :
    (merge.comp erase).Sends (Related (𝟙 X)) (two x y) (empty _) :=
  fun i => Fin.elim0 i.val.2

/-- The factorization sees exactly the distinctions of the real
declaration reader, including all its ordered premise evidence. -/
theorem intermediate (x y : Reading X) :
    (∃ v, merge.Sends (Related (𝟙 X)) (two x y) v ∧
      erase.Sends (Related (𝟙 X)) v (empty _)) ↔ x.view = y.view := by
  constructor
  · rintro ⟨v,h,_⟩
    exact ((identity_iff ..).mp (h false).2.2).trans ((identity_iff ..).mp (h true).2.2).symm
  · intro same
    refine ⟨⟨Equiv.refl _,fun _ => y⟩,fun i => ⟨rfl,rfl,(identity_iff ..).mpr ?_⟩,fun i => Fin.elim0 i⟩
    change ((two x y).child (i : Bool)).view = y.view
    cases i
    · exact same
    · rfl

#print axioms direct
#print axioms intermediate

end Examples

end Alignment

end Mettapedia.GSLT.Compilation.Correctness.CollectionSelections.Descent
