module

public import Mettapedia.GSLT.Control.ModalQuestions
public import Mettapedia.GSLT.Control.StrategyPresentation
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Keeping only enough of an author's questions

An author can ask for specific observations of a strategy. Some programs
that differ on other tests then agree. How many of the supplied questions
are needed to distinguish exactly the remaining classes?

With b classes already distinguishable for free and n after all tests,
k binary questions can distinguish at most b · 2^k classes. Every minimum
selection satisfies the converse bound b + k ≤ n, even for questions
with more than two answers. A question in a minimum selection must split
some class no matter in which order the selected questions are asked.

The upper bound is sharp for a family of singleton tests. Being allowed
to compose new Boolean formulas changes the problem.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Control.QuestionBasis

open Mettapedia.GSLT.Core.NonFactorization

variable {X V Q D : Type*} [DecidableEq Q] (base : X → V) (ask : Q → X → D)

/-- The target of a decision can be the whole list of available answers. -/
def recovers (pool : Finset Q) (p : X → V × (Q → Option D)) : Prop :=
  p = view base ask pool

theorem recovers_iff (pool kept : Finset Q) :
    Sufficient base ask (recovers base ask pool) kept ↔
      ∀ x y, base x = base y → (∃ q ∈ pool, ask q x ≠ ask q y) →
        ∃ q ∈ kept, ask q x ≠ ask q y := by
  constructor
  · rintro ⟨p,h,visible⟩ x y eq ⟨q,mem,diff⟩
    change p = view base ask pool at h
    subst p
    by_contra miss
    push Not at miss
    exact diff (((agree ..).mp (visible _ _ ((agree ..).mpr ⟨eq,miss⟩))).2 q mem)
  · intro detect
    refine ⟨view base ask pool,rfl,fun x y same => ?_⟩
    obtain ⟨eq,all⟩ := (agree ..).mp same
    refine (agree ..).mpr ⟨eq,fun q h => ?_⟩
    by_contra ne
    obtain ⟨j,hj,diff⟩ := detect x y eq ⟨q,h,ne⟩
    exact diff (all j hj)

theorem minimum_exists (pool : Finset Q) :
    ∃ kept, Minimum base ask (recovers base ask pool) pool kept :=
  exists_minimum _ _ _ ⟨_,rfl,fun _ _ h => h⟩

abbrev Reports (s : Finset Q) := Set.range (view base ask s)

noncomputable def classes (s : Finset Q) : ℕ := Nat.card (Reports base ask s)

variable {base ask} {s t pool kept : Finset Q}

private theorem restrict_view (sub : s ⊆ t) {x y : X}
    (h : view base ask t x = view base ask t y) : view base ask s x = view base ask s y := by
  obtain ⟨eq,all⟩ := (agree ..).mp h
  exact (agree ..).mpr ⟨eq,fun q mem => all q (sub mem)⟩

private noncomputable def project (base : X → V) (ask : Q → X → D) (s t : Finset Q)
    (r : Reports base ask t) : Reports base ask s :=
  Set.rangeFactorization (view base ask s) r.property.choose

private theorem project_read (sub : s ⊆ t) (x : X) :
    project base ask s t (Set.rangeFactorization (view base ask t) x) =
      Set.rangeFactorization (view base ask s) x := by
  apply Subtype.ext
  exact restrict_view sub (Set.mem_range_self x).choose_spec

private theorem onto (sub : s ⊆ t) :
    Function.Surjective (project base ask s t) := by
  rintro ⟨_,x,rfl⟩
  exact ⟨_,project_read sub x⟩

/-- A collision lost by projection forces a strict increase in the
number of reports. The statements concern reachable reports only. -/
private theorem more [Finite X] (sub : s ⊆ t) {x y : X}
    (same : view base ask s x = view base ask s y)
    (different : view base ask t x ≠ view base ask t y) :
    classes base ask s < classes base ask t := by
  let _ := Fintype.ofFinite (Reports base ask s)
  let _ := Fintype.ofFinite (Reports base ask t)
  rw [classes,classes,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_surjective_not_injective _ (onto sub)
  intro one
  apply different
  have eq := one (show project base ask s t (Set.rangeFactorization (view base ask t) x) =
      project base ask s t (Set.rangeFactorization (view base ask t) y) from by
    rw [project_read sub,project_read sub]
    exact Subtype.ext same)
  exact congrArg Subtype.val eq

theorem grows [Finite X] {A : Type*} {accept : (X → A) → Prop}
    (best : Minimum base ask accept pool kept) (sub : s ⊆ kept)
    {q : Q} (mem : q ∈ kept) (fresh : q ∉ s) :
    classes base ask s < classes base ask (insert q s) := by
  obtain ⟨p,h,c⟩ := best.2.1
  obtain ⟨x,y,same,diff,_⟩ := separates best mem h c
  apply more (x := x) (y := y) (Finset.subset_insert q s)
  · exact restrict_view (fun j hj => Finset.mem_erase.mpr
      ⟨fun eq : j = q => fresh (eq ▸ hj),sub hj⟩) same
  · intro eq
    exact diff (((agree ..).mp eq).2 q (Finset.mem_insert_self _ _))

theorem upper [Finite X] {A : Type*} {accept : (X → A) → Prop}
    (best : Minimum base ask accept pool kept) :
    classes base ask ∅ + kept.card ≤ classes base ask pool := by
  have count (u : Finset Q) (sub : u ⊆ kept) :
      classes base ask ∅ + u.card ≤ classes base ask u := by
    induction u using Finset.induction_on with
    | empty => simp
    | @insert q s fresh ih =>
      have small := (Finset.insert_subset_iff.mp sub).2
      have step := grows best small (Finset.insert_subset_iff.mp sub).1 fresh
      rw [Finset.card_insert_of_notMem fresh]
      exact Nat.add_assoc _ _ _ ▸ Nat.succ_le_of_lt (lt_of_le_of_lt (ih small) step)
  exact (count _ (Finset.Subset.refl _)).trans (Nat.card_le_card_of_surjective _ (onto best.1))

/-- If the supplied questions recover the whole observation, the free
view and the retained bits give an injective code for every report. -/
theorem binary [Finite X] {ask : Q → X → Bool}
    (sufficient : Sufficient base ask (recovers base ask pool) kept) :
    classes base ask pool ≤ classes base ask ∅ * 2 ^ kept.card := by
  let code (r : Reports base ask pool) : Reports base ask ∅ × (↥kept → Bool) :=
    (project base ask ∅ pool r,fun q => ask q.val r.property.choose)
  have inj : Function.Injective code := by
    intro x y h
    obtain ⟨p,valid,seen⟩ := sufficient
    change p = view base ask pool at valid
    subst p
    have same := congrArg Prod.fst h
    have a := (agree ..).mp (show view base ask ∅ x.property.choose =
        view base ask ∅ y.property.choose from congrArg Subtype.val same)
    apply Subtype.ext
    rw [← x.property.choose_spec,← y.property.choose_spec]
    exact seen _ _ ((agree ..).mpr ⟨a.1,fun q hq => congrFun (congrArg Prod.snd h) ⟨q,hq⟩⟩)
  simpa only [classes,Nat.card_prod,Nat.card_eq_fintype_card,
    Fintype.card_fun,Fintype.card_bool,Fintype.card_coe] using Nat.card_le_card_of_injective code inj

section Sparse

variable {I : Type*} [Fintype I] [DecidableEq D] (sample : I → X) (usual : Q → D)

/-- Count each distinguishable report once. With Boolean questions the
more common answer gives the smallest possible exception set. -/
def exceptions (ask : Q → X → D) (sample : I → X) (usual : Q → D) (q : Q) : Finset I :=
  Finset.univ.filter fun i => ask q (sample i) ≠ usual q

/-- All but at most one report must disagree with some default. Two
exceptions to this claim would be indistinguishable by every retained
question. This holds even when the permitted answers are not Boolean. -/
theorem exception_cover [DecidableEq I] (same : ∀ i j, base (sample i) = base (sample j))
    (different : Function.Injective (view base ask pool ∘ sample))
    (sufficient : Sufficient base ask (recovers base ask pool) kept) :
    Fintype.card I ≤ (kept.biUnion (exceptions ask sample usual)).card + 1 := by
  let covered := kept.biUnion (exceptions ask sample usual)
  have missed (i : I) (h : i ∉ covered) (q : Q) (mem : q ∈ kept) :
      ask q (sample i) = usual q := by
    by_contra diff
    exact h (Finset.mem_biUnion.mpr ⟨q,mem,Finset.mem_filter.mpr ⟨Finset.mem_univ _,diff⟩⟩)
  obtain ⟨p,h,visible⟩ := sufficient
  change p = view base ask pool at h
  subst p
  have one : (Finset.univ \ covered).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun i hi j hj => different (visible _ _ ?_)
    exact (agree ..).mpr ⟨same i j,fun q mem =>
      (missed i (Finset.mem_sdiff.mp hi).2 q mem).trans
        (missed j (Finset.mem_sdiff.mp hj).2 q mem).symm⟩
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ] at one
  change Fintype.card I ≤ covered.card + 1
  omega

theorem sparse (same : ∀ i j, base (sample i) = base (sample j))
    (different : Function.Injective (view base ask pool ∘ sample))
    (sufficient : Sufficient base ask (recovers base ask pool) kept) (bound : ℕ)
    (small : ∀ q ∈ kept, (exceptions ask sample usual q).card ≤ bound) :
    Fintype.card I ≤ kept.card * bound + 1 := by
  classical
  exact (exception_cover sample usual same different sufficient).trans
    (Nat.add_le_add_right (Finset.card_biUnion_le_card_mul _ _ bound small) 1)

end Sparse

section Splits

variable (ask : Q → X → Bool) (start : X)

/-- Normalize a column by the answer on one entry. Equal tests and their
complements have the same normalized column. -/
def splitColumn (q : Q) (x : X) := ask q x != ask q start

omit [DecidableEq Q] in
theorem same_split (q r : Q) :
    splitColumn ask start q = splitColumn ask start r ↔
      ∀ x y, (ask q x = ask q y ↔ ask r x = ask r y) := by
  have agreeAt (i : Q) (x y : X) :
      splitColumn ask start i x = splitColumn ask start i y ↔ ask i x = ask i y := by
    unfold splitColumn
    cases ask i start <;> cases ask i x <;> cases ask i y <;> decide
  constructor
  · intro eq x y
    rw [← agreeAt q,← agreeAt r,eq]
  · intro eq
    funext x
    apply Bool.eq_iff_iff.mpr
    simp [splitColumn,eq x start]

variable {ask start}

/-- A subfamily contains at least one test for every nonconstant split. -/
def Covers (ask : Q → X → Bool) (start : X) (pool choices : Finset Q) :=
  choices ⊆ pool ∧ ∀ q ∈ pool, (∃ x y, ask q x ≠ ask q y) →
    ∃ r ∈ choices, splitColumn ask start q = splitColumn ask start r

variable {choices : Finset Q}

/-- Replace a proposed subset by an equally informative one from the
reduced menu. Constant columns disappear and collisions cost no slot. -/
theorem Covers.replace (h : Covers ask start pool choices) (sub : s ⊆ pool) :
    ∃ t ⊆ choices, t.card ≤ s.card ∧
      ∀ x y, (∃ q ∈ s, ask q x ≠ ask q y) → ∃ q ∈ t, ask q x ≠ ask q y := by
  classical
  let tests := s.filter (fun q => ∃ x y, ask q x ≠ ask q y)
  have pick (q : ↥tests) : ∃ r ∈ choices, splitColumn ask start q.val = splitColumn ask start r :=
    h.2 _ (sub (Finset.mem_filter.mp q.property).1) (Finset.mem_filter.mp q.property).2
  choose rep mem eq using pick
  refine ⟨tests.attach.image rep,?_,?_,?_⟩
  · intro r hr
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hr
    exact mem q
  · exact Finset.card_image_le.trans (by rw [Finset.card_attach]; exact Finset.card_filter_le _ _)
  · rintro x y ⟨q,hq,diff⟩
    let i : ↥tests := ⟨q,Finset.mem_filter.mpr ⟨hq,x,y,diff⟩⟩
    exact ⟨rep i,Finset.mem_image_of_mem rep (Finset.mem_attach _ i),
      fun same => diff (((same_split ..).mp (eq i) x y).mpr same)⟩

theorem Covers.minimum (h : Covers ask start pool choices)
    (best : Minimum base ask (recovers base ask pool) choices kept) :
    Minimum base ask (recovers base ask pool) pool kept := by
  refine ⟨best.1.trans h.1,best.2.1,fun s sub good => ?_⟩
  obtain ⟨t,mem,le,same⟩ := h.replace sub
  exact le_trans (best.2.2 t mem ((recovers_iff ..).mpr fun x y eq diff =>
    same x y ((recovers_iff ..).mp good x y eq diff))) le

theorem Covers.enough (h : Covers ask start pool choices) :
    Sufficient base ask (recovers base ask pool) choices := by
  obtain ⟨t,sub,_,same⟩ := h.replace (Finset.Subset.refl _)
  exact monotone _ _ _ sub ((recovers_iff ..).mpr fun x y _ => same x y)

end Splits

section Singles

variable [Fintype Q]

def single (q x : Q) : Bool := decide (x = q)

/-- Tests of individual alternatives permit at most one omission. Two
omitted alternatives would have the same all-negative answers. -/
theorem singles_iff (s : Finset Q) :
    Sufficient (fun _ : Q => ()) single (recovers (fun _ : Q => ()) single Finset.univ) s ↔
      Fintype.card Q ≤ s.card + 1 := by
  have count : (Finset.univ \ s).card ≤ 1 ↔ Fintype.card Q ≤ s.card + 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]
    omega
  rw [← count,Finset.card_le_one,recovers_iff]
  constructor
  · intro detect x hx y hy
    by_contra ne
    obtain ⟨q,hq,diff⟩ := detect x y rfl ⟨x,Finset.mem_univ _,by simp [single,Ne.symm ne]⟩
    have miss {z : Q} (h : z ∈ Finset.univ \ s) : z ≠ q := by
      rintro rfl
      exact (Finset.mem_sdiff.mp h).2 hq
    exact diff (by simp [single,miss hx,miss hy])
  · rintro left x y _ ⟨q,_,diff⟩
    have ne : x ≠ y := fun eq => diff (eq ▸ rfl)
    by_cases hx : x ∈ s
    · exact ⟨x,hx,by simp [single,Ne.symm ne]⟩
    by_cases hy : y ∈ s
    · exact ⟨y,hy,by simp [single,ne]⟩
    exact (ne (left x (by simp [hx]) y (by simp [hy]))).elim

theorem singles_minimum (s : Finset Q) :
    Minimum (fun _ : Q => ()) single (recovers (fun _ : Q => ()) single Finset.univ) Finset.univ s ↔
      s.card = Fintype.card Q - 1 := by
  constructor
  · rintro ⟨_,ok,least⟩
    obtain ⟨w,sub,size⟩ := Finset.exists_subset_card_eq
      (show Fintype.card Q - 1 ≤ (Finset.univ : Finset Q).card by simp)
    have bound := least w sub ((singles_iff w).mpr (by omega))
    have cap := (singles_iff s).mp ok
    omega
  · intro size
    refine ⟨Finset.subset_univ _,(singles_iff s).mpr (by omega),fun t _ enough => ?_⟩
    have cap := (singles_iff t).mp enough
    omega

end Singles

end Mettapedia.GSLT.Control.QuestionBasis

namespace Mettapedia.GSLT.Control.LocalStrategy.Core.Records

open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (gsltOSLF)
open Mettapedia.OSLF.Framework.HennessyMilnerNativeTypes (formulaNativeType)
open QuestionBasis

variable {T M N F E X V Q : Type} {l : Language T M F E}
  {key : M → N} (p : Sharing l key) (entry : X → M)
  (test : Q → Question (T := T) (F := F)) (base : X → V)

/-- An observation of a menu reads the native predicate on the shared
body for the selected entry. Different entries can have the same body. -/
noncomputable def answer (i : Q) (x : X) : Bool := by
  classical
  exact decide ((gsltOSLF (theory p.program)).satisfies (S := ()) (.mode (key (entry x)))
    (formulaNativeType (system p.program) (translate (test i))).pred)

theorem answer_iff (i : Q) (x : X) :
    answer p entry test i x ↔ holds l (test i) (entry x) := by
  classical
  simp only [answer,decide_eq_true_eq,folded_native]

variable [DecidableEq Q]

/-- Characterize a sufficient selection on the folded presentation
by pairs of original programs, with no mention of their compiled keys. -/
theorem sufficient_iff (pool kept : Finset Q) :
    Sufficient base (answer p entry test) (recovers base (answer p entry test) pool) kept ↔
    ∀ x y, base x = base y →
      (∀ i ∈ kept, holds l (test i) (entry x) ↔ holds l (test i) (entry y)) →
      ∀ i ∈ pool, holds l (test i) (entry x) ↔ holds l (test i) (entry y) := by
  have reads (x y : X) (i : Q) :
      answer p entry test i x = answer p entry test i y ↔
      (holds l (test i) (entry x) ↔ holds l (test i) (entry y)) := by
    rw [Bool.eq_iff_iff,answer_iff,answer_iff]
  rw [recovers_iff]
  constructor
  · intro detect x y eq same i mem
    apply (reads x y i).mp
    by_contra diff
    obtain ⟨j,hj,h⟩ := detect x y eq ⟨i,mem,diff⟩
    exact h ((reads ..).mpr (same _ hj))
  · rintro replay x y eq ⟨i,mem,diff⟩
    by_contra miss
    push Not at miss
    exact diff ((reads ..).mpr (replay x y eq (fun j hj => (reads ..).mp (miss _ hj)) i mem))

theorem omit_all_iff (pool : Finset Q) :
    Sufficient base (answer p entry test) (recovers base (answer p entry test) pool) ∅ ↔
    ∀ x y, base x = base y →
      ∀ i ∈ pool, holds l (test i) (entry x) ↔ holds l (test i) (entry y) := by
  simp [sufficient_iff]

end Mettapedia.GSLT.Control.LocalStrategy.Core.Records
