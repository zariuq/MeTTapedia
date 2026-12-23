module

public import Mettapedia.GSLT.Causality.ResourceSequence
public import Mathlib.Order.WellQuasiOrder
public import Mathlib.Data.Set.Finite.Basic

/-!
# When a family of ground resource paths has a finite presentation

For the observation of possible input and output bags, with no count
of witnesses, each boundary is a principal relation. Its least input
is a complete test of coverage. The minimal boundaries form the
unique least basis, even with infinitely many available paths.
For a finite alphabet Dickson's lemma gives an exact finiteness
criterion in terms of the net effects.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Causality.ResourceInteraction.Boundary

universe u

variable {R : Type u} {a b c : Boundary R} {M N : Multiset R} {S T : Set (Boundary R)}

def Covers (p q : Boundary R) := p.Runs q.need q.leave

theorem Covers.run (h : Covers a b) (run : b.Runs M N) : a.Runs M N := by
  obtain ⟨x,i,o⟩ := h
  obtain ⟨y,rfl,rfl⟩ := run
  exact ⟨x+y,by rw [i,add_assoc],by rw [o,add_assoc]⟩

theorem covers_iff (p q : Boundary R) :
    p.Covers q ↔ ∀ X Y, q.Runs X Y → p.Runs X Y :=
  ⟨fun h _ _ => h.run,fun h => h _ _ q.self⟩

theorem Covers.trans (h : Covers a b) (g : Covers b c) : Covers a c :=
  h.run g

theorem Covers.antisymm (h : Covers a b) (g : Covers b a) : a = b :=
  Boundary.ext fun _ _ => ⟨g.run,h.run⟩

theorem Covers.lt (h : Covers a b) (ne : a ≠ b) : a.need.card < b.need.card := by
  obtain ⟨x,i,o⟩ := h
  have pos : 0 < x.card := by
    refine Multiset.card_pos.mpr ?_
    rintro rfl
    simp only [add_zero] at i o
    exact ne (by cases a; cases b; congr <;> first | exact i.symm | exact o.symm)
  rw [i,Multiset.card_add]
  omega

def possible (S : Set (Boundary R)) (M N : Multiset R) :=
  ∃ x ∈ S, Runs x M N

theorem included : (∀ X Y, possible S X Y → possible T X Y) ↔
    ∀ x ∈ S, ∃ y ∈ T, Covers y x := by
  constructor
  · intro test x hx
    exact test _ _ ⟨x,hx,x.self⟩
  · rintro test X Y ⟨x,hx,run⟩
    obtain ⟨y,hy,h⟩ := test x hx
    exact ⟨y,hy,h.run run⟩

def basis (S : Set (Boundary R)) :=
  {p ∈ S | ∀ q ∈ S, Covers q p → q = p}

theorem reduce {a : Boundary R} (ha : a ∈ S) : ∃ b ∈ basis S, Covers b a := by
  by_cases minimal : ∀ q ∈ S, Covers q a → q = a
  · exact ⟨a,⟨ha,minimal⟩,a.self⟩
  · push Not at minimal
    obtain ⟨q,hq,h,ne⟩ := minimal
    obtain ⟨b,hb,covers⟩ := reduce hq
    exact ⟨b,hb,covers.trans h⟩
termination_by a.need.card
decreasing_by exact h.lt ne

theorem sufficient (S : Set (Boundary R)) : possible (basis S) = possible S := by
  funext M N
  exact propext ⟨fun ⟨p,h,run⟩ => ⟨p,h.1,run⟩,
    included.mpr (fun _ h => reduce h) _ _⟩

/-- Not just smallest among the subfamilies of S. Even replacements
using different ground rules must include these very boundaries. -/
theorem necessary (h : possible S = possible T) : basis S ⊆ T := by
  intro p hp
  obtain ⟨q,hq,qp⟩ := (included (S := S) (T := T)).mp (by rw [h]; simp) p hp.1
  obtain ⟨r,hr,rq⟩ := (included (S := T) (T := S)).mp (by rw [h]; simp) q hq
  obtain rfl := hp.2 r hr (rq.trans qp)
  exact qp.antisymm rq ▸ hq

theorem same_iff (S T : Set (Boundary R)) :
    possible S = possible T ↔ basis S = basis T := by
  constructor
  · intro h
    exact Set.Subset.antisymm (necessary (h.trans (sufficient T).symm))
      (necessary (h.symm.trans (sufficient S).symm))
  · intro h
    rw [← sufficient S,← sufficient T,h]

def HasFiniteTable (S : Set (Boundary R)) :=
  ∃ T : Set (Boundary R), T.Finite ∧ possible S = possible T

theorem finite_iff (S : Set (Boundary R)) : HasFiniteTable S ↔ (basis S).Finite :=
  ⟨fun ⟨_,fin,h⟩ => fin.subset (necessary h),fun fin => ⟨_,fin,(sufficient S).symm⟩⟩

variable [DecidableEq R]

/-- A signed effect without an enumeration of the resources. -/
def net (p : Boundary R) (r : R) : Int :=
  p.leave.count r - (p.need.count r : Int)

theorem by_effect (p q : Boundary R) :
    Covers p q ↔ net p = net q ∧ p.need ≤ q.need := by
  constructor
  · rintro ⟨f,input,output⟩
    refine ⟨?_,by rw [input]; exact Multiset.le_add_right _ _⟩
    funext r
    simp only [net,input,output,Multiset.count_add]
    omega
  · rintro ⟨eq,h⟩
    obtain ⟨f,input⟩ := exists_add_of_le h
    refine ⟨f,input,?_⟩
    ext x
    have same := congrFun eq x
    simp only [net,input,Multiset.count_add] at same ⊢
    omega

theorem effects (S : Set (Boundary R)) : net '' basis S = net '' S := by
  refine Set.Subset.antisymm (Set.image_mono fun _ h => h.1) ?_
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨q,hq,h⟩ := reduce hp
  exact ⟨q,hq,((by_effect q p).mp h).1⟩

def requirement (p : Boundary R) (r : R) := p.need.count r

theorem finite_at [Finite R] (S : Set (Boundary R)) (e : R → Int) :
    {p ∈ basis S | net p = e}.Finite := by
  let L := {p ∈ basis S | net p = e}
  have rule {p q : Boundary R} (hp : p ∈ L) (hq : q ∈ L) (le : requirement p ≤ requirement q) :
      p = q :=
    hq.1.2 p hp.1.1 ((by_effect p q).mpr
      ⟨hp.2.trans hq.2.symm,Multiset.le_iff_count.mpr le⟩)
  have antichain : IsAntichain (· ≤ ·) (requirement '' L) := by
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ ne le
    exact ne (congrArg requirement (rule hp hq le))
  exact Set.Finite.of_finite_image (WellQuasiOrderedLE.finite_of_isAntichain antichain)
    (fun _ hp _ hq eq => rule hp hq eq.le)

theorem finite_table_iff [Finite R] (S : Set (Boundary R)) :
    HasFiniteTable S ↔ (net '' S).Finite := by
  rw [finite_iff]
  constructor
  · intro h
    rw [← effects]
    exact h.image _
  · intro h
    have big := h.biUnion (fun e _ => finite_at S e)
    refine big.subset (fun p hp => ?_)
    exact Set.mem_biUnion ⟨p,hp.1,rfl⟩ ⟨hp,rfl⟩

/-- Looking at an arbitrary token changes no count. With infinitely
many names, however, no finite list of fixed demands can replace it.
A rule that binds the token instead is not a ground rule. -/
def oneReader (n : Nat) : Boundary Nat := ⟨{n},{n}⟩

theorem infinitely_many_keys :
    (net '' Set.range oneReader).Finite ∧ ¬ HasFiniteTable (Set.range oneReader) := by
  constructor
  · apply (Set.finite_singleton (fun _ : Nat => (0:Int))).subset
    rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
    exact funext fun _ => sub_self _
  · rw [finite_iff]
    intro h
    have all : Set.range oneReader ⊆ basis (Set.range oneReader) := by
      rintro _ ⟨n,rfl⟩
      refine ⟨⟨_,rfl⟩,?_⟩
      rintro _ ⟨m,rfl⟩ cover
      have le := ((by_effect _ _).mp cover).2
      have : m ∈ ({n} : Multiset Nat) := Multiset.mem_of_le le (by simp [oneReader])
      exact congrArg oneReader (Multiset.mem_singleton.mp this)
    have inj : Function.Injective oneReader := by
      intro a b eq
      simpa [oneReader] using congrArg need eq
    exact (Set.infinite_range_of_injective inj) (h.subset all)

/-- Arbitrarily many ways to demand the same token, always
returning all the copies, do admit a single ground reading. -/
def manyReaders (n : Nat) : Boundary Nat :=
  let copies := Multiset.replicate (n+1) 0
  ⟨copies,copies⟩

theorem repeated_reader : basis (Set.range manyReaders) = {oneReader 0} := by
  have zero : manyReaders 0 = oneReader 0 := by simp [manyReaders,oneReader]
  have first : ∀ n, Covers (oneReader 0) (manyReaders n) := by
    intro n
    exact ⟨Multiset.replicate n 0,by simp [oneReader,manyReaders,Multiset.replicate_succ],
      by simp [oneReader,manyReaders,Multiset.replicate_succ]⟩
  ext p
  constructor
  · intro h
    obtain ⟨n,rfl⟩ := h.1
    exact (h.2 _ ⟨_,zero⟩ (first n)).symm
  · rintro (rfl : p = oneReader 0)
    refine ⟨⟨_,zero⟩,?_⟩
    rintro _ ⟨n,rfl⟩ h
    exact h.antisymm (first n)

def coversB (p q : Boundary R) :=
  decide (p.need ≤ q.need ∧ q.leave = p.leave + (q.need - p.need))

theorem coversB_iff (p q : Boundary R) : coversB p q ↔ Covers p q := by
  rw [coversB,decide_eq_true_eq]
  constructor
  · rintro ⟨le,out⟩
    exact ⟨_,(add_tsub_cancel_of_le le).symm,out⟩
  · rintro ⟨f,input,output⟩
    rw [input,output,add_tsub_cancel_left]
    exact ⟨Multiset.le_add_right _ _,rfl⟩

def minimal (xs : List (Boundary R)) : List (Boundary R) :=
  xs.eraseDups.filter fun x => xs.all fun y => !coversB y x || decide (y = x)

theorem minimal_iff (xs : List (Boundary R)) (p : Boundary R) :
    p ∈ minimal xs ↔ p ∈ basis {q | q ∈ xs} := by
  simp [minimal,basis,coversB_iff,or_iff_not_imp_left]

end Mettapedia.GSLT.Causality.ResourceInteraction.Boundary
