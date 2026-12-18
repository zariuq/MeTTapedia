module

public import Mettapedia.Logic.TheoryModel.Basic
public import Mathlib.Order.Preorder.Finite

/-!
# How far can commitments classify an independently specified class?

Fix a satisfaction relation before asking which systems are acceptable.
Distinguish a theory true of every acceptable system, a least acceptable
profile, and a family of incomparable minimal profiles. The class need
not be definable by conjunctions, nor even by the order of its profiles.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TheoryModel.CommitmentFrontier

variable {M L : Type*} (sat : M → L → Prop) (K : Set M)

def profile (x : M) := {l | sat x l}

def profiles := profile sat '' K

def frontier := {p | Minimal (· ∈ profiles sat K) p}

/-- The order on positive profiles is inclusion, not a count. -/
def upward :=
  ∀ ⦃x y⦄, x ∈ K → profile sat x ⊆ profile sat y → y ∈ K

theorem core :
    theoryOf sat K = ⋂₀ profiles sat K := by
  ext l
  rw [mem_theoryOf,Set.mem_sInter]
  exact ⟨fun h _ ⟨x,hx,e⟩ => e ▸ h hx,
    fun h x hx => h _ ⟨x,hx,rfl⟩⟩

theorem least_iff {x : M} (admitted : x ∈ K) :
    IsLeast (profiles sat K) (profile sat x) ↔
      profile sat x = theoryOf sat K := by
  rw [core]
  refine ⟨fun h => Set.Subset.antisymm ?_
    (Set.sInter_subset_of_mem h.1),fun eq =>
    ⟨⟨x,admitted,rfl⟩,fun p hp => eq.symm ▸ Set.sInter_subset_of_mem hp⟩⟩
  exact fun _ hx _ hp => h.2 hp hx

/-- A stronger question: does any theory in this vocabulary classify
the class exactly? The intersection is the strongest possible test. -/
theorem by_theory_iff :
    (∃ T, models sat T = K) ↔ models sat (theoryOf sat K) = K := by
  constructor
  · rintro ⟨T,rfl⟩
    exact models_theoryOf_models ..
  exact fun h => ⟨_,h⟩

theorem excluded_iff :
    models sat (theoryOf sat K) = K ↔
      ∀ x ∉ K, ∃ l ∈ theoryOf sat K, ¬ sat x l := by
  constructor
  · intro eq x hx
    by_contra! h
    exact hx (eq ▸ (show x ∈ models sat (theoryOf sat K) from fun _ mem => h _ mem))
  intro separate
  refine Set.Subset.antisymm (fun x hx => ?_) (subset_models_theoryOf ..)
  by_contra h
  obtain ⟨l,hl,no⟩ := separate x h
  exact no (hx hl)

/-- A least viable profile does not entail sufficiency in the absence
of upward closure: adding a commitment can violate an obligation. -/
theorem suffices_iff_of_least {x : M} (admitted : x ∈ K)
    (least : IsLeast (profiles sat K) (profile sat x)) :
    models sat (theoryOf sat K) = K ↔ upward sat K := by
  constructor
  · intro eq a b ha le
    rw [← eq] at ha ⊢
    exact fun _ hl => le (ha hl)
  intro stable
  refine Set.Subset.antisymm (fun b hb => stable admitted ?_) (subset_models_theoryOf ..)
  rw [(least_iff sat K admitted).mp least]
  exact hb

theorem finite_below (few : (profiles sat K).Finite) {x : M} (ok : x ∈ K) :
    ∃ p ∈ frontier sat K, p ⊆ profile sat x := by
  let below := {p ∈ profiles sat K | p ⊆ profile sat x}
  have fin : below.Finite := few.subset fun _ h => h.1
  obtain ⟨p,⟨mem,le⟩,minimal⟩ :=
    fin.exists_minimal ⟨profile sat x,⟨x,ok,rfl⟩,Set.Subset.rfl⟩
  exact ⟨p,⟨mem,fun q hq inc => minimal ⟨hq,Set.Subset.trans inc le⟩ inc⟩,le⟩

/-- Allow alternatives in the classification. This is equivalent to
upward closure as soon as the observed profiles are finite. -/
theorem finite_classification (few : (profiles sat K).Finite) :
    (∀ x, x ∈ K ↔ ∃ p ∈ frontier sat K, x ∈ models sat p) ↔ upward sat K := by
  constructor
  · intro test x y hx le
    obtain ⟨p,hp,satX⟩ := (test x).mp hx
    exact (test y).mpr ⟨p,hp,fun _ hl => le (satX hl)⟩
  intro stable x
  refine ⟨fun ok => finite_below sat K few ok,?_⟩
  rintro ⟨p,⟨⟨y,hy,rfl⟩,_⟩,hp⟩
  exact stable hy hp

/-- Every sufficient family of *realized* viable cases has to contain
the whole frontier, even for an infinite vocabulary. -/
theorem irredundant (family : Set (Set L)) (real : family ⊆ profiles sat K)
    (covers : ∀ x ∈ K, ∃ p ∈ family, x ∈ models sat p) :
    frontier sat K ⊆ family := by
  rintro p ⟨⟨x,hx,rfl⟩,minimal⟩
  obtain ⟨q,hq,h⟩ := covers x hx
  have eq : profile sat x = q := Set.Subset.antisymm (minimal (real hq) h) h
  exact eq.symm ▸ hq

/-- A descending chain need not have an attainable endpoint. -/
theorem no_tail_minimum :
    frontier (fun n k : ℕ => n ≤ k) Set.univ = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro _ ⟨⟨n,_,rfl⟩,minimal⟩
  have le := minimal (show profile (fun a b : ℕ => a ≤ b) (n+1) ∈
    profiles (fun a b : ℕ => a ≤ b) Set.univ from ⟨_,Set.mem_univ _,rfl⟩)
    (fun _ h => Nat.le_trans (Nat.le_succ n) h)
  exact Nat.not_succ_le_self n (le (show n ≤ n from le_rfl))

/-- Negations are extra vocabulary. They remove the order obstruction,
not the loss of information under indistinguishable profiles. -/
def signed (x : M) (l : L × Bool) := if l.2 then sat x l.1 else ¬ sat x l.1

theorem signed_le {x y : M} :
    profile (signed sat) x ⊆ profile (signed sat) y ↔
      profile sat x = profile sat y := by
  constructor
  · intro le
    ext l
    constructor
    · exact fun h => le (show (l,true) ∈ profile (signed sat) x from h)
    intro h
    by_contra no
    exact (show ¬sat y l from le (show (l,false) ∈ profile (signed sat) x from no)) h
  · rintro eq ⟨l,b⟩ h
    have same : sat x l ↔ sat y l := Set.ext_iff.mp eq l
    cases b
    · exact fun hy => h (same.mpr hy)
    exact same.mp h

theorem signed_iff :
    upward (signed sat) K ↔ ∀ x y, profile sat x = profile sat y → (x ∈ K ↔ y ∈ K) :=
  ⟨fun h _ _ e => ⟨fun hx => h hx ((signed_le sat).mpr e),
    fun hy => h hy ((signed_le sat).mpr e.symm)⟩,
    fun exactness x y hx le => (exactness x y ((signed_le sat).mp le)).mp hx⟩

namespace Examples

/-- Two implementations, each sufficient on its own. -/
def grant (allowed : Set Bool) (feature : Bool) := feature ∈ allowed
def working : Set (Set Bool) := {u | u.Nonempty}

theorem alternatives : upward grant working := by
  rintro a b ⟨x,h⟩ inc
  exact ⟨x,inc h⟩

theorem minimal (b : Bool) : ({b} : Set Bool) ∈ frontier grant working := by
  refine ⟨⟨{b},⟨b,rfl⟩,rfl⟩,?_⟩
  rintro _ ⟨u,⟨x,h⟩,rfl⟩ inc
  have eq : x = b := inc h
  exact Set.singleton_subset_iff.mpr (eq ▸ h)

theorem no_conjunction : ¬∃ T, models grant T = working := by
  rw [by_theory_iff,excluded_iff]
  intro separates
  obtain ⟨b,all,_⟩ := separates ∅ (fun ⟨_,bad⟩ => bad)
  have both (c : Bool) : b = c := all (show {c} ∈ working from ⟨c,rfl⟩)
  exact Bool.false_ne_true ((both false).symm.trans (both true))

/-- The extra configuration is forbidden. Knowing only positive
commitments cannot express the exclusion, even though a least exists. -/
def precise : Set (Set Bool) := {{false}}

theorem least : IsLeast (profiles grant precise) {false} :=
  ⟨⟨_,rfl,rfl⟩,by rintro _ ⟨_,rfl,rfl⟩; exact le_rfl⟩

theorem extra_breaks : ¬ upward grant precise := by
  intro closed
  have eq : (Set.univ : Set Bool) = {false} :=
    closed (show {false} ∈ precise from rfl) (Set.subset_univ _)
  exact (Ne.symm Bool.false_ne_true) (show true ∈ ({false} : Set Bool) from eq ▸ Set.mem_univ _)

end Examples

end Mettapedia.Logic.TheoryModel.CommitmentFrontier
