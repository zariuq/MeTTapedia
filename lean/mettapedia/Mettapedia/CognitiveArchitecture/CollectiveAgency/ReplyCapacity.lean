module

public import Mettapedia.CognitiveArchitecture.CollectiveAgency.ReplyViewChange
public import Mettapedia.GSLT.Memo.ConditionalInformation
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mettapedia.Combinatorics.BinomialWindow

/-!
# Side information for a new view of a binary roster

Restrict to the previously anonymous slots. Let their number of yes
replies be known, and fix which slots will later be named. Only the
remaining slots can absorb an unknown portion of that count. This
determines a moving window of binomial coefficients, including empty
fibres, for the number of possible new observations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CognitiveArchitecture.CollectiveAgency.ReplyCapacity

open Mettapedia.GSLT.Memo.ConditionalInformation
open AnonymousReplies Mettapedia.Combinatorics.BinomialWindow

variable {I : Type} [Fintype I] [DecidableEq I] (K : Finset I)

def tally (x : Finset I) := x.card
def reveal (x : Finset I) := K ∩ x

def remaining := (Finset.univ \ K).card

def sizes (n : ℕ) := Finset.Icc (n - remaining K) n

def options (n : ℕ) := (sizes K n).biUnion fun i => K.powersetCard i

theorem image (n : ℕ) :
    Finset.univ.image (fun h : Compatible (tally (I := I)) n => reveal K h.val) =
      options K n := by
  ext s
  rw [Finset.mem_image,options,Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨x,card⟩,_,rfl⟩
    change x.card = n at card
    have split := Finset.card_inter_add_card_sdiff x K
    rw [Finset.inter_comm] at split
    have le : (x \ K).card ≤ remaining K :=
      Finset.card_le_card (fun i m => Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp m).2⟩)
    refine ⟨(K ∩ x).card,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
    exact Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left,rfl⟩
  rintro ⟨k,admitted,subset⟩
  obtain ⟨lower,upper⟩ := Finset.mem_Icc.mp admitted
  obtain ⟨within,num⟩ := Finset.mem_powersetCard.mp subset
  have room : n-k ≤ remaining K := by omega
  obtain ⟨pad,away,size⟩ := Finset.exists_subset_card_eq room
  have skip : Disjoint K pad :=
    Finset.disjoint_left.mpr fun _ inK inPad => (Finset.mem_sdiff.mp (away inPad)).2 inK
  have total : (s ∪ pad).card = n := by
    rw [Finset.card_union_of_disjoint (skip.mono_left within),size,num]
    omega
  refine ⟨⟨s ∪ pad,total⟩,Finset.mem_univ _,?_⟩
  change K ∩ (s ∪ pad) = s
  rw [Finset.inter_union_distrib_left,Finset.inter_eq_right.mpr within,
    Finset.disjoint_iff_inter_eq_empty.mp skip,Finset.union_empty]

theorem count (n : ℕ) : (options K n).card = window K.card (remaining K) n := by
  rw [options,Finset.card_biUnion]
  · simp [window,sizes,Finset.card_powersetCard]
  intro a _ b _ ne
  exact Finset.disjoint_left.mpr fun _ l r => ne
    ((Finset.mem_powersetCard.mp l).2.symm.trans (Finset.mem_powersetCard.mp r).2)

/-- Exact number of side messages in the largest fibre of the
    original tally. The same alphabet can be used in every fibre. -/
theorem capacity (C : Type*) [Fintype C] :
    supplements tally (reveal K) C ↔
      window K.card (remaining K) (Fintype.card I / 2) ≤ Fintype.card C := by
  rw [alphabet]
  simp only [image,count]
  refine ⟨fun h => h _,fun h n => ?_⟩
  have split : K.card + remaining K = Fintype.card I := by
    rw [remaining,Finset.card_sdiff_of_subset (Finset.subset_univ K),Finset.card_univ]
    have := Finset.card_le_univ K
    omega
  exact (show window K.card (remaining K) n ≤ _ by
    simpa only [split] using peak K.card (remaining K) n).trans h

theorem bit_capacity (b : ℕ) :
    supplements tally (reveal K) (Fin b → Bool) ↔
      window K.card (remaining K) (Fintype.card I / 2) ≤ 2 ^ b := by
  simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using capacity K (Fin b → Bool)

theorem examples :
    let k : Finset (Fin 6) := {0,1,2,3}
    supplements tally (reveal k) (Fin 14) ∧
    ¬ supplements tally (reveal k) (Fin 13) ∧
    ¬ supplements tally (reveal k) (Fin 3 → Bool) ∧
    supplements tally (reveal k) (Fin 4 → Bool) := by
  dsimp only
  rw [capacity,capacity,bit_capacity,bit_capacity]
  decide

def replies (x : Finset I) (i : I) := if i ∈ x then true else false

theorem tally_iff (x y : Finset I) :
    report Finset.univ (replies x) = report Finset.univ (replies y) ↔ tally x = tally y := by
  constructor
  · intro eq
    have counts := congrArg (Multiset.count true) eq
    rw [count_reply,count_reply] at counts
    have yes (s : Finset I) : Finset.univ.filter (fun i => true = replies s i) = s := by
      ext i
      by_cases h : i ∈ s <;> simp [h,replies]
    simpa only [yes,Finset.univ_inter,tally] using counts
  intro same
  unfold replies
  rw [binary_report,binary_report,Finset.univ_inter,Finset.univ_inter]
  exact congrArg (fun n => Multiset.replicate ((Finset.univ : Finset I).card-n) false +
    Multiset.replicate n true) same

theorem named_iff (x y : Finset I) :
    agree K (replies x) (replies y) ↔ tally x = tally y ∧ reveal K x = reveal K y := by
  rw [agree,tally_iff]
  apply and_congr_right
  intro _
  constructor
  · intro eq
    ext i
    by_cases h : i ∈ K
    · have value := eq i h
      simpa [replies,reveal,h,decide_eq_decide] using value
    simp [reveal,h]
  intro eq i hi
  have cmp : i ∈ x ↔ i ∈ y := by
    simpa [reveal,hi] using Finset.ext_iff.mp eq i
  simp [replies,cmp]

section Future

open ReplyViews ReplyViewChange Mettapedia.GSLT.Scope.CoarsestTypedMemory

variable {V : Type*} (windows : V → Finset I) (gate : V → V → Prop)
  (auth : I → Bool → Bool → Prop) (permitted : Set V)

noncomputable def demand : Finset I := by
  classical
  exact Finset.univ.filter fun i => ∃ v ∈ permitted, i ∈ exposed windows gate v

omit [DecidableEq I] in
theorem demanded (i : I) :
    i ∈ demand windows gate permitted ↔ ∃ v ∈ permitted, i ∈ exposed windows gate v := by
  classical
  simp [demand]

/-- Side information must be chosen before the authorized view. The
    subsequent interaction starts at that view, not at a fixed root. -/
def later (C : Type*) :=
  ∃ keep : Finset I → C, ∀ x y, tally x = tally y → keep x = keep y →
    ∀ v ∈ permitted, Mergeable (enabled gate auth) step (reports windows)
      (v,replies x) (v,replies y)

theorem demand_iff (x y : Finset I) (total : tally x = tally y) :
    (∀ v ∈ permitted, Mergeable (enabled gate auth) step (reports windows)
      (v,replies x) (v,replies y)) ↔
      reveal (demand windows gate permitted) x = reveal (demand windows gate permitted) y := by
  have cmp (v) : Mergeable (enabled gate auth) step (reports windows)
        (v,replies x) (v,replies y) ↔
        ∀ i ∈ exposed windows gate v, replies x i = replies y i := by
    rw [mergeable,memory,agrees_iff,agree,tally_iff,and_iff_right total]
  have right := named_iff (demand windows gate permitted) x y
  rw [agree,tally_iff,and_iff_right total,and_iff_right total] at right
  rw [← right]
  constructor
  · intro all i mem
    obtain ⟨v,p,atV⟩ := (demanded ..).mp mem
    exact (cmp v).mp (all v p) i atV
  intro equal v p
  exact (cmp v).mpr fun i here => equal i ((demanded ..).mpr ⟨v,p,here⟩)

theorem equivalent (C : Type*) :
    later windows gate auth permitted C ↔ supplements tally (reveal (demand windows gate permitted)) C := by
  classical
  constructor
  · rintro ⟨keep,ok⟩
    let choose (n : ℕ) (c : C) :=
      if possible : ∃ x, tally x = n ∧ keep x = c then
        some (reveal (demand windows gate permitted) possible.choose) else none
    refine ⟨keep,choose,?_⟩
    intro x
    have occurs : ∃ y, tally y = tally x ∧ keep y = keep x := ⟨x,rfl,rfl⟩
    rw [show choose (tally x) (keep x) =
        some (reveal (demand windows gate permitted) occurs.choose) from dite_eq_left occurs]
    exact congrArg some ((demand_iff windows gate auth permitted _ _ occurs.choose_spec.1).mp
      (ok _ _ occurs.choose_spec.1 occurs.choose_spec.2))
  rintro ⟨keep,read,ok⟩
  refine ⟨keep,fun x y h e => (demand_iff windows gate auth permitted x y h).mpr ?_⟩
  apply Option.some.inj
  rw [← ok,← ok,h,e]

theorem future_capacity (C : Type*) [Fintype C] :
    later windows gate auth permitted C ↔
      let slots := demand windows gate permitted
      window slots.card (remaining slots) (Fintype.card I / 2) ≤ Fintype.card C :=
  (equivalent ..).trans (capacity _ _)

end Future

namespace Controls

abbrev Someone := Fin 6
def oneAtATime (i : Someone) := ({i} : Finset Someone)

theorem one_only (i : Someone) : ReplyViews.exposed oneAtATime Eq i = {i} := by
  ext j
  rw [ReplyViews.exposed_iff]
  constructor
  · rintro ⟨k,path,seen⟩
    have same : i = k := by
      clear seen
      induction path with
      | refl => rfl
      | tail _ e ih => exact ih.trans e
    subst k
    exact seen
  exact fun m => ⟨i,.refl,m⟩

theorem scope (S : Set Someone) (K : Finset Someone) (same : S = K) :
    demand oneAtATime Eq S = K := by
  ext i
  simp [demanded,same,one_only]

/-- At most one named reply per session. Who may choose that name,
    and when, changes the memory bound. -/
theorem six (edit : Someone → Bool → Bool → Prop) :
    later oneAtATime Eq edit {0} Bool ∧
    ¬ later oneAtATime Eq edit Set.univ (Fin 19) ∧
    later oneAtATime Eq edit Set.univ (Fin 20) := by
  have one : demand oneAtATime Eq ({0} : Set Someone) = {0} :=
    scope _ _ (by ext; simp)
  have any : demand oneAtATime Eq Set.univ = Finset.univ := scope _ _ (by ext; simp)
  simp only [future_capacity,one,any]
  decide

end Controls

end Mettapedia.CognitiveArchitecture.CollectiveAgency.ReplyCapacity
