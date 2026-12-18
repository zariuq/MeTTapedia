module

public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Finset.Prod
public import Mettapedia.GSLT.Compilation.Correctness.SetHistory

/-!
# Addresses of ordered matches in a flattened set

At every port the quotient by two selects a live member and the
remainder records whether the member stays available. A member used
more than once must remain available until its last use. The outer context
may also retain members. Both choices are independently observable
in proofs even when they leave the same set of values.

Positions are numbered in canonical order. Each active port matches
one member. Any nested choices follow the word for the current set.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.SetAddresses

abbrev Pool := Finset ℕ

/-- After the digit has been read, the live set depends on its low bit. -/
def remaining (p : Pool) (a i : ℕ) : Pool :=
  if i % 2 = 1 then p else p.erase a

def consume : ℕ → Pool → List ℕ → Option (List ℕ × Pool × List ℕ)
  | 0, p, ds => some ([],p,ds)
  | _+1, _, [] => none
  | k+1, p, i :: ds => do
    let a ← (p.sort (· ≤ ·))[i / 2]?
    let (xs,r,rest) ← consume k (remaining p a i) ds
    return (a :: xs,r,rest)

/-- The only possible pool at a port consists of the members needed
by that and later ports together with the declared remainder. -/
def digit (a : ℕ) (later : Pool) : ℕ :=
  2 * ((insert a later).sort (· ≤ ·)).idxOf a + if a ∈ later then 1 else 0

def word (r : Pool) : List ℕ → List ℕ
  | [] => []
  | a :: xs => digit a (xs.toFinset ∪ r) :: word r xs

private theorem slot_iff {p later : Pool} {a i : ℕ} :
    ((p.sort (· ≤ ·))[i / 2]? = some a ∧ remaining p a i = later) ↔
      p = insert a later ∧ i = digit a later := by
  constructor
  · rintro ⟨hit,rfl⟩
    obtain ⟨ok,rfl⟩ := List.getElem?_eq_some_iff.mp hit
    let x := (p.sort (· ≤ ·))[i / 2]
    have mem : x ∈ p := (Finset.mem_sort _).mp (List.getElem_mem ok)
    have idx : (p.sort (· ≤ ·)).idxOf x = i / 2 := (Finset.sort_nodup _ _).idxOf_getElem _ ok
    have eq : insert x (remaining p x i) = p := by
      unfold remaining
      split
      · exact Finset.insert_eq_of_mem mem
      · exact Finset.insert_erase mem
    refine ⟨eq.symm,?_⟩
    change i = digit x (remaining p x i)
    unfold digit
    rw [eq,idx]
    unfold remaining
    split
    · omega
    · simp only [Finset.notMem_erase, ↓reduceIte]
      omega
  · rintro ⟨rfl,rfl⟩
    have mem : a ∈ (insert a later).sort (· ≤ ·) :=
      (Finset.mem_sort _).mpr (Finset.mem_insert_self ..)
    unfold remaining digit
    by_cases keep : a ∈ later
    · simp only [ite_eq_left keep]
      rw [ite_eq_left (by omega),Finset.insert_eq_of_mem keep]
      apply And.intro _ rfl
      rw [show (2 * (later.sort (· ≤ ·)).idxOf a + 1) / 2 = (later.sort (· ≤ ·)).idxOf a by omega]
      exact List.getElem?_idxOf ((Finset.mem_sort _).mpr keep)
    · simp only [ite_eq_right keep,Nat.add_zero]
      rw [ite_eq_right (by omega), Finset.erase_insert keep]
      rw [show 2 * ((insert a later).sort (· ≤ ·)).idxOf a / 2 =
        ((insert a later).sort (· ≤ ·)).idxOf a by omega]
      exact ⟨List.getElem?_idxOf mem,rfl⟩

theorem consume_iff {xs ds rest : List ℕ} {p r : Pool} :
    consume xs.length p ds = some (xs,r,rest) ↔
      p = xs.toFinset ∪ r ∧ ds = word r xs ++ rest := by
  induction xs generalizing p ds with
  | nil => simp [consume,word]
  | cons a xs ih =>
    cases ds with
    | nil => simp [consume,word]
    | cons i ds =>
      simp only [List.length_cons, consume, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq, List.cons.injEq,
        List.toFinset_cons, Finset.insert_union, word, List.cons_append]
      constructor
      · rintro ⟨x,hit,⟨ys,s,more⟩,run,⟨rfl,rfl⟩,rfl,rfl⟩
        obtain ⟨pool,tail⟩ := ih.mp run
        exact ⟨(slot_iff.mp ⟨hit,pool⟩).1,(slot_iff.mp ⟨hit,pool⟩).2,tail⟩
      · rintro ⟨pool,head,tail⟩
        obtain ⟨hit,sub⟩ := slot_iff.mpr ⟨pool,head⟩
        exact ⟨a,hit,(xs,r,rest),ih.mpr ⟨sub,tail⟩,⟨rfl,rfl⟩,rfl,rfl⟩

/-- The non-consuming case agrees with the existing rule for reads
of a persistent set, including repeated use of one member. -/
theorem persistent_iff (p : Pool) (xs : List ℕ) :
    (∃ ds, consume xs.length p ds = some (xs,p,[])) ↔ SetHistory.Reads (↑p) xs := by
  simp only [consume_iff, SetHistory.reads_iff, Finset.mem_coe, List.append_nil]
  simp [Finset.subset_iff]

#print axioms consume_iff
#print axioms persistent_iff

/-- A root has no frame. A selected singleton has a member position
in a visible set. If the entire input is a singleton, retaining it
requires showing the erased constructor. Larger selections have an
ordered cut marking the members also held outside. -/
inductive Cut where
  | root
  | member (i : ℕ) (keep : Bool)
  | singleton
  | group (items : List (ℕ × Bool))
  deriving DecidableEq, Repr

def outer (s p keep : Pool) : Cut :=
  if p = s ∧ keep = ∅ then .root
  else if p.card = 1 then
    if p = s then .singleton
    else .member ((p.sort (· ≤ ·)).headD 0) (decide (keep ≠ ∅))
  else .group ((p.sort (· ≤ ·)).map fun i => (i,decide (i ∈ keep)))

def splitCut (s : Pool) : Cut → Pool × Pool
  | .root => (s,∅)
  | .singleton => (s,s)
  | .member i keep => ({i},if keep then {i} else ∅)
  | .group items =>
    ((items.map Prod.fst).toFinset, ((items.filter Prod.snd).map Prod.fst).toFinset)

private theorem roundtrip {s p keep : Pool} (sub : keep ⊆ p) :
    splitCut s (outer s p keep) = (p,keep) := by
  unfold outer
  split
  · next h => rw [h.1,h.2]; rfl
  rename_i nonroot
  split
  · next one =>
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp one
    rcases Finset.subset_singleton_iff.mp sub with rfl | rfl
    · simp [splitCut,show ({i} : Pool) ≠ s from fun h => nonroot ⟨h,rfl⟩]
    · by_cases eq : ({i} : Pool) = s
      · subst s; simp [splitCut]
      · simp [eq,splitCut]
  · simp only [splitCut,Prod.mk.injEq]
    constructor
    · ext i
      simp
    · ext i
      simp only [List.mem_toFinset, List.mem_map, List.mem_filter, Finset.mem_sort]
      constructor
      · rintro ⟨_,⟨⟨j,_,rfl⟩,hj⟩,rfl⟩
        exact of_decide_eq_true hj
      · exact fun hi => ⟨(i,true),⟨⟨i,sub hi,by simp [hi]⟩,rfl⟩,rfl⟩

/-- Recover exactly a nonempty selection with its canonical spelling. -/
def scope (s : Pool) (cut : Cut) : Option (Pool × Pool) :=
  let (p,keep) := splitCut s cut
  if 1 ≤ p.card ∧ p ⊆ s ∧ keep ⊆ p ∧ outer s p keep = cut then some (p,keep) else none

theorem scope_iff {s p keep : Pool} {cut : Cut} :
    scope s cut = some (p,keep) ↔
      1 ≤ p.card ∧ p ⊆ s ∧ keep ⊆ p ∧ outer s p keep = cut := by
  constructor
  · unfold scope
    cases splitCut s cut
    dsimp only
    split
    · rintro h
      cases h
      assumption
    · simp
  · rintro ⟨large,sub,held,rfl⟩
    simp [scope,roundtrip held,large,sub,held]

structure Address where
  cut : Cut
  digits : List ℕ
  deriving DecidableEq, Repr

/-- The selected part, members also held outside, and final remainder
inside the rule. Outside members that were never selected are implicit. -/
abbrev Frame := Σ _ : Pool, Pool × Pool

def frames (s active : Pool) : Finset Frame :=
  (Finset.Icc active s).sigma fun p =>
    p.powerset ×ˢ Finset.Icc (p \ active) p

theorem frame_iff {s active p keep r : Pool} :
    (⟨p,keep,r⟩ : Frame) ∈ frames s active ↔
      p ⊆ s ∧ keep ⊆ p ∧ p = active ∪ r := by
  simp only [frames,Finset.mem_sigma,Finset.mem_Icc,Finset.mem_product,Finset.mem_powerset]
  constructor
  · rintro ⟨⟨left,right⟩,held,rem,inside⟩
    refine ⟨right,held,Finset.Subset.antisymm ?_ (Finset.union_subset left inside)⟩
    intro i hi
    by_cases h : i ∈ active
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (rem (Finset.mem_sdiff.mpr ⟨hi,h⟩))
  · rintro ⟨sub,held,rfl⟩
    refine ⟨⟨Finset.subset_union_left,sub⟩,held,?_,Finset.subset_union_right⟩
    intro i hi
    obtain ⟨hi,absent⟩ := Finset.mem_sdiff.mp hi
    exact (Finset.mem_union.mp hi).resolve_left absent

def encode (s : Pool) (xs : List ℕ) (f : Frame) : Address :=
  ⟨outer s f.1 f.2.1,word f.2.2 xs⟩

def decode (s : Pool) (k : ℕ) (a : Address) : Option (List ℕ × Frame) := do
  let (p,keep) ← scope s a.cut
  let (xs,r,[]) ← consume k p a.digits | none
  return (xs,⟨p,keep,r⟩)

theorem decode_iff {s : Pool} {xs : List ℕ} (nonempty : 1 ≤ xs.toFinset.card)
    (a : Address) (f : Frame) :
    decode s xs.length a = some (xs,f) ↔
      f ∈ frames s xs.toFinset ∧ a = encode s xs f := by
  obtain ⟨p,keep,r⟩ := f
  rw [frame_iff]
  constructor
  · rw [decode,Option.bind_eq_bind,Option.bind_eq_some_iff]
    rintro ⟨⟨q,h⟩,scopeOk,success⟩
    obtain ⟨_,sub,held,atCut⟩ := scope_iff.mp scopeOk
    cases run : consume xs.length q a.digits with
    | none => simp [run] at success
    | some row =>
      obtain ⟨ys,t,suffix⟩ := row
      cases suffix with
      | cons => simp [run] at success
      | nil =>
        simp only [run,Option.pure_def] at success
        cases success
        obtain ⟨pool,ds⟩ := consume_iff.mp run
        rw [List.append_nil] at ds
        exact ⟨⟨sub,held,pool⟩,congrArg₂ Address.mk atCut.symm ds⟩
  · rintro ⟨⟨sub,held,eq⟩,rfl⟩
    have big := nonempty.trans (Finset.card_le_card (show xs.toFinset ⊆ p from
      eq.symm ▸ Finset.subset_union_left))
    have sc := (scope_iff (s := s) (p := p) (keep := keep)).mpr ⟨big,sub,held,rfl⟩
    have rd := (consume_iff (xs := xs) (p := p) (r := r) (ds := word r xs) (rest := [])).mpr
      ⟨eq,by simp⟩
    simp [decode,encode,sc,rd]

#print axioms decode_iff

/-- The active members have two independent decisions, one in the
context and one in the rule. An inactive member can be held by the
context, the rule, or both. -/
theorem frames_card {s active : Pool} (live : active ⊆ s) :
    (frames s active).card = 4 ^ active.card * 3 ^ (s.card - active.card) := by
  have sum : ∑ b ∈ (s \ active).powerset, 2 ^ b.card = (3 : ℕ) ^ (s.card - active.card) := by
    simpa [Finset.card_sdiff_of_subset live] using
      (Finset.prod_one_add (f := fun _ => (2 : ℕ)) (s \ active)).symm
  have disj (x : Pool) (hx : x ∈ (s \ active).powerset) : Disjoint active x :=
    Finset.disjoint_left.mpr fun _ h h' =>
      (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hx h')).2 h
  rw [frames,Finset.card_sigma,Finset.Icc_eq_image_powerset live,Finset.sum_image]
  · rw [← sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun b member => ?_
    have sep := disj b member
    rw [Finset.card_product, Finset.card_powerset,Finset.union_sdiff_cancel_left sep,
      Finset.card_Icc_finset Finset.subset_union_right,
      Finset.card_union_of_disjoint sep, Nat.add_sub_cancel,pow_add,show (4 : ℕ) = 2 * 2 from rfl,
      mul_pow]
    exact Nat.mul_right_comm _ _ _
  · intro b hb c hc eq
    simpa only [Finset.union_sdiff_cancel_left (disj b hb),
      Finset.union_sdiff_cancel_left (disj c hc)] using congrArg (· \ active) eq

def addresses (s : Pool) (xs : List ℕ) :=
  if 1 ≤ xs.toFinset.card then (frames s xs.toFinset).image (encode s xs) else ∅

theorem mem_addresses {s : Pool} {xs : List ℕ} (nonempty : 1 ≤ xs.toFinset.card)
    (a : Address) : a ∈ addresses s xs ↔ ∃ f, decode s xs.length a = some (xs,f) := by
  simp only [addresses,ite_eq_left nonempty,Finset.mem_image,decode_iff nonempty]
  exact exists_congr fun f => and_congr_right fun _ => eq_comm

theorem encode_inj {s : Pool} {xs : List ℕ} (nonempty : 1 ≤ xs.toFinset.card) :
    Set.InjOn (encode s xs) (frames s xs.toFinset) := by
  intro f hf g hg eq
  have a := (decode_iff (s := s) nonempty (encode s xs f) f).mpr ⟨hf,rfl⟩
  have b := (decode_iff (s := s) nonempty (encode s xs f) g).mpr ⟨hg,eq⟩
  exact (Prod.mk.inj (Option.some.inj (a.symm.trans b))).2

theorem count {s : Pool} {xs : List ℕ} (nonempty : 1 ≤ xs.toFinset.card) (live : xs.toFinset ⊆ s) :
    (addresses s xs).card = 4 ^ xs.toFinset.card * 3 ^ (s.card - xs.toFinset.card) := by
  rw [addresses,ite_eq_left nonempty,Finset.card_image_of_injOn (encode_inj nonempty),frames_card live]

#print axioms count

/-- Retain all members outside the selected part and the ones
explicitly shared with the context. -/
def context (s : Pool) (f : Frame) := (s \ f.1) ∪ f.2.1

/-- Old members left before adding any new products. -/
def residue (s : Pool) (f : Frame) := context s f ∪ f.2.2

private abbrev Cover := Σ _ : Pool, Pool

private def covers (u : Pool) : Finset Cover :=
  u.powerset.sigma fun a => Finset.Icc (u \ a) u

private theorem covers_iff {a b u : Pool} :
    (⟨a,b⟩ : Cover) ∈ covers u ↔ a ∪ b = u := by
  simp only [covers,Finset.mem_sigma,Finset.mem_powerset,Finset.mem_Icc]
  constructor
  · rintro ⟨left,sub,right⟩
    refine Finset.Subset.antisymm (Finset.union_subset left right) fun i hi => ?_
    by_cases h : i ∈ a
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (sub (Finset.mem_sdiff.mpr ⟨hi,h⟩))
  · rintro rfl
    refine ⟨Finset.subset_union_left,?_,Finset.subset_union_right⟩
    intro i hi
    obtain ⟨hi,absent⟩ := Finset.mem_sdiff.mp hi
    exact (Finset.mem_union.mp hi).resolve_left absent

private theorem covers_card (u : Pool) : (covers u).card = 3 ^ u.card := by
  have sum : ∑ b ∈ u.powerset, 2 ^ b.card = (3 : ℕ) ^ u.card := by
    simpa using (Finset.prod_one_add (f := fun _ => (2 : ℕ)) u).symm
  rw [covers,Finset.card_sigma,← sum]
  refine Finset.sum_congr rfl fun b member => ?_
  have sub := Finset.mem_powerset.mp member
  rw [Finset.card_Icc_finset Finset.sdiff_subset,Finset.card_sdiff_of_subset sub,
    Nat.sub_sub_self (Finset.card_le_card sub)]

/-- Fixing the surviving members gives a bijection between frames
and covers by two sets, the outside context and the rule remainder.
Every surviving member can occur on either side or both. -/
theorem residue_card {s active u : Pool} (live : active ⊆ s)
    (lo : s \ active ⊆ u) (hi : u ⊆ s) :
    ((frames s active).filter fun f => residue s f = u).card = 3 ^ u.card := by
  rw [← covers_card]
  refine Finset.card_bij (fun f _ => ⟨context s f,f.2.2⟩) ?_ ?_ ?_
  · intro f hf
    exact covers_iff.mpr (Finset.mem_filter.mp hf).2
  · rintro ⟨p,h,r⟩ hf ⟨q,k,t⟩ hg eq
    obtain ⟨_,held,rfl⟩ := frame_iff.mp (Finset.mem_filter.mp hf).1
    obtain ⟨_,kept,rfl⟩ := frame_iff.mp (Finset.mem_filter.mp hg).1
    simp only [context,Sigma.mk.injEq,heq_eq_eq] at eq
    obtain ⟨eq,rfl⟩ := eq
    suffices h = k by rw [this]
    ext i
    have hh := Finset.ext_iff.mp eq i
    simp only [Finset.mem_union,Finset.mem_sdiff] at hh
    specialize @held i
    specialize @kept i
    simp only [Finset.mem_union] at held kept
    tauto
  · rintro ⟨a,b⟩ ok
    obtain rfl := covers_iff.mp ok
    let p := active ∪ b
    have inside : p ⊆ s := Finset.union_subset live (Finset.subset_union_right.trans hi)
    have recover : (s \ p) ∪ (a ∩ p) = a := by
      ext i
      have left : i ∈ a → i ∈ s := fun h => hi (Finset.mem_union_left _ h)
      have all := @lo i
      simp only [p,Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff] at all ⊢
      tauto
    refine ⟨⟨p,a ∩ p,b⟩, Finset.mem_filter.mpr
      ⟨frame_iff.mpr ⟨inside,Finset.inter_subset_right,rfl⟩,?_⟩,?_⟩
    · exact congrArg (· ∪ b) recover
    · exact congrArg (fun x => (⟨x,b⟩ : Cover)) recover

def leaving (s : Pool) (xs : List ℕ) (u : Pool) : Finset Address :=
  (addresses s xs).filter fun a => (decode s xs.length a).map (fun row => residue s row.2) = some u

/-- Count the actual words that leave the prescribed subset of old
members. Adding products can still identify several such subsets. -/
theorem leaving_count {s u : Pool} {xs : List ℕ}
    (nonempty : 1 ≤ xs.toFinset.card) (live : xs.toFinset ⊆ s) :
    (leaving s xs u).card =
      if s \ xs.toFinset ⊆ u ∧ u ⊆ s then 3 ^ u.card else 0 := by
  rw [leaving,addresses,ite_eq_left nonempty, Finset.filter_image]
  rw [Finset.card_image_of_injOn ((encode_inj nonempty).mono (Finset.filter_subset _ _))]
  have eq : _ = (frames s xs.toFinset).filter (fun f => residue s f = u) :=
    Finset.filter_congr (p := fun f =>
      (decode s xs.length (encode s xs f)).map (fun row => residue s row.2) = some u)
      fun f hf => by simp [(decode_iff nonempty _ _).mpr ⟨hf,rfl⟩]
  rw [eq]
  split
  · next valid => exact residue_card live valid.1 valid.2
  · next invalid =>
    rw [Finset.card_eq_zero,Finset.filter_eq_empty_iff]
    rintro ⟨p,h,r⟩ ok rfl
    obtain ⟨inside,held,rfl⟩ := frame_iff.mp ok
    apply invalid
    simp only [residue,context,Finset.subset_iff,Finset.mem_union,Finset.mem_sdiff] at inside held ⊢
    constructor
    · intro i
      tauto
    · intro i
      specialize @inside i
      specialize @held i
      tauto

#print axioms leaving_count
end Mettapedia.GSLT.Compilation.Correctness.SetAddresses
