module

public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.BudgetedCoverBridge
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Unordered choices of located occurrences

An implementation may visit a bag in any order. Keep the identity of
each occurrence, including the location and remaining stack associated
with that identity. Compare the completed answers as a bag of sets of
identities. The order of a stack, the first answer and the work spent
by a particular traversal are separate observations.

The source of the cursor and the receipt reader is the same snapshot.
Freshening or recomputing identities after a reordering changes the
question.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.LocatedChoices

open Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost

section Selection

variable {Row : Type} (id : Row → ℕ) {xs ys : List Row}

def keys (xs : List Row) : Finset ℕ := (xs.map id).toFinset

def select (xs : List Row) (receipt : Finset ℕ) :=
  xs.filter fun x => decide (id x ∈ receipt)

theorem mem_keys (k : ℕ) : k ∈ keys id xs ↔ ∃ x ∈ xs, id x = k := by
  simp [keys]

theorem selected (r : Finset ℕ) (sub : r ⊆ keys id xs) :
    keys id (select id xs r) = r := by
  ext k
  rw [mem_keys]
  constructor
  · rintro ⟨x,h,rfl⟩
    exact of_decide_eq_true (List.mem_filter.mp h).2
  · intro h
    obtain ⟨x,hx,rfl⟩ := (mem_keys id k).mp (sub h)
    exact ⟨x,List.mem_filter.mpr ⟨hx,decide_eq_true h⟩,rfl⟩

/-- Each unordered choice has at most one representation in the
current enumeration. Distinct indices, not distinct values, matter. -/
theorem recover (distinct : (xs.map id).Nodup) (ordered : ys.Sublist xs) :
    select id xs (keys id ys) = ys := by
  have keep : select id ys (keys id ys) = ys := by
    refine List.filter_eq_self.mpr fun x hx => decide_eq_true ?_
    exact (mem_keys id _).mpr ⟨x,hx,rfl⟩
  have inside : ys.Sublist (select id xs (keys id ys)) := by
    have h : (select id ys (keys id ys)).Sublist (select id xs (keys id ys)) :=
      ordered.filter _
    rwa [keep] at h
  have nd := List.Nodup.of_map id distinct
  have picked : (select id xs (keys id ys)).Nodup := nd.sublist List.filter_sublist
  symm
  apply inside.eq_of_length_le
  apply picked.length_le_of_subset
  intro x hx
  obtain ⟨mem,hit⟩ := List.mem_filter.mp hx
  obtain ⟨y,hy,eq⟩ := (mem_keys id _).mp (of_decide_eq_true hit)
  have same := (List.nodup_map_iff_inj_on nd).mp distinct _ (ordered.subset hy) _ mem eq
  exact same ▸ hy

end Selection

abbrev Purse := RawIndexedPurse
abbrev receipt := keys RawIndexedPurse.index
abbrev choose := select RawIndexedPurse.index

/-- The order-free specification uses all and only the selected heads.
The input pool has already been filtered to the rendezvous location. -/
def Pays (pool : Finset Purse) (need : Multiset String) (r : Finset ℕ) :=
  r ⊆ pool.image RawIndexedPurse.index ∧
  (∑ p ∈ pool.filter (fun p => p.index ∈ r), p.head.toMultiset) = need

variable {pool other : List Purse} {need : RawCostSig}

def offers (pool : List Purse) (need : RawCostSig) :=
  (exactPurseCovers need pool).map receipt

theorem once (distinct : (pool.map RawIndexedPurse.index).Nodup) :
    (offers pool need).Nodup := by
  apply List.Nodup.map_on _ (exactPurseCovers_nodup (rawIndexedPurses_nodup_of_indices_nodup distinct))
  intro left hl right hr same
  have a := recover RawIndexedPurse.index distinct (exactPurseCovers_sublist hl)
  have b := recover RawIndexedPurse.index distinct (exactPurseCovers_sublist hr)
  exact a.symm.trans ((congrArg (choose pool) same).trans b)

theorem charge (distinct : (pool.map RawIndexedPurse.index).Nodup) (r : Finset ℕ) :
    Pays pool.toFinset need.toMultiset r ↔
      r ⊆ receipt pool ∧ rawSelectedSpend (choose pool r) = need.toMultiset := by
  have available : pool.toFinset.image RawIndexedPurse.index = receipt pool := by
    ext k
    simp [receipt,keys]
  have selectedRows : pool.toFinset.filter (fun p => p.index ∈ r) =
      (choose pool r).toFinset := by
    ext p
    simp [choose,select]
  have nd : (choose pool r).Nodup :=
    (rawIndexedPurses_nodup_of_indices_nodup distinct).sublist List.filter_sublist
  unfold Pays
  rw [available, selectedRows, List.sum_toFinset _ nd]
  rfl

theorem exact (distinct : (pool.map RawIndexedPurse.index).Nodup)
    (valid : ∀ p ∈ pool, p.head.valid = true) (r : Finset ℕ) :
    r ∈ offers pool need ↔ Pays pool.toFinset need.toMultiset r := by
  rw [charge distinct]
  constructor
  · intro hit
    obtain ⟨cover,member,rfl⟩ := List.mem_map.mp hit
    have sub := exactPurseCovers_sublist member
    refine ⟨?_,?_⟩
    · intro k hk
      obtain ⟨x,hx,eq⟩ := (mem_keys RawIndexedPurse.index _).mp hk
      exact (mem_keys RawIndexedPurse.index _).mpr ⟨x,sub.subset hx,eq⟩
    · have h : choose pool (receipt cover) = cover := recover _ distinct sub
      rw [h]
      exact exactPurseCovers_spend_sound member
  · rintro ⟨sub,paid⟩
    have ordered : (choose pool r).Sublist pool := List.filter_sublist
    refine List.mem_map.mpr ⟨choose pool r,?_,selected _ r sub⟩
    exact exactPurseCovers_complete ordered
      (List.forall_iff_forall_mem.mpr fun p hp => valid p (ordered.subset hp)) paid

/-- Equality as bags of receipts. Permuting either the source rows
or the factors in the requested signature is permitted. -/
theorem reorder (distinct : (pool.map RawIndexedPurse.index).Nodup)
    (valid : ∀ p ∈ pool, p.head.valid = true) (rows : pool.Perm other)
    {target : RawCostSig} (factors : need.Perm target) :
    (offers pool need).Perm (offers other target) := by
  have nd := (rows.map RawIndexedPurse.index).nodup distinct
  have good : ∀ p ∈ other, p.head.valid = true := fun p hp => valid p (rows.symm.subset hp)
  have same : pool.toFinset = other.toFinset := by
    ext p
    simp only [List.mem_toFinset,rows.mem_iff]
  have amount : need.toMultiset = target.toMultiset := Quot.sound factors
  apply (List.perm_ext_iff_of_nodup (once distinct) (once nd)).mpr
  intro r
  rw [exact distinct valid, exact nd good, same, amount]

/-- The finite page schedule may interrupt before any search frame.
At the end we explicitly fund the remaining cursor to completion. -/
def finish : List ℕ → CoverCursor → List (List Purse)
  | [], c => (c.runBudget c.work).covers
  | b :: bs, c =>
    let page := c.runBudget b
    page.covers ++ finish bs page.cursor

theorem finish_eq (budgets : List ℕ) (c : CoverCursor) :
    finish budgets c = c.denote := by
  induction budgets generalizing c with
  | nil => exact c.runBudget_work_eq_denote
  | cons b bs ih =>
    rw [finish]
    exact (congrArg ((c.runBudget b).covers ++ ·) (ih _)).trans (c.runBudget_partition b)

def receipts (budgets : List ℕ) (need : RawCostSig) (pool : List Purse) :=
  (finish budgets (CoverCursor.initial need pool)).map receipt

theorem resumed (budgets : List ℕ) (d : RawCostSig) (ps : List Purse) :
    receipts budgets d ps = offers ps d := by
  rw [receipts,finish_eq,CoverCursor.denote_initial]
  rfl

/-- Every implementation that enumerates the located snapshot, in
any order and with any finite series of pauses, emits exactly the
funded sets of IDs and emits each once. -/
theorem located {config : RawCostConfig}
    (wf : config.Forall (fun term => term.wellFormed = true))
    (location : RawCostName) (rows : pool.Perm (matchingPurses location config.purses))
    (budgets : List ℕ) (d : RawCostSig) :
    (receipts budgets d pool).Nodup ∧
      ∀ r, r ∈ receipts budgets d pool ↔
        Pays (matchingPurses location config.purses).toFinset d.toMultiset r := by
  have sub : (matchingPurses location config.purses).Sublist config.purses := List.filter_sublist
  have nd := (config.purse_indices_nodup).sublist (sub.map RawIndexedPurse.index)
  have valid : ∀ p ∈ matchingPurses location config.purses, p.head.valid = true := by
    intro p hp
    exact (List.forall_iff_forall_mem.mp
      (RawCostConfig.purses_forall_wellFormed wf) p (sub.subset hp)).head
  rw [resumed]
  have order := reorder nd valid rows.symm (List.Perm.refl d)
  exact ⟨order.nodup (once nd), fun r => order.symm.mem_iff.trans (exact nd valid r)⟩

/-- Apply the same frozen response function to each receipt. It may
inspect the chosen IDs, return no answers or return duplicates. The
bag of choices is unchanged. No order on the bag is required. -/
theorem with_answers {X : Type} (reply : Finset ℕ → List X)
    (distinct : (pool.map RawIndexedPurse.index).Nodup)
    (valid : ∀ p ∈ pool, p.head.valid = true) (rows : pool.Perm other)
    {target : RawCostSig} (factors : need.Perm target) (bs cs : List ℕ) :
    ((receipts bs need pool).flatMap reply).Perm
      ((receipts cs target other).flatMap reply) := by
  rw [resumed,resumed]
  exact (reorder distinct valid rows factors).flatMap_right reply

/- A host answer can depend on the exact funding choice. Its position
is local to that reply stream. No equality test on payloads is needed. -/
variable {A : Finset ℕ → Type}

def alternatives (reply : (r : Finset ℕ) → List (A r)) (r : Finset ℕ) :
    List (Σ s, ℕ × A s) :=
  (reply r).zipIdx.map fun x => ⟨r,x.2,x.1⟩

theorem origin (reply : (r : Finset ℕ) → List (A r)) {r : Finset ℕ}
    {x : Σ s, ℕ × A s} (h : x ∈ alternatives reply r) : x.1 = r := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  rfl

theorem numbered (reply : (r : Finset ℕ) → List (A r)) (r : Finset ℕ) :
    (alternatives reply r).Nodup := by
  apply List.Nodup.of_map (fun x => x.2.1)
  simp [alternatives, Function.comp_def, List.nodup_range']

/-- Each pair of funding choice and reply position occurs exactly
once, even with repeated replies and equal heads. An exhausted
empty response contributes nothing. This concerns completed streams
at one pinned snapshot. A pending response is still an obligation. -/
theorem funded {config : RawCostConfig}
    (wf : config.Forall (fun term => term.wellFormed = true))
    (location : RawCostName) (rows : pool.Perm (matchingPurses location config.purses))
    (budgets : List ℕ) (d : RawCostSig) (reply : (r : Finset ℕ) → List (A r)) :
    let xs := (receipts budgets d pool).flatMap (alternatives reply)
    xs.Nodup ∧ ∀ (r : Finset ℕ) (i : ℕ) (value : A r),
      (⟨r,i,value⟩ : Σ s, ℕ × A s) ∈ xs ↔
        Pays (matchingPurses location config.purses).toFinset d.toMultiset r ∧
        (reply r)[i]? = some value := by
  obtain ⟨nd, paid⟩ := located wf location rows budgets d
  constructor
  · apply List.nodup_flatMap.mpr
    refine ⟨fun r _ => numbered reply r, nd.imp ?_⟩
    intro left right different
    apply List.disjoint_left.mpr
    intro x h g
    exact different ((origin reply h).symm.trans (origin reply g))
  · intro r i value
    rw [List.mem_flatMap, ← paid]
    constructor
    · rintro ⟨s, hs, h⟩
      have eq : r = s := origin reply h
      subst s
      obtain ⟨⟨v,j⟩,atIndex,eq⟩ := List.mem_map.mp h
      cases eq
      exact ⟨hs,List.mk_mem_zipIdx_iff_getElem?.mp atIndex⟩
    · rintro ⟨hs,atIndex⟩
      exact ⟨r, hs, List.mem_map.mpr ⟨(value,i),List.mk_mem_zipIdx_iff_getElem?.mpr atIndex,rfl⟩⟩

/-- Continue at the first unpublished ordinal for this payment. -/
def later (seen next : (r : Finset ℕ) → List (A r)) (r : Finset ℕ) :
    List (Σ s, ℕ × A s) :=
  ((next r).zipIdx (seen r).length).map fun x => ⟨r,x.2,x.1⟩

/-- A host may pause at a different position for each payment.
After transfer, even a new traversal order preserves all occurrences
if it resumes at the corresponding ordinal and retains the snapshot. -/
theorem pages {first second : List (Finset ℕ)} (same : first.Perm second)
    (seen next : (r : Finset ℕ) → List (A r)) :
    (first.flatMap (alternatives seen) ++ second.flatMap (later seen next)).Perm
      (first.flatMap (alternatives fun r => seen r ++ next r)) := by
  refine ((same.symm.flatMap_right _).append_left _).trans ?_
  refine (List.flatMap_append_perm _ _ _).trans ?_
  apply List.Perm.flatMap_left
  intro r _
  simp [alternatives, later, List.zipIdx_append]

/-- At the open port the only information about the future is its
type and which replies have ended. An open port can supply any finite
suffix of its type. When is "no more" justified for every extension?
An uninhabited reply type discharges even an open port. A closed
reply at an unfunded receipt is irrelevant. -/
theorem exhausted_iff (funding : List (Finset ℕ))
    (seen : (r : Finset ℕ) → List (A r)) (closed : Finset ℕ → Prop) :
    (∀ next : (r : Finset ℕ) → List (A r), (∀ r, closed r → next r = []) →
      (funding.flatMap (alternatives seen)).Perm
        (funding.flatMap (alternatives fun r => seen r ++ next r))) ↔
      ∀ r ∈ funding, ¬ closed r → IsEmpty (A r) := by
  constructor
  · intro final r hr live
    refine ⟨fun answer => ?_⟩
    let more : (s : Finset ℕ) → List (A s) :=
      fun s => if h : r = s then [h ▸ answer] else []
    have allowed (s) (e : closed s) : more s = [] := by
      have ne : r ≠ s := fun h => live (h.symm ▸ e)
      simp [more,ne]
    have same := (pages (List.Perm.refl funding) seen more).trans (final more allowed).symm
    have zero : (funding.flatMap (later seen more)).length = 0 := by
      simpa using same.length_eq
    have hit : (⟨r,(seen r).length,answer⟩ : Σ s, ℕ × A s) ∈
        funding.flatMap (later seen more) :=
      List.mem_flatMap.mpr ⟨r, hr, by simp [later, more]⟩
    rw [List.eq_nil_of_length_eq_zero zero] at hit
    contradiction
  · intro done more allowed
    apply List.Perm.flatMap_left
    intro r hr
    have empty : more r = [] := by
      by_cases endAt : closed r
      · exact allowed r endAt
      · cases more r with
        | nil => rfl
        | cons a _ => exact (done r hr endAt).elim a
    simp [alternatives, empty]

/-- Recover the exact records, and hence the stack tails and indices
that residualFor consumes, by reading a receipt against its source. -/
theorem recover_residual {config : RawCostConfig} {site : RawCostName}
    {cover : List Purse} (funds : cover ∈ exactPurseCovers need (matchingPurses site config.purses))
    (participants : List ℕ) (body : RawCostTerm) :
    residualFor config participants (choose config.purses (receipt cover)) body =
      residualFor config participants cover body := by
  have hit := (exact_matching_cover_sound funds).2.1
  exact congrArg (fun ps => residualFor config participants ps body)
    (recover _ config.purse_indices_nodup hit)

/-- Check the selected heads in any order. The remaining factors,
including repeated ones, travel to the next selected occurrence. -/
def consume : RawCostSig → List Purse → Option RawCostSig
  | d, [] => some d
  | d, p :: ps => (d.subtract p.head).bind fun rest => consume rest ps

theorem balance (ps : List Purse) (d : RawCostSig) (remaining : Multiset String) :
    (∃ tail, consume d ps = some tail ∧ tail.toMultiset = remaining) ↔
      remaining + rawSelectedSpend ps = d.toMultiset := by
  induction ps generalizing d with
  | nil => simp [consume, rawSelectedSpend, eq_comm]
  | cons p ps ih =>
    have step : rawSelectedSpend (p :: ps) = p.head.toMultiset + rawSelectedSpend ps := by
      simp [rawSelectedSpend]
    rw [step,add_comm p.head.toMultiset,← add_assoc,consume]
    constructor
    · rintro ⟨tail,done,eq⟩
      cases h : d.subtract p.head with
      | none => simp [h] at done
      | some mid =>
        have paid := (ih mid).mp ⟨tail,by simpa [h] using done,eq⟩
        rw [paid]
        exact RawCostSig.subtract_sound h
    · intro paid
      obtain ⟨mid,h⟩ := RawCostSig.subtract_complete (available := d) (required := p.head)
        (by rw [← paid]; exact Multiset.le_add_left _ _)
      have eq := add_right_cancel (paid.trans (RawCostSig.subtract_sound h).symm)
      rw [h, Option.bind_some]
      exact (ih mid).mpr eq

theorem consume_exact (ps : List Purse) (d : RawCostSig) :
    consume d ps = some [] ↔ rawSelectedSpend ps = d.toMultiset := by
  rw [← zero_add (rawSelectedSpend ps), ← balance]
  constructor
  · intro h
    exact ⟨[],h,rfl⟩
  · rintro ⟨tail,h,empty⟩
    have e : tail = [] := by simpa [RawCostSig.toMultiset] using empty
    rwa [e] at h

/-- The order of the pool, the order in which the chosen heads are
checked, and the order of the demand factors may all be different. -/
theorem payment_iff (distinct : (pool.map RawIndexedPurse.index).Nodup)
    (valid : ∀ p ∈ pool, p.head.valid = true) (r : Finset ℕ)
    {ps : List Purse} (selectedOrder : (choose pool r).Perm ps)
    {target : RawCostSig} (demandOrder : need.Perm target) (bs : List ℕ) :
    r ∈ receipts bs need pool ↔ r ⊆ receipt pool ∧ consume target ps = some [] := by
  rw [resumed,exact distinct valid,charge distinct,consume_exact]
  have same : rawSelectedSpend (choose pool r) = rawSelectedSpend ps := by
    unfold rawSelectedSpend
    exact (selectedOrder.map (fun p : Purse => p.head.toMultiset)).sum_eq
  have factors : need.toMultiset = target.toMultiset := Quot.sound demandOrder
  rw [same,factors]

/-- At two unit factors one comparison can select the remaining
factor. Use the first match if both tests hold. -/
def outstanding (a b seen : String) : Option String :=
  if seen = a then some b else if seen = b then some a else none

theorem outstanding_eq (a b seen : String) :
    RawCostSig.subtract [a,b] [seen] = (outstanding a b seen).map (fun c => [c]) := by
  by_cases ha : seen = a
  · subst seen
    simp [RawCostSig.subtract,outstanding]
  by_cases hb : seen = b
  · subst seen
    simp [RawCostSig.subtract,outstanding,ha,Ne.symm ha]
  simp [RawCostSig.subtract,outstanding,ha,hb]

theorem outstanding_swap (a b seen : String) :
    outstanding a b seen = outstanding b a seen := by
  by_cases ha : seen = a
  · subst seen
    by_cases h : a = b <;> simp [outstanding,h]
  by_cases hb : seen = b <;> simp [outstanding,ha,hb]

namespace Controls

def coin (i : ℕ) (tail : String) : Purse :=
  ⟨i,.signature ["channel"],["credit"],[[tail]]⟩

def left := coin 7 "left"
def right := coin 9 "right"

theorem two_spends :
    offers [left,right] ["credit"] = [{7},{9}] ∧
    offers [right,left] ["credit"] = [{9},{7}] ∧
    offers [left,right] ["credit","credit"] = [{7,9}] ∧
    offers [left] ["credit","credit"] = [] := by decide

/-- One host value reached twice gives two branches under each
funding choice. Selecting the first cover can distinguish the runs. -/
theorem four_choices :
    ((offers [left,right] ["credit"]).product [true,true]).length = 4 ∧
    (offers [left,right] ["credit"]).head? ≠ (offers [right,left] ["credit"]).head? ∧
    (choose [left,right] {7}).map RawIndexedPurse.tail ≠
      (choose [left,right] {9}).map RawIndexedPurse.tail := by decide

/- Distinct credits defeat the strategy of expecting the first factor
in the first purse visited. Change either order independently. -/
theorem mixed :
    let a := { left with head := ["a"] }
    let b := { right with head := ["b"] }
    offers [a,b] ["a","b"] = [{7,9}] ∧
    offers [b,a] ["a","b"] = [{7,9}] ∧
    offers [a,b] ["b","a"] = [{7,9}] ∧
    offers [b,a] ["b","a"] = [{7,9}] ∧
    offers [a,b] ["a","a"] = [] ∧
    outstanding "a" "b" "b" = some "a" := by decide

end Controls

end Mettapedia.Languages.MeTTa.Relay.LocatedChoices
