module

public import Mettapedia.GSLT.Causality.OrderedRequests
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Multiset.Filter

/-!
# Publishing the answers to a collection of reads and takes

The collection has already happened. Each remaining occurrence can
return any answer licensed by its body, independently of the others.
Publication checks the selected resource against the live store.
The observer keeps the bag of publications and the final store.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Causality.ResourceInteraction.Request

universe u v
variable {X : Type u} {Y : Type v}

/-- Each step publishes one result and performs one resource operation. -/
inductive Deliver (body : Request X → Y → Prop) :
    List (Request X) → Multiset X → Multiset Y → Multiset X → Prop where
  | done {s} : Deliver body [] s 0 s
  | fire {q qs s m t y ys} : body q y → Step q s m → Deliver body qs m ys t →
      Deliver body (q :: qs) s (y ::ₘ ys) t

variable {body : Request X → Y → Prop} {s t : Multiset X} {ys : Multiset Y}

theorem deliver_iff (qs : List (Request X)) :
    Deliver body qs s ys t ↔ Runs qs s t ∧ Multiset.Rel body ↑qs ys := by
  induction qs generalizing s ys with
  | nil =>
    constructor
    · intro h
      cases h
      exact ⟨rfl,.zero⟩
    · rintro ⟨rfl,r⟩
      obtain rfl := Multiset.rel_zero_left.mp r
      exact .done
  | cons q qs ih =>
    constructor
    · intro h
      cases h with
      | fire b step rest =>
        obtain ⟨run,rel⟩ := ih.mp rest
        exact ⟨⟨_,step,run⟩,.cons b rel⟩
    · rintro ⟨⟨m,step,run⟩,rel⟩
      rw [← Multiset.cons_coe] at rel
      obtain ⟨y,z,b,h,rfl⟩ := Multiset.rel_cons_left.mp rel
      exact .fire b step (ih.mpr ⟨run,h⟩)

/-- The resource obligations in a collected batch. Read multiplicity
affects the number of answers, even when one occurrence licenses them all. -/
def batch (reads takes : Multiset X) := reads.map look + takes.map spend

private def taken : Request X → Option X
  | .look _ => none
  | .spend x => some x

private theorem delta (reads takes : Multiset X) :
    (batch reads takes).filterMap taken = takes := by
  have a : (reads.map look).filterMap taken = 0 := by
    induction reads using Multiset.induction_on with
    | empty => simp
    | cons x xs ih =>
      rw [Multiset.map_cons, Multiset.filterMap_cons_none _ _ (show taken (look x) = none from rfl),ih]
  have b : (takes.map spend).filterMap taken = takes := by
    induction takes using Multiset.induction_on with
    | empty => simp
    | cons x xs ih => simp [taken,ih]
  simp [batch,a,b]

private theorem saw {qs : List (Request X)} (h : Runs qs s t) :
    s = (↑qs : Multiset _).filterMap taken + t ∧ ∀ x, look x ∈ qs → x ∈ s := by
  induction qs generalizing s with
  | nil =>
    change t = s at h
    simp [h]
  | cons q qs ih =>
    obtain ⟨m,step,k⟩ := h
    obtain ⟨balance,seen⟩ := ih k
    cases step with
    | look x m live =>
      refine ⟨?_, ?_⟩
      · rw [← Multiset.cons_coe, Multiset.filterMap_cons_none _ _ (show taken (look x) = none from rfl)]
        exact balance
      intro y hy
      rcases List.mem_cons.mp hy with e|e
      · cases e
        exact live
      · exact seen y e
    | spend x m =>
      refine ⟨?_, ?_⟩
      · rw [← Multiset.cons_coe, Multiset.filterMap_cons_some taken _ _ (show taken (spend x) = some x from rfl),
          ← Multiset.singleton_add, add_assoc,balance]
      intro y hy
      exact Multiset.mem_add.mpr (.inr (seen y (by simpa using hy)))

private theorem enough (qs : List (Request X))
    (present : ∀ x, look x ∈ qs → x ∈ t) :
    Runs qs ((↑qs : Multiset _).filterMap taken + t) t := by
  induction qs with
  | nil => simp [Runs]
  | cons q qs ih =>
    have tail := ih fun x hx => present x (List.mem_cons_of_mem _ hx)
    cases q with
    | look x =>
      rw [← Multiset.cons_coe, Multiset.filterMap_cons_none _ _ (show taken (look x) = none from rfl)]
      exact ⟨_,.look _ _ (Multiset.mem_add.mpr (.inr (present x (by simp)))),tail⟩
    | spend x =>
      rw [← Multiset.cons_coe, Multiset.filterMap_cons_some taken _ _ (show taken (spend x) = some x from rfl),
        ← Multiset.singleton_add, add_assoc]
      exact ⟨_,.spend _ _,tail⟩

private theorem looks (xs : List X) :
    Runs (xs.map look) s t ↔ t = s ∧ ∀ x ∈ xs, x ∈ s := by
  induction xs generalizing s with
  | nil => simp [Runs]
  | cons x xs ih =>
    constructor
    · rintro ⟨m,h,k⟩
      cases h with
      | look _ _ here =>
        obtain ⟨rfl,members⟩ := ih.mp k
        exact ⟨rfl,by simpa using And.intro here members⟩
    · rintro ⟨rfl,h⟩
      exact ⟨_,.look _ _ (h x (by simp)),ih.mpr ⟨rfl,fun y hy => h y (by simp [hy])⟩⟩

private theorem spends (xs : List X) : Runs (xs.map spend) s t ↔ s = ↑xs + t := by
  induction xs generalizing s with
  | nil => simp [Runs,eq_comm]
  | cons x xs ih =>
    rw [← Multiset.cons_coe, ← Multiset.singleton_add, add_assoc]
    constructor
    · rintro ⟨m,h,k⟩
      cases h
      rw [ih.mp k]
    · rintro rfl
      exact ⟨_,.spend _ _,ih.mpr rfl⟩

/-- Some order works exactly when every read was possible at entry
and all of the takes together leave the proposed remainder. -/
theorem some_order_iff (reads takes : Multiset X) :
    (∃ qs : List (Request X), ↑qs = batch reads takes ∧ Deliver body qs s ys t) ↔
    Multiset.Rel body (batch reads takes) ys ∧ s = takes + t ∧ reads ⊆ s := by
  constructor
  · rintro ⟨qs,e,h⟩
    obtain ⟨run,rel⟩ := (deliver_iff qs).mp h
    obtain ⟨balance,seen⟩ := saw run
    rw [e,delta] at balance
    refine ⟨e ▸ rel,balance,?_⟩
    intro x hx
    apply seen
    rw [← Multiset.mem_coe,e]
    exact Multiset.mem_add.mpr (.inl (Multiset.mem_map.mpr ⟨_,hx,rfl⟩))
  · rintro ⟨rel,balance,live⟩
    let qs := reads.toList.map look ++ takes.toList.map spend
    have e : (↑qs : Multiset _) = batch reads takes := by
      simp only [qs,← Multiset.coe_add,← Multiset.map_coe,Multiset.coe_toList,batch]
    refine ⟨qs,e,(deliver_iff qs).mpr ⟨?_,e.symm ▸ rel⟩⟩
    apply (append _ _ _ _).mpr
    exact ⟨s,(looks _).mpr ⟨rfl,fun x hx => live (by simpa using hx)⟩,
      (spends _).mpr (by simpa using balance)⟩

/-- Every order works exactly when all the reads are still possible
after all the takes. No order has permission to invent a publication. -/
theorem every_order_iff (reads takes : Multiset X) :
    (∀ qs : List (Request X), ↑qs = batch reads takes → Deliver body qs s ys t) ↔
    Multiset.Rel body (batch reads takes) ys ∧ s = takes + t ∧ reads ⊆ t := by
  constructor
  · intro h
    let qs := takes.toList.map spend ++ reads.toList.map look
    have e : (↑qs : Multiset _) = batch reads takes := by
      simp only [qs,← Multiset.coe_add,← Multiset.map_coe,Multiset.coe_toList,batch]
      exact add_comm _ _
    obtain ⟨run,rel⟩ := (deliver_iff qs).mp (h qs e)
    obtain ⟨m,first,last⟩ := (append _ _ _ _).mp run
    obtain ⟨rfl,live⟩ := (looks _).mp last
    exact ⟨e ▸ rel,by simpa using (spends _).mp first,
      fun x hx => live x (by simpa using hx)⟩
  · rintro ⟨rel,balance,live⟩ qs e
    refine (deliver_iff qs).mpr ⟨?_,e.symm ▸ rel⟩
    have ready : ∀ x, look x ∈ qs → x ∈ t := by
      intro x hx
      apply live
      rw [← Multiset.mem_coe,e] at hx
      simpa [batch] using hx
    have run := enough qs ready
    rw [e,delta,← balance] at run
    exact run

/-- A read and take may share the same initial copy in one order.
The other order loses the read. Keep both receipts distinguishable. -/
theorem order_gap (x : X) :
    (∃ qs : List (Request X), ↑qs = batch {x} {x} ∧
      Deliver Eq qs {x} (batch {x} {x}) 0) ∧
    ¬ (∀ qs : List (Request X), ↑qs = batch {x} {x} →
      Deliver Eq qs {x} (batch {x} {x}) 0) := by
  rw [some_order_iff, every_order_iff]
  simp
  exact Multiset.rel_eq_refl

end Mettapedia.GSLT.Causality.ResourceInteraction.Request

namespace Mettapedia.GSLT.Causality.ResourceInteraction

/-- One consuming join at a fixed key. A row's class identifies its
column and key. The payload need not have decidable equality. -/
structure KeyedJoin (X K : Type*) where
  classify : X → K
  primary : K
  partner : K
  takePartner : Bool

namespace KeyedJoin

variable {X K : Type*} (j : KeyedJoin X K)

/-- Reserve both occurrences together. A read returns its copy.
The two operands may be equal, but their occurrences are distinct. -/
def claim (x y : X) : Boundary X :=
  ⟨{x} + {y}, if j.takePartner then 0 else {y}⟩

def Step (x y : X) (s t : Multiset X) : Prop :=
  j.classify x = j.primary ∧ j.classify y = j.partner ∧ (j.claim x y).Runs s t

/-- The selected payloads must be available again at publication. -/
theorem recheck [DecidableEq X] {x y : X} {s t : Multiset X}
    (selected : j.Step x y s t) (live : Multiset X) :
    (∃ next, j.Step x y live next) ↔ x ∈ live ∧ y ∈ live.erase x := by
  constructor
  · rintro ⟨_, _, _, rest, rfl, _⟩
    simp [claim]
  · rintro ⟨hx, hy⟩
    obtain ⟨xs, eq⟩ := Multiset.exists_cons_of_mem hx
    rw [eq, Multiset.erase_cons_head] at hy
    obtain ⟨ys, rfl⟩ := Multiset.exists_cons_of_mem hy
    exact ⟨_, selected.1, selected.2.1, ys, by simpa [claim] using eq, rfl⟩

/-- A run keeps the chosen partners. Stopping is justified by the
absence of a further pair, independently of any counting formula. -/
inductive Drain : Multiset X → List (X × X) → Multiset X → Prop
  | stop {s} : (¬ ∃ x y t, j.Step x y s t) → Drain s [] s
  | fire {s x y t ps u} : j.Step x y s t → Drain t ps u → Drain s ((x,y)::ps) u

variable [DecidableEq K]

def capacity (s : Multiset X) : Nat :=
  let a := (s.map j.classify).count j.primary
  let b := (s.map j.classify).count j.partner
  if j.primary = j.partner then
    if j.takePartner then a / 2 else a - 1
  else if j.takePartner then min a b else if b = 0 then 0 else a

theorem decreases {x y : X} {s t : Multiset X} (h : j.Step x y s t) :
    j.capacity s = j.capacity t + 1 := by
  obtain ⟨hx, hy, rest, rfl, rfl⟩ := h
  by_cases same : j.primary = j.partner <;> cases both : j.takePartner <;>
    simp [capacity, claim, hx, hy, both, same, Ne.symm]
  exact Nat.add_div_right _ (by decide : 0 < 2)

theorem enabled (s : Multiset X) :
    (∃ x y t, j.Step x y s t) ↔ 0 < j.capacity s := by
  constructor
  · rintro ⟨_, _, _, step⟩
    rw [j.decreases step]
    exact Nat.succ_pos _
  intro h
  have first : 0 < (s.map j.classify).count j.primary := by
    unfold capacity at h
    dsimp only at h
    split_ifs at h <;> omega
  obtain ⟨x, hx, key⟩ := Multiset.mem_map.mp (Multiset.count_pos.mp first)
  obtain ⟨xs, rfl⟩ := Multiset.exists_cons_of_mem hx
  have second : 0 < (xs.map j.classify).count j.partner := by
    by_cases same : j.primary = j.partner
    · simp only [capacity, Multiset.map_cons, Multiset.count_cons, key, same, ↓reduceIte] at h
      split_ifs at h <;> omega
    · simp only [capacity, Multiset.map_cons, Multiset.count_cons, key, same, Ne.symm same,
        ↓reduceIte] at h
      split_ifs at h <;> omega
  obtain ⟨y, hy, key'⟩ := Multiset.mem_map.mp (Multiset.count_pos.mp second)
  obtain ⟨ys, rfl⟩ := Multiset.exists_cons_of_mem hy
  exact ⟨x, y, _, key, key', ys, by simp [claim], rfl⟩

omit [DecidableEq K] in
theorem exists_drain (s : Multiset X) : ∃ ps t, j.Drain s ps t := by
  by_cases h : ∃ x y t, j.Step x y s t
  · obtain ⟨x, y, t, step⟩ := h
    obtain ⟨ps, u, rest⟩ := exists_drain t
    exact ⟨_, u, .fire step rest⟩
  · exact ⟨[], s, .stop h⟩
termination_by s.card
decreasing_by
  obtain ⟨_, _, m, rfl, rfl⟩ := step
  cases h : j.takePartner <;> simp [claim, h]

/-- Scheduling can change the partners and survivors. Every maximal
run in the fixed store performs exactly this many successful joins. -/
theorem drain_length {s t : Multiset X} {ps : List (X × X)} (h : j.Drain s ps t) :
    ps.length = j.capacity s := by
  induction h with
  | stop h => rw [j.enabled] at h; simp; omega
  | fire step _ ih => rw [List.length_cons, ih, j.decreases step]

end KeyedJoin
end Mettapedia.GSLT.Causality.ResourceInteraction
