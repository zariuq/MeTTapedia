module

public import Mettapedia.GSLT.Coordination.ReplySlot
public import Mathlib.Data.Multiset.MapFold

/-!
# Who owns a validation?

A validator reads a question, works outside the desk and returns with
an answer. The desk checks its one ticket against the current revision.
Can another call have replaced the ticket in the meantime?

The argument of a job identifies a request, including its answer. A
worker may have many requests. The desk uses one label for publishing
and a possibly finer one for withdrawal. A constant publication label
lets any worker use the ticket. A serialized desk refuses to begin a
second request until the ticket is returned.

The alternative with no desk is the checked single right in `ReplySlot`.
It keeps the revision with the pending work. Here we also allow workers
to withdraw and to start only while the right is free.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.ReplySlot.Tickets

variable {A K W : Type*}

structure Desk (A : Type*) where
  room : Room A
  slot : Option (A × ℕ)

def init (jobs : Multiset A) (edits : ℕ) : Desk A := ⟨begin jobs edits,none⟩

/-- Only beginning a check can issue a ticket. With overlap enabled,
replacing a ticket leaves the earlier worker running. -/
inductive Move (overlap : Bool) (label : A → K) (worker : A → W) :
    Desk A → Desk A → Prop
  | start {n k w r j a slot} (available : slot = none ∨ overlap = true) :
    Move overlap label worker ⟨⟨n,k,true,a ::ₘ w,r,j⟩,slot⟩
      ⟨⟨n,k,true,w,(a,n) ::ₘ r,j⟩,some (a,n)⟩
  | edit {n k b w r j slot} :
    Move overlap label worker ⟨⟨n,k+1,b,w,r,j⟩,slot⟩ ⟨⟨n+1,k,b,w,r,j⟩,slot⟩
  | withdraw {n k b w r j a m u z} (owner : worker a = worker u) :
    Move overlap label worker ⟨⟨n,k,b,w,(a,m) ::ₘ r,j⟩,some (u,z)⟩
      ⟨⟨n,k,b,w,r,j⟩,none⟩
  | publish {n k w r j a m u} (agrees : label a = label u) :
    Move overlap label worker ⟨⟨n,k,true,w,(a,m) ::ₘ r,j⟩,some (u,n)⟩
      ⟨⟨n,k,false,w,r,⟨a,m,n⟩ :: j⟩,none⟩

abbrev Path (overlap : Bool) (label : A → K) (worker : A → W) :=
  Relation.ReflTransGen (Move overlap label worker)

variable {ov : Bool} {tag : A → K} {owner : A → W} {s t : Desk A}
    {jobs : Multiset A} {edits : ℕ}

/-- A live ticket always names a live request, even with replacement. -/
def covered (x : Desk A) := ∀ p, x.slot = some p → p ∈ x.room.ready

theorem coverage (path : Path ov tag owner (init jobs edits) t) : covered t := by
  induction path with
  | refl => simp [covered, init]
  | tail _ step ih =>
    cases step with
    | edit => exact ih
    | start => simp [covered]
    | withdraw | publish => simp [covered]

/-- At a serial desk every outstanding request is the one in the slot. -/
def serial (x : Desk A) :=
  x.room.ready = match x.slot with | none => 0 | some p => {p}

theorem serially (path : Path false tag owner (init jobs edits) t) : serial t := by
  induction path with
  | refl => simp [serial,init,begin]
  | tail _ step ih =>
    cases step with
    | edit => exact ih
    | start available =>
      obtain rfl := available.resolve_right Bool.false_ne_true
      simp [serial] at ih ⊢
      rw [ih]
      rfl
    | withdraw | publish =>
      simp only [serial] at ih ⊢
      have count := congrArg Multiset.card ih
      simpa using count

def unclaimed (x : Desk A) := x.room.waiting + x.room.ready.map Prod.fst

theorem distinct (pool : jobs.Nodup) (path : Path ov tag owner (init jobs edits) t) :
    (unclaimed t).Nodup := by
  induction path with
  | refl => simpa [init,begin,unclaimed]
  | tail _ step ih =>
    cases step with
    | edit => exact ih
    | start => simpa [unclaimed] using ih
    | withdraw | publish =>
      simp only [unclaimed, Multiset.map_cons, Multiset.add_cons] at ih
      exact ih.of_cons


/-- Distinguishing the requests forces a successful validation to use
the revision seen by its own request. -/
theorem valid_ticket (safe : ov = false ∨ (jobs.Nodup ∧ Function.Injective tag))
    {n k w r j a m u}
    (path : Path ov tag owner (init jobs edits)
      ⟨⟨n,k,true,w,(a,m) ::ₘ r,j⟩,some (u,n)⟩)
    (agrees : tag a = tag u) : m = n := by
  rcases safe with h | ⟨pool,h⟩
  · subst ov
    have e := serially path
    simp only [serial] at e
    have eq := Multiset.mem_singleton.mp (e ▸ Multiset.mem_cons_self (a,m) r :
      (a,m) ∈ ({(u,n)} : Multiset (A × ℕ)))
    exact congrArg Prod.snd eq
  · have eq := h agrees
    subst u
    have live : (a,n) ∈ (a,m) ::ₘ r := coverage path _ rfl
    rcases Multiset.mem_cons.mp live with e | e
    · exact congrArg Prod.snd e.symm
    · have huniq := distinct pool path
      simp only [unclaimed, Multiset.map_cons, Multiset.add_cons] at huniq
      exact (huniq.notMem (Multiset.mem_add.mpr
        (.inr (Multiset.mem_map_of_mem Prod.fst e)))).elim

theorem fresh (safe : ov = false ∨ (jobs.Nodup ∧ Function.Injective tag))
    (path : Path ov tag owner (init jobs edits) t) : Fresh t.room := by
  induction path with
  | refl => simp [Fresh,init,begin]
  | tail previous step ih =>
    cases step with
    | edit | start | withdraw => exact ih
    | publish eq =>
      intro e he
      rcases List.mem_cons.mp he with rfl | old
      · exact valid_ticket safe previous eq
      · exact ih _ old

/-- After a publication, neither fresh work nor a fresh ticket can
restore the consumed right. -/
theorem one (path : Path ov tag owner (init jobs edits) t) : rights t.room = 1 := by
  induction path with
  | refl => rfl
  | tail _ step ih =>
    cases step with
    | edit | start | withdraw => exact ih
    | publish => simpa [rights] using ih

/-- Every desk action uses one unit. A request still to begin accounts
for two units. Reading spends one, and publishing or withdrawing spends
the second. A blocked request keeps its last unit. -/
def left (x : Desk A) :=
  x.room.changes + 2 * x.room.waiting.card + x.room.ready.card

theorem one_step (step : Move ov tag owner s t) : left s = left t + 1 := by
  cases step <;> simp [left] <;> omega

/-- Progress so far pays for the completed edits and outstanding reads. -/
theorem paid (path : Path ov tag owner (init jobs edits) t) :
    t.room.current + t.room.ready.card + left t ≤ left (init jobs edits) := by
  induction path with
  | refl => simp [init,begin,left]
  | @tail x y previous step ih =>
    rw [one_step step] at ih
    cases step <;> simp only [Multiset.card_cons] at ih ⊢ <;> omega

theorem saw_earlier (path : Path ov tag owner (init jobs edits) t) :
    ∀ p ∈ t.room.ready, p.2 ≤ t.room.current := by
  induction path with
  | refl => simp [init,begin]
  | tail _ step ih =>
    cases step with
    | edit =>
      intro p hp
      exact Nat.le_succ_of_le (ih p hp)
    | start =>
      intro p hp
      rcases Multiset.mem_cons.mp hp with rfl | old
      · exact le_rfl
      · exact ih p old
    | withdraw | publish =>
      intro p hp
      exact ih p (Multiset.mem_cons_of_mem hp)


/-- A stale publication requires two
reads, one correction and a publication to see a stale entry. -/
theorem four_required (path : Path ov tag owner (init jobs edits) t)
    (late : ¬ Fresh t.room) :
    left t + 4 ≤ left (init jobs edits) := by
  induction path with
  | refl => exact (late (by simp [Fresh,init,begin])).elim
  | @tail x y previous step ih =>
    by_cases earlier : Fresh x.room
    · have hcov := coverage previous
      have costs := paid previous
      have seen := saw_earlier previous
      have pays := one_step step
      cases step with
      | edit | start | withdraw => exact (late earlier).elim
      | @publish n k w r j a m u agrees =>
        have different : m ≠ n := by
          intro h
          apply late
          intro e he
          rcases List.mem_cons.mp he with rfl | old
          · exact h
          · exact earlier _ old
        have first : m ≤ n := seen (a,m) (Multiset.mem_cons_self ..)
        have second : (u,n) ∈ (a,m) ::ₘ r := hcov _ rfl
        have other := (Multiset.mem_cons.mp second).resolve_left
          (fun e => different (congrArg Prod.snd e.symm))
        have extra := Multiset.card_pos_iff_exists_mem.mpr ⟨_,other⟩
        simp only [Multiset.card_cons] at costs
        omega
    · specialize ih earlier
      rw [one_step step] at ih
      omega

/-- Two validations with the same label suffice. One correction
separates the two reads. The earlier reply uses the later ticket. -/
theorem crossed {a b : A} (agree : tag a = tag b) (owner : A → W) :
    ∃ t, Path true tag owner (init {a,b} 1) t ∧ ¬ Fresh t.room ∧
      left (init {a,b} 1) = left t + 4 := by
  have p : Path true tag owner (init {a,b} 1)
      ⟨⟨0,1,true,{b},{(a,0)},[]⟩,some (a,0)⟩ := by
    exact .single (.start (.inl rfl))
  have q := (p.tail .edit).tail (.start (.inr rfl))
  have r : Path true tag owner (init {a,b} 1)
      ⟨⟨1,0,true,0,(a,0) ::ₘ (b,1) ::ₘ 0,[]⟩,some (b,1)⟩ := by
    rw [Multiset.cons_swap]
    exact q
  exact ⟨_,r.tail (.publish agree),fun fresh => Nat.zero_ne_one (fresh ⟨a,0,1⟩ (by simp)),
    by simp [init,begin,left]⟩

/-- A desk may use a single shared label when reads are serialized.
With overlapping validations it must distinguish requests, including
two requests made by the very same worker. -/
theorem safe_iff (ov : Bool) (tag : A → K) (owner : A → W) :
    (∀ jobs : Multiset A, jobs.Nodup → ∀ edits t,
      Path ov tag owner (init jobs edits) t → Fresh t.room) ↔
      ov = false ∨ Function.Injective tag := by
  refine ⟨?_,fun safe _ pool _ _ path => fresh (safe.imp_right (fun inj => ⟨pool,inj⟩)) path⟩
  intro valid
  cases ov
  · exact .inl rfl
  · right
    intro a b same
    by_contra diff
    obtain ⟨t,path,late,_⟩ := crossed same owner
    exact late (valid {a,b} (by simp [diff]) 1 t path)

/-- Reusing the request identity itself invalidates the distinctness
assumption, even with exact comparison of those identities. -/
theorem duplicate (a : A) (tag : A → K) (owner : A → W) :
    ∃ t, Path true tag owner (init {a,a} 1) t ∧ ¬ Fresh t.room := by
  obtain ⟨t,r,h,_⟩ := crossed (tag := tag) (a := a) rfl owner
  exact ⟨t,r,h⟩

end Mettapedia.GSLT.Coordination.ReplySlot.Tickets
