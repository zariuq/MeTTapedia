module

public import Mettapedia.GSLT.Coordination.ValidationTickets

/-!
# Each check keeps its revision

A worker may withdraw independently of other workers. Publication
compares its saved revision and consumes the one right in one step.
Forgetting the desk ticket simulates every safe desk execution. The
converse fails, even with exact comparison of request identities.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.ReplySlot.Carried

variable {A K W : Type*}

/-- The checked single right with withdrawal. New work requires a
free right. A worker need not ask anyone else before withdrawing. -/
inductive Move : Room A → Room A → Prop
  | check {s t} (step : Step ⟨true,false⟩ s t)
      (live : t.waiting.card < s.waiting.card → s.free = true) : Move s t
  | withdraw {n k b w r j p} : Move ⟨n,k,b,w,p ::ₘ r,j⟩ ⟨n,k,b,w,r,j⟩

abbrev Path := Relation.ReflTransGen (@Move A)

variable {s : Room A} {jobs : Multiset A} {edits : ℕ}

theorem fresh_once (path : Path (begin jobs edits) s) :
    Fresh s ∧ rights s = 1 := by
  induction path with
  | refl => exact ⟨by simp [Fresh,begin],rfl⟩
  | tail _ step ih =>
    cases step with
    | withdraw => exact ih
    | check one _ =>
      exact ⟨freshness rfl (.single one) ih.1,
        (one_budget rfl (.single one)).trans ih.2⟩

/-- An eligible pending request can publish regardless of the labels,
contents and number of the other outstanding requests. -/
theorem progress (n k : ℕ) (waiting : Multiset A) (other : Multiset (A × ℕ))
    (journal : List (Entry A)) (a : A) :
    Move ⟨n,k,true,waiting,(a,n) ::ₘ other,journal⟩
         ⟨n,k,false,waiting,other,⟨a,n,n⟩ :: journal⟩ :=
  .check (.publish (fun _ => rfl)) (fun _ => rfl)

/-- Forget the desk. A serial desk is safe even if a job occurs twice.
An overlapping desk with distinct request identifiers must preserve
those distinctions at validation. -/
theorem project {ov : Bool} {tag : A → K} {owner : A → W} {t : Tickets.Desk A}
    (safe : ov = false ∨ (jobs.Nodup ∧ Function.Injective tag))
    (path : Tickets.Path ov tag owner (Tickets.init jobs edits) t) :
    Path (begin jobs edits) t.room := by
  induction path with
  | refl => exact .refl
  | tail previous step ih =>
    apply ih.tail
    cases step with
    | start => exact .check .start (fun _ => rfl)
    | @edit _ _ b _ _ _ _ => cases b <;> exact .check .revise (by simp)
    | withdraw => exact .withdraw
    | publish agrees =>
      exact .check (.publish (fun _ => Tickets.valid_ticket safe previous agrees)) (fun _ => rfl)

theorem no_action {x y : Tickets.Desk A} {ov : Bool} {tag : A → K} {owner : A → W}
    (empty : x.room.waiting = 0) (fixed : x.room.changes = 0) (vacant : x.slot = none) :
    ¬ Tickets.Move ov tag owner x y := by
  intro step
  cases step <;> simp_all

/-- A second check replaces the first ticket and then withdraws.
The old answer is current and the right is free. The desk has no
move left, while the carried protocol can publish immediately. -/
theorem stranded (a b : A) (tag : A → K) (owner : A → W) :
    ∃ t, Tickets.Path true tag owner (Tickets.init {a,b} 0) t ∧
      (∀ u, ¬ Tickets.Move true tag owner t u) ∧
      Path (begin {a,b} 0) t.room ∧
      Move t.room ⟨0,0,false,0,0,[⟨a,0,0⟩]⟩ := by
  have p : Tickets.Path true tag owner (Tickets.init {a,b} 0)
      ⟨⟨0,0,true,{b},{(a,0)},[]⟩,some (a,0)⟩ := .single (.start (.inl rfl))
  have q := (p.tail (.start (.inr rfl))).tail (.withdraw rfl)
  refine ⟨_,q,?_,?_,progress ..⟩
  · exact fun _ => no_action rfl rfl rfl
  · have first : Path (begin {a,b} 0) ⟨0,0,true,{b},{(a,0)},[]⟩ :=
      .single (.check .start (fun _ => rfl))
    exact (first.tail (.check .start (fun _ => rfl))).tail .withdraw

end Mettapedia.GSLT.Coordination.ReplySlot.Carried
