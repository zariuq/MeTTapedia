module

public import Mettapedia.GSLT.Compilation.AnswerSearch.StratifiedCase

/-!
# Negative calls that lead back to the question

Fix the arguments of the calls. At a particular input the ordinary
clauses may have answered, failed exhaustively, or left exactly one
negative question to ask. Negation below is by completed search.
There is no choice of a stable model hidden in the search.

The bound counts successive questions, including the terminal one.
A path to an ordinary verdict decides the answer at exactly that depth.
A region closed under further negative questions has no finite decision,
even when it admits two distinct stable models.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.NegativeCalls

open Mettapedia.GSLT.Compilation.AnswerSearch
open Stream
open Hosting.Premises.CallReturn (Answers)

variable {Q : Type}

/-- At a leaf the Boolean records whether the fixed input succeeded.
A right injection asks for the absence of another input. -/
abbrev Net (Q : Type) := Q → Bool ⊕ Q

def rules (d : Net Q) : Definition Q Unit := fun i =>
  match d i with
  | .inl true => .give ()
  | .inl false => .fail
  | .inr j => .absent j (.give ())

inductive Verdict (d : Net Q) : Q → Bool → Nat → Prop where
  | direct {i b} : d i = .inl b → Verdict d i b 1
  | deny {i j b n} : d i = .inr j → Verdict d j b n → Verdict d i (!b) (n+1)

def follow (d : Net Q) : Nat → Q → Option Bool
  | 0, _ => none
  | n+1, i => match d i with
    | .inl b => some b
    | .inr j => (follow d n j).map (!·)

def producer : Option Bool → Producer Unit
  | none => .stop
  | some false => .nil
  | some true => .single ()

theorem run_exact (d : Net Q) (n : Nat) (i : Q) :
    run (compile (rules d)) n i = producer (follow d n i) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [run,compile,rules,follow]
    cases h : d i with
    | inl b => cases b <;> rfl
    | inr j =>
      change execute (run (compile (rules d)) n)
        (.collapse (.call j) fun b => if b.card = 0 then .quote () else .empty) =
          producer ((follow d n j).map (!·))
      rw [execute,execute,ih]
      rcases follow d n j with _ | (_|_) <;> rfl

theorem Verdict.enough {d : Net Q} {i : Q} {b : Bool} {k : Nat}
    (path : Verdict d i b k) {n : Nat} (room : k ≤ n) : follow d n i = some b := by
  induction path generalizing n with
  | direct e =>
    cases n with
    | zero => omega
    | succ n => simp [follow,e]
  | deny e _ ih =>
    cases n with
    | zero => omega
    | succ n => simp [follow,e,ih (Nat.le_of_succ_le_succ room)]

theorem steps (d : Net Q) (n : Nat) (i : Q) (b : Bool) :
    follow d n i = some b ↔ ∃ k ≤ n, Verdict d i b k := by
  refine ⟨?_,fun ⟨_,bound,path⟩ => path.enough bound⟩
  induction n generalizing i b with
  | zero => simp [follow]
  | succ n ih =>
    rw [follow]
    cases e : d i with
    | inl c =>
      intro hit
      obtain rfl : c = b := Option.some.inj hit
      exact ⟨1,by omega,.direct e⟩
    | inr j =>
      change (follow d n j).map (!·) = some b → _
      cases h : follow d n j with
      | none => simp
      | some v =>
        obtain ⟨k,le,path⟩ := ih j v h
        intro hit
        obtain rfl : (!v) = b := Option.some.inj hit
        exact ⟨k+1,Nat.succ_le_succ le,.deny e path⟩

theorem Verdict.unique {d : Net Q} {i : Q} {b c : Bool} {k n : Nat}
    (first : Verdict d i b k) (second : Verdict d i c n) : b = c ∧ k = n := by
  induction first generalizing c n with
  | direct e =>
    cases second with
    | direct h => exact ⟨Sum.inl.inj (e.symm.trans h),rfl⟩
    | deny h => cases e.symm.trans h
  | deny e _ ih =>
    cases second with
    | direct h => cases e.symm.trans h
    | deny h path =>
      obtain rfl := Sum.inr.inj (e.symm.trans h)
      obtain ⟨rfl,rfl⟩ := ih path
      exact ⟨rfl,rfl⟩

theorem Verdict.first {d : Net Q} {i : Q} {b : Bool} {k n : Nat}
    (path : Verdict d i b k) (short : n < k) : follow d n i = none := by
  cases h : follow d n i with
  | none => rfl
  | some v =>
    obtain ⟨_,_,other⟩ := (steps ..).mp h
    have := (path.unique other).2
    omega

def bag (b : Bool) : Multiset Unit := if b then {()} else ∅

theorem ends_iff (d : Net Q) (i : Q) (m : Multiset Unit) :
    (rules d).Ends .written i m ↔ ∃ b k, Verdict d i b k ∧ m = bag b := by
  rw [compiled_iff]
  constructor
  · rintro ⟨xs,n,h,rfl⟩
    rw [run_exact] at h
    cases e : follow d n i with
    | none => rw [e] at h; cases h
    | some b =>
      obtain ⟨k,_,v⟩ := (steps ..).mp e
      refine ⟨b,k,v,?_⟩
      rw [e] at h
      cases b <;> cases h <;> rfl
  · rintro ⟨b,k,v,rfl⟩
    refine ⟨if b then [()] else [],k,?_,?_⟩
    · rw [run_exact,v.enough le_rfl]
      cases b <;> rfl
    · cases b <;> rfl

/-- This includes an infinite sequence of different inputs, as well
as repetitions. It is local to the indicated set of questions. -/
theorem unresolved (d : Net Q) (zone : Q → Prop)
    (closed : ∀ i, zone i → ∃ j, d i = .inr j ∧ zone j) {i : Q} (here : zone i) :
    (∀ n, run (compile (rules d)) n i = .stop) ∧
    ∀ m, ¬ (rules d).Ends .written i m := by
  have wait (n : Nat) : run (compile (rules d)) n i = .stop := by
    rw [run_exact]
    suffices follow d n i = none by rw [this]; rfl
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      obtain ⟨j,e,h⟩ := closed i here
      simp [follow,e,ih h]
  refine ⟨wait,fun m h => ?_⟩
  obtain ⟨_,n,e,_⟩ := (compiled_iff ..).mp h
  rw [wait] at e
  cases e

/-- Without positive dependencies the reduct has constant consequence
operator, so these equations characterize stability completely. -/
theorem stable_iff (d : Net Q) (M : Answers Q Unit) :
    Stratified.Stable (rules d) M ↔
      ∀ i, M i () ↔ match d i with
        | .inl b => b = true
        | .inr j => ¬ M j () := by
  have fixed (i : Q) : Stratified.reduct (rules d) M i () ↔
      match d i with
        | .inl b => b = true
        | .inr j => ¬ M j () := by
    rw [Stratified.reduct_iff]
    rcases h : d i with (_|_) | j <;> simp [rules,h,Stratified.fires]
    exact ⟨fun no => no (),fun no x => by cases x; exact no⟩
  constructor
  · intro hm i
    exact (iff_of_eq (congrFun (congrFun hm i) ())).trans (fixed i)
  · intro eq
    funext i v
    cases v
    exact propext ((eq i).trans (fixed i).symm)

theorem no_self_model (d : Net Q) {i : Q} (h : d i = .inr i) (M : Answers Q Unit) :
    ¬ Stratified.Stable (rules d) M := by
  intro stable
  have p := (stable_iff d M).mp stable i
  rw [h] at p
  exact iff_not_self p

namespace Controls

/-- Left inputs are neighbours with an ordinary verdict. On the right
each question acquires its negative rule independently. -/
abbrev Query := Bool ⊕ Bool

def joined (enabled : Bool → Bool) : Net Query
  | .inl b => .inl b
  | .inr side => if enabled side then .inr (.inr (!side)) else .inl false

abbrev circle := joined (fun _ => true)

theorem separate (side : Bool) :
    (rules (joined (· == side))).Ends .written (.inr side) {()} ∧
    (rules (joined (· == side))).Ends .written (.inr (!side)) ∅ := by
  have zero : Verdict (joined (· == side)) (.inr (!side)) false 1 :=
    .direct (by cases side <;> rfl)
  exact ⟨(ends_iff ..).mpr ⟨true,2,.deny (b := false) (by cases side <;> rfl) zero,rfl⟩,
    (ends_iff ..).mpr ⟨false,1,zero,rfl⟩⟩

theorem together (b : Bool) :
    (∀ n, run (compile (rules circle)) n (.inr b) = .stop) ∧
    (∀ m, ¬ (rules circle).Ends .written (.inr b) m) ∧
    (rules circle).Ends .written (.inl b) (bag b) := by
  have closed (i : Query) (inside : ∃ v, i = .inr v) :
      ∃ j, circle i = .inr j ∧ ∃ v, j = .inr v := by
    obtain ⟨v,rfl⟩ := inside
    exact ⟨.inr (!v),rfl,_,rfl⟩
  have wait := unresolved circle (fun i => ∃ v, i = .inr v) closed ⟨b,rfl⟩
  exact ⟨wait.1,wait.2,(ends_iff ..).mpr ⟨b,1,.direct rfl,rfl⟩⟩

def choice (v : Bool) : Answers Query Unit
  | .inl b, _ => b = true
  | .inr b, _ => b = v

theorem two_models (M : Answers Query Unit) :
    Stratified.Stable (rules circle) M ↔ M = choice true ∨ M = choice false := by
  classical
  rw [stable_iff]
  constructor
  · intro h
    have left (b : Bool) : M (.inl b) () ↔ b = true := h (.inl b)
    have right : M (.inr false) () ↔ ¬ M (.inr true) () := h (.inr false)
    by_cases given : M (.inr true) ()
    · left
      funext i v
      cases v
      rcases i with b | (_|_)
      · exact propext (left b)
      · simp [choice,right,given]
      · simp [choice,given]
    · right
      funext i v
      cases v
      rcases i with b | (_|_)
      · exact propext (left b)
      · simp [choice,right,given]
      · simp [choice,given]
  · rintro (rfl|rfl) ((_ | _) | (_ | _)) <;>
      simp [circle,joined,choice]

end Controls

end Mettapedia.GSLT.Compilation.BottomUp.NegativeCalls
