module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedOnlineBackward
public import Mettapedia.GSLT.Compilation.Correctness.DerivedOnlineAlternatives

/-!
# Cost of deciding and preparing a translation

Count checks of a next input against a table row and checks of a
candidate answer against a table row. Sorting, word comparisons,
reading the evidence, and later execution are separate costs.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace Backward

/-- Count a full table scan, including inconclusive or refused rows. -/
def scan {α β : Type} (check : α → Option β) : List α → List β × ℕ
  | [] => ([],0)
  | p :: ps =>
    let tail := scan check ps
    match check p with
    | none => (tail.1,tail.2+1)
    | some v => (v :: tail.1,tail.2+1)

theorem scanned {α β : Type} (check : α → Option β) (ps : List α) :
    scan check ps = (ps.filterMap check,ps.length) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => cases h : check p <;> simp [scan,ih,h]

variable (f : State A → State B) (t : Table A B)

/-- A state fails immediately when the first unsatisfied challenge
is encountered. All rows visited before that point are charged. -/
def checkReplies (w : Table A B) (xs ys : List Event) : List (Firing A) → Bool × ℕ
  | [] => (true,0)
  | e :: es =>
    let replies := scan (continueAt f xs ys e) w
    if replies.1.isEmpty then (false,replies.2)
    else
      let tail := checkReplies w xs ys es
      (tail.1,replies.2 + tail.2)

theorem replies (w : Table A B) (xs ys : List Event) (es : List (Firing A)) :
    (checkReplies f w xs ys es).1 = es.all (fun e => !(responses w f xs ys e).isEmpty) ∧
    (checkReplies f w xs ys es).2 ≤ es.length * w.length := by
  induction es with
  | nil => simp [checkReplies]
  | cons e es ih =>
    cases h : (w.filterMap (continueAt f xs ys e)).isEmpty <;>
      simp only [checkReplies,List.all_cons,scanned,h,responses,List.length_cons,Nat.succ_mul,
        Bool.not_true,Bool.not_false,Bool.false_and,Bool.true_and,ite_true,ite_false,
        Bool.false_eq_true,ih.1,true_and] <;> omega

def test (w : Table A B) (xs ys : List Event) :=
  let requests := scan (fun z : Pair A B => following xs (authentic z.1.block.val)) t
  let pass := checkReplies f w xs ys requests.1
  (pass.1,requests.2 + pass.2)

def budget (t : Table A B) := t.length * (t.length + 1)

theorem test_spec (w : Table A B) (bound : w.length ≤ t.length) (xs ys : List Event) :
    (test f t w xs ys).1 = ready t w f xs ys ∧ (test f t w xs ys).2 ≤ budget t := by
  obtain ⟨answers,cost⟩ := replies f w xs ys (challenges t xs)
  have size : (challenges t xs).length ≤ t.length := List.length_filterMap_le _ _
  rw [test,scanned]
  refine ⟨answers,?_⟩
  change t.length + (checkReplies f w xs ys (challenges t xs)).2 ≤ _
  rw [budget,Nat.mul_succ,Nat.add_comm]
  exact Nat.add_le_add_right (cost.trans (Nat.mul_le_mul size bound)) _

def fold : Table A B → Table A B × ℕ
  | [] => ([],0)
  | z :: l =>
    let r := fold l
    let pass := test f t r.1 (word z.1.block.val) (word z.2.block.val)
    (if pass.1 then z :: r.1 else r.1,r.2 + pass.2)

theorem fold_spec (l : Table A B) (le : l.length ≤ t.length) :
    (fold f t l).1 = process f t l ∧ (fold f t l).2 ≤ l.length * budget t := by
  induction l with
  | nil => simp [fold,process]
  | cons z zs ih =>
    have bound : zs.length ≤ t.length := Nat.le_trans (Nat.le_succ _) le
    obtain ⟨eq,small⟩ := ih bound
    have size := le_trans (portion f t zs).length_le bound
    obtain ⟨pass,work⟩ := test_spec f t _ size (word z.1.block.val) (word z.2.block.val)
    simp only [fold,process,usable,eq,pass,List.length_cons,Nat.succ_mul]
    exact ⟨rfl,Nat.add_le_add small work⟩

/-- One measured pass, plus the test at the empty prefix. -/
def prepare :=
  let remain := fold f t (ordered t)
  let start := test f t remain.1 [] []
  (if start.1 then some (machine (first f remain.1)) else none,remain.2 + start.2)

theorem prepare_spec :
    (prepare f t).1 =
      (if ready t (result f t) f [] [] then some (machine (first f (result f t))) else none) ∧
    (prepare f t).2 ≤ (t.length + 1) * (t.length * (t.length + 1)) := by
  have n : (ordered t).length = t.length := List.length_mergeSort _
  obtain ⟨folded,small⟩ := fold_spec f t _ n.le
  obtain ⟨start,work⟩ := test_spec f t _ ((portion f t (ordered t)).length_le.trans n.le) [] []
  simp only [prepare,folded,start,result,Nat.succ_mul]
  rw [n] at small
  exact ⟨rfl,Nat.add_le_add small work⟩

theorem computed (p : History A) (q : History B) :
    allows (result f t) p q ↔ viable (allows t) f p q :=
  (equivalent f t p q).trans (survivors_iff f t p q)

theorem complete_test :
    ready t (result f t) f [] [] = true ↔ ∃ u : Controller A B f, Selects (allows t) u := by
  have eq : allows (result f t) = viable (allows t) f := by
    funext p q
    exact propext (computed f t p q)
  rw [ready_iff,eq,at_start]

theorem decision :
    ((prepare f t).1 = none ↔ ¬ ∃ u : Controller A B f, Selects (allows t) u) ∧
    (∀ u, (prepare f t).1 = some u → Selects (allows t) u) ∧
    (prepare f t).2 ≤ (t.length + 1) * (t.length * (t.length + 1)) := by
  obtain ⟨computed,cost⟩ := prepare_spec f t
  refine ⟨?_,?_,cost⟩
  · rw [computed,← complete_test]
    split <;> simp_all
  · intro u emitted
    rw [computed] at emitted
    split at emitted
    · rename_i h
      cases emitted
      exact (first_resolves f t (stable f t) ((ready_iff ..).mp h)).selects
        (Or.inl rfl) (fun _ => (stable f t).safe)
    · contradiction

end Backward

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online
