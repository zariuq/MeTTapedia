module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedOnlineAlternatives

/-!
# When all finite horizons give an unbounded strategy

A different answer can be used at every finite horizon. If a fixed
input history has only finitely many allowed receiving histories,
some answer continues to work at all depths.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

/-- Finitely many complete outputs for each input. There is no
uniform bound and no finiteness assumption on the next inputs. -/
def FiniteReplies (R : RelationAt A B) :=
  ∀ p, ∃ l : List (History B), ∀ q, R p q → q ∈ l

theorem finite_table (t : Table A B) : FiniteReplies (allows t) :=
  fun _ => ⟨t.map Prod.snd,fun _ yes => List.mem_map.mpr ⟨_,yes,rfl⟩⟩

private theorem finite_choice {α : Type} (l : List α) (P : ℕ → α → Prop)
    (earlier : ∀ i j, i ≤ j → ∀ a, P j a → P i a)
    (existsAt : ∀ i, ∃ a ∈ l, P i a) :
    ∃ a ∈ l, ∀ i, P i a := by
  induction l with
  | nil => obtain ⟨_,m,_⟩ := existsAt 0; cases m
  | cons a xs ih =>
    by_cases h : ∀ i, P i a
    · exact ⟨a,List.mem_cons_self,h⟩
    obtain ⟨m,excluded⟩ := not_forall.mp h
    have tail (i : ℕ) : ∃ b ∈ xs, P i b := by
      obtain ⟨b,inList,good⟩ := existsAt (max m i)
      rcases List.mem_cons.mp inList with rfl | mem
      · exact False.elim (excluded (earlier _ _ (le_max_left ..) _ good))
      · exact ⟨b,mem,earlier _ _ (le_max_right ..) b good⟩
    obtain ⟨b,mem,all⟩ := ih tail
    exact ⟨b,List.mem_cons_of_mem _ mem,all⟩

variable (R : RelationAt A B) (f : State A → State B)

/-- A bound on future input challenges, not an upper bound on the
size of a proof block or on the work done by any service. -/
def depth : ℕ → RelationAt A B
  | 0 => R
  | n+1 => fun p q => R p q ∧ Ready R (depth n) f (word p.block.val) (word q.block.val)

theorem depth_le (i j : ℕ) (le : i ≤ j) :
    ∀ p q, depth R f j p q → depth R f i p q := by
  have retreat (n : ℕ) : ∀ p q, depth R f (n+1) p q → depth R f n p q := by
    induction n with
    | zero => exact fun _ _ h => h.1
    | succ n ih => exact fun _ _ h => ⟨h.1,h.2.enlarge ih⟩
  induction le with
  | refl => exact fun _ _ => id
  | step h ih => exact fun _ _ yes => ih _ _ (retreat _ _ _ yes)

theorem depth_of_closed {W : RelationAt A B} (h : Closed R W f) (n : ℕ) :
    ∀ p q, W p q → depth R f n p q := by
  induction n with
  | zero => exact h.allowed
  | succ n ih => exact fun p q yes => ⟨h.allowed _ _ yes,(h.forward p q yes).enlarge ih⟩

def always (p : History A) (q : History B) := ∀ n, depth R f n p q

theorem ready_limit (fin : FiniteReplies R) {xs ys}
    (h : ∀ n, Ready R (depth R f n) f xs ys) : Ready R (always R f) f xs ys := by
  intro e need
  obtain ⟨_,p,_,_,hp,_⟩ := h 0 e need
  obtain ⟨l,cover⟩ := fin p
  let possible := fun q : History B => ∃ b : Output f e, word q.block.val = ys ++ word b.val
  let P := fun n q => depth R f n p q ∧ possible q
  have down : ∀ i j, i ≤ j → ∀ q, P j q → P i q :=
    fun i j le q a => ⟨depth_le R f i j le p q a.1,a.2⟩
  have someAt (n : ℕ) : ∃ q ∈ l, P n q := by
    obtain ⟨b,p',q,ok,eq,reply⟩ := h n e need
    obtain rfl := same_history p p' (hp.trans eq.symm)
    exact ⟨q,cover q (depth_le R f 0 n (Nat.zero_le n) _ _ ok),ok,b,reply⟩
  obtain ⟨q,_,all⟩ := finite_choice l P down someAt
  obtain ⟨b,reply⟩ := (all 0).2
  exact ⟨b,p,q,fun n => (all n).1,hp,reply⟩

theorem at_all_depths (fin : FiniteReplies R) : Closed R (always R f) f :=
  ⟨fun _ _ h => h 0,fun _ _ h => ready_limit R f fin (fun n => (h (n+1)).2)⟩

theorem viable_iff (fin : FiniteReplies R) (p : History A) (q : History B) :
    viable R f p q ↔ ∀ n, depth R f n p q := by
  constructor
  · rintro ⟨W,h,allowed⟩ n
    exact depth_of_closed R f h n p q allowed
  exact fun h => ⟨_,at_all_depths R f fin,h⟩

theorem compact (fin : FiniteReplies R) :
    (∃ u : Controller A B f, Selects R u) ↔
      ∀ n, Ready R (depth R f n) f [] [] := by
  rw [closed_iff]
  constructor
  · rintro ⟨W,h,ok⟩ n
    exact ok.enlarge (depth_of_closed R f h n)
  · intro h
    exact ⟨_,at_all_depths R f fin,ready_limit R f fin h⟩

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online
