module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedOnlineGrowing
public import Mettapedia.GSLT.Compilation.Correctness.DerivedOnlineLimitChoices

/-!
# A choice that first becomes sustainable at the limit

There are just two replies for each required input at the limit. The
permission to delay by one retry keeps being extended to a longer
input, always one short of the newest demand. It is sustainable at the
union even though no finite-stage strategy could choose it initially.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace Wait.Lag

open Prefixes.Growth (Together limit)

/-- There are two service modes. At stage m immediate arrival
is permitted for n ≤ m. A single retry has been approved for
n+1 ≤ m. There is always one last input still awaiting approval. -/
def D (m : ℕ) (p q : History machineStage) :=
  ∃ k n, k ≤ 1 ∧ k+n ≤ m ∧ p = start n ∧ q = job k n

theorem growing {i j : ℕ} (le : i ≤ j) : Directed.Below D i j := by
  rintro _ _ ⟨k,n,mode,h,rfl,rfl⟩
  exact ⟨k,n,mode,h.trans le,rfl,rfl⟩

theorem directed : Together D :=
  fun i j => ⟨max i j,growing (le_max_left ..),growing (le_max_right ..)⟩

theorem finite (m : ℕ) : FiniteReplies (D m) :=
  fun _ => ⟨(List.range (m+1)).flatMap (fun n => [job 0 n,job 1 n]),by
    rintro _ ⟨k,n,le,size,rfl,rfl⟩
    refine List.mem_flatMap.mpr ⟨n,List.mem_range.mpr (by omega),?_⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp le with rfl|rfl <;> simp⟩

theorem in_union (p q : History machineStage) :
    limit D p q ↔ ∃ k n, k ≤ 1 ∧ p = start n ∧ q = job k n := by
  constructor
  · rintro ⟨_,k,n,h,_,rfl,rfl⟩;exact ⟨k,n,h,rfl,rfl⟩
  · rintro ⟨k,n,h,rfl,rfl⟩;exact ⟨k+n,k,n,h,le_rfl,rfl,rfl⟩

theorem bounded_replies : FiniteReplies (limit D) := by
  intro p
  let i := (word p.block.val).length - 1
  refine ⟨[job 0 i,job 1 i],?_⟩
  intro q h
  obtain ⟨k,n,bound,rfl,rfl⟩ := (in_union ..).mp h
  have eq : i = n := by unfold i;rw [length];omega
  rw [eq]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bound with rfl|rfl <;> simp

/-- A fixed response mode is a strategy whenever all demanded inputs
permit it. -/
theorem service (R : RelationAt machineStage machineStage)
    (mode : ℕ) (legal : ℕ → Prop) (zero : legal 0)
    (domain : ∀ p q, R p q → ∃ n, legal n ∧ p = start n)
    (allowed : ∀ n, legal n → R (start n) (job mode n))
    (short : ∀ n j, n < j → legal j → legal (n+1)) :
    ∃ u : Controller machineStage machineStage here, Selects R u ∧
      u.image (start 0) = some (job mode 0) := by
  let W : RelationAt machineStage machineStage :=
    fun p q => ∃ n, legal n ∧ p = start n ∧ q = job mode n
  have can : Closed R W here := by
    constructor
    · rintro p q ⟨n,h,rfl,rfl⟩;exact allowed n h
    · rintro p q ⟨n,_,rfl,rfl⟩ e ⟨x,y,h,pre⟩
      obtain ⟨j,l,rfl⟩ := domain _ _ h
      obtain ⟨rfl,long⟩ := next_forced (i := n) (j := j) (e := e) pre
      exact ⟨later,_,_,⟨_,short n j long l,rfl,rfl⟩,more 0 n,more mode n⟩
  have go : Ready R W here [] [] := by
    rintro e ⟨x,y,h,pre⟩
    obtain ⟨j,_,rfl⟩ := domain _ _ h
    obtain ⟨tail,eq⟩ := pre
    rw [exact_word] at eq
    have same : e = enter := Subtype.ext (List.cons.inj eq).1
    subst e
    exact ⟨initial mode,_,_,⟨0,zero,rfl,rfl⟩,rfl,rfl⟩
  let rs : List (Row here) := [⟨enter,initial mode⟩]
  have fit : Segments (start 0) (job mode 0) rs :=
    ⟨rfl,rfl,rfl,by simp [rs,target,initial]; rfl⟩
  have yes : Licensed W rs := by
    intro us pre p q seg
    have length := pre.length_le
    change us.length ≤ 1 at length
    have pos := nonempty_word p.block
    rw [← seg.2.2.1,source,List.length_map] at pos
    have eq := pre.eq_of_length (show us.length = 1 by omega)
    rw [eq] at seg
    have left := same_history p (start 0) (seg.2.2.1.symm.trans fit.2.2.1)
    have right := same_history q (job mode 0) (seg.2.2.2.symm.trans fit.2.2.2)
    exact ⟨0,zero,left,right⟩
  have choice := general here W
  exact ⟨_,choice.implements rs can go,choice.exact fit yes⟩

theorem immediate (m : ℕ) : admitted (D m) here (start 0) (job 0 0) := by
  refine service (D m) 0 (· ≤ m) (Nat.zero_le m) ?_ ?_ ?_
  · rintro p q ⟨k,n,_,len,rfl,rfl⟩;exact ⟨n,by omega,rfl⟩
  · exact fun n h => ⟨0,n,by decide,by omega,rfl,rfl⟩
  · exact fun _ _ lt le => Nat.le_trans lt le

theorem delayed : admitted (limit D) here (start 0) (job 1 0) := by
  refine service (limit D) 1 (fun n => 0 ≤ n) le_rfl ?_ ?_ ?_
  · intro p q h
    obtain ⟨k,n,_,rfl,rfl⟩ := (in_union ..).mp h
    exact ⟨n,Nat.zero_le n,rfl⟩
  · exact fun n _ => (in_union ..).mpr ⟨1,n,le_rfl,rfl,rfl⟩
  · exact fun _ _ _ _ => Nat.zero_le _

/-- At every finite stage serving the last input requires immediate
arrival. The first output is already fixed before that input finishes. -/
theorem excluded (m : ℕ) : ¬ admitted (D m) here (start 0) (job 1 0) := by
  intro old
  have all := future (D m) here
  have repeated (n : ℕ) (le : n ≤ m) : admitted (D m) here (start n) (job 1 n) := by
    induction n with
    | zero => exact old
    | succ n ih =>
      have need : Demand (D m) (word (start n).block.val ++ [stay.val]) :=
        ⟨start (n+1),job 0 (n+1),⟨0,n+1,by decide,by omega,rfl,rfl⟩,[],by rw [List.append_nil,more]⟩
      obtain ⟨b,p,q,next,src,tgt⟩ := all.forward _ _ (ih (by omega)) _ need
      obtain ⟨k,j,_,_,rfl,rfl⟩ := all.allowed _ _ next
      have mode := count_forced (k := 1) (r := k) (n := n) (m := j) ⟨_,tgt.symm⟩
      rw [← more 0 n] at src
      have index := index_forced (i := j) (j := n+1) src
      rwa [← mode,index] at next
  obtain ⟨k,n,_,len,src,tgt⟩ := all.allowed _ _ (repeated m le_rfl)
  have size := index_forced (i := m) (j := n) (congrArg (fun p => word p.block.val) src)
  have mode := count_forced (k := 1) (r := k) (n := m) (m := n)
    ⟨[],by rw [List.append_nil,tgt]⟩
  omega

theorem strict :
    admitted (limit D) here (start 0) (job 1 0) ∧
    ¬ Directed.recurring D here (start 0) (job 1 0) := by
  refine ⟨delayed,?_⟩
  intro recurring
  obtain ⟨i,_,hit⟩ := recurring 0
  exact excluded i hit

end Wait.Lag

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online
