module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedOnlineWaiting

/-!
# Arbitrarily long anticipation is not one strategy

Every proposal in this policy has a licensed past. Every finite
challenge horizon admits an answer. Yet no single translator can
commit its first output and continue to serve every legal input.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace Wait

abbrev here : State machineStage → State machineStage := id

def policy (allowed : ℕ → Prop) (p q : History machineStage) :=
  ∃ k n, allowed k ∧ n ≤ k ∧ p = start n ∧ q = job k n

abbrev stageAt (m : ℕ) := policy (· ≤ m)
abbrev unbounded := policy (fun k => 0 ≤ k)

/-- The receiving program may delay arrival k times. Then it can
cover at most k input events after arrival. -/
theorem plans (allowed : ℕ → Prop) : Segmented (policy allowed) here := by
  apply (local_iff ..).mp
  rintro _ _ ⟨k,n,yes,le,rfl,rfl⟩
  refine ⟨(endpoints_iff ..).mpr ⟨rfl,rfl⟩,?_⟩
  cases n with
  | zero => exact Or.inl ⟨⟨enter,initial k⟩,rfl,rfl⟩
  | succ n =>
    exact Or.inr ⟨_,_,⟨k,n,yes,Nat.le_of_succ_le le,rfl,rfl⟩,⟨stay,later⟩,
      more 0 n,more k n⟩

theorem demands_first {allowed : ℕ → Prop} {e : Firing machineStage}
    (d : Demand (policy allowed) [e.val]) : e = enter := by
  obtain ⟨_,_,⟨k,n,_,_,rfl,rfl⟩,tail,eq⟩ := d
  rw [exact_word] at eq
  exact Subtype.ext (List.cons.inj eq).1

theorem exact_at (allowed : ℕ → Prop) (n k : ℕ) :
    policy allowed (start n) (job k n) ↔ allowed k ∧ n ≤ k := by
  constructor
  · rintro ⟨r,m,h,le,src,tgt⟩
    have same := index_forced (i := n) (j := m) (congrArg (fun p => word p.block.val) src)
    have pre : word (job k n).block.val <+: word (job r m).block.val := ⟨[],by rw [List.append_nil,tgt]⟩
    rw [same,count_forced pre]
    exact ⟨h,le⟩
  exact fun h => ⟨k,n,h.1,h.2,rfl,rfl⟩

theorem card (n k : ℕ) : unbounded (start n) (job k n) ↔ n ≤ k :=
  (exact_at ..).trans (and_iff_right (Nat.zero_le _))

theorem asked (n : ℕ) :
    Demand unbounded (word (start n).block.val ++ [stay.val]) :=
  ⟨_,_,(card (n+1) (n+1)).mpr le_rfl,[],by rw [List.append_nil,more]⟩

theorem moved (n k : ℕ) {p q : History machineStage}
    (permit : unbounded p q) (b : Output here stay)
    (src : word p.block.val = word (start n).block.val ++ [stay.val])
    (tgt : word q.block.val = word (job k n).block.val ++ word b.val) :
    p = start (n+1) ∧ q = job k (n+1) := by
  obtain ⟨r,m,_,_,rfl,rfl⟩ := permit
  rw [← more 0 n] at src
  have same := index_forced (i := m) (j := n+1) src
  have before : k = r := count_forced (n := n) (m := m) ⟨_,tgt.symm⟩
  rw [same,before]
  exact ⟨rfl,rfl⟩

theorem horizon (d n k : ℕ) :
    depth unbounded here d (start n) (job k n) ↔ n+d ≤ k := by
  induction d generalizing n with
  | zero => exact card n k
  | succ d ih =>
    rw [depth]
    constructor
    · rintro ⟨_,ready⟩
      obtain ⟨b,p,q,ok,src,tgt⟩ := ready stay (asked n)
      have allowed : unbounded p q :=
        depth_le unbounded here 0 d (Nat.zero_le _) p q ok
      obtain ⟨rfl,rfl⟩ := moved n k allowed b src tgt
      have count := (ih (n+1)).mp ok
      omega
    · intro le
      refine ⟨(card ..).mpr (by omega),?_⟩
      rintro e ⟨_,_,⟨i,j,_,_,rfl,rfl⟩,pre⟩
      have first := (next_forced (i := n) (j := j) (e := e) pre).1
      subst e
      exact ⟨later,_,_,(ih (n+1)).mpr (by omega),more 0 n,more k n⟩

theorem any_depth (d : ℕ) : Ready unbounded (depth unbounded here d) here [] [] := by
  intro e need
  have eq := demands_first (e := e) need
  subst e
  exact ⟨initial d,start 0,job d 0,(horizon ..).mpr (by omega),rfl,rfl⟩

theorem no_strategy : ¬ ∃ u : Controller machineStage machineStage here, Selects unbounded u := by
  intro h
  have startReady := (at_start ..).mpr h
  have need : Demand unbounded [enter.val] :=
    ⟨start 0,job 0 0,(card ..).mpr le_rfl,[],rfl⟩
  obtain ⟨b,p,q,⟨W,stable,choice⟩,src,_⟩ := startReady enter need
  obtain ⟨k,n,_,_,rfl,rfl⟩ := stable.allowed _ _ choice
  have long := depth_of_closed unbounded here stable (k+1) _ _ choice
  have tooMany := (horizon ..).mp long
  omega

theorem infinite_replies : ¬ FiniteReplies unbounded :=
  fun finite => no_strategy ((compact unbounded here finite).mpr any_depth)

end Wait

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online
