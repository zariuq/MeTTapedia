module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedOnlineHorizon
public import Mettapedia.GSLT.Compilation.Correctness.DerivedOnlineCost

/-!
# A directed union of finite executable policies with no online implementation

The input and output languages stay fixed. Only the demands and
permissions on proof pairs grow. Every finite stage has an executable
selector. Every complete pair at the limit is supported at a finite
stage, yet the union has no such selector.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace Wait

def table (m : ℕ) : Table machineStage machineStage :=
  (List.range (m+1)).flatMap fun k =>
    (List.range (k+1)).map fun n => (start n,job k n)

theorem table_iff (m : ℕ) (p q : History machineStage) :
    (p,q) ∈ table m ↔ stageAt m p q := by
  simp only [table,List.mem_flatMap,List.mem_range,List.mem_map,Prod.mk.injEq,
    Nat.lt_succ_iff]
  constructor
  · rintro ⟨k,le,n,bnd,rfl,rfl⟩
    exact ⟨k,n,le,bnd,rfl,rfl⟩
  · rintro ⟨k,n,le,bnd,rfl,rfl⟩
    exact ⟨k,le,n,bnd,rfl,rfl⟩

theorem growing {i j : ℕ} (le : i ≤ j) :
    ∀ p q, (p,q) ∈ table i → (p,q) ∈ table j := by
  intro p q hit
  obtain ⟨k,n,old,bnd,rfl,rfl⟩ := (table_iff ..).mp hit
  exact (table_iff ..).mpr ⟨k,n,old.trans le,bnd,rfl,rfl⟩

theorem union (p q : History machineStage) :
    unbounded p q ↔ ∃ m, (p,q) ∈ table m := by
  constructor
  · rintro ⟨k,n,_,le,rfl,rfl⟩
    exact ⟨k,(table_iff ..).mpr ⟨k,n,le_rfl,le,rfl,rfl⟩⟩
  · rintro ⟨m,mem⟩
    obtain ⟨k,n,_,le,rfl,rfl⟩ := (table_iff ..).mp mem
    exact (card n k).mpr le

theorem stage_correct (m : ℕ) : Closed (stageAt m) (policy (· = m)) here where
  allowed p q := by
    rintro ⟨k,n,rfl,le,rfl,rfl⟩
    exact ⟨_,_,le_rfl,le,rfl,rfl⟩
  forward p q := by
    rintro ⟨d,n,equal,_,rfl,rfl⟩ e ⟨_,_,⟨k,j,limit,bound,rfl,rfl⟩,pre⟩
    subst d
    obtain ⟨rfl,lt⟩ := next_forced (i := n) (j := j) (e := e) pre
    exact ⟨later,_,_,⟨m,n+1,rfl,lt.trans_le (bound.trans limit),rfl,rfl⟩,
      more 0 n,more m n⟩

theorem bounded (m : ℕ) :
    ∃ u : Controller machineStage machineStage here, Selects (stageAt m) u := by
  refine (closed_iff ..).mpr ⟨_,stage_correct m,?_⟩
  intro e need
  have eq := demands_first (e := e) need
  subst e
  exact ⟨initial m,start 0,job m 0,⟨m,0,rfl,Nat.zero_le m,rfl,rfl⟩,rfl,rfl⟩

theorem executable (m : ℕ) :
    ∃ u, (Backward.prepare here (table m)).1 = some u ∧ Selects (stageAt m) u := by
  have eq : allows (table m) = stageAt m := by
    funext p q
    exact propext (table_iff ..)
  obtain ⟨no,yes,_⟩ := Backward.decision here (table m)
  rw [eq] at no yes
  cases h : (Backward.prepare here (table m)).1 with
  | none => exact False.elim (no.mp h (bounded m))
  | some u => exact ⟨u,rfl,yes _ h⟩

/-- A strategy serving the whole finite domain is forced to make
the longest initial commitment allowed there. -/
theorem forced {m : ℕ} {W : RelationAt machineStage machineStage}
    (h : Closed (stageAt m) W here) {k n : ℕ}
    (ok : W (start n) (job k n)) : k = m := by
  have bound := (exact_at _ n k).mp (h.allowed _ _ ok)
  have every (i : ℕ) (le : n+i ≤ m) : W (start (n+i)) (job k (n+i)) := by
    induction i with
    | zero => exact ok
    | succ i ih =>
      have needed : Demand (stageAt m) (word (start (n+i)).block.val ++ [stay.val]) :=
        ⟨_,_,⟨m,n+i+1,le_rfl,by omega,rfl,rfl⟩,[],by rw [List.append_nil,more]⟩
      obtain ⟨b,p,q,next,src,tgt⟩ := h.forward _ _ (ih (by omega)) stay needed
      have finite := h.allowed _ _ next
      have big := (union p q).mpr ⟨m,(table_iff ..).mpr finite⟩
      obtain ⟨rfl,rfl⟩ := moved (n+i) k big b src tgt
      simpa only [Nat.add_assoc] using next
  have tight := (exact_at _ (n+(m-n)) k).mp (h.allowed _ _ (every (m-n) (by omega)))
  omega

theorem exact_at_stage (m : ℕ) :
    admitted (stageAt m) here = policy (· = m) := by
  funext p q
  apply propext
  constructor
  · intro step
    have h := future (stageAt m) here
    obtain ⟨k,n,_,le,rfl,rfl⟩ := h.allowed _ _ step
    exact ⟨k,n,forced h step,le,rfl,rfl⟩
  · rintro ⟨k,n,eq,le,rfl,rfl⟩
    subst k
    obtain ⟨u,ok⟩ := bounded m
    obtain ⟨y,hit⟩ := ok.covers (start n) (job m n) ⟨m,n,le_rfl,le,rfl,rfl⟩
    have reply : admitted (stageAt m) here (start n) y := ⟨u,ok,hit⟩
    obtain ⟨r,i,_,_,same,rfl⟩ := ok.sound _ _ hit
    obtain rfl := index_forced (i := n) (j := i) (congrArg (fun w => word w.block.val) same)
    have eq := forced (future (stageAt m) here) reply
    rwa [eq] at reply

/-- At fixed languages, the interior of a growing table is continuous.
Keeping a response to every future request is a different constraint. -/
theorem failure_at_union :
    (∀ m, ∃ u : Controller machineStage machineStage here, Selects (stageAt m) u) ∧
    Segmented unbounded here ∧
    ¬ ∃ u : Controller machineStage machineStage here, Selects unbounded u :=
  ⟨bounded,plans _,no_strategy⟩

end Wait

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online
