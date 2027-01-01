module

public import Mettapedia.Machines.Places.ResidueSupport
public import Mettapedia.Machines.Places.SortDemand

/-!
# Detecting calls from a slot range and a residue mask

The slot test uses an upper bound and one bit for each residue.
Extra set bits are allowed. A missing summary demands every supplied
argument. A present summary of range zero demands none. The nearest
argument has index zero.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.SortSpelling.Window

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Delayed.BindingTrees Places.ResidueSupport

variable {N : Type}

structure Summary where
  width : Nat
  high : Nat
  bits : Nat → Bool

abbrev Info := Option Summary

def possible (info : Info) (i : Nat) : Bool :=
  match info with
  | none => true
  | some w => decide (i < w.high) && w.bits (i % w.width)

def uses (t : Tree N) := Plans.requests (Plans.prepare 0 t)

def covers (info : Info) (t : Tree N) := ∀ i ∈ uses t, possible info i = true

theorem packed (w : Summary) (t : Tree N) :
    covers (some w) t ↔ Describes w.width w.high w.bits (uses t) := by
  simp [covers,possible,Describes]

def allows (info : Info) (args : List (Tree N)) : Bool :=
  (List.range args.length).all fun i => !(possible info i && hasCall (slots args i))

theorem allows_iff (info : Info) (args : List (Tree N)) :
    allows info args = true ↔ ∀ i, possible info i → hasCall (slots args i) = false := by
  simp only [allows,List.all_eq_true,List.mem_range,Bool.not_eq_true',Bool.and_eq_false_imp]
  constructor
  · intro step i can
    by_cases inside : i < args.length
    · exact step i inside can
    · simp [slots,List.getElem?_eq_none (Nat.le_of_not_gt inside),hasCall]
  · exact fun step i _ => step i

theorem allowed {info : Info} {args : List (Tree N)} {t : Tree N}
    (decision : allows info args) (pureBody : hasCall t = false) (known : covers info t) :
    quiet args 0 t := by
  apply ready args 0 t pureBody
  intro i used
  exact (allows_iff info args).mp decision i (known _ (List.mem_filter.mp used).1)

theorem index (i : Nat) : uses (.idx i : Tree N) = [i] := by
  simp [uses,Plans.prepare,Plans.requests]

theorem uniform (info : Info) (args : List (Tree N)) :
    allows info args ↔ ∀ t : Tree N, hasCall t = false → covers info t → quiet args 0 t := by
  refine ⟨fun h _ => allowed h,?_⟩
  intro all
  apply (allows_iff ..).mpr
  intro i possible
  have yes := all (.idx i) rfl (by simpa [covers,index] using possible)
  change (!hasCall (.idx i : Tree N) && (uses (.idx i : Tree N)).all _) = true at yes
  simpa [index,hasCall] using yes

def high : List Nat → Nat
  | [] => 0
  | i :: is => max (i+1) (high is)

theorem below (xs : List Nat) (k : Nat) :
    high xs ≤ k ↔ ∀ i ∈ xs, i < k := by
  induction xs with
  | nil => simp [high]
  | cons i xs ih => simp [high,max_le_iff,ih]

def summary (w : Nat) (t : Tree N) : Summary :=
  ⟨w,high (uses t),exactMask w (uses t)⟩

theorem has_summary (w : Nat) (t : Tree N) : covers (some (summary w t)) t := by
  apply (packed ..).mpr
  exact exact_describes _ ((below _ _).mp le_rfl)

/-- Describe the same range and the same bits while making one
possible position occur. The extra child is an ordinary unbound slot. -/
def addUse (i : Nat) (t : Tree N) : Tree N :=
  .node .arrow (.cons 0 (.idx i) (.cons 0 t .nil))

theorem plus (i : Nat) (t : Tree N) : uses (addUse i t) = i :: uses t := by
  simp [addUse,uses,Term.Fields.supportedAt,Term.supportedAt,Plans.prepare,Plans.prepareFields,
    Plans.requests,Plans.fieldRequests]

theorem same {i w : Nat} {t : Tree N} (can : possible (some (summary w t)) i) :
    summary w (addUse i t) = summary w t := by
  simp only [possible,summary,Bool.and_eq_true_iff] at can
  obtain ⟨lt,bit⟩ := can
  have inside : i < high (uses t) := of_decide_eq_true lt
  have equal : exactMask w (i :: uses t) = exactMask w (uses t) := by
    funext j
    have mem : i % w ∈ (uses t).map (· % w) := of_decide_eq_true bit
    by_cases agree : j = i % w <;> simp [exactMask,agree,mem]
  rw [summary,plus,high,max_eq_right inside,equal]
  rfl

/-- Even exact summaries of actual templates cannot justify any
additional unconditional case. The claim ranges over all call-free
templates with this information, not just over abstract sets of slots. -/
theorem sharp (w : Nat) (args : List (Tree N)) (t : Tree N) (clean : hasCall t = false) :
    allows (some (summary w t)) args ↔
      ∀ u : Tree N, hasCall u = false → summary w u = summary w t →
        ∀ service : Apply N Nat, ∀ n, compute service 0 n (fill args 0 u) =
          some (form (fill args 0 u),n) := by
  constructor
  · intro accept u pureU bits service n
    rw [← bits] at accept
    exact (uniform_iff args 0 u n).mp (allowed accept pureU (has_summary w u)) service
  · intro all
    apply (allows_iff ..).mpr
    intro i can
    have pureU : hasCall (addUse i t) = false := by
      simp [addUse,hasCall,calls,isCall,clean]
    have yes := (uniform_iff args 0 _ 0).mpr (fun service => all _ pureU (same can) service 0)
    have clear := (Bool.and_eq_true _ _ |>.mp yes).2
    have result := List.all_eq_true.mp clear i (by
      change i ∈ uses (addUse i t)
      rw [plus]
      exact List.mem_cons_self)
    simpa using result

end Mettapedia.Machines.SortSpelling.Window
