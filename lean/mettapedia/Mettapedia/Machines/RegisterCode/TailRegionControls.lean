module

public import Mettapedia.Machines.RegisterCode.BranchSlotsLowering
public import Mettapedia.Machines.RegisterCode.TailRegionStorage
public import Mettapedia.Machines.RegisterCode.TailRegionResume

/-!
# Loop controls with a twice-read binding

A decreasing argument and an accumulator compute the sum of smaller
natural numbers. Both arguments of the transfer read the predecessor
bound by a single let. Delivery into that local saves a move on every
back edge. Its lifetime ends before the next iteration.

The price counts abstract entry and instruction visits. In particular
it treats arithmetic as one operation independent of magnitude.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.RegisterCode.TailRegion.Examples

open BranchSlots

inductive Head where
  | advance

inductive Arithmetic where
  | pred
  | add

abbrev Term := Expr Nat Arithmetic Head
abbrev Instructions := Body Nat (Op Arithmetic) Nat Head

def minus : Term := .op (.primitive .pred) [.slot 0]
def again : Term := .call .advance [.slot 2,.op (.primitive .add) [.slot 1,.slot 2]]
def loopBody : Term :=
  .ite (.op .equal [.slot 0,.lit 0]) (.slot 1) (.bind minus 2 again)

def frame (n acc : Nat) : Regs Nat
  | 0 => some n
  | 1 => some acc
  | _ => none

def initial (n acc : Nat) : Entry Nat Arithmetic Head :=
  ⟨loopBody,3,{0,1},frame n acc⟩

def host : Host Nat Arithmetic Head where
  primitive
    | .pred, [n] => some (n-1)
    | .add, [a,b] => some (a+b)
    | _, _ => none
  flag b := if b then 1 else 0
  truth n := some (decide (n ≠ 0))
  decode := by intro b; cases b <;> rfl
  enter
    | .advance, [n,a] => some (initial n a)
    | _, _ => none

abbrev S := semantics host

private theorem found {h vs e} (hit : S.enter h vs = some e) : ∃ n a, e = initial n a := by
  cases h
  rcases vs with _ | ⟨n,_|⟨a,_|⟨v,xs⟩⟩⟩ <;> simp only [S,semantics,host,reduceCtorEq] at hit
  exact ⟨n,a,(Option.some.inj hit).symm⟩

theorem scopeOK : EntersScoped S := by
  intro h vs e hit
  obtain ⟨n,a,rfl⟩ := found hit
  simp [initial,loopBody,minus,again,S,semantics,Scoped,ScopedArgs]

def fuse : Op Arithmetic → Nat → Bool
  | .equal, 2 => true
  | _, _ => false

def optimized : Instructions :=
  [.iteOp .equal [.reg 0,.lit 0] [.ret (.reg 1)]
    [.op 2 (.primitive .pred) [.reg 0],
     .op 3 (.primitive .add) [.reg 1,.reg 2],
     .tailCall .advance [.reg 2,.reg 3]]]

theorem derives : Builds S fuse 3 {0,1} loopBody optimized := by
  apply Builds.fork (args := [.reg 0,.lit 0])
  · simp [operandRegs,Operand.regs]
  · exact .regular (by simp [Scoped])
  · refine Builds.into (p := 2) (dst := 2) (key := minus) (body := again)
      (rest := (compile fuse again true 0 3).1) (writer host 2) (by simp) (by decide)
      ?_ (.regular ?_)
    · simp [minus,Scoped,ScopedArgs]
    · simp [again,Scoped,ScopedArgs]

def fast : Layout S where
  fuse := fuse
  emit _ := optimized
  built := by
    intro h vs e hit
    obtain ⟨n,a,rfl⟩ := found hit
    exact derives

def standard := ordinary S fuse scopeOK

theorem fastReady : Admitted S fast := fun _ _ _ _ => rfl

theorem standardReady : Admitted S standard := by
  intro h vs e hit
  obtain ⟨n,a,rfl⟩ := found hit
  rfl

theorem boundedStorage : Space.FitsEntry S fast ⟨4,2⟩ := by
  intro h vs e hit
  obtain ⟨n,a,rfl⟩ := found hit
  refine ⟨by change 3 ≤ 4; decide,?_,?_⟩
  · simp [initial,frame]
  · simp [fast,optimized,Space.fits,Space.fitsOne,Space.args,Space.covers,
      operandRegs,Operand.regs]

theorem span_bound : Within S fast 4 := fun _ _ _ _ => le_rfl

theorem agree (n acc fuel : Nat) (r : Regs Nat) :
    value (slice S fast fuel (.request .advance [n,acc] r)).1 =
      value (slice S standard fuel (.request .advance [n,acc] r)).1 := by
  rw [answers _ _ scopeOK fastReady,answers _ _ scopeOK standardReady]

def total : Nat → Nat
  | 0 => 0
  | n+1 => n + total n

theorem triangular (n : Nat) : 2 * total n = n * (n-1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total,Nat.mul_add,ih,Nat.succ_sub_one,Nat.succ_mul n n]
    cases n with
    | zero => rfl
    | succ i => rw [Nat.succ_sub_one, Nat.mul_succ (i+1) i]; omega

abbrev ask (n acc : Nat) (r : Regs Nat) : State Nat Head :=
  .request .advance [n,acc] r

def Visits (layout : Layout S) (cost : Nat) :=
  (∀ a r, enter S layout .advance [0,a] r = (some (.ordinary (.ret a)),2)) ∧
  ∀ n a r, ∃ t, enter S layout .advance [n+1,a] r =
    (some (.transfer .advance [n,a+n] t),cost)

theorem fast_visits : Visits fast 4 := ⟨fun _ _ => rfl,fun _ _ _ => ⟨_,rfl⟩⟩
theorem standard_visits : Visits standard 5 := ⟨fun _ _ => rfl,fun _ _ _ => ⟨_,rfl⟩⟩

def cost (layout : Layout S) (n a : Nat) (r : Regs Nat) :=
  (machine S layout).sliceCost (price S layout) (n+1) (ask n a r)

theorem run_cost {layout : Layout S} {k : Nat} (visits : Visits layout k)
    (n a : Nat) (r : Regs Nat) :
    slice S layout (n+1) (ask n a r) = (.finish (some (a + total n)),n+1) ∧
      cost layout n a r = n * (k+1) + 3 := by
  induction n generalizing a r with
  | zero =>
    have base := visits.1 a r
    constructor
    · rw [ask,start,base]; rfl
    · erw [cost,MachineCore.sliceCost_succ]
      change (enter S layout .advance [0,a] r).2 + 1 + 0 = _
      rw [base,Nat.zero_mul]
  | succ n ih =>
    obtain ⟨t,more⟩ := visits.2 n a r
    obtain ⟨finished,paid⟩ := ih (a+n) t
    constructor
    · rw [ask,start,more]
      change ((slice S layout (n+1) (ask n (a+n) t)).1,
        (slice S layout (n+1) (ask n (a+n) t)).2 + 1) = _
      rw [finished,total,Nat.add_assoc]
    · erw [cost,MachineCore.sliceCost_succ]
      change (enter S layout .advance [n+1,a] r).2 + 1 +
        (machine S layout).sliceCost (price S layout) (n+1)
          (leave (enter S layout .advance [n+1,a] r).1) = _
      rw [more,Nat.succ_mul]
      change k+1 + cost layout n (a+n) t = _
      rw [paid]
      omega

theorem saves (n a : Nat) (r : Regs Nat) :
    cost standard n a r = cost fast n a r + n := by
  rw [(run_cost standard_visits n a r).2,(run_cost fast_visits n a r).2]
  omega

/-- A short body does not imply a small frame. -/
theorem short_high (n : Nat) :
    let one : Instructions := [.ret (.reg n)]
    span one = 1 ∧ ready one = true ∧
      ¬ (Space.mk n 2).fits S.toPatterns one ∧
      (Space.mk (n+1) 2).fits S.toPatterns one := by
  simp [span,spanOf,ready,direct,Space.fits,Space.fitsOne,Space.covers,Operand.regs]

/-- A transfer must capture the old arguments as a vector. Overwriting
slot zero before reading the other operand would duplicate the second. -/
theorem old_actuals (a b : Nat) (ne : a ≠ b) :
    let args : List (Operand Nat) := [.reg 1,.reg 0]
    (issue S (.tailCall .advance args) (frame a b)).1 =
      some (.transfer .advance [b,a] (frame a b)) ∧
    readAll S (Function.update (frame a b) 0 (some b)) args ≠ some [b,a] := by
  refine ⟨rfl,?_⟩
  change some [b,b] ≠ (some [b,a] : Option (List Nat))
  simp [Ne.symm ne]

/-- A new rule version now returns the current first argument. -/
def changed : Host Nat Arithmetic Head :=
  { host with enter := fun
      | .advance, [n,a] => some ⟨.slot 0,2,{0,1},frame n a⟩
      | _, _ => none }

def trial : Refinement.Fragment S :=
  ⟨S.op,S.enter,fun _ _ => .refl _,fun _ _ => .refl _⟩

def takeStep (permit : Bool) : Offer Nat Nat (Op Arithmetic) Nat Head :=
  ⟨S,trial,fast,scopeOK,fastReady,fun _ _ => permit⟩

def observeNew := Promotion.layer (semantics changed) (fun _ _ => none)

/-- Two requests were offered. Only the first was committed, and the
residual call can be handed to the new rule without repeating work.
Replaying the old entry in that new rule would return the wrong number. -/
theorem current_arguments (n a : Nat) (r : Regs Nat) :
    let result := batch [takeStep true,takeStep false] (ask (n+1) a r)
    result.2 = 1 ∧ readback observeNew result.1 = some n ∧
      readback observeNew (ask (n+1) a r) ≠ some n := by
  refine ⟨rfl,rfl,?_⟩
  change some (n+1) ≠ some n
  simp

/-- Charging one less turn leaves the actual return pending. -/
theorem budget_edge (n a : Nat) (r : Regs Nat) :
    ∃ t, slice S fast n (ask n a r) = (ask 0 (a + total n) t,n) := by
  induction n generalizing a r with
  | zero => exact ⟨r,rfl⟩
  | succ n ih =>
    obtain ⟨t,more⟩ := fast_visits.2 n a r
    obtain ⟨last,paused⟩ := ih (a+n) t
    refine ⟨last,?_⟩
    rw [ask,start,more]
    change ((slice S fast n (ask n (a+n) t)).1,(slice S fast n (ask n (a+n) t)).2+1) = _
    rw [paused,total,Nat.add_assoc]

end Mettapedia.Machines.RegisterCode.TailRegion.Examples
