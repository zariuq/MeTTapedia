module

public import Mettapedia.Languages.MM0.LeanLogic.Encoding

/-!
# Universe witnesses for the MM0 Lean presentation

Each branch represents every assignment with a fixed set of zero
parameters. A positive parameter is the successor of an unrestricted
residual variable. Thus every imax can be resolved before comparing
two max/successor expressions. Proofs contain the branch decisions and
both inequalities. A failed search for evidence is inconclusive.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MM0.LeanLogic

open Lean4Lean Kernel

namespace Universe

def below : Nat → Nat → Option Proof
  | 0, n+1 => some (fire .belowZero [num n])
  | i+1, n+1 => (below i n).map fun h => fire .belowNext [num i,num n] [h]
  | _, _ => none

def reflexive (n : Nat) : VLevel → Option Proof
  | .zero => some (fire .levelZero [num n])
  | .param i => (below i n).map fun h => fire .levelParam [num i,num n] [h]
  | .succ a => (reflexive n a).map fun h => fire .levelSucc [num n,level a,level a] [h]
  | .max a b => do
    return fire .levelJoin [num n,level a,level a,level b,level b] [← reflexive n a,← reflexive n b]
  | .imax a b => do
    return fire .levelImp [num n,level a,level a,level b,level b] [← reflexive n a,← reflexive n b]

def mask : List Bool → Term
  | [] => op .start
  | b :: bs => op (if b then .on else .off) [mask bs]

def bit : List Bool → Nat → Option (Bool × Proof)
  | [], _ => none
  | b :: bs, 0 => some (b, fire (if b then .bitOn else .bitOff) [mask bs])
  | b :: bs, i+1 => do
    let (active,h) ← bit bs i
    let rule := if active then (if b then Rule.onSucc else .offSucc)
      else (if b then Rule.onZero else .offZero)
    return (active,fire rule [mask bs,num i] [h])

structure Branch where
  result : VLevel
  proof : Proof
  pos : Bool
  sign : Proof

def combine (x y : Branch) (pr : Proof) : Branch :=
  let args := [level x.result,level y.result]
  let sign := if x.pos then fire .posLeft args [x.sign]
    else if y.pos then fire .posRight args [y.sign] else fire .vanJoin args [x.sign,y.sign]
  ⟨.max x.result y.result,pr,x.pos || y.pos,sign⟩

/-- Push a successor through every join. The first proof witnesses
the structural step and the second certifies positivity of its result. -/
def raiseLevel : VLevel → VLevel
  | .max a b => .max (raiseLevel a) (raiseLevel b)
  | a => .succ a

def raiseProof : VLevel → Proof × Proof
  | .max a b =>
    let (left,positive) := raiseProof a
    let x := level (raiseLevel a)
    let y := level (raiseLevel b)
    (fire .succJoin [level a,level b,x,y] [left,(raiseProof b).1],
      fire .posLeft [x,y] [positive])
  | a => (fire .succDirect [level a],fire .posSucc [level a])

def branch (m : List Bool) : VLevel → Option Branch
  | .zero => some ⟨.zero,fire .branchZero [mask m],false,fire .vanBase []⟩
  | .param i => do
    let (p,b) ← bit m i
    let x := if p then VLevel.succ (.param i) else .zero
    return ⟨x,fire .branchParam [mask m,num i,level x] [b],p,
      if p then fire .posSucc [level (.param i)] else fire .vanBase []⟩
  | .succ a => do
    let x ← branch m a
    let y := raiseLevel x.result
    let (p,sign) := raiseProof x.result
    return ⟨y,fire .branchSucc [mask m,level a,level x.result,level y] [x.proof,p],true,sign⟩
  | .max a b => do
    let x ← branch m a
    let y ← branch m b
    return combine x y (fire .branchJoin
      [mask m,level a,level b,level x.result,level y.result] [x.proof,y.proof])
  | .imax a b => do
    let x ← branch m a
    let y ← branch m b
    let args := [mask m,level a,level b,level x.result,level y.result]
    let children := [x.proof,y.proof,y.sign]
    return if y.pos then combine x y (fire .branchImpPos args children)
      else ⟨.zero,fire .branchImpZero args children,false,fire .vanBase []⟩

def order : Nat → VLevel → VLevel → Option Proof
  | 0, _, _ => none
  | _+1, .zero, b => some (fire .leBase [level b])
  | _+1, .param i, .param j => if i = j then some (fire .leParam [num i]) else none
  | n+1, .max a b, c => do
    return fire .leJoin [level a,level b,level c] [← order n a c,← order n b c]
  | n+1, a, .max b c =>
    let args := [level a,level b,level c]
    ((order n a b).map fun h => fire .leLeft args [h]) <|>
      ((order n a c).map fun h => fire .leRight args [h])
  | n+1, .succ a, .succ b => (order n a b).map fun h => fire .leSucc [level a,level b] [h]
  | n+1, a, .succ b => (order n a b).map fun h => fire .leRaise [level a,level b] [h]
  | _, _, _ => none

def weight : VLevel → Nat
  | .zero | .param _ => 1
  | .succ a => weight a + 1
  | .max a b | .imax a b => weight a + weight b + 1

def split (a b : VLevel) : Nat → List Bool → Option Proof
  | 0, m => do
    let x ← branch m a
    let y ← branch m b
    let steps := 2 * (weight x.result + weight y.result)
    return fire .leaf [mask m,level a,level b,level x.result,level y.result]
      [x.proof,y.proof,← order steps x.result y.result,← order steps y.result x.result]
  | n+1, m => do
    return fire .fork [num n,mask m,level a,level b]
      [← split a b n (false :: m),← split a b n (true :: m)]

def prove (n : Nat) (a b : VLevel) : Option Proof :=
  if level a = level b then reflexive n a
  else (split a b n []).map fun pr => fire .byCases [num n,level a,level b] [pr]

theorem below_exists (i n : Nat) : (below i n).isSome = true ↔ i < n := by
  induction n generalizing i <;> cases i <;> simp_all [below]

theorem reflexive_exists (n : Nat) (a : VLevel) :
    (reflexive n a).isSome = true ↔ a.WF n := by
  induction a with
  | zero => simp [reflexive,VLevel.WF]
  | param => simp [reflexive,VLevel.WF,below_exists]
  | succ a h => simp [reflexive,VLevel.WF,h]
  | max a b ha hb | imax a b ha hb =>
    simp only [reflexive,VLevel.WF,← ha,← hb]
    cases reflexive n a <;> cases reflexive n b <;> simp

end Universe
end Mettapedia.Languages.MM0.LeanLogic
