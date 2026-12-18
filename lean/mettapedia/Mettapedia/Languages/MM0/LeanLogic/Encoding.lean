module

public import Mettapedia.Languages.MM0.Kernel.ProofChecking
public import Lean4Lean.Theory.Typing.Basic

/-!
# Lean expressions as native MM0 preterms

The public signature follows the declaration order of `metta/mm0/lean/core.mm0`.
The first regular parameter names the world. The following bound variables
are ordered from the outermost to the innermost. The context records
domains at their own binding depth.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MM0.LeanLogic

open Lean4Lean Kernel

inductive Symbol where
  | «zero»
  | «next»
  | «endBits»
  | «bitZero»
  | «bitOne»
  | «anon»
  | «strName»
  | «numName»
  | «base»
  | «param»
  | «succ»
  | «join»
  | «imax»
  | «nil»
  | «cons»
  | «empty»
  | «push»
  | «univ»
  | «constant»
  | «app»
  | «lam»
  | «pi»
  | «start»
  | «off»
  | «on»
  | «atBit»
  | «vanishes»
  | «positive»
  | «successor»
  | «branch»
  | «le»
  | «split»
  | «equiv»
  | «below»
  | «sameLevels»
  | «select»
  | «inst»
  | «instList»
  | «instExpr»
  | «subst»
  | «has»
  | «equation»
  | «lookup»
  | «eq»
  deriving DecidableEq

def Symbol.names : Array String :=
  #["zero", "next", "endBits", "bitZero", "bitOne", "anon", "strName", "numName", "base",
    "param", "succ", "join", "imax", "nil", "cons", "empty", "push", "univ", "constant",
    "app", "lam", "pi", "start", "off", "on", "atBit", "vanishes", "positive", "successor", "branch",
    "le", "split", "equiv", "below", "sameLevels", "select", "inst", "instList",
    "instExpr", "subst", "has", "equation", "lookup", "eq"]

inductive Rule where
  | «bitOff»
  | «bitOn»
  | «offZero»
  | «onZero»
  | «offSucc»
  | «onSucc»
  | «vanBase»
  | «vanJoin»
  | «posSucc»
  | «posLeft»
  | «posRight»
  | «succDirect»
  | «succJoin»
  | «branchZero»
  | «branchParam»
  | «branchSucc»
  | «branchJoin»
  | «branchImpZero»
  | «branchImpPos»
  | «leBase»
  | «leParam»
  | «leSucc»
  | «leRaise»
  | «leJoin»
  | «leLeft»
  | «leRight»
  | «leaf»
  | «fork»
  | «byCases»
  | «belowZero»
  | «belowNext»
  | «levelZero»
  | «levelParam»
  | «levelSucc»
  | «levelJoin»
  | «levelImp»
  | «levelsNil»
  | «levelsCons»
  | «selNil»
  | «selHere»
  | «selNext»
  | «instBase»
  | «instParam»
  | «instSucc»
  | «instJoin»
  | «instImp»
  | «instNil»
  | «instCons»
  | «instVar»
  | «instSort»
  | «instConst»
  | «instApp»
  | «instLam»
  | «instPi»
  | «substVar»
  | «substFresh»
  | «substApp»
  | «substLam»
  | «substPi»
  | «here»
  | «there»
  | «var»
  | «symm»
  | «trans»
  | «sortEq»
  | «constEq»
  | «appEq»
  | «lamEq»
  | «piEq»
  | «conv»
  | «beta»
  | «eta»
  | «proofIrrel»
  | «extra»
  deriving DecidableEq

def Rule.names : Array String :=
  #["bitOff", "bitOn", "offZero", "onZero", "offSucc", "onSucc", "vanBase", "vanJoin",
    "posSucc", "posLeft", "posRight", "succDirect", "succJoin", "branchZero", "branchParam", "branchSucc",
    "branchJoin", "branchImpZero", "branchImpPos", "leBase", "leParam", "leSucc",
    "leRaise", "leJoin", "leLeft", "leRight", "leaf", "fork",
    "byCases", "belowZero", "belowNext", "levelZero", "levelParam", "levelSucc",
    "levelJoin", "levelImp", "levelsNil", "levelsCons", "selNil", "selHere", "selNext",
    "instBase", "instParam", "instSucc", "instJoin", "instImp", "instNil", "instCons",
    "instVar", "instSort", "instConst", "instApp", "instLam", "instPi", "substVar",
    "substFresh", "substApp", "substLam", "substPi", "here", "there", "var", "symm",
    "trans", "sortEq", "constEq", "appEq", "lamEq", "piEq", "conv", "beta", "eta",
    "proofIrrel", "extra"]

abbrev Term := Kernel.Preterm
abbrev Proof := Kernel.ProofWitness

def op (s : Symbol) (xs : List Term := []) : Term :=
  xs.foldl Preterm.app (.term s.ctorIdx)

def fire (r : Rule) (args : List Term) (children : List Proof := []) : Proof :=
  .theoremApp r.ctorIdx args children

def num : Nat → Term
  | 0 => op .zero
  | i+1 => op .next [num i]

def word : Nat → Term
  | 0 => op .endBits
  | n+1 => op (if (n+1) % 2 = 0 then .bitZero else .bitOne) [word ((n+1)/2)]
termination_by n => n
decreasing_by omega

def textCode (s : String) : Nat :=
  s.toUTF8.data.foldl (fun n b => 256 * n + b.toNat) 1

def encodeName : Lean.Name → Term
  | .anonymous => op .anon
  | .str p s => op .strName [encodeName p, word (textCode s)]
  | .num p k => op .numName [encodeName p, word k]

def level : VLevel → Term
  | .zero => op .base
  | .param i => op .param [num i]
  | .succ l => op .succ [level l]
  | .max l m => op .join [level l,level m]
  | .imax l m => op .imax [level l,level m]

def levels : List VLevel → Term
  | [] => op .nil
  | l :: ls => op .cons [level l,levels ls]

def world : Term := .var 0
def fresh (depth : Nat) : Term := .var (depth+1)

/-- The names of variables free in the ambient telescope are supplied
separately, so weakening the expression need not change its binders. -/
def bind (x : Term) (σ : Nat → Term) : Nat → Term
  | 0 => x
  | i+1 => σ i

def term (σ : Nat → Term) (d : Nat) : VExpr → Term
  | .bvar i => σ i
  | .sort l => op .univ [level l]
  | .const c ls => op .constant [encodeName c,levels ls]
  | .app f a => op .app [term σ d f,term σ d a]
  | .lam a b => op .lam [fresh d,term σ d a,term (bind (fresh d) σ) (d+1) b]
  | .forallE a b => op .pi [fresh d,term σ d a,term (bind (fresh d) σ) (d+1) b]

def names : Nat → Nat → Term
  | 0 => fresh
  | d+1 => bind (fresh d) (names d)

def expr (d : Nat) := term (names d) d

/-- The domain is read before the variable is introduced. Allocate
internal binders above its name, while keeping the older free names. -/
def domain (d : Nat) (A : VExpr) := term (names d) (d+1) A

def context : List VExpr → Term
  | [] => op .empty
  | A :: Γ => op .push [context Γ,fresh Γ.length,domain Γ.length A]

def judgment (U : Nat) (Γ : List VExpr) (l r A : VExpr) : Term :=
  let enc := expr Γ.length
  op .eq [world,num U,context Γ,enc l,enc r,enc A]

theorem names_at {i d : Nat} (h : i < d) : names d i = .var (d-i) := by
  induction d generalizing i with
  | zero => omega
  | succ d ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [Nat.succ_sub_succ_eq_sub]
      exact ih (i := i) (by omega)

theorem names_injective {i k d : Nat} (hi : i < d) (hk : k < d)
    (e : names d i = names d k) : i = k := by
  rw [names_at hi,names_at hk,Preterm.var.injEq] at e
  omega

theorem fresh_ne {i d : Nat} (hi : i < d) : fresh d ≠ names d i := by
  rw [fresh,names_at hi]
  intro e
  have := Preterm.var.inj e
  omega

theorem term_lift (σ τ : Nat → Term) (n k d : Nat)
    (envEq : ∀ i, τ (if i < k then i else i + n) = σ i) (e : VExpr) :
    term τ d (e.liftN n k) = term σ d e := by
  induction e generalizing σ τ k d with
  | bvar i =>
    simp only [VExpr.liftN,liftVar,term]
    simpa [Nat.add_comm] using envEq i
  | sort | const => rfl
  | app f a ihf iha => simp only [VExpr.liftN,term,ihf σ τ k d envEq,iha σ τ k d envEq]
  | lam a b iha ihb | forallE a b iha ihb =>
    have lifted : ∀ i, bind (fresh d) τ (if i < k+1 then i else i+n) = bind (fresh d) σ i := by
      intro i
      cases i with
      | zero => rfl
      | succ i =>
        by_cases h : i < k <;> simpa [Nat.succ_add,bind,h] using envEq i
    simp only [VExpr.liftN,term,iha σ τ k d envEq,ihb _ _ _ (d+1) lifted]

theorem domain_lift (d : Nat) (A : VExpr) : expr (d+1) A.lift = domain d A :=
  term_lift (names d) (names (d+1)) 1 0 (d+1) (fun _ => rfl) A

end Mettapedia.Languages.MM0.LeanLogic
