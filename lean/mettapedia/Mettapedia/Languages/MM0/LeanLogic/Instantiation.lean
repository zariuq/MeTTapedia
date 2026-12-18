module

public import Mettapedia.Languages.MM0.LeanLogic.Universe

/-!
# Proofs for the structural premises of Lean rules in MM0

A level substitution and a binder opening have different domains. Level
substitution keeps each term binder. Opening a term traverses the body syntax,
citing freshness, the variable case and congruence as needed. All outputs are
ordinary MM0 theorem applications and must pass the native checker.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MM0.LeanLogic

open Lean4Lean Kernel

namespace Instantiation

def select : List VLevel → Nat → Proof
  | [], i => fire .selNil [num i]
  | a :: xs, 0 => fire .selHere [level a, levels xs]
  | a :: xs, i+1 => fire .selNext [num i,level a,level (xs.getD i .zero),levels xs] [select xs i]

def universeProof (ls : List VLevel) : VLevel → Proof
  | .zero => fire .instBase [levels ls]
  | .param i => fire .instParam [levels ls,num i,level (ls.getD i .zero)] [select ls i]
  | .succ a => fire .instSucc [levels ls,level a,level (a.inst ls)] [universeProof ls a]
  | .max a b => fire .instJoin [levels ls,level a,level (a.inst ls),level b,level (b.inst ls)]
      [universeProof ls a,universeProof ls b]
  | .imax a b => fire .instImp [levels ls,level a,level (a.inst ls),level b,level (b.inst ls)]
      [universeProof ls a,universeProof ls b]

def listProof (ls : List VLevel) : List VLevel → Proof
  | [] => fire .instNil [levels ls]
  | a :: xs => fire .instCons [levels ls,level a,level (a.inst ls),levels xs,
      levels (xs.map (·.inst ls))] [universeProof ls a,listProof ls xs]

def expression (ls : List VLevel) (d : Nat) : VExpr → Proof
  | .bvar i => fire .instVar [names d i,levels ls]
  | .sort a => fire .instSort [levels ls,level a,level (a.inst ls)] [universeProof ls a]
  | .const c xs => fire .instConst [levels ls,encodeName c,levels xs,levels (xs.map (·.inst ls))]
      [listProof ls xs]
  | .app a b => fire .instApp [levels ls,expr d a,expr d (a.instL ls),expr d b,expr d (b.instL ls)]
      [expression ls d a,expression ls d b]
  | .lam a b => fire .instLam [fresh d,levels ls,expr d a,expr d (a.instL ls),
      expr (d+1) b,expr (d+1) (b.instL ls)] [expression ls d a,expression ls (d+1) b]
  | .forallE a b => fire .instPi [fresh d,levels ls,expr d a,expr d (a.instL ls),
      expr (d+1) b,expr (d+1) (b.instL ls)] [expression ls d a,expression ls (d+1) b]

def nameLookup : List VExpr → Nat → Option Proof
  | [], _ => none
  | a :: g, 0 => some (fire .here [fresh g.length,context g,domain g.length a])
  | a :: g, i+1 => do
    let ty ← g[i]?
    return fire .there [names g.length i,fresh g.length,context g,
      domain (g.length - i - 1) ty,domain g.length a] [← nameLookup g i]

def levelList (n : Nat) : List VLevel → List VLevel → List Proof → Option Proof
  | [],[],[] => some (fire .levelsNil [num n])
  | a :: xs, b :: ys, p :: ps => do
    return fire .levelsCons [num n,num xs.length,level a,level b,levels xs,levels ys]
      [p,← levelList n xs ys ps]
  | _,_,_ => none

/-- Reconstruct the pointwise opening in the source spelling. Each binder
traversed is distinct from the substituted name. The host checks any reuse
of a free variable by the dependencies of the corresponding MM0 schema. -/
def opening (x a : Term) (σ : Nat → Term) (d : Nat) : VExpr → Term × Proof
  | .bvar i =>
    if σ i = x then (a,fire .substVar [x,a])
    else (σ i,fire .substFresh [x,a,σ i])
  | .sort l => (op .univ [level l],fire .substFresh [x,a,op .univ [level l]])
  | .const c ls =>
    let t := op .constant [encodeName c,levels ls]
    (t,fire .substFresh [x,a,t])
  | .app f u =>
    let (g,p) := opening x a σ d f
    let (v,q) := opening x a σ d u
    (op .app [g,v],fire .substApp [x,a,term σ d f,term σ d u,g,v] [p,q])
  | .lam b s =>
    let (c,p) := opening x a σ d b
    let τ := bind (fresh d) σ
    let (t,q) := opening x a τ (d+1) s
    (op .lam [fresh d,c,t],fire .substLam
      [x,fresh d,a,term σ d b,c,term τ (d+1) s,t] [p,q])
  | .forallE b s =>
    let (c,p) := opening x a σ d b
    let τ := bind (fresh d) σ
    let (t,q) := opening x a τ (d+1) s
    (op .pi [fresh d,c,t],fire .substPi
      [x,fresh d,a,term σ d b,c,term τ (d+1) s,t] [p,q])

def replaceAt (x a : Term) (σ : Nat → Term) : Nat → Term :=
  fun i => if σ i = x then a else σ i

theorem opening_result (x a : Term) (σ : Nat → Term) (d : Nat)
    (apart : ∀ i ≥ d, fresh i ≠ x) (e : VExpr) :
    (opening x a σ d e).1 = term (replaceAt x a σ) d e := by
  induction e generalizing σ d with
  | bvar i => by_cases h : σ i = x <;> simp [opening,term,replaceAt,h]
  | sort | const => rfl
  | app f b ihf ihb => simp only [opening,term,ihf σ d apart,ihb σ d apart]
  | lam b s ihb ihs | forallE b s ihb ihs =>
    have extension : replaceAt x a (bind (fresh d) σ) = bind (fresh d) (replaceAt x a σ) := by
      funext i
      cases i with
      | zero => simp [replaceAt,bind,apart d le_rfl]
      | succ => rfl
    simp only [opening,term,ihb σ d apart,ihs _ (d+1) (fun i h => apart i (by omega)),extension]

/-- Every variable in the context has an explicit path through its declarations. -/
theorem lookup_exists (g : List VExpr) (i : Nat) :
    (nameLookup g i).isSome = true ↔ i < g.length := by
  induction g generalizing i with
  | nil => simp [nameLookup]
  | cons a g ih =>
    cases i with
    | zero => simp [nameLookup]
    | succ i =>
      cases h : g[i]? with
      | none =>
        have := List.getElem?_eq_none_iff.mp h
        simp [nameLookup,Nat.not_lt.mpr this]
      | some ty =>
        obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp ((ih i).mpr (List.getElem?_eq_some_iff.mp h).1)
        simp [nameLookup,hp,(List.getElem?_eq_some_iff.mp h).1]

end Instantiation

end Mettapedia.Languages.MM0.LeanLogic
