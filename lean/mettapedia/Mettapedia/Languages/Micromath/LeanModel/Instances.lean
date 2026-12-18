module

public import Mettapedia.Languages.Micromath.LeanModel.Sorts

/-!
# Polymorphic constants at their levels

The question of a declaration with level parameters is a law over them: its
statement is a term over the projections of `X`, as a law's is, and it holds
at any arguments by the kernel's substitution. A use `c.{ls}` is c's value
applied to the packed terms of `ls` (`instTerm`); its typing is c's question at
those terms, and c's guard there is discharged by the level calculus from the
guard of the declaration that uses it: every level of `ls` is natural, and the
chain covers c's bound at `ls`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Micromath.LeanModel

open Terms Term Templates Lean4Lean

/-! ## Guards -/

/-- A right-nested conjunction; `true` when empty. -/
def conjList (V : Vocab) : List Term → Term
  | [] => V.T
  | [x] => x
  | x :: xs => conj V x (conjList V xs)

/-- The conjuncts of a guard: each parameter is natural, and the chain covers
the bound when there is one. -/
def guardTerms (V : Vocab) (ps : List Term) (bound : Option VLevel) : List Term :=
  ps.map (natT V) ++ (bound.map fun b => chainT V (lvlT V ps b)).toList

/-- The terms of `n` level parameters: the projections of `X`, as a law's
parameters are. A declaration without parameters has none (the shape of no
parameters still has a leaf). -/
def formalParams (V : Vocab) (n : Nat) : List Term := ((Shape.ofSize n).paths.take n).map (chain V X)

theorem formalParams_zero (V : Vocab) : formalParams V 0 = [] := rfl

theorem formalParams_length (V : Vocab) (n : Nat) : (formalParams V n).length ≤ n := by
  simp [formalParams]

/-- The path of a projection chain of a root in a shape. -/
def chainPath? (V : Vocab) : (s : Shape) → (rt t : Term) → Option (Path s)
  | .leaf, rt, t => if t = rt then some .here else none
  | .split l r, rt, t =>
    match chainPath? V l (.node (.sym V.p0) rt rt) t with
    | some p => some (.left p)
    | none => (chainPath? V r (.node (.sym V.p1) rt rt) t).map .right

theorem chainPath?_sound (V : Vocab) : (s : Shape) → (rt t : Term) → (p : Path s) →
    chainPath? V s rt t = some p → t = chain V rt p
  | .leaf, rt, t, p, h => by
    simp only [chainPath?] at h
    split at h
    · cases h; rename_i e; simp [chain, e]
    · cases h
  | .split l r, rt, t, p, h => by
    simp only [chainPath?] at h
    split at h
    · rename_i q hq; cases h; simp [chain, chainPath?_sound V l _ t q hq]
    · rename_i hq
      cases e : chainPath? V r (.node (.sym V.p1) rt rt) t with
      | none => simp [e] at h
      | some q => simp [e] at h; subst h; simp [chain, chainPath?_sound V r _ t q e]

namespace Library

variable {base : Facts} (L : Library base)

/-! ## Evaluation at level arguments -/

/-- A named constant as a term, if `t` is one. -/
def constOf? (t : Term) : Option {k : KConst // t = L.K.V.c k} :=
  let ks : List KConst := [.truth, .two, .bvar0, .ctxId, .ctxTail, .falsity]
  match ks.find? (fun k => decide (t = L.K.V.c k)) with
  | some k => if h : t = L.K.V.c k then some ⟨k, h⟩ else none
  | none => none

/-- `t` at `X = Y = A`: projections of `X` become the arguments, named constants
stay, and every other term is evaluated part by part. -/
def evalAt {s : Shape} (A : Args s) : (t : Term) →
    Option ((t' : Term) × TDeriv base ⟨t', t, A.packed L.K.V, A.packed L.K.V⟩)
  | .sym k =>
    match hp : chainPath? L.K.V s X (.sym k) with
    | some p =>
      some ⟨A.get p, by rw [chainPath?_sound L.K.V s X (.sym k) p hp]; exact L.K.params A X (.proj1 _ _) p⟩
    | none =>
      if hk : k = 0 then some ⟨A.packed L.K.V, by subst hk; exact .proj1 _ _⟩
      else if hk1 : k = 1 then some ⟨A.packed L.K.V, by subst hk1; exact .proj2 _ _⟩
      else (L.constOf? (.sym k)).map fun ⟨c, h⟩ => ⟨.sym k, by rw [h]; exact L.K.const c _ _⟩
  | .node f x y =>
    match hp : chainPath? L.K.V s X (.node f x y) with
    | some p =>
      some ⟨A.get p, by rw [chainPath?_sound L.K.V s X (.node f x y) p hp]; exact L.K.params A X (.proj1 _ _) p⟩
    | none => do
      let ⟨x', px⟩ ← evalAt A x
      let ⟨y', py⟩ ← evalAt A y
      return ⟨.node f x' y', .sub2 (.define f x y) px py (.define f x' y') ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

/-- A truth over `X` at `X = Y = A`, with its statement evaluated. -/
def truthAtArgs {s : Shape} (A : Args s) {F F' : Term} (p : L.Truth F)
    (ev : TDeriv base ⟨F', F, A.packed L.K.V, A.packed L.K.V⟩) : L.Truth F' :=
  let x := A.packed L.K.V
  let spec : TDeriv base ⟨L.K.V.T, F, x, x⟩ :=
    .sub1 p (.proj1 x x) (.proj2 x x) (L.K.const .truth x x) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  .sub2 ev (.refl x) (.refl x) spec ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-! ## Polymorphic typings -/

/-- The typing of a declaration with level parameters, as its question proves
it: under the guard over its parameters, its value belongs to its type. -/
structure PolyTyping where
  uvars : Nat
  bound : Option VLevel
  val : Term
  ty : Term
  value : VExpr
  type : VExpr
  typing : L.Truth (imp L.K.V (conjList L.K.V (guardTerms L.K.V (formalParams L.K.V uvars) bound))
    (mem L.K.V val ty))

variable (Lv : LevelLaws base L.K) (Sr : SortLaws base L.K)

/-- The conjunction of guarded facts. -/
def conjListProof (g : Term) : (fs : List Term) → (∀ f ∈ fs, Option (L.Truth (imp L.K.V g f))) →
    Option (L.Truth (imp L.K.V g (conjList L.K.V fs)))
  | [], _ => none
  | [x], h => h x (by simp)
  | x :: y :: ys, h => do
    let px ← h x (by simp)
    let pr ← conjListProof g (y :: ys) fun f hf => h f (List.mem_cons_of_mem _ hf)
    return L.mp (L.mp (L.K.truthAt Lv.andIntro (Args.ofList 3 [g, x, conjList L.K.V (y :: ys)])) px) pr

variable {L} (C : LevelCtx L)

/-- A polymorphic declaration's typing at levels `ls`, under the root
predicate of the declaration that uses it: its value applied to the levels'
terms belongs to its type at them. -/
def LevelCtx.cite (pt : PolyTyping L) (ls : List VLevel) :
    Option ((A : Term) × (ty : Term) ×
      L.Truth (imp L.K.V C.R.G (mem L.K.V (.node pt.val A A) ty))) := do
  if ls.length ≠ pt.uvars then none
  let ts ← ls.mapM (trLevel L.K.V C.ps)
  let args := Args.ofList pt.uvars ts
  let A := args.packed L.K.V
  let G := conjList L.K.V (guardTerms L.K.V (formalParams L.K.V pt.uvars) pt.bound)
  let ⟨G', pG⟩ ← L.evalAt args G
  let ⟨ty', pty⟩ ← L.evalAt args pt.ty
  let memF : TDeriv base ⟨mem L.K.V (.node pt.val A A) ty', mem L.K.V pt.val pt.ty, A, A⟩ :=
    .sub2 (.define (.sym (L.K.V.op .mem)) pt.val pt.ty) (.define pt.val A A) pty
      (.define (.sym (L.K.V.op .mem)) (.node pt.val A A) ty') ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  let impF : TDeriv base ⟨imp L.K.V G' (mem L.K.V (.node pt.val A A) ty'), imp L.K.V G (mem L.K.V pt.val pt.ty), A, A⟩ :=
    .sub2 (.define (.sym (L.K.V.op .imp)) G (mem L.K.V pt.val pt.ty)) pG memF
      (.define (.sym (L.K.V.op .imp)) G' (mem L.K.V (.node pt.val A A) ty')) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  let inst := L.truthAtArgs args pt.typing impF
  -- the guard at the levels, from the root predicate
  if hG : G' = conjList L.K.V (guardTerms L.K.V ts pt.bound) then
    let facts : ∀ f ∈ guardTerms L.K.V ts pt.bound, Option (L.Truth (imp L.K.V C.R.G f)) := fun f _ =>
      -- a parameter's term is natural; the chain covers the bound at the levels
      (ls.findSome? fun l =>
        if h : natT L.K.V (lvlT L.K.V C.ps l) = f then (C.nat Lv l).map (h ▸ ·) else none) <|>
      (pt.bound.bind fun b =>
        if h : chainT L.K.V (lvlT L.K.V C.ps (b.inst ls)) = f then (C.chainFor Lv Sr (b.inst ls)).map (h ▸ ·)
        else none)
    let pg ← L.conjListProof Lv C.R.G (guardTerms L.K.V ts pt.bound) facts
    let chained := L.mp (L.mp (L.K.truthAt Lv.impTrans
      (Args.ofList 3 [C.R.G, G', mem L.K.V (.node pt.val A A) ty'])) (hG ▸ pg)) inst
    return ⟨A, ty', chained⟩
  else none

end Library

end Mettapedia.Languages.Micromath.LeanModel
