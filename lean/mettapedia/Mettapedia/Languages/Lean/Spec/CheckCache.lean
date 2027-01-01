module

public import Mettapedia.Languages.Lean.Spec.CheckDecl
public import Std.Data.HashMap

/-!
# The checker with a task cache

The checker's search (`Check.run`) answers the premises of a rule one level of fuel down, and the
same premise is met many times: a definition's value may pose a million premises of which a few
tens of thousands are distinct. The cached search (`runC`) answers each premise once and reads the
answer back afterwards, and it decides exactly what the search decides (`runC_eq_run`), so the
search's soundness carries over unchanged (`runC_sound`).

* **The step functions over a computation** (`toSortM` … `runChainAtM`): the checker's step
  functions, written once more over any monad, the premises answered by `rec : Task → m (Res Expr)`.
* **Computations with a determined result** (`SimM`): state computations over a cache that, from
  every cache satisfying an invariant, give one result and keep the invariant. The result of such
  a computation (`SimM.res`) commutes with the monad, so each step function over such
  computations has the checker's step function at the results of its premises for its result
  (`res_toSortM` … `res_runChainAtM`).
* **The cache** (`Entry`, `CacheInv`): for each task, an answer other than the end of the fuel
  with the fuel it was found at, which is the search's answer at every larger fuel (`run_mono`),
  and a fuel up to which the search ends with the fuel. An answer is never read below the fuel it
  was found at, so a cached answer never replaces an end of the fuel at a smaller fuel.
* **The cached search** (`runCS`, `runC`): at each level, a task the search answers without a
  premise is answered at once (`leaf?`, exact by `stepAt_leaf`); another is read from the cache,
  or searched with its premises answered by the cached search one level down and stored (`memo`).
* **The cached checks** (`sortResC`, `checkResC`, `checkDeclC`, `checkBC`, `arithAdmitC`): the
  checker's checks, each running the cached search from the empty cache, deciding exactly as the
  checker does (`checkDeclC_eq` and its companions).
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

open Lean4Lean

namespace Check

open NatLitArith (NatOp natE zeroE succC litE)

deriving instance Hashable for Lean4Lean.VLevel
deriving instance Hashable for Expr
deriving instance DecidableEq, Hashable for LocalDecl
deriving instance DecidableEq, Hashable for Task

/-! ## 1. The cache and computations with a determined result -/

/-- **What a cache holds for a task**: the search ends with the fuel at every fuel up to `outTo`,
and, when `ans = some (n, r)`, its answer is `r` at every fuel from `n` on. -/
structure Entry where
  outTo : Nat
  ans : Option (Nat × Res Expr)

/-- **A cache of the search's answers**, by task. -/
abbrev Cache := Std.HashMap Task Entry

section Sim

variable (P : Cache → Prop)

/-- A state computation whose result is the same from every cache satisfying `P`, which it
keeps. -/
def Det {α : Type} (g : Cache → α × Cache) : Prop := ∃ a, ∀ c, P c → (g c).1 = a ∧ P (g c).2

/-- **Computations with a determined result**, over caches satisfying `P`. -/
def SimM (α : Type) : Type := { g : Cache → α × Cache // Det P g }

instance : Monad (SimM P) where
  pure a := ⟨fun c => (a, c), a, fun _ h => ⟨rfl, h⟩⟩
  bind x k := ⟨fun c => let p := x.1 c; (k p.1).1 p.2, by
    obtain ⟨a, ha⟩ := x.2
    obtain ⟨b, hb⟩ := (k a).2
    refine ⟨b, fun c hc => ?_⟩
    obtain ⟨h1, h2⟩ := ha c hc
    show ((k (x.1 c).1).1 (x.1 c).2).1 = b ∧ P ((k (x.1 c).1).1 (x.1 c).2).2
    rw [h1]
    exact hb _ h2⟩

variable {P}

/-- **The result** of a computation with a determined result. -/
noncomputable def SimM.res {α : Type} (x : SimM P α) : α := Classical.choose x.2

theorem SimM.spec {α : Type} (x : SimM P α) {c : Cache} (hc : P c) :
    (x.1 c).1 = x.res ∧ P (x.1 c).2 := Classical.choose_spec x.2 c hc

theorem SimM.res_ite {α : Type} (c : Prop) [Decidable c] (x y : SimM P α) :
    (if c then x else y).res = if c then x.res else y.res := by
  by_cases h : c <;> simp [h]

variable {c₀ : Cache} (h₀ : P c₀)
include h₀

theorem SimM.res_pure {α : Type} (a : α) : (pure a : SimM P α).res = a :=
  ((SimM.spec (pure a : SimM P α) h₀).1).symm

theorem SimM.res_bind {α β : Type} (x : SimM P α) (k : α → SimM P β) :
    (x >>= k).res = (k x.res).res := by
  have h := SimM.spec (x >>= k) h₀
  obtain ⟨hx1, hx2⟩ := SimM.spec x h₀
  have hk := SimM.spec (k x.res) hx2
  rw [← h.1, ← hk.1]
  show ((k (x.1 c₀).1).1 (x.1 c₀).2).1 = _
  rw [hx1]

end Sim

/-- A search answering through computations, read at their results. -/
noncomputable abbrev resOf {P : Cache → Prop} (rec : Task → SimM P (Res Expr)) : Task → Res Expr :=
  fun t => (rec t).res

/-! ## 2. Answers over a computation -/

section Combinators

variable {m : Type → Type} [Monad m] {α β : Type}

/-- `Res.bind` over a computation. -/
@[inline] def bindR (x : m (Res α)) (f : α → m (Res β)) : m (Res β) := do
  match ← x with
  | .ok a => f a
  | .no => pure .no
  | .out => pure .out

/-- `Res.map` over a computation. -/
@[inline] def mapR (f : α → β) (x : m (Res α)) : m (Res β) := do
  return (← x).map f

/-- `Res.orElse` over a computation. -/
@[inline] def orElseR (x : m (Res α)) (g : Unit → m (Res α)) : m (Res α) := do
  match ← x with
  | .no => g ()
  | r => pure r

/-- `Res.bindElse` over a computation. -/
@[inline] def bindElseR (x : m (Res α)) (f : α → m (Res β)) (g : Unit → m (Res β)) :
    m (Res β) := do
  match ← x with
  | .ok a => f a
  | .no => g ()
  | .out => pure .out

/-- `Res.findSome` over a computation. -/
def findSomeR (f : α → m (Res β)) : List α → m (Res β)
  | [] => pure .no
  | a :: as => orElseR (f a) fun _ => findSomeR f as

end Combinators

/-! ## 3. The step functions over a computation -/

section Steps

variable {m : Type → Type} [Monad m]

def toSortM (rec : Task → m (Res Expr)) (Γ : List LocalDecl) : Expr → m (Res VLevel)
  | .sort u => pure (.ok u)
  | T => do
    let r ← rec (.whnfTy Γ T)
    pure (match r with
      | .ok (.sort u) => .ok u
      | .out => .out
      | _ => .no)

def toPiM (rec : Task → m (Res Expr)) (Γ : List LocalDecl) : Expr → m (Res (Expr × Expr))
  | .forallE A B => pure (.ok (A, B))
  | T => do
    let r ← rec (.whnfTy Γ T)
    pure (match r with
      | .ok (.forallE A B) => .ok (A, B)
      | .out => .out
      | _ => .no)

def convM (rec : Task → m (Res Expr)) (Γ : List LocalDecl) (T T' : Expr) : m (Res Unit) :=
  if T.eqB T' then pure (.ok ())
  else bindR (rec (.synth Γ T T')) fun S => mapR (fun _ => ()) (toSortM rec Γ S)

def argJM (rec : Task → m (Res Expr)) (Γ : List LocalDecl) (T a a' : Expr) : m (Res Expr) :=
  bindR (toPiM rec Γ T) fun AB =>
  bindR (rec (.synth Γ a a')) fun A' =>
  mapR (fun _ => AB.2.inst a) (convM rec Γ A' AB.1)

def typedAtM (rec : Task → m (Res Expr)) (Γ : List LocalDecl) (e T : Expr) : m (Res Unit) :=
  bindR (rec (.synth Γ e e)) fun T' => convM rec Γ T' T

def natLitOKM (ext : Bool) (E : Env) (rec : Task → m (Res Expr)) (Γ : List LocalDecl) (n : Nat) :
    m (Res Unit) :=
  match E.lookup natName with
  | some ci =>
    if ext && ci.isNatInductB then
      bindR (typedAtM rec Γ zeroE natE) fun _ =>
        match n with
        | 0 => pure (.ok ())
        | _ + 1 => typedAtM rec Γ succC (.forallE natE natE)
    else pure .no
  | none => pure .no

def strLitOKM (ext : Bool) (E : Env) (safety : DefinitionSafety) (rec : Task → m (Res Expr))
    (Γ : List LocalDecl) (s : String) : m (Res Unit) :=
  match E.lookup stringName with
  | some ci =>
    if ext && decide (constAllowed safety ci) then
      bindR (rec (.synth Γ (strLitToConstructor s) (strLitToConstructor s))) fun T =>
        convM rec Γ T (.const stringName [])
    else pure .no
  | none => pure .no

def isPropM (U : Nat) (rec : Task → m (Res Expr)) (Γ : List LocalDecl) (p : Expr) :
    m (Res Unit) :=
  bindR (rec (.synth Γ p p)) fun S =>
  bindR (toSortM rec Γ S) fun u => pure (.guard (decide (u.WF U ∧ u ≈ .zero)))

def walkM (guard : Nat → Expr → Expr → Expr → m (Res Unit)) :
    Nat → Expr → List Expr → m (Res (List Expr × List Expr × List Expr))
  | _, r, [] => pure (.ok ([r], [], []))
  | k, .forallE A B, v :: vs =>
    bindR (guard k v A B) fun _ =>
    mapR (fun w => (.forallE A B :: w.1, A :: w.2.1, B :: w.2.2))
      (walkM guard (k + 1) (B.inst v) vs)
  | _, _, _ :: _ => pure .no

def projGuardM (pg : ProjGuardPolicy) (U : Nat) (rec : Task → m (Res Expr)) (Γ : List LocalDecl)
    (nP : Nat) (sl : VLevel) (k : Nat) (dom body : Expr) : m (Res Unit) :=
  if decide (nP ≤ k) && !neverPropB pg sl && body.hasLooseBVar 0 then isPropM U rec Γ dom
  else pure (.ok ())

def projAtM (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (U : Nat) (rec : Task → m (Res Expr))
    (Γ : List LocalDecl) (tn : Name) (i : Nat) (s₁ T : Expr) : m (Res Expr) :=
  if ext = true then
    match structRec? E tn with
    | some r =>
      bindR (rec (.whnfTy Γ T)) fun T' =>
      match spine T' [] with
      | (.const tn' ls, args) =>
        if nameEqB tn' tn ∧ i < r.nF ∧ args.length = r.nP + r.nI ∧ ls.length = r.indU ∧
            ls.length = r.ctorU ∧ (∀ l ∈ ls, l.WF U) ∧ r.ctorTy.LevelWF r.ctorU then
          bindR (typedAtM rec Γ T' (.sort (r.lT.inst ls))) fun _ =>
          bindR (walkM (fun k _ d b => projGuardM pg U rec Γ r.nP (r.lT.inst ls) k d b) 0
              (r.ctorTy.instL ls)
              (args.take r.nP ++ (List.range i).map fun j => .proj tn j s₁)) fun w =>
          match w.1.getD (r.nP + i) (.sort .zero) with
          | .forallE fieldTy _ =>
            bindR (rec (.synth Γ fieldTy fieldTy)) fun S' =>
            bindR (toSortM rec Γ S') fun fl =>
            pure ((Res.guard (neverPropB pg (r.lT.inst ls) || decide (fl ≈ .zero))).map fun _ =>
              fieldTy)
          | _ => pure .no
        else pure .no
      | _ => pure .no
    | none => pure .no
  else pure .no

def projJM (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (U : Nat) (rec : Task → m (Res Expr))
    (Γ : List LocalDecl) (tn : Name) (i : Nat) (s₁ s₂ : Expr) : m (Res Expr) :=
  bindR (rec (.synth Γ s₁ s₂)) fun T => projAtM ext pg E U rec Γ tn i s₁ T

def projBetaJM (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (U : Nat)
    (rec : Task → m (Res Expr)) (Γ : List LocalDecl) (tn : Name) (i : Nat) (s : Expr) :
    m (Res (Expr × Expr)) :=
  match structRec? E tn, spine s [] with
  | some r, (.const c ls, args) =>
    if ext = true ∧ nameEqB c r.ctorNm ∧ i < r.nF ∧ args.length = r.nP + r.nF ∧
        ls.length = r.ctorU then
      match args[r.nP + i]? with
      | some val =>
        bindR (projJM ext pg E U rec Γ tn i s s) fun T =>
        bindR (rec (.synth Γ val val)) fun T' =>
        bindR (convM rec Γ T' T) fun _ =>
        mapR (fun _ => (val, T))
          (walkM (fun _ v d _ => typedAtM rec Γ v d) 0 (r.ctorTy.instL ls) args)
      | none => pure .no
    else pure .no
  | _, _ => pure .no

def congM (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (U : Nat) (safety : DefinitionSafety)
    (rec : Task → m (Res Expr)) (Γ : List LocalDecl) : Expr → Expr → m (Res Expr)
  | .bvar i, .bvar j => pure (if i = j then .ofOption (localTy? Γ i) else .no)
  | .sort l, .sort l' =>
    pure (if l.WF U ∧ l'.WF U ∧ l ≈ l' then .ok (.sort (.succ l)) else .no)
  | .const c ls, .const c' ls' =>
    pure (if nameEqB c c' then .ofOption (constJ E U safety c ls ls') else .no)
  | .app f a, .app f' a' => bindR (rec (.synth Γ f f')) fun T => argJM rec Γ T a a'
  | .lam A b, .lam A' b' =>
    bindR (rec (.synth Γ A A')) fun S =>
    bindR (toSortM rec Γ S) fun _ =>
    mapR (.forallE A) (rec (.synth (.cdecl A :: Γ) b b'))
  | .forallE A b, .forallE A' b' =>
    bindR (rec (.synth Γ A A')) fun S =>
    bindR (toSortM rec Γ S) fun u =>
    bindR (rec (.synth (.cdecl A :: Γ) b b')) fun S' =>
    mapR (fun v => .sort (.imax u v)) (toSortM rec (.cdecl A :: Γ) S')
  | .letE A v b, .letE A' v' b' =>
    if ext = true then
      bindR (rec (.synth Γ A A')) fun S =>
      bindR (toSortM rec Γ S) fun _ =>
      bindR (rec (.synth Γ v v')) fun T =>
      bindR (convM rec Γ T A) fun _ =>
      mapR (·.inst v) (rec (.synth (.ldecl A v :: Γ) b b'))
    else pure .no
  | .lit (.natVal n), .lit (.natVal n') =>
    if n = n' then mapR (fun _ => .const natName []) (natLitOKM ext E rec Γ n) else pure .no
  | .lit (.strVal s), .lit (.strVal s') =>
    if s = s' then mapR (fun _ => .const stringName []) (strLitOKM ext E safety rec Γ s)
    else pure .no
  | .proj tn i s, .proj tn' i' s' =>
    if nameEqB tn tn' ∧ i = i' then projJM ext pg E U rec Γ tn i s s' else pure .no
  | _, _ => pure .no

def etaStructLM (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (U : Nat)
    (safety : DefinitionSafety) (rec : Task → m (Res Expr)) (Γ : List LocalDecl) (e c : Expr) :
    m (Res Expr) :=
  match spine c [] with
  | (.const cn ls, args) =>
    match E.lookup cn with
    | some (.ctorInfo _ _ _ tn _ _ _ _) =>
      match structRec? E tn with
      | some r =>
        if ext = true ∧ nameEqB cn r.ctorNm ∧ r.nI = 0 ∧ r.isRec = false ∧
            r.nP ≤ args.length ∧ ls.length = r.indU ∧
            headIsConstNamed cn (spine e []).1 = false then
          bindR (rec (.synth Γ e e)) fun T₁ =>
          bindR (rec (.synth Γ (etaExpand tn r.ctorNm ls (args.take r.nP) r.nF e)
            (etaExpand tn r.ctorNm ls (args.take r.nP) r.nF e))) fun T₂ =>
          bindR (congM ext pg E U safety rec Γ
            (etaExpand tn r.ctorNm ls (args.take r.nP) r.nF e) c) fun T₃ =>
          bindR (convM rec Γ T₁ ((Expr.const tn ls).appN (args.take r.nP))) fun _ =>
          bindR (convM rec Γ T₂ ((Expr.const tn ls).appN (args.take r.nP))) fun _ =>
          mapR (fun _ => (Expr.const tn ls).appN (args.take r.nP))
            (convM rec Γ T₃ ((Expr.const tn ls).appN (args.take r.nP)))
        else pure .no
      | none => pure .no
    | _ => pure .no
  | _ => pure .no

def etaStructJM (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (U : Nat)
    (safety : DefinitionSafety) (rec : Task → m (Res Expr)) (Γ : List LocalDecl) (e₁ e₂ : Expr) :
    m (Res Expr) :=
  orElseR (etaStructLM ext pg E U safety rec Γ e₁ e₂) fun _ =>
    etaStructLM ext pg E U safety rec Γ e₂ e₁

def closeJM (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (U : Nat) (safety : DefinitionSafety)
    (rec : Task → m (Res Expr)) (Γ : List LocalDecl) (x e T : Expr) : m (Res Unit) :=
  if x.eqB e then pure (.ok ())
  else bindR (congM ext pg E U safety rec Γ x e) fun T' => convM rec Γ T' T

def spineCongM (rec : Task → m (Res Expr)) (Γ : List LocalDecl) :
    Expr → Expr → Expr → List Expr → m (Res Expr)
  | _, _, T, [] => pure (.ok T)
  | f, f', T, a :: as =>
    bindR (argJM rec Γ T a a) fun R => spineCongM rec Γ (.app f a) (.app f' a) R as

def eqStepAtM (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (U : Nat) (safety : DefinitionSafety)
    (rec : Task → m (Res Expr)) (Γ : List LocalDecl) (e : Expr) (df : Equation) :
    m (Res (Expr × Expr)) :=
  match eqMatch df e with
  | some (ls, args) =>
    if eqAllowed safety df ∧ df.lhs.LevelWF df.uvars ∧ df.rhs.LevelWF df.uvars ∧
        df.type.LevelWF df.uvars ∧ (∀ l ∈ ls, l.WF U) ∧ ls.length = df.uvars then
      bindR (rec (.synth Γ ((df.lhs.instL ls).appN args) (betaN (df.lhs.instL ls) args)))
        fun T₀ =>
      bindR (spineCongM rec Γ (df.lhs.instL ls) (df.rhs.instL ls) (df.type.instL ls) args)
        fun T₁ =>
      bindR (convM rec Γ T₁ T₀) fun _ =>
      mapR (fun _ => ((df.rhs.instL ls).appN args, T₀))
        (closeJM ext pg E U safety rec Γ (betaN (df.lhs.instL ls) args) e T₀)
    else pure .no
  | none => pure .no

def eqStepM (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation) (U : Nat)
    (safety : DefinitionSafety) (rec : Task → m (Res Expr)) (Γ : List LocalDecl) (e : Expr) :
    m (Res (Expr × Expr)) :=
  findSomeR (eqStepAtM ext pg E U safety rec Γ e) eqL

def ctorForM (E : Env) (rec : Task → m (Res Expr)) (Γ : List LocalDecl) (p a : Expr) :
    m (Res Expr) :=
  match spine p [] with
  | (.const C _, _) =>
    if (match (spine a []).1 with
        | .const C' _ => nameEqB C' C
        | _ => false) then pure .no
    else
      match E.lookup C with
      | some (.ctorInfo _ _ _ tn _ _ _ _) =>
        match structRec? E tn with
        | some r =>
          if nameEqB C r.ctorNm ∧ (r.nF = 0 ∨ r.nI = 0 ∧ r.isRec = false) then
            bindR (rec (.synth Γ a a)) fun T =>
            bindR (rec (.whnfTy Γ T)) fun T' =>
            pure (match spine T' [] with
              | (.const tn' ls, args) =>
                if nameEqB tn' tn ∧ r.nP ≤ args.length then
                  .ok (etaExpand tn C ls (args.take r.nP) r.nF a)
                else .no
              | _ => .no)
          else pure .no
        | none => pure .no
      | _ => pure .no
  | _ => pure .no

def argStepJM (rec : Task → m (Res Expr)) (Γ : List LocalDecl) (T a S : Expr) : m (Res Expr) :=
  bindR (toPiM rec Γ T) fun AB => mapR (fun _ => AB.2.inst a) (convM rec Γ S AB.1)

def arithStepJM (arithL : List NatOp) (rec : Task → m (Res Expr)) (Γ : List LocalDecl)
    (f a : Expr) (sa : Unit → m (Res (Expr × Expr))) : m (Res (Expr × Expr)) :=
  orElseR (pure (Res.ofOption (arithJ arithL (.app f a)))) fun _ =>
    if arithArgB arithL (.app f a) then
      bindR (sa ()) fun p =>
      bindR (rec (.synth Γ f f)) fun T =>
      mapR (fun R => (Expr.app f p.1, R)) (argStepJM rec Γ T a p.2)
    else pure .no

def zeroArgJM (ext : Bool) (E : Env) (rec : Task → m (Res Expr)) (Γ : List LocalDecl) :
    Expr → m (Res (Expr × Expr))
  | .const c [] =>
    if nameEqB c natZeroName then mapR (fun _ => (litE 0, natE)) (natLitOKM ext E rec Γ 0)
    else pure .no
  | _ => pure .no

def succArgJM (ext : Bool) (E : Env) (rec : Task → m (Res Expr)) (Γ : List LocalDecl)
    (f a : Expr) (sa : Unit → m (Res (Expr × Expr))) : m (Res (Expr × Expr)) :=
  match f with
  | .const c [] =>
    if nameEqB c natSuccName then
      match a with
      | .lit (.natVal n) =>
        mapR (fun _ => (litE (n + 1), natE)) (natLitOKM ext E rec Γ (n + 1))
      | _ =>
        bindR (sa ()) fun p =>
        bindR (rec (.synth Γ f f)) fun T =>
        mapR (fun R => (Expr.app f p.1, R)) (argStepJM rec Γ T a p.2)
    else pure .no
  | _ => pure .no

def betaJM (rec : Task → m (Res Expr)) (Γ : List LocalDecl) : Expr → Expr → m (Res (Expr × Expr))
  | .lam A b, a =>
    bindR (rec (.synth (.cdecl A :: Γ) b b)) fun B =>
    bindR (rec (.synth Γ a a)) fun A' =>
    mapR (fun _ => (b.inst a, B.inst a)) (convM rec Γ A' A)
  | _, _ => pure .no

def stepJM (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (arithL : List NatOp) (U : Nat) (safety : DefinitionSafety) (rec : Task → m (Res Expr))
    (Γ : List LocalDecl) (δ ν : Bool) : Expr → m (Res (Expr × Expr))
  | .app f a =>
    orElseR (if ν then
        succArgJM ext E rec Γ f a fun _ => stepJM ext pg E eqL arithL U safety rec Γ true true a
      else pure .no) fun _ =>
    orElseR (betaJM rec Γ f a) fun _ =>
    orElseR (eqStepM ext pg E eqL U safety rec Γ (.app f a)) fun _ =>
    orElseR (arithStepJM arithL rec Γ f a fun _ =>
      stepJM ext pg E eqL arithL U safety rec Γ true true a) fun _ =>
    bindElseR (stepJM ext pg E eqL arithL U safety rec Γ δ false f)
      (fun p => mapR (fun R => (Expr.app p.1 a, R)) (argJM rec Γ p.2 a a)) fun _ =>
    match majorPat eqL (.app f a) with
    | some pat =>
      bindElseR (stepJM ext pg E eqL arithL U safety rec Γ true false a)
        (fun p =>
          bindR (rec (.synth Γ f f)) fun T =>
          mapR (fun R => (Expr.app f p.1, R)) (argStepJM rec Γ T a p.2))
        fun _ =>
          bindR (ctorForM E rec Γ pat a) fun a' =>
          bindR (rec (.synth Γ f f)) fun T =>
          mapR (fun R => (Expr.app f a', R)) (argJM rec Γ T a a')
    | none => pure .no
  | .const c ls =>
    orElseR (if ν then zeroArgJM ext E rec Γ (.const c ls) else pure .no) fun _ =>
    orElseR (eqStepM ext pg E eqL U safety rec Γ (.const c ls)) fun _ =>
      pure (if δ = true then .ofOption (deltaJ E U safety c ls) else .no)
  | .letE A v b =>
    if ext = true then
      bindR (rec (.synth Γ v v)) fun A' =>
      bindR (rec (.synth (.ldecl A v :: Γ) b b)) fun B =>
      mapR (fun _ => (b.inst v, B.inst v)) (convM rec Γ A' A)
    else pure .no
  | .bvar i => pure (if ext = true then .ofOption (localVal? Γ i) else .no)
  | .lit (.natVal n) =>
    if δ = true then
      mapR (fun _ => (natLitToConstructor n, .const natName [])) (natLitOKM ext E rec Γ n)
    else pure .no
  | .lit (.strVal s) =>
    if δ = true then
      mapR (fun _ => (strLitToConstructor s, .const stringName []))
        (strLitOKM ext E safety rec Γ s)
    else pure .no
  | .proj tn i s =>
    orElseR (projBetaJM ext pg E U rec Γ tn i s) fun _ =>
      bindR (stepJM ext pg E eqL arithL U safety rec Γ true false s) fun p =>
      mapR (fun T => (.proj tn i p.1, T)) (projAtM ext pg E U rec Γ tn i s p.2)
  | .sort _ | .lam _ _ | .forallE _ _ => pure .no

def transLM (rec tail : Task → m (Res Expr)) (Γ : List LocalDecl) (w T e₂ : Expr) :
    m (Res Expr) :=
  bindR (tail (.synth Γ w e₂)) fun T₂ => mapR (fun _ => T) (convM rec Γ T₂ T)

def transRM (rec tail : Task → m (Res Expr)) (Γ : List LocalDecl) (e₁ w T : Expr) :
    m (Res Expr) :=
  bindR (tail (.synth Γ e₁ w)) fun T₁ => mapR (fun _ => T₁) (convM rec Γ T T₁)

def etaLM (rec : Task → m (Res Expr)) (Γ : List LocalDecl) (A b e : Expr) : m (Res Expr) :=
  bindR (rec (.synth Γ e e)) fun T =>
  bindR (toPiM rec Γ T) fun AB =>
  bindR (convM rec Γ (.forallE AB.1 AB.2) (.forallE A AB.2)) fun _ =>
  bindR (rec (.synth Γ (.lam A b) (.lam A (.app e.lift (.bvar 0))))) fun T₁ =>
  mapR (fun _ => .forallE A AB.2) (convM rec Γ T₁ (.forallE A AB.2))

def etaJM (rec : Task → m (Res Expr)) (Γ : List LocalDecl) : Expr → Expr → m (Res Expr)
  | .lam _ _, .lam _ _ => pure .no
  | .lam A b, e => etaLM rec Γ A b e
  | e, .lam A b => etaLM rec Γ A b e
  | _, _ => pure .no

def irrelOrElseM (U : Nat) (rec : Task → m (Res Expr)) (Γ : List LocalDecl) (h h' : Expr)
    (fallback : Unit → m (Res Expr)) : m (Res Expr) :=
  if mayBeProof h then
    bindElseR (rec (.synth Γ h h))
      (fun p =>
        bindElseR (isPropM U rec Γ p)
          (fun _ =>
            bindR (rec (.synth Γ h' h')) fun p' =>
            mapR (fun _ => p) (convM rec Γ p' p))
          fallback)
      fallback
  else fallback ()

def unfoldJM (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (arithL : List NatOp) (U : Nat) (safety : DefinitionSafety) (rec tail : Task → m (Res Expr))
    (Γ : List LocalDecl) (e₁ e₂ : Expr) : m (Res Expr) :=
  bindElseR (stepJM ext pg E eqL arithL U safety rec Γ true false e₁)
    (fun p => transLM rec tail Γ p.1 p.2 e₂) fun _ =>
  bindElseR (stepJM ext pg E eqL arithL U safety rec Γ true false e₂)
    (fun p => transRM rec tail Γ e₁ p.1 p.2) fun _ => pure .no

def synthStepAtM (ir : Bool) (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (arithL : List NatOp) (U : Nat) (safety : DefinitionSafety)
    (rec : Task → m (Res Expr)) (tail : Bool → Task → m (Res Expr))
    (Γ : List LocalDecl) (e₁ e₂ : Expr) : m (Res Expr) :=
  if e₁.eqB e₂ then congM ext pg E U safety rec Γ e₁ e₁
  else if literal e₁ && literal e₂ then pure .no
  else
    bindElseR (stepJM ext pg E eqL arithL U safety rec Γ false false e₁)
      (fun p => transLM rec (tail ir) Γ p.1 p.2 e₂) fun _ =>
    bindElseR (stepJM ext pg E eqL arithL U safety rec Γ false false e₂)
      (fun p => transRM rec (tail ir) Γ e₁ p.1 p.2) fun _ =>
    let body : Unit → m (Res Expr) := fun _ =>
      orElseR (if headsDiffer e₁ e₂ then
          orElseR (unfoldJM ext pg E eqL arithL U safety rec (tail false) Γ e₁ e₂) fun _ =>
            congM ext pg E U safety rec Γ e₁ e₂
        else
          orElseR (congM ext pg E U safety rec Γ e₁ e₂) fun _ =>
            unfoldJM ext pg E eqL arithL U safety rec (tail false) Γ e₁ e₂) fun _ =>
      orElseR (etaJM rec Γ e₁ e₂) fun _ => etaStructJM ext pg E U safety rec Γ e₁ e₂
    if ir then irrelOrElseM U rec Γ e₁ e₂ body else body ()

def whnfStepM (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (arithL : List NatOp) (U : Nat) (safety : DefinitionSafety) (rec tail : Task → m (Res Expr))
    (Γ : List LocalDecl) : Expr → m (Res Expr)
  | .sort u => pure (.ok (.sort u))
  | .forallE A B => pure (.ok (.forallE A B))
  | T =>
    bindElseR (stepJM ext pg E eqL arithL U safety rec Γ true false T)
      (fun p => bindR (toSortM rec Γ p.2) fun _ => tail (.whnfTy Γ p.1)) fun _ =>
        pure (.ok T)

def stepAtM (ir : Bool) (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (arithL : List NatOp) (U : Nat) (safety : DefinitionSafety)
    (rec : Task → m (Res Expr)) (tail : Bool → Task → m (Res Expr)) :
    Task → m (Res Expr)
  | .synth Γ e₁ e₂ => synthStepAtM ir ext pg E eqL arithL U safety rec tail Γ e₁ e₂
  | .whnfTy Γ T => whnfStepM ext pg E eqL arithL U safety rec (tail true) Γ T

def runChainAtM (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (arithL : List NatOp) (U : Nat) (safety : DefinitionSafety) (rec : Task → m (Res Expr)) :
    Nat → Bool → Task → m (Res Expr)
  | 0, ir => stepAtM ir ext pg E eqL arithL U safety rec fun _ _ => pure .out
  | chain + 1, ir =>
    stepAtM ir ext pg E eqL arithL U safety rec
      (runChainAtM ext pg E eqL arithL U safety rec chain)

end Steps

/-! ## 4. Results of the step functions over computations with a determined result

Each step function over computations with a determined result has, for its result, the checker's
step function at the results of its premises. -/

section Results

variable {P : Cache → Prop} {c₀ : Cache} (h₀ : P c₀)
include h₀

variable {α β : Type}

theorem res_bindR (x : SimM P (Res α)) (f : α → SimM P (Res β)) :
    (bindR x f).res = x.res.bind fun a => (f a).res := by
  unfold bindR
  rw [SimM.res_bind h₀]
  cases x.res with
  | ok a => rfl
  | no => exact SimM.res_pure h₀ _
  | out => exact SimM.res_pure h₀ _

theorem res_mapR (f : α → β) (x : SimM P (Res α)) : (mapR f x).res = x.res.map f := by
  unfold mapR
  rw [SimM.res_bind h₀, SimM.res_pure h₀]

theorem res_orElseR (x : SimM P (Res α)) (g : Unit → SimM P (Res α)) :
    (orElseR x g).res = x.res.orElse fun _ => (g ()).res := by
  unfold orElseR
  rw [SimM.res_bind h₀]
  cases x.res with
  | ok a => exact SimM.res_pure h₀ _
  | no => rfl
  | out => exact SimM.res_pure h₀ _

theorem res_bindElseR (x : SimM P (Res α)) (f : α → SimM P (Res β))
    (g : Unit → SimM P (Res β)) :
    (bindElseR x f g).res = x.res.bindElse (fun a => (f a).res) fun _ => (g ()).res := by
  unfold bindElseR
  rw [SimM.res_bind h₀]
  cases x.res with
  | ok a => rfl
  | no => rfl
  | out => exact SimM.res_pure h₀ _

theorem res_findSomeR (f : α → SimM P (Res β)) :
    ∀ l : List α, (findSomeR f l).res = Res.findSome (fun a => (f a).res) l
  | [] => SimM.res_pure h₀ _
  | a :: as => by
    rw [findSomeR, res_orElseR h₀, Res.findSome]
    congr 1
    funext _
    exact res_findSomeR f as

variable (rec : Task → SimM P (Res Expr))

theorem res_toSortM (Γ : List LocalDecl) (T : Expr) :
    (toSortM rec Γ T).res = toSort (resOf rec) Γ T := by
  cases T <;> (simp only [toSortM, toSort, SimM.res_bind h₀, SimM.res_pure h₀]; try rfl)

theorem res_toPiM (Γ : List LocalDecl) (T : Expr) :
    (toPiM rec Γ T).res = toPi (resOf rec) Γ T := by
  cases T <;> (simp only [toPiM, toPi, SimM.res_bind h₀, SimM.res_pure h₀]; try rfl)

theorem res_convM (Γ : List LocalDecl) (T T' : Expr) :
    (convM rec Γ T T').res = conv (resOf rec) Γ T T' := by
  unfold convM conv
  split
  · exact SimM.res_pure h₀ _
  · simp only [res_bindR h₀, res_mapR h₀, res_toSortM h₀]

theorem res_argJM (Γ : List LocalDecl) (T a a' : Expr) :
    (argJM rec Γ T a a').res = argJ (resOf rec) Γ T a a' := by
  simp only [argJM, argJ, res_bindR h₀, res_mapR h₀, res_toPiM h₀, res_convM h₀]

theorem res_typedAtM (Γ : List LocalDecl) (e T : Expr) :
    (typedAtM rec Γ e T).res = typedAt (resOf rec) Γ e T := by
  simp only [typedAtM, typedAt, res_bindR h₀, res_convM h₀]

theorem res_natLitOKM (ext : Bool) (E : Env) (Γ : List LocalDecl) (n : Nat) :
    (natLitOKM ext E rec Γ n).res = natLitOK ext E (resOf rec) Γ n := by
  cases hl : E.lookup natName with
  | none => simp only [natLitOKM, natLitOK, hl]; exact SimM.res_pure h₀ _
  | some ci =>
    cases hb : (ext && ci.isNatInductB)
    · simp only [natLitOKM, natLitOK, hl, hb, Bool.false_eq_true, ↓reduceIte]
      exact SimM.res_pure h₀ _
    · cases n with
      | zero =>
        simp only [natLitOKM, natLitOK, hl, hb, ↓reduceIte, res_bindR h₀, res_typedAtM h₀,
          SimM.res_pure h₀]
      | succ n =>
        simp only [natLitOKM, natLitOK, hl, hb, ↓reduceIte, res_bindR h₀, res_typedAtM h₀]

theorem res_strLitOKM (ext : Bool) (E : Env) (safety : DefinitionSafety) (Γ : List LocalDecl)
    (s : String) :
    (strLitOKM ext E safety rec Γ s).res = strLitOK ext E safety (resOf rec) Γ s := by
  cases hl : E.lookup stringName with
  | none => simp only [strLitOKM, strLitOK, hl]; exact SimM.res_pure h₀ _
  | some ci =>
    cases hb : (ext && decide (constAllowed safety ci))
    · simp only [strLitOKM, strLitOK, hl, hb, Bool.false_eq_true, ↓reduceIte]
      exact SimM.res_pure h₀ _
    · simp only [strLitOKM, strLitOK, hl, hb, ↓reduceIte, res_bindR h₀, res_convM h₀]

theorem res_isPropM (U : Nat) (Γ : List LocalDecl) (p : Expr) :
    (isPropM U rec Γ p).res = isProp U (resOf rec) Γ p := by
  simp only [isPropM, isProp, res_bindR h₀, res_toSortM h₀, SimM.res_pure h₀]

theorem res_walkM (guardM : Nat → Expr → Expr → Expr → SimM P (Res Unit))
    (guard : Nat → Expr → Expr → Expr → Res Unit)
    (hg : ∀ k v d b, (guardM k v d b).res = guard k v d b) :
    ∀ (vs : List Expr) (k : Nat) (r : Expr),
      (walkM guardM k r vs).res = walk guard k r vs
  | [], _, _ => SimM.res_pure h₀ _
  | v :: vs, k, r => by
    cases r with
    | forallE A B =>
      have ih := res_walkM guardM guard hg vs
      simp only [walkM, walk, res_bindR h₀, res_mapR h₀, hg, ih]
    | _ => exact SimM.res_pure h₀ _

theorem res_projGuardM (pg : ProjGuardPolicy) (U : Nat) (Γ : List LocalDecl) (nP : Nat)
    (sl : VLevel) (k : Nat) (dom body : Expr) :
    (projGuardM pg U rec Γ nP sl k dom body).res =
      projGuard pg U (resOf rec) Γ nP sl k dom body := by
  cases hb : (decide (nP ≤ k) && !neverPropB pg sl && body.hasLooseBVar 0)
  · simp only [projGuardM, projGuard, hb, Bool.false_eq_true, ↓reduceIte]
    exact SimM.res_pure h₀ _
  · simp only [projGuardM, projGuard, hb, ↓reduceIte, res_isPropM h₀]

theorem res_projAtM (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (U : Nat) (Γ : List LocalDecl)
    (tn : Name) (i : Nat) (s₁ T : Expr) :
    (projAtM ext pg E U rec Γ tn i s₁ T).res = projAt ext pg E U (resOf rec) Γ tn i s₁ T := by
  by_cases he : ext = true
  · cases hr : structRec? E tn with
    | none => simp only [projAtM, projAt, he, hr, ↓reduceIte]; exact SimM.res_pure h₀ _
    | some r =>
      simp only [projAtM, projAt, he, hr, ↓reduceIte, res_bindR h₀]
      congr 1
      funext T'
      rcases hsp : spine T' [] with ⟨hd, args⟩
      cases hd with
      | const tn' ls =>
        simp only [SimM.res_ite, res_bindR h₀, res_typedAtM h₀,
          res_walkM h₀ _ _ (fun k _ d b => res_projGuardM h₀ rec pg U Γ _ _ k d b)]
        split
        · congr 1
          funext _
          congr 1
          funext w
          generalize w.1.getD (r.nP + i) (.sort .zero) = x
          cases x <;> simp only [res_bindR h₀, res_toSortM h₀, SimM.res_pure h₀, resOf]
        · exact SimM.res_pure h₀ _
      | _ => exact SimM.res_pure h₀ _
  · simp only [projAtM, projAt, he]
    exact SimM.res_pure h₀ _

theorem res_projJM (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (U : Nat) (Γ : List LocalDecl)
    (tn : Name) (i : Nat) (s₁ s₂ : Expr) :
    (projJM ext pg E U rec Γ tn i s₁ s₂).res = projJ ext pg E U (resOf rec) Γ tn i s₁ s₂ := by
  simp only [projJM, projJ, res_bindR h₀, res_projAtM h₀]

theorem res_projBetaJM (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (U : Nat)
    (Γ : List LocalDecl) (tn : Name) (i : Nat) (s : Expr) :
    (projBetaJM ext pg E U rec Γ tn i s).res = projBetaJ ext pg E U (resOf rec) Γ tn i s := by
  cases hr : structRec? E tn with
  | none => simp only [projBetaJM, projBetaJ, hr]; exact SimM.res_pure h₀ _
  | some r =>
    rcases hsp : spine s [] with ⟨hd, args⟩
    cases hd with
    | const c ls =>
      simp only [projBetaJM, projBetaJ, hr, hsp, SimM.res_ite]
      cases hv : args[r.nP + i]? <;>
        simp only [res_bindR h₀, res_mapR h₀, res_projJM h₀, res_convM h₀, SimM.res_pure h₀,
          res_walkM h₀ _ _ (fun _ v d _ => res_typedAtM h₀ rec Γ v d)]
    | _ => simp only [projBetaJM, projBetaJ, hr, hsp]; exact SimM.res_pure h₀ _

theorem res_congM (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (U : Nat)
    (safety : DefinitionSafety) (Γ : List LocalDecl) (e₁ e₂ : Expr) :
    (congM ext pg E U safety rec Γ e₁ e₂).res = cong ext pg E U safety (resOf rec) Γ e₁ e₂ := by
  cases e₁ <;> cases e₂
  case lit.lit l₁ l₂ =>
    cases l₁ <;> cases l₂ <;>
      simp only [congM, cong, SimM.res_ite, res_mapR h₀, res_natLitOKM h₀, res_strLitOKM h₀,
        SimM.res_pure h₀]
  all_goals
    simp only [congM, cong, SimM.res_ite, res_bindR h₀, res_mapR h₀, res_toSortM h₀,
      res_argJM h₀, res_convM h₀, res_projJM h₀, SimM.res_pure h₀]

theorem res_etaStructLM (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (U : Nat)
    (safety : DefinitionSafety) (Γ : List LocalDecl) (e c : Expr) :
    (etaStructLM ext pg E U safety rec Γ e c).res =
      etaStructL ext pg E U safety (resOf rec) Γ e c := by
  unfold etaStructLM etaStructL
  generalize spine c [] = sp
  obtain ⟨hd, args⟩ := sp
  cases hd <;> try exact SimM.res_pure h₀ _
  rename_i cn ls
  dsimp only
  generalize E.lookup cn = o
  cases o with
  | none => exact SimM.res_pure h₀ _
  | some ci =>
    cases ci <;> try exact SimM.res_pure h₀ _
    rename_i tn _ _ _ _
    dsimp only
    generalize structRec? E tn = sr
    cases sr with
    | none => exact SimM.res_pure h₀ _
    | some r =>
      simp only [SimM.res_ite, SimM.res_pure h₀, res_bindR h₀, res_mapR h₀, res_congM h₀,
        res_convM h₀]

theorem res_etaStructJM (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (U : Nat)
    (safety : DefinitionSafety) (Γ : List LocalDecl) (e₁ e₂ : Expr) :
    (etaStructJM ext pg E U safety rec Γ e₁ e₂).res =
      etaStructJ ext pg E U safety (resOf rec) Γ e₁ e₂ := by
  simp only [etaStructJM, etaStructJ, res_orElseR h₀, res_etaStructLM h₀]

theorem res_closeJM (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (U : Nat)
    (safety : DefinitionSafety) (Γ : List LocalDecl) (x e T : Expr) :
    (closeJM ext pg E U safety rec Γ x e T).res = closeJ ext pg E U safety (resOf rec) Γ x e T := by
  simp only [closeJM, closeJ, SimM.res_ite, SimM.res_pure h₀, res_bindR h₀, res_congM h₀,
    res_convM h₀]

theorem res_spineCongM (Γ : List LocalDecl) :
    ∀ (args : List Expr) (f f' T : Expr),
      (spineCongM rec Γ f f' T args).res = spineCong (resOf rec) Γ f f' T args
  | [], _, _, _ => SimM.res_pure h₀ _
  | a :: as, f, f', T => by
    simp only [spineCongM, spineCong, res_bindR h₀, res_argJM h₀, res_spineCongM Γ as]

theorem res_eqStepAtM (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (U : Nat)
    (safety : DefinitionSafety) (Γ : List LocalDecl) (e : Expr) (df : Equation) :
    (eqStepAtM ext pg E U safety rec Γ e df).res =
      eqStepAt ext pg E U safety (resOf rec) Γ e df := by
  unfold eqStepAtM eqStepAt
  generalize eqMatch df e = o
  cases o with
  | none => exact SimM.res_pure h₀ _
  | some p =>
    obtain ⟨ls, args⟩ := p
    simp only [SimM.res_ite, SimM.res_pure h₀, res_bindR h₀, res_mapR h₀, res_spineCongM h₀,
      res_convM h₀, res_closeJM h₀]

theorem res_eqStepM (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation) (U : Nat)
    (safety : DefinitionSafety) (Γ : List LocalDecl) (e : Expr) :
    (eqStepM ext pg E eqL U safety rec Γ e).res = eqStep ext pg E eqL U safety (resOf rec) Γ e := by
  simp only [eqStepM, eqStep, res_findSomeR h₀, res_eqStepAtM h₀]

theorem res_ctorForM (E : Env) (Γ : List LocalDecl) (p a : Expr) :
    (ctorForM E rec Γ p a).res = ctorFor E (resOf rec) Γ p a := by
  unfold ctorForM ctorFor
  generalize spine p [] = sp
  obtain ⟨hd, _⟩ := sp
  cases hd <;> try exact SimM.res_pure h₀ _
  rename_i C _
  simp only [SimM.res_ite, SimM.res_pure h₀]
  generalize E.lookup C = o
  cases o with
  | none => simp only [SimM.res_pure h₀]; try rfl
  | some ci =>
    cases ci <;> try (simp only [SimM.res_pure h₀]; try rfl; done)
    rename_i tn _ _ _ _
    generalize structRec? E tn = sr
    cases sr with
    | none => simp only [SimM.res_pure h₀]; try rfl
    | some r =>
      simp only [SimM.res_ite, SimM.res_pure h₀, res_bindR h₀]
      try rfl

theorem res_argStepJM (Γ : List LocalDecl) (T a S : Expr) :
    (argStepJM rec Γ T a S).res = argStepJ (resOf rec) Γ T a S := by
  simp only [argStepJM, argStepJ, res_bindR h₀, res_mapR h₀, res_toPiM h₀, res_convM h₀]

theorem res_arithStepJM (arithL : List NatOp) (Γ : List LocalDecl) (f a : Expr)
    (sa : Unit → SimM P (Res (Expr × Expr))) :
    (arithStepJM arithL rec Γ f a sa).res =
      arithStepJ arithL (resOf rec) Γ f a (fun u => (sa u).res) := by
  simp only [arithStepJM, arithStepJ, res_orElseR h₀, SimM.res_pure h₀, SimM.res_ite, res_bindR h₀,
    res_mapR h₀, res_argStepJM h₀]

theorem res_zeroArgJM (ext : Bool) (E : Env) (Γ : List LocalDecl) (e : Expr) :
    (zeroArgJM ext E rec Γ e).res = zeroArgJ ext E (resOf rec) Γ e := by
  cases e <;> try exact SimM.res_pure h₀ _
  rename_i c ls
  cases ls with
  | nil =>
    simp only [zeroArgJM, zeroArgJ, SimM.res_ite, SimM.res_pure h₀, res_mapR h₀, res_natLitOKM h₀]
  | cons _ _ => exact SimM.res_pure h₀ _

theorem res_succArgJM (ext : Bool) (E : Env) (Γ : List LocalDecl) (f a : Expr)
    (sa : Unit → SimM P (Res (Expr × Expr))) :
    (succArgJM ext E rec Γ f a sa).res =
      succArgJ ext E (resOf rec) Γ f a (fun u => (sa u).res) := by
  cases f <;> try exact SimM.res_pure h₀ _
  rename_i c ls
  cases ls with
  | cons _ _ => exact SimM.res_pure h₀ _
  | nil =>
    cases a
    case lit l =>
      cases l <;>
        simp only [succArgJM, succArgJ, SimM.res_ite, SimM.res_pure h₀, res_mapR h₀, res_bindR h₀,
          res_natLitOKM h₀, res_argStepJM h₀]
    all_goals
      simp only [succArgJM, succArgJ, SimM.res_ite, SimM.res_pure h₀, res_mapR h₀, res_bindR h₀,
        res_argStepJM h₀]

theorem res_betaJM (Γ : List LocalDecl) (f a : Expr) :
    (betaJM rec Γ f a).res = betaJ (resOf rec) Γ f a := by
  cases f <;> try exact SimM.res_pure h₀ _
  simp only [betaJM, betaJ, res_bindR h₀, res_mapR h₀, res_convM h₀]

theorem res_stepJM (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (arithL : List NatOp) (U : Nat) (safety : DefinitionSafety) (Γ : List LocalDecl) :
    ∀ (e : Expr) (δ ν : Bool), (stepJM ext pg E eqL arithL U safety rec Γ δ ν e).res =
      stepJ ext pg E eqL arithL U safety (resOf rec) Γ δ ν e := by
  intro e
  induction e with
  | app f a ihf iha =>
    intro δ ν
    simp only [stepJM, stepJ]
    cases majorPat eqL (.app f a) <;>
      simp only [SimM.res_ite, SimM.res_pure h₀, res_orElseR h₀, res_bindR h₀, res_mapR h₀,
        res_bindElseR h₀, res_succArgJM h₀, res_betaJM h₀, res_eqStepM h₀, res_arithStepJM h₀,
        res_argJM h₀, res_argStepJM h₀, res_ctorForM h₀, ihf, iha]
  | const c ls =>
    intro δ ν
    simp only [stepJM, stepJ, SimM.res_ite, SimM.res_pure h₀, res_orElseR h₀, res_zeroArgJM h₀,
      res_eqStepM h₀]
  | letE A v b _ _ _ =>
    intro δ ν
    simp only [stepJM, stepJ, SimM.res_ite, SimM.res_pure h₀, res_bindR h₀, res_mapR h₀,
      res_convM h₀]
  | bvar i =>
    intro δ ν
    simp only [stepJM, stepJ, SimM.res_pure h₀]
  | lit l =>
    intro δ ν
    cases l <;>
      simp only [stepJM, stepJ, SimM.res_ite, SimM.res_pure h₀, res_mapR h₀, res_natLitOKM h₀,
        res_strLitOKM h₀]
  | proj tn i s ihs =>
    intro δ ν
    simp only [stepJM, stepJ, res_orElseR h₀, res_projBetaJM h₀, res_bindR h₀, res_mapR h₀,
      res_projAtM h₀, ihs]
  | sort _ => intro δ ν; simp only [stepJM, stepJ, SimM.res_pure h₀]
  | lam _ _ _ _ => intro δ ν; simp only [stepJM, stepJ, SimM.res_pure h₀]
  | forallE _ _ _ _ => intro δ ν; simp only [stepJM, stepJ, SimM.res_pure h₀]

theorem res_transLM (tail : Task → SimM P (Res Expr)) (Γ : List LocalDecl) (w T e₂ : Expr) :
    (transLM rec tail Γ w T e₂).res = transL (resOf rec) (resOf tail) Γ w T e₂ := by
  simp only [transLM, transL, res_bindR h₀, res_mapR h₀, res_convM h₀]

theorem res_transRM (tail : Task → SimM P (Res Expr)) (Γ : List LocalDecl) (e₁ w T : Expr) :
    (transRM rec tail Γ e₁ w T).res = transR (resOf rec) (resOf tail) Γ e₁ w T := by
  simp only [transRM, transR, res_bindR h₀, res_mapR h₀, res_convM h₀]

theorem res_etaLM (Γ : List LocalDecl) (A b e : Expr) :
    (etaLM rec Γ A b e).res = etaL (resOf rec) Γ A b e := by
  simp only [etaLM, etaL, res_bindR h₀, res_mapR h₀, res_toPiM h₀, res_convM h₀]

theorem res_etaJM (Γ : List LocalDecl) (e₁ e₂ : Expr) :
    (etaJM rec Γ e₁ e₂).res = etaJ (resOf rec) Γ e₁ e₂ := by
  cases e₁ <;> cases e₂ <;> simp only [etaJM, etaJ, res_etaLM h₀, SimM.res_pure h₀]

theorem res_irrelOrElseM (U : Nat) (Γ : List LocalDecl) (h h' : Expr)
    (fb : Unit → SimM P (Res Expr)) :
    (irrelOrElseM U rec Γ h h' fb).res =
      irrelOrElse U (resOf rec) Γ h h' (fun u => (fb u).res) := by
  simp only [irrelOrElseM, irrelOrElse, SimM.res_ite, res_bindElseR h₀, res_isPropM h₀,
    res_bindR h₀, res_mapR h₀, res_convM h₀]

theorem res_unfoldJM (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (arithL : List NatOp) (U : Nat) (safety : DefinitionSafety) (tail : Task → SimM P (Res Expr))
    (Γ : List LocalDecl) (e₁ e₂ : Expr) :
    (unfoldJM ext pg E eqL arithL U safety rec tail Γ e₁ e₂).res =
      unfoldJ ext pg E eqL arithL U safety (resOf rec) (resOf tail) Γ e₁ e₂ := by
  simp only [unfoldJM, unfoldJ, res_bindElseR h₀, res_stepJM h₀, res_transLM h₀, res_transRM h₀,
    SimM.res_pure h₀]

theorem res_synthStepAtM (ir ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (arithL : List NatOp) (U : Nat) (safety : DefinitionSafety)
    (tail : Bool → Task → SimM P (Res Expr)) (Γ : List LocalDecl) (e₁ e₂ : Expr) :
    (synthStepAtM ir ext pg E eqL arithL U safety rec tail Γ e₁ e₂).res =
      synthStepAt ir ext pg E eqL arithL U safety (resOf rec) (fun b t => (tail b t).res) Γ e₁
        e₂ := by
  simp only [synthStepAtM, synthStepAt, SimM.res_ite, SimM.res_pure h₀, res_congM h₀,
    res_bindElseR h₀, res_stepJM h₀, res_transLM h₀, res_transRM h₀, res_orElseR h₀,
    res_unfoldJM h₀, res_etaJM h₀, res_etaStructJM h₀, res_irrelOrElseM h₀]

theorem res_whnfStepM (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (arithL : List NatOp) (U : Nat) (safety : DefinitionSafety) (tail : Task → SimM P (Res Expr))
    (Γ : List LocalDecl) (T : Expr) :
    (whnfStepM ext pg E eqL arithL U safety rec tail Γ T).res =
      whnfStep ext pg E eqL arithL U safety (resOf rec) (resOf tail) Γ T := by
  cases T <;>
    simp only [whnfStepM, whnfStep, SimM.res_pure h₀, res_bindElseR h₀, res_stepJM h₀,
      res_bindR h₀, res_toSortM h₀]

theorem res_stepAtM (ir ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (arithL : List NatOp) (U : Nat) (safety : DefinitionSafety)
    (tail : Bool → Task → SimM P (Res Expr)) (t : Task) :
    (stepAtM ir ext pg E eqL arithL U safety rec tail t).res =
      stepAt ir ext pg E eqL arithL U safety (resOf rec) (fun b t => (tail b t).res) t := by
  cases t <;> simp only [stepAtM, stepAt, res_synthStepAtM h₀, res_whnfStepM h₀]

theorem res_runChainAtM (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (arithL : List NatOp) (U : Nat) (safety : DefinitionSafety) :
    ∀ (chain : Nat) (ir : Bool) (t : Task),
      (runChainAtM ext pg E eqL arithL U safety rec chain ir t).res =
        runChainAt ext pg E eqL arithL U safety (resOf rec) chain ir t
  | 0, ir, t => by
    simp only [runChainAtM, runChainAt, res_stepAtM h₀, SimM.res_pure h₀]
  | chain + 1, ir, t => by
    simp only [runChainAtM, runChainAt, res_stepAtM h₀,
      res_runChainAtM ext pg E eqL arithL U safety chain]

end Results

/-! ## 5. The cached search -/

section Cached

variable (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
  (arithL : List NatOp) (U : Nat) (safety : DefinitionSafety)

/-- **An entry the search agrees with**: the search ends with the fuel at every fuel up to
`outTo`, and a stored answer `r` at `n` is not the end of the fuel and is the search's answer at
every fuel from `n` on. -/
def Entry.Valid (t : Task) (e : Entry) : Prop :=
  (∀ f, f ≤ e.outTo → run ext pg E eqL arithL U safety f t = .out) ∧
    ∀ n r, e.ans = some (n, r) →
      r ≠ .out ∧ ∀ f, n ≤ f → run ext pg E eqL arithL U safety f t = r

/-- **The invariant of a cache**: the search agrees with every entry. -/
def CacheInv (c : Cache) : Prop :=
  ∀ t e, c[t]? = some e → Entry.Valid ext pg E eqL arithL U safety t e

theorem cacheInv_empty : CacheInv ext pg E eqL arithL U safety ∅ := by
  intro t e h
  simp at h

variable {ext pg E eqL arithL U safety}

/-- **The end of the fuel at a fuel is the end of the fuel at every smaller fuel**, by
`run_mono`. -/
theorem run_out_anti {f f' : Nat} {t : Task} (hle : f' ≤ f)
    (h : run ext pg E eqL arithL U safety f t = .out) :
    run ext pg E eqL arithL U safety f' t = .out := by
  cases h' : run ext pg E eqL arithL U safety f' t with
  | out => rfl
  | ok a =>
    have := run_mono hle
      (show run ext pg E eqL arithL U safety f' t ≠ .out by rw [h']; exact fun h => by cases h)
    rw [h, h'] at this
    cases this
  | no =>
    have := run_mono hle
      (show run ext pg E eqL arithL U safety f' t ≠ .out by rw [h']; exact fun h => by cases h)
    rw [h, h'] at this
    cases this

/-- **The answer an entry gives at a fuel**, when it gives one: the end of the fuel up to
`outTo`, a stored answer from its fuel on. -/
def Entry.read (e : Entry) (f : Nat) : Option (Res Expr) :=
  if f ≤ e.outTo then some .out
  else
    match e.ans with
    | some (n, r) => if n ≤ f then some r else none
    | none => none

theorem Entry.read_valid {t : Task} {e : Entry}
    (he : Entry.Valid ext pg E eqL arithL U safety t e) {f : Nat} {r : Res Expr}
    (h : e.read f = some r) : run ext pg E eqL arithL U safety f t = r := by
  unfold Entry.read at h
  split at h
  · next hf =>
    cases h
    exact he.1 f hf
  · split at h
    · next n r' hans =>
      split at h
      · next hn =>
        cases h
        exact (he.2 n _ hans).2 f hn
      · cases h
    · cases h

/-- **The entry after the search answered `r` at `f`**: the end of the fuel raises `outTo` to
`f`; another answer is stored at `f`. -/
def Entry.add (f : Nat) (r : Res Expr) (e? : Option Entry) : Entry :=
  let e := e?.getD ⟨0, none⟩
  match r with
  | .out => ⟨max e.outTo f, e.ans⟩
  | .ok a => ⟨e.outTo, some (f, .ok a)⟩
  | .no => ⟨e.outTo, some (f, .no)⟩

theorem Entry.valid_init (t : Task) : Entry.Valid ext pg E eqL arithL U safety t ⟨0, none⟩ := by
  refine ⟨fun f hf => ?_, fun n r h => by cases h⟩
  obtain rfl : f = 0 := Nat.le_zero.mp hf
  rfl

theorem Entry.add_valid {t : Task} {e? : Option Entry}
    (he : ∀ e, e? = some e → Entry.Valid ext pg E eqL arithL U safety t e) (f : Nat) :
    Entry.Valid ext pg E eqL arithL U safety t
      (Entry.add f (run ext pg E eqL arithL U safety f t) e?) := by
  have hd : Entry.Valid ext pg E eqL arithL U safety t (e?.getD ⟨0, none⟩) := by
    cases e? with
    | none => exact Entry.valid_init t
    | some e => exact he e rfl
  generalize hr : run ext pg E eqL arithL U safety f t = r
  cases r with
  | out =>
    refine ⟨fun f' hf' => ?_, hd.2⟩
    have hf'' : f' ≤ max (e?.getD ⟨0, none⟩).outTo f := hf'
    by_cases hle : f' ≤ (e?.getD ⟨0, none⟩).outTo
    · exact hd.1 f' hle
    · exact run_out_anti (by omega) hr
  | ok a =>
    refine ⟨hd.1, fun n r h => ?_⟩
    have h' : some (f, Res.ok a) = some (n, r) := h
    cases h'
    exact ⟨fun h => (by cases h), fun f' hf' =>
      (run_mono hf' (by rw [hr]; exact fun h => (by cases h))).trans hr⟩
  | no =>
    refine ⟨hd.1, fun n r h => ?_⟩
    have h' : some (f, (Res.no : Res Expr)) = some (n, r) := h
    cases h'
    exact ⟨fun h => (by cases h), fun f' hf' =>
      (run_mono hf' (by rw [hr]; exact fun h => (by cases h))).trans hr⟩

variable (ext pg E eqL arithL U safety) in
/-- **The step of the cached search for a task at a fuel**: the cache's answer when it has one;
otherwise the search `x`, whose answer is stored. -/
def memoFun (f : Nat) (t : Task)
    (x : Unit → SimM (CacheInv ext pg E eqL arithL U safety) (Res Expr)) (c : Cache) :
    Res Expr × Cache :=
  match (c[t]?).bind (·.read f) with
  | some r => (r, c)
  | none =>
    let p := (x ()).1 c
    (p.1, p.2.alter t fun e? => some (Entry.add f p.1 e?))

theorem memoFun_spec {f : Nat} {t : Task}
    {x : Unit → SimM (CacheInv ext pg E eqL arithL U safety) (Res Expr)}
    (hx : (x ()).res = run ext pg E eqL arithL U safety f t) {c : Cache}
    (hc : CacheInv ext pg E eqL arithL U safety c) :
    (memoFun ext pg E eqL arithL U safety f t x c).1 = run ext pg E eqL arithL U safety f t ∧
      CacheInv ext pg E eqL arithL U safety (memoFun ext pg E eqL arithL U safety f t x c).2 := by
  unfold memoFun
  split
  · next r h =>
    obtain ⟨e, he, hr⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨(Entry.read_valid (hc t e he) hr).symm, hc⟩
  · obtain ⟨h1, h2⟩ := SimM.spec (x ()) hc
    refine ⟨h1.trans hx, fun t' e' h' => ?_⟩
    dsimp only at h'
    rw [Std.HashMap.getElem?_alter] at h'
    split at h'
    · next heq =>
      obtain rfl : t = t' := beq_iff_eq.mp heq
      cases h'
      rw [h1, hx]
      exact Entry.add_valid (fun e he => h2 t e he) f
    · exact h2 t' e' h'

variable (ext pg E eqL arithL U safety) in
/-- **The step of the cached search**, with its result: the search's answer. -/
def memo (f : Nat) (t : Task) (x : Unit → SimM (CacheInv ext pg E eqL arithL U safety) (Res Expr))
    (hx : (x ()).res = run ext pg E eqL arithL U safety f t) :
    SimM (CacheInv ext pg E eqL arithL U safety) (Res Expr) :=
  ⟨memoFun ext pg E eqL arithL U safety f t x, run ext pg E eqL arithL U safety f t,
    fun _ hc => memoFun_spec hx hc⟩

theorem res_memo {f : Nat} {t : Task}
    {x : Unit → SimM (CacheInv ext pg E eqL arithL U safety) (Res Expr)}
    {hx : (x ()).res = run ext pg E eqL arithL U safety f t} :
    (memo ext pg E eqL arithL U safety f t x hx).res = run ext pg E eqL arithL U safety f t := by
  have h0 := cacheInv_empty ext pg E eqL arithL U safety
  rw [← (SimM.spec (memo ext pg E eqL arithL U safety f t x hx) h0).1]
  exact (memoFun_spec hx h0).1

/-- **A stored answer reads back**: the entry after the search answered at `f` gives that answer
at `f`. -/
theorem Entry.read_add {t : Task} {e? : Option Entry}
    (he : ∀ e, e? = some e → Entry.Valid ext pg E eqL arithL U safety t e) (f : Nat) :
    (Entry.add f (run ext pg E eqL arithL U safety f t) e?).read f =
      some (run ext pg E eqL arithL U safety f t) := by
  have hd : Entry.Valid ext pg E eqL arithL U safety t (e?.getD ⟨0, none⟩) := by
    cases e? with
    | none => exact Entry.valid_init t
    | some e => exact he e rfl
  generalize hr : run ext pg E eqL arithL U safety f t = r
  have hlt : r ≠ .out → ¬ f ≤ (e?.getD ⟨0, none⟩).outTo := fun hne hle =>
    hne (hr ▸ hd.1 f hle)
  cases r with
  | out => simp [Entry.add, Entry.read, Nat.le_max_right]
  | ok a =>
    simp [Entry.add, Entry.read, hlt (fun h => by cases h)]
  | no =>
    simp [Entry.add, Entry.read, hlt (fun h => by cases h)]

/-- **The cache answers a repeated task**: after a step of the cached search for `t` at `f`, the
cache gives its answer for `t` at `f`. -/
theorem memoFun_read_back {f : Nat} {t : Task}
    {x : Unit → SimM (CacheInv ext pg E eqL arithL U safety) (Res Expr)}
    (hx : (x ()).res = run ext pg E eqL arithL U safety f t) {c : Cache}
    (hc : CacheInv ext pg E eqL arithL U safety c) :
    ((memoFun ext pg E eqL arithL U safety f t x c).2[t]?).bind (·.read f) =
      some (memoFun ext pg E eqL arithL U safety f t x c).1 := by
  unfold memoFun
  split
  · next r h => exact h
  · obtain ⟨h1, h2⟩ := SimM.spec (x ()) hc
    dsimp only
    rw [Std.HashMap.getElem?_alter_self, Option.bind_some, h1, hx]
    exact Entry.read_add (fun e he => h2 t e he) f

/-- The answer to comparing a sort, a variable or a constant with itself in `Γ`. -/
def leafSelf? (U : Nat) (E : Env) (safety : DefinitionSafety) (Γ : List LocalDecl) :
    Expr → Option (Res Expr)
  | .sort l => some (if l.WF U ∧ l.WF U ∧ l ≈ l then .ok (.sort (.succ l)) else .no)
  | .bvar i => some (.ofOption (localTy? Γ i))
  | .const c ls => some (.ofOption (constJ E U safety c ls ls))
  | _ => none

/-- The answer to comparing two sorts. -/
def leafSorts? (U : Nat) : Expr → Expr → Option (Res Expr)
  | .sort l, .sort l' => some (if l.WF U ∧ l'.WF U ∧ l ≈ l' then .ok (.sort (.succ l)) else .no)
  | _, _ => none

/-- **The answer of a task the search answers without a premise**, when the task is one: two
sorts, or a variable or a constant compared with itself. -/
def leaf? (U : Nat) (E : Env) (safety : DefinitionSafety) : Task → Option (Res Expr)
  | .synth Γ e₁ e₂ => if e₁.eqB e₂ then leafSelf? U E safety Γ e₁ else leafSorts? U e₁ e₂
  | .whnfTy _ _ => none

/-- **A task answered without a premise has that answer at every step**, whatever the premises
and the rest of the chain answer. -/
theorem stepAt_leaf {ir : Bool} {rec : Task → Res Expr} {tail : Bool → Task → Res Expr}
    {t : Task} {a : Res Expr} (h : leaf? U E safety t = some a) :
    stepAt ir ext pg E eqL arithL U safety rec tail t = a := by
  cases t with
  | whnfTy Γ T => simp [leaf?] at h
  | synth Γ e₁ e₂ =>
    simp only [stepAt]
    unfold leaf? at h
    by_cases heq : e₁.eqB e₂ = true
    · obtain rfl := Expr.eqB_iff.mp heq
      simp only [heq, ↓reduceIte] at h
      simp only [synthStepAt, heq, ↓reduceIte]
      cases e₁ <;> simp [leafSelf?] at h <;> subst h <;> simp [cong, nameEqB_iff]
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
      cases e₁ <;> cases e₂ <;> simp [leafSorts?] at h
      subst h
      rename_i l l'
      by_cases hc : l.WF U ∧ l'.WF U ∧ l ≈ l' <;>
        cases ir <;>
        simp [synthStepAt, heq, hc, literal, stepJ, irrelOrElse, mayBeProof, headsDiffer, spine,
          cong, unfoldJ, etaJ, etaStructJ, etaStructL, Res.orElse, Res.bindElse]

/-- **The search answers a task answerable without a premise at once**, at every fuel above `0`. -/
theorem leaf?_eq {t : Task} {a : Res Expr} (h : leaf? U E safety t = some a) (f : Nat) :
    run ext pg E eqL arithL U safety (f + 1) t = a :=
  stepAt_leaf h

variable (ext pg E eqL arithL U safety) in
/-- **A level of the cached search**, above the level `r` at fuel `f`: a task the search answers
without a premise is answered at once (`leaf?`); another is read from the cache, or searched with
its premises answered by `r` and stored (`memo`). -/
def levelC (f : Nat)
    (r : { g : Task → SimM (CacheInv ext pg E eqL arithL U safety) (Res Expr) //
      ∀ t, (g t).res = run ext pg E eqL arithL U safety f t })
    (t : Task) : SimM (CacheInv ext pg E eqL arithL U safety) (Res Expr) :=
  match leaf? U E safety t with
  | some a => pure a
  | none =>
    memo ext pg E eqL arithL U safety (f + 1) t
      (fun _ => runChainAtM ext pg E eqL arithL U safety r.1 (chainBudget f).succ true t)
      (by
        rw [res_runChainAtM (cacheInv_empty ext pg E eqL arithL U safety),
          show resOf r.1 = run ext pg E eqL arithL U safety f from funext r.2]
        rfl)

theorem res_levelC (f : Nat)
    (r : { g : Task → SimM (CacheInv ext pg E eqL arithL U safety) (Res Expr) //
      ∀ t, (g t).res = run ext pg E eqL arithL U safety f t })
    (t : Task) :
    (levelC ext pg E eqL arithL U safety f r t).res = run ext pg E eqL arithL U safety (f + 1) t := by
  unfold levelC
  split
  · next a h =>
    rw [SimM.res_pure (cacheInv_empty ext pg E eqL arithL U safety)]
    exact (leaf?_eq h f).symm
  · exact res_memo

variable (ext pg E eqL arithL U safety) in
/-- **The cached search**: at each fuel and for each task, a computation over caches satisfying
the invariant whose result is the search's answer. A premise is answered one level of fuel down
by the cached search itself, so the cache is read and filled at every level. -/
def runCS : (f : Nat) → { g : Task → SimM (CacheInv ext pg E eqL arithL U safety) (Res Expr) //
    ∀ t, (g t).res = run ext pg E eqL arithL U safety f t }
  | 0 =>
    ⟨fun _ => pure .out, fun _ => SimM.res_pure (cacheInv_empty ext pg E eqL arithL U safety) _⟩
  | f + 1 =>
    let r := runCS f
    ⟨levelC ext pg E eqL arithL U safety f r, res_levelC f r⟩

theorem resOf_runCS (f : Nat) :
    resOf (runCS ext pg E eqL arithL U safety f).1 = run ext pg E eqL arithL U safety f :=
  funext (runCS ext pg E eqL arithL U safety f).2

variable (ext pg E eqL arithL U safety) in
/-- **The cached search** from a cache: its answer, and the cache after it. -/
def runC (f : Nat) (t : Task) (c : Cache) : Res Expr × Cache :=
  ((runCS ext pg E eqL arithL U safety f).1 t).1 c

/-- **The cached search decides exactly what the search decides**, from every cache satisfying
the invariant (the empty cache does: `cacheInv_empty`), and keeps the invariant. -/
theorem runC_eq_run {f : Nat} {t : Task} {c : Cache}
    (hc : CacheInv ext pg E eqL arithL U safety c) :
    (runC ext pg E eqL arithL U safety f t c).1 = run ext pg E eqL arithL U safety f t ∧
      CacheInv ext pg E eqL arithL U safety (runC ext pg E eqL arithL U safety f t c).2 := by
  obtain ⟨h1, h2⟩ := SimM.spec ((runCS ext pg E eqL arithL U safety f).1 t) hc
  exact ⟨h1.trans ((runCS ext pg E eqL arithL U safety f).2 t), h2⟩

/-- **The cached search is sound**: `run_sound`, carried over by `runC_eq_run`. -/
theorem runC_sound {eqs : Equation → Prop} (hL : ∀ df ∈ eqL, eqs df)
    (hA : ∀ op ∈ arithL, op.Family ext pg E eqs U safety) (f : Nat) {c : Cache}
    (hc : CacheInv ext pg E eqL arithL U safety c) :
    ResSound ext pg E eqs U safety fun t => (runC ext pg E eqL arithL U safety f t c).1 := by
  intro t r h
  have h' : (runC ext pg E eqL arithL U safety f t c).1 = .ok r := h
  rw [(runC_eq_run hc).1] at h'
  exact run_sound hL hA f t r h'

end Cached

/-! ## 6. The cached checks

Each check runs the cached search from the empty cache, so it decides exactly as the checker
does (`sortCheckedC_eq`, `checkC_eq`, `checkBC_eq`, `checkDeclC_eq`). -/

section CheckOps

variable {m : Type → Type} [Monad m]

/-- The sort of a type over a computation: the type compares with itself at a type brought to a
sort (`sortRes`, `sortOf`). -/
def sortResM (rec : Task → m (Res Expr)) (Γ : List LocalDecl) (ty : Expr) : m (Res VLevel) :=
  bindR (rec (.synth Γ ty ty)) fun S => toSortM rec Γ S

/-- `checkRes` over a computation. -/
def checkResM (rec : Task → m (Res Expr)) (Γ : List LocalDecl) (e₁ e₂ A : Expr) : m (Res Unit) :=
  bindR (rec (.synth Γ e₁ e₂)) fun A' => convM rec Γ A' A

end CheckOps

section CheckResults

variable {P : Cache → Prop} {c₀ : Cache} (h₀ : P c₀)
include h₀

variable (rec : Task → SimM P (Res Expr))

theorem res_sortResM (Γ : List LocalDecl) (ty : Expr) :
    (sortResM rec Γ ty).res =
      (resOf rec (.synth Γ ty ty)).bind fun S => toSort (resOf rec) Γ S := by
  simp only [sortResM, res_bindR h₀, res_toSortM h₀]

theorem res_checkResM (Γ : List LocalDecl) (e₁ e₂ A : Expr) :
    (checkResM rec Γ e₁ e₂ A).res =
      (resOf rec (.synth Γ e₁ e₂)).bind fun A' => conv (resOf rec) Γ A' A := by
  simp only [checkResM, res_bindR h₀, res_convM h₀]

end CheckResults

section CachedChecks

variable (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
  (arithL : List NatOp) (U : Nat) (safety : DefinitionSafety)

/-- A computation of the cached search, run from the empty cache. -/
def runEmpty {α : Type} (x : SimM (CacheInv ext pg E eqL arithL U safety) α) : α := (x.1 ∅).1

theorem runEmpty_eq {α : Type} (x : SimM (CacheInv ext pg E eqL arithL U safety) α) :
    runEmpty ext pg E eqL arithL U safety x = x.res :=
  (SimM.spec x (cacheInv_empty ext pg E eqL arithL U safety)).1

/-- **The search for the sort of a type in `Γ`, by the cached search** (`sortRes`). -/
def sortResC (fuel : Nat) (Γ : List LocalDecl) (ty : Expr) : Res VLevel :=
  runEmpty ext pg E eqL arithL U safety (sortResM (runCS ext pg E eqL arithL U safety fuel).1 Γ ty)

theorem sortResC_eq (fuel : Nat) (ty : Expr) :
    sortResC ext pg E eqL arithL U safety fuel [] ty =
      sortRes ext pg E eqL arithL U safety fuel ty := by
  rw [sortResC, runEmpty_eq, res_sortResM (cacheInv_empty ext pg E eqL arithL U safety),
    resOf_runCS]
  rfl

/-- **The sort of a closed type, by the cached search** (`sortChecked`). -/
def sortCheckedC (fuel : Nat) (ty : Expr) : Option VLevel :=
  (sortResC ext pg E eqL arithL U safety fuel [] ty).toOption

theorem sortCheckedC_eq (fuel : Nat) (ty : Expr) :
    sortCheckedC ext pg E eqL arithL U safety fuel ty =
      sortChecked ext pg E eqL arithL U safety fuel ty := by
  rw [sortCheckedC, sortResC_eq]
  rfl

/-- **The search for `Γ ⊢ e₁ ≡ e₂ : A`, by the cached search** (`checkRes`). -/
def checkResC (fuel : Nat) (Γ : List LocalDecl) (e₁ e₂ A : Expr) : Res Unit :=
  runEmpty ext pg E eqL arithL U safety
    (checkResM (runCS ext pg E eqL arithL U safety fuel).1 Γ e₁ e₂ A)

theorem checkResC_eq (fuel : Nat) (Γ : List LocalDecl) (e₁ e₂ A : Expr) :
    checkResC ext pg E eqL arithL U safety fuel Γ e₁ e₂ A =
      checkRes ext pg E eqL arithL U safety fuel Γ e₁ e₂ A := by
  rw [checkResC, runEmpty_eq, res_checkResM (cacheInv_empty ext pg E eqL arithL U safety),
    resOf_runCS]
  rfl

/-- **Checking `Γ ⊢ e₁ ≡ e₂ : A` by the cached search** (`check`). -/
def checkC (fuel : Nat) (Γ : List LocalDecl) (e₁ e₂ A : Expr) : Bool :=
  (checkResC ext pg E eqL arithL U safety fuel Γ e₁ e₂ A).isOk

theorem checkC_eq (fuel : Nat) (Γ : List LocalDecl) (e₁ e₂ A : Expr) :
    checkC ext pg E eqL arithL U safety fuel Γ e₁ e₂ A =
      check ext pg E eqL arithL U safety fuel Γ e₁ e₂ A := by
  rw [checkC, checkResC_eq]
  rfl

end CachedChecks

section CachedBlocks

variable (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
  (safety : DefinitionSafety) (fuel : Nat)

/-- **The sort oracle of a block, by the cached search** (`sortOf`). -/
def sortOfC : Block.SortOracle := fun U Γ A =>
  sortResC ext pg E eqL [] U safety fuel (Γ.map .cdecl) A

theorem sortOfC_eq : sortOfC ext pg E eqL safety fuel = sortOf ext pg E eqL safety fuel := by
  funext U Γ A
  simp only [sortOfC, sortResC]
  rw [runEmpty_eq, res_sortResM (cacheInv_empty ext pg E eqL [] U safety), resOf_runCS]
  rfl

/-- The cached strategy also exposes a candidate field type through
the ordinary weak-head query. -/
def fieldOracleC : Block.FieldOracle :=
  .fromWhnf (sortOfC ext pg E eqL safety fuel) fuel fun U Γ A =>
    (runC ext pg E eqL [] U safety fuel (.whnfTy (Γ.map .cdecl) A) ∅).1

theorem fieldOracleC_eq :
    fieldOracleC ext pg E eqL safety fuel = fieldOracle ext pg E eqL safety fuel := by
  unfold fieldOracleC fieldOracle
  rw [sortOfC_eq]
  congr 1
  funext U Γ A
  exact (runC_eq_run (cacheInv_empty ext pg E eqL [] U safety)).1

/-- **A claim checked by the cached search** (`checkClaim`). -/
def checkClaimC (c : Block.Claim) : Bool :=
  checkC ext pg E eqL [] c.1 safety fuel (c.2.1.map .cdecl) c.2.2.1 c.2.2.2.1 c.2.2.2.2

theorem checkClaimC_eq :
    checkClaimC ext pg E eqL safety fuel = checkClaim ext pg E eqL safety fuel := by
  funext c
  simp only [checkClaimC, checkClaim, checkC_eq]

/-- **A block checked by the cached search** (`checkB`). -/
def checkBC (ET : Env) (decl : InductDecl) : Bool :=
  match Block.blockClaims (sortOfC ext pg E eqL safety fuel) (fieldOracleC ext pg ET eqL safety fuel)
      decl (decide (safety = .unsafe)) with
  | .ok (cs, csT) =>
    cs.all (checkClaimC ext pg E eqL safety fuel) && csT.all (checkClaimC ext pg ET eqL safety fuel)
  | _ => false

theorem checkBC_eq (ET : Env) (decl : InductDecl) :
    checkBC ext pg E eqL safety fuel ET decl = checkB ext pg E ET eqL safety fuel decl := by
  rw [checkBC, checkB, sortOfC_eq, fieldOracleC_eq, checkClaimC_eq, checkClaimC_eq]
  rfl

end CachedBlocks

/-- **A declaration checked by the cached search**: `checkDecl`, each search run by the cached
search from the empty cache. -/
def checkDeclC (ext : Bool) (pg : ProjGuardPolicy) (policy : AxiomPolicy) (E : Env)
    (eqL : List Equation) (arithL : List NatOp) (fuel : Nat) : Decl → Bool
  | .axiomDecl nm U ty u =>
    (E.lookup nm).isNone && axiomAllowedB policy nm u &&
      (policy.allowedAxioms.isNone || stdCanonicalB E nm U ty) && levelWFB U ty &&
      (sortCheckedC ext pg E eqL arithL U (if u then .unsafe else .safe) fuel ty).isSome
  | .defnDecl nm U ty v s =>
    (E.lookup nm).isNone && !quotNameB nm && safetyAllowedB policy s && levelWFB U ty &&
      levelWFB U v &&
      (if s = .unsafe then
        decide (v.ClosedN 0) && (sortCheckedC ext pg E eqL arithL U .unsafe fuel ty).isSome &&
          checkC ext pg (extendN E (.defnInfo nm U ty v .unsafe)) eqL arithL U .unsafe fuel [] v v
            ty
      else
        (sortCheckedC ext pg E eqL arithL U .safe fuel ty).isSome &&
          checkC ext pg E eqL arithL U .safe fuel [] v v ty)
  | .thmDecl nm U ty v =>
    (E.lookup nm).isNone && !quotNameB nm && levelWFB U ty && levelWFB U v &&
      (match sortCheckedC ext pg E eqL arithL U .safe fuel ty with
        | some u => decide (u ≈ .zero)
        | none => false) &&
      checkC ext pg E eqL arithL U .safe fuel [] v v ty
  | .opaqueDecl nm U ty v u =>
    (E.lookup nm).isNone && !quotNameB nm && (!u || policy.allowUnsafe) && levelWFB U ty &&
      (sortCheckedC ext pg E eqL arithL U .safe fuel ty).isSome &&
      checkC ext pg E eqL arithL U .safe fuel [] v v ty
  | .quotDecl =>
    !E.quotInit && eqInstalledB E && quotInfos.all fun ci => (E.lookup ci.name).isNone
  | .inductDecl u d =>
    (!u || policy.allowUnsafe) &&
      (Block.blockInfos d u).all (fun ci => !quotNameB ci.name && (E.lookup ci.name).isNone) &&
      namesNodupB ((Block.blockInfos d u).map ConstInfo.name) &&
      checkBC ext pg E eqL (if u then .unsafe else .safe) fuel
        ((Block.typeInfos d u).foldl extendN E) d
  | .mutualDecl U s defs =>
    !defs.isEmpty && decide (s ≠ .safe) && safetyAllowedB policy s &&
      defs.all (fun d => !quotNameB d.1 && (E.lookup d.1).isNone && levelWFB U d.2.1 &&
        levelWFB U d.2.2 && decide (d.2.2.ClosedN 0) &&
        (sortCheckedC ext pg E eqL arithL U s fuel d.2.1).isSome) &&
      namesNodupB (defs.map (·.1)) &&
      defs.all fun d =>
        checkC ext pg ((mutualRecords U s defs).foldl extendN E) eqL arithL U s fuel [] d.2.2 d.2.2
          d.2.1

/-- **The cached declaration check decides exactly as the checker does.** -/
theorem checkDeclC_eq (ext : Bool) (pg : ProjGuardPolicy) (policy : AxiomPolicy) (E : Env)
    (eqL : List Equation) (arithL : List NatOp) (fuel : Nat) :
    checkDeclC ext pg policy E eqL arithL fuel = checkDecl ext pg policy E eqL arithL fuel := by
  funext d
  cases d <;> simp only [checkDeclC, checkDecl, sortCheckedC_eq, checkC_eq, checkBC_eq] <;> rfl

/-- **The operations admitted to arithmetic, by the cached search** (`arithAdmit`). -/
def arithAdmitC (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation) (U : Nat)
    (safety : DefinitionSafety) (fuel : Nat) : List NatOp :=
  match E.lookup natName with
  | some ci =>
    if ext && ci.isNatInductB then
      NatOp.all.filter fun op => op.claims.all fun c =>
        checkC ext pg E eqL [] U safety fuel (c.ctx.map .cdecl) c.lhs c.rhs c.ty
    else []
  | none => []

theorem arithAdmitC_eq (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (U : Nat) (safety : DefinitionSafety) (fuel : Nat) :
    arithAdmitC ext pg E eqL U safety fuel = arithAdmit ext pg E eqL U safety fuel := by
  simp only [arithAdmitC, arithAdmit, checkC_eq]
  rfl

/-! ## 7. Controls -/

namespace CacheControls

/-- An answer is read from the fuel it was found at on. -/
theorem read_answer_above : (Entry.mk 0 (some (5, .no))).read 7 = some .no := rfl

/-- An answer found at a fuel is not read below it: it does not replace an end of the fuel at a
smaller fuel. -/
theorem read_answer_not_below : (Entry.mk 0 (some (5, .no))).read 3 = none := rfl

/-- The end of the fuel is read up to the fuel it was met at. -/
theorem read_out_below : (Entry.mk 4 (none : Option (Nat × Res Expr))).read 3 = some .out := rfl

/-- The end of the fuel met at a fuel is not read above it. -/
theorem read_out_not_above : (Entry.mk 4 (none : Option (Nat × Res Expr))).read 5 = none := rfl

/-- Two equivalent sorts are answered without a premise, at the successor sort. -/
theorem leaf_sorts_equiv :
    leaf? 0 Env.empty .safe (.synth [] (.sort .zero) (.sort .zero)) =
      some (.ok (.sort (.succ .zero))) := by
  simp [leaf?, leafSelf?, Expr.eqB_iff]
  decide

/-- Two inequivalent sorts are refused without a premise. -/
theorem leaf_sorts_refused :
    leaf? 0 Env.empty .safe (.synth [] (.sort .zero) (.sort (.succ .zero))) = some .no := by
  simp [leaf?, leafSorts?, Expr.eqB_iff]
  decide

/-- An application compared with itself needs premises: it is not answered at once. -/
theorem leaf_app_none :
    leaf? 0 Env.empty .safe
      (.synth [] (.app (.sort .zero) (.sort .zero)) (.app (.sort .zero) (.sort .zero))) = none := by
  simp [leaf?, leafSelf?, Expr.eqB_iff]

/-- Reducing a type is not answered at once. -/
theorem leaf_whnf_none : leaf? 0 Env.empty .safe (.whnfTy [] (.sort .zero)) = none := rfl

variable (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
  (arithL : List NatOp) (U : Nat) (safety : DefinitionSafety)

/-- **A cache claiming an answer the search does not give is refused by the invariant**: the
search ends with the fuel at fuel `0`, so no other answer holds from fuel `0` on. -/
theorem cacheInv_refuses_answer_at_zero (t : Task) (A : Expr) :
    ¬ CacheInv ext pg E eqL arithL U safety ((∅ : Cache).insert t ⟨0, some (0, .ok A)⟩) := by
  intro h
  have hv := h t ⟨0, some (0, .ok A)⟩ (by simp)
  have h0 := (hv.2 0 (.ok A) rfl).2 0 (Nat.le_refl 0)
  simp [run] at h0

/-- **A cache storing the end of the fuel as an answer is refused by the invariant**: stored
answers are not the end of the fuel. -/
theorem cacheInv_refuses_stored_out (t : Task) (n : Nat) :
    ¬ CacheInv ext pg E eqL arithL U safety ((∅ : Cache).insert t ⟨0, some (n, .out)⟩) := by
  intro h
  exact ((h t ⟨0, some (n, .out)⟩ (by simp)).2 n .out rfl).1 rfl

/-- **Runs exist, from the empty cache, and decide as the search does.** -/
theorem runC_empty (f : Nat) (t : Task) :
    (runC ext pg E eqL arithL U safety f t ∅).1 = run ext pg E eqL arithL U safety f t :=
  (runC_eq_run (cacheInv_empty ext pg E eqL arithL U safety)).1

end CacheControls

end Check

end Mettapedia.Languages.Lean.Spec
