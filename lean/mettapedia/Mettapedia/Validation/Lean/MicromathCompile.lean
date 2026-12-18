module

public import Mettapedia.Validation.Lean.DerivationReplay
public import Mettapedia.Languages.Micromath.LeanModel.Instances
public import Mettapedia.Validation.Micromath.StreamReplay

/-!
# Compiling checked LeanLogic proof graphs to Micromath proofs

`readNodes` reads the proof graph of one judgment, node by node, exactly as
`DerivationReplay.readProof` does: each node gets its LeanLogic derivation,
built with the same public constructors, so an accepted graph derives its
judgment in LeanLogic. Each node also gets its Micromath side: the terms of
the judgment and, on demand, proofs of its two readings by one law instance
per inference (`LeanModel.Library`). Proofs are thunks, so a reading is
compiled only if a consumer asks for it, and at most once.

A declaration with level parameters is compiled under its guard (`LevelCtx`):
its readings are implications from the context predicate over the guard, its
level facts are proved by the level calculus at the root, and a use of a
polymorphic constant is its question at the levels of the use.

Expressions outside the translated fragment give an explanation instead of
a proof.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.MicromathCompile

open Lean4Lean
open Mettapedia.Logic.TierZero.Adequacy
open Mettapedia.Logic.TierZero.Adequacy.LeanHypothetical
open Mettapedia.Languages.MM0.LeanLogic.ArenaReconstruct
open Mettapedia.Languages.MM0.LeanLogic.ApartEncoding
open Mettapedia.Validation.Lean.DerivationReplay
open Mettapedia.Languages.Micromath
open Mettapedia.Languages.Micromath.Terms
open Mettapedia.Languages.Micromath.Templates
open Mettapedia.Languages.Micromath.LeanModel

/-- Micromath terms, as opposed to MM0 terms. -/
abbrev MTerm := Mettapedia.Languages.Micromath.Terms.Term

variable {base : Facts} (L : Library base) (T : Lean.Name → Option (Library.Const base L.K.V))
  (PT : Lean.Name → Option (Library.PolyConst base L.K.V)) (C : L.LevelCtx)

/-- The constants of the tables, as terms. -/
abbrev cs : Consts := Library.values T PT

/-- The term of an expression `d` binders below the declaration's root. -/
abbrev trAt (d : Nat) (e : VExpr) : Option MTerm := tr L.K.V (cs L T PT) (LevelEnv.at C.ρ0 d) e

/-- The terms of a context below the declaration's root. -/
abbrev trCtxAt (Γ : List VExpr) : Option (List MTerm) := trCtx L.K.V (cs L T PT) C.ρ0 Γ

/-- A proof of the full reading, with the term of the type at depth `d`. -/
structure Full (g : List MTerm) (d : Nat) (aT bT : MTerm) (ty : VExpr) where
  t : MTerm
  ht : trAt L T PT C d ty = some t
  ev : L.Truth (readR L.K.V (sat L.K.V C.R.G g) aT bT t)

/-- The Micromath side of a judgment `Γ ⊢ a ≡ b : ty`. -/
structure Side (Γ : List VExpr) (a b ty : VExpr) where
  g : List MTerm
  hg : trCtxAt L T PT C Γ = some g
  aT : MTerm
  ha : trAt L T PT C Γ.length a = some aT
  bT : MTerm
  hb : trAt L T PT C Γ.length b = some bT
  full : Thunk (Except String (Full L T PT C g Γ.length aT bT ty))
  eqn : Thunk (Except String (L.Truth (readE L.K.V (sat L.K.V C.R.G g) aT bT)))

/-- The typing of each earlier declaration without a guard, `true = in(value, type)`. -/
abbrev Typings := Lean.Name → Option ((cT : MTerm) × (tT : MTerm) × L.Truth (mem L.K.V cT tT))

/-- The typing of each earlier declaration with a guard or level parameters. -/
abbrev PolyTypings := Lean.Name → Option (Library.PolyTyping L)

/-! ## Translation facts -/

def need {α : Type} : Option α → String → Except String α
  | some a, _ => .ok a
  | none, msg => .error msg

/-- A translation with its equation, or an explanation. -/
def trEq (d : Nat) (e : VExpr) (msg : String) : Except String {t : MTerm // trAt L T PT C d e = some t} :=
  if h : (trAt L T PT C d e).isSome then .ok ⟨_, (Option.some_get h).symm⟩ else .error msg

/-- A translated context with its equation, or an explanation. -/
def trCtxEq (Γ : List VExpr) (msg : String) : Except String {g : List MTerm // trCtxAt L T PT C Γ = some g} :=
  if h : (trCtxAt L T PT C Γ).isSome then .ok ⟨_, (Option.some_get h).symm⟩ else .error msg

/-- The parts of a translated product. -/
def splitPi {d : Nat} {A B : VExpr} {t : MTerm} (h : trAt L T PT C d (.forallE A B) = some t) :
    {p : MTerm × MTerm // trAt L T PT C d A = some p.1 ∧ trAt L T PT C (d + 1) B = some p.2 ∧
      t = pi L.K.V p.1 p.2} :=
  match hA : trAt L T PT C d A, hB : trAt L T PT C (d + 1) B with
  | some a, some b => ⟨(a, b), rfl, rfl, by
      simp only [trAt, tr, LevelEnv.under_at] at h hA hB; simp [hA, hB] at h; exact h.symm⟩
  | none, _ => absurd h (by simp only [trAt, tr] at hA ⊢; simp [hA])
  | some _, none => absurd h (by simp only [trAt, tr, LevelEnv.under_at] at hA hB ⊢; simp [hA, hB])

/-- The context of a binder body is the domain's term on the context's terms. -/
theorem trCtx_cons {A : VExpr} {Γ : List VExpr} {aT : MTerm} {g g' : List MTerm}
    (hA : trAt L T PT C Γ.length A = some aT) (hg : trCtxAt L T PT C Γ = some g)
    (hg' : trCtxAt L T PT C (A :: Γ) = some g') : g' = aT :: g := by
  simp only [trCtxAt, trAt] at hA hg hg'
  simp [trCtx, hA, hg] at hg'
  exact hg'.symm

/-- A translated context has the length of the context. -/
theorem trCtx_length : {Γ : List VExpr} → {g : List MTerm} → trCtxAt L T PT C Γ = some g → g.length = Γ.length
  | [], _, h => by simp [trCtxAt, trCtx] at h; subst h; rfl
  | A :: Γ, g, h => by
    simp only [trCtxAt, trCtx] at h
    cases hA : tr L.K.V (cs L T PT) (LevelEnv.at C.ρ0 Γ.length) A with
    | none => simp [hA] at h
    | some aT =>
      cases hg : trCtx L.K.V (cs L T PT) C.ρ0 Γ with
      | none => simp [hA, hg] at h
      | some g' =>
        simp [hA, hg] at h; subst h
        simp [trCtx_length (Γ := Γ) (g := g') hg]

/-- Equal results of one translation. -/
theorem same {α : Type} {x : Option α} {a b : α} (ha : x = some a) (hb : x = some b) : a = b :=
  Option.some.inj (ha.symm.trans hb)

/-- Weakening a context type by one binder, as a substitution. -/
def shiftType (Γ : List VExpr) (A : VExpr) (aT : MTerm) (hA : trAt L T PT C Γ.length A = some aT) :
    Except String ((t : MTerm) × (trAt L T PT C (Γ.length + 1) A.lift = some t) ×' TDeriv base (eqn (lift L.K.V aT) t)) := do
  let p ← need (L.shiftPush T PT (LevelEnv.at C.ρ0 Γ.length) A 0) "weakening outside the fragment"
  have he : trAt L T PT C Γ.length A = some p.eT := by simpa [trAt, LevelEnv.at_zero] using p.he
  have hp : p.eT = aT := same he hA
  have ht : trAt L T PT C (Γ.length + 1) A.lift = some p.t := by
    have := p.ht; simp only [LevelEnv.at_at] at this; simpa [trAt, VExpr.lift] using this
  return ⟨p.t, ht, (L.compTail aT).trans (hp ▸ p.ev)⟩

/-! ## Variables -/

/-- The full reading of variable `i`, with the term of its type. -/
def varFull : (Γ : List VExpr) → (g : List MTerm) → trCtxAt L T PT C Γ = some g → (i : Nat) →
    Except String ((A : VExpr) × (t : MTerm) × (trAt L T PT C Γ.length A = some t) ×'
      L.Truth (readR L.K.V (sat L.K.V C.R.G g) (lifts L.K.V i) (lifts L.K.V i) t))
  | [], _, _, _ => .error "variable outside its context"
  | A :: Γ, _, hg', 0 => do
    let ⟨aT, hA⟩ ← trEq L T PT C Γ.length A "context type outside the fragment"
    let ⟨g, hg⟩ ← trCtxEq L T PT C Γ "context outside the fragment"
    have e := trCtx_cons L T PT C hA hg hg'
    let ⟨t, ht, w⟩ ← shiftType L T PT C Γ A aT hA
    return ⟨A.lift, t, by simpa using ht, e ▸ L.retype (L.varHead C.R aT g) w⟩
  | A :: Γ, _, hg', i+1 => do
    let ⟨aT, hA⟩ ← trEq L T PT C Γ.length A "context type outside the fragment"
    let ⟨g, hg⟩ ← trCtxEq L T PT C Γ "context outside the fragment"
    have e := trCtx_cons L T PT C hA hg hg'
    let ⟨B, t, hB, ev⟩ ← varFull Γ g hg i
    let ⟨t', ht', w⟩ ← shiftType L T PT C Γ B t hB
    return ⟨B.lift, t', by simpa using ht', e ▸ L.retype (L.varSucc C.R aT g ev) w⟩

/-! ## Nodes -/

/-- A rule whose translated sides are always equal: reflexivity. -/
def reflEqn (g : List MTerm) (aT bT : MTerm) (rule : String) :
    Except String (L.Truth (readE L.K.V (sat L.K.V C.R.G g) aT bT)) :=
  if h : aT = bT then .ok (h ▸ L.reflE (sat L.K.V C.R.G g) aT)
  else .error s!"{rule}: the equation reading of unequal sides needs its congruence law"

/-- Equal sides need only reflexivity; otherwise the rule's congruence law. -/
def eqnOr (g : List MTerm) (aT bT : MTerm) (k : Unit → Except String (L.Truth (readE L.K.V (sat L.K.V C.R.G g) aT bT))) :
    Except String (L.Truth (readE L.K.V (sat L.K.V C.R.G g) aT bT)) :=
  if h : aT = bT then .ok (h ▸ L.reflE (sat L.K.V C.R.G g) aT) else k ()

/-- A full reading along equal contexts, sides and types. -/
def castR {g g' : List MTerm} {a a' b b' t t' : MTerm} (p : L.Truth (readR L.K.V (sat L.K.V C.R.G g) a b t))
    (hg : g = g') (ha : a = a') (hb : b = b') (ht : t = t') :
    L.Truth (readR L.K.V (sat L.K.V C.R.G g') a' b' t') := by
  subst hg ha hb ht
  exact p

/-- An equation reading along equal contexts and sides. -/
def castE {g g' : List MTerm} {a a' b b' : MTerm} (p : L.Truth (readE L.K.V (sat L.K.V C.R.G g) a b))
    (hg : g = g') (ha : a = a') (hb : b = b') : L.Truth (readE L.K.V (sat L.K.V C.R.G g') a' b') := by
  subst hg ha hb
  exact p

/-- The Micromath side, from its two readings given the translations. -/
def sideOf (Γ : List VExpr) (a b ty : VExpr)
    (full : (g : List MTerm) → trCtxAt L T PT C Γ = some g → (aT : MTerm) → trAt L T PT C Γ.length a = some aT →
      (bT : MTerm) → trAt L T PT C Γ.length b = some bT → Except String (Full L T PT C g Γ.length aT bT ty))
    (eqn : (g : List MTerm) → trCtxAt L T PT C Γ = some g → (aT : MTerm) → trAt L T PT C Γ.length a = some aT →
      (bT : MTerm) → trAt L T PT C Γ.length b = some bT →
      Except String (L.Truth (readE L.K.V (sat L.K.V C.R.G g) aT bT))) :
    Except String (Side L T PT C Γ a b ty) := do
  let ⟨g, hg⟩ ← trCtxEq L T PT C Γ "context outside the fragment"
  let ⟨aT, ha⟩ ← trEq L T PT C Γ.length a "term outside the fragment"
  let ⟨bT, hb⟩ ← trEq L T PT C Γ.length b "term outside the fragment"
  return ⟨g, hg, aT, ha, bT, hb, Thunk.mk fun _ => full g hg aT ha bT hb, Thunk.mk fun _ => eqn g hg aT ha bT hb⟩

/-- Reuse a side's full reading for another judgment with the same terms. -/
def Full.same {g g' : List MTerm} {d : Nat} {aT bT aT' bT' : MTerm} {ty ty' : VExpr}
    (f : Full L T PT C g d aT bT ty) (hg : g = g') (ha : aT = aT') (hb : bT = bT') (hty : ty = ty') :
    Full L T PT C g' d aT' bT' ty' := by
  subst hg ha hb hty
  exact f

/-! ## Levels, sorts and polymorphic constants -/

/-- The laws of levels and sorts, or an explanation. -/
def levelLaws (rule : String) : Except String (LevelLaws base L.K × SortLaws base L.K) := do
  let Lv ← need L.lvl s!"{rule}: the dump does not define the levels"
  let Sr ← need L.srt s!"{rule}: the dump does not define the sorts at a level"
  return (Lv, Sr)

/-- The equation reading of two terms that the same weakened root term gives. -/
def liftRoot (g : List MTerm) (d : Nat) (e : VExpr) (t0 : MTerm) (h0 : trAt L T PT C 0 e = some t0) :
    (k : Nat) → k ≤ d → Option ((t : MTerm) × (trAt L T PT C k e = some t) ×' TDeriv base (eqn (liftN L.K.V k t0) t))
  | 0, _ => some ⟨t0, h0, .refl _⟩
  | k+1, h => do
    let ⟨t, ht, ev⟩ ← liftRoot g d e t0 h0 k (by omega)
    let p ← L.shiftPush T PT (LevelEnv.at C.ρ0 k) e 0
    have he : trAt L T PT C k e = some p.eT := by simpa [trAt, LevelEnv.at_zero] using p.he
    have hp : p.eT = t := same he ht
    if hc : e.liftN 1 0 = e then
      have ht' : trAt L T PT C (k+1) e = some p.t := by
        have := p.ht; simp only [LevelEnv.at_at, hc] at this; simpa [trAt] using this
      return ⟨p.t, ht', (L.congrUn .lift ev).trans ((L.compTail t).trans (hp ▸ p.ev))⟩
    else none

variable (env : VEnv) (hc : LeanCore.EnvClosed env) (eqs : EquationLookup env) (U : Nat)
  (hs : List Mettapedia.Languages.MM0.LeanLogic.Term) (typings : Typings L) (ptypings : PolyTypings L)

/-! ## Closing levels

A polymorphic constant used at levels evaluates to its term with the levels'
terms in place. Where a level becomes closed, the translation of the use takes
the closed term instead: `two` or `sortOf(numeral n)` for a sort, the closed
instance for a polymorphic constant. The two terms are equal by unguarded
equations: weakening leaves closed terms unchanged, a closed level term is its
numeral, `sortOf ∅ = two`, and a polymorphic constant's value at its levels
evaluates to its body there. -/

section Close

variable (Lv : LevelLaws base L.K) (Sr : SortLaws base L.K)

/-- A truth under the guard `true` is a truth. -/
def unguard {φ : MTerm} (p : L.Truth (imp L.K.V L.K.V.T φ)) : L.Truth φ := L.mp p (.refl _)

/-- A closed level term is its numeral. -/
def closedLevelEq (x : VLevel) (n : Nat) : Option (TDeriv base (eqn (lvlT L.K.V [] x) (numeral L.K.V n))) := do
  if h : lvlT L.K.V [] x = numeral L.K.V n then return h ▸ .refl _
  let p ← L.eqProof Lv (ps := []) 0 L.K.V.T (fun _ => none) x (ofNat n)
  let p' : L.Truth (readE L.K.V L.K.V.T (lvlT L.K.V [] x) (numeral L.K.V n)) := by
    rw [← lvlT_ofNat L.K.V [] n]; exact p
  L.eqElim (unguard L p')

/-- `sortOf ∅ = two`, unguarded. -/
def sortZeroEq : Option (TDeriv base (eqn (sortOfT L.K.V (falsity L.K.V)) (two L.K.V))) :=
  L.eqElim (unguard L (L.K.truthAt Sr.sortZero (Args.ofList 1 [L.K.V.T])))

/-- The weakenings around a term: `x = liftN k y` with `k` largest. -/
def peelLifts (V : Vocab) : MTerm → Nat × MTerm
  | t@(.node f a b) =>
    if f = .sym (V.op .lift) ∧ a = b then
      let (k, y) := peelLifts V a
      (k + 1, y)
    else (0, t)
  | t => (0, t)

/-- A sort at a level that became closed, weakened `k` times, is the sort's
closed term. -/
def closedSortEq (l : VLevel) (x y : MTerm) : Option (TDeriv base (eqn x y)) := do
  let n ← levelNat l
  let X := lvlT L.K.V [] l
  let k := (peelLifts L.K.V x).1
  if hx : x = liftN L.K.V k (sortOfT L.K.V X) then
    let cl ← L.lvlClosed Lv [] l
    let e1 : TDeriv base (eqn (liftN L.K.V k (sortOfT L.K.V X)) (sortOfT L.K.V X)) :=
      (L.liftSortOf Sr k X).trans (L.congrUn .sortOf (L.liftNClosed cl k))
    let e2 ← closedLevelEq L Lv l n
    let e3 := e1.trans (L.congrUn .sortOf e2)
    if hn : n = 0 then
      if hy : y = two L.K.V then
        let z ← sortZeroEq L Sr
        have e3' : TDeriv base (eqn x (sortOfT L.K.V (falsity L.K.V))) := by
          subst hn; rw [hx]; exact e3
        return hy ▸ e3'.trans z
      else none
    else if hy : y = sortOfT L.K.V (numeral L.K.V n) then return hx ▸ hy ▸ e3
    else none
  else none

/-- The evaluated term `x` of expression `e`, from a polymorphic term at the
levels `ls`, equals its translation `y` at them. `fuel` bounds the unfolding of
polymorphic constants. -/
def closeEq : (fuel : Nat) → (ls : List VLevel) → (e : VExpr) → (x y : MTerm) → Option (TDeriv base (eqn x y))
  | fuel, ls, e, x, y =>
    if h : x = y then some (h ▸ .refl x) else
    match e, x, y with
    | .sort l, x, y => closedSortEq L Lv Sr (l.inst ls) x y
    | .const c (l :: ls'), x, y => do
      let fuel' + 1 := fuel | none
      let ls'' := (l :: ls').map (VLevel.inst ls)
      unless ls''.all fun l => (levelNat l).isSome do none
      let pc ← PT c
      let pt ← ptypings c
      match hy : pc.term.closed ls'' with
      | none => none
      | some yc =>
        if hyc : y = yc then
          let args := Args.ofList pc.term.uvars (ls''.map (lvlT L.K.V []))
          let A := args.packed L.K.V
          let k := (peelLifts L.K.V x).1
          if hx : x = liftN L.K.V k (.node pc.term.val A A) then
            let ⟨v, pv⟩ ← L.evalAt args pc.term.val
            let e0 : TDeriv base (eqn (.node pc.term.val A A) v) := (TDeriv.appToEqn pv).symm
            let er ← closeEq fuel' ls'' pt.value v yc
            let el ← L.liftNClosedOpt (pc.closed ls'' yc hy) k
            return hx ▸ hyc ▸ ((L.liftNCongr (e0.trans er) k).trans el)
          else none
        else none
    | .app f a, .node h x1 x2, .node h' y1 y2 => do
      if hh : h = h' then
        let e1 ← closeEq fuel ls f x1 y1
        let e2 ← closeEq fuel ls a x2 y2
        return hh ▸ TDeriv.congr h e1 e2
      else none
    | .lam A b, .node h x1 x2, .node h' y1 y2 => do
      if hh : h = h' then
        let e1 ← closeEq fuel ls A x1 y1
        let e2 ← closeEq fuel ls b x2 y2
        return hh ▸ TDeriv.congr h e1 e2
      else none
    | .forallE A b, .node h x1 x2, .node h' y1 y2 => do
      if hh : h = h' then
        let e1 ← closeEq fuel ls A x1 y1
        let e2 ← closeEq fuel ls b x2 y2
        return hh ▸ TDeriv.congr h e1 e2
      else none
    | _, _, _ => none

/-- The depth of nested polymorphic constants that closing unfolds. -/
abbrev unfoldFuel : Nat := 4096

end Close

/-- A node: its judgment, its LeanLogic derivation and its Micromath side. -/
structure Node (Γ : List VExpr) where
  a : VExpr
  b : VExpr
  ty : VExpr
  cited : Cited env U hs Γ a b ty
  side : Except String (Side L T PT C Γ a b ty)

/-- The node, if it states exactly this judgment. -/
def Node.expect {Γ : List VExpr} (n : Node L T PT C env U hs Γ) (a b ty : VExpr) :
    Option (Node L T PT C env U hs Γ) :=
  if n.a = a ∧ n.b = b ∧ n.ty = ty then some n else none

/-- The judgment of a node, as a dependent triple. -/
def Node.as {Γ : List VExpr} (n : Node L T PT C env U hs Γ) (a b ty : VExpr) :
    Option (Cited env U hs Γ a b ty × Except String (Side L T PT C Γ a b ty)) :=
  if h : n.a = a ∧ n.b = b ∧ n.ty = ty then
    match n, h with
    | ⟨_, _, _, c, s⟩, ⟨rfl, rfl, rfl⟩ => some (c, s)
  else none

/-- The graph reader of nodes. -/
abbrev Read := ReadGraph (Node L T PT C env U hs)

/-- The invariance of a constant's closed value under any substitution. -/
def valueClosed (c : Lean.Name) (ls : List VLevel) (v : MTerm) :
    Option ((S : MTerm) → Option (TDeriv base (eqn (comp L.K.V v S) v))) :=
  match ls with
  | [] => do
    let en ← T c
    if h : en.val = v then some fun S => (en.closed S).map (h ▸ ·) else none
  | _ :: _ => do
    let p ← PT c
    match ht : p.term.closed ls with
    | none => none
    | some t => if h : t = v then some fun S => h ▸ p.closed ls t ht S else none

/-- The full reading of a constant: its typing at its levels, under the context
predicate. -/
def citedFull (c : Lean.Name) (ls : List VLevel) (g : List MTerm) (d : Nat) (hd : g.length = d) (aT bT : MTerm)
    (ty : VExpr) : Except String (Full L T PT C g d aT bT ty) := do
  let ⟨t, ht⟩ ← trEq L T PT C d ty "constant type outside the fragment"
  match ls, typings c with
  | [], some ⟨cT, tT, p⟩ =>
    if h : aT = cT ∧ bT = cT ∧ t = tT then
      let ev := L.citedAt (sat L.K.V C.R.G g) p
      return ⟨t, ht, by obtain ⟨rfl, rfl, rfl⟩ := h; exact ev⟩
    else .error s!"{c}: the cited typing states other terms"
  | _, _ =>
    let some pt := ptypings c | .error s!"{c}: no typing of an earlier declaration"
    let (Lv, Sr) ← levelLaws L s!"{c}"
    -- a polymorphic constant at levels with parameters is its value applied to their terms;
    -- otherwise (closed levels, or a declaration with a guard) its value at them
    let atom := ls.any fun l => (levelNat l).isNone
    let ⟨A, ty0, p⟩ ← need (C.cite Lv Sr pt ls) s!"{c}: its guard does not follow at these levels"
    let v0 ← if atom then pure (Term.node pt.val A A) else
      need ((L.evalAt (Args.ofList pt.uvars (← need (ls.mapM (trLevel L.K.V C.ps)) s!"{c}: levels")) pt.val).map (·.1))
        s!"{c}: value outside the fragment"
    -- the value at its levels: the atom, or the value evaluated there
    let p0 : L.Truth (imp L.K.V C.R.G (mem L.K.V v0 ty0)) ← if hv : v0 = Term.node pt.val A A then pure (hv ▸ p) else do
      let ts ← need (ls.mapM (trLevel L.K.V C.ps)) s!"{c}: levels"
      let args := Args.ofList pt.uvars ts
      let ⟨v', pv⟩ ← need (L.evalAt args pt.val) s!"{c}: value outside the fragment"
      if hA : A = args.packed L.K.V then
        if hv' : v' = v0 then
          let e : TDeriv base (eqn (Term.node pt.val A A) v0) :=
            hv' ▸ hA ▸ (TDeriv.appToEqn pv).symm
          pure (L.reImp p (L.congrBin .mem e (.refl ty0)))
        else .error s!"{c}: the value at closed levels is another term"
      else .error s!"{c}: the levels' terms"
    let full0 : L.Truth (readR L.K.V C.R.G v0 v0 ty0) :=
      L.mp (L.mp (L.K.truthAt Lv.andIntro (Args.ofList 3 [C.R.G, equ L.K.V v0 v0, mem L.K.V v0 ty0]))
        (L.reflE C.R.G v0)) p0
    -- the type at depth 0 is the translation of the declared type there, after
    -- closing the levels that the use makes closed
    let ⟨t0, ht0⟩ ← trEq L T PT C 0 ty "constant type outside the fragment"
    let full0' : L.Truth (readR L.K.V C.R.G v0 v0 t0) ← if h0 : ty0 = t0 then pure (h0 ▸ full0) else do
      let e ← need (closeEq L PT ptypings Lv Sr unfoldFuel ls pt.type ty0 t0) s!"{c}: the cited type is another term"
      pure (L.retype full0 e)
    let ⟨t', ht', et⟩ ← need (liftRoot L T PT C g d ty t0 ht0 d (Nat.le_refl d)) s!"{c}: its type at this depth"
    have htt : t = t' := same ht ht'
    -- the value at this depth: the weakened atom, or a closed term
    let ev0 : TDeriv base (eqn (liftN L.K.V d v0) aT) ←
      if hv : liftN L.K.V d v0 = aT then pure (hv ▸ .refl _)
      else if hv' : v0 = aT then do
        let cl ← need (valueClosed L T PT c ls v0) s!"{c}: the value at this depth"
        let e ← need (L.liftNClosedOpt cl d) s!"{c}: the value at this depth"
        pure (hv' ▸ e)
      else do
        -- the value at closed levels, closed to the closed instance
        let e ← need (closeEq L PT ptypings Lv Sr unfoldFuel ls pt.value v0 aT)
          s!"{c}: the cited value is another term at this depth"
        let cl ← need (valueClosed L T PT c ls aT) s!"{c}: the value at this depth"
        let el ← need (L.liftNClosedOpt cl d) s!"{c}: the value at this depth"
        pure ((L.liftNCongr e d).trans el)
    if hab : aT = bT then
      let ev := C.atDepthR g full0' (hd ▸ ev0) (hd ▸ hab ▸ ev0) (hd ▸ htt ▸ et)
      return ⟨t, ht, ev⟩
    else .error s!"{c}: a constant at two different level lists"

/-- The equation reading of a constant and its unfolding: a polymorphic
constant at levels with parameters is its value applied to their terms, which
evaluates to the value at them. -/
def unfoldEqn (c : Lean.Name) (ls : List VLevel) (g : List MTerm) (d : Nat) (_hd : g.length = d) (rhs : VExpr)
    (aT bT : MTerm) (hb : trAt L T PT C d rhs = some bT) :
    Except String (L.Truth (readE L.K.V (sat L.K.V C.R.G g) aT bT)) := do
  if h : aT = bT then return h ▸ L.reflE _ aT
  let some pt := ptypings c | .error s!"{c}: no typing of an earlier declaration"
  let ts ← need (ls.mapM (trLevel L.K.V C.ps)) s!"{c}: levels"
  let args := Args.ofList pt.uvars ts
  let A := args.packed L.K.V
  if ha : aT = liftN L.K.V d (Term.node pt.val A A) then
    let ⟨v', pv⟩ ← need (L.evalAt args pt.val) s!"{c}: value outside the fragment"
    let ⟨r0, hr0⟩ ← trEq L T PT C 0 rhs "unfolding outside the fragment"
    -- the value at the levels, after closing the levels that the use makes closed
    let ev : TDeriv base (eqn v' r0) ← if hv : v' = r0 then pure (hv ▸ .refl _) else do
      let (Lv, Sr) ← levelLaws L s!"{c}"
      need (closeEq L PT ptypings Lv Sr unfoldFuel ls pt.value v' r0) s!"{c}: the value at these levels is another term"
    let ⟨r, hr, er⟩ ← need (liftRoot L T PT C g d rhs r0 hr0 d (Nat.le_refl d)) s!"{c}: its value at this depth"
    have hrb : r = bT := same hr hb
    let e0 : TDeriv base (eqn (Term.node pt.val A A) r0) := (TDeriv.appToEqn pv).symm.trans ev
    let e : TDeriv base (eqn aT bT) := ha ▸ hrb ▸ ((L.liftNCongr e0 d).trans er)
    return L.reE (L.reflE _ aT) (.refl aT) e
  else .error s!"{c}: an unfolding outside the fragment"

/-- One proof step: its LeanLogic derivation as in `DerivationReplay`, and its
Micromath side. -/
def step (Γ : List VExpr) (child : (Δ : List VExpr) → Nat → Read L T PT C env U hs (Node L T PT C env U hs Δ))
    (s : Step) : Read L T PT C env U hs (Node L T PT C env U hs Γ) := do
  match s with
  | .var i =>
    let some ⟨A, x⟩ := lookupVar Γ i | failure
    let side := sideOf L T PT C Γ (.bvar i) (.bvar i) A
      (fun g hg aT ha bT hb => do
        let ⟨A', t, ht, ev⟩ ← varFull L T PT C Γ g hg i
        if hA : A' = A then
          have e1 : aT = lifts L.K.V i := same ha rfl
          have e2 : bT = lifts L.K.V i := same hb rfl
          return ⟨t, hA ▸ ht, e1 ▸ e2 ▸ ev⟩
        else .error "variable type disagrees with the context")
      (fun g _ aT _ bT _ => reflEqn L C g aT bT "Var")
    return ⟨.bvar i, .bvar i, A, ⟨varD x, allCited_varD x⟩, side⟩
  | .sortEq l m =>
    let some ⟨w⟩ := proveLevelEquiv U l m | failure
    let d := levelD (env := env) (n := Γ.length) (H := hyps Γ) w.1 w.2.1 w.2.2
    let side := sideOf L T PT C Γ (.sort l) (.sort m) (.sort (.succ l))
      (fun g hg aT _ bT _ => do
        let (Lv, Sr) ← levelLaws L "SortEq"
        let ⟨t, ht⟩ ← trEq L T PT C Γ.length (.sort (.succ l)) "SortEq: the sort's sort is outside the fragment"
        have hd : g.length = Γ.length := trCtx_length L T PT C hg
        let ev ← need (C.sortEqFull Lv Sr g l m aT bT t) "SortEq: the chain does not cover this level"
        return ⟨t, ht, ev⟩)
      (fun g _ aT _ bT _ => eqnOr L C g aT bT fun _ => do
        let (Lv, Sr) ← levelLaws L "SortEq"
        need (C.convSort Lv Sr g l m aT bT) "SortEq: the levels are not equal by the level calculus")
    return ⟨.sort l, .sort m, .sort (.succ l), ⟨sortEqD d, allCited_sortEqD (allCited_levelD w.1 w.2.1 w.2.2)⟩, side⟩
  | .const c ls ms =>
    let some ⟨ci, ⟨found⟩⟩ := lookupConst env c | failure
    let some ⟨⟨wf, wf', equiv⟩⟩ := proveLevelsEquiv U ls ms | failure
    if len : ls.length = ci.uvars then
      if lic : declarationApart c ci ∈ hs then
        let side := sideOf L T PT C Γ (.const c ls) (.const c ms) (ci.type.instL ls)
          (fun g hg aT _ bT _ => citedFull L T PT C typings ptypings c ls g Γ.length (trCtx_length L T PT C hg)
            aT bT (ci.type.instL ls))
          (fun g _ aT _ bT _ => reflEqn L C g aT bT "Const")
        return ⟨.const c ls, .const c ms, ci.type.instL ls,
          ⟨constD hc found wf wf' len equiv, allCited_constD hc found wf wf' len equiv lic⟩, side⟩
      else failure
    else failure
  | .defeq i j ls =>
    let some ⟨df, found⟩ := eqs i j | failure
    let some ⟨wf⟩ := proveLevelsWF U ls | failure
    if len : ls.length = df.uvars then
      if lic : equationApart df ∈ hs then
        let side := sideOf L T PT C Γ (df.lhs.instL ls) (df.rhs.instL ls) (df.type.instL ls)
          (fun g hg aT _ bT _ =>
            match df.lhs.instL ls with
            | .const c cls => citedFull L T PT C typings ptypings c cls g Γ.length (trCtx_length L T PT C hg)
                aT bT (df.type.instL ls)
            | _ => .error "DefEq: only the definition of a constant has a full reading")
          (fun g hg aT _ bT hb =>
            match df.lhs.instL ls with
            | .const c cls => unfoldEqn L T PT C ptypings c cls g Γ.length (trCtx_length L T PT C hg)
                (df.rhs.instL ls) aT bT hb
            | _ => reflEqn L C g aT bT "DefEq")
        return ⟨df.lhs.instL ls, df.rhs.instL ls, df.type.instL ls,
          ⟨extraD hc found wf len, allCited_extraD hc found wf len lic⟩, side⟩
      else failure
    else failure
  | .symm i =>
    let p ← child Γ i
    let side := sideOf L T PT C Γ p.b p.a p.ty
      (fun g hg aT ha bT hb => do
        let sp ← p.side
        let f ← sp.full.get
        have gp : sp.g = g := same sp.hg hg
        have e1 : sp.bT = aT := same sp.hb ha
        have e2 : sp.aT = bT := same sp.ha hb
        if h : sp.aT = sp.bT then
          return ⟨f.t, f.ht, castR L C f.ev gp (h.trans e1) (h.symm.trans e2) rfl⟩
        else return ⟨f.t, f.ht, castR L C (L.symmFull f.ev) gp e1 e2 rfl⟩)
      (fun g hg aT ha bT hb => eqnOr L C g aT bT fun _ => do
        let sp ← p.side
        let e ← sp.eqn.get
        return castE L C (L.symmEq e) (same sp.hg hg) (same sp.hb ha) (same sp.ha hb))
    return ⟨p.b, p.a, p.ty, ⟨symmD p.cited.val, allCited_symmD p.cited.property⟩, side⟩
  | .trans i j =>
    let p ← child Γ i
    let q ← child Γ j
    let some (qc, qs) := q.as L T PT C env U hs p.b q.b p.ty | failure
    let side := sideOf L T PT C Γ p.a q.b p.ty
      (fun g hg aT ha bT hb => do
        let sp ← p.side
        let sq ← qs
        let f ← sp.full.get
        have gp : sp.g = g := same sp.hg hg
        have e1 : sp.aT = aT := same sp.ha ha
        have mid : sp.bT = sq.aT := same sp.hb sq.ha
        have e2 : sq.bT = bT := same sq.hb hb
        if h : sq.aT = sq.bT then
          return ⟨f.t, f.ht, castR L C f.ev gp e1 (mid.trans (h.trans e2)) rfl⟩
        else
          let eq ← sq.eqn.get
          let q' : L.Truth (readE L.K.V (sat L.K.V C.R.G sp.g) sp.bT sq.bT) :=
            castE L C eq ((same sq.hg hg).trans gp.symm) mid.symm rfl
          return ⟨f.t, f.ht, castR L C (L.transFull f.ev q') gp e1 e2 rfl⟩)
      (fun g hg aT ha bT hb => eqnOr L C g aT bT fun _ => do
        let sp ← p.side
        let sq ← qs
        let ep ← sp.eqn.get
        let eq ← sq.eqn.get
        let p' : L.Truth (readE L.K.V (sat L.K.V C.R.G g) aT sp.bT) := castE L C ep (same sp.hg hg) (same sp.ha ha) rfl
        let q' : L.Truth (readE L.K.V (sat L.K.V C.R.G g) sp.bT bT) :=
          castE L C eq (same sq.hg hg) (same sq.ha sp.hb) (same sq.hb hb)
        return L.transEq p' q')
    return ⟨p.a, q.b, p.ty, ⟨transD p.cited.val qc.val, allCited_transD p.cited.property qc.property⟩, side⟩
  | .app i j =>
    let f ← child Γ i
    let .forallE A B := f.ty | failure
    let some (fc, fs) := f.as L T PT C env U hs f.a f.b (.forallE A B) | failure
    let x ← child Γ j
    let some (xc, xs) := x.as L T PT C env U hs x.a x.b A | failure
    let side := sideOf L T PT C Γ (.app f.a x.a) (.app f.b x.b) (B.inst x.a)
      (fun g hg aT ha bT hb => do
        let sf ← fs
        let sx ← xs
        let ff ← sf.full.get
        let fx ← sx.full.get
        let ⟨⟨AT, BT⟩, hA, hB, hpi⟩ := splitPi L T PT C ff.ht
        let hf : L.Truth (readR L.K.V (sat L.K.V C.R.G g) sf.aT sf.bT (pi L.K.V AT BT)) :=
          castR L C ff.ev (same sf.hg hg) rfl rfl hpi
        let hx : L.Truth (readR L.K.V (sat L.K.V C.R.G g) sx.aT sx.bT AT) :=
          castR L C fx.ev (same sx.hg hg) rfl rfl (same fx.ht hA)
        let r := L.appLet hf hx
        let p ← need (L.instPush T PT (LevelEnv.at C.ρ0 Γ.length) x.a sx.aT sx.ha B 0) "substitution outside the fragment"
        have he : trAt L T PT C (Γ.length + 1) B = some p.eT := by simpa [trAt, LevelEnv.at_at] using p.he
        have hp : p.eT = BT := same he hB
        have ht : trAt L T PT C Γ.length (B.inst x.a) = some p.t := by simpa [trAt, LevelEnv.at_zero] using p.ht
        let w : TDeriv base (eqn (lett L.K.V sx.aT BT) p.t) := (L.letDef sx.aT BT).trans (hp ▸ p.ev)
        have e1 : app L.K.V sf.aT sx.aT = aT := same (by
          have h1 := sf.ha; have h2 := sx.ha; simp only [trAt, tr] at h1 h2 ⊢; simp [h1, h2]) ha
        have e2 : app L.K.V sf.bT sx.bT = bT := same (by
          have h1 := sf.hb; have h2 := sx.hb; simp only [trAt, tr] at h1 h2 ⊢; simp [h1, h2]) hb
        return ⟨p.t, ht, castR L C (L.retype r w) rfl e1 e2 rfl⟩)
      (fun g hg aT ha bT hb => eqnOr L C g aT bT fun _ => do
        let sf ← fs
        let sx ← xs
        let ef ← sf.eqn.get
        let ex ← sx.eqn.get
        have e1 : app L.K.V sf.aT sx.aT = aT := same (by
          have h1 := sf.ha; have h2 := sx.ha; simp only [trAt, tr] at h1 h2 ⊢; simp [h1, h2]) ha
        have e2 : app L.K.V sf.bT sx.bT = bT := same (by
          have h1 := sf.hb; have h2 := sx.hb; simp only [trAt, tr] at h1 h2 ⊢; simp [h1, h2]) hb
        return castE L C (L.appEq (castE L C ef (same sf.hg hg) rfl rfl) (castE L C ex (same sx.hg hg) rfl rfl))
          rfl e1 e2)
    return ⟨.app f.a x.a, .app f.b x.b, B.inst x.a, ⟨appD fc.val xc.val, allCited_appD fc.property xc.property⟩, side⟩
  | .lam i j =>
    let a ← child Γ i
    let .sort u := a.ty | failure
    let some (ac, asd) := a.as L T PT C env U hs a.a a.b (.sort u) | failure
    let b ← child (a.a :: Γ) j
    let side := sideOf L T PT C Γ (.lam a.a b.a) (.lam a.b b.b) (.forallE a.a b.ty)
      (fun g hg aT ha bT hb => do
        let sb ← b.side
        let ⟨tb, htb, evb⟩ ← sb.full.get
        let ⟨AT, hA⟩ ← trEq L T PT C Γ.length a.a "domain outside the fragment"
        have gb : sb.g = AT :: g := trCtx_cons L T PT C hA hg sb.hg
        have ht : trAt L T PT C Γ.length (.forallE a.a b.ty) = some (pi L.K.V AT tb) := by
          simp only [trAt, tr, LevelEnv.under_at, List.length_cons] at hA htb ⊢; simp [hA, htb]
        have e1 : lam L.K.V AT sb.aT = aT := same (by
          have h1 := sb.ha; simp only [trAt, tr, LevelEnv.under_at, List.length_cons] at hA h1 ⊢; simp [hA, h1]) ha
        if h : aT = bT ∧ sb.aT = sb.bT then
          let hb' : L.Truth (readR L.K.V (sat L.K.V C.R.G (AT :: g)) sb.aT sb.aT tb) := castR L C evb gb rfl h.2.symm rfl
          return ⟨_, ht, castR L C (L.lamSame C.R g hb') rfl e1 (e1.trans h.1) rfl⟩
        else
          let sa ← asd
          let ea ← sa.eqn.get
          let ea' : L.Truth (readE L.K.V (sat L.K.V C.R.G g) AT sa.bT) := castE L C ea (same sa.hg hg) (same sa.ha hA) rfl
          have e2 : lam L.K.V sa.bT sb.bT = bT := same (by
            have h1 := sa.hb; have h2 := sb.hb; simp only [trAt, tr, LevelEnv.under_at, List.length_cons] at h1 h2 ⊢; simp [h1, h2]) hb
          return ⟨_, ht, castR L C (L.lamFull C.R g ea' (castR L C evb gb rfl rfl rfl)) rfl e1 e2 rfl⟩)
      (fun g hg aT ha bT hb => eqnOr L C g aT bT fun _ => do
        let sa ← asd
        let sb ← b.side
        let ea ← sa.eqn.get
        let eb ← sb.eqn.get
        let ⟨AT, hA⟩ ← trEq L T PT C Γ.length a.a "domain outside the fragment"
        let ea' : L.Truth (readE L.K.V (sat L.K.V C.R.G g) AT sa.bT) := castE L C ea (same sa.hg hg) (same sa.ha hA) rfl
        let eb' : L.Truth (readE L.K.V (sat L.K.V C.R.G (AT :: g)) sb.aT sb.bT) :=
          castE L C eb (trCtx_cons L T PT C hA hg sb.hg) rfl rfl
        have e1 : lam L.K.V AT sb.aT = aT := same (by
          have h1 := sb.ha; simp only [trAt, tr, LevelEnv.under_at, List.length_cons] at hA h1 ⊢; simp [hA, h1]) ha
        have e2 : lam L.K.V sa.bT sb.bT = bT := same (by
          have h1 := sa.hb; have h2 := sb.hb; simp only [trAt, tr, LevelEnv.under_at, List.length_cons] at h1 h2 ⊢; simp [h1, h2]) hb
        return castE L C (L.lamEq C.R g ea' eb') rfl e1 e2)
    return ⟨.lam a.a b.a, .lam a.b b.b, .forallE a.a b.ty,
      ⟨lamD ac.val b.cited.val, allCited_lamD ac.property b.cited.property⟩, side⟩
  | .pi i j =>
    let a ← child Γ i
    let .sort u := a.ty | failure
    let some (ac, asd) := a.as L T PT C env U hs a.a a.b (.sort u) | failure
    let b ← child (a.a :: Γ) j
    let .sort v := b.ty | failure
    let some (bc, bs) := b.as L T PT C env U hs b.a b.b (.sort v) | failure
    let side := sideOf L T PT C Γ (.forallE a.a b.a) (.forallE a.b b.b) (.sort (.imax u v))
      (fun g hg aT ha bT hb => do
        let sb ← bs
        let ⟨tb, htb, evb⟩ ← sb.full.get
        let ⟨AT, hA⟩ ← trEq L T PT C Γ.length a.a "domain outside the fragment"
        have gb : sb.g = AT :: g := trCtx_cons L T PT C hA hg sb.hg
        have e1 : pi L.K.V AT sb.aT = aT := same (by
          have h1 := sb.ha; simp only [trAt, tr, LevelEnv.under_at, List.length_cons] at hA h1 ⊢; simp [hA, h1]) ha
        let ⟨t, ht⟩ ← trEq L T PT C Γ.length (.sort (.imax u v)) "Pi: the product's sort is outside the fragment"
        -- a body in Prop: the product is a proposition
        let propFull : Unit → Except String (L.Truth (readR L.K.V (sat L.K.V C.R.G g) aT bT (two L.K.V))) := fun _ => do
          if hp : tb = two L.K.V then
            if h : aT = bT ∧ sb.aT = sb.bT then
              let hb' : L.Truth (readR L.K.V (sat L.K.V C.R.G (AT :: g)) sb.aT sb.aT (two L.K.V)) :=
                castR L C evb gb rfl h.2.symm hp
              return castR L C (L.piSameProp C.R g hb') rfl e1 (e1.trans h.1) rfl
            else
              let sa ← asd
              let ea ← sa.eqn.get
              let ea' : L.Truth (readE L.K.V (sat L.K.V C.R.G g) AT sa.bT) := castE L C ea (same sa.hg hg) (same sa.ha hA) rfl
              have e2 : pi L.K.V sa.bT sb.bT = bT := same (by
                have h1 := sa.hb; have h2 := sb.hb; simp only [trAt, tr, LevelEnv.under_at, List.length_cons] at h1 h2 ⊢; simp [h1, h2]) hb
              return castR L C (L.piPropFull C.R g ea' (castR L C evb gb rfl rfl hp)) rfl e1 e2 rfl
          else .error "Pi: the body of a product into Prop is not in Prop"
        match hk : levelNat (.imax u v), hv : levelNat v with
        | some 0, _ =>
          let p ← propFull ()
          if htw : t = two L.K.V then return ⟨t, ht, htw ▸ p⟩
          else .error "Pi: the sort of a product into Prop"
        | _, some 0 =>
          let (Lv, Sr) ← levelLaws L "Pi"
          let p ← propFull ()
          let cv ← need (C.convSort Lv Sr g .zero (.imax u v) (two L.K.V) t)
            "Pi: a product into Prop at a level with parameters"
          return ⟨t, ht, L.conv cv p⟩
        | _, _ =>
          let (Lv, Sr) ← levelLaws L "Pi"
          let sa ← asd
          let fa ← sa.full.get
          let fa' : L.Truth (readR L.K.V (sat L.K.V C.R.G g) AT sa.bT fa.t) :=
            castR L C fa.ev (same sa.hg hg) (same sa.ha hA) rfl rfl
          have e2 : pi L.K.V sa.bT sb.bT = bT := same (by
            have h1 := sa.hb; have h2 := sb.hb; simp only [trAt, tr, LevelEnv.under_at, List.length_cons] at h1 h2 ⊢; simp [h1, h2]) hb
          let evb' : L.Truth (readR L.K.V (sat L.K.V C.R.G (AT :: g)) sb.aT sb.bT tb) := castR L C evb gb rfl rfl rfl
          let p ← need (C.piSort Lv Sr g u v t fa' evb') "Pi: the product's levels are not covered by the chain"
          return ⟨t, ht, castR L C p rfl e1 e2 rfl⟩)
      (fun g hg aT ha bT hb => eqnOr L C g aT bT fun _ => do
        let sa ← asd
        let sb ← bs
        let ea ← sa.eqn.get
        let eb ← sb.eqn.get
        let ⟨AT, hA⟩ ← trEq L T PT C Γ.length a.a "domain outside the fragment"
        let ea' : L.Truth (readE L.K.V (sat L.K.V C.R.G g) AT sa.bT) := castE L C ea (same sa.hg hg) (same sa.ha hA) rfl
        let eb' : L.Truth (readE L.K.V (sat L.K.V C.R.G (AT :: g)) sb.aT sb.bT) :=
          castE L C eb (trCtx_cons L T PT C hA hg sb.hg) rfl rfl
        have e1 : pi L.K.V AT sb.aT = aT := same (by
          have h1 := sb.ha; simp only [trAt, tr, LevelEnv.under_at, List.length_cons] at hA h1 ⊢; simp [hA, h1]) ha
        have e2 : pi L.K.V sa.bT sb.bT = bT := same (by
          have h1 := sa.hb; have h2 := sb.hb; simp only [trAt, tr, LevelEnv.under_at, List.length_cons] at h1 h2 ⊢; simp [h1, h2]) hb
        return castE L C (L.piEq C.R g ea' eb') rfl e1 e2)
    return ⟨.forallE a.a b.a, .forallE a.b b.b, .sort (.imax u v),
      ⟨piD ac.val bc.val, allCited_piD ac.property bc.property⟩, side⟩
  | .conv i j =>
    let a ← child Γ i
    let .sort u := a.ty | failure
    let some (ac, asd) := a.as L T PT C env U hs a.a a.b (.sort u) | failure
    let b ← child Γ j
    let some (bc, bs) := b.as L T PT C env U hs b.a b.b a.a | failure
    let side := sideOf L T PT C Γ b.a b.b a.b
      (fun g hg aT ha bT hb => do
        let sa ← asd
        let sb ← bs
        let ea ← sa.eqn.get
        let fe ← sb.full.get
        have ga : sa.g = g := same sa.hg hg
        have gb : sb.g = g := same sb.hg hg
        have ta : fe.t = sa.aT := same fe.ht sa.ha
        let he : L.Truth (readR L.K.V (sat L.K.V C.R.G g) sb.aT sb.bT sa.aT) := gb ▸ ta ▸ fe.ev
        have e1 : aT = sb.aT := same ha sb.ha
        have e2 : bT = sb.bT := same hb sb.hb
        return ⟨sa.bT, sa.hb, e1 ▸ e2 ▸ L.conv (ga ▸ ea) he⟩)
      (fun g hg aT ha bT hb => do
        let sb ← bs
        let eb ← sb.eqn.get
        have gb : sb.g = g := same sb.hg hg
        have e1 : aT = sb.aT := same ha sb.ha
        have e2 : bT = sb.bT := same hb sb.hb
        return e1 ▸ e2 ▸ gb ▸ eb)
    return ⟨b.a, b.b, a.b, ⟨convD ac.val bc.val, allCited_convD ac.property bc.property⟩, side⟩
  | .beta i j =>
    let x ← child Γ j
    let some (xc, xs) := x.as L T PT C env U hs x.a x.a x.ty | failure
    let b ← child (x.ty :: Γ) i
    let some (bc, bs) := b.as L T PT C env U hs b.a b.a b.ty | failure
    let side := sideOf L T PT C Γ (.app (.lam x.ty b.a) x.a) (b.a.inst x.a) (b.ty.inst x.a)
      (fun g hg aT ha bT hb => do
        let sx ← xs
        let sb ← bs
        let fx ← sx.full.get
        let ⟨tb, htb, evb⟩ ← sb.full.get
        let hx : L.Truth (readR L.K.V (sat L.K.V C.R.G g) sx.aT sx.aT fx.t) :=
          castR L C fx.ev (same sx.hg hg) rfl (same sx.hb sx.ha) rfl
        let hbody : L.Truth (readR L.K.V (sat L.K.V C.R.G (fx.t :: g)) sb.aT sb.aT tb) :=
          castR L C evb (trCtx_cons L T PT C fx.ht hg sb.hg) rfl (same sb.hb sb.ha) rfl
        let pe ← need (L.instPush T PT (LevelEnv.at C.ρ0 Γ.length) x.a sx.aT sx.ha b.a 0) "substitution outside the fragment"
        let pt ← need (L.instPush T PT (LevelEnv.at C.ρ0 Γ.length) x.a sx.aT sx.ha b.ty 0) "substitution outside the fragment"
        have hpe0 : trAt L T PT C (Γ.length + 1) b.a = some pe.eT := by simpa [trAt, LevelEnv.at_at] using pe.he
        have hpt0 : trAt L T PT C (Γ.length + 1) b.ty = some pt.eT := by simpa [trAt, LevelEnv.at_at] using pt.he
        have hpe : pe.eT = sb.aT := same hpe0 sb.ha
        have hpt : pt.eT = tb := same hpt0 htb
        let we : TDeriv base (eqn (lett L.K.V sx.aT sb.aT) pe.t) := (L.letDef sx.aT sb.aT).trans (hpe ▸ pe.ev)
        let wt : TDeriv base (eqn (lett L.K.V sx.aT tb) pt.t) := (L.letDef sx.aT tb).trans (hpt ▸ pt.ev)
        have e1 : app L.K.V (lam L.K.V fx.t sb.aT) sx.aT = aT := same (by
          have h1 := fx.ht; have h2 := sb.ha; have h3 := sx.ha
          simp only [trAt, tr, LevelEnv.under_at, List.length_cons] at h1 h2 h3 ⊢; simp [h1, h2, h3]) ha
        have e2 : pe.t = bT := same (by simpa [trAt, LevelEnv.at_zero] using pe.ht) hb
        have htt : trAt L T PT C Γ.length (b.ty.inst x.a) = some pt.t := by simpa [trAt, LevelEnv.at_zero] using pt.ht
        return ⟨pt.t, htt, castR L C (L.reR (L.betaFull C.R g hbody hx) (.refl _) we wt) rfl e1 e2 rfl⟩)
      (fun g hg aT ha bT hb => eqnOr L C g aT bT fun _ => do
        let sx ← xs
        let sb ← bs
        let fx ← sx.full.get
        let hx : L.Truth (readR L.K.V (sat L.K.V C.R.G g) sx.aT sx.aT fx.t) :=
          castR L C fx.ev (same sx.hg hg) rfl (same sx.hb sx.ha) rfl
        let pe ← need (L.instPush T PT (LevelEnv.at C.ρ0 Γ.length) x.a sx.aT sx.ha b.a 0) "substitution outside the fragment"
        have hpe0 : trAt L T PT C (Γ.length + 1) b.a = some pe.eT := by simpa [trAt, LevelEnv.at_at] using pe.he
        have hpe : pe.eT = sb.aT := same hpe0 sb.ha
        let we : TDeriv base (eqn (lett L.K.V sx.aT sb.aT) pe.t) := (L.letDef sx.aT sb.aT).trans (hpe ▸ pe.ev)
        have e1 : app L.K.V (lam L.K.V fx.t sb.aT) sx.aT = aT := same (by
          have h1 := fx.ht; have h2 := sb.ha; have h3 := sx.ha
          simp only [trAt, tr, LevelEnv.under_at, List.length_cons] at h1 h2 h3 ⊢; simp [h1, h2, h3]) ha
        have e2 : pe.t = bT := same (by simpa [trAt, LevelEnv.at_zero] using pe.ht) hb
        return castE L C (L.reE (L.betaEq (e := sb.aT) hx) (.refl _) we) rfl e1 e2)
    return ⟨.app (.lam x.ty b.a) x.a, b.a.inst x.a, b.ty.inst x.a,
      ⟨betaD bc.val xc.val, allCited_betaD bc.property xc.property⟩, side⟩
  | .eta i =>
    let f ← child Γ i
    let .forallE A B := f.ty | failure
    let some (fc, fs) := f.as L T PT C env U hs f.a f.a (.forallE A B) | failure
    let side := sideOf L T PT C Γ (.lam A (.app f.a.lift (.bvar 0))) f.a (.forallE A B)
      (fun g hg aT ha bT hb => do
        let sf ← fs
        let ff ← sf.full.get
        let ⟨⟨AT, BT⟩, hA, _, hpi⟩ := splitPi L T PT C ff.ht
        let hf : L.Truth (readR L.K.V (sat L.K.V C.R.G g) sf.aT sf.aT (pi L.K.V AT BT)) :=
          castR L C ff.ev (same sf.hg hg) rfl (same sf.hb sf.ha) hpi
        let p ← need (L.shiftPush T PT (LevelEnv.at C.ρ0 Γ.length) f.a 0) "weakening outside the fragment"
        have hp0 : trAt L T PT C Γ.length f.a = some p.eT := by simpa [trAt, LevelEnv.at_zero] using p.he
        have hp : p.eT = sf.aT := same hp0 sf.ha
        let w : TDeriv base (eqn (lift L.K.V sf.aT) p.t) := (L.compTail sf.aT).trans (hp ▸ p.ev)
        have e1 : lam L.K.V AT (app L.K.V p.t (bv L.K.V)) = aT := same (by
          have h1 := p.ht; simp only [trAt, tr, LevelEnv.under_at, LevelEnv.at_at] at hA h1 ⊢
          simp [hA, h1, lifts]) ha
        have e2 : sf.aT = bT := same sf.ha hb
        have ht : trAt L T PT C Γ.length (.forallE A B) = some (pi L.K.V AT BT) := hpi ▸ ff.ht
        let body := L.congrBin .lam (.refl AT) (L.congrBin .app w (.refl (bv L.K.V)))
        return ⟨_, ht, castR L C (L.reR (L.etaFull hf) body (.refl _) (.refl _)) rfl e1 e2 rfl⟩)
      (fun g hg aT ha bT hb => eqnOr L C g aT bT fun _ => do
        let sf ← fs
        let ff ← sf.full.get
        let ⟨⟨AT, BT⟩, hA, _, hpi⟩ := splitPi L T PT C ff.ht
        let hf : L.Truth (readR L.K.V (sat L.K.V C.R.G g) sf.aT sf.aT (pi L.K.V AT BT)) :=
          castR L C ff.ev (same sf.hg hg) rfl (same sf.hb sf.ha) hpi
        let p ← need (L.shiftPush T PT (LevelEnv.at C.ρ0 Γ.length) f.a 0) "weakening outside the fragment"
        have hp0 : trAt L T PT C Γ.length f.a = some p.eT := by simpa [trAt, LevelEnv.at_zero] using p.he
        have hp : p.eT = sf.aT := same hp0 sf.ha
        let w : TDeriv base (eqn (lift L.K.V sf.aT) p.t) := (L.compTail sf.aT).trans (hp ▸ p.ev)
        have e1 : lam L.K.V AT (app L.K.V p.t (bv L.K.V)) = aT := same (by
          have h1 := p.ht; simp only [trAt, tr, LevelEnv.under_at, LevelEnv.at_at] at hA h1 ⊢
          simp [hA, h1, lifts]) ha
        have e2 : sf.aT = bT := same sf.ha hb
        let body := L.congrBin .lam (.refl AT) (L.congrBin .app w (.refl (bv L.K.V)))
        return castE L C (L.reE (L.etaEq hf) body (.refl _)) rfl e1 e2)
    return ⟨.lam A (.app f.a.lift (.bvar 0)), f.a, .forallE A B, ⟨etaD fc.val, allCited_etaD fc.property⟩, side⟩
  | .proofIrrel i j k =>
    let prop ← child Γ i
    let some (pc, ps) := prop.as L T PT C env U hs prop.a prop.a (.sort .zero) | failure
    let x ← child Γ j
    let some (xc, xs) := x.as L T PT C env U hs x.a x.a prop.a | failure
    let y ← child Γ k
    let some (yc, ys) := y.as L T PT C env U hs y.a y.a prop.a | failure
    let premises (g : List MTerm) (hg : trCtxAt L T PT C Γ = some g) :
        Except String ((sp : Side L T PT C Γ prop.a prop.a (.sort .zero)) × (sx : Side L T PT C Γ x.a x.a prop.a) ×
          (sy : Side L T PT C Γ y.a y.a prop.a) × L.Truth (readR L.K.V (sat L.K.V C.R.G g) sp.aT sp.aT (two L.K.V)) ×
          L.Truth (readR L.K.V (sat L.K.V C.R.G g) sx.aT sx.aT sp.aT) ×
          L.Truth (readR L.K.V (sat L.K.V C.R.G g) sy.aT sy.aT sp.aT)) := do
      let sp ← ps
      let sx ← xs
      let sy ← ys
      let fp ← sp.full.get
      let fx ← sx.full.get
      let fy ← sy.full.get
      have tp : fp.t = two L.K.V := same fp.ht (by
        simp [trAt, tr, sortTerm_of_zero _ _ (rfl : levelNat .zero = some 0)])
      return ⟨sp, sx, sy, castR L C fp.ev (same sp.hg hg) rfl (same sp.hb sp.ha) tp,
        castR L C fx.ev (same sx.hg hg) rfl (same sx.hb sx.ha) (same fx.ht sp.ha),
        castR L C fy.ev (same sy.hg hg) rfl (same sy.hb sy.ha) (same fy.ht sp.ha)⟩
    let side := sideOf L T PT C Γ x.a y.a prop.a
      (fun g hg aT ha bT hb => do
        let ⟨sp, sx, sy, hp, hx, hy⟩ ← premises g hg
        return ⟨sp.aT, sp.ha, castR L C (L.irrelFull hp hx hy) rfl (same sx.ha ha) (same sy.ha hb) rfl⟩)
      (fun g hg aT ha bT hb => eqnOr L C g aT bT fun _ => do
        let ⟨_, sx, sy, hp, hx, hy⟩ ← premises g hg
        return castE L C (L.irrelEq hp hx hy) rfl (same sx.ha ha) (same sy.ha hb))
    return ⟨x.a, y.a, prop.a, ⟨proofIrrelD pc.val xc.val yc.val,
      allCited_proofIrrelD pc.property xc.property yc.property⟩, side⟩

/-- The judgment of a node is derivable in LeanLogic, hence lean4lean's typed
equality: the graph reader builds the derivation with the producer's own
constructors. -/
theorem Node.derivable (hc : LeanCore.EnvClosed env) {Γ : List VExpr} (n : Node L T PT C env U hs Γ) :
    LeanLogicSource.derives env U LeanLogicSource.source (leanSeq Γ (eqJ n.a n.b n.ty)) ∧
      env.IsDefEq U Γ n.a n.b n.ty := by
  have src : LeanLogicSource.derives env U LeanLogicSource.source (leanSeq Γ (eqJ n.a n.b n.ty)) :=
    ⟨leanRows, LeanLogicSource.rules_read, ⟨n.cited.val⟩⟩
  exact ⟨src, (LeanLogicSource.derivable_iff env U hc Γ n.a n.b n.ty).mp src⟩

/-- A compiled full reading holds in every interpretation of the symbols that
satisfies the starting facts and interprets `X` and `Y` as the projections. -/
theorem Full.holds {g : List MTerm} {d : Nat} {aT bT : MTerm} {ty : VExpr} (f : Full L T PT C g d aT bT ty)
    {D : Type} (φ : Assignment D) (proj : Projects φ) (valid : ∀ i c, base i = some c → Holds φ c) :
    ∀ x y, denote φ L.K.V.T x y = denote φ (readR L.K.V (sat L.K.V C.R.G g) aT bT f.t) x y :=
  (tholds_eqn_iff proj _ _).mp (TDeriv.sound proj valid f.ev)

/-- Read the proof graph of one judgment and compile its nodes. -/
def readNodes (Γ : List VExpr) (dag : Array Step) : Option (Node L T PT C env U hs Γ) :=
  readGraph (Node L T PT C env U hs) (step L T PT C env hc eqs U hs typings ptypings) Γ dag

end Mettapedia.Validation.Lean.MicromathCompile

namespace Mettapedia.Validation.Lean.MicromathLibrary

open Mettapedia.Languages.Micromath
open Mettapedia.Languages.Micromath.Terms
open Mettapedia.Languages.Micromath.Terms.Term
open Mettapedia.Languages.Micromath.Templates
open Mettapedia.Languages.Micromath.LeanModel
open Mettapedia.Tools.Formats.Micromath

/-- The symbol of a stable identifier. -/
def sym (d : Dump) (key : String) : Except String Nat :=
  match d.symbolIds.lookup key with
  | some s => .ok s
  | none => .error s!"the dump has no symbol {key}"

/-- The vocabulary of a dump, by stable identifiers. -/
def vocab (d : Dump) : Except String (Vocab × Mettapedia.Languages.Micromath.Setup.Base.KernelSyms) := do
  let truth ← sym d "bool.True"
  let two ← sym d "set.Two"
  let bv ← sym d "context.Bvar0"
  let ctxId ← sym d "context.Id"
  let tail ← sym d "context.Tail"
  let imp ← sym d "bool.Impl"
  let and_ ← sym d "bool.And"
  let eq ← sym d "eq.Eq"
  let mem ← sym d "set.In"
  let lift ← sym d "context.Lift"
  let all ← sym d "quant.All"
  let comp ← sym d "context.Comp"
  let pair ← sym d "bool.Pair"
  let lett ← sym d "context.Let"
  let round ← sym d "ite.RoundBool"
  let app ← sym d "lean.model.App.v1"
  let lam ← sym d "lean.model.Lam.v1"
  let pi ← sym d "lean.model.Pi.v1"
  let p0 ← sym d "bool.P0"
  let p1 ← sym d "bool.P1"
  let falsity ← sym d "bool.False"
  let next? := d.symbolIds.lookup "lean.model.Next.v1"
  let trunc? := d.symbolIds.lookup "lean.model.Trunc.v1"
  let sum? := d.symbolIds.lookup "lean.model.Sum.v1"
  let sigma? := d.symbolIds.lookup "lean.model.Sigma.v1"
  let not_ ← sym d "bool.Not"
  let nat? := d.symbolIds.lookup "definition.natural.v1"
  let succ? := d.symbolIds.lookup "definition.successor.v1"
  let join? := d.symbolIds.lookup "set.Union2"
  let pred? := d.symbolIds.lookup "set.Bigunion"
  let subset? := d.symbolIds.lookup "set.Subset"
  let imax? := d.symbolIds.lookup "lean.model.Imax.v1"
  let sortOf? := d.symbolIds.lookup "lean.model.SortOf.v1"
  let chain? := d.symbolIds.lookup "lean.model.Chain.v1"
  let cst : KConst → Nat
    | .truth => truth | .two => two | .bvar0 => bv | .ctxId => ctxId | .ctxTail => tail | .falsity => falsity
  let op : KOp → Nat
    | .imp => imp | .and => and_ | .eq => eq | .mem => mem | .lift => lift | .all => all
    | .comp => comp | .pair => pair | .lett => lett | .round => round | .app => app | .lam => lam | .pi => pi
    | .next => next?.getD 0
    | .trunc => trunc?.getD 0 | .sum => sum?.getD 0 | .sigma => sigma?.getD 0
    | .not => not_ | .nat => nat?.getD 0 | .succ => succ?.getD 0 | .join => join?.getD 0
    | .pred => pred?.getD 0 | .subset => subset?.getD 0 | .imax => imax?.getD 0
    | .sortOf => sortOf?.getD 0 | .chain => chain?.getD 0
  let S : Mettapedia.Languages.Micromath.Setup.Base.KernelSyms :=
    ⟨not_, and_, falsity, ← sym d "set.Upair", ← sym d "ite.Ite"⟩
  let levels := imax?.isSome && nat?.isSome && succ?.isSome && join?.isSome && pred?.isSome && subset?.isSome
  let sorts := levels && next?.isSome && sortOf?.isSome && chain?.isSome
  return (⟨cst, op, p0, p1, next?.isSome, trunc?.isSome && sum?.isSome && sigma?.isSome, levels, sorts⟩, S)

variable (B : Mettapedia.Languages.Micromath.Setup.Base)

def need {α : Type} : Option α → String → Except String α
  | some a, _ => .ok a
  | none, msg => .error msg

/-- A proved rule law, found among the truths of the state. -/
def rule (K : Kit B.facts) (cands : List Nat) (L : Law) : Except String (TDeriv B.facts (eqn K.V.T (L.formal K.V))) :=
  need (B.lawFact K L cands) s!"law {L.name} is not proved by the library proof"

/-- A proved equation law. -/
def equation (K : Kit B.facts) (S : Mettapedia.Languages.Micromath.Setup.Base.KernelSyms) (cands : List Nat) (E : EqLaw) :
    Except String (TDeriv B.facts (E.formal K.V)) := do
  let t ← need (B.lawFact K E.law cands) s!"law {E.name} is not proved by the library proof"
  need (B.eqElim K S t) s!"law {E.name}: the equality axioms of the dump are missing"

/-- `lift t = comp(t, tail)`, from the dump's definition of `ctxLift`. -/
def compTail (K : Kit B.facts) : Except String (∀ t, TDeriv B.facts (eqn (lift K.V t) (comp K.V t (tail K.V)))) := do
  let d ← need (B.fact? ⟨K.V.op .lift, K.V.op .comp, 0, K.V.cst .ctxTail⟩) "the dump does not define ctxLift"
  return fun t => (TDeriv.sub1 d (.proj1 t t) (K.const .ctxTail t t) (.define (.sym (K.V.op .lift)) t t)
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩).appToEqn

/-- `comp(t, ctxId) = t`, from the right identity axiom. -/
def compId (K : Kit B.facts) : Except String (∀ t, TDeriv B.facts (eqn (comp K.V t (ctxId K.V)) t)) := do
  let d ← need (B.fact? ⟨0, K.V.op .comp, 0, K.V.cst .ctxId⟩) "the dump lacks the right identity of ctxComp"
  return fun t => ((TDeriv.sub1 d (.proj1 t Y) (K.const .ctxId t Y) (.proj1 t Y)
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩).appToEqn).symm

/-- `let(a,b) = comp(b, pair(a, ctxId))`, from the dump's definition of `let`. -/
def letDef (K : Kit B.facts) :
    Except String (∀ a b, TDeriv B.facts (eqn (lett K.V a b) (comp K.V b (pair K.V a (ctxId K.V))))) := do
  let ⟨c, dl⟩ ← need (B.definition? (K.V.op .lett)) "the dump does not define let"
  if h : c.f = K.V.op .comp ∧ c.x = 1 then
    let ⟨e, de⟩ ← need (B.definition? c.y) "the dump does not define the environment of let"
    if h' : e.f = K.V.op .pair ∧ e.x = 0 ∧ e.y = K.V.cst .ctxId then
      have dl' : TDeriv B.facts ⟨.sym (K.V.op .lett), .sym (K.V.op .comp), Y, .sym c.y⟩ := by
        rw [h.1, h.2] at dl; exact dl
      have de' : TDeriv B.facts ⟨.sym c.y, .sym (K.V.op .pair), X, .sym (K.V.cst .ctxId)⟩ := by
        rw [h'.1, h'.2.1, h'.2.2] at de; exact de
      return fun a b =>
        let env : TDeriv B.facts ⟨pair K.V a (ctxId K.V), .sym c.y, a, b⟩ :=
          .sub2 de' (.proj1 a b) (K.const .ctxId a b) (.define (.sym (K.V.op .pair)) a (ctxId K.V))
            ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
        (TDeriv.sub1 dl' (.proj2 a b) env (.define (.sym (K.V.op .lett)) a b) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩).appToEqn
    else .error "the environment of let is not pair(X, ctxId)"
  else .error "let is not defined as ctxComp(Y, env)"

/-- The laws of the level calculus, for a dump that defines the levels. -/
def levelLaws (K : Kit B.facts) (S : Mettapedia.Languages.Micromath.Setup.Base.KernelSyms) (cands : List Nat) :
    Except String (LevelLaws B.facts K) := do
  let r := rule B K cands
  let e := equation B K S cands
  return { andHead := ← r Laws.andHead, natZero := ← r Laws.lvlNatZero, natSucc := ← r Laws.lvlNatSucc
           natJoin := ← r Laws.lvlNatJoin, natImax := ← r Laws.lvlNatImax, natPred := ← r Laws.lvlNatPred
           fork := ← r Laws.lvlFork, succNe := ← r Laws.lvlSuccNe, joinNeL := ← r Laws.lvlJoinNeL
           joinNeR := ← r Laws.lvlJoinNeR, joinZero := ← r Laws.lvlJoinZero, neRewrite := ← r Laws.lvlNeRewrite
           succJoin := ← r Laws.lvlSuccJoin, imaxZero := ← r Laws.lvlImaxZero, imaxPos := ← r Laws.lvlImaxPos
           leBase := ← r Laws.lvlLeBase, leRefl := ← r Laws.lvlLeRefl, leSucc := ← r Laws.lvlLeSucc
           leRaise := ← r Laws.lvlLeRaise, leJoin := ← r Laws.lvlLeJoin, leLeft := ← r Laws.lvlLeLeft
           leRight := ← r Laws.lvlLeRight, antisym := ← r Laws.lvlAntisym, leMem := ← r Laws.lvlLeMem
           congSucc := ← r Laws.congSucc, congPred := ← r Laws.congPred, congJoin := ← r Laws.congJoin
           congImax := ← r Laws.congImax, rootGuard := ← r Laws.rootGuard, leRewrite := ← r Laws.lvlLeRewrite
           impRefl := ← r Laws.impRefl, andIntro := ← r Laws.andIntro, impTrans := ← r Laws.impTrans
           roundNat := ← e Laws.roundNat, compSucc := ← e Laws.compSucc, compJoin := ← e Laws.compJoin
           compImax := ← e Laws.compImax, compNat := ← e Laws.compNat, compFalse := ← e Laws.compFalse }

/-- The laws of the sorts at a level, for a dump that also defines the sorts. -/
def sortLaws (K : Kit B.facts) (S : Mettapedia.Languages.Micromath.Setup.Base.KernelSyms) (cands : List Nat) :
    Except String (SortLaws B.facts K) := do
  let r := rule B K cands
  let e := equation B K S cands
  return { congSort := ← r Laws.congSort, sortZero := ← r Laws.sortZero, sortSucc := ← r Laws.sortSucc
           chainMono := ← r Laws.chainMono, sortMono := ← r Laws.sortMono, sortInSort := ← r Laws.sortInSort
           piRSort := ← r Laws.piRSort, chainOne := ← r Laws.chainOne, roundChain := ← e Laws.roundChain
           compSort := ← e Laws.compSort, compChain := ← e Laws.compChain }

/-- The laws of the menagerie, for a dump that defines it. -/
def menagerieLaws (K : Kit B.facts) (S : Mettapedia.Languages.Micromath.Setup.Base.KernelSyms) (cands : List Nat) :
    Except String (MenLaws B.facts K) := do
  let r := rule B K cands
  let e := equation B K S cands
  return { truncForm := ← r Laws.truncForm, truncIntro := ← r Laws.truncIntro, truncElim := ← r Laws.truncElim
           sumInl := ← r Laws.sumInl, sumInr := ← r Laws.sumInr, sigmaPair := ← r Laws.sigmaPair
           unitIntro := ← r Laws.unitIntro, piSum := ← r Laws.piSum, piSigma := ← r Laws.piSigma
           piConst := ← r Laws.piConst, piEmpty := ← r Laws.piEmpty, piFalse := ← r Laws.piFalse
           inhabited := ← r Laws.inhabited, appFalse := ← e Laws.appFalse, compFalse := ← e Laws.compFalse
           compTrue := ← e Laws.compTrue, compTrunc := ← e Laws.compTrunc, compSum := ← e Laws.compSum
           compSigma := ← e Laws.compSigma }

/-- The library of a kernel state: every law, checked against its template. -/
def library (V : Vocab) (S : Mettapedia.Languages.Micromath.Setup.Base.KernelSyms) : Except String (Library B.facts) := do
  let K ← need (B.kit V S) "the dump lacks a pairing or constancy fact"
  let cands := (B.slots.toList.filter fun c => c.out == V.cst .truth && c.x == 0 && c.y == 1).map (·.f)
  let r := rule B K cands
  let e := equation B K S cands
  return {
    K := K
    eqRefl := ← r Laws.eqRefl, varZero := ← r Laws.varZero, weakenGuard := ← r Laws.weakenGuard
    lamRefl := ← r Laws.lamRefl, piReflProp := ← r Laws.piReflProp, convFull := ← r Laws.convFull
    appFull := ← r Laws.appFull, cited := ← r Laws.cited, root := ← r Laws.root
    betaE := ← r Laws.betaE, betaR := ← r Laws.betaR, etaE := ← r Laws.etaE, etaR := ← r Laws.etaR
    irrelE := ← r Laws.irrelE, irrelR := ← r Laws.irrelR, symmE := ← r Laws.symmE, symmR := ← r Laws.symmR
    transE := ← r Laws.transE, transR := ← r Laws.transR, appE := ← r Laws.appE
    lamE := ← r Laws.lamE, lamR := ← r Laws.lamR, piE := ← r Laws.piE, piRProp := ← r Laws.piRProp
    impTrue := ← e Laws.impTrue, allTrue := ← e Laws.allTrue, liftTrue := ← e Laws.liftTrue
    liftImp := ← e Laws.liftImp, liftAnd := ← e Laws.liftAnd, liftEq := ← e Laws.liftEq
    liftIn := ← e Laws.liftIn, roundTrue := ← e Laws.roundTrue, roundAnd := ← e Laws.roundAnd
    roundIn := ← e Laws.roundIn, roundLift := ← e Laws.roundLift, compTwo := ← e Laws.compTwo
    compApp := ← e Laws.compApp, compLam := ← e Laws.compLam, compPi := ← e Laws.compPi
    compHead := ← e Laws.compHead, compLiftCons := ← e Laws.compLiftCons, compLift := ← e Laws.compLift
    compTail := ← compTail B K, compId := ← compId B K, letDef := ← letDef B K
    eqElim := fun h => B.eqElim K S h
    lvl := ← if V.levels then some <$> levelLaws B K S cands else pure none
    srt := ← if V.sorts then some <$> sortLaws B K S cands else pure none
    men := ← if V.menagerie then some <$> menagerieLaws B K S cands else pure none }

end Mettapedia.Validation.Lean.MicromathLibrary


