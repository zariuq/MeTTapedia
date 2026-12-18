module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentsMeaning

/-!
# Controls for the meaning of judgment rows: freshness and scope

A concrete model (`model`): terms are variables, atoms and pairs, and a renaming moves the
variables (`ren_moves`; under a binder `liftK` keeps the bound one, `ren_lifted`). Over it, three
judgment forms `lookup(T, T)`, `j(T, T)` and `k(T)`, and the rows

```
Use . x:T, A:T | lookup(x, A) |- j(x, A);
Intro . A:T | fresh x:T in {with lookup(x, A) in {j(x, A)}} |- k(A);
```

* **Positive** (`introDerivation`, `k_derivable`): `k(c)` is derived in the empty context.
  `Intro`'s slot binds `x` and assumes `lookup(x, c)`; inside it `Use` derives `j(x, c)` from that
  hypothesis, used by its position in the slot (`useDerivation`).
* **Negative, the hypothesis outside its slot** (`lookup_not_derivable`): with no hypotheses,
  `lookup(t, A)` has no derivation in any context, since no schema concludes `lookup`.
* **Negative, the slot without its hypothesis** (`bare_not_derivable`): with `Intro` written as
  `fresh x:T in {j(x, A)}`, `k(c)` has no derivation, since its slot would need `lookup(x, c)` and
  nothing supplies it (`j_not_derivable`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning.FreshnessControls

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.TypeTheory.ParametricJudgment
open Mettapedia.TypeTheory.TelescopeJudgment
open Mettapedia.TypeTheory.JudgmentDerivation

/-! ## The model -/

/-- Terms: variables (de Bruijn), atoms and pairs. -/
inductive Tm where
  | var (i : ℕ)
  | atom (c : String)
  | pair (s t : Tm)
  deriving DecidableEq

/-- A renaming moves the variables. -/
def Tm.ren (f : ℕ → ℕ) : Tm → Tm
  | .var i => .var (f i)
  | .atom c => .atom c
  | .pair s t => .pair (s.ren f) (t.ren f)

theorem Tm.ren_id : ∀ t : Tm, t.ren (fun i => i) = t
  | .var _ => rfl
  | .atom _ => rfl
  | .pair s t => by rw [Tm.ren, Tm.ren_id s, Tm.ren_id t]

theorem Tm.ren_comp (f g : ℕ → ℕ) : ∀ t : Tm, t.ren (fun i => g (f i)) = (t.ren f).ren g
  | .var _ => rfl
  | .atom _ => rfl
  | .pair s t => by rw [Tm.ren, Tm.ren_comp f g s, Tm.ren_comp f g t]; rfl

theorem idxOf?_lt {x : String} {l : List String} {i : ℕ} (h : l.idxOf? x = some i) :
    i < l.length := by
  induction l generalizing i with
  | nil => simp at h
  | cons y l ih =>
      rw [List.idxOf?_cons] at h
      split at h
      · cases h
        simp
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨j, hj, rfl⟩ := h
        simpa using ih hj

/-- A formal over no bound variable. -/
def formal (a : Assign Tm) (x : String) : Option Tm :=
  match a x with
  | some (0, t) => some t
  | _ => none

theorem formal_ren (a : Assign Tm) (f : ℕ → ℕ) (x : String) :
    formal (a.ren Tm.ren f) x = (formal a x).map (Tm.ren f) := by
  unfold formal Assign.ren
  cases a x with
  | none => rfl
  | some kv =>
      obtain ⟨k, t⟩ := kv
      cases k with
      | zero => simp [liftK_zero]
      | succ k => rfl

/-- The term a pattern writes: a name in scope is its variable, a formal its value weakened past
the scope, `(c)` an atom and `pair(p, q)` a pair. -/
def readTm (a : Assign Tm) (scope : List String) : Pattern → Option Tm
  | .fvar x => match scope.idxOf? x with
    | some i => some (.var i)
    | none => (formal a x).map (Tm.ren (· + scope.length))
  | .apply c args => match args with
    | [] => some (.atom c)
    | [p, q] =>
        if c = "pair" then (readTm a scope p).bind fun s => (readTm a scope q).map (.pair s)
        else none
    | _ => none
  | _ => none

theorem readTm_ren (a : Assign Tm) (f : ℕ → ℕ) (scope : List String) :
    ∀ p : Pattern, readTm (a.ren Tm.ren f) scope p =
      (readTm a scope p).map (Tm.ren (liftK scope.length f))
  | .fvar x => by
      unfold readTm
      cases h : scope.idxOf? x with
      | some i => simp [Tm.ren, liftK_lt (idxOf?_lt h)]
      | none =>
          simp only [formal_ren, Option.map_map]
          congr 1
          funext t
          simp only [Function.comp_apply, ← Tm.ren_comp]
          congr 1
          funext i
          exact (liftK_add _ f i).symm
  | .apply c [] => rfl
  | .apply c [p, q] => by
      unfold readTm
      by_cases hc : c = "pair"
      · simp only [hc, ↓reduceIte, readTm_ren a f scope p, readTm_ren a f scope q]
        cases readTm a scope p <;> cases readTm a scope q <;> rfl
      · simp [hc]
  | .apply _ [_] => rfl
  | .apply _ (_ :: _ :: _ :: _) => rfl
  | .bvar _ => rfl
  | .lambda _ _ => rfl
  | .multiLambda _ _ _ => rfl
  | .subst _ _ => rfl
  | .collection _ _ _ => rfl

/-- **The control model.** No row here claims an equation or a step, so the relation is empty. -/
def model : Model where
  Val := Tm
  ren := Tm.ren
  ren_id := Tm.ren_id
  ren_comp := Tm.ren_comp
  read _ scope a p := readTm a scope p
  read_ren _ scope a p f := readTm_ren a f scope p
  holds _ _ _ _ _ := False
  holds_ren _ _ _ _ _ _ h := h

instance : DecidableEq model.Val := inferInstanceAs (DecidableEq Tm)

/-- A renaming moves a variable. -/
theorem ren_moves : model.ren (· + 1) (.var 0) = .var 1 := rfl

/-- Lifted under a binder, it keeps the bound variable and moves the others past it. -/
theorem ren_lifted :
    model.ren (liftK 1 (· + 1)) (.pair (.var 0) (.var 1)) = .pair (.var 0) (.var 2) :=
  rfl

/-- Two names opened by a premise retain their distinction. -/
example (A : TypeExpr) : model.claim .apart A A (.var 0) (.var 1) 2 := by
  refine ⟨rfl, fun f => ?_⟩
  change Tm.var (liftK 2 f 0) ≠ Tm.var (liftK 2 f 1)
  rw [liftK_lt (by decide : 0 < 2), liftK_lt (by decide : 1 < 2)]
  decide

/-- The same indices, when ambient, can be identified. -/
example (A : TypeExpr) : ¬ model.claim .apart A A (.var 0) (.var 1) := by
  intro h
  have different := h.2 (fun _ => 0)
  rw [liftK_zero] at different
  exact different rfl

/-! ## The rows -/

/-- The sort of the control terms. -/
def T : TypeExpr := .base "T"

/-- `lookup(T, T); j(T, T); k(T);` -/
def decls : List Declaration :=
  [⟨"lookup", [T, T], [], .ordinary⟩, ⟨"j", [T, T], [], .ordinary⟩, ⟨"k", [T], [], .ordinary⟩]

/-- `lookup(x, A)`. -/
def lookupCall : Call := ⟨"lookup", [.fvar "x", .fvar "A"]⟩

/-- `j(x, A)`. -/
def jCall : Call := ⟨"j", [.fvar "x", .fvar "A"]⟩

/-- `Use . x:T, A:T | lookup(x, A) |- j(x, A);` -/
def use : Inference := ⟨"Use", [("x", T), ("A", T)], [.call lookupCall], jCall⟩

/-- `Intro . A:T | fresh x:T in {with lookup(x, A) in {j(x, A)}} |- k(A);` -/
def intro : Inference :=
  ⟨"Intro", [("A", T)], [.fresh "x" T [.assuming lookupCall [.call jCall]]], ⟨"k", [.fvar "A"]⟩⟩

/-- `Intro . A:T | fresh x:T in {j(x, A)} |- k(A);`: the binder without its hypothesis. -/
def introBare : Inference :=
  ⟨"Intro", [("A", T)], [.fresh "x" T [.call jCall]], ⟨"k", [.fvar "A"]⟩⟩

/-- `lookup(x, A)` as a judgment. -/
def lookupJ (x A : Tm) : Judgment model decls := (⟨0, by decide⟩, [x, A])

/-- `j(x, A)` as a judgment. -/
def jJ (x A : Tm) : Judgment model decls := (⟨1, by decide⟩, [x, A])

/-- `k(A)` as a judgment. -/
def kJ (A : Tm) : Judgment model decls := (⟨2, by decide⟩, [A])

/-- The derivations of a row set. -/
abbrev Derives (rows : List Inference) (p : Sequent (judgments model decls)) : Type :=
  Derivation ((signature model decls rows).signature weakening.wk) p

theorem declIndex_lookup : declIndex decls "lookup" = some ⟨0, by decide⟩ := by decide

theorem declIndex_j : declIndex decls "j" = some ⟨1, by decide⟩ := by decide

theorem declIndex_k : declIndex decls "k" = some ⟨2, by decide⟩ := by decide

/-! ## Positive: the hypothesis used inside its slot -/

/-- `Use` at `j(var 0, c)`: `x := var 0`, `A := c`. -/
def useInst : Instance model decls use (jJ (.var 0) (.atom "c")) where
  assign y := if y = "x" then some (0, .var 0) else if y = "A" then some (0, .atom "c") else none
  concl := by decide
  premises := by decide
  facts := by decide
  conditions _ hc := absurd hc List.not_mem_nil

/-- `Use`, the first schema. -/
def useOp : Fin [use, intro].length := ⟨0, by decide⟩

/-- `Intro`, the second schema. -/
def introOp : Fin [use, intro].length := ⟨1, by decide⟩

/-- **`Use` inside the slot**: `j(var 0, c)` from the slot's hypothesis `lookup(var 0, c)`, the
rule using position `0`. -/
noncomputable def useDerivation :
    Derives [use, intro] ⟨(1 : ℕ), [lookupJ (.var 0) (.atom "c")], jJ (.var 0) (.atom "c")⟩ :=
  .node (.inr ⟨useOp, useInst⟩) fun
    | ⟨0, _⟩ => TSignature.hyp _ Var.here
    | ⟨k + 1, h⟩ => absurd (show k + 1 < 1 from h) (by omega)

/-- `Intro` at `k(c)`: `A := c`. -/
def introInst : Instance model decls intro (kJ (.atom "c")) where
  assign y := if y = "A" then some (0, .atom "c") else none
  concl := by decide
  premises := by decide
  facts := by decide
  conditions _ hc := absurd hc List.not_mem_nil

/-- **`k(c)` in the empty context**: `Intro`'s slot binds `x` and assumes `lookup(x, c)`, and
`useDerivation` derives its premise `j(x, c)` from that hypothesis. -/
noncomputable def introDerivation : Derives [use, intro] ⟨(0 : ℕ), [], kJ (.atom "c")⟩ :=
  .node (.inr ⟨introOp, introInst⟩) fun
    | ⟨0, _⟩ => useDerivation
    | ⟨k + 1, h⟩ => absurd (show k + 1 < 1 from h) (by omega)

theorem k_derivable : Nonempty (Derives [use, intro] ⟨(0 : ℕ), [], kJ (.atom "c")⟩) :=
  ⟨introDerivation⟩

/-! ## Negatives -/

theorem readCall_head {M : Model} {ds : List Declaration} {scope : List String}
    {a : Assign M.Val} {c : Call} {j : Judgment M ds} (h : readCall M ds scope a c = some j) :
    declIndex ds c.head = some j.1 := by
  unfold readCall at h
  cases hd : declIndex ds c.head with
  | none => simp [hd] at h
  | some d =>
      simp only [hd, Option.bind_some, Option.map_eq_some_iff] at h
      obtain ⟨_, _, rfl⟩ := h
      rfl

/-- The form of a premise is the one its call names. -/
theorem premise_head (rows : List Inference) {o : Fin rows.length} {Γ : ℕ}
    {j : Judgment model decls} (i : Instance model decls rows[o] j)
    (s : Fin (slots rows[o]).length) :
    declIndex decls (slots rows[o])[s].call.head =
      some ((signature model decls rows).premise (Γ := Γ) i s).1 :=
  readCall_head (Option.some_get _).symm

/-- **The hypothesis outside its slot**: with no hypotheses, a `lookup` judgment has no
derivation, in any context, from rows none of which concludes `lookup`. -/
theorem lookup_not_derivable (rows : List Inference)
    (none_concludes : ∀ o : Fin rows.length,
      declIndex decls rows[o].conclusion.head ≠ some ⟨0, by decide⟩)
    (n : ℕ) (j : Judgment model decls) (hj : j.1 = ⟨0, by decide⟩) :
    IsEmpty (Derives rows ⟨(n : ℕ), [], j⟩) := by
  refine ⟨fun d => ?_⟩
  match d with
  | .node r _ =>
      rcases r with x | ⟨o, i⟩
      · nomatch x
      · exact none_concludes o ((readCall_head i.concl).trans (congrArg some hj))

/-- In particular `lookup(var 0, c)`, the hypothesis `Intro`'s slot assumes, has no derivation
outside the slot. -/
theorem fact_not_derivable_outside (n : ℕ) :
    IsEmpty (Derives [use, intro] ⟨(n : ℕ), [], lookupJ (.var 0) (.atom "c")⟩) :=
  lookup_not_derivable [use, intro] (by decide) n _ rfl

/-- With `Use` and the bare `Intro`, a `j` judgment has no derivation without hypotheses. -/
theorem j_not_derivable (n : ℕ) (j : Judgment model decls) (hj : j.1 = ⟨1, by decide⟩) :
    IsEmpty (Derives [use, introBare] ⟨(n : ℕ), [], j⟩) := by
  refine ⟨fun d => ?_⟩
  match d with
  | .node r premises =>
      rcases r with v | ⟨⟨o, ho⟩, i⟩
      · nomatch v
      · match o, ho, i, premises with
        | 0, ho, i, premises =>
            have h := premise_head [use, introBare] (o := ⟨0, ho⟩) (Γ := n) i ⟨0, Nat.zero_lt_one⟩
            change declIndex decls "lookup" = _ at h
            rw [declIndex_lookup] at h
            exact (lookup_not_derivable [use, introBare] (by decide) _ _
              (Option.some.inj h).symm).false (premises ⟨0, Nat.zero_lt_one⟩)
        | 1, _, i, _ =>
            have h := readCall_head i.concl
            change declIndex decls "k" = _ at h
            rw [declIndex_k, hj] at h
            exact absurd (congrArg Fin.val (Option.some.inj h)) (by decide)
        | _ + 2, ho, _, _ => exact absurd ho (by simp)

/-- **The slot without its hypothesis**: with `Intro` written as `fresh x:T in {j(x, A)}`, `k(c)`
has no derivation. -/
theorem bare_not_derivable :
    IsEmpty (Derives [use, introBare] ⟨(0 : ℕ), [], kJ (.atom "c")⟩) := by
  refine ⟨fun d => ?_⟩
  match d with
  | .node r premises =>
      rcases r with v | ⟨⟨o, ho⟩, i⟩
      · nomatch v
      · match o, ho, i, premises with
        | 0, _, i, _ =>
            have h := readCall_head i.concl
            change declIndex decls "j" = _ at h
            rw [declIndex_j] at h
            exact absurd (congrArg Fin.val (Option.some.inj h)) (by decide)
        | 1, ho, i, premises =>
            have h := premise_head [use, introBare] (o := ⟨1, ho⟩) (Γ := 0) i ⟨0, Nat.zero_lt_one⟩
            change declIndex decls "j" = _ at h
            rw [declIndex_j] at h
            exact (j_not_derivable _ _ (Option.some.inj h).symm).false
              (premises ⟨0, Nat.zero_lt_one⟩)
        | _ + 2, ho, _, _ => exact absurd ho (by simp)

end Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning.FreshnessControls
