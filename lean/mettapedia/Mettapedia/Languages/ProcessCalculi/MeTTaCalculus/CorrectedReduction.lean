module

public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.CorrectedUnification
public import Mathlib.Data.Nat.Pairing

/-!
# Capture-avoiding COMM for the MeTTa-calculus

A guard `for(t <- x)P` binds every variable of its pattern `t`, in `t` and in
`P`; the channel `x` is outside its scope. Alpha-equivalence is decided by
closing every guard in a locally nameless representation: each bound occurrence
becomes the code of its guard's depth and its position in the guard's pattern
(`close`). Two processes are alpha-equivalent when their closed forms are equal
(`AlphaEq`), and the manuscript's renaming rule preserves the closed form
(`alpha_closeIn`, `alpha_alphaEq`).

The executable step works on the closed form, so alpha-equivalent sources have
the same reducts (`cstep_alpha_invariant`). Its COMM opens each input apart:
the bound variables of both patterns become fresh names, distinct from each
other and from every free name of the redex; then the patterns are unified by
the principal unifier, and each continuation receives the dotted unifier.

The relational semantics `Step admit` has the manuscript's four rules over
named processes, with alpha-equivalence as its equivalence. Its COMM carries
Barendregt's variable convention (`Apart`): the inputs' pattern variables are
distinct from each other, absent from the other input, and never rebound inside
their own continuation.

## References

* L. G. Meredith and M. Radestock, "A Reflective Higher-Order Calculus",
  *Electron. Notes Theor. Comput. Sci.* 141(5):49–67, 2005 (reflective COMM
  and quoting/reflection semantics).
* C. McBride and J. McKinna, "I Am Not a Number — I Am a Free Variable",
  *Proc. ACM SIGPLAN Workshop on Haskell*, pp. 1–9, 2004; and B. Aydemir,
  A. Charguéraud, B. C. Pierce, R. Pollack, and S. Weirich, "Engineering Formal
  Metatheory", *POPL 2008*, pp. 3–15 (locally nameless closing and opening).
* A. Charguéraud, "The Locally Nameless Representation", *J. Autom. Reason.*
  49(3):363–408, 2012.
* H. P. Barendregt, *The Lambda Calculus: Its Syntax and Semantics*, §2.1.13,
  North-Holland, 1984 (variable convention); M. J. Gabbay and A. M. Pitts,
  "A New Approach to Abstract Syntax with Variable Binding", *Formal Aspects
  Comput.* 13(3–5):341–363, 2002.
* J. A. Robinson, "A Machine-Oriented Logic Based on the Resolution Principle",
  *J. ACM* 12(1):23–41, 1965 (most general / principal unifiers).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.Corrected

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.MeTTaOperationsComm
  (psubst pvars PSubst firstOrder applyDot_eq)

/-! ## Binding structure -/

/-- Where a bound variable is bound: the depth of its guard, counted outward,
and its position in that guard's frame. -/
def lookupBound : List (List String) → String → Option (ℕ × ℕ)
  | [], _ => none
  | vs :: env, x =>
      if x ∈ vs then some (0, vs.idxOf x)
      else (lookupBound env x).map fun found => (found.1 + 1, found.2)

/-- The code of a bound occurrence. -/
def boundCode (depth index : ℕ) : Pattern := .bvar (Nat.pair depth index)

mutual
/-- Close every guard: bound occurrences become codes. -/
def closeIn (env : List (List String)) : Pattern → Pattern
  | .fvar x =>
      match lookupBound env x with
      | some found => boundCode found.1 found.2
      | none => .fvar x
  | .bvar n => .bvar n
  | .apply c args => .apply c (if c = "MFor" then closeFor env args else closeList env args)
  | .lambda nm body => .lambda nm (closeIn env body)
  | .multiLambda n nms body => .multiLambda n nms (closeIn env body)
  | .subst body repl => .subst (closeIn env body) (closeIn env repl)
  | .collection ct elems rest => .collection ct (closeList env elems) rest
def closeList (env : List (List String)) : List Pattern → List Pattern
  | [] => []
  | p :: ps => closeIn env p :: closeList env ps
/-- The arguments of a guard: pattern, channel, continuation. -/
def closeFor (env : List (List String)) : List Pattern → List Pattern
  | [] => []
  | [p] => [closeIn env p]
  | [p, q] => [closeIn env p, closeIn env q]
  | t :: x :: k :: rest =>
      closeIn [pvars (closeIn [] t)] t :: closeIn env x :: closeIn (pvars (closeIn [] t) :: env) k ::
        closeList env rest
end

/-- The variables a guard with pattern `t` binds: the free variables of `t`,
listed by occurrence; a variable's position is its first occurrence. Guards
quoted inside a pattern bind their own variables. -/
def frame (t : Pattern) : List String := pvars (closeIn [] t)

/-- The closed form of a process. -/
def close (p : Pattern) : Pattern := closeIn [] p

/-- Alpha-equivalence: equal closed forms. -/
def AlphaEq (p q : Pattern) : Prop := close p = close q

instance (p q : Pattern) : Decidable (AlphaEq p q) := inferInstanceAs (Decidable (close p = close q))

/-! ## Opening a closed guard -/

mutual
/-- Replace the codes bound at depth `depth` by the given values. Patterns of
inner guards bind only their own frame and are left alone. -/
def instantiateAt (depth : ℕ) (value : ℕ → Option Pattern) : Pattern → Pattern
  | .bvar n =>
      if (Nat.unpair n).1 = depth then (value (Nat.unpair n).2).getD (.bvar n) else .bvar n
  | .fvar x => .fvar x
  | .apply c args =>
      .apply c (if c = "MFor" then instantiateFor depth value args
        else instantiateList depth value args)
  | .lambda nm body => .lambda nm (instantiateAt depth value body)
  | .multiLambda n nms body => .multiLambda n nms (instantiateAt depth value body)
  | .subst body repl => .subst (instantiateAt depth value body) (instantiateAt depth value repl)
  | .collection ct elems rest => .collection ct (instantiateList depth value elems) rest
def instantiateList (depth : ℕ) (value : ℕ → Option Pattern) : List Pattern → List Pattern
  | [] => []
  | p :: ps => instantiateAt depth value p :: instantiateList depth value ps
def instantiateFor (depth : ℕ) (value : ℕ → Option Pattern) : List Pattern → List Pattern
  | [] => []
  | [p] => [instantiateAt depth value p]
  | [p, q] => [instantiateAt depth value p, instantiateAt depth value q]
  | t :: x :: k :: rest =>
      t :: instantiateAt depth value x :: instantiateAt (depth + 1) value k ::
        instantiateList depth value rest
end

/-- Open the outermost frame with names. -/
def openWith (names : List String) (p : Pattern) : Pattern :=
  instantiateAt 0 (fun index => names[index]?.map Pattern.fvar) p

/-- Open a guard's own pattern: its codes are all at depth zero. -/
def openPattern (names : List String) (t : Pattern) : Pattern :=
  instantiateAt 0 (fun index => names[index]?.map Pattern.fvar) t

/-! ## Fresh names -/

def maxLength : List String → ℕ
  | [] => 0
  | name :: names => max name.length (maxLength names)

/-- A name longer than every name in `avoid`. -/
def freshName (avoid : List String) (slot : ℕ) : String :=
  String.ofList (List.replicate (maxLength avoid + slot + 1) '#')

/-- `count` fresh names starting at `start`. -/
def freshNames (avoid : List String) (start count : ℕ) : List String :=
  (List.range count).map fun slot => freshName avoid (start + slot)

/-! ## Guard-free patterns and code counts -/

mutual
/-- No guard occurs anywhere in the pattern. -/
def guardFree : Pattern → Bool
  | .bvar _ => true
  | .fvar _ => true
  | .apply c args => c != "MFor" && guardFreeList args
  | .lambda _ body => guardFree body
  | .multiLambda _ _ body => guardFree body
  | .subst body repl => guardFree body && guardFree repl
  | .collection _ elems _ => guardFreeList elems
def guardFreeList : List Pattern → Bool
  | [] => true
  | p :: ps => guardFree p && guardFreeList ps
end

mutual
/-- How many codes occur; enough names to open a closed pattern. -/
def codeCount : Pattern → ℕ
  | .bvar _ => 1
  | .fvar _ => 0
  | .apply _ args => codeCountList args
  | .lambda _ body => codeCount body
  | .multiLambda _ _ body => codeCount body
  | .subst body repl => codeCount body + codeCount repl
  | .collection _ elems _ => codeCountList elems
def codeCountList : List Pattern → ℕ
  | [] => 0
  | p :: ps => codeCount p + codeCountList ps
end

/-! ## The corrected executable step -/

/-- Is this a guard? Returns pattern, channel and continuation. -/
def asGuard : Pattern → Option (Pattern × Pattern × Pattern)
  | .apply "MFor" [t, x, k] => some (t, x, k)
  | _ => none

/-- Complete a binding list: every variable of `vs` that it leaves unbound is
bound to itself. The dot of the completed list quotes every pattern variable:
a bound one reads the quotation of its value, an unbound one the quotation
of itself. -/
def completeBindings (vs : List String) (bs : Bindings) : Bindings :=
  bs ++ (vs.filter fun v => (bs.lookup v).isNone).map fun v => (v, .fvar v)

/-- COMM on closed guards: open both inputs apart, unify, and dot both bodies
with the completed unifier. -/
def commClosed (avoid : List String) (first second : Pattern) : List Pattern :=
  match asGuard first, asGuard second with
  | some (t, x, k), some (u, y, l) =>
      if x = y ∧ guardFree t = true ∧ guardFree u = true then
        let leftNames := freshNames avoid 0 (codeCount t)
        let rightNames := freshNames avoid (codeCount t) (codeCount u)
        match unify (openPattern leftNames t) (openPattern rightNames u) with
        | some bs =>
            let all := completeBindings
              (pvars (openPattern leftNames t) ++ pvars (openPattern rightNames u)) bs
            [par (applyDot all (openWith leftNames k)) (applyDot all (openWith rightNames l))]
        | none => []
      else []
  | _, _ => []

/-- One step of a closed process: COMM at a binary parallel composition, the
left component's steps under it, and reflection over its process's steps. -/
def stepClosed (avoid : List String) : Pattern → List Pattern
  | .collection .hashBag [p, q] none =>
      commClosed avoid p q ++ (stepClosed avoid p).map fun next => par next q
  | .apply "MRef" [x, p] => (stepClosed avoid p).map fun next => pFor (tProc next) x pZero
  | _ => []

/-- **The corrected executable step.** -/
def cstep (p : Pattern) : List Pattern := stepClosed (pvars (close p)) (close p)

/-! ## Equations of the closed form -/

theorem pvars_apply (c : String) (args : List Pattern) :
    pvars (.apply c args) = pvars.pvarsList args := by simp [pvars]

theorem mem_pvarsList {ps : List Pattern} {x : String} :
    x ∈ pvars.pvarsList ps ↔ ∃ p ∈ ps, x ∈ pvars p := by
  induction ps with
  | nil => simp [pvars.pvarsList]
  | cons p ps ih => simp [pvars.pvarsList, ih]

theorem closeIn_pFor (env : List (List String)) (t x k : Pattern) :
    closeIn env (pFor t x k) = pFor (closeIn [frame t] t) (closeIn env x) (closeIn (frame t :: env) k) := by
  simp [pFor, closeIn, closeFor, closeList, frame]

theorem closeIn_par (env : List (List String)) (p q : Pattern) :
    closeIn env (par p q) = par (closeIn env p) (closeIn env q) := by
  simp [par, pPar, closeIn, closeList]

theorem closeIn_pReflect (env : List (List String)) (x p : Pattern) :
    closeIn env (pReflect x p) = pReflect (closeIn env x) (closeIn env p) := by
  simp [pReflect, closeIn, closeList]

theorem closeIn_nQuote (env : List (List String)) (p : Pattern) :
    closeIn env (nQuote p) = nQuote (closeIn env p) := by
  simp [nQuote, closeIn, closeList]

theorem closeIn_tProc (env : List (List String)) (p : Pattern) :
    closeIn env (tProc p) = tProc (closeIn env p) := by
  simp [tProc, closeIn, closeList]

theorem closeIn_pZero (env : List (List String)) : closeIn env pZero = pZero := by
  simp [pZero, closeIn, closeList]

/-- Frames that bind nothing find nothing. -/
theorem lookupBound_of_empty {env : List (List String)} (empty : ∀ f ∈ env, f = []) (x : String) :
    lookupBound env x = none := by
  induction env with
  | nil => rfl
  | cons f env ih =>
      have head := empty f (List.mem_cons_self ..)
      subst head
      simp [lookupBound, ih fun g member => empty g (List.mem_cons_of_mem _ member)]

theorem lookupBound_isSome_of_mem {env : List (List String)} {f : List String} {x : String}
    (inside : f ∈ env) (member : x ∈ f) : ∃ found, lookupBound env x = some found := by
  induction env with
  | nil => cases inside
  | cons g env ih =>
      by_cases here : x ∈ g
      · exact ⟨(0, g.idxOf x), by simp [lookupBound, here]⟩
      · rcases List.mem_cons.mp inside with same | later
        · subst same; exact absurd member here
        · obtain ⟨found, eq⟩ := ih later
          exact ⟨(found.1 + 1, found.2), by simp [lookupBound, here, eq]⟩

theorem lookupBound_cons_isSome {env : List (List String)} {f : List String} {x : String}
    (found : ∃ found, lookupBound env x = some found) : ∃ found, lookupBound (f :: env) x = some found := by
  obtain ⟨found, eq⟩ := found
  by_cases here : x ∈ f
  · exact ⟨(0, f.idxOf x), by simp [lookupBound, here]⟩
  · exact ⟨(found.1 + 1, found.2), by simp [lookupBound, here, eq]⟩

theorem pvarsList_eq_flatMap (ps : List Pattern) : pvars.pvarsList ps = ps.flatMap pvars := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [pvars.pvarsList, ih]

theorem mem_pvars_apply_of' {c : String} {args : List Pattern} {q : Pattern} (member : q ∈ args)
    {x : String} (occurs : x ∈ pvars q) : x ∈ pvars (.apply c args) := by
  rw [pvars_apply, pvarsList_eq_flatMap]; exact List.mem_flatMap.mpr ⟨q, member, occurs⟩

theorem closeList_eq_map (env : List (List String)) (ps : List Pattern) :
    closeList env ps = ps.map (closeIn env) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [closeList, ih]

theorem closeFor_cons3 (env : List (List String)) (t x k : Pattern) (rest : List Pattern) :
    closeFor env (t :: x :: k :: rest) =
      closeIn [frame t] t :: closeIn env x :: closeIn (frame t :: env) k :: rest.map (closeIn env) := by
  simp [closeFor, closeList_eq_map, frame]

/-- The arguments of `apply`, closed. -/
theorem closeIn_apply (env : List (List String)) (c : String) (args : List Pattern) :
    closeIn env (.apply c args) =
      .apply c (if c = "MFor" then closeFor env args else args.map (closeIn env)) := by
  simp [closeIn, closeList_eq_map]

@[elab_as_elim]
private theorem pattern_ind {P : Pattern → Prop}
    (hbvar : ∀ n, P (.bvar n))
    (hfvar : ∀ x, P (.fvar x))
    (happly : ∀ c args, (∀ q ∈ args, P q) → P (.apply c args))
    (hlambda : ∀ nm body, P body → P (.lambda nm body))
    (hmulti : ∀ n nms body, P body → P (.multiLambda n nms body))
    (hsubst : ∀ body repl, P body → P repl → P (.subst body repl))
    (hcoll : ∀ ct elems rest, (∀ q ∈ elems, P q) → P (.collection ct elems rest))
    (p : Pattern) : P p := by
  induction p using Pattern.rec (motive_2 := fun ps => ∀ q ∈ ps, P q) with
  | bvar n => exact hbvar n
  | fvar x => exact hfvar x
  | apply c args ih => exact happly c args ih
  | lambda nm body ih => exact hlambda nm body ih
  | multiLambda n nms body ih => exact hmulti n nms body ih
  | subst body repl ihb ihr => exact hsubst body repl ihb ihr
  | collection ct elems rest ih => exact hcoll ct elems rest ih
  | nil => simp_all
  | cons p ps head tail =>
      rename_i q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact head
      · exact tail q hq

@[elab_as_elim]
private theorem pattern_guard_ind {P : Pattern → Prop}
    (hbvar : ∀ n, P (.bvar n))
    (hfvar : ∀ x, P (.fvar x))
    (hplain : ∀ c args, (c ≠ "MFor" ∨ args.length < 3) → (∀ q ∈ args, P q) → P (.apply c args))
    (hguard : ∀ t x k rest, P t → P x → P k → (∀ q ∈ rest, P q) →
      P (.apply "MFor" (t :: x :: k :: rest)))
    (hlambda : ∀ nm body, P body → P (.lambda nm body))
    (hmulti : ∀ n nms body, P body → P (.multiLambda n nms body))
    (hsubst : ∀ body repl, P body → P repl → P (.subst body repl))
    (hcoll : ∀ ct elems rest, (∀ q ∈ elems, P q) → P (.collection ct elems rest))
    (p : Pattern) : P p := by
  refine pattern_ind hbvar hfvar (fun c args ih => ?_) hlambda hmulti hsubst hcoll p
  by_cases guard : c = "MFor"
  · subst guard
    match args with
    | [] | [_] | [_, _] => exact hplain "MFor" _ (.inr (by simp)) ih
    | t :: x :: k :: rest =>
        exact hguard t x k rest (ih t (by simp)) (ih x (by simp)) (ih k (by simp))
          fun q mq => ih q (by simp [mq])
  · exact hplain c args (.inl guard) ih

private theorem closeFor_short (env : List (List String)) (args : List Pattern)
    (short : args.length < 3) : closeFor env args = args.map (closeIn env) := by
  match args, short with
  | [], _ => rfl
  | [_], _ => simp [closeFor]
  | [_, _], _ => simp [closeFor]

private theorem closeIn_apply_plain (env : List (List String)) {c : String} {args : List Pattern}
    (plain : c ≠ "MFor" ∨ args.length < 3) :
    closeIn env (.apply c args) = .apply c (args.map (closeIn env)) := by
  rw [closeIn_apply]
  rcases plain with ne | short
  · rw [ite_eq_right ne]
  · split
    · rw [closeFor_short env args short]
    · rfl

private theorem closeIn_apply_guard (env : List (List String)) (t x k : Pattern)
    (rest : List Pattern) :
    closeIn env (.apply "MFor" (t :: x :: k :: rest)) =
      .apply "MFor" (closeIn [frame t] t :: closeIn env x :: closeIn (frame t :: env) k ::
        rest.map (closeIn env)) := by
  rw [closeIn_apply, ite_eq_left rfl, closeFor_cons3]

private theorem plain_map {c : String} {args : List Pattern} (f : Pattern → Pattern)
    (plain : c ≠ "MFor" ∨ args.length < 3) : c ≠ "MFor" ∨ (args.map f).length < 3 := by
  simpa using plain

/-- Every way of closing an argument list closes each argument in some
environment that extends `env` by at most one frame of the arguments. -/
theorem closeFor_cases (env : List (List String)) (args : List Pattern) :
    (args.length < 3 ∧ closeFor env args = args.map (closeIn env)) ∨
      ∃ t x k rest, args = t :: x :: k :: rest ∧
        closeFor env args =
          closeIn [frame t] t :: closeIn env x :: closeIn (frame t :: env) k :: rest.map (closeIn env) := by
  match args with
  | [] | [_] | [_, _] => exact .inl ⟨by simp, closeFor_short env _ (by simp)⟩
  | t :: x :: k :: rest => exact .inr ⟨t, x, k, rest, rfl, closeFor_cons3 env t x k rest⟩

theorem filter_flatMap' {α β : Type} (l : List α) (f : α → List β) (P : β → Bool) :
    (l.flatMap f).filter P = l.flatMap fun a => (f a).filter P := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.filter_append, ih]

theorem lookupBound_cons_isNone (f : List String) (env : List (List String)) (y : String) :
    (lookupBound (f :: env) y).isNone = ((lookupBound [f] y).isNone && (lookupBound env y).isNone) := by
  by_cases here : y ∈ f <;> simp [lookupBound, here]

/-- Closing in an environment removes exactly the free variables it binds. -/
theorem pvars_closeIn (p : Pattern) : ∀ env : List (List String),
    pvars (closeIn env p) = (pvars (closeIn [] p)).filter fun y => (lookupBound env y).isNone := by
  refine pattern_guard_ind
    (fun _ _ => by simp [closeIn, pvars])
    (fun x env => by cases h : lookupBound env x <;> simp [closeIn, h, boundCode, pvars, lookupBound])
    (fun c args plain ih env => by
      rw [closeIn_apply_plain env plain, closeIn_apply_plain [] plain, pvars_apply, pvars_apply,
        pvarsList_eq_flatMap, pvarsList_eq_flatMap, List.flatMap_map, List.flatMap_map, filter_flatMap']
      exact List.flatMap_congr fun q mq => ih q mq env)
    (fun t x k rest iht ihx ihk ihrest env => by
      rw [closeIn_apply_guard env, closeIn_apply_guard [], pvars_apply, pvars_apply,
        pvarsList_eq_flatMap, pvarsList_eq_flatMap]
      have patternNil : pvars (closeIn [frame t] t) = [] := by
        rw [iht [frame t], List.filter_eq_nil_iff]
        intro y member; simp [lookupBound, frame, member]
      simp only [List.flatMap_cons, List.flatMap_map, patternNil, List.nil_append,
        List.filter_append, filter_flatMap']
      rw [ihx env, ihk (frame t :: env), ihk [frame t], List.filter_filter]
      congr 1; congr 1
      · congr 1; funext y; rw [lookupBound_cons_isNone, Bool.and_comm]
      · exact List.flatMap_congr fun q mq => ihrest q mq env)
    (fun _ _ ih env => by simpa [closeIn, pvars] using ih env)
    (fun _ _ _ ih env => by simpa [closeIn, pvars] using ih env)
    (fun _ _ ihb ihr env => by simp [closeIn, pvars, ihb env, ihr env, List.filter_append])
    (fun _ _ _ ih env => by
      simp only [closeIn, closeList_eq_map, pvars, pvarsList_eq_flatMap, List.flatMap_map, filter_flatMap']
      exact List.flatMap_congr fun q mq => ih q mq env)
    p

/-- Closing only removes variables. -/
theorem pvars_closeIn_subset (p : Pattern) : ∀ env : List (List String), ∀ y ∈ pvars (closeIn env p),
    y ∈ pvars p := by
  refine pattern_guard_ind
    (fun _ _ _ h => by simp [closeIn, pvars] at h)
    (fun x env y h => by cases eq : lookupBound env x <;> simp_all [closeIn, boundCode, pvars])
    (fun c args plain ih env y h => by
      rw [closeIn_apply_plain env plain, pvars_apply, pvarsList_eq_flatMap, List.flatMap_map] at h
      obtain ⟨q, mq, hy⟩ := List.mem_flatMap.mp h
      exact mem_pvars_apply_of' mq (ih q mq env y hy))
    (fun t x k rest iht ihx ihk ihrest env y h => by
      rw [closeIn_apply_guard env, pvars_apply, pvarsList_eq_flatMap] at h
      obtain ⟨r, mr, hy⟩ := List.mem_flatMap.mp h
      simp only [List.mem_cons, List.mem_map] at mr
      rcases mr with rfl | rfl | rfl | ⟨q, mq, rfl⟩
      · exact mem_pvars_apply_of' (by simp) (iht _ y hy)
      · exact mem_pvars_apply_of' (by simp) (ihx _ y hy)
      · exact mem_pvars_apply_of' (by simp) (ihk _ y hy)
      · exact mem_pvars_apply_of' (by simp [mq]) (ihrest q mq _ y hy))
    (fun _ _ ih env y h => by simpa [pvars] using ih env y (by simpa [closeIn, pvars] using h))
    (fun _ _ _ ih env y h => by simpa [pvars] using ih env y (by simpa [closeIn, pvars] using h))
    (fun _ _ ihb ihr env y h => by
      simp only [closeIn, pvars, List.mem_append] at h ⊢
      exact h.imp (ihb env y) (ihr env y))
    (fun _ _ _ ih env y h => by
      simp only [closeIn, closeList_eq_map, pvars, pvarsList_eq_flatMap, List.mem_flatMap,
        List.mem_map] at h ⊢
      obtain ⟨_, ⟨q, mq, rfl⟩, hy⟩ := h
      exact ⟨q, mq, ih q mq env y hy⟩)
    p

theorem frame_subset (t : Pattern) : ∀ y ∈ frame t, y ∈ pvars t := pvars_closeIn_subset t []

/-- A guard's pattern, closed in its own frame, has no variables. -/
theorem pvars_closed_pattern (t : Pattern) : pvars (closeIn [frame t] t) = [] := by
  rw [pvars_closeIn, List.filter_eq_nil_iff]
  intro y member
  simp [lookupBound, frame, member]

theorem frame_closed_pattern (t : Pattern) : frame (closeIn [frame t] t) = [] := by
  have sub := pvars_closeIn_subset (closeIn [frame t] t) []
  rw [pvars_closed_pattern] at sub
  show pvars (closeIn [] (closeIn [frame t] t)) = []
  exact List.eq_nil_iff_forall_not_mem.mpr fun y member => by simpa using sub y member

/-- Closing again in frames that bind nothing changes nothing. -/
theorem closeIn_closeIn (p : Pattern) :
    ∀ env env' : List (List String), (∀ f ∈ env, f = []) →
      closeIn env (closeIn env' p) = closeIn env' p := by
  refine pattern_guard_ind
    (fun _ _ _ _ => rfl)
    (fun x env env' empty => by
      cases eq : lookupBound env' x with
      | none => simp [closeIn, eq, lookupBound_of_empty empty]
      | some found => simp [closeIn, eq, boundCode])
    (fun c args plain ih env env' empty => by
      rw [closeIn_apply_plain env' plain, closeIn_apply_plain env (plain_map _ plain), List.map_map]
      congr 1; exact List.map_congr_left fun q mq => ih q mq env env' empty)
    (fun t x k rest iht ihx ihk ihrest env env' empty => by
      rw [closeIn_apply_guard env', closeIn_apply_guard env, frame_closed_pattern, List.map_map]
      congr 1
      refine List.cons_eq_cons.mpr ⟨iht [[]] [frame t] (by simp),
        List.cons_eq_cons.mpr ⟨ihx env env' empty,
          List.cons_eq_cons.mpr ⟨ihk ([] :: env) (frame t :: env')
            (fun f mf => (List.mem_cons.mp mf).elim id (empty f)),
            List.map_congr_left fun q mq => ihrest q mq env env' empty⟩⟩⟩)
    (fun _ _ ih env env' empty => by simp [closeIn, ih env env' empty])
    (fun _ _ _ ih env env' empty => by simp [closeIn, ih env env' empty])
    (fun _ _ ihb ihr env env' empty => by simp [closeIn, ihb env env' empty, ihr env env' empty])
    (fun _ _ _ ih env env' empty => by
      simp only [closeIn, closeList_eq_map, List.map_map]
      congr 1; exact List.map_congr_left fun q mq => ih q mq env env' empty)
    p

/-- The closed form is a fixed point of closing. -/
theorem close_close (p : Pattern) : close (close p) = close p :=
  closeIn_closeIn p [] [] (by simp)

theorem alphaEq_close (p : Pattern) : AlphaEq (close p) p := close_close p

theorem AlphaEq.refl (p : Pattern) : AlphaEq p p := rfl
theorem AlphaEq.symm {p q : Pattern} (h : AlphaEq p q) : AlphaEq q p := Eq.symm h
theorem AlphaEq.trans {p q r : Pattern} (h : AlphaEq p q) (h' : AlphaEq q r) : AlphaEq p r := Eq.trans h h'

theorem AlphaEq.par {p p' q q' : Pattern} (hp : AlphaEq p p') (hq : AlphaEq q q') :
    AlphaEq (par p q) (par p' q') := by
  unfold AlphaEq close at *
  rw [closeIn_par, closeIn_par, hp, hq]

/-! ## The calculus fragment and renaming -/

mutual
/-- MeTTa-calculus syntax: variables, constructors and closed collections. It
has no MeTTa-IL binder, no code and no collection rest. -/
def calcTerm : Pattern → Bool
  | .bvar _ => false
  | .fvar _ => true
  | .apply _ args => calcList args
  | .lambda _ _ => false
  | .multiLambda _ _ _ => false
  | .subst _ _ => false
  | .collection _ elems rest => rest.isNone && calcList elems
def calcList : List Pattern → Bool
  | [] => true
  | p :: ps => calcTerm p && calcList ps
end

theorem calcList_iff (ps : List Pattern) : calcList ps = true ↔ ∀ p ∈ ps, calcTerm p = true := by
  induction ps with
  | nil => simp [calcList]
  | cons p ps ih => simp [calcList, ih]

@[elab_as_elim]
private theorem calcTerm_ind {P : Pattern → Prop}
    (hfvar : ∀ x, P (.fvar x))
    (happly : ∀ c args, (∀ q ∈ args, calcTerm q = true) → (∀ q ∈ args, P q) → P (.apply c args))
    (hcoll : ∀ ct elems, (∀ q ∈ elems, calcTerm q = true) → (∀ q ∈ elems, P q) →
      P (.collection ct elems none))
    {p : Pattern} (hp : calcTerm p = true) : P p := by
  refine pattern_ind
    (fun _ h => by simp [calcTerm] at h)
    (fun x _ => hfvar x)
    (fun c args ih h => by
      simp only [calcTerm, calcList_iff] at h
      exact happly c args h fun q mq => ih q mq (h q mq))
    (fun _ _ _ h => by simp [calcTerm] at h)
    (fun _ _ _ _ h => by simp [calcTerm] at h)
    (fun _ _ _ _ h => by simp [calcTerm] at h)
    (fun ct elems rest ih h => by
      simp only [calcTerm, Bool.and_eq_true, Option.isNone_iff_eq_none, calcList_iff] at h
      obtain ⟨rfl, h⟩ := h
      exact hcoll ct elems h fun q mq => ih q mq (h q mq))
    p hp

@[elab_as_elim]
private theorem calcTerm_guard_ind {P : Pattern → Prop}
    (hfvar : ∀ x, P (.fvar x))
    (hplain : ∀ c args, (c ≠ "MFor" ∨ args.length < 3) →
      (∀ q ∈ args, calcTerm q = true) → (∀ q ∈ args, P q) → P (.apply c args))
    (hguard : ∀ t x k rest,
      calcTerm t = true → calcTerm x = true → calcTerm k = true →
      (∀ q ∈ rest, calcTerm q = true) →
      P t → P x → P k → (∀ q ∈ rest, P q) → P (.apply "MFor" (t :: x :: k :: rest)))
    (hcoll : ∀ ct elems, (∀ q ∈ elems, calcTerm q = true) → (∀ q ∈ elems, P q) →
      P (.collection ct elems none))
    {p : Pattern} (hp : calcTerm p = true) : P p := by
  refine calcTerm_ind hfvar (fun c args hcalc ih => ?_) hcoll hp
  by_cases guard : c = "MFor"
  · subst guard
    match args with
    | [] | [_] | [_, _] => exact hplain "MFor" _ (.inr (by simp)) hcalc ih
    | t :: x :: k :: rest =>
        exact hguard t x k rest
          (hcalc t (by simp)) (hcalc x (by simp)) (hcalc k (by simp))
          (fun q mq => hcalc q (by simp [mq]))
          (ih t (by simp)) (ih x (by simp)) (ih k (by simp))
          (fun q mq => ih q (by simp [mq]))
  · exact hplain c args (.inl guard) hcalc ih

theorem guardFreeList_iff (ps : List Pattern) :
    guardFreeList ps = true ↔ ∀ p ∈ ps, guardFree p = true := by
  induction ps with
  | nil => simp [guardFreeList]
  | cons p ps ih => simp [guardFreeList, ih]

private theorem guardFreeList_map_congr {f : Pattern → Pattern} {ps : List Pattern}
    (h : ∀ q ∈ ps, guardFree (f q) = guardFree q) :
    guardFreeList (ps.map f) = guardFreeList ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      simp only [List.map_cons, guardFreeList, h p (List.mem_cons_self ..),
        ih fun q m => h q (List.mem_cons_of_mem _ m)]

/-- A guard-free process is its own closed form. -/
theorem closeIn_nil_of_guardFree (t : Pattern) (free : guardFree t = true) : closeIn [] t = t := by
  refine pattern_ind
    (fun _ _ => rfl)
    (fun _ _ => by simp [closeIn, lookupBound])
    (fun c args ih h => by
      simp only [guardFree, Bool.and_eq_true, bne_iff_ne, ne_eq, guardFreeList_iff] at h
      rw [closeIn_apply_plain [] (.inl h.1)]
      conv_rhs => rw [← List.map_id args]
      exact congrArg _ (List.map_congr_left fun q mq => ih q mq (h.2 q mq)))
    (fun _ _ ih h => by simp [closeIn, ih h])
    (fun _ _ _ ih h => by simp [closeIn, ih h])
    (fun _ _ ihb ihr h => by
      simp only [guardFree, Bool.and_eq_true] at h
      simp [closeIn, ihb h.1, ihr h.2])
    (fun _ elems _ ih h => by
      simp only [guardFree, guardFreeList_iff] at h
      simp only [closeIn, closeList_eq_map]
      rw [List.map_congr_left fun q mq => ih q mq (h q mq), List.map_id'])
    t free

/-- A guard-free pattern binds all its variables. -/
theorem frame_of_guardFree (t : Pattern) (free : guardFree t = true) : frame t = pvars t := by
  unfold frame; rw [closeIn_nil_of_guardFree t free]

/-- Rename every variable occurrence. -/
def rename (g : String → String) (p : Pattern) : Pattern := psubst (fun x => some (.fvar (g x))) p

theorem guardFree_rename (g : String → String) (p : Pattern) : guardFree (rename g p) = guardFree p := by
  unfold rename
  refine pattern_ind (fun _ => rfl) (fun _ => rfl)
    (fun c args ih => by simp only [psubst, psubstList_eq_map, guardFree]; rw [guardFreeList_map_congr ih])
    (fun _ _ ih => by simpa [psubst, guardFree] using ih)
    (fun _ _ _ ih => by simpa [psubst, guardFree] using ih)
    (fun _ _ ihb ihr => by simp [psubst, guardFree, ihb, ihr])
    (fun _ elems _ ih => by simp only [psubst, psubstList_eq_map, guardFree]; exact guardFreeList_map_congr ih)
    p

theorem pvars_rename (g : String → String) (p : Pattern) : pvars (rename g p) = (pvars p).map g := by
  unfold rename
  refine pattern_ind (fun _ => rfl) (fun _ => by simp [psubst, pvars])
    (fun _ _ ih => by
      simp only [psubst, pvars, psubstList_eq_map, pvarsList_eq_flatMap, List.flatMap_map, List.map_flatMap]
      exact List.flatMap_congr ih)
    (fun _ _ ih => by simpa [psubst, pvars] using ih)
    (fun _ _ _ ih => by simpa [psubst, pvars] using ih)
    (fun _ _ ihb ihr => by simp [psubst, pvars, ihb, ihr])
    (fun _ _ _ ih => by
      simp only [psubst, pvars, psubstList_eq_map, pvarsList_eq_flatMap, List.flatMap_map, List.map_flatMap]
      exact List.flatMap_congr ih)
    p

theorem idxOf_map_of_injOn {α β : Type} [DecidableEq α] [DecidableEq β] (g : α → β) :
    ∀ (l : List α), (∀ a ∈ l, ∀ b ∈ l, g a = g b → a = b) → ∀ {v : α}, v ∈ l →
      (l.map g).idxOf (g v) = l.idxOf v := by
  intro l
  induction l with
  | nil => intro _ v member; cases member
  | cons a l ih =>
      intro inj v member
      by_cases same : a = v
      · subst same; simp
      · have different : g a ≠ g v := fun eq => same (inj a (List.mem_cons_self ..) v member eq)
        have later : v ∈ l := (List.mem_cons.mp member).resolve_left (Ne.symm same)
        rw [List.map_cons, List.idxOf_cons, List.idxOf_cons]
        have b1 : (g a == g v) = false := by simpa using different
        have b2 : (a == v) = false := by simpa using same
        rw [b1, b2]; simp only [ite_false, Bool.false_eq_true]
        exact congrArg Nat.succ (ih (fun x hx y hy =>
          inj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)) later)

/-! ## Lookups in composite environments -/

theorem lookupBound_lt {env : List (List String)} {x : String} {found : ℕ × ℕ}
    (eq : lookupBound env x = some found) : found.1 < env.length := by
  induction env generalizing found with
  | nil => cases eq
  | cons f env ih =>
      by_cases here : x ∈ f
      · simp [lookupBound, here] at eq; subst eq; simp
      · simp only [lookupBound, here, ite_false, Option.map_eq_some_iff] at eq
        obtain ⟨inner, eq', rfl⟩ := eq
        have := ih eq'
        simp; omega

theorem lookupBound_append (front back : List (List String)) (x : String) :
    lookupBound (front ++ back) x =
      match lookupBound front x with
      | some found => some found
      | none => (lookupBound back x).map fun found => (found.1 + front.length, found.2) := by
  induction front with
  | nil => simp [lookupBound]
  | cons f front ih =>
      by_cases here : x ∈ f
      · simp [lookupBound, here]
      · simp only [List.cons_append, lookupBound, here, ite_false, ih]
        cases lookupBound front x with
        | some found => simp
        | none => cases lookupBound back x with | none => simp | some found => simp; omega

theorem lookupBound_replicate (n : ℕ) (back : List (List String)) (x : String) :
    lookupBound (List.replicate n [] ++ back) x =
      (lookupBound back x).map fun found => (found.1 + n, found.2) := by
  rw [lookupBound_append, lookupBound_of_empty (by simp)]
  simp

/-! ## Equations of instantiation -/

theorem instantiateList_eq_map (depth : ℕ) (value : ℕ → Option Pattern) (ps : List Pattern) :
    instantiateList depth value ps = ps.map (instantiateAt depth value) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [instantiateList, ih]

theorem instantiateAt_apply (depth : ℕ) (value : ℕ → Option Pattern) (c : String) (args : List Pattern) :
    instantiateAt depth value (.apply c args) =
      .apply c (if c = "MFor" then instantiateFor depth value args
        else args.map (instantiateAt depth value)) := by
  simp [instantiateAt, instantiateList_eq_map]

theorem instantiateFor_cons3 (depth : ℕ) (value : ℕ → Option Pattern) (t x k : Pattern)
    (rest : List Pattern) :
    instantiateFor depth value (t :: x :: k :: rest) =
      t :: instantiateAt depth value x :: instantiateAt (depth + 1) value k ::
        rest.map (instantiateAt depth value) := by
  simp [instantiateFor, instantiateList_eq_map]

theorem instantiateFor_short (depth : ℕ) (value : ℕ → Option Pattern) (ps : List Pattern)
    (short : ps.length < 3) : instantiateFor depth value ps = ps.map (instantiateAt depth value) := by
  match ps, short with
  | [], _ => rfl
  | [_], _ => simp [instantiateFor]
  | [_, _], _ => simp [instantiateFor]

private theorem instantiateAt_apply_plain (depth : ℕ) (value : ℕ → Option Pattern)
    {c : String} {args : List Pattern} (plain : c ≠ "MFor" ∨ args.length < 3) :
    instantiateAt depth value (.apply c args) = .apply c (args.map (instantiateAt depth value)) := by
  rw [instantiateAt_apply]
  rcases plain with ne | short
  · rw [ite_eq_right ne]
  · split
    · rw [instantiateFor_short depth value args short]
    · rfl

private theorem instantiateAt_apply_guard (depth : ℕ) (value : ℕ → Option Pattern)
    (t x k : Pattern) (rest : List Pattern) :
    instantiateAt depth value (.apply "MFor" (t :: x :: k :: rest)) =
      .apply "MFor" (t :: instantiateAt depth value x :: instantiateAt (depth + 1) value k ::
        rest.map (instantiateAt depth value)) := by
  rw [instantiateAt_apply, ite_eq_left rfl, instantiateFor_cons3]

theorem instantiateAt_code (depth : ℕ) (value : ℕ → Option Pattern) (d i : ℕ) :
    instantiateAt depth value (boundCode d i) =
      if d = depth then (value i).getD (boundCode d i) else boundCode d i := by
  simp [instantiateAt, boundCode]

/-! ## Opening a closed guard and closing it again -/

/-- The names given to a frame's variables: the variable at first position `i`
gets the `i`-th name. -/
def nameOf (names frameVars : List String) (v : String) : String :=
  names.getD (frameVars.idxOf v) v

theorem nameOf_injOn {names frameVars : List String} (nodup : names.Nodup)
    (long : frameVars.length ≤ names.length) :
    ∀ a ∈ frameVars, ∀ b ∈ frameVars, nameOf names frameVars a = nameOf names frameVars b → a = b := by
  intro a ha b hb eq
  have ia := List.idxOf_lt_length_of_mem ha
  have ib := List.idxOf_lt_length_of_mem hb
  simp only [nameOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : frameVars.idxOf a < names.length),
    List.getElem?_eq_getElem (by omega : frameVars.idxOf b < names.length), Option.getD_some] at eq
  have := (List.Nodup.getElem_inj_iff nodup).mp eq
  exact (List.idxOf_inj ha).mp this

theorem nameOf_mem {names frameVars : List String} (long : frameVars.length ≤ names.length)
    {v : String} (member : v ∈ frameVars) : nameOf names frameVars v ∈ names := by
  have := List.idxOf_lt_length_of_mem member
  simp only [nameOf, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega : frameVars.idxOf v < names.length), Option.getD_some]
  exact List.getElem_mem _

theorem names_getElem?_nameOf {names l : List String} (long : l.length ≤ names.length)
    {v : String} (member : v ∈ l) : names[l.idxOf v]? = some (nameOf names l v) := by
  have := List.idxOf_lt_length_of_mem member
  simp [nameOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : l.idxOf v < names.length)]

theorem lookupBound_single_mem {l : List String} {v : String} (member : v ∈ l) :
    lookupBound [l] v = some (0, l.idxOf v) := by
  simp [lookupBound, member]

theorem lookupBound_single_not_mem {l : List String} {v : String} (outside : v ∉ l) :
    lookupBound [l] v = none := by
  simp [lookupBound, outside]

theorem mem_pvars_apply_of {c : String} {args : List Pattern} {q : Pattern} (member : q ∈ args)
    {x : String} (occurs : x ∈ pvars q) : x ∈ pvars (.apply c args) :=
  mem_pvars_apply_of' member occurs

theorem mem_pvars_collection_of {ct : CollType} {elems : List Pattern} {rest : Option String}
    {q : Pattern} (member : q ∈ elems) {x : String} (occurs : x ∈ pvars q) :
    x ∈ pvars (.collection ct elems rest) := by
  simp only [pvars, pvarsList_eq_flatMap]; exact List.mem_flatMap.mpr ⟨q, member, occurs⟩

/-- Opening a closed guard-free pattern renames its variables to the given names. -/
theorem open_closed_pattern (names l : List String) (long : l.length ≤ names.length) (t : Pattern)
    (inCalc : calcTerm t = true) (free : guardFree t = true) (inside : ∀ x ∈ pvars t, x ∈ l) :
    instantiateAt 0 (fun i => names[i]?.map Pattern.fvar) (closeIn [l] t) = rename (nameOf names l) t := by
  unfold rename
  refine calcTerm_ind
    (fun x _ inside => by
      have member := inside x (by simp [pvars])
      simp [closeIn, lookupBound_single_mem member, instantiateAt_code, psubst,
        names_getElem?_nameOf long member])
    (fun c args _ ih free inside => by
      simp only [guardFree, Bool.and_eq_true, bne_iff_ne, ne_eq, guardFreeList_iff] at free
      rw [closeIn_apply_plain [l] (.inl free.1), instantiateAt_apply_plain 0 _ (.inl free.1)]
      simp only [psubst, psubstList_eq_map, List.map_map]
      exact congrArg _ (List.map_congr_left fun q mq =>
        ih q mq (free.2 q mq) fun x occurs => inside x (mem_pvars_apply_of mq occurs)))
    (fun ct elems _ ih free inside => by
      simp only [guardFree, guardFreeList_iff] at free
      simp only [closeIn, closeList_eq_map, instantiateAt, instantiateList_eq_map, psubst,
        psubstList_eq_map, List.map_map]
      exact congrArg (fun l => Pattern.collection ct l none) (List.map_congr_left fun q mq =>
        ih q mq (free q mq) fun x occurs => inside x (mem_pvars_collection_of mq occurs)))
    inCalc free inside

/-- Closing an opened body in the opened names gives the closed body back. -/
theorem reclose_open (names l : List String) (nodup : names.Nodup) (long : l.length ≤ names.length)
    (A : Pattern) (inCalc : calcTerm A = true) :
    ∀ inner : List (List String), (∀ x ∈ pvars (closeIn (inner ++ [l]) A), x ∉ names) →
      closeIn (List.replicate inner.length [] ++ [l.map (nameOf names l)])
        (instantiateAt inner.length (fun i => names[i]?.map Pattern.fvar) (closeIn (inner ++ [l]) A)) =
      closeIn (inner ++ [l]) A := by
  refine calcTerm_guard_ind
    (fun x inner fresh => by
      cases eqInner : lookupBound inner x with
      | some found =>
          have small := lookupBound_lt eqInner
          have whole : lookupBound (inner ++ [l]) x = some found := by rw [lookupBound_append, eqInner]
          simp only [closeIn, whole, instantiateAt_code, ite_eq_right (Nat.ne_of_lt small)]
          simp [closeIn, boundCode]
      | none =>
          by_cases member : x ∈ l
          · have whole : lookupBound (inner ++ [l]) x = some (inner.length, l.idxOf x) := by
              rw [lookupBound_append, eqInner, lookupBound_single_mem member]; simp
            have reclosed : lookupBound (List.replicate inner.length [] ++ [l.map (nameOf names l)])
                (nameOf names l x) = some (inner.length, l.idxOf x) := by
              rw [lookupBound_replicate, lookupBound_single_mem (List.mem_map_of_mem member),
                idxOf_map_of_injOn _ l (nameOf_injOn nodup long) member]; simp
            simp [closeIn, whole, instantiateAt_code, names_getElem?_nameOf long member, reclosed]
          · have whole : lookupBound (inner ++ [l]) x = none := by
              rw [lookupBound_append, eqInner, lookupBound_single_not_mem member]; simp
            have notName : x ∉ names := fresh x (by simp [closeIn, whole, pvars])
            have notMapped : x ∉ l.map (nameOf names l) := fun mapped =>
              let ⟨v, vin, eq⟩ := List.mem_map.mp mapped; notName (eq ▸ nameOf_mem long vin)
            have reclosed : lookupBound (List.replicate inner.length [] ++ [l.map (nameOf names l)]) x =
                none := by rw [lookupBound_replicate, lookupBound_single_not_mem notMapped]; simp
            simp [closeIn, whole, instantiateAt, reclosed])
    (fun c args plain _ ih inner fresh => by
      rw [closeIn_apply_plain (inner ++ [l]) plain] at fresh ⊢
      rw [instantiateAt_apply_plain _ _ (plain_map _ plain),
        closeIn_apply_plain _ (plain_map _ (plain_map _ plain)), List.map_map, List.map_map]
      exact congrArg _ (List.map_congr_left fun q mq =>
        ih q mq inner fun y occurs => fresh y (mem_pvars_apply_of (List.mem_map_of_mem mq) occurs)))
    (fun t x k rest _ _ _ _ _ ihx ihk ihrest inner fresh => by
      rw [closeIn_apply_guard (inner ++ [l])] at fresh ⊢
      rw [instantiateAt_apply_guard, closeIn_apply_guard, frame_closed_pattern,
        List.map_map, List.map_map]
      congr 1
      refine List.cons_eq_cons.mpr ⟨closeIn_closeIn t [[]] [frame t] (by simp),
        List.cons_eq_cons.mpr ⟨ihx inner fun y occurs => fresh y (mem_pvars_apply_of (by simp) occurs),
          List.cons_eq_cons.mpr ⟨by
            simpa [List.replicate_succ] using ihk (frame t :: inner) fun y occurs =>
              fresh y (mem_pvars_apply_of (q := closeIn (frame t :: (inner ++ [l])) k) (by simp)
                (by simpa using occurs)),
            List.map_congr_left fun q mq => ihrest q mq inner fun y occurs =>
              fresh y (mem_pvars_apply_of (q := closeIn (inner ++ [l]) q)
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_map_of_mem mq)))) occurs)⟩⟩⟩)
    (fun ct elems _ ih inner fresh => by
      simp only [closeIn, closeList_eq_map] at fresh
      simp only [closeIn, closeList_eq_map, instantiateAt, instantiateList_eq_map, List.map_map]
      exact congrArg (fun l => Pattern.collection ct l none) (List.map_congr_left fun q mq =>
        ih q mq inner fun y occurs => fresh y (mem_pvars_collection_of (List.mem_map_of_mem mq) occurs)))
    inCalc

/-! ## Fresh names -/

theorem length_le_maxLength {names : List String} {name : String} (member : name ∈ names) :
    name.length ≤ maxLength names := by
  induction names with
  | nil => cases member
  | cons head names ih =>
      rcases List.mem_cons.mp member with rfl | later
      · simp [maxLength]
      · have := ih later; simp only [maxLength]; omega

theorem freshName_length (avoid : List String) (slot : ℕ) :
    (freshName avoid slot).length = maxLength avoid + slot + 1 := by
  simp [freshName, String.length_ofList]

theorem freshName_not_mem (avoid : List String) (slot : ℕ) : freshName avoid slot ∉ avoid := by
  intro member
  have := length_le_maxLength member
  rw [freshName_length] at this
  omega

theorem freshName_injective (avoid : List String) : Function.Injective (freshName avoid) := by
  intro a b same
  have := congrArg String.length same
  simp only [freshName_length] at this
  omega

theorem mem_freshNames {avoid : List String} {start count : ℕ} {name : String} :
    name ∈ freshNames avoid start count ↔ ∃ slot, start ≤ slot ∧ slot < start + count ∧
      name = freshName avoid slot := by
  simp only [freshNames, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, small, rfl⟩; exact ⟨start + i, by omega, by omega, rfl⟩
  · rintro ⟨slot, low, high, rfl⟩; exact ⟨slot - start, by omega, by congr 1; omega⟩

theorem freshNames_length (avoid : List String) (start count : ℕ) :
    (freshNames avoid start count).length = count := by simp [freshNames]

theorem freshNames_nodup (avoid : List String) (start count : ℕ) :
    (freshNames avoid start count).Nodup := by
  unfold freshNames
  refine List.Nodup.map (fun a b same => ?_) List.nodup_range
  have := freshName_injective avoid same
  omega

theorem freshNames_fresh {avoid : List String} {start count : ℕ} {name : String}
    (member : name ∈ freshNames avoid start count) : name ∉ avoid := by
  obtain ⟨slot, _, _, rfl⟩ := mem_freshNames.mp member
  exact freshName_not_mem avoid slot

theorem freshNames_disjoint {avoid : List String} {first second : ℕ} {name : String}
    (left : name ∈ freshNames avoid 0 first) (right : name ∈ freshNames avoid first second) : False := by
  obtain ⟨a, _, ha, rfl⟩ := mem_freshNames.mp left
  obtain ⟨b, hb, _, same⟩ := mem_freshNames.mp right
  have := freshName_injective avoid same
  omega

/-! ## Binders -/

mutual
/-- The variables bound by inner guards. Patterns are data: a guard inside a
pattern binds nothing of its own. -/
def binders : Pattern → List String
  | .bvar _ => []
  | .fvar _ => []
  | .apply c args => if c = "MFor" then bindersFor args else bindersList args
  | .lambda _ body => binders body
  | .multiLambda _ _ body => binders body
  | .subst body repl => binders body ++ binders repl
  | .collection _ elems _ => bindersList elems
def bindersList : List Pattern → List String
  | [] => []
  | p :: ps => binders p ++ bindersList ps
def bindersFor : List Pattern → List String
  | [] => []
  | [p] => binders p
  | [p, q] => binders p ++ binders q
  | t :: x :: k :: rest => pvars t ++ binders x ++ binders k ++ bindersList rest
end

theorem bindersList_eq_flatMap (ps : List Pattern) : bindersList ps = ps.flatMap binders := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [bindersList, ih]

theorem binders_apply (c : String) (args : List Pattern) :
    binders (.apply c args) = if c = "MFor" then bindersFor args else args.flatMap binders := by
  simp [binders, bindersList_eq_flatMap]

theorem bindersFor_cons3 (t x k : Pattern) (rest : List Pattern) :
    bindersFor (t :: x :: k :: rest) = pvars t ++ binders x ++ binders k ++ rest.flatMap binders := by
  simp [bindersFor, bindersList_eq_flatMap]

theorem bindersFor_short (ps : List Pattern) (short : ps.length < 3) :
    bindersFor ps = ps.flatMap binders := by
  match ps, short with
  | [], _ => rfl
  | [_], _ => simp [bindersFor]
  | [_, _], _ => simp [bindersFor]

private theorem binders_apply_plain {c : String} {args : List Pattern}
    (plain : c ≠ "MFor" ∨ args.length < 3) :
    binders (.apply c args) = args.flatMap binders := by
  rw [binders_apply]
  rcases plain with ne | short
  · rw [ite_eq_right ne]
  · split
    · exact bindersFor_short args short
    · rfl

private theorem binders_apply_guard (t x k : Pattern) (rest : List Pattern) :
    binders (.apply "MFor" (t :: x :: k :: rest)) =
      pvars t ++ binders x ++ binders k ++ rest.flatMap binders := by
  rw [binders_apply, ite_eq_left rfl, bindersFor_cons3]

/-- A closed process binds no names. -/
theorem binders_closeIn (p : Pattern) : ∀ env : List (List String), binders (closeIn env p) = [] := by
  refine pattern_guard_ind
    (fun _ _ => rfl)
    (fun x env => by cases eq : lookupBound env x <;> simp [closeIn, eq, binders, boundCode])
    (fun c args plain ih env => by
      rw [closeIn_apply_plain env plain, binders_apply_plain (plain_map _ plain), List.flatMap_map,
        List.flatMap_eq_nil_iff]
      exact fun q mq => ih q mq env)
    (fun t x k rest _ ihx ihk ihrest env => by
      rw [closeIn_apply_guard env, binders_apply_guard, pvars_closed_pattern, ihx env,
        ihk (frame t :: env), List.flatMap_map, List.nil_append, List.nil_append, List.nil_append,
        List.flatMap_eq_nil_iff]
      exact fun q mq => ihrest q mq env)
    (fun _ _ ih env => by simp [closeIn, binders, ih env])
    (fun _ _ _ ih env => by simp [closeIn, binders, ih env])
    (fun _ _ ihb ihr env => by simp [closeIn, binders, ihb env, ihr env])
    (fun _ _ _ ih env => by
      simp only [closeIn, binders, closeList_eq_map, bindersList_eq_flatMap, List.flatMap_map,
        List.flatMap_eq_nil_iff]
      exact fun q mq => ih q mq env)
    p

/-- Opening with names adds no binder. -/
theorem binders_instantiateAt (value : ℕ → Option Pattern)
    (noBinders : ∀ i v, value i = some v → binders v = []) (p : Pattern) :
    ∀ depth, binders (instantiateAt depth value p) = binders p := by
  refine pattern_guard_ind
    (fun n depth => by
      simp only [instantiateAt]; split
      · cases eq : value (Nat.unpair n).2 with
        | none => simp [binders]
        | some v => simp [noBinders _ v eq, binders]
      · rfl)
    (fun _ _ => rfl)
    (fun c args plain ih depth => by
      rw [instantiateAt_apply_plain depth value plain, binders_apply_plain (plain_map _ plain),
        binders_apply_plain plain, List.flatMap_map]
      exact List.flatMap_congr fun q mq => ih q mq depth)
    (fun t x k rest _ ihx ihk ihrest depth => by
      rw [instantiateAt_apply_guard, binders_apply_guard, binders_apply_guard, ihx depth,
        ihk (depth + 1), List.flatMap_map]
      exact congrArg _ (List.flatMap_congr fun q mq => ihrest q mq depth))
    (fun _ _ ih depth => by simp [instantiateAt, binders, ih depth])
    (fun _ _ _ ih depth => by simp [instantiateAt, binders, ih depth])
    (fun _ _ ihb ihr depth => by simp [instantiateAt, binders, ihb depth, ihr depth])
    (fun _ _ _ ih depth => by
      simp only [instantiateAt, binders, instantiateList_eq_map, bindersList_eq_flatMap, List.flatMap_map]
      exact List.flatMap_congr fun q mq => ih q mq depth)
    p

/-- The variables of an opened process: its own, and the names it was opened with. -/
theorem pvars_instantiateAt (value : ℕ → Option Pattern) (p : Pattern) :
    ∀ depth, ∀ x ∈ pvars (instantiateAt depth value p),
      x ∈ pvars p ∨ ∃ i v, value i = some v ∧ x ∈ pvars v := by
  refine pattern_guard_ind
    (fun n depth x occurs => by
      simp only [instantiateAt] at occurs; split at occurs
      · cases eq : value (Nat.unpair n).2 with
        | none => rw [eq] at occurs; simp [pvars] at occurs
        | some v => rw [eq] at occurs; exact .inr ⟨_, v, eq, occurs⟩
      · simp [pvars] at occurs)
    (fun _ _ _ occurs => .inl occurs)
    (fun c args plain ih depth x occurs => by
      rw [instantiateAt_apply_plain depth value plain, pvars_apply, pvarsList_eq_flatMap,
        List.flatMap_map] at occurs
      obtain ⟨q, mq, hx⟩ := List.mem_flatMap.mp occurs
      exact (ih q mq depth x hx).imp_left (mem_pvars_apply_of mq))
    (fun t y k rest _ ihy ihk ihrest depth x occurs => by
      rw [instantiateAt_apply_guard, pvars_apply, pvarsList_eq_flatMap] at occurs
      obtain ⟨r, mr, hx⟩ := List.mem_flatMap.mp occurs
      simp only [List.mem_cons, List.mem_map] at mr
      rcases mr with rfl | rfl | rfl | ⟨q, mq, rfl⟩
      · exact .inl (mem_pvars_apply_of (by simp) hx)
      · exact (ihy depth x hx).imp_left (mem_pvars_apply_of (by simp))
      · exact (ihk (depth + 1) x hx).imp_left (mem_pvars_apply_of (by simp))
      · exact (ihrest q mq depth x hx).imp_left (mem_pvars_apply_of (by simp [mq])))
    (fun _ _ ih depth x occurs => by simpa [pvars] using ih depth x (by simpa [instantiateAt, pvars] using occurs))
    (fun _ _ _ ih depth x occurs => by simpa [pvars] using ih depth x (by simpa [instantiateAt, pvars] using occurs))
    (fun _ _ ihb ihr depth x occurs => by
      simp only [instantiateAt, pvars, List.mem_append] at occurs
      rcases occurs with h | h
      · exact (ihb depth x h).imp_left fun hx => by simp [pvars, hx]
      · exact (ihr depth x h).imp_left fun hx => by simp [pvars, hx])
    (fun _ _ _ ih depth x occurs => by
      simp only [instantiateAt, pvars, instantiateList_eq_map, pvarsList_eq_flatMap, List.flatMap_map] at occurs
      obtain ⟨q, mq, hx⟩ := List.mem_flatMap.mp occurs
      exact (ih q mq depth x hx).imp_left (mem_pvars_collection_of mq))
    p

theorem pvars_openWith {names : List String} {p : Pattern} {x : String}
    (occurs : x ∈ pvars (openWith names p)) : x ∈ pvars p ∨ x ∈ names := by
  rcases pvars_instantiateAt _ p 0 x occurs with own | ⟨i, v, eq, inV⟩
  · exact .inl own
  · cases found : names[i]? with
    | none => simp [found] at eq
    | some name =>
        simp only [found, Option.map_some, Option.some.injEq] at eq
        subst eq; simp only [pvars, List.mem_singleton] at inV; subst inV
        exact .inr (List.mem_of_getElem? found)

theorem binders_openWith (names : List String) (p : Pattern) : binders (openWith names p) = binders p :=
  binders_instantiateAt _ (fun i v eq => by
    cases found : names[i]? with
    | none => simp [found] at eq
    | some name => simp only [found, Option.map_some, Option.some.injEq] at eq; subst eq; rfl) p 0

/-! ## Facts about closed guards -/

theorem codeCountList_eq_sum (ps : List Pattern) : codeCountList ps = (ps.map codeCount).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [codeCountList, ih]

/-- A closed guard-free pattern has one code per variable occurrence. -/
theorem codeCount_closeIn (env : List (List String)) (t : Pattern) (inCalc : calcTerm t = true)
    (free : guardFree t = true) (bound : ∀ x ∈ pvars t, ∃ found, lookupBound env x = some found) :
    codeCount (closeIn env t) = (pvars t).length := by
  refine calcTerm_ind
    (fun x _ bound => by
      obtain ⟨found, eq⟩ := bound x (by simp [pvars])
      simp [closeIn, eq, boundCode, codeCount, pvars])
    (fun c args _ ih free bound => by
      simp only [guardFree, Bool.and_eq_true, bne_iff_ne, ne_eq, guardFreeList_iff] at free
      rw [closeIn_apply_plain env (.inl free.1)]
      simp only [codeCount, codeCountList_eq_sum, pvars, pvarsList_eq_flatMap, List.length_flatMap,
        List.map_map]
      exact congrArg List.sum (List.map_congr_left fun q mq =>
        ih q mq (free.2 q mq) fun x occurs => bound x (mem_pvars_apply_of mq occurs)))
    (fun ct elems _ ih free bound => by
      simp only [guardFree, guardFreeList_iff] at free
      simp only [closeIn, codeCount, closeList_eq_map, codeCountList_eq_sum, pvars,
        pvarsList_eq_flatMap, List.length_flatMap, List.map_map]
      exact congrArg List.sum (List.map_congr_left fun q mq =>
        ih q mq (free q mq) fun x occurs => bound x (mem_pvars_collection_of mq occurs)))
    inCalc free bound

theorem guardFree_closeIn (t : Pattern) : ∀ env : List (List String),
    guardFree (closeIn env t) = guardFree t := by
  refine pattern_ind (fun _ _ => rfl)
    (fun x env => by cases eq : lookupBound env x <;> simp [closeIn, eq, guardFree, boundCode])
    (fun c args ih env => by
      rw [closeIn_apply]
      by_cases guard : c = "MFor"
      · subst guard; simp [guardFree]
      · simp only [guard, ite_false, guardFree]
        rw [guardFreeList_map_congr fun q mq => ih q mq env])
    (fun _ _ ih env => by simp [closeIn, guardFree, ih env])
    (fun _ _ _ ih env => by simp [closeIn, guardFree, ih env])
    (fun _ _ ihb ihr env => by simp [closeIn, guardFree, ihb env, ihr env])
    (fun _ _ _ ih env => by
      simp only [closeIn, guardFree, closeList_eq_map]
      exact guardFreeList_map_congr fun q mq => ih q mq env)
    t

theorem asGuard_pFor (t x k : Pattern) : asGuard (pFor t x k) = some (t, x, k) := rfl

theorem asGuard_eq_some {p : Pattern} {r : Pattern × Pattern × Pattern} :
    asGuard p = some r → p = pFor r.1 r.2.1 r.2.2 := by
  intro found; unfold asGuard at found; split at found <;> cases found; rfl

/-- Only a guard closes to a guard. -/
theorem asGuard_closeIn {env : List (List String)} {p : Pattern} {r : Pattern × Pattern × Pattern}
    (found : asGuard (closeIn env p) = some r) :
    ∃ t x k, p = pFor t x k ∧ r = (closeIn [frame t] t, closeIn env x, closeIn (frame t :: env) k) := by
  have shape := asGuard_eq_some found
  cases p with
  | fvar y => cases eq : lookupBound env y <;> simp [closeIn, eq, boundCode, pFor] at shape
  | apply c args =>
      rw [closeIn_apply] at shape
      simp only [pFor, Pattern.apply.injEq] at shape
      obtain ⟨rfl, list⟩ := shape
      simp only [ite_true] at list
      rcases closeFor_cases env args with ⟨short, eq⟩ | ⟨t, x, k, rest, rfl, eq⟩
      · rw [eq] at list; have := congrArg List.length list; simp at this; omega
      · rw [eq] at list
        simp only [List.cons.injEq, List.map_eq_nil_iff] at list
        obtain ⟨h1, h2, h3, rfl⟩ := list
        obtain ⟨a, b, c⟩ := r
        simp only at h1 h2 h3; subst h1 h2 h3
        exact ⟨t, x, k, rfl, rfl⟩
  | _ => simp [closeIn, pFor] at shape

/-! ## The relational semantics -/

/-- `bs` is a principal unifier of `t` and `u`: one pass makes them equal, and
every unifier absorbs it. -/
structure Principal (t u : Pattern) (bs : Bindings) : Prop where
  solves : psubst bs.lookup t = psubst bs.lookup u
  general : ∀ τ : PSubst, psubst τ t = psubst τ u → ∀ p, psubst τ (psubst bs.lookup p) = psubst τ p
  keys : ∀ entry ∈ bs, entry.1 ∈ pvars t ++ pvars u

theorem unify_principal {t u : Pattern} {bs : Bindings} (found : unify t u = some bs) :
    Principal t u bs :=
  ⟨unify_sound found, unify_most_general found, unify_keys found⟩

/-- The variable convention for one COMM redex: the two patterns share no
variable, neither input mentions the other's pattern variables, and no inner
guard of a continuation rebinds its own input's pattern variables. -/
structure Apart (t A u B : Pattern) : Prop where
  patterns : ∀ v ∈ pvars t, v ∉ pvars u
  leftOutside : ∀ v ∈ pvars t, v ∉ pvars B
  rightOutside : ∀ v ∈ pvars u, v ∉ pvars A
  leftKept : ∀ v ∈ pvars t, v ∉ binders A
  rightKept : ∀ v ∈ pvars u, v ∉ binders B

/-- Which COMM instances a relation admits: pattern, continuation, pattern,
continuation, unifier. -/
abbrev Admission := Pattern → Pattern → Pattern → Pattern → Bindings → Prop

/-- The manuscript's COMM, PAR, EQUIV and REFL, with alpha-equivalence as the
equivalence, the principal unifier, and the admission on COMM. -/
inductive Step (admit : Admission) : Pattern → Pattern → Prop where
  | comm (t u x A B : Pattern) (bs : Bindings) (principal : Principal t u bs)
      (admitted : admit t A u B bs) :
      Step admit (par (pFor t x A) (pFor u x B)) (par (applyDot bs A) (applyDot bs B))
  | parallel {source target : Pattern} (surrounding : Pattern) :
      Step admit source target → Step admit (par source surrounding) (par target surrounding)
  | congruence {source source' target' target : Pattern} :
      AlphaEq source source' → Step admit source' target' → AlphaEq target' target →
      Step admit source target
  | reflect (x : Pattern) {source target : Pattern} :
      Step admit source target → Step admit (pReflect x source) (pFor (tProc target) x pZero)

/-- COMM under the variable convention. -/
def conventional : Admission := fun t A u B _ => Apart t A u B

/-- COMM under the variable convention, with guard-free calculus patterns and
calculus continuations, whose read pattern variables the unifier grounds. -/
def closing : Admission := fun t A u B bs =>
  Apart t A u B ∧ guardFree t = true ∧ guardFree u = true ∧ calcTerm t = true ∧ calcTerm u = true ∧
    calcTerm A = true ∧ calcTerm B = true ∧
    ∀ v ∈ pvars t ++ pvars u, v ∈ pvars A ++ pvars B → ∃ g, bs.lookup v = some g ∧ pvars g = []

theorem Step.mono {admit admit' : Admission} (weaker : ∀ t A u B bs, admit t A u B bs → admit' t A u B bs)
    {p q : Pattern} (step : Step admit p q) : Step admit' p q := by
  induction step with
  | comm t u x A B bs principal admitted => exact .comm t u x A B bs principal (weaker _ _ _ _ _ admitted)
  | parallel surrounding _ ih => exact .parallel surrounding ih
  | congruence before _ after ih => exact .congruence before ih after
  | reflect x _ ih => exact .reflect x ih

theorem closing_conventional (t A u B : Pattern) (bs : Bindings) (h : closing t A u B bs) :
    conventional t A u B bs := h.1

/-- The binding list names every pattern variable, so that the dot quotes each
one: a bound variable reads the quotation of its value, an unbound one the
quotation of itself. -/
def Complete (t u : Pattern) (bs : Bindings) : Prop :=
  ∀ v ∈ pvars t ++ pvars u, (bs.lookup v).isSome

/-- **The uniform dot.** COMM under the variable convention with a principal
binding list that names every pattern variable. Its reduct does not depend on
how a most general unifier is oriented, up to renaming residual names. -/
def uniform : Admission := fun t A u B bs => Apart t A u B ∧ Complete t u bs

/-- The uniform dot on guard-free calculus patterns and calculus continuations. -/
def uniformCalc : Admission := fun t A u B bs =>
  uniform t A u B bs ∧ guardFree t = true ∧ guardFree u = true ∧ calcTerm t = true ∧
    calcTerm u = true ∧ calcTerm A = true ∧ calcTerm B = true

theorem uniform_conventional (t A u B : Pattern) (bs : Bindings) (h : uniform t A u B bs) :
    conventional t A u B bs := h.1

theorem uniformCalc_uniform (t A u B : Pattern) (bs : Bindings) (h : uniformCalc t A u B bs) :
    uniform t A u B bs := h.1

/-! ## Completed binding lists -/

theorem lookup_append (front back : Bindings) (x : String) :
    Bindings.lookup (front ++ back) x =
      match front.lookup x with
      | some value => some value
      | none => back.lookup x := by
  unfold Bindings.lookup
  rw [List.find?_append]
  cases front.find? (fun entry => entry.1 == x) <;> rfl

theorem lookup_identityEntries (ws : List String) (x : String) :
    Bindings.lookup (ws.map fun v => (v, Pattern.fvar v)) x = if x ∈ ws then some (.fvar x) else none := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
      by_cases same : w = x
      · subst same; simp [Bindings.lookup]
      · have : (w == x) = false := by simpa using same
        simp only [List.map_cons, List.mem_cons]
        unfold Bindings.lookup at ih ⊢
        simp only [List.find?_cons, this, ih, Ne.symm same, false_or]

theorem lookup_completeBindings (vs : List String) (bs : Bindings) (x : String) :
    (completeBindings vs bs).lookup x =
      match bs.lookup x with
      | some value => some value
      | none => if x ∈ vs then some (.fvar x) else none := by
  unfold completeBindings
  rw [lookup_append]
  cases found : bs.lookup x with
  | some value => rfl
  | none =>
      simp only
      rw [lookup_identityEntries]
      simp [List.mem_filter, found]

/-- Completing a list changes no instance: each new entry binds a variable to itself. -/
theorem getD_lookup_completeBindings (vs : List String) (bs : Bindings) (x : String) :
    ((completeBindings vs bs).lookup x).getD (.fvar x) = (bs.lookup x).getD (.fvar x) := by
  rw [lookup_completeBindings]
  cases h : bs.lookup x with
  | some value => rfl
  | none => by_cases member : x ∈ vs <;> simp [member]

theorem psubst_completeBindings (vs : List String) (bs : Bindings) (p : Pattern) :
    psubst (completeBindings vs bs).lookup p = psubst bs.lookup p :=
  psubst_getD_congr (getD_lookup_completeBindings vs bs) p

/-- A completed principal list is principal. -/
theorem principal_completeBindings {t u : Pattern} {bs : Bindings} (principal : Principal t u bs) :
    Principal t u (completeBindings (pvars t ++ pvars u) bs) := by
  refine ⟨by rw [psubst_completeBindings, psubst_completeBindings]; exact principal.solves, ?_, ?_⟩
  · intro τ solves p
    rw [psubst_completeBindings]
    exact principal.general τ solves p
  · intro entry member
    unfold completeBindings at member
    rcases List.mem_append.mp member with old | new
    · exact principal.keys entry old
    · obtain ⟨v, inside, rfl⟩ := List.mem_map.mp new
      exact (List.mem_filter.mp inside).1

theorem complete_completeBindings (t u : Pattern) (bs : Bindings) :
    Complete t u (completeBindings (pvars t ++ pvars u) bs) := by
  intro v member
  rw [lookup_completeBindings]
  cases bs.lookup v with
  | some value => rfl
  | none => simp [member]

/-! ## Soundness of the corrected step -/

theorem pvars_par (p q : Pattern) : pvars (par p q) = pvars p ++ pvars q := by
  simp [par, pPar, pvars, pvars.pvarsList]

theorem pvars_pFor (t x k : Pattern) : pvars (pFor t x k) = pvars t ++ pvars x ++ pvars k := by
  simp [pFor, pvars, pvars.pvarsList]

theorem pvars_pReflect (x p : Pattern) : pvars (pReflect x p) = pvars x ++ pvars p := by
  simp [pReflect, pvars, pvars.pvarsList]

/-- The names an input is opened with, read as a renaming of its pattern. -/
theorem opened_pattern (avoid : List String) (start : ℕ) (t : Pattern) (inCalc : calcTerm t = true)
    (free : guardFree t = true) :
    openPattern (freshNames avoid start (codeCount (closeIn [frame t] t))) (closeIn [frame t] t) =
      rename (nameOf (freshNames avoid start (codeCount (closeIn [frame t] t))) (frame t)) t ∧
    (frame t).length ≤ (freshNames avoid start (codeCount (closeIn [frame t] t))).length := by
  have long : (frame t).length ≤ (freshNames avoid start (codeCount (closeIn [frame t] t))).length := by
    rw [freshNames_length, codeCount_closeIn [frame t] t inCalc free fun x occurs =>
      lookupBound_isSome_of_mem (List.mem_singleton_self _) (by rw [frame_of_guardFree t free]; exact occurs),
      frame_of_guardFree t free]
  exact ⟨open_closed_pattern _ (frame t) long t inCalc free fun x occurs => by
    rw [frame_of_guardFree t free]; exact occurs, long⟩

private theorem frame_opened_pattern {L : List String} {t : Pattern}
    (free : guardFree t = true)
    (openT : openPattern L (closeIn [frame t] t) = rename (nameOf L (frame t)) t) :
    frame (openPattern L (closeIn [frame t] t)) = (frame t).map (nameOf L (frame t)) := by
  rw [openT, frame_of_guardFree _ (by rw [guardFree_rename]; exact free), pvars_rename,
    ← frame_of_guardFree t free]

/-- The executable COMM is the manuscript's COMM on the two inputs opened apart,
whenever the names to avoid contain the free names of the two continuations.
The channel is outside both scopes and needs no fresh names. -/
theorem commClosed_sound_bodies (avoid : List String) (t x A u y B : Pattern)
    (calcT : calcTerm t = true) (calcU : calcTerm u = true) (calcA : calcTerm A = true)
    (calcB : calcTerm B = true)
    (fresh : ∀ z, z ∈ pvars (closeIn [frame t] A) ∨ z ∈ pvars (closeIn [frame u] B) → z ∈ avoid)
    {Q : Pattern} (produced : Q ∈ commClosed avoid (close (pFor t x A)) (close (pFor u y B))) :
    Step uniform (par (pFor t x A) (pFor u y B)) Q := by
  have closeT : close (pFor t x A) = pFor (closeIn [frame t] t) (close x) (closeIn [frame t] A) :=
    closeIn_pFor [] t x A
  have closeU : close (pFor u y B) = pFor (closeIn [frame u] u) (close y) (closeIn [frame u] B) :=
    closeIn_pFor [] u y B
  rw [closeT, closeU] at produced
  simp only [commClosed, asGuard_pFor] at produced
  split at produced
  · rename_i condition
    obtain ⟨sameChannel, freeT, freeU⟩ := condition
    rw [guardFree_closeIn] at freeT freeU
    split at produced
    rotate_left
    · cases produced
    rename_i _ bs found
    · simp only [List.mem_singleton] at produced
      subst produced
      let L := freshNames avoid 0 (codeCount (closeIn [frame t] t))
      let R := freshNames avoid (codeCount (closeIn [frame t] t)) (codeCount (closeIn [frame u] u))
      obtain ⟨openT, longT⟩ := opened_pattern avoid 0 t calcT freeT
      obtain ⟨openU, longU⟩ := opened_pattern avoid (codeCount (closeIn [frame t] t)) u calcU freeU
      have freshAvoid : ∀ z, z ∈ pvars (closeIn [frame t] A) ∨ z ∈ pvars (closeIn [frame u] B) →
          z ∉ L ∧ z ∉ R :=
        fun z occurs => ⟨fun inL => freshNames_fresh inL (fresh z occurs),
          fun inR => freshNames_fresh inR (fresh z occurs)⟩
      have tVars : ∀ v ∈ pvars (openPattern L (closeIn [frame t] t)), v ∈ L := fun v occurs => by
        rw [openT, pvars_rename] at occurs
        obtain ⟨w, inside, rfl⟩ := List.mem_map.mp occurs
        exact nameOf_mem longT (by rw [frame_of_guardFree t freeT]; exact inside)
      have uVars : ∀ v ∈ pvars (openPattern R (closeIn [frame u] u)), v ∈ R := fun v occurs => by
        rw [openU, pvars_rename] at occurs
        obtain ⟨w, inside, rfl⟩ := List.mem_map.mp occurs
        exact nameOf_mem longU (by rw [frame_of_guardFree u freeU]; exact inside)
      refine Step.congruence (source' := par
          (pFor (openPattern L (closeIn [frame t] t)) (close x) (openWith L (closeIn [frame t] A)))
          (pFor (openPattern R (closeIn [frame u] u)) (close x) (openWith R (closeIn [frame u] B))))
        ?_ (Step.comm _ _ _ _ _ _ (principal_completeBindings (unify_principal found))
          ⟨?_, complete_completeBindings _ _ _⟩) (AlphaEq.refl _)
      · unfold AlphaEq close
        rw [closeIn_par, closeIn_par, closeIn_pFor, closeIn_pFor, closeIn_pFor, closeIn_pFor,
          frame_opened_pattern freeT openT, frame_opened_pattern freeU openU,
          closeIn_closeIn x [] [] (by simp), show closeIn [] y = closeIn [] x from sameChannel.symm]
        have reT := reclose_open L (frame t) (freshNames_nodup _ _ _) longT t calcT []
          (by rw [List.nil_append, pvars_closed_pattern]; simp)
        have reA := reclose_open L (frame t) (freshNames_nodup _ _ _) longT A calcA []
          (fun z occurs => (freshAvoid z (.inl (by simpa using occurs))).1)
        have reU := reclose_open R (frame u) (freshNames_nodup _ _ _) longU u calcU []
          (by rw [List.nil_append, pvars_closed_pattern]; simp)
        have reB := reclose_open R (frame u) (freshNames_nodup _ _ _) longU B calcB []
          (fun z occurs => (freshAvoid z (.inr (by simpa using occurs))).2)
        simp only [List.length_nil, List.replicate_zero, List.nil_append] at reT reA reU reB
        unfold openPattern openWith
        rw [reT, reA, reU, reB]
      · refine ⟨fun v inT inU => freshNames_disjoint (tVars v inT) (uVars v inU),
          fun v inT inB => (pvars_openWith inB).elim
            (fun own => (freshAvoid v (.inr own)).1 (tVars v inT))
            (fun named => freshNames_disjoint (tVars v inT) named),
          fun v inU inA => (pvars_openWith inA).elim
            (fun own => (freshAvoid v (.inl own)).2 (uVars v inU))
            (fun named => freshNames_disjoint named (uVars v inU)),
          fun v _ bound => (by rw [binders_openWith, binders_closeIn] at bound; cases bound),
          fun v _ bound => (by rw [binders_openWith, binders_closeIn] at bound; cases bound)⟩
  · cases produced

/-- The free names of a closed continuation are free names of the redex. -/
theorem mem_pvars_close_redex {t x A u y B : Pattern} {z : String}
    (occurs : z ∈ pvars (closeIn [frame t] A) ∨ z ∈ pvars (closeIn [frame u] B)) :
    z ∈ pvars (close (par (pFor t x A) (pFor u y B))) := by
  unfold close
  rw [closeIn_par, closeIn_pFor, closeIn_pFor, pvars_par, pvars_pFor, pvars_pFor]
  rcases occurs with h | h <;> simp [h]

/-- The executable COMM is the manuscript's COMM on the two inputs opened apart. -/
theorem commClosed_sound_uniform (avoid : List String) (t x A u y B : Pattern)
    (calcT : calcTerm t = true) (calcU : calcTerm u = true) (calcA : calcTerm A = true)
    (calcB : calcTerm B = true)
    (fresh : ∀ z ∈ pvars (close (par (pFor t x A) (pFor u y B))), z ∈ avoid)
    {Q : Pattern} (produced : Q ∈ commClosed avoid (close (pFor t x A)) (close (pFor u y B))) :
    Step uniform (par (pFor t x A) (pFor u y B)) Q :=
  commClosed_sound_bodies avoid t x A u y B calcT calcU calcA calcB
    (fun z occurs => fresh z (mem_pvars_close_redex occurs)) produced

/-- The executable COMM is the manuscript's COMM under the variable convention. -/
theorem commClosed_sound (avoid : List String) (t x A u y B : Pattern)
    (calcT : calcTerm t = true) (calcU : calcTerm u = true) (calcA : calcTerm A = true)
    (calcB : calcTerm B = true)
    (fresh : ∀ z ∈ pvars (close (par (pFor t x A) (pFor u y B))), z ∈ avoid)
    {Q : Pattern} (produced : Q ∈ commClosed avoid (close (pFor t x A)) (close (pFor u y B))) :
    Step conventional (par (pFor t x A) (pFor u y B)) Q :=
  (commClosed_sound_uniform avoid t x A u y B calcT calcU calcA calcB fresh produced).mono
    uniform_conventional

/-- What a step of a closed process can be. -/
theorem mem_stepClosed {avoid : List String} {N Q : Pattern} (member : Q ∈ stepClosed avoid N) :
    (∃ a b, N = par a b ∧ (Q ∈ commClosed avoid a b ∨ ∃ n ∈ stepClosed avoid a, Q = par n b)) ∨
      (∃ x a, N = pReflect x a ∧ ∃ n ∈ stepClosed avoid a, Q = pFor (tProc n) x pZero) := by
  unfold stepClosed at member
  split at member
  · rename_i p q
    rcases List.mem_append.mp member with comm | parallel
    · exact .inl ⟨p, q, rfl, .inl comm⟩
    · obtain ⟨n, inside, rfl⟩ := List.mem_map.mp parallel
      exact .inl ⟨p, q, rfl, .inr ⟨n, inside, rfl⟩⟩
  · rename_i x p
    obtain ⟨n, inside, rfl⟩ := List.mem_map.mp member
    exact .inr ⟨x, p, rfl, n, inside, rfl⟩
  · cases member

theorem closeIn_eq_par {env : List (List String)} {P a b : Pattern} (eq : closeIn env P = par a b) :
    ∃ P₁ P₂, P = par P₁ P₂ ∧ a = closeIn env P₁ ∧ b = closeIn env P₂ := by
  cases P with
  | fvar y => cases h : lookupBound env y <;> simp [closeIn, h, boundCode, par, pPar] at eq
  | apply c args => rw [closeIn_apply] at eq; simp [par, pPar] at eq
  | collection ct elems rest =>
      simp only [closeIn, closeList_eq_map, par, pPar, Pattern.collection.injEq] at eq
      obtain ⟨rfl, list, rfl⟩ := eq
      match elems, list with
      | [P₁, P₂], list =>
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at list
          exact ⟨P₁, P₂, rfl, list.1.symm, list.2.symm⟩
  | _ => simp [closeIn, par, pPar] at eq

theorem closeIn_eq_pReflect {env : List (List String)} {P x a : Pattern}
    (eq : closeIn env P = pReflect x a) :
    ∃ x' A, P = pReflect x' A ∧ x = closeIn env x' ∧ a = closeIn env A := by
  cases P with
  | fvar y => cases h : lookupBound env y <;> simp [closeIn, h, boundCode, pReflect] at eq
  | apply c args =>
      rw [closeIn_apply] at eq
      simp only [pReflect, Pattern.apply.injEq] at eq
      obtain ⟨rfl, list⟩ := eq
      simp only [show ("MRef" = "MFor") = False from by decide, ite_false] at list
      match args, list with
      | [x', A], list =>
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at list
          exact ⟨x', A, rfl, list.1.symm, list.2.symm⟩
  | _ => simp [closeIn, pReflect] at eq

theorem commClosed_of_not_guard {avoid : List String} {a b : Pattern}
    (notGuard : asGuard a = none ∨ asGuard b = none) : commClosed avoid a b = [] := by
  unfold commClosed; rcases notGuard with h | h <;> simp [h]

theorem calcTerm_par {p q : Pattern} (h : calcTerm (par p q) = true) :
    calcTerm p = true ∧ calcTerm q = true := by
  simpa [par, pPar, calcTerm, calcList] using h

theorem calcTerm_pFor {t x k : Pattern} (h : calcTerm (pFor t x k) = true) :
    calcTerm t = true ∧ calcTerm x = true ∧ calcTerm k = true := by
  simpa [pFor, calcTerm, calcList] using h

theorem calcTerm_pReflect {x p : Pattern} (h : calcTerm (pReflect x p) = true) :
    calcTerm x = true ∧ calcTerm p = true := by
  simpa [pReflect, calcTerm, calcList] using h

theorem alphaEq_pFor_channel (t x k : Pattern) : AlphaEq (pFor t x k) (pFor t (close x) k) := by
  unfold AlphaEq close
  rw [closeIn_pFor, closeIn_pFor, closeIn_closeIn x [] [] (by simp)]

theorem sizeOf_lt_par_left (p q : Pattern) : sizeOf p < sizeOf (par p q) := by
  simp [par, pPar]; omega

theorem sizeOf_lt_pReflect (x p : Pattern) : sizeOf p < sizeOf (pReflect x p) := by
  simp [pReflect]; omega

/-- **Soundness.** Every step of a closed calculus process is a step of the
relational semantics under the variable convention. -/
theorem stepClosed_sound_uniform (avoid : List String) :
    ∀ (n : ℕ) (P : Pattern), sizeOf P ≤ n → calcTerm P = true → (∀ z ∈ pvars (close P), z ∈ avoid) →
      ∀ Q ∈ stepClosed avoid (close P), Step uniform P Q := by
  intro n
  induction n with
  | zero =>
      intro P size
      have : 0 < sizeOf P := by cases P <;> simp
      omega
  | succ n ih =>
      intro P size inCalc fresh Q member
      rcases mem_stepClosed member with ⟨a, b, shape, which⟩ | ⟨x, a, shape, next, inside, rfl⟩
      · obtain ⟨P₁, P₂, rfl, rfl, rfl⟩ := closeIn_eq_par shape
        have calcs := calcTerm_par inCalc
        rcases which with comm | ⟨next, inside, rfl⟩
        · cases g1 : asGuard (closeIn [] P₁) with
          | none => rw [commClosed_of_not_guard (.inl g1)] at comm; cases comm
          | some r1 =>
              cases g2 : asGuard (closeIn [] P₂) with
              | none => rw [commClosed_of_not_guard (.inr g2)] at comm; cases comm
              | some r2 =>
                  obtain ⟨t, x, A, rfl, _⟩ := asGuard_closeIn g1
                  obtain ⟨u, y, B, rfl, _⟩ := asGuard_closeIn g2
                  obtain ⟨calcT, _, calcA⟩ := calcTerm_pFor calcs.1
                  obtain ⟨calcU, _, calcB⟩ := calcTerm_pFor calcs.2
                  exact commClosed_sound_uniform avoid t x A u y B calcT calcU calcA calcB fresh comm
        · have smaller := sizeOf_lt_par_left P₁ P₂
          have step := ih P₁ (by omega) calcs.1 (fun z occurs => fresh z (by
            unfold close; rw [closeIn_par, pvars_par]; exact List.mem_append_left _ occurs)) next inside
          exact Step.congruence (AlphaEq.refl _) (Step.parallel P₂ step)
            (AlphaEq.par (AlphaEq.refl _) (alphaEq_close P₂).symm)
      · obtain ⟨x', A, rfl, rfl, rfl⟩ := closeIn_eq_pReflect shape
        have calcs := calcTerm_pReflect inCalc
        have smaller := sizeOf_lt_pReflect x' A
        have step := ih A (by omega) calcs.2 (fun z occurs => fresh z (by
          unfold close; rw [closeIn_pReflect, pvars_pReflect]; exact List.mem_append_right _ occurs))
          next inside
        exact Step.congruence (AlphaEq.refl _) (Step.reflect x' step) (alphaEq_pFor_channel _ x' pZero)

theorem stepClosed_sound (avoid : List String) (n : ℕ) (P : Pattern) (size : sizeOf P ≤ n)
    (inCalc : calcTerm P = true) (fresh : ∀ z ∈ pvars (close P), z ∈ avoid) :
    ∀ Q ∈ stepClosed avoid (close P), Step conventional P Q := fun Q member =>
  (stepClosed_sound_uniform avoid n P size inCalc fresh Q member).mono uniform_conventional

/-- **Soundness of the corrected executable step**, with the uniform dot. -/
theorem cstep_sound_uniform {P Q : Pattern} (inCalc : calcTerm P = true) (member : Q ∈ cstep P) :
    Step uniform P Q :=
  stepClosed_sound_uniform (pvars (close P)) (sizeOf P) P le_rfl inCalc (fun _ occurs => occurs) Q member

/-- **Soundness of the corrected executable step.** -/
theorem cstep_sound {P Q : Pattern} (inCalc : calcTerm P = true) (member : Q ∈ cstep P) :
    Step conventional P Q :=
  (cstep_sound_uniform inCalc member).mono uniform_conventional

/-- **Alpha-invariance.** Alpha-equivalent processes have the same reducts. -/
theorem cstep_alpha_invariant {P P' : Pattern} (alpha : AlphaEq P P') : cstep P = cstep P' := by
  unfold cstep; rw [show close P = close P' from alpha]

/-! ## The manuscript's renaming rule preserves the closed form -/

/-- Rename `y` to `z`, and nothing else. -/
def swapTo (y z : String) (v : String) : String := if v = y then z else v

theorem rename_of_fixed (g : String → String) (p : Pattern) (fixed : ∀ v ∈ pvars p, g v = v) :
    rename g p = p := by
  unfold rename
  refine pattern_ind (fun _ _ => rfl)
    (fun x fixed => by simp [psubst, fixed x (by simp [pvars])])
    (fun c args ih fixed => by
      simp only [psubst, psubstList_eq_map]
      rw [List.map_congr_left (g := id) fun q mq =>
        ih q mq fun v occurs => fixed v (mem_pvars_apply_of mq occurs), List.map_id])
    (fun _ _ ih fixed => by simp only [psubst]; rw [ih fun v occurs => fixed v (by simpa [pvars] using occurs)])
    (fun _ _ _ ih fixed => by simp only [psubst]; rw [ih fun v occurs => fixed v (by simpa [pvars] using occurs)])
    (fun _ _ ihb ihr fixed => by
      simp only [psubst]
      rw [ihb fun v occurs => fixed v (by simp [pvars, occurs]),
        ihr fun v occurs => fixed v (by simp [pvars, occurs])])
    (fun _ _ _ ih fixed => by
      simp only [psubst, psubstList_eq_map]
      rw [List.map_congr_left (g := id) fun q mq =>
        ih q mq fun v occurs => fixed v (mem_pvars_collection_of mq occurs), List.map_id])
    p fixed

theorem binders_of_guardFree (p : Pattern) (free : guardFree p = true) : binders p = [] := by
  refine pattern_ind (fun _ _ => rfl) (fun _ _ => rfl)
    (fun c args ih free => by
      simp only [guardFree, Bool.and_eq_true, bne_iff_ne, ne_eq, guardFreeList_iff] at free
      rw [binders_apply_plain (.inl free.1), List.flatMap_eq_nil_iff]
      exact fun q mq => ih q mq (free.2 q mq))
    (fun _ _ ih free => ih free) (fun _ _ _ ih free => ih free)
    (fun _ _ ihb ihr free => by
      simp only [guardFree, Bool.and_eq_true] at free
      simp [binders, ihb free.1, ihr free.2])
    (fun _ _ _ ih free => by
      simp only [guardFree, guardFreeList_iff] at free
      simp only [binders, bindersList_eq_flatMap, List.flatMap_eq_nil_iff]
      exact fun q mq => ih q mq (free q mq))
    p free

theorem swapTo_injOn {y z : String} {l : List String} (outside : z ∉ l) :
    ∀ a ∈ l, ∀ b ∈ l, swapTo y z a = swapTo y z b → a = b := by
  intro a ha b hb eq
  unfold swapTo at eq
  split at eq <;> split at eq
  · rename_i h1 h2; rw [h1, h2]
  · exact absurd (eq ▸ hb) outside
  · exact absurd (eq.symm ▸ ha) outside
  · exact eq

theorem lookupBound_none_of_not_mem {env : List (List String)} {x : String}
    (outside : ∀ f ∈ env, x ∉ f) : lookupBound env x = none := by
  induction env with
  | nil => rfl
  | cons f env ih =>
      simp [lookupBound, outside f (List.mem_cons_self ..),
        ih fun g member => outside g (List.mem_cons_of_mem _ member)]

/-- Renaming a bound variable to a fresh name, in the frame and in every
occurrence below it, does not change the closed form. -/
theorem closeIn_swap (y z : String) (l : List String) (yIn : y ∈ l) (zOut : z ∉ l) (k : Pattern) :
    z ∉ pvars k → y ∉ binders k → ∀ (inner env : List (List String)), (∀ f ∈ inner, y ∉ f ∧ z ∉ f) →
      closeIn (inner ++ l.map (swapTo y z) :: env) (rename (swapTo y z) k) =
        closeIn (inner ++ l :: env) k := by
  unfold rename
  refine pattern_guard_ind
    (fun _ _ _ _ _ _ => rfl)
    (fun x zNot _ inner env innerOk => by
      have xz : x ≠ z := fun same => zNot (by simp [same, pvars])
      have injOn := swapTo_injOn (y := y) zOut
      simp only [psubst, Option.getD_some]
      by_cases xy : x = y
      · subst xy
        have inInner : lookupBound inner x = none :=
          lookupBound_none_of_not_mem fun f mf => (innerOk f mf).1
        have inInnerZ : lookupBound inner z = none :=
          lookupBound_none_of_not_mem fun f mf => (innerOk f mf).2
        have sw : swapTo x z x = z := by simp [swapTo]
        have zMem : z ∈ l.map (swapTo x z) := List.mem_map.mpr ⟨x, yIn, sw⟩
        have idx : (l.map (swapTo x z)).idxOf z = l.idxOf x := by
          simpa [sw] using idxOf_map_of_injOn (swapTo x z) l injOn yIn
        simp [sw, closeIn, lookupBound_append, inInner, inInnerZ, lookupBound, zMem, yIn, idx]
      · have sw : swapTo y z x = x := by simp [swapTo, xy]
        rw [sw]; simp only [closeIn, lookupBound_append]
        cases lookupBound inner x with
        | some found => rfl
        | none =>
            by_cases inL : x ∈ l
            · have mapped : x ∈ l.map (swapTo y z) := List.mem_map.mpr ⟨x, inL, sw⟩
              have idx : (l.map (swapTo y z)).idxOf x = l.idxOf x := by
                simpa [sw] using idxOf_map_of_injOn (swapTo y z) l injOn inL
              simp [lookupBound, inL, mapped, idx]
            · have notMapped : x ∉ l.map (swapTo y z) := fun member => by
                obtain ⟨w, wIn, eq⟩ := List.mem_map.mp member
                unfold swapTo at eq; split at eq
                · exact xz eq.symm
                · exact inL (eq ▸ wIn)
              simp [lookupBound, inL, notMapped])
    (fun c args plain ih zNot yNot inner env innerOk => by
      rw [binders_apply_plain plain] at yNot
      simp only [psubst, psubstList_eq_map]
      rw [closeIn_apply_plain _ (plain_map _ plain), closeIn_apply_plain _ plain, List.map_map]
      exact congrArg _ (List.map_congr_left fun q mq =>
        ih q mq (fun occurs => zNot (mem_pvars_apply_of mq occurs))
          (fun bound => yNot (List.mem_flatMap.mpr ⟨q, mq, bound⟩)) inner env innerOk))
    (fun t x k rest _ ihx ihk ihrest zNot yNot inner env innerOk => by
      rw [binders_apply_guard] at yNot
      simp only [List.mem_append, not_or] at yNot
      obtain ⟨⟨⟨yT, yX⟩, yK⟩, yRest⟩ := yNot
      have zT : z ∉ pvars t := fun occurs => zNot (mem_pvars_apply_of (by simp) occurs)
      have tFixed : psubst (fun v => some (.fvar (swapTo y z v))) t = t :=
        rename_of_fixed (swapTo y z) t fun v occurs => by
          have hne : v ≠ y := fun same => yT (same ▸ occurs)
          simp [swapTo, hne]
      simp only [psubst, psubstList_eq_map, List.map_cons, tFixed]
      rw [closeIn_apply_guard, closeIn_apply_guard]
      congr 1
      refine List.cons_eq_cons.mpr ⟨rfl,
        List.cons_eq_cons.mpr ⟨ihx (fun o => zNot (mem_pvars_apply_of (by simp) o)) yX inner env innerOk,
          List.cons_eq_cons.mpr ⟨by
            simpa using ihk (fun o => zNot (mem_pvars_apply_of (by simp) o)) yK (frame t :: inner) env
              (fun f mf => by
                rcases List.mem_cons.mp mf with rfl | mf
                · exact ⟨fun m => yT (frame_subset t y m), fun m => zT (frame_subset t z m)⟩
                · exact innerOk f mf),
            by
              rw [List.map_map]
              exact List.map_congr_left fun q mq =>
                ihrest q mq (fun o => zNot (mem_pvars_apply_of (by simp [mq]) o))
                  (fun b => yRest (List.mem_flatMap.mpr ⟨q, mq, b⟩)) inner env innerOk⟩⟩⟩)
    (fun _ _ ih zNot yNot inner env innerOk => by simp only [psubst, closeIn]; rw [ih zNot yNot inner env innerOk])
    (fun _ _ _ ih zNot yNot inner env innerOk => by simp only [psubst, closeIn]; rw [ih zNot yNot inner env innerOk])
    (fun _ _ ihb ihr zNot yNot inner env innerOk => by
      simp only [pvars, List.mem_append, not_or] at zNot
      simp only [binders, List.mem_append, not_or] at yNot
      simp only [psubst, closeIn]; rw [ihb zNot.1 yNot.1 inner env innerOk, ihr zNot.2 yNot.2 inner env innerOk])
    (fun _ _ _ ih zNot yNot inner env innerOk => by
      simp only [psubst, closeIn, psubstList_eq_map, closeList_eq_map, List.map_map]
      simp only [binders, bindersList_eq_flatMap] at yNot
      exact congrArg (fun l => Pattern.collection _ l _) (List.map_congr_left fun q mq =>
        ih q mq (fun occurs => zNot (mem_pvars_collection_of mq occurs))
          (fun bound => yNot (List.mem_flatMap.mpr ⟨q, mq, bound⟩)) inner env innerOk))
    k

/-- The manuscript's alpha rule `for(t <- x)P ≡ for(t{z/y} <- x)(P{z/y})`, for a
guard-free pattern. Its side conditions: `y` occurs in `t`, the new name `z`
occurs in neither `t` nor `P`, and `y` is not rebound inside `P`. The
manuscript states only `z ∉ FN(P)`; without `z ∉ t` the rule would merge two
pattern variables (`alpha_side_condition_needed`). -/
inductive AlphaRule : Pattern → Pattern → Prop where
  | rename (t x k : Pattern) (y z : String) (bound : y ∈ pvars t) (newInPattern : z ∉ pvars t)
      (newInBody : z ∉ pvars k) (notRebound : y ∉ binders k) (free : guardFree t = true) :
      AlphaRule (pFor t x k) (pFor (rename (swapTo y z) t) x (rename (swapTo y z) k))

/-- The least equivalence containing the alpha rule and closed under every
constructor position except a guard's pattern, which is data. -/
inductive Alpha : Pattern → Pattern → Prop where
  | rule {p q : Pattern} : AlphaRule p q → Alpha p q
  | refl (p : Pattern) : Alpha p p
  | symm {p q : Pattern} : Alpha p q → Alpha q p
  | trans {p q r : Pattern} : Alpha p q → Alpha q r → Alpha p r
  | apply (c : String) (before after : List Pattern) {a a' : Pattern} :
      ¬ (c = "MFor" ∧ before = []) → Alpha a a' →
      Alpha (.apply c (before ++ a :: after)) (.apply c (before ++ a' :: after))
  | collection (ct : CollType) (before after : List Pattern) (rest : Option String) {a a' : Pattern} :
      Alpha a a' →
      Alpha (.collection ct (before ++ a :: after) rest) (.collection ct (before ++ a' :: after) rest)

theorem closeIn_alphaRule {p q : Pattern} (rule : AlphaRule p q) (env : List (List String)) :
    closeIn env p = closeIn env q := by
  cases rule with
  | rename t x k y z bound newInPattern newInBody notRebound free =>
      rw [closeIn_pFor, closeIn_pFor]
      have frameNew : frame (rename (swapTo y z) t) = (frame t).map (swapTo y z) := by
        rw [frame_of_guardFree _ (by rw [guardFree_rename]; exact free), frame_of_guardFree t free]
        exact pvars_rename _ t
      rw [frameNew]
      have boundF : y ∈ frame t := by rw [frame_of_guardFree t free]; exact bound
      have newF : z ∉ frame t := by rw [frame_of_guardFree t free]; exact newInPattern
      have patternSame := closeIn_swap y z (frame t) boundF newF t newInPattern
        (by rw [binders_of_guardFree t free]; simp) [] [] (by simp)
      have bodySame := closeIn_swap y z (frame t) boundF newF k newInBody notRebound [] env
        (by simp)
      simp only [List.nil_append] at patternSame bodySame
      rw [patternSame, bodySame]

theorem closeFor_congr_later (env : List (List String)) (before after : List Pattern) {a a' : Pattern}
    (notFirst : before ≠ []) (same : ∀ env : List (List String), closeIn env a = closeIn env a') :
    closeFor env (before ++ a :: after) = closeFor env (before ++ a' :: after) := by
  match before, notFirst with
  | [b₀], _ =>
      cases after with
      | nil => simp [closeFor, same env]
      | cons k rest =>
          simp only [List.singleton_append]
          rw [closeFor_cons3, closeFor_cons3, same env]
  | [b₀, b₁], _ =>
      simp only [List.cons_append, List.nil_append]
      rw [closeFor_cons3, closeFor_cons3, same (frame b₀ :: env)]
  | b₀ :: b₁ :: b₂ :: more, _ =>
      simp only [List.cons_append]
      rw [closeFor_cons3, closeFor_cons3]
      simp [List.map_append, same env]

/-- **The manuscript's alpha-equivalence is contained in `AlphaEq`.** -/
theorem alpha_closeIn {p q : Pattern} (alpha : Alpha p q) :
    ∀ env : List (List String), closeIn env p = closeIn env q := by
  induction alpha with
  | rule rule => exact closeIn_alphaRule rule
  | refl p => intro env; rfl
  | symm _ ih => intro env; exact (ih env).symm
  | trans _ _ ih₁ ih₂ => intro env; exact (ih₁ env).trans (ih₂ env)
  | apply c before after notPattern _ ih =>
      intro env
      rw [closeIn_apply, closeIn_apply]
      by_cases guard : c = "MFor"
      · simp only [guard, ite_true]
        have notFirst : before ≠ [] := fun empty => notPattern ⟨guard, empty⟩
        rw [closeFor_congr_later env before after notFirst ih]
      · simp [guard, ih env]
  | collection ct before after rest _ ih =>
      intro env
      simp [closeIn, closeList_eq_map, ih env]

theorem alpha_alphaEq {p q : Pattern} (alpha : Alpha p q) : AlphaEq p q := alpha_closeIn alpha []

/-- The executable step is invariant under the manuscript's alpha-equivalence. -/
theorem cstep_alpha_rule_invariant {P P' : Pattern} (alpha : Alpha P P') : cstep P = cstep P' :=
  cstep_alpha_invariant (alpha_alphaEq alpha)

/-! ## Completeness on the closing fragment -/

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.MeTTaOperationsComm
  (psubst_of_pvars_nil psubst_comp pcomp)

theorem firstOrderList_iff (ps : List Pattern) :
    firstOrder.firstOrderList ps = true ↔ ∀ p ∈ ps, firstOrder p = true := by
  induction ps with
  | nil => simp [firstOrder.firstOrderList]
  | cons p ps ih => simp [firstOrder.firstOrderList, ih]

/-- Closing keeps a process free of substitution nodes and collection rests. -/
theorem firstOrder_closeIn (p : Pattern) (inCalc : calcTerm p = true) :
    ∀ env : List (List String), firstOrder (closeIn env p) = true := by
  refine calcTerm_guard_ind
    (fun x env => by cases eq : lookupBound env x <;> simp [closeIn, eq, firstOrder, boundCode])
    (fun c args plain _ ih env => by
      rw [closeIn_apply_plain env plain]
      simp only [firstOrder, firstOrderList_iff, List.mem_map]
      rintro _ ⟨q, mq, rfl⟩; exact ih q mq env)
    (fun t x k rest _ _ _ _ iht ihx ihk ihrest env => by
      rw [closeIn_apply_guard env]
      simp only [firstOrder, firstOrderList_iff, List.mem_cons, List.mem_map]
      rintro _ (rfl | rfl | rfl | ⟨q, mq, rfl⟩)
      · exact iht _
      · exact ihx _
      · exact ihk _
      · exact ihrest q mq _)
    (fun ct elems _ ih env => by
      simp only [closeIn, closeList_eq_map, firstOrder, Option.isNone_none, Bool.true_and,
        firstOrderList_iff, List.mem_map]
      rintro _ ⟨q, mq, rfl⟩; exact ih q mq env)
    inCalc

/-- Opening with first-order values keeps a process first-order. -/
theorem firstOrder_instantiateAt (value : ℕ → Option Pattern)
    (values : ∀ i v, value i = some v → firstOrder v = true) (p : Pattern) (fo : firstOrder p = true) :
    ∀ depth, firstOrder (instantiateAt depth value p) = true := by
  refine pattern_guard_ind
    (fun n _ depth => by
      simp only [instantiateAt]; split
      · cases eq : value (Nat.unpair n).2 with
        | none => simp [firstOrder]
        | some v => simpa using values _ v eq
      · rfl)
    (fun _ _ _ => rfl)
    (fun c args plain ih fo depth => by
      simp only [firstOrder, firstOrderList_iff] at fo
      rw [instantiateAt_apply_plain depth value plain]
      simp only [firstOrder, firstOrderList_iff, List.mem_map]
      rintro _ ⟨q, mq, rfl⟩; exact ih q mq (fo q mq) depth)
    (fun t x k rest _ ihx ihk ihrest fo depth => by
      simp only [firstOrder, firstOrderList_iff] at fo
      rw [instantiateAt_apply_guard]
      simp only [firstOrder, firstOrderList_iff, List.mem_cons, List.mem_map]
      rintro _ (rfl | rfl | rfl | ⟨q, mq, rfl⟩)
      · exact fo _ (by simp)
      · exact ihx (fo x (by simp)) depth
      · exact ihk (fo k (by simp)) (depth + 1)
      · exact ihrest q mq (fo q (by simp [mq])) depth)
    (fun _ _ ih fo depth => ih fo depth)
    (fun _ _ _ ih fo depth => ih fo depth)
    (fun _ _ _ _ fo _ => by simp [firstOrder] at fo)
    (fun _ _ _ ih fo depth => by
      simp only [firstOrder, Bool.and_eq_true, Option.isNone_iff_eq_none, firstOrderList_iff] at fo
      obtain ⟨rfl, fo⟩ := fo
      simp only [instantiateAt, instantiateList_eq_map, firstOrder, Option.isNone_none, Bool.true_and,
        firstOrderList_iff, List.mem_map]
      rintro _ ⟨q, mq, rfl⟩; exact ih q mq (fo q mq) depth)
    p fo

private theorem firstOrder_openWith (names : List String) {p : Pattern} (fo : firstOrder p = true) :
    firstOrder (openWith names p) = true :=
  firstOrder_instantiateAt _ (fun i v eq => by
    cases h : names[i]? with
    | none => simp [h] at eq
    | some _ => simp only [h, Option.map_some, Option.some.injEq] at eq; subst eq; rfl) p fo 0

/-- A process with no variables is already closed. -/
theorem closeIn_of_pvars_nil (p : Pattern) (closed : pvars p = []) :
    ∀ env : List (List String), closeIn env p = p := by
  refine pattern_guard_ind
    (fun _ _ _ => rfl)
    (fun _ h _ => by simp [pvars] at h)
    (fun c args plain ih closed env => by
      rw [pvars_apply, pvarsList_eq_flatMap, List.flatMap_eq_nil_iff] at closed
      rw [closeIn_apply_plain env plain]
      congr 1; conv_rhs => rw [← List.map_id args]
      exact List.map_congr_left fun q mq => ih q mq (closed q mq) env)
    (fun t x k rest iht ihx ihk ihrest closed env => by
      rw [pvars_apply, pvarsList_eq_flatMap, List.flatMap_eq_nil_iff] at closed
      have frameNil : frame t = [] := List.eq_nil_iff_forall_not_mem.mpr fun y member => by
        simpa [closed t (by simp)] using frame_subset t y member
      rw [closeIn_apply_guard env, frameNil, iht (closed t (by simp)), ihx (closed x (by simp)),
        ihk (closed k (by simp))]
      congr 4; conv_rhs => rw [← List.map_id rest]
      exact List.map_congr_left fun q mq => ihrest q mq (closed q (by simp [mq])) env)
    (fun _ _ ih closed env => by simp [closeIn, ih (by simpa [pvars] using closed) env])
    (fun _ _ _ ih closed env => by simp [closeIn, ih (by simpa [pvars] using closed) env])
    (fun _ _ ihb ihr closed env => by
      simp only [pvars, List.append_eq_nil_iff] at closed
      simp [closeIn, ihb closed.1 env, ihr closed.2 env])
    (fun _ elems _ ih closed env => by
      simp only [pvars, pvarsList_eq_flatMap, List.flatMap_eq_nil_iff] at closed
      simp only [closeIn, closeList_eq_map]
      congr 1; conv_rhs => rw [← List.map_id elems]
      exact List.map_congr_left fun q mq => ih q mq (closed q mq) env)
    p closed

theorem lookupBound_some_mem {env : List (List String)} {x : String} {found : ℕ × ℕ}
    (eq : lookupBound env x = some found) : ∃ f ∈ env, x ∈ f := by
  induction env generalizing found with
  | nil => cases eq
  | cons f env ih =>
      by_cases here : x ∈ f
      · exact ⟨f, List.mem_cons_self .., here⟩
      · simp only [lookupBound, here, ite_false, Option.map_eq_some_iff] at eq
        obtain ⟨_, eq', _⟩ := eq
        obtain ⟨g, member, inG⟩ := ih eq'
        exact ⟨g, List.mem_cons_of_mem _ member, inG⟩

theorem psubst_of_none (θ : PSubst) (p : Pattern) (none : ∀ v ∈ pvars p, θ v = none) : psubst θ p = p := by
  rw [Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.MeTTaOperationsComm.psubst_congr θ
      (fun _ => Option.none) p none,
    Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.MeTTaOperationsComm.psubst_none]

/-- Substituting closed values for a frame's variables commutes with closing:
substitute and close, or close, open the frame with names, and substitute the
names. -/
theorem psubst_open_closeIn (names l : List String) (long : l.length ≤ names.length)
    (θ θ' : PSubst) (A : Pattern) (inCalc : calcTerm A = true) :
    (∀ v ∈ l, v ∉ binders A) → ∀ inner : List (List String), (∀ f ∈ inner, ∀ v ∈ l, v ∉ f) →
      (∀ v ∈ pvars A, v ∈ l → ∃ g, θ v = some g ∧ pvars g = [] ∧ θ' (nameOf names l v) = some g) →
      (∀ v ∈ pvars A, v ∉ l → θ v = none) →
      (∀ x ∈ pvars (closeIn (inner ++ [l]) A), θ' x = none) →
      psubst θ' (instantiateAt inner.length (fun i => names[i]?.map Pattern.fvar)
          (closeIn (inner ++ [l]) A)) = closeIn inner (psubst θ A) := by
  refine calcTerm_guard_ind
    (fun v _ inner innerOk inL outL closedNone => by
      cases eqInner : lookupBound inner v with
      | some found =>
          have small := lookupBound_lt eqInner
          have whole : lookupBound (inner ++ [l]) v = some found := by rw [lookupBound_append, eqInner]
          obtain ⟨f, fIn, vIn⟩ := lookupBound_some_mem eqInner
          have θv : θ v = none := outL v (by simp [pvars]) fun m => innerOk f fIn v m vIn
          simp only [closeIn, whole, instantiateAt_code, ite_eq_right (Nat.ne_of_lt small)]
          simp [psubst, boundCode, θv, closeIn, eqInner]
      | none =>
          by_cases member : v ∈ l
          · obtain ⟨g, θv, closedG, θ'v⟩ := inL v (by simp [pvars]) member
            have whole : lookupBound (inner ++ [l]) v = some (inner.length, l.idxOf v) := by
              rw [lookupBound_append, eqInner, lookupBound_single_mem member]; simp
            simp only [closeIn, whole, instantiateAt_code, ite_true, names_getElem?_nameOf long member,
              Option.map_some, Option.getD_some, psubst, θ'v, θv]
            exact (closeIn_of_pvars_nil g closedG inner).symm
          · have whole : lookupBound (inner ++ [l]) v = none := by
              rw [lookupBound_append, eqInner, lookupBound_single_not_mem member]; simp
            have θv : θ v = none := outL v (by simp [pvars]) member
            have θ'v : θ' v = none := closedNone v (by simp [closeIn, whole, pvars])
            simp [closeIn, whole, instantiateAt, psubst, θv, θ'v, eqInner])
    (fun c args plain _ ih kept inner innerOk inL outL closedNone => by
      rw [binders_apply_plain plain] at kept
      rw [closeIn_apply_plain (inner ++ [l]) plain] at closedNone ⊢
      rw [instantiateAt_apply_plain _ _ (plain_map _ plain)]
      simp only [psubst, psubstList_eq_map]
      rw [closeIn_apply_plain inner (plain_map _ plain), List.map_map, List.map_map, List.map_map]
      exact congrArg _ (List.map_congr_left fun q mq =>
        ih q mq (fun v vin b => kept v vin (List.mem_flatMap.mpr ⟨q, mq, b⟩)) inner innerOk
          (fun v o => inL v (mem_pvars_apply_of mq o))
          (fun v o => outL v (mem_pvars_apply_of mq o))
          (fun x o => closedNone x (mem_pvars_apply_of (List.mem_map_of_mem mq) o))))
    (fun t x k rest _ _ _ _ _ ihx ihk ihrest kept inner innerOk inL outL closedNone => by
      rw [binders_apply_guard] at kept
      simp only [List.mem_append, not_or] at kept
      rw [closeIn_apply_guard (inner ++ [l])] at closedNone ⊢
      rw [instantiateAt_apply_guard]
      simp only [psubst, psubstList_eq_map, List.map_cons]
      rw [closeIn_apply_guard inner]
      have tFixed : psubst θ t = t := psubst_of_none θ t fun v occurs =>
        outL v (mem_pvars_apply_of (by simp) occurs) fun vin => (kept v vin).1.1.1 occurs
      have tcFixed : psubst θ' (closeIn [frame t] t) = closeIn [frame t] t :=
        psubst_of_pvars_nil θ' _ (pvars_closed_pattern t)
      rw [tFixed, tcFixed]
      have closedAt : ∀ q y, q ∈ (closeIn [frame t] t :: closeIn (inner ++ [l]) x ::
          closeIn (frame t :: (inner ++ [l])) k :: rest.map (closeIn (inner ++ [l]))) →
          y ∈ pvars q → θ' y = none := fun q y mq o => closedNone y (mem_pvars_apply_of mq o)
      congr 1
      refine List.cons_eq_cons.mpr ⟨rfl,
        List.cons_eq_cons.mpr ⟨ihx (fun v vin => (kept v vin).1.1.2) inner innerOk
            (fun v o => inL v (mem_pvars_apply_of (by simp) o))
            (fun v o => outL v (mem_pvars_apply_of (by simp) o))
            (fun y o => closedAt _ y (by simp) o),
          List.cons_eq_cons.mpr ⟨by
            simpa using ihk (fun v vin => (kept v vin).1.2) (frame t :: inner)
              (fun f mf v vin => by
                rcases List.mem_cons.mp mf with rfl | mf
                · exact fun m => (kept v vin).1.1.1 (frame_subset t v m)
                · exact innerOk f mf v vin)
              (fun v o => inL v (mem_pvars_apply_of (by simp) o))
              (fun v o => outL v (mem_pvars_apply_of (by simp) o))
              (fun y o => closedAt _ y (by simp) o),
            by
              simp only [List.map_map]
              exact List.map_congr_left fun q mq =>
                ihrest q mq (fun v vin b => (kept v vin).2 (List.mem_flatMap.mpr ⟨q, mq, b⟩))
                  inner innerOk
                  (fun v o => inL v (mem_pvars_apply_of (by simp [mq]) o))
                  (fun v o => outL v (mem_pvars_apply_of (by simp [mq]) o))
                  (fun y o => closedAt _ y
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_map_of_mem mq)))) o)⟩⟩⟩)
    (fun ct elems _ ih kept inner innerOk inL outL closedNone => by
      simp only [closeIn, closeList_eq_map] at closedNone
      simp only [binders, bindersList_eq_flatMap] at kept
      simp only [closeIn, closeList_eq_map, instantiateAt, instantiateList_eq_map, psubst,
        psubstList_eq_map, List.map_map]
      exact congrArg (fun l => Pattern.collection ct l none) (List.map_congr_left fun q mq =>
        ih q mq (fun v vin b => kept v vin (List.mem_flatMap.mpr ⟨q, mq, b⟩)) inner innerOk
          (fun v o => inL v (mem_pvars_collection_of mq o))
          (fun v o => outL v (mem_pvars_collection_of mq o))
          (fun x o => closedNone x (mem_pvars_collection_of (List.mem_map_of_mem mq) o))))
    inCalc

theorem psubst_getD_congr_on {σ τ : PSubst} {p : Pattern}
    (agree : ∀ v ∈ pvars p, (σ v).getD (.fvar v) = (τ v).getD (.fvar v)) : psubst σ p = psubst τ p := by
  refine pattern_ind (fun _ _ => rfl)
    (fun x agree => by simp only [psubst]; exact agree x (by simp [pvars]))
    (fun c args ih agree => by
      simp only [psubst, psubstList_eq_map]
      exact congrArg _ (List.map_congr_left fun q mq =>
        ih q mq fun v occurs => agree v (mem_pvars_apply_of mq occurs)))
    (fun _ _ ih agree => by simp only [psubst]; rw [ih fun v o => agree v (by simpa [pvars] using o)])
    (fun _ _ _ ih agree => by simp only [psubst]; rw [ih fun v o => agree v (by simpa [pvars] using o)])
    (fun _ _ ihb ihr agree => by
      simp only [psubst]
      rw [ihb fun v o => agree v (by simp [pvars, o]), ihr fun v o => agree v (by simp [pvars, o])])
    (fun _ _ _ ih agree => by
      simp only [psubst, psubstList_eq_map]
      rw [List.map_congr_left fun q mq => ih q mq fun v o => agree v (mem_pvars_collection_of mq o)])
    p agree

theorem psubst_rename (θ : PSubst) (g : String → String) (p : Pattern) :
    psubst θ (rename g p) = psubst (fun v => some (psubst θ (.fvar (g v)))) p := by
  unfold rename; rw [psubst_comp]; rfl

theorem rename_congr {g g' : String → String} {p : Pattern} (agree : ∀ v ∈ pvars p, g v = g' v) :
    rename g p = rename g' p := by
  unfold rename
  exact Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.MeTTaOperationsComm.psubst_congr
    _ _ p fun v occurs => by simp [agree v occurs]

/-- Two principal unifiers agree on every variable one of them grounds: the
unifier of the inputs opened apart reads, at each opened name, the closed value
the source unifier gives the original variable. -/
theorem principal_agree {t u : Pattern} {bs : Bindings} (principal : Principal t u bs)
    (ρ : String → String) {σ : Bindings} (opened : Principal (rename ρ t) (rename ρ u) σ)
    {v : String} {g : Pattern} (found : bs.lookup v = some g) (closed : pvars g = []) :
    σ.lookup (ρ v) = some g := by
  let σρ : PSubst := fun w => some (psubst σ.lookup (.fvar (ρ w)))
  have composed : ∀ p, psubst σρ p = psubst σ.lookup (rename ρ p) := fun p =>
    (psubst_rename σ.lookup ρ p).symm
  have unifies : psubst σρ t = psubst σρ u := by rw [composed, composed]; exact opened.solves
  have absorbs := principal.general σρ unifies (.fvar v)
  simp only [psubst, found, Option.getD_some] at absorbs
  rw [psubst_of_pvars_nil σρ g closed] at absorbs
  simp only [σρ, Option.getD_some, psubst] at absorbs
  cases lookupV : σ.lookup (ρ v) with
  | none => rw [lookupV] at absorbs; simp only [Option.getD_none] at absorbs; rw [absorbs] at closed; simp [pvars] at closed
  | some value => rw [lookupV] at absorbs; simp only [Option.getD_some] at absorbs; rw [absorbs]

/-- Inverting the opening renaming. -/
def unopen (left right : List String) (gL gR : String → String) (w : String) : String :=
  match left.find? (fun v => gL v = w) with
  | some v => v
  | none =>
      match right.find? (fun v => gR v = w) with
      | some v => v
      | none => w

theorem unopen_left {left right : List String} {gL gR : String → String}
    (inj : ∀ a ∈ left, ∀ b ∈ left, gL a = gL b → a = b) {v : String} (member : v ∈ left) :
    unopen left right gL gR (gL v) = v := by
  unfold unopen
  cases found : left.find? (fun v' => decide (gL v' = gL v)) with
  | none => have h := List.find?_eq_none.mp found v member; simp at h
  | some v' =>
      exact inj v' (List.mem_of_find?_eq_some found) v member (by simpa using List.find?_some found)

theorem unopen_right {left right : List String} {gL gR : String → String}
    (inj : ∀ a ∈ right, ∀ b ∈ right, gR a = gR b → a = b)
    (apart : ∀ a ∈ left, ∀ b ∈ right, gL a ≠ gR b) {w : String} (member : w ∈ right) :
    unopen left right gL gR (gR w) = w := by
  unfold unopen
  cases found : left.find? (fun v' => decide (gL v' = gR w)) with
  | some v' =>
      exact absurd (by simpa using List.find?_some found) (apart v' (List.mem_of_find?_eq_some found) w member)
  | none =>
      cases found' : right.find? (fun v' => decide (gR v' = gR w)) with
      | none => have h := List.find?_eq_none.mp found' w member; simp at h
      | some w' =>
          exact inj w' (List.mem_of_find?_eq_some found') w member (by simpa using List.find?_some found')

/-- Inputs that unify still unify after their variables are renamed apart. -/
theorem unify_opened_exists {t u : Pattern} {bs : Bindings} (principal : Principal t u bs)
    (gL gR : String → String) (injL : ∀ a ∈ pvars t, ∀ b ∈ pvars t, gL a = gL b → a = b)
    (injR : ∀ a ∈ pvars u, ∀ b ∈ pvars u, gR a = gR b → a = b)
    (apart : ∀ a ∈ pvars t, ∀ b ∈ pvars u, gL a ≠ gR b) :
    ∃ σ, unify (rename gL t) (rename gR u) = some σ := by
  apply unify_complete
  let back := unopen (pvars t) (pvars u) gL gR
  refine ⟨fun w => some (psubst bs.lookup (.fvar (back w))), ?_⟩
  rw [psubst_rename, psubst_rename,
    psubst_getD_congr_on (p := t) (τ := bs.lookup) (fun v o => by simp [psubst, back, unopen_left injL o]),
    psubst_getD_congr_on (p := u) (τ := bs.lookup) (fun v o => by simp [psubst, back, unopen_right injR apart o])]
  exact principal.solves

/-! ## Closing depends only on the closed form -/

mutual
/-- Bind the free variables an environment binds, below `depth` guards. -/
def abstractAt (env : List (List String)) (depth : ℕ) : Pattern → Pattern
  | .fvar x =>
      match lookupBound env x with
      | some found => boundCode (found.1 + depth) found.2
      | none => .fvar x
  | .bvar n => .bvar n
  | .apply c args =>
      .apply c (if c = "MFor" then abstractFor env depth args else abstractList env depth args)
  | .lambda nm body => .lambda nm (abstractAt env depth body)
  | .multiLambda n nms body => .multiLambda n nms (abstractAt env depth body)
  | .subst body repl => .subst (abstractAt env depth body) (abstractAt env depth repl)
  | .collection ct elems rest => .collection ct (abstractList env depth elems) rest
def abstractList (env : List (List String)) (depth : ℕ) : List Pattern → List Pattern
  | [] => []
  | p :: ps => abstractAt env depth p :: abstractList env depth ps
def abstractFor (env : List (List String)) (depth : ℕ) : List Pattern → List Pattern
  | [] => []
  | [p] => [abstractAt env depth p]
  | [p, q] => [abstractAt env depth p, abstractAt env depth q]
  | t :: x :: k :: rest =>
      t :: abstractAt env depth x :: abstractAt env (depth + 1) k :: abstractList env depth rest
end

theorem abstractList_eq_map (env : List (List String)) (depth : ℕ) (ps : List Pattern) :
    abstractList env depth ps = ps.map (abstractAt env depth) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [abstractList, ih]

private theorem abstractFor_short (env : List (List String)) (depth : ℕ) (ps : List Pattern)
    (short : ps.length < 3) : abstractFor env depth ps = ps.map (abstractAt env depth) := by
  match ps, short with
  | [], _ => rfl
  | [_], _ => simp [abstractFor]
  | [_, _], _ => simp [abstractFor]

private theorem abstractAt_apply_plain (env : List (List String)) (depth : ℕ)
    {c : String} {args : List Pattern} (plain : c ≠ "MFor" ∨ args.length < 3) :
    abstractAt env depth (.apply c args) = .apply c (args.map (abstractAt env depth)) := by
  simp only [abstractAt, abstractList_eq_map]
  rcases plain with ne | short
  · rw [ite_eq_right ne]
  · split
    · rw [abstractFor_short env depth args short]
    · rfl

private theorem abstractAt_apply_guard (env : List (List String)) (depth : ℕ)
    (t x k : Pattern) (rest : List Pattern) :
    abstractAt env depth (.apply "MFor" (t :: x :: k :: rest)) =
      .apply "MFor" (t :: abstractAt env depth x :: abstractAt env (depth + 1) k ::
        rest.map (abstractAt env depth)) := by
  simp [abstractAt, abstractFor, abstractList_eq_map]

/-- Closing in a longer environment closes in the inner part, then binds the
rest. -/
theorem closeIn_append (p : Pattern) : ∀ inner env : List (List String),
    closeIn (inner ++ env) p = abstractAt env inner.length (closeIn inner p) := by
  refine pattern_guard_ind
    (fun _ _ _ => rfl)
    (fun x inner env => by
      cases hInner : lookupBound inner x with
      | some _ => simp [closeIn, lookupBound_append, hInner, abstractAt, boundCode]
      | none => cases hEnv : lookupBound env x <;> simp [closeIn, lookupBound_append, hInner, hEnv, abstractAt, boundCode])
    (fun c args plain ih inner env => by
      rw [closeIn_apply_plain (inner ++ env) plain, closeIn_apply_plain inner plain,
        abstractAt_apply_plain env inner.length (plain_map _ plain), List.map_map]
      exact congrArg _ (List.map_congr_left fun q mq => ih q mq inner env))
    (fun t x k rest _ ihx ihk ihrest inner env => by
      rw [closeIn_apply_guard (inner ++ env), closeIn_apply_guard inner, abstractAt_apply_guard,
        List.map_map, ihx inner env]
      have step := ihk (frame t :: inner) env
      simp only [List.cons_append, List.length_cons] at step
      rw [step]
      congr 4; exact List.map_congr_left fun q mq => ihrest q mq inner env)
    (fun _ _ ih inner env => by simp [closeIn, abstractAt, ih inner env])
    (fun _ _ _ ih inner env => by simp [closeIn, abstractAt, ih inner env])
    (fun _ _ ihb ihr inner env => by simp [closeIn, abstractAt, ihb inner env, ihr inner env])
    (fun _ _ _ ih inner env => by
      simp only [closeIn, closeList_eq_map, abstractAt, abstractList_eq_map, List.map_map]
      exact congrArg (fun l => Pattern.collection _ l _) (List.map_congr_left fun q mq => ih q mq inner env))
    p

/-- Alpha-equivalent processes close alike in every environment. -/
theorem closeIn_of_alphaEq {p q : Pattern} (alpha : AlphaEq p q) (env : List (List String)) :
    closeIn env p = closeIn env q := by
  have hp := closeIn_append p [] env
  have hq := closeIn_append q [] env
  simp only [List.nil_append, List.length_nil] at hp hq
  rw [hp, hq]
  exact congrArg (abstractAt env 0) alpha

/-- A reflected listener is determined by the alpha class of its process. -/
theorem alphaEq_listener {p q x y : Pattern} (alpha : AlphaEq p q) (channel : AlphaEq x y) :
    AlphaEq (pFor (tProc p) x pZero) (pFor (tProc q) y pZero) := by
  unfold AlphaEq close
  rw [closeIn_pFor, closeIn_pFor]
  have sameFrame : frame (tProc p) = frame (tProc q) := by
    unfold frame; rw [closeIn_tProc, closeIn_tProc]
    exact congrArg (fun r => pvars (tProc r)) alpha
  rw [sameFrame, closeIn_of_alphaEq (show AlphaEq (tProc p) (tProc q) from by
    unfold AlphaEq close; rw [closeIn_tProc, closeIn_tProc]; exact congrArg tProc alpha) _]
  rw [show closeIn [] x = closeIn [] y from channel]

/-! ## Completeness -/

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.MeTTaOperationsComm
  (lookup_eq_none_of_keys)

/-- The manuscript's dot: each bound variable reads the quotation of its value. -/
def dotOf (bs : Bindings) : PSubst := fun x => (bs.lookup x).map nQuote

theorem firstOrder_of_calcTerm (p : Pattern) (inCalc : calcTerm p = true) : firstOrder p = true := by
  refine calcTerm_ind (fun _ => rfl)
    (fun _ _ _ ih => by simp only [firstOrder, firstOrderList_iff]; exact ih)
    (fun _ _ _ ih => by simp only [firstOrder, Option.isNone_none, Bool.true_and, firstOrderList_iff]; exact ih)
    inCalc

theorem stepClosed_par (avoid : List String) (p q : Pattern) :
    stepClosed avoid (par p q) = commClosed avoid p q ++ (stepClosed avoid p).map fun n => par n q := by
  simp [stepClosed, par, pPar]

theorem stepClosed_reflect (avoid : List String) (x p : Pattern) :
    stepClosed avoid (pReflect x p) = (stepClosed avoid p).map fun n => pFor (tProc n) x pZero := by
  simp [stepClosed, pReflect]

theorem pvars_nQuote (p : Pattern) : pvars (nQuote p) = pvars p := by
  simp [nQuote, pvars, pvars.pvarsList]

/-- **COMM completeness on the closing fragment.** -/
theorem commClosed_complete (avoid : List String) (t u x A B : Pattern) (bs : Bindings)
    (principal : Principal t u bs) (admitted : closing t A u B bs)
    (fresh : ∀ z ∈ pvars (close (par (pFor t x A) (pFor u x B))), z ∈ avoid) :
    ∃ Q' ∈ commClosed avoid (close (pFor t x A)) (close (pFor u x B)),
      AlphaEq Q' (par (applyDot bs A) (applyDot bs B)) := by
  obtain ⟨apart, freeT, freeU, calcT, calcU, calcA, calcB, ground⟩ := admitted
  have closeT := closeIn_pFor [] t x A
  have closeU := closeIn_pFor [] u x B
  rw [show close (pFor t x A) = _ from closeT, show close (pFor u x B) = _ from closeU]
  obtain ⟨openT, longT⟩ := opened_pattern avoid 0 t calcT freeT
  obtain ⟨openU, longU⟩ := opened_pattern avoid (codeCount (closeIn [frame t] t)) u calcU freeU
  have frameT : frame t = pvars t := frame_of_guardFree t freeT
  have frameU : frame u = pvars u := frame_of_guardFree u freeU
  let L := freshNames avoid 0 (codeCount (closeIn [frame t] t))
  let R := freshNames avoid (codeCount (closeIn [frame t] t)) (codeCount (closeIn [frame u] u))
  let gL := nameOf L (frame t)
  let gR := nameOf R (frame u)
  have injL : ∀ a ∈ pvars t, ∀ b ∈ pvars t, gL a = gL b → a = b := by
    rw [← frameT]; exact nameOf_injOn (freshNames_nodup _ _ _) longT
  have injR : ∀ a ∈ pvars u, ∀ b ∈ pvars u, gR a = gR b → a = b := by
    rw [← frameU]; exact nameOf_injOn (freshNames_nodup _ _ _) longU
  have inL : ∀ a ∈ pvars t, gL a ∈ L := fun a m => nameOf_mem longT (by rw [frameT]; exact m)
  have inR : ∀ b ∈ pvars u, gR b ∈ R := fun b m => nameOf_mem longU (by rw [frameU]; exact m)
  have apartLR : ∀ a ∈ pvars t, ∀ b ∈ pvars u, gL a ≠ gR b := fun a ha b hb same =>
    freshNames_disjoint (inL a ha) (same ▸ inR b hb)
  obtain ⟨σ, found⟩ := unify_opened_exists principal gL gR injL injR apartLR
  have principalσ := unify_principal found
  let ρ : String → String := fun w => if w ∈ pvars t then gL w else gR w
  have openedPrincipal : Principal (rename ρ t) (rename ρ u) σ := by
    rw [rename_congr (p := t) (g' := gL) (fun w m => by simp [ρ, m]),
      rename_congr (p := u) (g' := gR) (fun w m => by
        have hnt : w ∉ pvars t := fun inT => apart.patterns w inT m
        simp [ρ, hnt])]
    exact principalσ
  let S := completeBindings (pvars (openPattern L (closeIn [frame t] t)) ++
    pvars (openPattern R (closeIn [frame u] u))) σ
  have outsideS : ∀ z, z ∉ L → z ∉ R → S.lookup z = none := by
    intro z notL notR
    have notIn : z ∉ pvars (rename gL t) ++ pvars (rename gR u) := fun member => by
      rw [pvars_rename, pvars_rename] at member
      rcases List.mem_append.mp member with inT | inU
      · obtain ⟨w, wIn, rfl⟩ := List.mem_map.mp inT; exact notL (inL w wIn)
      · obtain ⟨w, wIn, rfl⟩ := List.mem_map.mp inU; exact notR (inR w wIn)
    have hσ : σ.lookup z = none := lookup_eq_none_of_keys principalσ.keys notIn
    simp only [S, lookup_completeBindings, hσ]
    rw [openT, openU]
    exact ite_eq_right notIn
  have freshAvoid : ∀ z ∈ pvars (close (par (pFor t x A) (pFor u x B))), z ∉ L ∧ z ∉ R :=
    fun z o => ⟨fun h => freshNames_fresh h (fresh z o), fun h => freshNames_fresh h (fresh z o)⟩
  have dotBody : ∀ (P_this P_body : Pattern) (N : List String)
      (longN : (frame P_this).length ≤ N.length) (frameEq : frame P_this = pvars P_this)
      (calcBody : calcTerm P_body = true)
      (kept : ∀ v ∈ pvars P_this, v ∉ binders P_body)
      (grounded : ∀ v ∈ pvars P_this, v ∈ pvars P_body →
        (∃ g, bs.lookup v = some g ∧ pvars g = []) ∧ ρ v = nameOf N (frame P_this) v)
      (outsideOther : ∀ v ∈ pvars P_body, v ∉ pvars P_this → v ∉ pvars t ++ pvars u)
      (inRedex : ∀ z ∈ pvars (closeIn [frame P_this] P_body),
        z ∈ pvars (close (par (pFor t x A) (pFor u x B)))),
      psubst (dotOf S) (openWith N (closeIn [frame P_this] P_body)) = close (applyDot bs P_body) := by
    intro P_this P_body N longN frameEq calcBody kept grounded outsideOther inRedex
    rw [applyDot_eq bs P_body (firstOrder_of_calcTerm P_body calcBody)]
    have h := psubst_open_closeIn N (frame P_this) longN (dotOf bs) (dotOf S) P_body calcBody
      (by rw [frameEq]; exact kept) [] (by simp)
      (fun v occurs member => by
        rw [frameEq] at member
        obtain ⟨⟨g, lookupV, closedG⟩, ρv⟩ := grounded v member occurs
        refine ⟨nQuote g, by simp [dotOf, lookupV], by rw [pvars_nQuote, closedG], ?_⟩
        have agree := principal_agree principal ρ openedPrincipal lookupV closedG
        rw [ρv] at agree
        show (S.lookup _).map nQuote = some (nQuote g)
        rw [lookup_completeBindings, agree]; rfl)
      (fun v occurs notFrame => by
        rw [frameEq] at notFrame
        show (bs.lookup v).map nQuote = none
        rw [lookup_eq_none_of_keys (x := v) principal.keys (outsideOther v occurs notFrame)]; rfl)
      (fun z occurs => by
        have both := freshAvoid z (inRedex z (by simpa using occurs))
        simp [dotOf, outsideS z both.1 both.2])
    simp only [List.length_nil, List.nil_append] at h
    exact h
  have bodyA := dotBody t A L longT frameT calcA apart.leftKept
    (fun v mv ma => ⟨ground v (List.mem_append_left _ mv) (List.mem_append_left _ ma),
      by simp [ρ, mv, gL]⟩)
    (fun v ma nt => by
      have nu : v ∉ pvars u := fun h => apart.rightOutside v h ma
      simp [nt, nu])
    (fun z oz => mem_pvars_close_redex (.inl oz))
  have bodyB := dotBody u B R longU frameU calcB apart.rightKept
    (fun v mv mb => ⟨ground v (List.mem_append_right _ mv) (List.mem_append_right _ mb), by
      have nt : v ∉ pvars t := fun h => apart.patterns v h mv
      simp [ρ, nt, gR]⟩)
    (fun v mb nu => by
      have nt : v ∉ pvars t := fun h => apart.leftOutside v h mb
      simp [nu, nt])
    (fun z oz => mem_pvars_close_redex (.inr oz))
  refine ⟨par (applyDot S (openWith L (closeIn [frame t] A))) (applyDot S (openWith R (closeIn [frame u] B))),
    ?_, ?_⟩
  · have found' : unify (openPattern (freshNames avoid 0 (codeCount (closeIn [frame t] t)))
        (closeIn [frame t] t)) (openPattern (freshNames avoid (codeCount (closeIn [frame t] t))
        (codeCount (closeIn [frame u] u))) (closeIn [frame u] u)) = some σ := by
      rw [openT, openU]; exact found
    simp [commClosed, asGuard_pFor, guardFree_closeIn, freeT, freeU, found']
    rfl
  · have target : par (applyDot S (openWith L (closeIn [frame t] A)))
        (applyDot S (openWith R (closeIn [frame u] B))) = close (par (applyDot bs A) (applyDot bs B)) := by
      rw [applyDot_eq S _ (firstOrder_openWith L (firstOrder_closeIn A calcA _)),
        applyDot_eq S _ (firstOrder_openWith R (firstOrder_closeIn B calcB _))]
      unfold close; rw [closeIn_par]; exact congrArg₂ par bodyA bodyB
    unfold AlphaEq; rw [target, close_close]

/-- **Completeness on the closing fragment.** Every relational step whose COMM
instances are closing is matched, up to alpha, by a step of the closed form,
for any avoidance list containing its free names. -/
theorem stepClosed_complete {P Q : Pattern} (step : Step closing P Q) :
    ∀ avoid : List String, (∀ z ∈ pvars (close P), z ∈ avoid) →
      ∃ Q' ∈ stepClosed avoid (close P), AlphaEq Q' Q := by
  induction step with
  | comm t u x A B bs principal admitted =>
      intro avoid fresh
      obtain ⟨Q', member, alpha⟩ := commClosed_complete avoid t u x A B bs principal admitted fresh
      refine ⟨Q', ?_, alpha⟩
      unfold close
      rw [closeIn_par, stepClosed_par]
      exact List.mem_append_left _ member
  | parallel R _ ih =>
      intro avoid fresh
      obtain ⟨Q₁, member, alpha⟩ := ih avoid fun z occurs => fresh z (by
        unfold close; rw [closeIn_par, pvars_par]; exact List.mem_append_left _ occurs)
      refine ⟨par Q₁ (close R), ?_, AlphaEq.par alpha (alphaEq_close R)⟩
      unfold close at member ⊢
      rw [closeIn_par, stepClosed_par]
      exact List.mem_append_right _ (List.mem_map_of_mem member)
  | congruence before _ after ih =>
      intro avoid fresh
      have same : close _ = close _ := before
      obtain ⟨Q₁, member, alpha⟩ := ih avoid (by rw [← same]; exact fresh)
      exact ⟨Q₁, by rw [same]; exact member, alpha.trans after⟩
  | reflect x _ ih =>
      intro avoid fresh
      obtain ⟨Q₁, member, alpha⟩ := ih avoid fun z occurs => fresh z (by
        unfold close; rw [closeIn_pReflect, pvars_pReflect]; exact List.mem_append_right _ occurs)
      refine ⟨pFor (tProc Q₁) (close x) pZero, ?_, alphaEq_listener alpha (alphaEq_close x)⟩
      unfold close at member ⊢
      rw [closeIn_pReflect, stepClosed_reflect]
      exact List.mem_map_of_mem member

/-- **Completeness of the corrected executable step** on the closing fragment. -/
theorem cstep_complete {P Q : Pattern} (step : Step closing P Q) : ∃ Q' ∈ cstep P, AlphaEq Q' Q :=
  stepClosed_complete step (pvars (close P)) fun _ occurs => occurs

/-- Soundness and completeness together: on the closing fragment the corrected
step computes, up to alpha, exactly the relational reducts. -/
theorem cstep_adequate {P Q : Pattern} (inCalc : calcTerm P = true) :
    (Step closing P Q → ∃ Q' ∈ cstep P, AlphaEq Q' Q) ∧
      ((∃ Q' ∈ cstep P, AlphaEq Q' Q) → Step conventional P Q) :=
  ⟨cstep_complete, fun ⟨_, member, alpha⟩ =>
    Step.congruence (AlphaEq.refl P) (cstep_sound inCalc member) alpha⟩

end Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.Corrected
