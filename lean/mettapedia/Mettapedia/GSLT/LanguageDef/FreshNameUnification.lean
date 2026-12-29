module

public import Mathlib.Logic.Relation
public import Mettapedia.GSLT.LanguageDef.NamedFreeContext
public import Mettapedia.OSLF.MeTTaIL.NameSubstitutionLaws
public import Mettapedia.OSLF.MeTTaIL.Substitution

/-!
# Fresh-Name Pattern Abstraction and Unification by Fresh Names

This module develops the general theory of fresh-name pattern abstraction and
fresh-name unification over locally nameless `Pattern` syntax, independently of
any specific language definition.

## Contents

1. **Nominal fresh-pattern uniqueness**: closing one fresh free name
   (`closeFVar`) or a duplicate-free list of fresh free names (`closeNames`) is
   the unique locally-closed fresh abstraction whose opening recovers a given
   locally-closed pattern.
2. **Capture-avoiding free-name substitution and simultaneous swap**:
   opening a fresh abstraction with an arbitrary locally-closed term implements
   exact capture-avoiding free-name substitution (`substFVar`), and multi-name
   opening (`openNamesWith`) implements simultaneous substitution (`substMany`),
   including simultaneous name swapping (`swapNames`) across arbitrary nested
   binders.
3. **The fresh-name unification calculus**: a four-rule rewrite system
   (`delete`, `decompose`, `orient`, `elim`) over equation-plus-continuation
   goals `EqGoal`, where `elim` instantiates the continuation directly via
   `openBVar 0 t (closeFVar 0 n _)` guarded by freshness `n ∉ freeVars t`.
   We prove step soundness, unifier preservation, idempotent MGU construction
   with continuation factoring, failure completeness (occurs check, constructor
   clash, arity mismatch), strong normalization via a lexicographic measure,
   and total completeness for first-order equations over arbitrary locally
   closed continuations.
4. **Kernel-checked positive and negative controls**.
-/

@[expose] public section

namespace Mettapedia.GSLT.LanguageDef.FreshNameUnification

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Substitution
open Mettapedia.GSLT.LanguageDef.NamedFreeContext

set_option autoImplicit false

/-! ## Section 1: Nominal Fresh-Pattern Uniqueness -/

/-- Closing a list of names removes precisely those names from `freeVars`. -/
theorem freeVars_closeNames_iff (u : Pattern) (d : Nat) (ns : List String) (x : String) :
    x ∈ freeVars (closeNames d ns u) ↔ x ∉ ns ∧ x ∈ freeVars u := by
  induction ns generalizing d u with
  | nil => simp [closeNames]
  | cons m rest ih =>
      simp only [closeNames, ih (closeFVar d m u) (d + 1), freeVars_closeFVar_iff,
        List.mem_cons, not_or]
      constructor
      · rintro ⟨hrest, hne, hu⟩
        exact ⟨⟨hne, hrest⟩, hu⟩
      · rintro ⟨⟨hne, hrest⟩, hu⟩
        exact ⟨hrest, hne, hu⟩

/-- Any fresh pattern that opens at `n` to `u` must equal `closeFVar d n u`. -/
theorem eq_closeFVar_of_fresh_open {d : Nat} {n : String} {g u : Pattern}
    (hfresh : n ∉ freeVars g) (hopen : openBVar d (.fvar n) g = u) :
    g = closeFVar d n u := by
  rw [← hopen, close_open_id d n g hfresh]

/-- **Single-name unique fresh abstraction**: for every locally-closed pattern `u`
at depth `d`, `closeFVar d n u` is the unique depth-`(d + 1)` pattern fresh for `n`
that opens at `.fvar n` to `u`. -/
theorem existsUnique_fresh_abstraction_one (d : Nat) (n : String) (u : Pattern)
    (hlc : lc_at d u = true) :
    ∃! g, lc_at (d + 1) g = true ∧ n ∉ freeVars g ∧ openBVar d (.fvar n) g = u := by
  refine ⟨closeFVar d n u, ?_, ?_⟩
  · refine ⟨lc_at_closeFVar hlc, ?_, open_close_id d n u hlc⟩
    intro hmem
    exact ((freeVars_closeFVar_iff u d n n).mp hmem).1 rfl
  · rintro g ⟨_, hfresh, hopen⟩
    exact eq_closeFVar_of_fresh_open hfresh hopen

/-- Any pattern fresh for all distinct names `ns` that opens at `ns` to `u`
must equal `closeNames d ns u`. -/
theorem eq_closeNames_of_fresh_open {d : Nat} {ns : List String} {g u : Pattern}
    (hnodup : ns.Nodup) (hfresh : ∀ n ∈ ns, n ∉ freeVars g)
    (hopen : openNames d ns g = u) :
    g = closeNames d ns u := by
  rw [← hopen, closeNames_openNames d ns g hnodup hfresh]

/-- **Multi-name unique fresh abstraction**: for every duplicate-free name list `ns`
and depth-`d` locally-closed pattern `u`, `closeNames d ns u` is the unique
depth-`(d + ns.length)` pattern fresh for `ns` that opens at `ns` to `u`. -/
theorem existsUnique_fresh_abstraction (d : Nat) (ns : List String) (u : Pattern)
    (hnodup : ns.Nodup) (hlc : lc_at d u = true) :
    ∃! g, lc_at (d + ns.length) g = true ∧
      (∀ n ∈ ns, n ∉ freeVars g) ∧ openNames d ns g = u := by
  refine ⟨closeNames d ns u, ?_, ?_⟩
  · refine ⟨closeNames_scoped d ns u hlc, ?_, openNames_closeNames d ns u hlc⟩
    intro n hn hmem
    exact ((freeVars_closeNames_iff u d ns n).mp hmem).1 hn
  · rintro g ⟨_, hfresh, hopen⟩
    exact eq_closeNames_of_fresh_open hnodup hfresh hopen

/-! ## Section 2: Capture-Avoiding Free-Name Substitution & Simultaneous Swap -/

mutual
  /-- Structural free-name substitution replacing `.fvar n` with `t`, preserving
  all constructors and bound indices and traversing under all binders and
  explicit substitution nodes. -/
  def substFVar (n : String) (t : Pattern) : Pattern → Pattern
    | .bvar k => .bvar k
    | .fvar x => if x == n then t else .fvar x
    | .apply c args => .apply c (substFVarList n t args)
    | .lambda nm body => .lambda nm (substFVar n t body)
    | .multiLambda k nms body => .multiLambda k nms (substFVar n t body)
    | .subst body repl => .subst (substFVar n t body) (substFVar n t repl)
    | .collection ct elems rest => .collection ct (substFVarList n t elems) rest

  /-- Elementwise structural free-name substitution on a list of patterns. -/
  def substFVarList (n : String) (t : Pattern) : List Pattern → List Pattern
    | [] => []
    | p :: ps => substFVar n t p :: substFVarList n t ps
end

@[simp] theorem substFVarList_eq_map (n : String) (t : Pattern) :
    ∀ ps : List Pattern, substFVarList n t ps = ps.map (substFVar n t)
  | [] => rfl
  | p :: ps => by simp only [substFVarList, List.map_cons, substFVarList_eq_map n t ps]

/-- **Single-name substitution via fresh abstraction**: closing `n` at depth `d`
and opening with `t` coincides with structural free-name substitution
`substFVar n t u`, including under arbitrary nested binders. -/
theorem openBVar_closeFVar_eq_substFVar (d : Nat) (n : String) (t u : Pattern)
    (hlc : lc_at d u = true) :
    openBVar d t (closeFVar d n u) = substFVar n t u := by
  induction u using Pattern.inductionOn generalizing d with
  | hbvar k =>
      simp only [lc_at, decide_eq_true_eq] at hlc
      have hne : (k == d) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_lt hlc)
      simp only [closeFVar, openBVar, hne, Bool.false_eq_true, ↓reduceIte, substFVar]
  | hfvar x =>
      by_cases hxn : x = n
      · subst hxn
        simp only [closeFVar, beq_self_eq_true, ↓reduceIte, openBVar, substFVar]
      · have hbeq : (x == n) = false := beq_eq_false_iff_ne.mpr hxn
        simp only [closeFVar, hbeq, Bool.false_eq_true, ↓reduceIte, openBVar, substFVar]
  | happly c args ih =>
      simp only [lc_at] at hlc
      simp only [closeFVar, openBVar, substFVar, substFVarList_eq_map, List.map_map]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact ih a ha d (lc_at_list_mem hlc ha)
  | hlambda nm body ih =>
      simp only [lc_at] at hlc
      simp only [closeFVar, openBVar, substFVar]
      exact congrArg (Pattern.lambda nm) (ih (d + 1) hlc)
  | hmultiLambda k nms body ih =>
      simp only [lc_at] at hlc
      simp only [closeFVar, openBVar, substFVar]
      exact congrArg (Pattern.multiLambda k nms) (ih (d + k) hlc)
  | hsubst body repl ihBody ihRepl =>
      simp only [lc_at, Bool.and_eq_true] at hlc
      simp only [closeFVar, openBVar, substFVar]
      exact congrArg₂ Pattern.subst (ihBody (d + 1) hlc.1) (ihRepl d hlc.2)
  | hcollection ct elems rest ih =>
      simp only [lc_at] at hlc
      simp only [closeFVar, openBVar, substFVar, substFVarList_eq_map, List.map_map]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact ih a ha d (lc_at_list_mem hlc ha)

/-- Substituting a closed term (`lc_at 0 t = true`) preserves local closure at
every depth `d` (capture-avoidance across arbitrary enclosing binders). -/
theorem lc_at_substFVar {d : Nat} {n : String} {t u : Pattern}
    (hlc_t : lc_at 0 t = true) (hlc_u : lc_at d u = true) :
    lc_at d (substFVar n t u) = true := by
  rw [← openBVar_closeFVar_eq_substFVar d n t u hlc_u]
  exact lc_at_openBVar_result (lc_at_closeFVar hlc_u) (lc_at_mono hlc_t (Nat.zero_le d))

/-- Helper: mapping a function that fixes every list element is the identity. -/
private theorem list_map_eq_self {α : Type*} {f : α → α} {l : List α}
    (h : ∀ a ∈ l, f a = a) : l.map f = l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      rw [List.map_cons, h a List.mem_cons_self,
        ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- Substituting for a fresh variable leaves the pattern unchanged. -/
theorem substFVar_fresh (n : String) (t u : Pattern) (hfresh : n ∉ freeVars u) :
    substFVar n t u = u := by
  induction u using Pattern.inductionOn with
  | hbvar _ => rfl
  | hfvar x =>
      simp only [freeVars, List.mem_singleton] at hfresh
      have hne : x ≠ n := fun h => hfresh h.symm
      simp only [substFVar, beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte]
  | happly c args ih =>
      simp only [freeVars] at hfresh
      simp only [substFVar, substFVarList_eq_map]
      congr 1
      exact list_map_eq_self fun a ha =>
        ih a ha (fun hmem => hfresh (List.mem_flatMap.mpr ⟨a, ha, hmem⟩))
  | hlambda nm body ih =>
      simp only [freeVars] at hfresh
      simp only [substFVar]
      exact congrArg (Pattern.lambda nm) (ih hfresh)
  | hmultiLambda k nms body ih =>
      simp only [freeVars] at hfresh
      simp only [substFVar]
      exact congrArg (Pattern.multiLambda k nms) (ih hfresh)
  | hsubst body repl ihBody ihRepl =>
      simp only [freeVars, List.mem_append, not_or] at hfresh
      simp only [substFVar]
      exact congrArg₂ Pattern.subst (ihBody hfresh.1) (ihRepl hfresh.2)
  | hcollection ct elems rest ih =>
      simp only [freeVars] at hfresh
      simp only [substFVar, substFVarList_eq_map]
      congr 1
      exact list_map_eq_self fun a ha =>
        ih a ha (fun hmem => hfresh (List.mem_flatMap.mpr ⟨a, ha, hmem⟩))

/-- Substituting a variable for itself is the identity. -/
theorem substFVar_self (n : String) (u : Pattern) : substFVar n (.fvar n) u = u := by
  induction u using Pattern.inductionOn with
  | hbvar _ => rfl
  | hfvar x =>
      by_cases h : x = n
      · subst h; simp [substFVar]
      · simp [substFVar, beq_eq_false_iff_ne.mpr h]
  | happly c args ih =>
      simp only [substFVar, substFVarList_eq_map]
      congr 1
      exact list_map_eq_self fun a ha => ih a ha
  | hlambda nm body ih => simp only [substFVar, ih]
  | hmultiLambda k nms body ih => simp only [substFVar, ih]
  | hsubst body repl ihBody ihRepl => simp only [substFVar, ihBody, ihRepl]
  | hcollection ct elems rest ih =>
      simp only [substFVar, substFVarList_eq_map]
      congr 1
      exact list_map_eq_self fun a ha => ih a ha

/-- Every free variable of `substFVar n t u` is either a non-`n` free variable
of `u` or a free variable of `t` (when `n` occurs in `u`). -/
theorem freeVars_substFVar_subset {n x : String} {t u : Pattern}
    (hx : x ∈ freeVars (substFVar n t u)) :
    (x ≠ n ∧ x ∈ freeVars u) ∨ (n ∈ freeVars u ∧ x ∈ freeVars t) := by
  induction u using Pattern.inductionOn with
  | hbvar _ => simp [substFVar, freeVars] at hx
  | hfvar y =>
      by_cases hyn : y = n
      · subst hyn
        simp only [substFVar, beq_self_eq_true, ↓reduceIte] at hx
        exact Or.inr ⟨by simp [freeVars], hx⟩
      · simp only [substFVar, beq_eq_false_iff_ne.mpr hyn, Bool.false_eq_true, ↓reduceIte,
          freeVars, List.mem_singleton] at hx
        subst hx
        exact Or.inl ⟨hyn, by simp [freeVars]⟩
  | happly c args ih =>
      simp only [substFVar, substFVarList_eq_map, freeVars, List.flatMap_map,
        List.mem_flatMap] at hx
      simp only [freeVars]
      rcases hx with ⟨a, ha, hxa⟩
      rcases ih a ha hxa with ⟨hne, hmem⟩ | ⟨hn, ht⟩
      · exact Or.inl ⟨hne, List.mem_flatMap.mpr ⟨a, ha, hmem⟩⟩
      · exact Or.inr ⟨List.mem_flatMap.mpr ⟨a, ha, hn⟩, ht⟩
  | hlambda _ body ih =>
      simp only [substFVar, freeVars] at hx ⊢
      exact ih hx
  | hmultiLambda _ _ body ih =>
      simp only [substFVar, freeVars] at hx ⊢
      exact ih hx
  | hsubst body repl ihBody ihRepl =>
      simp only [substFVar, freeVars, List.mem_append] at hx ⊢
      rcases hx with hbody | hrepl
      · rcases ihBody hbody with ⟨hne, hmem⟩ | ⟨hn, ht⟩
        · exact Or.inl ⟨hne, Or.inl hmem⟩
        · exact Or.inr ⟨Or.inl hn, ht⟩
      · rcases ihRepl hrepl with ⟨hne, hmem⟩ | ⟨hn, ht⟩
        · exact Or.inl ⟨hne, Or.inr hmem⟩
        · exact Or.inr ⟨Or.inr hn, ht⟩
  | hcollection _ elems _ ih =>
      simp only [substFVar, substFVarList_eq_map, freeVars, List.flatMap_map,
        List.mem_flatMap] at hx
      simp only [freeVars]
      rcases hx with ⟨a, ha, hxa⟩
      rcases ih a ha hxa with ⟨hne, hmem⟩ | ⟨hn, ht⟩
      · exact Or.inl ⟨hne, List.mem_flatMap.mpr ⟨a, ha, hmem⟩⟩
      · exact Or.inr ⟨List.mem_flatMap.mpr ⟨a, ha, hn⟩, ht⟩

/-- Opening consecutive bound slots `depth, depth + 1, ...` with a list of
replacement patterns in reverse closure order. -/
def openNamesWith (depth : Nat) : List Pattern → Pattern → Pattern
  | [], pattern => pattern
  | term :: rest, pattern =>
      openBVar depth term (openNamesWith (depth + 1) rest pattern)

/-- Opening with `.fvar` wrappers is `NamedFreeContext.openNames`. -/
theorem openNamesWith_fvars (depth : Nat) (ns : List String) (pattern : Pattern) :
    openNamesWith depth (ns.map Pattern.fvar) pattern = openNames depth ns pattern := by
  induction ns generalizing depth with
  | nil => rfl
  | cons n rest ih =>
      simp only [List.map_cons, openNamesWith, openNames, ih (depth + 1)]

/-- Association-list lookup for simultaneous free-name substitution. -/
def lookupSubst : List (String × Pattern) → String → Option Pattern
  | [], _ => none
  | (k, v) :: rest, x => if x == k then some v else lookupSubst rest x

/-- Any value returned by `lookupSubst` appears in the association list. -/
theorem mem_of_lookupSubst_eq_some {env : List (String × Pattern)} {x : String} {v : Pattern}
    (h : lookupSubst env x = some v) : (x, v) ∈ env := by
  induction env with
  | nil => cases h
  | cons entry rest ih =>
      rcases entry with ⟨k, w⟩
      simp only [lookupSubst] at h
      by_cases hxk : x = k
      · subst hxk
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact List.mem_cons_self
      · simp only [beq_eq_false_iff_ne.mpr hxk, Bool.false_eq_true, ↓reduceIte] at h
        exact List.mem_cons_of_mem _ (ih h)

mutual
  /-- Simultaneous structural free-name substitution from an association list. -/
  def substMany (env : List (String × Pattern)) : Pattern → Pattern
    | .bvar k => .bvar k
    | .fvar x =>
        match lookupSubst env x with
        | some v => v
        | none => .fvar x
    | .apply c args => .apply c (substManyList env args)
    | .lambda nm body => .lambda nm (substMany env body)
    | .multiLambda k nms body => .multiLambda k nms (substMany env body)
    | .subst body repl => .subst (substMany env body) (substMany env repl)
    | .collection ct elems rest => .collection ct (substManyList env elems) rest

  /-- Elementwise simultaneous structural free-name substitution on lists. -/
  def substManyList (env : List (String × Pattern)) : List Pattern → List Pattern
    | [] => []
    | p :: ps => substMany env p :: substManyList env ps
end

@[simp] theorem substManyList_eq_map (env : List (String × Pattern)) :
    ∀ ps : List Pattern, substManyList env ps = ps.map (substMany env)
  | [] => rfl
  | p :: ps => by simp only [substManyList, List.map_cons, substManyList_eq_map env ps]

/-- Empty simultaneous substitution is the identity. -/
theorem substMany_nil (u : Pattern) : substMany [] u = u := by
  induction u using Pattern.inductionOn with
  | hbvar _ => rfl
  | hfvar _ => rfl
  | happly c args ih =>
      simp only [substMany, substManyList_eq_map]
      congr 1
      exact list_map_eq_self fun a ha => ih a ha
  | hlambda nm body ih => simp only [substMany, ih]
  | hmultiLambda k nms body ih => simp only [substMany, ih]
  | hsubst body repl ihBody ihRepl => simp only [substMany, ihBody, ihRepl]
  | hcollection ct elems rest ih =>
      simp only [substMany, substManyList_eq_map]
      congr 1
      exact list_map_eq_self fun a ha => ih a ha

/-- Extending simultaneous substitution at the front matches closing `n` first,
applying the tail substitution, and opening slot `d` with `t`. -/
private theorem openBVar_substMany_closeFVar (d : Nat) (n : String) (t : Pattern)
    (env : List (String × Pattern)) (u : Pattern)
    (henv : ∀ p ∈ env, lc_at d p.2 = true) (hlc : lc_at d u = true) :
    openBVar d t (substMany env (closeFVar d n u)) = substMany ((n, t) :: env) u := by
  induction u using Pattern.inductionOn generalizing d with
  | hbvar k =>
      simp only [lc_at, decide_eq_true_eq] at hlc
      have hne : (k == d) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_lt hlc)
      simp only [closeFVar, substMany, openBVar, hne, Bool.false_eq_true, ↓reduceIte]
  | hfvar y =>
      by_cases hyn : y = n
      · subst hyn
        simp only [closeFVar, beq_self_eq_true, ↓reduceIte, substMany, openBVar, lookupSubst]
      · have hbeq : (y == n) = false := beq_eq_false_iff_ne.mpr hyn
        simp only [closeFVar, hbeq, Bool.false_eq_true, ↓reduceIte, substMany, lookupSubst]
        cases hlook : lookupSubst env y with
        | none => simp only [openBVar]
        | some v =>
            have hmem : (y, v) ∈ env := mem_of_lookupSubst_eq_some hlook
            exact openBVar_lc_at d t v (henv (y, v) hmem)
  | happly c args ih =>
      simp only [lc_at] at hlc
      simp only [closeFVar, substMany, substManyList_eq_map, openBVar, List.map_map]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact ih a ha d henv (lc_at_list_mem hlc ha)
  | hlambda nm body ih =>
      simp only [lc_at] at hlc
      simp only [closeFVar, substMany, openBVar]
      exact congrArg (Pattern.lambda nm)
        (ih (d + 1) (fun p hp => lc_at_mono (henv p hp) (Nat.le_add_right d 1)) hlc)
  | hmultiLambda k nms body ih =>
      simp only [lc_at] at hlc
      simp only [closeFVar, substMany, openBVar]
      exact congrArg (Pattern.multiLambda k nms)
        (ih (d + k) (fun p hp => lc_at_mono (henv p hp) (Nat.le_add_right d k)) hlc)
  | hsubst body repl ihBody ihRepl =>
      simp only [lc_at, Bool.and_eq_true] at hlc
      simp only [closeFVar, substMany, openBVar]
      exact congrArg₂ Pattern.subst
        (ihBody (d + 1) (fun p hp => lc_at_mono (henv p hp) (Nat.le_add_right d 1)) hlc.1)
        (ihRepl d henv hlc.2)
  | hcollection ct elems rest ih =>
      simp only [lc_at] at hlc
      simp only [closeFVar, substMany, substManyList_eq_map, openBVar, List.map_map]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact ih a ha d henv (lc_at_list_mem hlc ha)

/-- **Simultaneous multi-name substitution via fresh abstraction**: closing `ns`
and opening with closed terms `ts` of matching length equals simultaneous
substitution `substMany (ns.zip ts)`. (Shadowing is left-to-right even without
`ns.Nodup`; when `ns.Nodup` holds, `closeNames d ns u` is furthermore unique by
`existsUnique_fresh_abstraction`.) -/
theorem openNamesWith_closeNames_eq_substAll (d : Nat) (ns : List String)
    (ts : List Pattern) (u : Pattern)
    (hlen : ns.length = ts.length)
    (hts : ∀ t ∈ ts, lc_at 0 t = true)
    (hlc : lc_at d u = true) :
    openNamesWith d ts (closeNames d ns u) = substMany (ns.zip ts) u := by
  induction ns generalizing d ts u with
  | nil =>
      cases ts with
      | nil =>
          simp only [closeNames, openNamesWith, List.zip_nil_left, substMany_nil]
      | cons _ _ =>
          simp at hlen
  | cons n rest ih =>
      cases ts with
      | nil => simp at hlen
      | cons t ts' =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          have hts' : ∀ s ∈ ts', lc_at 0 s = true := fun s hs =>
            hts s (List.mem_cons_of_mem _ hs)
          simp only [closeNames, openNamesWith]
          rw [ih (d + 1) ts' (closeFVar d n u) hlen hts' (lc_at_closeFVar hlc)]
          have henv : ∀ p ∈ rest.zip ts', lc_at d p.2 = true := by
            intro p hp
            exact lc_at_mono (hts' p.2 (List.of_mem_zip hp).2) (Nat.zero_le d)
          simpa only [List.zip_cons_cons] using
            openBVar_substMany_closeFVar d n t (rest.zip ts') u henv hlc

/-- Simultaneous swap of two free names everywhere in a pattern (including under
arbitrary binders). -/
def swapNames (n m : String) : Pattern → Pattern :=
  substMany [(n, .fvar m), (m, .fvar n)]

/-- **Simultaneous fresh swap**: closing `[n, m]` and opening with `[.fvar m, .fvar n]`
simultaneously exchanges `n` and `m` everywhere in `u`, including under binders. -/
theorem fresh_swap_eq_simultaneous_swap (d : Nat) (n m : String) (u : Pattern)
    (hlc : lc_at d u = true) :
    openNamesWith d [.fvar m, .fvar n] (closeNames d [n, m] u) = swapNames n m u := by
  have hts : ∀ t ∈ ([.fvar m, .fvar n] : List Pattern), lc_at 0 t = true := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · rfl
    · rcases List.mem_cons.mp ht with rfl | ht
      · rfl
      · cases ht
  simpa only [swapNames, List.zip_cons_cons, List.zip_nil_left] using
    openNamesWith_closeNames_eq_substAll d [n, m] [.fvar m, .fvar n] u rfl hts hlc

/-- `swapNames n m` is an involution on every pattern. -/
theorem swapNames_involutive (n m : String) (u : Pattern) :
    swapNames n m (swapNames n m u) = u := by
  induction u using Pattern.inductionOn with
  | hbvar _ => rfl
  | hfvar x =>
      by_cases hxn : x = n
      · subst hxn
        by_cases hnm : m = x
        · subst hnm
          simp [swapNames, substMany, lookupSubst]
        · simp [swapNames, substMany, lookupSubst, beq_eq_false_iff_ne.mpr hnm]
      · by_cases hxm : x = m
        · subst hxm
          simp [swapNames, substMany, lookupSubst, beq_eq_false_iff_ne.mpr hxn]
        · simp [swapNames, substMany, lookupSubst, beq_eq_false_iff_ne.mpr hxn,
            beq_eq_false_iff_ne.mpr hxm]
  | happly c args ih =>
      simp only [swapNames, substMany, substManyList_eq_map, List.map_map]
      congr 1
      exact list_map_eq_self fun a ha => ih a ha
  | hlambda nm body ih => simp only [swapNames, substMany] at ih ⊢; exact congrArg _ ih
  | hmultiLambda k nms body ih => simp only [swapNames, substMany] at ih ⊢; exact congrArg _ ih
  | hsubst body repl ihBody ihRepl =>
      simp only [swapNames, substMany] at ihBody ihRepl ⊢
      exact congrArg₂ Pattern.subst ihBody ihRepl
  | hcollection ct elems rest ih =>
      simp only [swapNames, substMany, substManyList_eq_map, List.map_map]
      congr 1
      exact list_map_eq_self fun a ha => ih a ha

/-! ## Section 3: First-Order Terms, Valuations, and Unification Algebra -/

/-- First-order rigid patterns: free variables and constructor applications
built inductively over first-order terms. -/
inductive IsFOTerm : Pattern → Prop where
  | fvar (x : String) : IsFOTerm (.fvar x)
  | apply (c : String) (args : List Pattern)
      (hargs : ∀ a ∈ args, IsFOTerm a) : IsFOTerm (.apply c args)

/-- Every first-order term is locally closed at depth `0`. -/
theorem IsFOTerm.lc_at_zero {t : Pattern} (ht : IsFOTerm t) : lc_at 0 t = true := by
  induction ht with
  | fvar _ => rfl
  | apply _ _ _ ih =>
      simp only [lc_at]
      exact lc_at_list_of_forall fun a ha => ih a ha

/-- First-order terms are closed under free-name substitution by a first-order term. -/
theorem IsFOTerm.substFVar_closed {n : String} {t u : Pattern}
    (ht : IsFOTerm t) (hu : IsFOTerm u) : IsFOTerm (substFVar n t u) := by
  induction hu with
  | fvar x =>
      by_cases hxn : x = n
      · subst hxn; simp only [substFVar, beq_self_eq_true, ↓reduceIte]; exact ht
      · simp only [substFVar, beq_eq_false_iff_ne.mpr hxn, Bool.false_eq_true, ↓reduceIte]
        exact IsFOTerm.fvar x
  | apply c args _ ih =>
      simp only [substFVar, substFVarList_eq_map]
      refine IsFOTerm.apply c _ ?_
      intro a ha
      rcases List.mem_map.mp ha with ⟨b, hb, rfl⟩
      exact ih b hb

/-- An equation list is first-order when every side of every equation is an `IsFOTerm`. -/
def IsFOEqs (eqs : List (Pattern × Pattern)) : Prop :=
  ∀ p ∈ eqs, IsFOTerm p.1 ∧ IsFOTerm p.2

/-- Total valuation mapping every free variable name to a `Pattern`. -/
abbrev Val := String → Pattern

/-- Identity valuation. -/
def idVal : Val := Pattern.fvar

/-- Single-variable valuation mapping `n` to `t` and every other variable to itself. -/
def singleVal (n : String) (t : Pattern) : Val :=
  fun x => if x == n then t else .fvar x

mutual
  /-- Homomorphic extension of a valuation `σ : Val` to all `Pattern`s
  (traversing under all binders and explicit substitutions without capture). -/
  def applyVal (σ : Val) : Pattern → Pattern
    | .bvar k => .bvar k
    | .fvar x => σ x
    | .apply c args => .apply c (applyValList σ args)
    | .lambda nm body => .lambda nm (applyVal σ body)
    | .multiLambda k nms body => .multiLambda k nms (applyVal σ body)
    | .subst body repl => .subst (applyVal σ body) (applyVal σ repl)
    | .collection ct elems rest => .collection ct (applyValList σ elems) rest

  /-- Elementwise valuation application on lists. -/
  def applyValList (σ : Val) : List Pattern → List Pattern
    | [] => []
    | p :: ps => applyVal σ p :: applyValList σ ps
end

@[simp] theorem applyValList_eq_map (σ : Val) :
    ∀ ps : List Pattern, applyValList σ ps = ps.map (applyVal σ)
  | [] => rfl
  | p :: ps => by simp only [applyValList, List.map_cons, applyValList_eq_map σ ps]

/-- Composition of valuations: `(compVal σ τ) x = applyVal σ (τ x)`. -/
def compVal (σ τ : Val) : Val :=
  fun x => applyVal σ (τ x)

/-- Applying the identity valuation is the identity on all patterns. -/
theorem applyVal_id (p : Pattern) : applyVal idVal p = p := by
  induction p using Pattern.inductionOn with
  | hbvar _ => rfl
  | hfvar _ => rfl
  | happly c args ih =>
      simp only [applyVal, applyValList_eq_map]
      congr 1
      exact list_map_eq_self fun a ha => ih a ha
  | hlambda nm body ih => simp only [applyVal, ih]
  | hmultiLambda k nms body ih => simp only [applyVal, ih]
  | hsubst body repl ihBody ihRepl => simp only [applyVal, ihBody, ihRepl]
  | hcollection ct elems rest ih =>
      simp only [applyVal, applyValList_eq_map]
      congr 1
      exact list_map_eq_self fun a ha => ih a ha

/-- Valuation application is functorial with respect to `compVal`. -/
theorem applyVal_comp (σ τ : Val) (p : Pattern) :
    applyVal σ (applyVal τ p) = applyVal (compVal σ τ) p := by
  induction p using Pattern.inductionOn with
  | hbvar _ => rfl
  | hfvar _ => rfl
  | happly c args ih =>
      simp only [applyVal, applyValList_eq_map, List.map_map]
      congr 1
      exact List.map_congr_left fun a ha => ih a ha
  | hlambda nm body ih => simp only [applyVal, ih]
  | hmultiLambda k nms body ih => simp only [applyVal, ih]
  | hsubst body repl ihBody ihRepl => simp only [applyVal, ihBody, ihRepl]
  | hcollection ct elems rest ih =>
      simp only [applyVal, applyValList_eq_map, List.map_map]
      congr 1
      exact List.map_congr_left fun a ha => ih a ha

/-- Left and right identity laws for `compVal`. -/
theorem compVal_id_left (σ : Val) : compVal idVal σ = σ := by
  funext x
  exact applyVal_id (σ x)

theorem compVal_id_right (σ : Val) : compVal σ idVal = σ := rfl

/-- Associativity of valuation composition. -/
theorem compVal_assoc (σ τ ρ : Val) :
    compVal (compVal σ τ) ρ = compVal σ (compVal τ ρ) := by
  funext x
  exact (applyVal_comp σ τ (ρ x)).symm

/-- Applying `singleVal n t` coincides with `substFVar n t` on all patterns. -/
theorem applyVal_singleVal (n : String) (t p : Pattern) :
    applyVal (singleVal n t) p = substFVar n t p := by
  induction p using Pattern.inductionOn with
  | hbvar _ => rfl
  | hfvar _ => rfl
  | happly c args ih =>
      simp only [applyVal, applyValList_eq_map, substFVar, substFVarList_eq_map]
      congr 1
      exact List.map_congr_left fun a ha => ih a ha
  | hlambda nm body ih => simp only [applyVal, substFVar, ih]
  | hmultiLambda k nms body ih => simp only [applyVal, substFVar, ih]
  | hsubst body repl ihBody ihRepl => simp only [applyVal, substFVar, ihBody, ihRepl]
  | hcollection ct elems rest ih =>
      simp only [applyVal, applyValList_eq_map, substFVar, substFVarList_eq_map]
      congr 1
      exact List.map_congr_left fun a ha => ih a ha

/-- Valuations that agree on `freeVars p` produce identical results on `p`. -/
theorem applyVal_eq_of_eq_on_freeVars {σ₁ σ₂ : Val} {p : Pattern}
    (h : ∀ x ∈ freeVars p, σ₁ x = σ₂ x) : applyVal σ₁ p = applyVal σ₂ p := by
  induction p using Pattern.inductionOn with
  | hbvar _ => rfl
  | hfvar x => exact h x (by simp [freeVars])
  | happly c args ih =>
      simp only [applyVal, applyValList_eq_map]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact ih a ha fun x hx => h x (by simp only [freeVars]; exact List.mem_flatMap.mpr ⟨a, ha, hx⟩)
  | hlambda nm body ih =>
      simp only [freeVars] at h
      simp only [applyVal]
      exact congrArg (Pattern.lambda nm) (ih fun x hx => h x hx)
  | hmultiLambda k nms body ih =>
      simp only [freeVars] at h
      simp only [applyVal]
      exact congrArg (Pattern.multiLambda k nms) (ih fun x hx => h x hx)
  | hsubst body repl ihBody ihRepl =>
      simp only [applyVal]
      exact congrArg₂ Pattern.subst
        (ihBody fun x hx => h x (by simp only [freeVars]; exact List.mem_append_left _ hx))
        (ihRepl fun x hx => h x (by simp only [freeVars]; exact List.mem_append_right _ hx))
  | hcollection ct elems rest ih =>
      simp only [applyVal, applyValList_eq_map]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact ih a ha fun x hx => h x (by simp only [freeVars]; exact List.mem_flatMap.mpr ⟨a, ha, hx⟩)

/-- Every free variable of `applyVal σ p` arises from `σ z` for some `z ∈ freeVars p`. -/
theorem mem_freeVars_applyVal {σ : Val} {p : Pattern} {y : String}
    (hy : y ∈ freeVars (applyVal σ p)) :
    ∃ z ∈ freeVars p, y ∈ freeVars (σ z) := by
  induction p using Pattern.inductionOn with
  | hbvar _ => simp [applyVal, freeVars] at hy
  | hfvar x => exact ⟨x, by simp [freeVars], hy⟩
  | happly c args ih =>
      simp only [applyVal, applyValList_eq_map, freeVars, List.flatMap_map,
        List.mem_flatMap] at hy
      simp only [freeVars]
      rcases hy with ⟨a, ha, hya⟩
      rcases ih a ha hya with ⟨z, hza, hyz⟩
      exact ⟨z, List.mem_flatMap.mpr ⟨a, ha, hza⟩, hyz⟩
  | hlambda _ body ih =>
      simp only [applyVal, freeVars] at hy ⊢
      exact ih hy
  | hmultiLambda _ _ body ih =>
      simp only [applyVal, freeVars] at hy ⊢
      exact ih hy
  | hsubst body repl ihBody ihRepl =>
      simp only [applyVal, freeVars, List.mem_append] at hy ⊢
      rcases hy with hb | hr
      · rcases ihBody hb with ⟨z, hzb, hyz⟩
        exact ⟨z, Or.inl hzb, hyz⟩
      · rcases ihRepl hr with ⟨z, hzr, hyz⟩
        exact ⟨z, Or.inr hzr, hyz⟩
  | hcollection _ elems _ ih =>
      simp only [applyVal, applyValList_eq_map, freeVars, List.flatMap_map,
        List.mem_flatMap] at hy
      simp only [freeVars]
      rcases hy with ⟨a, ha, hya⟩
      rcases ih a ha hya with ⟨z, hza, hyz⟩
      exact ⟨z, List.mem_flatMap.mpr ⟨a, ha, hza⟩, hyz⟩

/-- If `σ` satisfies `σ n = applyVal σ t`, then `σ` absorbs `singleVal n t`. -/
theorem compVal_singleVal_eq_of_eq {σ : Val} {n : String} {t : Pattern}
    (heq : σ n = applyVal σ t) : compVal σ (singleVal n t) = σ := by
  funext x
  by_cases hxn : x = n
  · subst hxn
    simp only [compVal, singleVal, beq_self_eq_true, ↓reduceIte, heq]
  · simp only [compVal, singleVal, beq_eq_false_iff_ne.mpr hxn, Bool.false_eq_true, ↓reduceIte,
      applyVal]

/-- If `σ` satisfies `σ n = applyVal σ t`, then `applyVal σ` is invariant under
`substFVar n t` on every `Pattern` (including arbitrary binders). -/
theorem applyVal_substFVar_eq_of_eq {σ : Val} {n : String} {t : Pattern}
    (heq : σ n = applyVal σ t) (p : Pattern) :
    applyVal σ (substFVar n t p) = applyVal σ p := by
  rw [← applyVal_singleVal, applyVal_comp, compVal_singleVal_eq_of_eq heq]

/-- A valuation `σ` unifies an equation list when both sides of every equation
evaluate identically under `σ`. -/
def Unifies (σ : Val) (eqs : List (Pattern × Pattern)) : Prop :=
  ∀ p ∈ eqs, applyVal σ p.1 = applyVal σ p.2

/-! ### Structural Term Size and Exact Failure Completeness -/

mutual
  /-- Structural node count of a `Pattern`. -/
  def patSize : Pattern → Nat
    | .bvar _ => 1
    | .fvar _ => 1
    | .apply _ args => 1 + patSizeList args
    | .lambda _ body => 1 + patSize body
    | .multiLambda _ _ body => 1 + patSize body
    | .subst body repl => 1 + patSize body + patSize repl
    | .collection _ elems _ => 1 + patSizeList elems

  /-- Sum of structural node counts of a list of `Pattern`s. -/
  def patSizeList : List Pattern → Nat
    | [] => 0
    | p :: ps => patSize p + patSizeList ps
end

/-- Every pattern has positive structural size. -/
theorem patSize_pos (p : Pattern) : 1 ≤ patSize p := by
  cases p <;> simp [patSize]
  omega

/-- Each list element's size is bounded by `patSizeList`. -/
theorem patSize_le_patSizeList_of_mem {a : Pattern} {args : List Pattern}
    (ha : a ∈ args) : patSize a ≤ patSizeList args := by
  induction args with
  | nil => cases ha
  | cons hd tl ih =>
      simp only [patSizeList]
      rcases List.mem_cons.mp ha with rfl | htl
      · omega
      · have := ih htl; omega

/-- If `n ∈ freeVars t` for a first-order term `t`, then `patSize (σ n) ≤ patSize (applyVal σ t)`. -/
theorem patSize_applyVal_le_of_mem_freeVars (σ : Val) {n : String} {t : Pattern}
    (ht : IsFOTerm t) (hmem : n ∈ freeVars t) :
    patSize (σ n) ≤ patSize (applyVal σ t) := by
  induction ht with
  | fvar x =>
      simp only [freeVars, List.mem_singleton] at hmem
      subst hmem
      simp only [applyVal]
      exact Nat.le_refl _
  | apply c args _ ih =>
      simp only [freeVars, List.mem_flatMap] at hmem
      rcases hmem with ⟨a, ha, hna⟩
      have hle := ih a ha hna
      have hmem' : applyVal σ a ∈ args.map (applyVal σ) := List.mem_map.mpr ⟨a, ha, rfl⟩
      have hlist := patSize_le_patSizeList_of_mem hmem'
      simp only [applyVal, applyValList_eq_map, patSize]
      omega

/-- **Occurs-check failure completeness**: if `n ∈ freeVars t` and `t ≠ .fvar n`
for a first-order term `t`, no valuation can unify `.fvar n` with `t`. -/
theorem no_unifier_of_occurs {n : String} {t : Pattern}
    (ht : IsFOTerm t) (hmem : n ∈ freeVars t) (hne : t ≠ .fvar n) :
    ¬ ∃ σ : Val, applyVal σ (.fvar n) = applyVal σ t := by
  rintro ⟨σ, heq⟩
  cases ht with
  | fvar x =>
      simp only [freeVars, List.mem_singleton] at hmem
      subst hmem
      exact hne rfl
  | apply c args hargs =>
      simp only [freeVars, List.mem_flatMap] at hmem
      rcases hmem with ⟨a, ha, hna⟩
      have hle := patSize_applyVal_le_of_mem_freeVars σ (hargs a ha) hna
      have hmem' : applyVal σ a ∈ args.map (applyVal σ) := List.mem_map.mpr ⟨a, ha, rfl⟩
      have hlist := patSize_le_patSizeList_of_mem hmem'
      have hsz : patSize (applyVal σ (.fvar n)) < patSize (applyVal σ (.apply c args)) := by
        simp only [applyVal, applyValList_eq_map, patSize]
        omega
      rw [heq] at hsz
      exact Nat.lt_irrefl _ hsz

/-- **Constructor clash failure completeness**: distinct constructor heads never unify. -/
theorem no_unifier_of_clash {c₁ c₂ : String} {xs ys : List Pattern} (hc : c₁ ≠ c₂) :
    ¬ ∃ σ : Val, applyVal σ (.apply c₁ xs) = applyVal σ (.apply c₂ ys) := by
  rintro ⟨σ, heq⟩
  simp only [applyVal, Pattern.apply.injEq] at heq
  exact hc heq.1

/-- **Arity mismatch failure completeness**: applications of differing arities never unify. -/
theorem no_unifier_of_arity {c₁ c₂ : String} {xs ys : List Pattern}
    (hlen : xs.length ≠ ys.length) :
    ¬ ∃ σ : Val, applyVal σ (.apply c₁ xs) = applyVal σ (.apply c₂ ys) := by
  rintro ⟨σ, heq⟩
  simp only [applyVal, applyValList_eq_map, Pattern.apply.injEq] at heq
  have hmap := congrArg List.length heq.2
  simp only [List.length_map] at hmap
  exact hlen hmap

/-! ## Section 4: The Fresh-Name Unification Calculus -/

/-- Test whether a pattern is a free variable `.fvar _`. -/
def isFVar : Pattern → Bool
  | .fvar _ => true
  | _ => false

/-- A fresh-name unification goal pairs pending equations with an arbitrary
locally-closed continuation `Pattern` (which may contain arbitrary binders). -/
abbrev EqGoal := List (Pattern × Pattern) × Pattern

/-- Apply fresh-name abstraction-and-opening to both sides of an equation. -/
def substPairByOpen (n : String) (t : Pattern) (p : Pattern × Pattern) :
    Pattern × Pattern :=
  (openBVar 0 t (closeFVar 0 n p.1), openBVar 0 t (closeFVar 0 n p.2))

/-- **Single fresh-name unification rewrite step**:
- `delete`: drops an identical pair `(t, t)`.
- `decompose`: splits matching-head, matching-arity constructor applications.
- `orient`: moves a non-variable left-hand side to the right when paired with `.fvar n`.
- `elim`: eliminates `(.fvar n, t)` guarded by freshness `n ∉ freeVars t` (occurs check),
  substituting `t` for `n` everywhere in the remaining equations and continuation `G`
  directly via `openBVar 0 t (closeFVar 0 n _)`. -/
inductive FreshStep : EqGoal → EqGoal → Prop where
  | delete (t : Pattern) (rest : List (Pattern × Pattern)) (G : Pattern) :
      FreshStep ((t, t) :: rest, G) (rest, G)
  | decompose (c : String) (xs ys : List Pattern)
      (rest : List (Pattern × Pattern)) (G : Pattern)
      (hlen : xs.length = ys.length) :
      FreshStep ((.apply c xs, .apply c ys) :: rest, G) (xs.zip ys ++ rest, G)
  | orient (s : Pattern) (n : String) (rest : List (Pattern × Pattern)) (G : Pattern)
      (hnotvar : isFVar s = false) :
      FreshStep ((s, .fvar n) :: rest, G) ((.fvar n, s) :: rest, G)
  | elim (n : String) (t : Pattern) (rest : List (Pattern × Pattern)) (G : Pattern)
      (hfresh : n ∉ freeVars t) :
      FreshStep ((.fvar n, t) :: rest, G)
        (rest.map (substPairByOpen n t), openBVar 0 t (closeFVar 0 n G))

/-- Reflexive-transitive closure of `FreshStep`. -/
abbrev FreshSteps : EqGoal → EqGoal → Prop :=
  Relation.ReflTransGen FreshStep

/-- On first-order equation lists, `substPairByOpen n t` agrees pointwise with
`substFVar n t`. -/
theorem map_substPairByOpen_eq_substFVar {n : String} {t : Pattern}
    {eqs : List (Pattern × Pattern)} (hfo : IsFOEqs eqs) :
    eqs.map (substPairByOpen n t) =
      eqs.map (fun p => (substFVar n t p.1, substFVar n t p.2)) := by
  apply List.map_congr_left
  intro p hp
  have ⟨h1, h2⟩ := hfo p hp
  simp only [substPairByOpen, openBVar_closeFVar_eq_substFVar 0 n t p.1 h1.lc_at_zero,
    openBVar_closeFVar_eq_substFVar 0 n t p.2 h2.lc_at_zero]

/-- `FreshStep` preserves the first-order equation invariant and local closure
of the continuation `G`. -/
theorem freshStep_preserves_wf {g₁ g₂ : EqGoal} (hstep : FreshStep g₁ g₂)
    (hfo : IsFOEqs g₁.1) (hlc : lc_at 0 g₁.2 = true) :
    IsFOEqs g₂.1 ∧ lc_at 0 g₂.2 = true := by
  cases hstep with
  | delete t rest G =>
      exact ⟨fun p hp => hfo p (List.mem_cons_of_mem _ hp), hlc⟩
  | decompose c xs ys rest G hlen =>
      refine ⟨?_, hlc⟩
      have ⟨hxs, hys⟩ := hfo (.apply c xs, .apply c ys) List.mem_cons_self
      cases hxs with
      | apply _ _ hxs_all =>
          cases hys with
          | apply _ _ hys_all =>
              intro p hp
              rcases List.mem_append.mp hp with hzip | hrest
              · have ⟨ha, hb⟩ := List.of_mem_zip hzip
                exact ⟨hxs_all p.1 ha, hys_all p.2 hb⟩
              · exact hfo p (List.mem_cons_of_mem _ hrest)
  | orient s n rest G _ =>
      refine ⟨?_, hlc⟩
      have ⟨hs, hn⟩ := hfo (s, .fvar n) List.mem_cons_self
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hrest
      · exact ⟨hn, hs⟩
      · exact hfo p (List.mem_cons_of_mem _ hrest)
  | elim n t rest G hfresh =>
      have ⟨_, ht⟩ := hfo (.fvar n, t) List.mem_cons_self
      have hrest_fo : IsFOEqs rest := fun p hp => hfo p (List.mem_cons_of_mem _ hp)
      refine ⟨?_, ?_⟩
      · rw [map_substPairByOpen_eq_substFVar hrest_fo]
        intro p hp
        rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
        have ⟨hq1, hq2⟩ := hrest_fo q hq
        exact ⟨ht.substFVar_closed hq1, ht.substFVar_closed hq2⟩
      · rw [openBVar_closeFVar_eq_substFVar 0 n t G hlc]
        exact lc_at_substFVar ht.lc_at_zero hlc

/-- Helper: equal mapped lists of equal length imply pointwise equality on `zip`. -/
private theorem unifies_zip_iff {σ : Val} {xs ys : List Pattern}
    (hlen : xs.length = ys.length) :
    xs.map (applyVal σ) = ys.map (applyVal σ) ↔ Unifies σ (xs.zip ys) := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => simp [Unifies]
      | cons _ _ => simp at hlen
  | cons x xs ih =>
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          simp only [List.map_cons, List.cons.injEq, List.zip_cons_cons, Unifies,
            List.mem_cons, forall_eq_or_imp]
          exact and_congr_right fun _ => ih hlen

/-- Unifier equivalence for `delete`. -/
theorem unifies_delete_iff (σ : Val) (t : Pattern) (rest : List (Pattern × Pattern)) :
    Unifies σ ((t, t) :: rest) ↔ Unifies σ rest := by
  simp [Unifies]

/-- Unifier equivalence for `decompose`. -/
theorem unifies_decompose_iff (σ : Val) (c : String) {xs ys : List Pattern}
    (hlen : xs.length = ys.length) (rest : List (Pattern × Pattern)) :
    Unifies σ ((.apply c xs, .apply c ys) :: rest) ↔ Unifies σ (xs.zip ys ++ rest) := by
  simp only [Unifies, List.mem_cons, List.mem_append, forall_eq_or_imp, applyVal,
    applyValList_eq_map, Pattern.apply.injEq, true_and]
  rw [unifies_zip_iff hlen]
  constructor
  · rintro ⟨hz, hr⟩ p (hp | hp)
    · exact hz p hp
    · exact hr p hp
  · intro hall
    exact ⟨fun p hp => hall p (Or.inl hp), fun p hp => hall p (Or.inr hp)⟩

/-- Unifier equivalence for `orient`. -/
theorem unifies_orient_iff (σ : Val) (s : Pattern) (n : String)
    (rest : List (Pattern × Pattern)) :
    Unifies σ ((s, .fvar n) :: rest) ↔ Unifies σ ((.fvar n, s) :: rest) := by
  simp only [Unifies, List.mem_cons, forall_eq_or_imp]
  exact and_congr_left fun _ => eq_comm

/-- Unifier equivalence for `elim`: `σ` unifies `(.fvar n, t) :: rest` iff
`σ n = applyVal σ t` and `σ` unifies the freshly eliminated equations. -/
theorem unifies_elim_iff (σ : Val) (n : String) (t : Pattern)
    {rest : List (Pattern × Pattern)} (hfo : IsFOEqs rest) :
    Unifies σ ((.fvar n, t) :: rest) ↔
      σ n = applyVal σ t ∧ Unifies σ (rest.map (substPairByOpen n t)) := by
  rw [map_substPairByOpen_eq_substFVar hfo]
  simp only [Unifies, List.mem_cons, forall_eq_or_imp, applyVal]
  constructor
  · rintro ⟨hhead, hrest⟩
    refine ⟨hhead, ?_⟩
    intro p hp
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    rw [applyVal_substFVar_eq_of_eq hhead q.1, applyVal_substFVar_eq_of_eq hhead q.2]
    exact hrest q hq
  · rintro ⟨hhead, hmapped⟩
    refine ⟨hhead, ?_⟩
    intro q hq
    have hq' := hmapped (substFVar n t q.1, substFVar n t q.2)
      (List.mem_map.mpr ⟨q, hq, rfl⟩)
    rw [applyVal_substFVar_eq_of_eq hhead q.1, applyVal_substFVar_eq_of_eq hhead q.2] at hq'
    exact hq'

/-- **Step soundness & unifier/continuation preservation**: for every
`FreshStep (eqs₁, G₁) (eqs₂, G₂)` on a well-formed goal:
1. every unifier `σ` of `eqs₁` unifies `eqs₂` and evaluates `G₁` and `G₂` to the
   exact same result;
2. conversely, solvability is preserved across the step (`(∃ σ, Unifies σ eqs₁) ↔ (∃ σ, Unifies σ eqs₂)`). -/
theorem freshStep_unifies_iff {g₁ g₂ : EqGoal} (hstep : FreshStep g₁ g₂)
    (hfo : IsFOEqs g₁.1) (hlc : lc_at 0 g₁.2 = true) :
    (∀ σ : Val, Unifies σ g₁.1 → Unifies σ g₂.1 ∧ applyVal σ g₁.2 = applyVal σ g₂.2) ∧
      ((∃ σ : Val, Unifies σ g₁.1) ↔ (∃ σ : Val, Unifies σ g₂.1)) := by
  cases hstep with
  | delete t rest G =>
      refine ⟨fun σ hσ => ⟨(unifies_delete_iff σ t rest).mp hσ, rfl⟩, ?_⟩
      exact ⟨fun ⟨σ, hσ⟩ => ⟨σ, (unifies_delete_iff σ t rest).mp hσ⟩,
             fun ⟨σ, hσ⟩ => ⟨σ, (unifies_delete_iff σ t rest).mpr hσ⟩⟩
  | decompose c xs ys rest G hlen =>
      refine ⟨fun σ hσ => ⟨(unifies_decompose_iff σ c hlen rest).mp hσ, rfl⟩, ?_⟩
      exact ⟨fun ⟨σ, hσ⟩ => ⟨σ, (unifies_decompose_iff σ c hlen rest).mp hσ⟩,
             fun ⟨σ, hσ⟩ => ⟨σ, (unifies_decompose_iff σ c hlen rest).mpr hσ⟩⟩
  | orient s n rest G _ =>
      refine ⟨fun σ hσ => ⟨(unifies_orient_iff σ s n rest).mp hσ, rfl⟩, ?_⟩
      exact ⟨fun ⟨σ, hσ⟩ => ⟨σ, (unifies_orient_iff σ s n rest).mp hσ⟩,
             fun ⟨σ, hσ⟩ => ⟨σ, (unifies_orient_iff σ s n rest).mpr hσ⟩⟩
  | elim n t rest G hfresh =>
      have hrest_fo : IsFOEqs rest := fun p hp => hfo p (List.mem_cons_of_mem _ hp)
      have hfwd : ∀ σ : Val, Unifies σ ((.fvar n, t) :: rest) →
          Unifies σ (rest.map (substPairByOpen n t)) ∧
            applyVal σ G = applyVal σ (openBVar 0 t (closeFVar 0 n G)) := by
        intro σ hσ
        have ⟨hhead, hrest⟩ := (unifies_elim_iff σ n t hrest_fo).mp hσ
        refine ⟨hrest, ?_⟩
        rw [openBVar_closeFVar_eq_substFVar 0 n t G hlc,
          applyVal_substFVar_eq_of_eq hhead G]
      refine ⟨hfwd, ?_⟩
      constructor
      · rintro ⟨σ, hσ⟩
        exact ⟨σ, (hfwd σ hσ).1⟩
      · rintro ⟨σ, hσ⟩
        refine ⟨compVal σ (singleVal n t), ?_⟩
        rw [unifies_elim_iff _ n t hrest_fo]
        have hself : applyVal (singleVal n t) t = t := by
          rw [applyVal_singleVal]
          exact substFVar_fresh n t t hfresh
        have hhead : compVal σ (singleVal n t) n = applyVal (compVal σ (singleVal n t)) t := by
          simp only [compVal, singleVal, beq_self_eq_true, ↓reduceIte]
          rw [← applyVal_comp, hself]
        refine ⟨hhead, ?_⟩
        rw [map_substPairByOpen_eq_substFVar hrest_fo] at hσ ⊢
        intro p hp
        rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
        have hq' := hσ (substFVar n t q.1, substFVar n t q.2)
          (List.mem_map.mpr ⟨q, hq, rfl⟩)
        rw [applyVal_substFVar_eq_of_eq hhead q.1, applyVal_substFVar_eq_of_eq hhead q.2]
        simpa only [← applyVal_comp, applyVal_singleVal] using hq'

/-! ### Variable Inventory, Support Invariant, and Idempotent MGU Theorem -/

/-- All free variables occurring anywhere in an equation list. -/
def eqVars : List (Pattern × Pattern) → List String
  | [] => []
  | (a, b) :: rest => freeVars a ++ freeVars b ++ eqVars rest

/-- Exact membership characterization for `eqVars`. -/
theorem mem_eqVars_iff {x : String} {eqs : List (Pattern × Pattern)} :
    x ∈ eqVars eqs ↔ ∃ p ∈ eqs, x ∈ freeVars p.1 ∨ x ∈ freeVars p.2 := by
  induction eqs with
  | nil => simp [eqVars]
  | cons p rest ih =>
      rcases p with ⟨a, b⟩
      simp only [eqVars, List.mem_append, List.mem_cons, ih]
      constructor
      · rintro ((ha | hb) | ⟨q, hq, hmem⟩)
        · exact ⟨(a, b), Or.inl rfl, Or.inl ha⟩
        · exact ⟨(a, b), Or.inl rfl, Or.inr hb⟩
        · exact ⟨q, Or.inr hq, hmem⟩
      · rintro ⟨q, rfl | hq, hmem⟩
        · exact Or.inl hmem
        · exact Or.inr ⟨q, hq, hmem⟩

/-- Variable-inclusion lemmas for the four step shapes. -/
private theorem eqVars_delete_subset {t : Pattern} {rest : List (Pattern × Pattern)} {x : String}
    (hx : x ∈ eqVars rest) : x ∈ eqVars ((t, t) :: rest) := by
  rw [mem_eqVars_iff] at hx ⊢
  rcases hx with ⟨p, hp, hmem⟩
  exact ⟨p, List.mem_cons_of_mem _ hp, hmem⟩

private theorem eqVars_decompose_subset {c : String} {xs ys : List Pattern}
    {rest : List (Pattern × Pattern)} {x : String}
    (hx : x ∈ eqVars (xs.zip ys ++ rest)) :
    x ∈ eqVars ((.apply c xs, .apply c ys) :: rest) := by
  rw [mem_eqVars_iff] at hx ⊢
  rcases hx with ⟨p, hp, hmem⟩
  rcases List.mem_append.mp hp with hzip | hrest
  · have ⟨ha, hb⟩ := List.of_mem_zip hzip
    refine ⟨(.apply c xs, .apply c ys), List.mem_cons_self, ?_⟩
    simp only [freeVars]
    rcases hmem with h1 | h2
    · exact Or.inl (List.mem_flatMap.mpr ⟨p.1, ha, h1⟩)
    · exact Or.inr (List.mem_flatMap.mpr ⟨p.2, hb, h2⟩)
  · exact ⟨p, List.mem_cons_of_mem _ hrest, hmem⟩

private theorem eqVars_orient_iff {s : Pattern} {n : String}
    {rest : List (Pattern × Pattern)} {x : String} :
    x ∈ eqVars ((.fvar n, s) :: rest) ↔ x ∈ eqVars ((s, .fvar n) :: rest) := by
  simp only [mem_eqVars_iff, List.mem_cons]
  constructor
  · rintro ⟨p, rfl | hp, hmem⟩
    · exact ⟨(s, .fvar n), Or.inl rfl, hmem.symm⟩
    · exact ⟨p, Or.inr hp, hmem⟩
  · rintro ⟨p, rfl | hp, hmem⟩
    · exact ⟨(.fvar n, s), Or.inl rfl, hmem.symm⟩
    · exact ⟨p, Or.inr hp, hmem⟩

private theorem eqVars_elim_subset_and_ne {n : String} {t : Pattern}
    {rest : List (Pattern × Pattern)} (hfo : IsFOEqs rest) (hfresh : n ∉ freeVars t)
    {x : String} (hx : x ∈ eqVars (rest.map (substPairByOpen n t))) :
    x ≠ n ∧ x ∈ eqVars ((.fvar n, t) :: rest) := by
  rw [map_substPairByOpen_eq_substFVar hfo, mem_eqVars_iff] at hx
  rcases hx with ⟨p, hp, hmem⟩
  rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
  rcases hmem with h1 | h2
  · rcases freeVars_substFVar_subset h1 with ⟨hne, hq1⟩ | ⟨_, ht⟩
    · exact ⟨hne, mem_eqVars_iff.mpr ⟨q, List.mem_cons_of_mem _ hq, Or.inl hq1⟩⟩
    · refine ⟨fun h => hfresh (h ▸ ht), ?_⟩
      exact mem_eqVars_iff.mpr ⟨(.fvar n, t), List.mem_cons_self, Or.inr ht⟩
  · rcases freeVars_substFVar_subset h2 with ⟨hne, hq2⟩ | ⟨_, ht⟩
    · exact ⟨hne, mem_eqVars_iff.mpr ⟨q, List.mem_cons_of_mem _ hq, Or.inr hq2⟩⟩
    · refine ⟨fun h => hfresh (h ▸ ht), ?_⟩
      exact mem_eqVars_iff.mpr ⟨(.fvar n, t), List.mem_cons_self, Or.inr ht⟩

/-- A valuation `θ` is supported in `eqs` if it fixes every variable outside
`eqVars eqs` and only introduces free variables from `eqVars eqs`. -/
def ValSupportedIn (θ : Val) (eqs : List (Pattern × Pattern)) : Prop :=
  (∀ x, x ∉ eqVars eqs → θ x = .fvar x) ∧
  (∀ x y, y ∈ freeVars (θ x) → y = x ∨ y ∈ eqVars eqs)

/-- Internal strengthening of `freshSteps_to_nil_sound` carrying the support
invariant needed for idempotence of the composed MGU. -/
private theorem freshSteps_to_nil_mgu_aux :
    ∀ {g₁ g₂ : EqGoal}, FreshSteps g₁ g₂ → g₂.1 = [] →
      IsFOEqs g₁.1 → lc_at 0 g₁.2 = true →
      ∃ θ : Val,
        compVal θ θ = θ ∧
        ValSupportedIn θ g₁.1 ∧
        Unifies θ g₁.1 ∧
        applyVal θ g₁.2 = g₂.2 ∧
        (∀ σ : Val, Unifies σ g₁.1 → compVal σ θ = σ) := by
  intro g₁ g₂ hsteps
  induction hsteps using Relation.ReflTransGen.head_induction_on with
  | refl =>
      intro hnil _ _
      refine ⟨idVal, compVal_id_left idVal, ?_, ?_, applyVal_id _, fun σ _ => rfl⟩
      · refine ⟨fun _ _ => rfl, fun x y hy => Or.inl ?_⟩
        simpa only [idVal, freeVars, List.mem_singleton] using hy
      · intro p hp
        rw [hnil] at hp
        cases hp
  | @head a b hstep rest ih =>
      intro hnil hfo_a hlc_a
      have ⟨hfo_b, hlc_b⟩ := freshStep_preserves_wf hstep hfo_a hlc_a
      obtain ⟨θ₁, hidem₁, hsupp₁, hunif₁, hG₁, hmgu₁⟩ := ih hnil hfo_b hlc_b
      cases hstep with
      | delete t eqs G =>
          refine ⟨θ₁, hidem₁, ?_, (unifies_delete_iff θ₁ t eqs).mpr hunif₁, hG₁, ?_⟩
          · exact ⟨fun x hx => hsupp₁.1 x (fun h => hx (eqVars_delete_subset h)),
                   fun x y hy => (hsupp₁.2 x y hy).imp_right eqVars_delete_subset⟩
          · intro σ hσ
            exact hmgu₁ σ ((unifies_delete_iff σ t eqs).mp hσ)
      | decompose c xs ys eqs G hlen =>
          refine ⟨θ₁, hidem₁, ?_, (unifies_decompose_iff θ₁ c hlen eqs).mpr hunif₁, hG₁, ?_⟩
          · exact ⟨fun x hx => hsupp₁.1 x (fun h => hx (eqVars_decompose_subset h)),
                   fun x y hy => (hsupp₁.2 x y hy).imp_right eqVars_decompose_subset⟩
          · intro σ hσ
            exact hmgu₁ σ ((unifies_decompose_iff σ c hlen eqs).mp hσ)
      | orient s n eqs G _ =>
          refine ⟨θ₁, hidem₁, ?_, (unifies_orient_iff θ₁ s n eqs).mpr hunif₁, hG₁, ?_⟩
          · exact ⟨fun x hx => hsupp₁.1 x (fun h => hx (eqVars_orient_iff.mp h)),
                   fun x y hy => (hsupp₁.2 x y hy).imp_right eqVars_orient_iff.mp⟩
          · intro σ hσ
            exact hmgu₁ σ ((unifies_orient_iff σ s n eqs).mp hσ)
      | elim n t eqs G hfresh =>
          have hrest_fo : IsFOEqs eqs := fun p hp => hfo_a p (List.mem_cons_of_mem _ hp)
          let eqs₁ := eqs.map (substPairByOpen n t)
          have hn_not_eqs₁ : n ∉ eqVars eqs₁ := fun h =>
            (eqVars_elim_subset_and_ne hrest_fo hfresh h).1 rfl
          have hsub_eqs₁ : ∀ v ∈ eqVars eqs₁, v ∈ eqVars ((.fvar n, t) :: eqs) := fun v hv =>
            (eqVars_elim_subset_and_ne hrest_fo hfresh hv).2
          have hnot_n_apply : ∀ p : Pattern, n ∉ freeVars p → n ∉ freeVars (applyVal θ₁ p) := by
            intro p hp hmem
            rcases mem_freeVars_applyVal hmem with ⟨z, hzp, hnz⟩
            rcases hsupp₁.2 z n hnz with rfl | hneqs₁
            · exact hp hzp
            · exact hn_not_eqs₁ hneqs₁
          let θ : Val := compVal θ₁ (singleVal n t)
          have hθ_n : θ n = applyVal θ₁ t := by
            simp only [θ, compVal, singleVal, beq_self_eq_true, ↓reduceIte]
          have hθ_ne : ∀ x, x ≠ n → θ x = θ₁ x := by
            intro x hx
            simp only [θ, compVal, singleVal, beq_eq_false_iff_ne.mpr hx,
              Bool.false_eq_true, ↓reduceIte, applyVal]
          have hidem : compVal θ θ = θ := by
            funext x
            by_cases hxn : x = n
            · subst hxn
              have hn_free : x ∉ freeVars (θ x) := by
                rw [hθ_n]
                exact hnot_n_apply t hfresh
              have hfix : applyVal (singleVal x t) (θ x) = θ x := by
                rw [applyVal_singleVal]
                exact substFVar_fresh x t (θ x) hn_free
              calc
                compVal θ θ x = applyVal θ₁ (applyVal (singleVal x t) (θ x)) := by
                  simp only [compVal, θ, ← applyVal_comp]
                _ = applyVal θ₁ (θ x) := by rw [hfix]
                _ = applyVal θ₁ (applyVal θ₁ t) := by rw [hθ_n]
                _ = applyVal (compVal θ₁ θ₁) t := applyVal_comp θ₁ θ₁ t
                _ = applyVal θ₁ t := by rw [hidem₁]
                _ = θ x := hθ_n.symm
            · have hn_free : n ∉ freeVars (θ x) := by
                rw [hθ_ne x hxn]
                exact hnot_n_apply (.fvar x) (by simp [freeVars, Ne.symm hxn])
              have hfix : applyVal (singleVal n t) (θ x) = θ x := by
                rw [applyVal_singleVal]
                exact substFVar_fresh n t (θ x) hn_free
              calc
                compVal θ θ x = applyVal θ₁ (applyVal (singleVal n t) (θ x)) := by
                  simp only [compVal, θ, ← applyVal_comp]
                _ = applyVal θ₁ (θ x) := by rw [hfix]
                _ = compVal θ₁ θ₁ x := by rw [hθ_ne x hxn]; rfl
                _ = θ₁ x := congrFun hidem₁ x
                _ = θ x := (hθ_ne x hxn).symm
          have hsupp : ValSupportedIn θ ((.fvar n, t) :: eqs) := by
            constructor
            · intro x hx
              have hxn : x ≠ n := by
                intro h
                subst h
                exact hx (mem_eqVars_iff.mpr ⟨(.fvar x, t), List.mem_cons_self,
                  Or.inl (by simp [freeVars])⟩)
              rw [hθ_ne x hxn]
              exact hsupp₁.1 x (fun h => hx (hsub_eqs₁ x h))
            · intro x y hy
              by_cases hxn : x = n
              · subst hxn
                rw [hθ_n] at hy
                rcases mem_freeVars_applyVal hy with ⟨z, hzt, hyz⟩
                rcases hsupp₁.2 z y hyz with rfl | hyeqs₁
                · exact Or.inr (mem_eqVars_iff.mpr ⟨(.fvar x, t), List.mem_cons_self, Or.inr hzt⟩)
                · exact Or.inr (hsub_eqs₁ y hyeqs₁)
              · rw [hθ_ne x hxn] at hy
                exact (hsupp₁.2 x y hy).imp_right (hsub_eqs₁ y)
          have hself_t : applyVal (singleVal n t) t = t := by
            rw [applyVal_singleVal]
            exact substFVar_fresh n t t hfresh
          have hunif : Unifies θ ((.fvar n, t) :: eqs) := by
            rw [unifies_elim_iff θ n t hrest_fo]
            have hhead : θ n = applyVal θ t := by
              rw [hθ_n, show θ = compVal θ₁ (singleVal n t) from rfl, ← applyVal_comp, hself_t]
            refine ⟨hhead, ?_⟩
            rw [map_substPairByOpen_eq_substFVar hrest_fo] at hunif₁ ⊢
            intro p hp
            rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
            have hq' := hunif₁ (substFVar n t q.1, substFVar n t q.2)
              (List.mem_map.mpr ⟨q, hq, rfl⟩)
            rw [applyVal_substFVar_eq_of_eq hhead q.1, applyVal_substFVar_eq_of_eq hhead q.2]
            simpa only [θ, ← applyVal_comp, applyVal_singleVal] using hq'
          have hG : applyVal θ G = g₂.2 := by
            rw [show θ = compVal θ₁ (singleVal n t) from rfl, ← applyVal_comp,
              applyVal_singleVal, ← openBVar_closeFVar_eq_substFVar 0 n t G hlc_a]
            exact hG₁
          have hmgu : ∀ σ : Val, Unifies σ ((.fvar n, t) :: eqs) → compVal σ θ = σ := by
            intro σ hσ
            have ⟨hhead, hrest_unif⟩ := (unifies_elim_iff σ n t hrest_fo).mp hσ
            have hσ₁ : compVal σ θ₁ = σ := hmgu₁ σ hrest_unif
            calc
              compVal σ θ = compVal (compVal σ θ₁) (singleVal n t) := (compVal_assoc _ _ _).symm
              _ = compVal σ (singleVal n t) := by rw [hσ₁]
              _ = σ := compVal_singleVal_eq_of_eq hhead
          exact ⟨θ, hidem, hsupp, hunif, hG, hmgu⟩

/-- **Multi-step soundness, idempotent MGU construction, and continuation factoring**:
whenever `FreshSteps (eqs, G) ([], G')` on a well-formed goal (`IsFOEqs eqs` and
`lc_at 0 G = true`), there exists an idempotent substitution `θ` that:
1. unifies `eqs` (`Unifies θ eqs`),
2. is idempotent (`compVal θ θ = θ`),
3. instantiates `G` to the exact final continuation (`applyVal θ G = G'`),
4. is a true most-general unifier (`∀ σ, Unifies σ eqs → compVal σ θ = σ`), and
5. guarantees continuation factoring (`∀ σ, Unifies σ eqs → applyVal σ G = applyVal σ G'`). -/
theorem freshSteps_to_nil_sound {eqs : List (Pattern × Pattern)} {G G' : Pattern}
    (hsteps : FreshSteps (eqs, G) ([], G'))
    (hfo : IsFOEqs eqs) (hlc : lc_at 0 G = true) :
    (∃ θ : Val,
        compVal θ θ = θ ∧
        Unifies θ eqs ∧
        applyVal θ G = G' ∧
        ∀ σ : Val, Unifies σ eqs → compVal σ θ = σ) ∧
      (∀ σ : Val, Unifies σ eqs → applyVal σ G = applyVal σ G') := by
  obtain ⟨θ, hidem, _, hunif, hG, hmgu⟩ := freshSteps_to_nil_mgu_aux hsteps rfl hfo hlc
  refine ⟨⟨θ, hidem, hunif, hG, hmgu⟩, ?_⟩
  intro σ hσ
  calc
    applyVal σ G = applyVal (compVal σ θ) G := by rw [hmgu σ hσ]
    _ = applyVal σ (applyVal θ G) := (applyVal_comp σ θ G).symm
    _ = applyVal σ G' := by rw [hG]

/-! ## Section 5: Strong Normalization (Termination) & Completeness -/

/-- Elementary deduplication of a list of strings (preserving membership and
producing a `Nodup` list). -/
def dedupList : List String → List String
  | [] => []
  | x :: xs => if x ∈ xs then dedupList xs else x :: dedupList xs

/-- `dedupList` preserves exact list membership. -/
theorem mem_dedupList {x : String} {l : List String} :
    x ∈ dedupList l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedupList]
  | cons hd tl ih =>
      by_cases h : hd ∈ tl
      · simp only [dedupList, h, ↓reduceIte, ih, List.mem_cons]
        exact ⟨Or.inr, fun hmem => hmem.elim (fun heq => heq ▸ h) id⟩
      · simp only [dedupList, h, ↓reduceIte, List.mem_cons, ih]

/-- `dedupList` always has no duplicates. -/
theorem nodup_dedupList (l : List String) : (dedupList l).Nodup := by
  induction l with
  | nil => simp [dedupList]
  | cons hd tl ih =>
      by_cases h : hd ∈ tl
      · simp only [dedupList, h, ↓reduceIte]; exact ih
      · simp only [dedupList, h, ↓reduceIte, List.nodup_cons]
        exact ⟨fun hmem => h (mem_dedupList.mp hmem), ih⟩

/-- A `Nodup` list contained in another list has length at most the target's length. -/
private theorem nodup_length_le_of_subset {α : Type*} [DecidableEq α]
    {l₁ l₂ : List α} (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) :
    l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
      obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd
      have hx₂ : x ∈ l₂ := hsub x List.mem_cons_self
      have hsub' : ∀ y ∈ xs, y ∈ l₂.erase x := by
        intro y hy
        have hyx : y ≠ x := fun h => hx_not (h ▸ hy)
        exact (List.mem_erase_of_ne hyx).mpr (hsub y (List.mem_cons_of_mem _ hy))
      have hlen_le := ih hxs_nd hsub'
      have hlen_erase : (l₂.erase x).length + 1 = l₂.length := by
        have hpos : 0 < l₂.length := List.length_pos_of_mem hx₂
        rw [List.length_erase_of_mem hx₂]
        omega
      simp only [List.length_cons]
      omega

/-- A `Nodup` list strictly contained in another list (missing some element `a ∈ l₂`)
has strictly smaller length. -/
private theorem nodup_length_lt_of_subset_of_notMem {α : Type*} [DecidableEq α]
    {l₁ l₂ : List α} (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂)
    {a : α} (ha₂ : a ∈ l₂) (ha₁ : a ∉ l₁) :
    l₁.length < l₂.length := by
  have hnd' : (a :: l₁).Nodup := List.nodup_cons.mpr ⟨ha₁, hnd⟩
  have hsub' : ∀ x ∈ a :: l₁, x ∈ l₂ := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx₁
    · exact ha₂
    · exact hsub x hx₁
  have hle := nodup_length_le_of_subset hnd' hsub'
  simp only [List.length_cons] at hle
  omega

/-- Number of distinct free variables occurring in `eqs`. -/
def numVars (eqs : List (Pattern × Pattern)) : Nat :=
  (dedupList (eqVars eqs)).length

/-- Total structural size of all equations in `eqs`. -/
def eqsSize : List (Pattern × Pattern) → Nat
  | [] => 0
  | (a, b) :: rest => patSize a + patSize b + eqsSize rest

/-- Number of equations whose left-hand side is non-variable and right-hand side
is a free variable (awaiting `orient`). -/
def orientCount : List (Pattern × Pattern) → Nat
  | [] => 0
  | (a, b) :: rest =>
      (if isFVar a = false && isFVar b = true then 1 else 0) + orientCount rest

/-- Lexicographic termination measure `(numVars eqs, eqsSize eqs, orientCount eqs)`. -/
def unifyMeasure (eqs : List (Pattern × Pattern)) : Nat × Nat × Nat :=
  (numVars eqs, eqsSize eqs, orientCount eqs)

/-- Strict lexicographic order on `Nat × Nat × Nat`. -/
abbrev MeasureLt : (Nat × Nat × Nat) → (Nat × Nat × Nat) → Prop :=
  Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))

/-- `MeasureLt` is well-founded. -/
theorem wf_MeasureLt : WellFounded MeasureLt :=
  WellFounded.prod_lex Nat.lt_wfRel.wf
    (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf)

private theorem eqsSize_append (eqs₁ eqs₂ : List (Pattern × Pattern)) :
    eqsSize (eqs₁ ++ eqs₂) = eqsSize eqs₁ + eqsSize eqs₂ := by
  induction eqs₁ with
  | nil => simp [eqsSize]
  | cons p rest ih =>
      rcases p with ⟨a, b⟩
      simp only [List.cons_append, eqsSize, ih]
      omega

private theorem eqsSize_zip {xs ys : List Pattern} (hlen : xs.length = ys.length) :
    eqsSize (xs.zip ys) = patSizeList xs + patSizeList ys := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => rfl
      | cons _ _ => simp at hlen
  | cons x xs ih =>
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          simp only [List.zip_cons_cons, eqsSize, patSizeList, ih hlen]
          omega

private theorem numVars_le_of_subset {eqs₁ eqs₂ : List (Pattern × Pattern)}
    (hsub : ∀ x ∈ eqVars eqs₁, x ∈ eqVars eqs₂) :
    numVars eqs₁ ≤ numVars eqs₂ :=
  nodup_length_le_of_subset (nodup_dedupList _) fun x hx =>
    mem_dedupList.mpr (hsub x (mem_dedupList.mp hx))

/-- **Lexicographic measure decrease**: every `FreshStep` on a first-order goal
strictly decreases `unifyMeasure`. -/
theorem freshStep_measure_lt {g₁ g₂ : EqGoal} (hstep : FreshStep g₁ g₂)
    (hfo : IsFOEqs g₁.1) :
    MeasureLt (unifyMeasure g₂.1) (unifyMeasure g₁.1) := by
  cases hstep with
  | delete t rest G =>
      have hnv : numVars rest ≤ numVars ((t, t) :: rest) :=
        numVars_le_of_subset fun _ => eqVars_delete_subset
      have hsz : eqsSize rest < eqsSize ((t, t) :: rest) := by
        have hp := patSize_pos t
        simp only [eqsSize]
        omega
      rcases Nat.lt_or_eq_of_le hnv with hlt | heq
      · exact Prod.Lex.left _ _ hlt
      · unfold unifyMeasure
        rw [heq]
        exact Prod.Lex.right _ (Prod.Lex.left _ _ hsz)
  | decompose c xs ys rest G hlen =>
      have hnv : numVars (xs.zip ys ++ rest) ≤ numVars ((.apply c xs, .apply c ys) :: rest) :=
        numVars_le_of_subset fun _ => eqVars_decompose_subset
      have hsz : eqsSize (xs.zip ys ++ rest) < eqsSize ((.apply c xs, .apply c ys) :: rest) := by
        rw [eqsSize_append, eqsSize_zip hlen]
        simp only [eqsSize, patSize]
        omega
      rcases Nat.lt_or_eq_of_le hnv with hlt | heq
      · exact Prod.Lex.left _ _ hlt
      · unfold unifyMeasure
        rw [heq]
        exact Prod.Lex.right _ (Prod.Lex.left _ _ hsz)
  | orient s n rest G hnotvar =>
      have hnv : numVars ((.fvar n, s) :: rest) = numVars ((s, .fvar n) :: rest) :=
        Nat.le_antisymm
          (numVars_le_of_subset fun _ => eqVars_orient_iff.mp)
          (numVars_le_of_subset fun _ => eqVars_orient_iff.mpr)
      have hsz : eqsSize ((.fvar n, s) :: rest) = eqsSize ((s, .fvar n) :: rest) := by
        simp only [eqsSize]; omega
      have hoc : orientCount ((.fvar n, s) :: rest) < orientCount ((s, .fvar n) :: rest) := by
        simp only [orientCount]
        rw [hnotvar]
        simp [isFVar]
      unfold unifyMeasure
      rw [hnv, hsz]
      exact Prod.Lex.right _ (Prod.Lex.right _ hoc)
  | elim n t rest G hfresh =>
      have hrest_fo : IsFOEqs rest := fun p hp => hfo p (List.mem_cons_of_mem _ hp)
      have hnv : numVars (rest.map (substPairByOpen n t)) < numVars ((.fvar n, t) :: rest) := by
        refine nodup_length_lt_of_subset_of_notMem (nodup_dedupList _) ?_
          (a := n) ?_ ?_
        · intro x hx
          exact mem_dedupList.mpr
            (eqVars_elim_subset_and_ne hrest_fo hfresh (mem_dedupList.mp hx)).2
        · exact mem_dedupList.mpr (mem_eqVars_iff.mpr
            ⟨(.fvar n, t), List.mem_cons_self, Or.inl (by simp [freeVars])⟩)
        · intro hn
          exact (eqVars_elim_subset_and_ne hrest_fo hfresh (mem_dedupList.mp hn)).1 rfl
      exact Prod.Lex.left _ _ hnv

/-- **Strong normalization**: the inverse of `FreshStep` restricted to first-order
goals is well-founded, so every rewrite sequence terminates regardless of strategy. -/
theorem freshStep_wf :
    WellFounded (fun g₂ g₁ : {g : EqGoal // IsFOEqs g.1} => FreshStep g₁.1 g₂.1) :=
  Subrelation.wf (fun {_ g₁} hstep => freshStep_measure_lt hstep g₁.2)
    (InvImage.wf (fun g : {g : EqGoal // IsFOEqs g.1} => unifyMeasure g.1.1) wf_MeasureLt)

/-- **Termination and decidable completeness**: for every first-order equation list
`eqs` and locally-closed continuation `G`, either `FreshSteps` reduces `(eqs, G)`
to `([], G')` for some MGU continuation `G'`, or `eqs` has no unifier at all. -/
theorem freshUnify_terminates_or_complete (eqs : List (Pattern × Pattern)) (G : Pattern)
    (hfo : IsFOEqs eqs) (hlc : lc_at 0 G = true) :
    (∃ G', FreshSteps (eqs, G) ([], G')) ∨ (¬ ∃ σ : Val, Unifies σ eqs) := by
  suffices h : ∀ (m : Nat × Nat × Nat) (eqs : List (Pattern × Pattern)) (G : Pattern),
      unifyMeasure eqs = m → IsFOEqs eqs → lc_at 0 G = true →
      (∃ G', FreshSteps (eqs, G) ([], G')) ∨ (¬ ∃ σ : Val, Unifies σ eqs) from
    h (unifyMeasure eqs) eqs G rfl hfo hlc
  intro m
  induction m using wf_MeasureLt.induction with
  | h m ih =>
      intro eqs G hm hfo hlc
      cases eqs with
      | nil =>
          exact Or.inl ⟨G, Relation.ReflTransGen.refl⟩
      | cons eq rest =>
          rcases eq with ⟨s, t⟩
          have ⟨hs, ht⟩ := hfo (s, t) List.mem_cons_self
          have step_continue : ∀ {g₂ : EqGoal} (hstep : FreshStep ((s, t) :: rest, G) g₂),
              (∃ G', FreshSteps ((s, t) :: rest, G) ([], G')) ∨
                (¬ ∃ σ : Val, Unifies σ ((s, t) :: rest)) := by
            intro g₂ hstep
            have hlt : MeasureLt (unifyMeasure g₂.1) m := hm ▸ freshStep_measure_lt hstep hfo
            have ⟨hfo₂, hlc₂⟩ := freshStep_preserves_wf hstep hfo hlc
            rcases ih (unifyMeasure g₂.1) hlt g₂.1 g₂.2 rfl hfo₂ hlc₂ with ⟨G', hsteps⟩ | hno
            · exact Or.inl ⟨G', Relation.ReflTransGen.head hstep hsteps⟩
            · exact Or.inr fun hsol =>
                hno ((freshStep_unifies_iff hstep hfo hlc).2.mp hsol)
          cases hs with
          | fvar n =>
              cases ht with
              | fvar k =>
                  by_cases hnk : n = k
                  · subst hnk
                    exact step_continue (FreshStep.delete (.fvar n) rest G)
                  · have hfresh : n ∉ freeVars (.fvar k) := by
                      simp only [freeVars, List.mem_singleton]
                      exact hnk
                    exact step_continue (FreshStep.elim n (.fvar k) rest G hfresh)
              | apply c args hargs =>
                  by_cases hocc : n ∈ freeVars (.apply c args)
                  · refine Or.inr ?_
                    rintro ⟨σ, hσ⟩
                    have hhead := hσ (.fvar n, .apply c args) List.mem_cons_self
                    exact no_unifier_of_occurs (IsFOTerm.apply c args hargs) hocc
                      (by intro h; cases h) ⟨σ, hhead⟩
                  · exact step_continue (FreshStep.elim n (.apply c args) rest G hocc)
          | apply c₁ xs hxs =>
              cases ht with
              | fvar n =>
                  exact step_continue (FreshStep.orient (.apply c₁ xs) n rest G rfl)
              | apply c₂ ys hys =>
                  by_cases hc : c₁ = c₂
                  · subst hc
                    by_cases hlen : xs.length = ys.length
                    · exact step_continue (FreshStep.decompose c₁ xs ys rest G hlen)
                    · refine Or.inr ?_
                      rintro ⟨σ, hσ⟩
                      have hhead := hσ (.apply c₁ xs, .apply c₁ ys) List.mem_cons_self
                      exact no_unifier_of_arity hlen ⟨σ, hhead⟩
                  · refine Or.inr ?_
                    rintro ⟨σ, hσ⟩
                    have hhead := hσ (.apply c₁ xs, .apply c₂ ys) List.mem_cons_self
                    exact no_unifier_of_clash hc ⟨σ, hhead⟩

/-- **Exact solvability characterization**: a first-order equation list is unifiable
if and only if `FreshSteps` eliminates all equations from `(eqs, G)`. -/
theorem freshUnify_solvable_iff (eqs : List (Pattern × Pattern)) (G : Pattern)
    (hfo : IsFOEqs eqs) (hlc : lc_at 0 G = true) :
    (∃ G', FreshSteps (eqs, G) ([], G')) ↔ (∃ σ : Val, Unifies σ eqs) := by
  constructor
  · rintro ⟨G', hsteps⟩
    obtain ⟨⟨θ, _, hunif, _, _⟩, _⟩ := freshSteps_to_nil_sound hsteps hfo hlc
    exact ⟨θ, hunif⟩
  · intro hsol
    rcases freshUnify_terminates_or_complete eqs G hfo hlc with hok | hno
    · exact hok
    · exact absurd hsol hno

/-! ## Section 6: Positive and Negative Kernel-Checked Controls -/

/-- Control 1 (positive): fresh abstraction and opening eliminates every occurrence
of a repeated free name simultaneously. -/
theorem control_elim_all_occurrences :
    openBVar 0 (.apply "F" [.apply "A" []])
      (closeFVar 0 "n" (.apply "P" [.fvar "n", .fvar "n"])) =
    .apply "P" [.apply "F" [.apply "A" []], .apply "F" [.apply "A" []]] := by
  simp [openBVar, closeFVar]

/-- Control 2 (positive): fresh abstraction and opening substitutes under a lambda
binder while preserving the binder's own `.bvar 0`. -/
theorem control_elim_under_binder :
    openBVar 0 (.apply "A" [])
      (closeFVar 0 "n" (.lambda (some "x") (.apply "P" [.bvar 0, .fvar "n"]))) =
    .lambda (some "x") (.apply "P" [.bvar 0, .apply "A" []]) := by
  simp [openBVar, closeFVar]

/-- Control 3 (positive): multi-name fresh abstraction and opening performs
simultaneous swap `n ↔ m` without a temporary name. -/
theorem control_swap_simultaneous :
    openNamesWith 0 [.fvar "m", .fvar "n"]
      (closeNames 0 ["n", "m"] (.apply "P" [.fvar "n", .fvar "m"])) =
    .apply "P" [.fvar "m", .fvar "n"] := by
  simp [openNamesWith, closeNames, openBVar, closeFVar]

/-- Control 4 (negative): a partial abstraction of `"n"` recovers the target on
opening at `.fvar "n"`, but violates the freshness precondition `"n" ∉ freeVars g'`. -/
theorem control_partial_elim_violates_fresh :
    ∃ g', openBVar 0 (.fvar "n") g' = .apply "P" [.fvar "n", .fvar "n"] ∧
      "n" ∈ freeVars g' := by
  refine ⟨.apply "P" [.bvar 0, .fvar "n"], ?_, ?_⟩
  · simp [openBVar]
  · simp [freeVars]

/-- Control 5 (negative): opening with a closed constant `A` rather than a fresh
free name destroys uniqueness — two distinct fresh depth-1 patterns open at `A`
to `A`. -/
theorem control_non_name_not_unique :
    ∃ g₁ g₂ : Pattern,
      g₁ ≠ g₂ ∧
      lc_at 1 g₁ = true ∧ lc_at 1 g₂ = true ∧
      "n" ∉ freeVars g₁ ∧ "n" ∉ freeVars g₂ ∧
      openBVar 0 (.apply "A" []) g₁ = .apply "A" [] ∧
      openBVar 0 (.apply "A" []) g₂ = .apply "A" [] := by
  refine ⟨.bvar 0, .apply "A" [], ?_, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro h; cases h
  · simp [freeVars]
  · simp [freeVars]
  · simp [openBVar]
  · simp [openBVar]

/-- Control 6 (negative): duplicating a name in `["n", "n"]` (violating `Nodup`)
destroys uniqueness — two distinct fresh depth-2 patterns open at `["n", "n"]`
to `Yes n`. -/
theorem control_duplicate_names_not_unique :
    ∃ g₁ g₂ : Pattern,
      g₁ ≠ g₂ ∧
      lc_at 2 g₁ = true ∧ lc_at 2 g₂ = true ∧
      "n" ∉ freeVars g₁ ∧ "n" ∉ freeVars g₂ ∧
      openNames 0 ["n", "n"] g₁ = .apply "Yes" [.fvar "n"] ∧
      openNames 0 ["n", "n"] g₂ = .apply "Yes" [.fvar "n"] := by
  refine ⟨.apply "Yes" [.bvar 1], .apply "Yes" [.bvar 0], ?_, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro h; cases h
  · simp [freeVars]
  · simp [freeVars]
  · simp [openNames, openBVar]
  · simp [openNames, openBVar]

/-- Control 7 (positive): chained fresh-name elimination derives the exact MGU
continuation `Yes (P (F A) A)` directly without an explicit substitution list. -/
theorem control_unify_chain_mgu :
    FreshSteps
      ([(.fvar "n", .apply "F" [.fvar "m"]), (.fvar "m", .apply "A" [])],
       .apply "Yes" [.apply "P" [.fvar "n", .fvar "m"]])
      ([],
       .apply "Yes" [.apply "P" [.apply "F" [.apply "A" []], .apply "A" []]]) := by
  have h1 : FreshStep
      ([(.fvar "n", .apply "F" [.fvar "m"]), (.fvar "m", .apply "A" [])],
       .apply "Yes" [.apply "P" [.fvar "n", .fvar "m"]])
      ([(.fvar "m", .apply "A" [])],
       .apply "Yes" [.apply "P" [.apply "F" [.fvar "m"], .fvar "m"]]) := by
    have hfresh1 : "n" ∉ freeVars (.apply "F" [.fvar "m"]) := by
      simp [freeVars]
    have hs := FreshStep.elim "n" (.apply "F" [.fvar "m"])
      [(.fvar "m", .apply "A" [])]
      (.apply "Yes" [.apply "P" [.fvar "n", .fvar "m"]]) hfresh1
    simpa [substPairByOpen, openBVar, closeFVar] using hs
  have h2 : FreshStep
      ([(.fvar "m", .apply "A" [])],
       .apply "Yes" [.apply "P" [.apply "F" [.fvar "m"], .fvar "m"]])
      ([],
       .apply "Yes" [.apply "P" [.apply "F" [.apply "A" []], .apply "A" []]]) := by
    have hfresh2 : "m" ∉ freeVars (.apply "A" []) := by
      simp [freeVars]
    have hs := FreshStep.elim "m" (.apply "A" []) []
      (.apply "Yes" [.apply "P" [.apply "F" [.fvar "m"], .fvar "m"]]) hfresh2
    simpa [openBVar, closeFVar] using hs
  exact Relation.ReflTransGen.head h1 (Relation.ReflTransGen.single h2)

/-- Control 8 (negative): cyclic equation `n = F n` is unsolvable by the occurs
check. -/
theorem control_occurs_check_unsolvable :
    ¬ ∃ σ : Val, Unifies σ [(.fvar "n", .apply "F" [.fvar "n"])] := by
  rintro ⟨σ, hσ⟩
  have hhead := hσ (.fvar "n", .apply "F" [.fvar "n"]) List.mem_cons_self
  have hfo : IsFOTerm (.apply "F" [.fvar "n"]) := by
    refine IsFOTerm.apply "F" [.fvar "n"] ?_
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact IsFOTerm.fvar "n"
    · cases ha
  exact no_unifier_of_occurs hfo (by simp [freeVars]) (by intro h; cases h) ⟨σ, hhead⟩

/-- Control 9 (positive): `FreshSteps` instantiates a continuation containing a
lambda binder cleanly without capturing `.bvar 0`. -/
theorem control_unify_continuation_binder :
    FreshSteps
      ([(.apply "Pair" [.fvar "x", .apply "B" []],
         .apply "Pair" [.apply "A" [], .fvar "y"])],
       .lambda (some "z") (.apply "Triple" [.bvar 0, .fvar "x", .fvar "y"]))
      ([],
       .lambda (some "z") (.apply "Triple" [.bvar 0, .apply "A" [], .apply "B" []])) := by
  have h1 : FreshStep
      ([(.apply "Pair" [.fvar "x", .apply "B" []],
         .apply "Pair" [.apply "A" [], .fvar "y"])],
       .lambda (some "z") (.apply "Triple" [.bvar 0, .fvar "x", .fvar "y"]))
      ([(.fvar "x", .apply "A" []), (.apply "B" [], .fvar "y")],
       .lambda (some "z") (.apply "Triple" [.bvar 0, .fvar "x", .fvar "y"])) := by
    have hs := FreshStep.decompose "Pair" [.fvar "x", .apply "B" []]
      [.apply "A" [], .fvar "y"] []
      (.lambda (some "z") (.apply "Triple" [.bvar 0, .fvar "x", .fvar "y"])) rfl
    simpa only [List.zip_cons_cons, List.zip_nil_left, List.append_nil] using hs
  have h2 : FreshStep
      ([(.fvar "x", .apply "A" []), (.apply "B" [], .fvar "y")],
       .lambda (some "z") (.apply "Triple" [.bvar 0, .fvar "x", .fvar "y"]))
      ([(.apply "B" [], .fvar "y")],
       .lambda (some "z") (.apply "Triple" [.bvar 0, .apply "A" [], .fvar "y"])) := by
    have hs := FreshStep.elim "x" (.apply "A" []) [(.apply "B" [], .fvar "y")]
      (.lambda (some "z") (.apply "Triple" [.bvar 0, .fvar "x", .fvar "y"]))
      (by simp [freeVars])
    simpa [substPairByOpen, openBVar, closeFVar] using hs
  have h3 : FreshStep
      ([(.apply "B" [], .fvar "y")],
       .lambda (some "z") (.apply "Triple" [.bvar 0, .apply "A" [], .fvar "y"]))
      ([(.fvar "y", .apply "B" [])],
       .lambda (some "z") (.apply "Triple" [.bvar 0, .apply "A" [], .fvar "y"])) :=
    FreshStep.orient (.apply "B" []) "y" [] _ rfl
  have h4 : FreshStep
      ([(.fvar "y", .apply "B" [])],
       .lambda (some "z") (.apply "Triple" [.bvar 0, .apply "A" [], .fvar "y"]))
      ([],
       .lambda (some "z") (.apply "Triple" [.bvar 0, .apply "A" [], .apply "B" []])) := by
    have hs := FreshStep.elim "y" (.apply "B" []) []
      (.lambda (some "z") (.apply "Triple" [.bvar 0, .apply "A" [], .fvar "y"]))
      (by simp [freeVars])
    simpa [openBVar, closeFVar] using hs
  exact Relation.ReflTransGen.head h1
    (Relation.ReflTransGen.head h2
      (Relation.ReflTransGen.head h3
        (Relation.ReflTransGen.single h4)))

/-- Control 10 (negative): constructor clash `F x = G x` has no unifier. -/
theorem control_constructor_clash_unsolvable :
    ¬ ∃ σ : Val, Unifies σ [(.apply "F" [.fvar "x"], .apply "G" [.fvar "x"])] := by
  rintro ⟨σ, hσ⟩
  have hhead := hσ (.apply "F" [.fvar "x"], .apply "G" [.fvar "x"]) List.mem_cons_self
  exact no_unifier_of_clash (by decide) ⟨σ, hhead⟩

end Mettapedia.GSLT.LanguageDef.FreshNameUnification
