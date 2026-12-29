module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.DelimitedControl
public import Mettapedia.Logic.TierZero.QDag.GSLTProofs
public import Mettapedia.Logic.TierZero.Rights
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Scoped proof-file sessions and resumable per-rule turn scheduling on pure higher-order reflective Transform

This module develops two general constructive theories over pure higher-order
constraint multiset rewriting (`RuleSyntax.Transition` on `Frames.contextual S`)
using only native binders, quotation (`@`), and contextual activation (`*`),
reusing the general ground-space bisimulation `DelimitedControl.GroundBridge`:

1. **Scoped proof-file sessions (`ScopedSessions`).**
   A proof-file session over any rule presentation (`SessionPres R W J`) —
   including any validated GSLT calculus (`ValidatedCalculusLanguageDef`) and any
   Tier-0 kernel presentation (`TierZero.Presentation`) — compiles its ordered
   lines (lexical declarations, ordered givens, proved theorems with line-index
   citations, and unrecognized/incomplete directives) into a nested higher-order
   quoted continuation `@(sc. rest)`. Checking line `i` activates `*` the quoted
   tail with the extended scope only when line `i` is well-scoped (fresh name,
   declared term dependencies, strictly backward statement citations `j < i`) and
   justified by a recognized rule.
   * `session_transform_adequate`: exact equivalence between reaching `aAccepted`
     in pure HO `RuleSyntax.Transition` and ordered scoped session validity.
   * `session_no_forward_citation`: any citation `j ≥ i` prevents acceptance
     regardless of whether line `j` is validly proved later.
   * `unrecognized_session_never_accepted` and `unrecognized_session_stays_unevaluated`:
     unrecognized rules or incomplete directives remain suspended/unevaluated
     (terminal `aStep`), never accepted and never spuriously refused.
   * `rule_edit_proof_survival` and `rule_edit_invalidates_dependent`: editing a
     rule subset `E` preserves exact HO Transform replay of every dependency-closed
     slice (in particular `coneMask`) disjoint from `E`, while invalidating slices
     that genuinely depend on a broken rule in `E`.
   * Bridges to `GSLTCalculus.signature`, `GSLTProofs.Yields`,
     `InferenceChecker.Derivation`, and `Rights.KStep` / `TierZero.Derivable`.

2. **Resumable per-rule budgeted turn scheduling (`ResumableScheduling`).**
   Over any finitely rule-labeled search system (`SearchSystem R Cfg Ans`),
   resumable per-rule allowances are realized directly in `RuleSyntax` by
   quoting (`@`) suspended branch continuations `sQuote (aRun (.var .zero) item)`
   when a branch's per-rule allowance runs out, and activating (`*`) them on
   their next round-robin turn with a replenished allowance vector.
   * `resumable_turn_sound`: every answer produced in any reachable state of
     `schedProgram` (under any allowance vector) is a genuine answer of
     unrestricted nondeterministic HO Transform (`unrestrictedProgram`).
   * `resumable_round_robin_complete`: under any strictly positive per-rule
     allowance vector (`∀ r, 1 ≤ allowance r`), every answer reachable in `N`
     steps of unrestricted nondeterministic evaluation is produced within at most
     `2 * N + 1` rounds even alongside infinitely diverging sibling branches.
   * `suspended_distinct_from_refused`: separates `answered`, `exhausted`, and
     `suspended`, proving that `exhausted` certifies unreachability while
     `suspended` may still harbor an answer in a later round.

3. **Separating controls (`Controls`).**
   Three positive and three negative constructive controls, all verified
   directly in the Lean kernel. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.SessionScheduling

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Interface (Frames)
open Interface.Frames (Frame contextual)
open Contextual (Terms declarations)
open DelimitedControl.GroundBridge

/-! ## Generic helper for single-atom multiset steps -/

section MultisetHelpers

private theorem multiset_singleton_le_singleton_iff {α : Type} (x y : α) :
    ({x} : Multiset α) ≤ {y} ↔ x = y := by
  constructor
  · intro h
    have hm : x ∈ ({y} : Multiset α) := Multiset.mem_of_le h (Multiset.mem_singleton_self x)
    exact Multiset.mem_singleton.mp hm
  · rintro rfl
    exact le_rfl

private theorem multiset_ofList_le_singleton_cases {α : Type} {xs : List α} {a : α}
    (h : Multiset.ofList xs ≤ {a}) : xs = [] ∨ xs = [a] := by
  cases xs with
  | nil => exact Or.inl rfl
  | cons x rest =>
      cases rest with
      | nil =>
          have hx : x = a := (multiset_singleton_le_singleton_iff x a).mp (by simpa using h)
          exact Or.inr (hx ▸ rfl)
      | cons y tail =>
          have hcard := Multiset.card_le_card h
          simp at hcard

private theorem multiset_ofList_add_le_singleton {α : Type} {xs ys : List α} {a : α}
    (h : Multiset.ofList xs + Multiset.ofList ys ≤ {a}) :
    (xs = [] ∧ (ys = [] ∨ ys = [a])) ∨ (xs = [a] ∧ ys = []) := by
  have h1 : Multiset.ofList (xs ++ ys) ≤ {a} := by
    simpa [Multiset.coe_add] using h
  rcases multiset_ofList_le_singleton_cases h1 with hnil | hsing
  · have hxy := List.append_eq_nil_iff.mp hnil
    exact Or.inl ⟨hxy.1, Or.inl hxy.2⟩
  · cases xs with
    | nil => exact Or.inl ⟨rfl, Or.inr hsing⟩
    | cons x xs' =>
        cases xs' with
        | nil =>
            simp only [List.cons_append, List.nil_append, List.cons.injEq] at hsing
            exact Or.inr ⟨hsing.1 ▸ rfl, hsing.2⟩
        | cons _ _ => simp at hsing

private theorem multiset_ofList_pair_eq_singleton_false {α : Type} (x y z : α) :
    ¬ (Multiset.ofList [x, y] ≤ ({z} : Multiset α)) := by
  intro h
  have hc := Multiset.card_le_card h
  simp at hc

private theorem multiset_singleton_inj {α : Type} {x y : α}
    (h : ({x} : Multiset α) = {y}) : x = y :=
  Multiset.mem_singleton.mp (h ▸ Multiset.mem_singleton_self x)

private theorem includeTerm_empty_unincludeTerm {S : Signature} {Γ : Ctx S} {sort : S.Srt}
    (t : Term (signature S Empty.elim) Γ sort) :
    Rigid.includeTerm Empty.elim (unincludeTerm (S := S) t) = t :=
  includeTerm_unincludeTerm t

private theorem multiset_pair_replace {α : Type} [DecidableEq α] (x x' y : α) :
    (Multiset.ofList [x', y] : Multiset α) =
      Multiset.ofList [x, y] - Multiset.ofList [x] + Multiset.ofList [x'] := by
  change ({x', y} : Multiset α) = {x, y} - {x} + {x'}
  rw [show ({x, y} : Multiset α) = {x} + {y} from rfl, add_tsub_cancel_left, add_comm]
  rfl

private theorem instantiateObservation_observe_eq_label {S : Signature} {V : Type}
    {α : V → MetaArity S} {s : S.Srt} {h : Assignment α (ground S).arity}
    {u : Term (signature S α) [] s} {a : Term S [] s}
    (heq : instantiateObservation h (observe u) = label (ground S) a) :
    instantiate h u = Rigid.includeTerm (ground S).arity a :=
  observe_injective (by simpa only [instantiateObservation_observe, label] using heq)

private theorem instantiateObservation_observe_of_eq {S : Signature} {V : Type}
    {α : V → MetaArity S} {s : S.Srt} {h : Assignment α (ground S).arity}
    {u : Term (signature S α) [] s} {a : Term S [] s}
    (heq : instantiate h u = Rigid.includeTerm (ground S).arity a) :
    instantiateObservation h (observe u) = label (ground S) a := by
  rw [instantiateObservation_observe, label, heq]

private theorem ground_eq_of_observe_eq {S : Signature} {V : Type}
    {α : V → MetaArity S} {s : S.Srt} {h : Assignment α (ground S).arity}
    {u : Term (signature S α) [] s} {t g : Term S [] s}
    (hObs : instantiateObservation h (observe u) = label (ground S) t)
    (hInst : instantiate h u = Rigid.includeTerm (ground S).arity g) :
    t = g :=
  Rigid.include_injective (ground S).arity t g
    ((instantiateObservation_observe_eq_label hObs).symm.trans hInst)

end MultisetHelpers

/-! ============================================================================
# Part I: Scoped Proof-File Sessions on Pure HO Reflective Transform
============================================================================ -/

namespace ScopedSessions

section CoreSemantics

variable {Name DefBody R W J : Type}

/-- A rule presentation specifying which rule names are recognized (installed)
and how recognized rules check `(witness, premises, conclusion)`. -/
structure SessionPres (R W J : Type) where
  recognized : R → Bool
  checkRule  : R → W → List J → J → Bool

/-- A single line in a scoped proof-file session. -/
inductive SessionLine (Name DefBody R W J : Type) where
  /-- Lexical or constant declaration introducing `name`, citing only prior names `termDeps`. -/
  | decl (name : Name) (body : DefBody) (termDeps : List Name)
  /-- Ordered given / local hypothesis introducing `name` and statement `claim`. -/
  | given (name : Name) (claim : J) (termDeps : List Name)
  /-- Proved theorem / lemma introducing `name` and `claim`, justified by `ruleId`,
      witness `witness`, ordered prior line indices `refs`, and lexical deps `termDeps`. -/
  | thm (name : Name) (claim : J) (ruleId : R) (witness : W) (refs : List Nat) (termDeps : List Name)
  /-- Unrecognized or incomplete directive: left unevaluated by pure HO Transform. -/
  | unknown (tag : Name)

def SessionLine.name? : SessionLine Name DefBody R W J → Option Name
  | .decl n _ _ => some n
  | .given n _ _ => some n
  | .thm n _ _ _ _ _ => some n
  | .unknown _ => none

def SessionLine.termDeps : SessionLine Name DefBody R W J → List Name
  | .decl _ _ ds => ds
  | .given _ _ ds => ds
  | .thm _ _ _ _ _ ds => ds
  | .unknown _ => []

def SessionLine.refs : SessionLine Name DefBody R W J → List Nat
  | .thm _ _ _ _ rs _ => rs
  | _ => []

def SessionLine.ruleId? : SessionLine Name DefBody R W J → Option R
  | .thm _ _ r _ _ _ => some r
  | _ => none

/-- Entry stored in the chronological scope of an executing proof-file session. -/
inductive ScopeEntry (Name DefBody J : Type) where
  | declEntry (name : Name) (body : DefBody)
  | givenEntry (name : Name) (claim : J)
  | thmEntry (name : Name) (claim : J)

def ScopeEntry.name : ScopeEntry Name DefBody J → Name
  | .declEntry n _ => n
  | .givenEntry n _ => n
  | .thmEntry n _ => n

def ScopeEntry.stmt? : ScopeEntry Name DefBody J → Option J
  | .declEntry _ _ => none
  | .givenEntry _ j => some j
  | .thmEntry _ j => some j

/-- Accumulated scope of a proof-file session, indexed chronologically `0, 1, ..., len - 1`. -/
structure SessionScope (Name DefBody J : Type) where
  entries : List (ScopeEntry Name DefBody J)

def SessionScope.empty : SessionScope Name DefBody J := ⟨[]⟩

def SessionScope.len (sc : SessionScope Name DefBody J) : Nat := sc.entries.length

def SessionScope.push (sc : SessionScope Name DefBody J) (e : ScopeEntry Name DefBody J) :
    SessionScope Name DefBody J :=
  ⟨sc.entries ++ [e]⟩

def SessionScope.hasName [DecidableEq Name] (sc : SessionScope Name DefBody J) (n : Name) : Bool :=
  sc.entries.any (fun e => decide (e.name = n))

def SessionScope.givens (sc : SessionScope Name DefBody J) : List J :=
  sc.entries.filterMap fun
    | .givenEntry _ j => some j
    | _ => none

def SessionScope.stmts (sc : SessionScope Name DefBody J) : List J :=
  sc.entries.filterMap ScopeEntry.stmt?

def SessionScope.thms (sc : SessionScope Name DefBody J) : List J :=
  sc.entries.filterMap fun
    | .thmEntry _ j => some j
    | _ => none

theorem SessionScope.hasName_iff [DecidableEq Name] (sc : SessionScope Name DefBody J) (n : Name) :
    sc.hasName n = true ↔ ∃ e ∈ sc.entries, e.name = n := by
  simp [SessionScope.hasName]

/-- Citation resolution errors for theorem line references. -/
inductive CiteError where
  | forwardRef (idx : Nat)
  | nonStmtRef (idx : Nat)
deriving DecidableEq

/-- Resolve a single prior line index against the accumulated scope. -/
def resolveRef (sc : SessionScope Name DefBody J) (idx : Nat) : Except CiteError J :=
  match sc.entries[idx]? with
  | none => .error (.forwardRef idx)
  | some e =>
      match e.stmt? with
      | none => .error (.nonStmtRef idx)
      | some j => .ok j

/-- Resolve an ordered list of prior line indices against the accumulated scope. -/
def resolveRefs (sc : SessionScope Name DefBody J) : List Nat → Except CiteError (List J)
  | [] => .ok []
  | idx :: rest =>
      match resolveRef sc idx with
      | .error err => .error err
      | .ok j =>
          match resolveRefs sc rest with
          | .error err => .error err
          | .ok js => .ok (j :: js)

theorem resolveRef_index_lt {sc : SessionScope Name DefBody J} {idx : Nat} {j : J}
    (h : resolveRef sc idx = .ok j) : idx < sc.entries.length := by
  unfold resolveRef at h
  cases hget : sc.entries[idx]? with
  | none => simp [hget] at h
  | some e => exact (List.getElem?_eq_some_iff.mp hget).1

theorem resolveRef_mem_stmts {sc : SessionScope Name DefBody J} {idx : Nat} {j : J}
    (h : resolveRef sc idx = .ok j) : j ∈ sc.stmts := by
  unfold resolveRef at h
  cases hget : sc.entries[idx]? with
  | none => simp [hget] at h
  | some e =>
      simp only [hget] at h
      cases hst : e.stmt? with
      | none => simp [hst] at h
      | some j' =>
          simp only [hst, Except.ok.injEq] at h
          subst h
          exact List.mem_filterMap.mpr ⟨e, List.mem_of_getElem? hget, hst⟩

theorem resolveRefs_indices_lt {sc : SessionScope Name DefBody J} {refs : List Nat} {ps : List J}
    (h : resolveRefs sc refs = .ok ps) : ∀ idx ∈ refs, idx < sc.entries.length := by
  induction refs generalizing ps with
  | nil => intro _ hm; cases hm
  | cons idx rest ih =>
      unfold resolveRefs at h
      cases hr : resolveRef sc idx with
      | error e => simp [hr] at h
      | ok j =>
          simp only [hr] at h
          cases hrest : resolveRefs sc rest with
          | error e => simp [hrest] at h
          | ok js =>
              intro x hx
              rcases List.mem_cons.mp hx with rfl | htail
              · exact resolveRef_index_lt hr
              · exact ih hrest x htail

theorem resolveRefs_mem_stmts {sc : SessionScope Name DefBody J} {refs : List Nat} {ps : List J}
    (h : resolveRefs sc refs = .ok ps) : ∀ p ∈ ps, p ∈ sc.stmts := by
  induction refs generalizing ps with
  | nil =>
      simp only [resolveRefs, Except.ok.injEq] at h
      subst h
      intro _ hm; cases hm
  | cons idx rest ih =>
      unfold resolveRefs at h
      cases hr : resolveRef sc idx with
      | error e => simp [hr] at h
      | ok j =>
          simp only [hr] at h
          cases hrest : resolveRefs sc rest with
          | error e => simp [hrest] at h
          | ok js =>
              simp only [hrest, Except.ok.injEq] at h
              subst h
              intro p hp
              rcases List.mem_cons.mp hp with rfl | htail
              · exact resolveRef_mem_stmts hr
              · exact ih hrest p htail

theorem resolveRefs_not_ok_of_ge {sc : SessionScope Name DefBody J} {refs : List Nat}
    {idx : Nat} (hMem : idx ∈ refs) (hGe : sc.entries.length ≤ idx) :
    ∀ ps, resolveRefs sc refs ≠ .ok ps := by
  intro ps hOk
  have hLt := resolveRefs_indices_lt hOk idx hMem
  omega

/-- Explicit rejection reasons for recognized, well-formed lines that violate scoping or proof rules. -/
inductive RejectReason where
  | dupName
  | badTermDep
  | forwardCite
  | nonStmtCite
  | ruleFailed
deriving DecidableEq

/-- Three-way outcome of checking a single session line in scope `sc`. -/
inductive LineStepResult (Name DefBody J : Type) where
  | accept (nextScope : SessionScope Name DefBody J)
  | reject (reason : RejectReason)
  | unevaluated

/-- Single-line scoped checker over `pres`. Unrecognized rules and `.unknown` lines
yield `.unevaluated` rather than `.accept` or `.reject`. -/
def evalLine [DecidableEq Name] (pres : SessionPres R W J)
    (sc : SessionScope Name DefBody J) :
    SessionLine Name DefBody R W J → LineStepResult Name DefBody J
  | .decl name body termDeps =>
      if sc.hasName name then .reject .dupName
      else if !(termDeps.all sc.hasName) then .reject .badTermDep
      else .accept (sc.push (.declEntry name body))
  | .given name claim termDeps =>
      if sc.hasName name then .reject .dupName
      else if !(termDeps.all sc.hasName) then .reject .badTermDep
      else .accept (sc.push (.givenEntry name claim))
  | .thm name claim r w refs termDeps =>
      if !pres.recognized r then .unevaluated
      else if sc.hasName name then .reject .dupName
      else if !(termDeps.all sc.hasName) then .reject .badTermDep
      else
        match resolveRefs sc refs with
        | .error (.forwardRef _) => .reject .forwardCite
        | .error (.nonStmtRef _) => .reject .nonStmtCite
        | .ok premises =>
            if pres.checkRule r w premises claim then
              .accept (sc.push (.thmEntry name claim))
            else
              .reject .ruleFailed
  | .unknown _ => .unevaluated

/-- Relational single-line acceptance specification. -/
inductive LineAccepted [DecidableEq Name] (pres : SessionPres R W J)
    (sc : SessionScope Name DefBody J) :
    SessionLine Name DefBody R W J → SessionScope Name DefBody J → Prop where
  | decl {name body termDeps}
      (hFresh : sc.hasName name = false)
      (hDeps : ∀ d ∈ termDeps, sc.hasName d = true) :
      LineAccepted pres sc (.decl name body termDeps) (sc.push (.declEntry name body))
  | given {name claim termDeps}
      (hFresh : sc.hasName name = false)
      (hDeps : ∀ d ∈ termDeps, sc.hasName d = true) :
      LineAccepted pres sc (.given name claim termDeps) (sc.push (.givenEntry name claim))
  | thm {name claim r w refs termDeps premises}
      (hRec : pres.recognized r = true)
      (hFresh : sc.hasName name = false)
      (hDeps : ∀ d ∈ termDeps, sc.hasName d = true)
      (hRefs : resolveRefs sc refs = .ok premises)
      (hCheck : pres.checkRule r w premises claim = true) :
      LineAccepted pres sc (.thm name claim r w refs termDeps) (sc.push (.thmEntry name claim))

theorem evalLine_accept_iff [DecidableEq Name] (pres : SessionPres R W J)
    (sc : SessionScope Name DefBody J) (l : SessionLine Name DefBody R W J)
    (sc' : SessionScope Name DefBody J) :
    evalLine pres sc l = .accept sc' ↔ LineAccepted pres sc l sc' := by
  constructor
  · intro h
    cases l with
    | decl name body termDeps =>
        unfold evalLine at h
        by_cases hf : sc.hasName name = true
        · simp [hf] at h
        · have hf' : sc.hasName name = false := Bool.eq_false_iff.mpr hf
          by_cases hd : termDeps.all sc.hasName = true
          · simp only [hf', hd, Bool.false_eq_true, ↓reduceIte, Bool.not_true,
              LineStepResult.accept.injEq] at h
            subst h
            exact .decl hf' (List.all_eq_true.mp hd)
          · simp [hf', hd] at h
    | given name claim termDeps =>
        unfold evalLine at h
        by_cases hf : sc.hasName name = true
        · simp [hf] at h
        · have hf' : sc.hasName name = false := Bool.eq_false_iff.mpr hf
          by_cases hd : termDeps.all sc.hasName = true
          · simp only [hf', hd, Bool.false_eq_true, ↓reduceIte, Bool.not_true,
              LineStepResult.accept.injEq] at h
            subst h
            exact .given hf' (List.all_eq_true.mp hd)
          · simp [hf', hd] at h
    | thm name claim r w refs termDeps =>
        unfold evalLine at h
        by_cases hr : pres.recognized r = true
        · by_cases hf : sc.hasName name = true
          · simp [hr, hf] at h
          · have hf' : sc.hasName name = false := Bool.eq_false_iff.mpr hf
            by_cases hd : termDeps.all sc.hasName = true
            · simp only [hr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hf', hd] at h
              cases hres : resolveRefs sc refs with
              | error err => cases err <;> simp [hres] at h
              | ok premises =>
                  simp only [hres] at h
                  by_cases hc : pres.checkRule r w premises claim = true
                  · simp only [hc, ↓reduceIte, LineStepResult.accept.injEq] at h
                    subst h
                    exact .thm hr hf' (List.all_eq_true.mp hd) hres hc
                  · simp [hc] at h
            · simp [hr, hf', hd] at h
        · have hr' : pres.recognized r = false := Bool.eq_false_iff.mpr hr
          simp [hr'] at h
    | unknown tag =>
        simp [evalLine] at h
  · intro h
    cases h with
    | decl hFresh hDeps =>
        simp [evalLine, hFresh, List.all_eq_true.mpr hDeps]
    | given hFresh hDeps =>
        simp [evalLine, hFresh, List.all_eq_true.mpr hDeps]
    | thm hRec hFresh hDeps hRefs hCheck =>
        simp [evalLine, hRec, hFresh, List.all_eq_true.mpr hDeps, hRefs, hCheck]

/-- Relational acceptance of a proof-file session from an initial scope `sc`. -/
inductive SessionAcceptedFrom [DecidableEq Name] (pres : SessionPres R W J) :
    SessionScope Name DefBody J → List (SessionLine Name DefBody R W J) →
    SessionScope Name DefBody J → Prop where
  | nil (sc : SessionScope Name DefBody J) :
      SessionAcceptedFrom pres sc [] sc
  | cons {sc sc1 sc2 : SessionScope Name DefBody J}
      {l : SessionLine Name DefBody R W J} {rest : List (SessionLine Name DefBody R W J)}
      (hLine : LineAccepted pres sc l sc1)
      (hRest : SessionAcceptedFrom pres sc1 rest sc2) :
      SessionAcceptedFrom pres sc (l :: rest) sc2

/-- Whole-file scoped session acceptance starting from the empty scope. -/
def SessionAccepted [DecidableEq Name] (pres : SessionPres R W J)
    (lines : List (SessionLine Name DefBody R W J))
    (finalScope : SessionScope Name DefBody J) : Prop :=
  SessionAcceptedFrom pres SessionScope.empty lines finalScope

theorem SessionAcceptedFrom.len_eq [DecidableEq Name] {pres : SessionPres R W J}
    {sc finalScope : SessionScope Name DefBody J}
    {lines : List (SessionLine Name DefBody R W J)}
    (h : SessionAcceptedFrom pres sc lines finalScope) :
    finalScope.entries.length = sc.entries.length + lines.length := by
  induction h with
  | nil sc => simp
  | cons hLine _ ih =>
      cases hLine <;> simp [SessionScope.push] at ih ⊢ <;> omega

theorem LineAccepted.push_len [DecidableEq Name] {pres : SessionPres R W J}
    {sc sc' : SessionScope Name DefBody J} {l : SessionLine Name DefBody R W J}
    (h : LineAccepted pres sc l sc') :
    sc'.entries.length = sc.entries.length + 1 := by
  cases h <;> simp [SessionScope.push]

theorem LineAccepted.entry_name [DecidableEq Name] {pres : SessionPres R W J}
    {sc sc' : SessionScope Name DefBody J} {l : SessionLine Name DefBody R W J}
    (h : LineAccepted pres sc l sc') :
    ∃ e, sc' = sc.push e ∧ l.name? = some e.name := by
  cases h with
  | decl => exact ⟨_, rfl, rfl⟩
  | given => exact ⟨_, rfl, rfl⟩
  | thm => exact ⟨_, rfl, rfl⟩

/-- Functional whole-session outcome. -/
inductive SessionOutcome (Name DefBody J : Type) where
  | accepted (finalScope : SessionScope Name DefBody J)
  | rejected (atScope : SessionScope Name DefBody J) (reason : RejectReason)
  | unevaluated (atScope : SessionScope Name DefBody J)

def evalSessionFrom [DecidableEq Name] (pres : SessionPres R W J) :
    SessionScope Name DefBody J → List (SessionLine Name DefBody R W J) →
    SessionOutcome Name DefBody J
  | sc, [] => .accepted sc
  | sc, l :: rest =>
      match evalLine pres sc l with
      | .accept sc' => evalSessionFrom pres sc' rest
      | .reject reason => .rejected sc reason
      | .unevaluated => .unevaluated sc

def evalSession [DecidableEq Name] (pres : SessionPres R W J)
    (lines : List (SessionLine Name DefBody R W J)) : SessionOutcome Name DefBody J :=
  evalSessionFrom pres SessionScope.empty lines

theorem evalSessionFrom_accepted_iff [DecidableEq Name] (pres : SessionPres R W J)
    (sc : SessionScope Name DefBody J) (lines : List (SessionLine Name DefBody R W J))
    (finalScope : SessionScope Name DefBody J) :
    evalSessionFrom pres sc lines = .accepted finalScope ↔
      SessionAcceptedFrom pres sc lines finalScope := by
  induction lines generalizing sc with
  | nil =>
      simp only [evalSessionFrom, SessionOutcome.accepted.injEq]
      constructor
      · rintro rfl; exact .nil sc
      · intro h; cases h; rfl
  | cons l rest ih =>
      simp only [evalSessionFrom]
      cases hstep : evalLine pres sc l with
      | accept sc' =>
          rw [ih sc']
          have hLine := (evalLine_accept_iff pres sc l sc').mp hstep
          constructor
          · exact SessionAcceptedFrom.cons hLine
          · intro hAcc
            cases hAcc with
            | cons hL hR =>
                have hEq := (evalLine_accept_iff pres sc l _).mpr hL
                rw [hstep] at hEq
                cases hEq
                exact hR
      | reject reason =>
          constructor
          · intro h; cases h
          · intro hAcc
            cases hAcc with
            | cons hL _ =>
                have hEq := (evalLine_accept_iff pres sc l _).mpr hL
                rw [hstep] at hEq
                cases hEq
      | unevaluated =>
          constructor
          · intro h; cases h
          · intro hAcc
            cases hAcc with
            | cons hL _ =>
                have hEq := (evalLine_accept_iff pres sc l _).mpr hL
                rw [hstep] at hEq
                cases hEq

end CoreSemantics

/-! ### Pure HO Reflective Transform encoding (`sessionSig` & `sessionProgram`) -/

section HOTransformEncoding

variable {Name DefBody R W J : Type}

/-- Sorts of the higher-order reflective proof-file session calculus.
`cont` quotes (`@`) a session tail abstracted over the accumulated `.scope`. -/
inductive SessionSrt where
  | atom
  | scope
  | line
  | cont
  | reason
deriving DecidableEq

/-- Operators of the higher-order reflective proof-file session signature. -/
inductive SessionOp (Name DefBody R W J : Type) : SessionSrt → Type where
  | scLit (sc : SessionScope Name DefBody J) : SessionOp Name DefBody R W J .scope
  | lLit (l : SessionLine Name DefBody R W J) : SessionOp Name DefBody R W J .line
  | rLit (r : RejectReason) : SessionOp Name DefBody R W J .reason
  | sQuote : SessionOp Name DefBody R W J .cont
  | aStep : SessionOp Name DefBody R W J .atom
  | aAccepted : SessionOp Name DefBody R W J .atom
  | aRejected : SessionOp Name DefBody R W J .atom

def sessionArity : {s : SessionSrt} → SessionOp Name DefBody R W J s →
    List (List SessionSrt × SessionSrt)
  | _, .scLit _ => []
  | _, .lLit _ => []
  | _, .rLit _ => []
  | _, .sQuote => [([.scope], .atom)]
  | _, .aStep => [([], .scope), ([], .line), ([], .cont)]
  | _, .aAccepted => [([], .scope)]
  | _, .aRejected => [([], .scope), ([], .reason)]

/-- Native many-sorted binding signature for scoped proof-file sessions. -/
abbrev sessionSig (Name DefBody R W J : Type) : Signature where
  Srt := SessionSrt
  Op := SessionOp Name DefBody R W J
  arity := sessionArity

local notation "SSig" => sessionSig Name DefBody R W J

def scLit {Γ : Ctx SSig} (sc : SessionScope Name DefBody J) : Term SSig Γ .scope :=
  .op (.scLit sc) .nil

def lLit {Γ : Ctx SSig} (l : SessionLine Name DefBody R W J) : Term SSig Γ .line :=
  .op (.lLit l) .nil

def rLit {Γ : Ctx SSig} (r : RejectReason) : Term SSig Γ .reason :=
  .op (.rLit r) .nil

def sQuote {Γ : Ctx SSig} (k : Term SSig (.scope :: Γ) .atom) : Term SSig Γ .cont :=
  .op .sQuote (.cons k .nil)

def aStep {Γ : Ctx SSig} (sc : Term SSig Γ .scope) (l : Term SSig Γ .line)
    (k : Term SSig Γ .cont) : Term SSig Γ .atom :=
  .op .aStep (.cons sc (.cons l (.cons k .nil)))

def aAccepted {Γ : Ctx SSig} (sc : Term SSig Γ .scope) : Term SSig Γ .atom :=
  .op .aAccepted (.cons sc .nil)

def aRejected {Γ : Ctx SSig} (sc : Term SSig Γ .scope) (r : Term SSig Γ .reason) :
    Term SSig Γ .atom :=
  .op .aRejected (.cons sc (.cons r .nil))

/-- Native activation (`*`) of a quoted scope continuation `k : [.scope] ⊢ .atom` at `sc`. -/
def instScope (k : Term SSig [.scope] .atom) (sc : Term SSig [] .scope) : Term SSig [] .atom :=
  OSLF.Binding.bind (argsToSub (S := SSig) (.cons sc .nil)) k

/-- Weaken a 1-scope term past one ignored outer scope binder, keeping `.var .zero`
bound to the innermost scope parameter. -/
def keepInnerScope : Ren SSig [.scope] [.scope, .scope] :=
  fun _ v =>
    match v with
    | .zero => .zero

theorem instScope_lift_keepInnerScope {s : SessionSrt}
    (t : Term SSig [.scope] s) (sc : Term SSig [] .scope) :
    OSLF.Binding.bind (liftSub (argsToSub (S := SSig) (.cons sc .nil)) [.scope])
      (OSLF.Binding.rename keepInnerScope t) = t := by
  rw [OSLF.Binding.bind_rename]
  conv_rhs => rw [← OSLF.Binding.bind_id (S := SSig) t]
  congr 1
  funext srt v
  cases v with
  | zero => rfl
  | succ v' => exact nomatch v'

/-- Compile a proof-file session into a nested higher-order quoted continuation `@(sc. rest)`
abstracted over the accumulated scope. Future lines remain quoted until all prior lines pass. -/
def compileSession : List (SessionLine Name DefBody R W J) → Term SSig [.scope] .atom
  | [] => aAccepted (.var .zero)
  | l :: rest =>
      aStep (.var .zero) (lLit l)
        (sQuote (OSLF.Binding.rename keepInnerScope (compileSession rest)))

theorem instScope_compileSession_nil (sc : SessionScope Name DefBody J) :
    instScope (compileSession (Name := Name) (DefBody := DefBody) (R := R) (W := W) (J := J) [])
      (scLit sc) = aAccepted (scLit sc) := rfl

theorem instScope_compileSession_cons (sc : SessionScope Name DefBody J)
    (l : SessionLine Name DefBody R W J) (rest : List (SessionLine Name DefBody R W J)) :
    instScope (compileSession (l :: rest)) (scLit sc) =
      aStep (scLit sc) (lLit l) (sQuote (compileSession rest)) := by
  change aStep (scLit sc) (lLit l)
      (sQuote (OSLF.Binding.bind (liftSub (argsToSub (S := SSig) (.cons (scLit sc) .nil)) [.scope])
        (OSLF.Binding.rename keepInnerScope (compileSession rest)))) = _
  rw [instScope_lift_keepInnerScope]

/-- Initial ground atom for executing a proof-file session from the empty scope. -/
def initialSessionAtom (lines : List (SessionLine Name DefBody R W J)) : Term SSig [] .atom :=
  instScope (compileSession lines) (scLit SessionScope.empty)

/-- Initial `RuleSyntax.State` carrying `{initialSessionAtom lines}`. -/
def initialSessionState (lines : List (SessionLine Name DefBody R W J)) :
    RuleSyntax.State (Terms SSig) Nat :=
  initialState (aAccepted (scLit SessionScope.empty)) [initialSessionAtom lines]

/-- Single higher-order continuation metavariable frame `$k : ([.scope], .atom)`. -/
abbrev scopeContFrame : Frame SSig := ⟨Unit, fun _ => ([.scope], .atom)⟩

def fScLit {F : Frame SSig} {Γ : Ctx SSig} (sc : SessionScope Name DefBody J) :
    Term (signature SSig F.arity) Γ .scope :=
  .op (.inl (.scLit sc)) .nil

def fLineLit {F : Frame SSig} {Γ : Ctx SSig} (l : SessionLine Name DefBody R W J) :
    Term (signature SSig F.arity) Γ .line :=
  .op (.inl (.lLit l)) .nil

def fReasonLit {F : Frame SSig} {Γ : Ctx SSig} (r : RejectReason) :
    Term (signature SSig F.arity) Γ .reason :=
  .op (.inl (.rLit r)) .nil

def fSQuote {F : Frame SSig} {Γ : Ctx SSig}
    (k : Term (signature SSig F.arity) (.scope :: Γ) .atom) :
    Term (signature SSig F.arity) Γ .cont :=
  .op (.inl .sQuote) (.cons k .nil)

def fAStep {F : Frame SSig} {Γ : Ctx SSig}
    (sc : Term (signature SSig F.arity) Γ .scope)
    (l : Term (signature SSig F.arity) Γ .line)
    (k : Term (signature SSig F.arity) Γ .cont) :
    Term (signature SSig F.arity) Γ .atom :=
  .op (.inl .aStep) (.cons sc (.cons l (.cons k .nil)))

def fARejected {F : Frame SSig} {Γ : Ctx SSig}
    (sc : Term (signature SSig F.arity) Γ .scope)
    (r : Term (signature SSig F.arity) Γ .reason) :
    Term (signature SSig F.arity) Γ .atom :=
  .op (.inl .aRejected) (.cons sc (.cons r .nil))

/-- Native activation `*($k sc')` inside a `RuleSyntax.Rule`. -/
def appScopeCont (sc' : Term (signature SSig (scopeContFrame (Name := Name) (DefBody := DefBody) (R := R) (W := W) (J := J)).arity) [] .scope) :
    Term (signature SSig (scopeContFrame (Name := Name) (DefBody := DefBody) (R := R) (W := W) (J := J)).arity) [] .atom :=
  .op (.inr (.mk ())) (.cons sc' .nil)

/-- Accept rule: consumes `aStep sc l @(k)` and activates `*(@k sc')`. -/
def ruleSessionAccept (sc : SessionScope Name DefBody J) (l : SessionLine Name DefBody R W J)
    (sc' : SessionScope Name DefBody J) : Rule (Terms SSig) where
  locals := scopeContFrame
  body := ⟨[observe (fAStep (fScLit sc) (fLineLit l) (fSQuote (generator scopeContFrame.arity ())))],
           [], [], [],
           [observe (appScopeCont (fScLit sc'))]⟩
  collect := []

/-- Reject rule: consumes `aStep sc l @(k)` on an explicit recognized failure and emits `aRejected`. -/
def ruleSessionReject (sc : SessionScope Name DefBody J) (l : SessionLine Name DefBody R W J)
    (reason : RejectReason) : Rule (Terms SSig) where
  locals := scopeContFrame
  body := ⟨[observe (fAStep (Γ := []) (fScLit sc) (fLineLit l) (fSQuote (generator scopeContFrame.arity ())))],
           [], [], [],
           [observe (fARejected (Γ := []) (fScLit sc) (fReasonLit reason))]⟩
  collect := []

/-- Sites of the pure HO Reflective Transform program for a rule presentation `pres`.
Unrecognized rules and `.unknown` lines have NO rule site and stay unevaluated. -/
inductive SessionRuleSite [DecidableEq Name] (pres : SessionPres R W J) : Type where
  | accept (sc : SessionScope Name DefBody J) (l : SessionLine Name DefBody R W J)
      (sc' : SessionScope Name DefBody J) (h : evalLine pres sc l = .accept sc')
  | reject (sc : SessionScope Name DefBody J) (l : SessionLine Name DefBody R W J)
      (reason : RejectReason) (h : evalLine pres sc l = .reject reason)

/-- Pure HO Reflective Transform program executing proof-file sessions over `pres`. -/
def sessionProgram [DecidableEq Name] (pres : SessionPres R W J) :
    RuleSyntax.Program (Terms SSig) where
  Site := SessionRuleSite (Name := Name) (DefBody := DefBody) pres
  rule
    | .accept sc l sc' _ => ruleSessionAccept sc l sc'
    | .reject sc l reason _ => ruleSessionReject sc l reason

theorem ruleSessionAccept_wellFormed (sc : SessionScope Name DefBody J)
    (l : SessionLine Name DefBody R W J) (sc' : SessionScope Name DefBody J) :
    WellFormedRule SessionSrt.atom (ruleSessionAccept sc l sc') := by
  unfold ruleSessionAccept
  exact {
    noTell := rfl
    noChecks := rfl
    noCollect := rfl
    atMostOneRead := Nat.zero_le 1
    takeShape := by
      intro obs hobs
      cases hobs with
      | head =>
          refine ⟨_, rfl, ?_⟩
          dsimp only [fAStep, fScLit, fLineLit, fSQuote]
          exact RigidMatchable.op (S := SSig) SessionOp.aStep
            (.cons (RigidMatchable.op (S := SSig) (SessionOp.scLit sc) .nil)
              (.cons (RigidMatchable.op (S := SSig) (SessionOp.lLit l) .nil)
                (.cons (RigidMatchable.op (S := SSig) SessionOp.sQuote
                  (.cons (RigidMatchable.gen (S := SSig) (F := scopeContFrame) ()) .nil)) .nil)))
      | tail _ h => cases h
    readShape := by intro _ h; cases h
    prodShape := by
      intro obs hobs
      cases hobs with
      | head => exact ⟨_, rfl⟩
      | tail _ h => cases h
    covered := by
      intro v
      cases v
      refine ⟨observe (fAStep (Γ := []) (fScLit sc) (fLineLit l) (fSQuote (generator scopeContFrame.arity ()))),
        List.mem_append_left _ List.mem_cons_self, ?_⟩
      exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inl rfl))))
  }

theorem ruleSessionReject_wellFormed (sc : SessionScope Name DefBody J)
    (l : SessionLine Name DefBody R W J) (reason : RejectReason) :
    WellFormedRule SessionSrt.atom (ruleSessionReject sc l reason) := by
  unfold ruleSessionReject
  exact {
    noTell := rfl
    noChecks := rfl
    noCollect := rfl
    atMostOneRead := Nat.zero_le 1
    takeShape := by
      intro obs hobs
      cases hobs with
      | head =>
          refine ⟨_, rfl, ?_⟩
          dsimp only [fAStep, fScLit, fLineLit, fSQuote]
          exact RigidMatchable.op (S := SSig) SessionOp.aStep
            (.cons (RigidMatchable.op (S := SSig) (SessionOp.scLit sc) .nil)
              (.cons (RigidMatchable.op (S := SSig) (SessionOp.lLit l) .nil)
                (.cons (RigidMatchable.op (S := SSig) SessionOp.sQuote
                  (.cons (RigidMatchable.gen (S := SSig) (F := scopeContFrame) ()) .nil)) .nil)))
      | tail _ h => cases h
    readShape := by intro _ h; cases h
    prodShape := by
      intro obs hobs
      cases hobs with
      | head => exact ⟨_, rfl⟩
      | tail _ h => cases h
    covered := by
      intro v
      cases v
      refine ⟨observe (fAStep (Γ := []) (fScLit sc) (fLineLit l) (fSQuote (generator scopeContFrame.arity ()))),
        List.mem_append_left _ List.mem_cons_self, ?_⟩
      exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inl rfl))))
  }

theorem sessionProgram_wellFormed [DecidableEq Name] (pres : SessionPres R W J) :
    ∀ r ∈ sessionProgram (Name := Name) (DefBody := DefBody) pres, WellFormedRule SessionSrt.atom r := by
  rintro r ⟨site, rfl⟩
  cases site with
  | accept sc l sc' _ => exact ruleSessionAccept_wellFormed sc l sc'
  | reject sc l reason _ => exact ruleSessionReject_wellFormed sc l reason

private theorem instantiate_fAStep_quote (sc : SessionScope Name DefBody J)
    (l : SessionLine Name DefBody R W J) (k : Term SSig [.scope] .atom) :
    let h : Assignment (scopeContFrame (Name := Name) (DefBody := DefBody) (R := R) (W := W) (J := J)).arity
        (ground SSig).arity :=
      fun _ => Rigid.includeTerm (ground SSig).arity k
    instantiate h (fAStep (fScLit sc) (fLineLit l) (fSQuote (generator scopeContFrame.arity ()))) =
      Rigid.includeTerm (ground SSig).arity (aStep (scLit sc) (lLit l) (sQuote k)) := by
  intro h
  dsimp only [fAStep, fScLit, fLineLit, fSQuote, aStep, scLit, lLit, sQuote,
    instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs]
  rw [instantiate_generator]

private theorem instantiate_appScopeCont
    (k : Term SSig [.scope] .atom) (sc' : SessionScope Name DefBody J) :
    let h : Assignment (scopeContFrame (Name := Name) (DefBody := DefBody) (R := R) (W := W) (J := J)).arity
        (ground SSig).arity :=
      fun _ => Rigid.includeTerm (ground SSig).arity k
    instantiate h (appScopeCont (fScLit sc')) =
      Rigid.includeTerm (ground SSig).arity (instScope k (scLit sc')) := by
  intro h
  unfold instScope
  rw [Rigid.include_bind]
  change OSLF.Binding.bind
    (argsToSub (S := signature SSig (ground SSig).arity) (bs := [.scope])
      (.cons (Rigid.includeTerm (ground SSig).arity (scLit sc')) .nil))
    (Rigid.includeTerm (ground SSig).arity k) = _
  congr 1
  funext srt idx
  cases idx with
  | zero => rfl
  | succ idx' => exact nomatch idx'

/-- Exact characterization of a single ground multiset step of `sessionProgram pres`
from any singleton multiset `{a}`. -/
theorem sessionMultisetStep_singleton_iff [DecidableEq Name] (pres : SessionPres R W J)
    (a : Term SSig [] .atom) (M' : Multiset (Term SSig [] .atom)) :
    MultisetStep SessionSrt.atom (sessionProgram pres) {a} M' ↔
      ∃ sc l k, a = aStep (scLit sc) (lLit l) (sQuote k) ∧
        ((∃ sc', evalLine pres sc l = .accept sc' ∧ M' = {instScope k (scLit sc')}) ∨
         (∃ reason, evalLine pres sc l = .reject reason ∧ M' = {aRejected (scLit sc) (rLit reason)})) := by
  classical
  constructor
  · rintro ⟨r, ⟨site, rfl⟩, taken, read, made, ⟨h, hTake, hRead, hProd⟩, hLe, rfl⟩
    have hReadNil : read = [] := by
      cases site <;> (cases read with | nil => rfl | cons _ _ => simp [sessionProgram, ruleSessionAccept, ruleSessionReject] at hRead)
    subst hReadNil
    have hTakenCases : taken = [] ∨ taken = [a] := by
      have hLe' : Multiset.ofList taken ≤ {a} := by simpa using hLe
      exact multiset_ofList_le_singleton_cases hLe'
    cases site with
    | accept sc l sc' hEval =>
        have hTakenEq : taken = [a] := by
          rcases hTakenCases with rfl | hEq
          · simp [sessionProgram, ruleSessionAccept] at hTake
          · exact hEq
        subst hTakenEq
        cases made with
        | nil => simp [sessionProgram, ruleSessionAccept] at hProd
        | cons m ms =>
            cases ms with
            | cons _ _ => simp [sessionProgram, ruleSessionAccept] at hProd
            | nil =>
                simp only [sessionProgram, ruleSessionAccept, List.map_cons, List.map_nil,
                  List.cons.injEq, and_true] at hTake hProd
                have hkG : h () = Rigid.includeTerm (ground SSig).arity (unincludeTerm (h ())) :=
                  (includeTerm_unincludeTerm (h ())).symm
                let k : Term SSig [.scope] .atom := unincludeTerm (h ())
                have hF : h = fun _ => Rigid.includeTerm (ground SSig).arity k := by
                  funext u; cases u; exact hkG
                rw [hF] at hTake hProd
                have ha : a = aStep (scLit sc) (lLit l) (sQuote k) :=
                  ground_eq_of_observe_eq hTake (instantiate_fAStep_quote sc l k)
                have hm : m = instScope k (scLit sc') :=
                  ground_eq_of_observe_eq hProd (instantiate_appScopeCont k sc')
                refine ⟨sc, l, k, ha, Or.inl ⟨sc', hEval, ?_⟩⟩
                subst hm
                simp
    | reject sc l reason hEval =>
        have hTakenEq : taken = [a] := by
          rcases hTakenCases with rfl | hEq
          · simp [sessionProgram, ruleSessionReject] at hTake
          · exact hEq
        subst hTakenEq
        cases made with
        | nil => simp [sessionProgram, ruleSessionReject] at hProd
        | cons m ms =>
            cases ms with
            | cons _ _ => simp [sessionProgram, ruleSessionReject] at hProd
            | nil =>
                simp only [sessionProgram, ruleSessionReject, List.map_cons, List.map_nil,
                  List.cons.injEq, and_true] at hTake hProd
                have hkG : h () = Rigid.includeTerm (ground SSig).arity (unincludeTerm (h ())) :=
                  (includeTerm_unincludeTerm (h ())).symm
                let k : Term SSig [.scope] .atom := unincludeTerm (h ())
                have hF : h = fun _ => Rigid.includeTerm (ground SSig).arity k := by
                  funext u; cases u; exact hkG
                rw [hF] at hTake hProd
                have ha : a = aStep (scLit sc) (lLit l) (sQuote k) :=
                  ground_eq_of_observe_eq hTake (instantiate_fAStep_quote sc l k)
                have hm : m = aRejected (scLit sc) (rLit reason) :=
                  ground_eq_of_observe_eq hProd rfl
                refine ⟨sc, l, k, ha, Or.inr ⟨reason, hEval, ?_⟩⟩
                subst hm
                simp
  · rintro ⟨sc, l, k, rfl, (⟨sc', hEval, rfl⟩ | ⟨reason, hEval, rfl⟩)⟩
    · refine ⟨ruleSessionAccept sc l sc', ⟨.accept sc l sc' hEval, rfl⟩,
        [aStep (scLit sc) (lLit l) (sQuote k)], [], [instScope k (scLit sc')], ?_, ?_, ?_⟩
      · refine ⟨fun _ => Rigid.includeTerm (ground SSig).arity k, ?_, rfl, ?_⟩
        · simp only [ruleSessionAccept, List.map_cons, List.map_nil, List.cons.injEq, and_true]
          exact instantiateObservation_observe_of_eq (instantiate_fAStep_quote sc l k)
        · simp only [ruleSessionAccept, List.map_cons, List.map_nil, List.cons.injEq, and_true]
          exact instantiateObservation_observe_of_eq (instantiate_appScopeCont k sc')
      · simp
      · simp
    · refine ⟨ruleSessionReject sc l reason, ⟨.reject sc l reason hEval, rfl⟩,
        [aStep (scLit sc) (lLit l) (sQuote k)], [], [aRejected (scLit sc) (rLit reason)], ?_, ?_, ?_⟩
      · refine ⟨fun _ => Rigid.includeTerm (ground SSig).arity k, ?_, rfl, ?_⟩
        · simp only [ruleSessionReject, List.map_cons, List.map_nil, List.cons.injEq, and_true]
          exact instantiateObservation_observe_of_eq (instantiate_fAStep_quote sc l k)
        · simp only [ruleSessionReject, List.map_cons, List.map_nil, List.cons.injEq, and_true]
          exact instantiateObservation_observe_of_eq rfl
      · simp
      · simp

theorem sessionStep_accepted_terminal [DecidableEq Name] (pres : SessionPres R W J)
    (sc : SessionScope Name DefBody J) :
    ∀ M', ¬ MultisetStep SessionSrt.atom (sessionProgram pres) {aAccepted (scLit sc)} M' := by
  intro M' hStep
  obtain ⟨_, _, _, hEq, _⟩ := (sessionMultisetStep_singleton_iff pres _ _).mp hStep
  cases hEq

theorem sessionStep_rejected_terminal [DecidableEq Name] (pres : SessionPres R W J)
    (sc : SessionScope Name DefBody J) (reason : RejectReason) :
    ∀ M', ¬ MultisetStep SessionSrt.atom (sessionProgram pres) {aRejected (scLit sc) (rLit reason)} M' := by
  intro M' hStep
  obtain ⟨_, _, _, hEq, _⟩ := (sessionMultisetStep_singleton_iff pres _ _).mp hStep
  cases hEq

theorem sessionStep_unevaluated_terminal [DecidableEq Name] (pres : SessionPres R W J)
    {sc : SessionScope Name DefBody J} {l : SessionLine Name DefBody R W J}
    (hUn : evalLine pres sc l = .unevaluated) (k : Term SSig [.scope] .atom) :
    ∀ M', ¬ MultisetStep SessionSrt.atom (sessionProgram pres) {aStep (scLit sc) (lLit l) (sQuote k)} M' := by
  intro M' hStep
  obtain ⟨sc0, l0, k0, hEq, hRes⟩ := (sessionMultisetStep_singleton_iff pres _ _).mp hStep
  have h1 := Args.cons.inj (eq_of_heq (Term.op.inj hEq).2)
  have h2 := Args.cons.inj h1.2
  have hSc : sc = sc0 := SessionOp.scLit.inj (Term.op.inj h1.1).1
  have hL : l = l0 := SessionOp.lLit.inj (Term.op.inj h2.1).1
  subst hSc; subst hL
  rcases hRes with ⟨_, hAcc, _⟩ | ⟨_, hRej, _⟩
  · rw [hUn] at hAcc; cases hAcc
  · rw [hUn] at hRej; cases hRej

theorem sessionStep_singleton_unique [DecidableEq Name] (pres : SessionPres R W J)
    {a : Term SSig [] .atom} {M1 M2 : Multiset (Term SSig [] .atom)}
    (h1 : MultisetStep SessionSrt.atom (sessionProgram pres) {a} M1)
    (h2 : MultisetStep SessionSrt.atom (sessionProgram pres) {a} M2) : M1 = M2 := by
  obtain ⟨sc1, l1, k1, ha1, hr1⟩ := (sessionMultisetStep_singleton_iff pres _ _).mp h1
  obtain ⟨sc2, l2, k2, ha2, hr2⟩ := (sessionMultisetStep_singleton_iff pres _ _).mp h2
  have hEq := ha1.symm.trans ha2
  have p1 := Args.cons.inj (eq_of_heq (Term.op.inj hEq).2)
  have p2 := Args.cons.inj p1.2
  have p3 := Args.cons.inj p2.2
  have hSc : sc1 = sc2 := SessionOp.scLit.inj (Term.op.inj p1.1).1
  have hL : l1 = l2 := SessionOp.lLit.inj (Term.op.inj p2.1).1
  have hK : k1 = k2 := (Args.cons.inj (eq_of_heq (Term.op.inj p3.1).2)).1
  subst hSc; subst hL; subst hK
  rcases hr1 with ⟨sc1', he1, rfl⟩ | ⟨r1, he1, rfl⟩ <;>
  rcases hr2 with ⟨sc2', he2, rfl⟩ | ⟨r2, he2, rfl⟩
  · rw [he1] at he2; cases he2; rfl
  · rw [he1] at he2; cases he2
  · rw [he1] at he2; cases he2
  · rw [he1] at he2; cases he2; rfl

theorem sessionRuns_from_accepted_eq [DecidableEq Name] (pres : SessionPres R W J)
    (sc : SessionScope Name DefBody J) {M' : Multiset (Term SSig [] .atom)}
    (hRun : Relation.ReflTransGen (MultisetStep SessionSrt.atom (sessionProgram pres)) {aAccepted (scLit sc)} M') :
    M' = {aAccepted (scLit sc)} := by
  cases hRun.cases_head with
  | inl hEq => exact hEq.symm
  | inr hEx =>
      obtain ⟨M1, hS, _⟩ := hEx
      exact absurd hS (sessionStep_accepted_terminal pres sc M1)

theorem sessionRuns_from_rejected_eq [DecidableEq Name] (pres : SessionPres R W J)
    (sc : SessionScope Name DefBody J) (reason : RejectReason) {M' : Multiset (Term SSig [] .atom)}
    (hRun : Relation.ReflTransGen (MultisetStep SessionSrt.atom (sessionProgram pres)) {aRejected (scLit sc) (rLit reason)} M') :
    M' = {aRejected (scLit sc) (rLit reason)} := by
  cases hRun.cases_head with
  | inl hEq => exact hEq.symm
  | inr hEx =>
      obtain ⟨M1, hS, _⟩ := hEx
      exact absurd hS (sessionStep_rejected_terminal pres sc reason M1)

theorem sessionRuns_from_unevaluated_eq [DecidableEq Name] (pres : SessionPres R W J)
    {sc : SessionScope Name DefBody J} {l : SessionLine Name DefBody R W J}
    (hUn : evalLine pres sc l = .unevaluated) (k : Term SSig [.scope] .atom)
    {M' : Multiset (Term SSig [] .atom)}
    (hRun : Relation.ReflTransGen (MultisetStep SessionSrt.atom (sessionProgram pres))
      {aStep (scLit sc) (lLit l) (sQuote k)} M') :
    M' = {aStep (scLit sc) (lLit l) (sQuote k)} := by
  cases hRun.cases_head with
  | inl hEq => exact hEq.symm
  | inr hEx =>
      obtain ⟨M1, hS, _⟩ := hEx
      exact absurd hS (sessionStep_unevaluated_terminal pres hUn k M1)

/-- Multiset-level adequacy for scoped sessions from any starting scope `sc`. -/
theorem sessionMultiset_reaches_accepted_iff [DecidableEq Name] (pres : SessionPres R W J)
    (sc : SessionScope Name DefBody J) (lines : List (SessionLine Name DefBody R W J))
    (finalScope : SessionScope Name DefBody J) :
    Relation.ReflTransGen (MultisetStep SessionSrt.atom (sessionProgram pres))
      {instScope (compileSession lines) (scLit sc)} {aAccepted (scLit finalScope)} ↔
      SessionAcceptedFrom pres sc lines finalScope := by
  induction lines generalizing sc with
  | nil =>
      rw [instScope_compileSession_nil]
      constructor
      · intro hRun
        have hEq := sessionRuns_from_accepted_eq pres sc hRun
        have hAt : aAccepted (scLit finalScope) = aAccepted (scLit sc) :=
          multiset_singleton_inj hEq
        have hSc : finalScope = sc :=
          SessionOp.scLit.inj (Term.op.inj (Args.cons.inj (eq_of_heq (Term.op.inj hAt).2)).1).1
        subst hSc
        exact .nil _
      · intro hAcc
        cases hAcc
        exact .refl
  | cons l rest ih =>
      rw [instScope_compileSession_cons]
      constructor
      · intro hRun
        cases hRun.cases_head with
        | inl hEq =>
            have hAt : aStep (scLit sc) (lLit l) (sQuote (compileSession rest)) =
                aAccepted (scLit finalScope) := multiset_singleton_inj hEq
            cases hAt
        | inr hEx =>
            obtain ⟨M1, hStep, hRest⟩ := hEx
            obtain ⟨sc0, l0, k0, hAt, hRes⟩ := (sessionMultisetStep_singleton_iff pres _ _).mp hStep
            have p1 := Args.cons.inj (eq_of_heq (Term.op.inj hAt).2)
            have p2 := Args.cons.inj p1.2
            have p3 := Args.cons.inj p2.2
            have hSc : sc0 = sc := (SessionOp.scLit.inj (Term.op.inj p1.1).1).symm
            have hL : l0 = l := (SessionOp.lLit.inj (Term.op.inj p2.1).1).symm
            have hK : k0 = compileSession rest := ((Args.cons.inj (eq_of_heq (Term.op.inj p3.1).2)).1).symm
            subst sc0; subst l0; subst k0
            rcases hRes with ⟨sc', hEval, rfl⟩ | ⟨reason, _, rfl⟩
            · exact .cons ((evalLine_accept_iff pres sc l sc').mp hEval) ((ih sc').mp hRest)
            · have hEq := sessionRuns_from_rejected_eq pres sc reason hRest
              have hIm : aAccepted (scLit finalScope) = aRejected (scLit sc) (rLit reason) :=
                multiset_singleton_inj hEq
              cases hIm
      · intro hAcc
        cases hAcc with
        | cons hLine hRest =>
            rename_i sc1
            have hEval := (evalLine_accept_iff pres sc l sc1).mpr hLine
            have hStep : MultisetStep SessionSrt.atom (sessionProgram pres)
                {aStep (scLit sc) (lLit l) (sQuote (compileSession rest))}
                {instScope (compileSession rest) (scLit sc1)} :=
              (sessionMultisetStep_singleton_iff pres _ _).mpr
                ⟨sc, l, compileSession rest, rfl, Or.inl ⟨sc1, hEval, rfl⟩⟩
            exact .head hStep ((ih sc1).mpr hRest)

/-- **Exact Session Adequacy (`session_transform_adequate`).**
A proof-file session reaches its accepted terminal state in pure HO Reflective Transform
(`RuleSyntax.Transition`) IF AND ONLY IF every line in order is well-scoped (fresh names,
declared lexical dependencies, strictly backward statement citations) and every claimed
theorem has a valid derivation from prior lines under a recognized rule. -/
theorem session_transform_adequate [DecidableEq Name] (pres : SessionPres R W J)
    (lines : List (SessionLine Name DefBody R W J))
    (finalScope : SessionScope Name DefBody J) :
    (∃ w',
      Relation.ReflTransGen
        (RuleSyntax.Transition (contextual SSig) Nat (declarations SSig) (sessionProgram pres))
        (initialSessionState lines) w' ∧
      CarriesBag w' {aAccepted (scLit finalScope)} ∧
      ∀ w'', ¬ RuleSyntax.Transition (contextual SSig) Nat (declarations SSig) (sessionProgram pres) w' w'') ↔
    SessionAccepted pres lines finalScope := by
  have hInit : CarriesBag (initialSessionState lines) {initialSessionAtom lines} := by
    simpa [initialSessionState] using
      carriesBag_initialState (aAccepted (scLit SessionScope.empty)) [initialSessionAtom lines]
  constructor
  · rintro ⟨w', hRun, hCarry', _⟩
    obtain ⟨M', hMRun, hMCarry⟩ :=
      bisim_runs_backward (sessionProgram_wellFormed pres) hInit hRun
    -- Both `hCarry'` and `hMCarry` characterize the same `w'`.
    have hBagEq : M' = {aAccepted (scLit finalScope)} := by
      obtain ⟨⟨b0, σ0, hSol0⟩, t1, ht1, hEq1⟩ := hCarry'
      obtain ⟨_, t2, ht2, hEq2⟩ := hMCarry
      rw [← hEq2, ← hEq1]
      apply Multiset.map_congr rfl
      intro o ho
      have e1 := ht1 o ho b0 σ0 hSol0
      have e2 := ht2 o ho b0 σ0 hSol0
      exact label_injective b0 (e2.symm.trans e1)
    subst hBagEq
    exact (sessionMultiset_reaches_accepted_iff pres SessionScope.empty lines finalScope).mp hMRun
  · intro hAcc
    have hMRun := (sessionMultiset_reaches_accepted_iff pres SessionScope.empty lines finalScope).mpr hAcc
    obtain ⟨w', hRun, hCarry'⟩ :=
      bisim_runs_forward (sessionProgram_wellFormed pres) hInit hMRun
    have hTerm : ∀ w'', ¬ RuleSyntax.Transition (contextual SSig) Nat (declarations SSig)
        (sessionProgram pres) w' w'' :=
      (bisim_terminal_iff (sessionProgram_wellFormed pres) hCarry').mpr
        (sessionStep_accepted_terminal pres finalScope)
    exact ⟨w', hRun, hCarry', hTerm⟩

/-- Helper lemma: in any accepted session, every line at index `i` is accepted in a scope
of exact length `i`. -/
theorem sessionAcceptedFrom_getElem [DecidableEq Name] {pres : SessionPres R W J}
    {sc finalScope : SessionScope Name DefBody J}
    {lines : List (SessionLine Name DefBody R W J)}
    (hAcc : SessionAcceptedFrom pres sc lines finalScope)
    (i : Nat) (hi : i < lines.length) :
    ∃ sc_i sc_next,
      sc_i.entries.length = sc.entries.length + i ∧
      LineAccepted pres sc_i (lines[i]'hi) sc_next := by
  induction hAcc generalizing i with
  | nil _ => simp at hi
  | cons hLine hRest ih =>
      cases i with
      | zero =>
          exact ⟨_, _, by simp, hLine⟩
      | succ i' =>
          have hi' : i' < _ := Nat.lt_of_succ_lt_succ hi
          obtain ⟨sc_i, sc_next, hLen, hLA⟩ := ih i' hi'
          have hPush := hLine.push_len
          exact ⟨sc_i, sc_next, by omega, hLA⟩

/-- **No Forward Citation (`session_no_forward_citation`).**
If any theorem line at index `i` cites any line index `j ≥ i`, pure HO Reflective Transform
NEVER reaches an `aAccepted` state, regardless of whether line `j` is validly proved later. -/
theorem session_no_forward_citation [DecidableEq Name] (pres : SessionPres R W J)
    (lines : List (SessionLine Name DefBody R W J))
    {i : Nat} (hi : i < lines.length)
    {name : Name} {claim : J} {r : R} {w : W} {refs : List Nat} {termDeps : List Name}
    (hLine : lines[i]'hi = .thm name claim r w refs termDeps)
    {j : Nat} (hCite : j ∈ refs) (hForward : i ≤ j) :
    ∀ finalScope w',
      ¬ (Relation.ReflTransGen
          (RuleSyntax.Transition (contextual SSig) Nat (declarations SSig) (sessionProgram pres))
          (initialSessionState lines) w' ∧
        CarriesBag w' {aAccepted (scLit finalScope)}) := by
  intro finalScope w' ⟨hRun, hCarry'⟩
  have hTerm : ∀ w'', ¬ RuleSyntax.Transition (contextual SSig) Nat (declarations SSig)
      (sessionProgram pres) w' w'' :=
    (bisim_terminal_iff (sessionProgram_wellFormed pres) hCarry').mpr
      (sessionStep_accepted_terminal pres finalScope)
  have hAcc : SessionAccepted pres lines finalScope :=
    (session_transform_adequate pres lines finalScope).mp ⟨w', hRun, hCarry', hTerm⟩
  obtain ⟨sc_i, sc_next, hLen, hLA⟩ := sessionAcceptedFrom_getElem hAcc i hi
  rw [hLine] at hLA
  cases hLA with
  | thm _ _ _ hRefs _ =>
      have hLt := resolveRefs_indices_lt hRefs j hCite
      simp only [SessionScope.empty, List.length_nil, Nat.zero_add] at hLen
      omega

/-- **Unrecognized / Incomplete Boundary (`unrecognized_session_never_accepted`).**
If any line in a session is `.unknown` or invokes an unrecognized rule (`pres.recognized r = false`),
pure HO Reflective Transform NEVER reaches any `aAccepted` state. -/
theorem unrecognized_session_never_accepted [DecidableEq Name] (pres : SessionPres R W J)
    (lines : List (SessionLine Name DefBody R W J))
    (hUnrec : ∃ (i : Nat) (hi : i < lines.length),
      (∃ tag, lines[i]'hi = .unknown tag) ∨
      (∃ n c r w rs ds, lines[i]'hi = .thm n c r w rs ds ∧ pres.recognized r = false)) :
    ∀ finalScope w',
      ¬ (Relation.ReflTransGen
          (RuleSyntax.Transition (contextual SSig) Nat (declarations SSig) (sessionProgram pres))
          (initialSessionState lines) w' ∧
        CarriesBag w' {aAccepted (scLit finalScope)}) := by
  intro finalScope w' ⟨hRun, hCarry'⟩
  have hTerm : ∀ w'', ¬ RuleSyntax.Transition (contextual SSig) Nat (declarations SSig)
      (sessionProgram pres) w' w'' :=
    (bisim_terminal_iff (sessionProgram_wellFormed pres) hCarry').mpr
      (sessionStep_accepted_terminal pres finalScope)
  have hAcc : SessionAccepted pres lines finalScope :=
    (session_transform_adequate pres lines finalScope).mp ⟨w', hRun, hCarry', hTerm⟩
  obtain ⟨i, hi, hBad⟩ := hUnrec
  obtain ⟨sc_i, sc_next, _, hLA⟩ := sessionAcceptedFrom_getElem hAcc i hi
  rcases hBad with ⟨tag, hEq⟩ | ⟨n, c, r, w, rs, ds, hEq, hNo⟩
  · rw [hEq] at hLA; cases hLA
  · rw [hEq] at hLA
    cases hLA with
    | thm hRec _ _ _ _ => rw [hNo] at hRec; cases hRec

/-- **Unevaluated Boundary (No False Acceptance & No Spurious Refusal).**
When a well-scoped prefix `pre` is followed by an unrecognized or incomplete line `bad`
(`evalLine pres scPre bad = .unevaluated`), pure HO Reflective Transform reaches a terminal
suspended `aStep` state and reaches NEITHER `aAccepted` NOR `aRejected`. -/
theorem unrecognized_session_stays_unevaluated [DecidableEq Name] (pres : SessionPres R W J)
    {pre suffix : List (SessionLine Name DefBody R W J)}
    {scPre : SessionScope Name DefBody J}
    {bad : SessionLine Name DefBody R W J}
    (hPre : SessionAccepted pres pre scPre)
    (hUn : evalLine pres scPre bad = .unevaluated) :
    (∃ w',
      Relation.ReflTransGen
        (RuleSyntax.Transition (contextual SSig) Nat (declarations SSig) (sessionProgram pres))
        (initialSessionState (pre ++ bad :: suffix)) w' ∧
      CarriesBag w' {aStep (scLit scPre) (lLit bad) (sQuote (compileSession suffix))} ∧
      ∀ w'', ¬ RuleSyntax.Transition (contextual SSig) Nat (declarations SSig)
        (sessionProgram pres) w' w'') ∧
    (∀ finalScope w',
      ¬ (Relation.ReflTransGen
          (RuleSyntax.Transition (contextual SSig) Nat (declarations SSig) (sessionProgram pres))
          (initialSessionState (pre ++ bad :: suffix)) w' ∧
        CarriesBag w' {aAccepted (scLit finalScope)})) ∧
    (∀ scRej reason w',
      ¬ (Relation.ReflTransGen
          (RuleSyntax.Transition (contextual SSig) Nat (declarations SSig) (sessionProgram pres))
          (initialSessionState (pre ++ bad :: suffix)) w' ∧
        CarriesBag w' {aRejected (scLit scRej) (rLit reason)})) := by
  have hPreRun : ∀ (sc0 : SessionScope Name DefBody J) (ps : List (SessionLine Name DefBody R W J))
      (sc1 : SessionScope Name DefBody J),
      SessionAcceptedFrom pres sc0 ps sc1 →
      Relation.ReflTransGen (MultisetStep SessionSrt.atom (sessionProgram pres))
        {instScope (compileSession (ps ++ bad :: suffix)) (scLit sc0)}
        {aStep (scLit sc1) (lLit bad) (sQuote (compileSession suffix))} := by
    intro sc0 ps sc1 hA
    induction hA with
    | nil sc =>
        simp only [List.nil_append]
        rw [instScope_compileSession_cons]
    | cons hL _ ih =>
        rename_i scA scB scC l0 rest0 _
        simp only [List.cons_append]
        rw [instScope_compileSession_cons]
        have hStep : MultisetStep SessionSrt.atom (sessionProgram pres)
            {aStep (scLit scA) (lLit l0) (sQuote (compileSession (rest0 ++ bad :: suffix)))}
            {instScope (compileSession (rest0 ++ bad :: suffix)) (scLit scB)} :=
          (sessionMultisetStep_singleton_iff pres _ _).mpr
            ⟨scA, l0, compileSession (rest0 ++ bad :: suffix), rfl,
              Or.inl ⟨scB, (evalLine_accept_iff pres scA l0 scB).mpr hL, rfl⟩⟩
        exact .head hStep ih
  have hDet : ∀ (sc0 : SessionScope Name DefBody J) (ps : List (SessionLine Name DefBody R W J))
      (sc1 : SessionScope Name DefBody J) {M' : Multiset (Term SSig [] .atom)},
      SessionAcceptedFrom pres sc0 ps sc1 →
      evalLine pres sc1 bad = .unevaluated →
      Relation.ReflTransGen (MultisetStep SessionSrt.atom (sessionProgram pres))
        {instScope (compileSession (ps ++ bad :: suffix)) (scLit sc0)} M' →
      ∀ scT, M' ≠ {aAccepted (scLit scT)} ∧ ∀ r, M' ≠ {aRejected (scLit scT) (rLit r)} := by
    intro sc0 ps sc1 M' hA hUn1 hRun
    induction hA with
    | nil sc =>
        simp only [List.nil_append] at hRun
        rw [instScope_compileSession_cons] at hRun
        have hEq := sessionRuns_from_unevaluated_eq pres hUn1 (compileSession suffix) hRun
        intro scT
        rw [hEq]
        refine ⟨fun h => ?_, fun r h => ?_⟩
        · cases multiset_singleton_inj h
        · cases multiset_singleton_inj h
    | cons hL _ ih =>
        rename_i scA scB scC l0 rest0 _
        simp only [List.cons_append] at hRun
        rw [instScope_compileSession_cons] at hRun
        cases hRun.cases_head with
        | inl hEq =>
            intro scT
            rw [← hEq]
            refine ⟨fun h => ?_, fun r h => ?_⟩
            · cases multiset_singleton_inj h
            · cases multiset_singleton_inj h
        | inr hEx =>
            obtain ⟨M1, hS1, hTail⟩ := hEx
            have hSDet : MultisetStep SessionSrt.atom (sessionProgram pres)
                {aStep (scLit scA) (lLit l0) (sQuote (compileSession (rest0 ++ bad :: suffix)))}
                {instScope (compileSession (rest0 ++ bad :: suffix)) (scLit scB)} :=
              (sessionMultisetStep_singleton_iff pres _ _).mpr
                ⟨scA, l0, compileSession (rest0 ++ bad :: suffix), rfl,
                  Or.inl ⟨scB, (evalLine_accept_iff pres scA l0 scB).mpr hL, rfl⟩⟩
            have hM1 := sessionStep_singleton_unique pres hS1 hSDet
            subst hM1
            exact ih hUn1 hTail
  have hInit : CarriesBag (initialSessionState (pre ++ bad :: suffix))
      {initialSessionAtom (pre ++ bad :: suffix)} := by
    simpa [initialSessionState] using
      carriesBag_initialState (aAccepted (scLit SessionScope.empty))
        [initialSessionAtom (pre ++ bad :: suffix)]
  refine ⟨?_, ?_, ?_⟩
  · have hM := hPreRun SessionScope.empty pre scPre hPre
    obtain ⟨w', hRun, hCarry'⟩ := bisim_runs_forward (sessionProgram_wellFormed pres) hInit hM
    exact ⟨w', hRun, hCarry',
      (bisim_terminal_iff (sessionProgram_wellFormed pres) hCarry').mpr
        (sessionStep_unevaluated_terminal pres hUn (compileSession suffix))⟩
  · intro finalScope w' ⟨hRun, hCarry'⟩
    obtain ⟨M', hMRun, hMCarry⟩ := bisim_runs_backward (sessionProgram_wellFormed pres) hInit hRun
    have hBagEq : M' = {aAccepted (scLit finalScope)} := by
      obtain ⟨⟨b0, σ0, hSol0⟩, t1, ht1, hEq1⟩ := hCarry'
      obtain ⟨_, t2, ht2, hEq2⟩ := hMCarry
      rw [← hEq2, ← hEq1]
      apply Multiset.map_congr rfl
      intro o ho
      exact label_injective b0 ((ht2 o ho b0 σ0 hSol0).symm.trans (ht1 o ho b0 σ0 hSol0))
    exact (hDet SessionScope.empty pre scPre hPre hUn hMRun finalScope).1 hBagEq
  · intro scRej reason w' ⟨hRun, hCarry'⟩
    obtain ⟨M', hMRun, hMCarry⟩ := bisim_runs_backward (sessionProgram_wellFormed pres) hInit hRun
    have hBagEq : M' = {aRejected (scLit scRej) (rLit reason)} := by
      obtain ⟨⟨b0, σ0, hSol0⟩, t1, ht1, hEq1⟩ := hCarry'
      obtain ⟨_, t2, ht2, hEq2⟩ := hMCarry
      rw [← hEq2, ← hEq1]
      apply Multiset.map_congr rfl
      intro o ho
      exact label_injective b0 ((ht2 o ho b0 σ0 hSol0).symm.trans (ht1 o ho b0 σ0 hSol0))
    exact (hDet SessionScope.empty pre scPre hPre hUn hMRun scRej).2 reason hBagEq

/-- Deterministic rejection reachability for a session whose prefix is accepted and whose next
line explicitly rejects (`evalLine pres scPre bad = .reject reason`). -/
theorem rejected_session_reaches_rejected [DecidableEq Name] (pres : SessionPres R W J)
    {pre suffix : List (SessionLine Name DefBody R W J)}
    {scPre : SessionScope Name DefBody J}
    {bad : SessionLine Name DefBody R W J} {reason : RejectReason}
    (hPre : SessionAccepted pres pre scPre)
    (hRej : evalLine pres scPre bad = .reject reason) :
    ∃ w',
      Relation.ReflTransGen
        (RuleSyntax.Transition (contextual SSig) Nat (declarations SSig) (sessionProgram pres))
        (initialSessionState (pre ++ bad :: suffix)) w' ∧
      CarriesBag w' {aRejected (scLit scPre) (rLit reason)} ∧
      ∀ w'', ¬ RuleSyntax.Transition (contextual SSig) Nat (declarations SSig)
        (sessionProgram pres) w' w'' := by
  have hPreRun : ∀ (sc0 : SessionScope Name DefBody J) (ps : List (SessionLine Name DefBody R W J))
      (sc1 : SessionScope Name DefBody J),
      SessionAcceptedFrom pres sc0 ps sc1 →
      Relation.ReflTransGen (MultisetStep SessionSrt.atom (sessionProgram pres))
        {instScope (compileSession (ps ++ bad :: suffix)) (scLit sc0)}
        {aStep (scLit sc1) (lLit bad) (sQuote (compileSession suffix))} := by
    intro sc0 ps sc1 hA
    induction hA with
    | nil sc =>
        simp only [List.nil_append]
        rw [instScope_compileSession_cons]
    | cons hL _ ih =>
        rename_i scA scB scC l0 rest0 _
        simp only [List.cons_append]
        rw [instScope_compileSession_cons]
        have hStep : MultisetStep SessionSrt.atom (sessionProgram pres)
            {aStep (scLit scA) (lLit l0) (sQuote (compileSession (rest0 ++ bad :: suffix)))}
            {instScope (compileSession (rest0 ++ bad :: suffix)) (scLit scB)} :=
          (sessionMultisetStep_singleton_iff pres _ _).mpr
            ⟨scA, l0, compileSession (rest0 ++ bad :: suffix), rfl,
              Or.inl ⟨scB, (evalLine_accept_iff pres scA l0 scB).mpr hL, rfl⟩⟩
        exact .head hStep ih
  have hLast : MultisetStep SessionSrt.atom (sessionProgram pres)
      {aStep (scLit scPre) (lLit bad) (sQuote (compileSession suffix))}
      {aRejected (scLit scPre) (rLit reason)} :=
    (sessionMultisetStep_singleton_iff pres _ _).mpr
      ⟨scPre, bad, compileSession suffix, rfl, Or.inr ⟨reason, hRej, rfl⟩⟩
  have hInit : CarriesBag (initialSessionState (pre ++ bad :: suffix))
      {initialSessionAtom (pre ++ bad :: suffix)} := by
    simpa [initialSessionState] using
      carriesBag_initialState (aAccepted (scLit SessionScope.empty))
        [initialSessionAtom (pre ++ bad :: suffix)]
  obtain ⟨w', hRun, hCarry'⟩ :=
    bisim_runs_forward (sessionProgram_wellFormed pres) hInit
      ((hPreRun SessionScope.empty pre scPre hPre).tail hLast)
  exact ⟨w', hRun, hCarry',
    (bisim_terminal_iff (sessionProgram_wellFormed pres) hCarry').mpr
      (sessionStep_rejected_terminal pres scPre reason)⟩

end HOTransformEncoding

/-! ### Rule-Edit Proof Survival Theorem & Dependency-Closed Slicing -/

section RuleEditSurvival

variable {Name DefBody R W J : Type}

local notation "SSig" => sessionSig Name DefBody R W J

/-- Two rule presentations agree on every rule outside an edited subset `edited : Set R`. -/
def AgreeOutside (edited : Set R) (pres₁ pres₂ : SessionPres R W J) : Prop :=
  ∀ r : R, r ∉ edited →
    pres₁.recognized r = pres₂.recognized r ∧
    pres₁.checkRule r = pres₂.checkRule r

/-- Compacted line index of `j` under mask `keep`. -/
def newIdx (keep : Nat → Bool) (j : Nat) : Nat :=
  (List.range j).countP keep

theorem newIdx_zero (keep : Nat → Bool) : newIdx keep 0 = 0 := rfl

theorem newIdx_succ (keep : Nat → Bool) (j : Nat) :
    newIdx keep (j + 1) = newIdx keep j + if keep j then 1 else 0 := by
  unfold newIdx
  rw [List.range_succ, List.countP_append]
  cases h : keep j <;> simp [h]

theorem newIdx_lt_of_lt_kept {keep : Nat → Bool} {j k : Nat} (hLt : j < k) (hKept : keep j = true) :
    newIdx keep j < newIdx keep k := by
  induction k with
  | zero => omega
  | succ m ih =>
      rw [newIdx_succ]
      by_cases hEq : j = m
      · subst hEq; simp [hKept]
      · have hLt' : j < m := by omega
        have := ih hLt'
        omega

/-- Relocate a session line's premise citations along `newIdx keep`. -/
def relocateLine (keep : Nat → Bool) :
    SessionLine Name DefBody R W J → SessionLine Name DefBody R W J
  | .decl n b ds => .decl n b ds
  | .given n c ds => .given n c ds
  | .thm n c r w rs ds => .thm n c r w (rs.map (newIdx keep)) ds
  | .unknown t => .unknown t

def sliceLinesFrom (keep : Nat → Bool) (offset : Nat) :
    List (SessionLine Name DefBody R W J) → List (SessionLine Name DefBody R W J)
  | [] => []
  | l :: rest =>
      if keep offset then
        relocateLine keep l :: sliceLinesFrom keep (offset + 1) rest
      else
        sliceLinesFrom keep (offset + 1) rest

/-- Extract the dependency-closed sub-session selected by `keep`, compacting line indices. -/
def sliceLines (lines : List (SessionLine Name DefBody R W J)) (keep : Nat → Bool) :
    List (SessionLine Name DefBody R W J) :=
  sliceLinesFrom keep 0 lines

/-- A mask `keep` is dependency-closed on `lines` when every kept line keeps all its
cited prior lines and all earlier declarations of its referenced term names. -/
def DepClosed (lines : List (SessionLine Name DefBody R W J)) (keep : Nat → Bool) : Prop :=
  ∀ (k : Nat) (hk : k < lines.length), keep k = true →
    (∀ j ∈ (lines[k]'hk).refs, j < k ∧ keep j = true) ∧
    (∀ d ∈ (lines[k]'hk).termDeps, ∀ j (hj : j < k),
      (lines[j]'(Nat.lt_trans hj hk)).name? = some d → keep j = true)

/-- The set of rules used by kept lines in `lines` under mask `keep`. -/
def depRulesMask (lines : List (SessionLine Name DefBody R W J)) (keep : Nat → Bool) : Set R :=
  { r | ∃ (k : Nat) (hk : k < lines.length), keep k = true ∧ (lines[k]'hk).ruleId? = some r }

/-- Constructive backward dependency-closure step for index `k`. -/
def addLineDeps [DecidableEq Name] (lines : List (SessionLine Name DefBody R W J))
    (k : Nat) (mask : Nat → Bool) : Nat → Bool :=
  match lines[k]? with
  | none => mask
  | some l =>
      if mask k then
        fun j =>
          mask j ||
          (decide (j < k) &&
            (l.refs.contains j ||
              match lines[j]? with
              | some lj =>
                  match lj.name? with
                  | some nm => l.termDeps.contains nm
                  | none => false
              | none => false))
      else mask

def closeMaskDown [DecidableEq Name] (lines : List (SessionLine Name DefBody R W J)) :
    Nat → (Nat → Bool) → (Nat → Bool)
  | 0, mask => mask
  | k + 1, mask => closeMaskDown lines k (addLineDeps lines k mask)

/-- Constructive minimal dependency cone of line `target` in `lines`. -/
def coneMask [DecidableEq Name] (lines : List (SessionLine Name DefBody R W J))
    (target : Nat) : Nat → Bool :=
  closeMaskDown lines lines.length (fun j => decide (j = target))

private theorem addLineDeps_mono [DecidableEq Name] (lines : List (SessionLine Name DefBody R W J))
    (k : Nat) (mask : Nat → Bool) {j : Nat} (h : mask j = true) :
    addLineDeps lines k mask j = true := by
  unfold addLineDeps
  cases hget : lines[k]? with
  | none => exact h
  | some l =>
      by_cases hm : mask k = true
      · simp [hm, h]
      · simp [hm, h]

private theorem addLineDeps_eq_of_ge [DecidableEq Name] (lines : List (SessionLine Name DefBody R W J))
    (k : Nat) (mask : Nat → Bool) {j : Nat} (hGe : k ≤ j) :
    addLineDeps lines k mask j = mask j := by
  unfold addLineDeps
  cases hget : lines[k]? with
  | none => rfl
  | some l =>
      by_cases hm : mask k = true
      · have hNotLt : ¬ (j < k) := by omega
        simp [hm, hNotLt]
      · simp [hm]

private theorem closeMaskDown_mono [DecidableEq Name] (lines : List (SessionLine Name DefBody R W J))
    (m : Nat) (mask : Nat → Bool) {j : Nat} (h : mask j = true) :
    closeMaskDown lines m mask j = true := by
  induction m generalizing mask with
  | zero => exact h
  | succ k ih => exact ih (addLineDeps lines k mask) (addLineDeps_mono lines k mask h)

private theorem closeMaskDown_eq_of_ge [DecidableEq Name] (lines : List (SessionLine Name DefBody R W J))
    (m : Nat) (mask : Nat → Bool) {j : Nat} (hGe : m ≤ j) :
    closeMaskDown lines m mask j = mask j := by
  induction m generalizing mask with
  | zero => rfl
  | succ k ih =>
      have hGe1 : k ≤ j := by omega
      rw [closeMaskDown, ih (addLineDeps lines k mask) hGe1, addLineDeps_eq_of_ge lines k mask hGe1]

theorem coneMask_self [DecidableEq Name] (lines : List (SessionLine Name DefBody R W J))
    (target : Nat) : coneMask lines target target = true :=
  closeMaskDown_mono lines lines.length (fun j => decide (j = target)) (by simp)

/-- Every accepted session makes `coneMask lines target` genuinely `DepClosed`. -/
theorem coneMask_depClosed [DecidableEq Name] {pres : SessionPres R W J}
    {lines : List (SessionLine Name DefBody R W J)} {finalScope : SessionScope Name DefBody J}
    (hAcc : SessionAccepted pres lines finalScope) (target : Nat) :
    DepClosed lines (coneMask lines target) := by
  have hStep : ∀ (m : Nat) (mask : Nat → Bool) (k : Nat) (hk : k < lines.length),
      k < m → closeMaskDown lines m mask k = true →
      (∀ j ∈ (lines[k]'hk).refs, j < k ∧ closeMaskDown lines m mask j = true) ∧
      (∀ d ∈ (lines[k]'hk).termDeps, ∀ j (hj : j < k),
        (lines[j]'(Nat.lt_trans hj hk)).name? = some d → closeMaskDown lines m mask j = true) := by
    intro m
    induction m with
    | zero => intro _ _ _ hLt; omega
    | succ m ih =>
        intro mask k hk hKm hTrue
        simp only [closeMaskDown] at hTrue ⊢
        by_cases hEq : k = m
        · subst hEq
          have hAtM : addLineDeps lines k mask k = true := by
            rwa [closeMaskDown_eq_of_ge lines k _ le_rfl] at hTrue
          have hMaskK : mask k = true := by
            rwa [addLineDeps_eq_of_ge lines k mask le_rfl] at hAtM
          obtain ⟨sc_k, _, hLenK, hLA⟩ := sessionAcceptedFrom_getElem hAcc k hk
          have hRefsLt : ∀ j ∈ (lines[k]'hk).refs, j < k := by
            intro j hj
            cases hLk : lines[k]'hk with
            | decl _ _ _ => simp [hLk, SessionLine.refs] at hj
            | given _ _ _ => simp [hLk, SessionLine.refs] at hj
            | unknown _ => simp [hLk, SessionLine.refs] at hj
            | thm n c r w rs ds =>
                rw [hLk] at hLA hj
                cases hLA with
                | thm _ _ _ hRes _ =>
                    have hLt := resolveRefs_indices_lt hRes j hj
                    simp only [SessionScope.empty, List.length_nil, Nat.zero_add] at hLenK
                    omega
          refine ⟨fun j hj => ⟨hRefsLt j hj, closeMaskDown_mono lines k _ ?_⟩,
                  fun d hd j hj hNm => closeMaskDown_mono lines k _ ?_⟩
          · have hLt := hRefsLt j hj
            unfold addLineDeps
            rw [List.getElem?_eq_getElem hk]
            simp [hMaskK, hLt, hj]
          · unfold addLineDeps
            rw [List.getElem?_eq_getElem hk]
            dsimp only
            rw [ite_eq_left hMaskK, List.getElem?_eq_getElem (Nat.lt_trans hj hk)]
            simp [hj, hNm, hd]
        · have hLt : k < m := by omega
          exact ih (addLineDeps lines m mask) k hk hLt hTrue
  intro k hk hKept
  exact hStep lines.length (fun j => decide (j = target)) k hk hk hKept

/-- Invariant linking the full scope `sc` and the compacted slice scope `sc'`. -/
structure SliceScopeRel (keep : Nat → Bool) (sc sc' : SessionScope Name DefBody J) : Prop where
  lenEq : sc'.entries.length = newIdx keep sc.entries.length
  keptAt : ∀ j, j < sc.entries.length → keep j = true →
    sc'.entries[newIdx keep j]? = sc.entries[j]?
  subMem : ∀ e ∈ sc'.entries, e ∈ sc.entries

private theorem sliceScopeRel_empty (keep : Nat → Bool) :
    SliceScopeRel keep (SessionScope.empty (Name := Name) (DefBody := DefBody) (J := J))
      SessionScope.empty where
  lenEq := rfl
  keptAt := fun _ h _ => by simp [SessionScope.empty] at h
  subMem := fun _ h => h

private theorem sliceScopeRel_skip {keep : Nat → Bool} {sc sc' : SessionScope Name DefBody J}
    (hRel : SliceScopeRel keep sc sc') (hSkip : keep sc.entries.length = false)
    (e : ScopeEntry Name DefBody J) :
    SliceScopeRel keep (sc.push e) sc' where
  lenEq := by
    simp only [SessionScope.push, List.length_append, List.length_singleton, newIdx_succ,
      hSkip, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact hRel.lenEq
  keptAt := by
    intro j hLt hKept
    simp only [SessionScope.push, List.length_append, List.length_singleton] at hLt
    have hNe : j ≠ sc.entries.length := by
      intro hEq; subst hEq; rw [hSkip] at hKept; cases hKept
    have hLt' : j < sc.entries.length := by omega
    rw [hRel.keptAt j hLt' hKept]
    simp [SessionScope.push, List.getElem?_append_left hLt']
  subMem := by
    intro x hx
    simp only [SessionScope.push, List.mem_append]
    exact Or.inl (hRel.subMem x hx)

private theorem sliceScopeRel_push {keep : Nat → Bool} {sc sc' : SessionScope Name DefBody J}
    (hRel : SliceScopeRel keep sc sc') (hKeep : keep sc.entries.length = true)
    (e : ScopeEntry Name DefBody J) :
    SliceScopeRel keep (sc.push e) (sc'.push e) where
  lenEq := by
    simp only [SessionScope.push, List.length_append, List.length_singleton, newIdx_succ,
      hKeep, ↓reduceIte]
    rw [hRel.lenEq]
  keptAt := by
    intro j hLt hKept
    simp only [SessionScope.push, List.length_append, List.length_singleton] at hLt ⊢
    by_cases hEq : j = sc.entries.length
    · subst hEq
      have h1 : (sc'.entries ++ [e])[newIdx keep sc.entries.length]? = some e := by
        rw [← hRel.lenEq]
        simp
      have h2 : (sc.entries ++ [e])[sc.entries.length]? = some e := by simp
      exact h1.trans h2.symm
    · have hLt' : j < sc.entries.length := by omega
      have hIdxLt : newIdx keep j < sc'.entries.length := by
        rw [hRel.lenEq]
        exact newIdx_lt_of_lt_kept hLt' hKept
      rw [List.getElem?_append_left hIdxLt, List.getElem?_append_left hLt']
      exact hRel.keptAt j hLt' hKept
  subMem := by
    intro x hx
    simp only [SessionScope.push, List.mem_append, List.mem_singleton] at hx ⊢
    rcases hx with hx' | rfl
    · exact Or.inl (hRel.subMem x hx')
    · exact Or.inr rfl

private theorem sliceScopeRel_resolveRefs {keep : Nat → Bool}
    {sc sc' : SessionScope Name DefBody J} (hRel : SliceScopeRel keep sc sc')
    {refs : List Nat} {ps : List J}
    (hRefs : resolveRefs sc refs = .ok ps)
    (hAllKept : ∀ j ∈ refs, keep j = true) :
    resolveRefs sc' (refs.map (newIdx keep)) = .ok ps := by
  induction refs generalizing ps with
  | nil => simpa [resolveRefs] using hRefs
  | cons idx rest ih =>
      unfold resolveRefs at hRefs
      cases hr : resolveRef sc idx with
      | error e => simp [hr] at hRefs
      | ok j =>
          simp only [hr] at hRefs
          cases hrest : resolveRefs sc rest with
          | error e => simp [hrest] at hRefs
          | ok js =>
              simp only [hrest, Except.ok.injEq] at hRefs
              subst hRefs
              have hLt : idx < sc.entries.length := resolveRef_index_lt hr
              have hKept : keep idx = true := hAllKept idx List.mem_cons_self
              have hRef' : resolveRef sc' (newIdx keep idx) = .ok j := by
                unfold resolveRef at hr ⊢
                rw [hRel.keptAt idx hLt hKept]
                cases hget : sc.entries[idx]? with
                | none => simp [hget] at hr
                | some e =>
                    simp only [hget] at hr ⊢
                    cases hst : e.stmt? with
                    | none => simp [hst] at hr
                    | some j' => simpa [hst] using hr
              have hRest' := ih hrest (fun x hx => hAllKept x (List.mem_cons_of_mem _ hx))
              simp [resolveRefs, hRef', hRest']

private theorem sliceScopeRel_hasName_false [DecidableEq Name] {keep : Nat → Bool}
    {sc sc' : SessionScope Name DefBody J} (hRel : SliceScopeRel keep sc sc')
    {n : Name} (hFresh : sc.hasName n = false) : sc'.hasName n = false := by
  cases h : sc'.hasName n with
  | false => rfl
  | true =>
      obtain ⟨e, he, hNm⟩ := (SessionScope.hasName_iff sc' n).mp h
      have hIn : sc.hasName n = true := (SessionScope.hasName_iff sc n).mpr ⟨e, hRel.subMem e he, hNm⟩
      rw [hFresh] at hIn
      cases hIn

/-- Core induction for dependency-slice survival under a presentation edit. -/
private theorem sliceLinesFrom_survives [DecidableEq Name]
    {edited : Set R} {pres₁ pres₂ : SessionPres R W J}
    (hAgree : AgreeOutside edited pres₁ pres₂)
    (allLines : List (SessionLine Name DefBody R W J))
    (keep : Nat → Bool)
    (hClosed : DepClosed allLines keep)
    (hDisj : ∀ r ∈ depRulesMask allLines keep, r ∉ edited)
    (prefixLines restLines : List (SessionLine Name DefBody R W J))
    (hSplit : allLines = prefixLines ++ restLines)
    (sc sc' finalScope : SessionScope Name DefBody J)
    (hRel : SliceScopeRel keep sc sc')
    (hLenPre : sc.entries.length = prefixLines.length)
    (hNamesPre : ∀ j (hj : j < prefixLines.length),
      ∃ e, sc.entries[j]? = some e ∧ (prefixLines[j]'hj).name? = some e.name)
    (hRestAcc : SessionAcceptedFrom pres₁ sc restLines finalScope) :
    ∃ sliceFinal,
      SessionAcceptedFrom pres₂ sc' (sliceLinesFrom keep prefixLines.length restLines) sliceFinal ∧
      SliceScopeRel keep finalScope sliceFinal := by
  induction restLines generalizing prefixLines sc sc' with
  | nil =>
      cases hRestAcc
      exact ⟨sc', .nil sc', hRel⟩
  | cons l tail ih =>
      cases hRestAcc with
      | cons hLine hTail =>
          rename_i sc1
          let k := prefixLines.length
          have hk : k < allLines.length := by rw [hSplit]; simp [k]
          have hAllK : allLines[k]'hk = l := by
            simp [hSplit, k]
          obtain ⟨eNew, hSc1Eq, hNameNew⟩ := hLine.entry_name
          have hNewLen : sc1.entries.length = (prefixLines ++ [l]).length := by
            rw [hSc1Eq]; simp [SessionScope.push, hLenPre]
          have hNewNames : ∀ j (hj : j < (prefixLines ++ [l]).length),
              ∃ e, sc1.entries[j]? = some e ∧ ((prefixLines ++ [l])[j]'hj).name? = some e.name := by
            intro j hj
            simp only [List.length_append, List.length_singleton] at hj
            by_cases hEq : j = prefixLines.length
            · subst hEq
              refine ⟨eNew, ?_, ?_⟩
              · rw [hSc1Eq, ← hLenPre]; simp [SessionScope.push]
              · simpa using hNameNew
            · have hj' : j < prefixLines.length := by omega
              obtain ⟨e, he, hnm⟩ := hNamesPre j hj'
              refine ⟨e, ?_, ?_⟩
              · rw [hSc1Eq]; simp [SessionScope.push, List.getElem?_append_left (hLenPre ▸ hj'), he]
              · simpa [List.getElem_append_left hj'] using hnm
          have hSplitNext : allLines = (prefixLines ++ [l]) ++ tail := by
            simpa [List.append_assoc] using hSplit
          simp only [sliceLinesFrom]
          cases hKeep : keep k with
          | false =>
              have hKeepSc : keep sc.entries.length = false := hLenPre.symm ▸ hKeep
              have hRel1 := sliceScopeRel_skip hRel hKeepSc eNew
              rw [← hSc1Eq] at hRel1
              have hStep := ih (prefixLines ++ [l]) hSplitNext sc1 sc' hRel1 hNewLen hNewNames hTail
              simpa [k] using hStep
          | true =>
              have hKeepSc : keep sc.entries.length = true := hLenPre.symm ▸ hKeep
              have hDepsAtK := hClosed k hk hKeep
              have hTermDeps' : ∀ d ∈ l.termDeps, sc.hasName d = true → sc'.hasName d = true := by
                intro d hd hHas
                obtain ⟨e, heMem, hNm⟩ := (SessionScope.hasName_iff sc d).mp hHas
                obtain ⟨j, hjLt, hjEq⟩ := List.mem_iff_getElem.mp heMem
                have hjPre : j < prefixLines.length := hLenPre ▸ hjLt
                obtain ⟨e0, he0, hLineNm⟩ := hNamesPre j hjPre
                have heqE : e0 = e := Option.some.inj (he0.symm.trans (by rw [List.getElem?_eq_getElem hjLt, hjEq]))
                subst heqE
                have hAllJ : (allLines[j]'(Nat.lt_trans hjPre hk)).name? = some d := by
                  have hJeq : allLines[j]'(Nat.lt_trans hjPre hk) = prefixLines[j]'hjPre := by
                    simp [hSplit, List.getElem_append_left hjPre]
                  rw [hJeq, hLineNm, hNm]
                have hKeptJ : keep j = true := hDepsAtK.2 d (hAllK ▸ hd) j hjPre hAllJ
                have hIn' : sc'.entries[newIdx keep j]? = some e0 := by
                  rw [hRel.keptAt j hjLt hKeptJ, List.getElem?_eq_getElem hjLt, hjEq]
                exact (SessionScope.hasName_iff sc' d).mpr ⟨e0, List.mem_of_getElem? hIn', hNm⟩
              have hLine2 : LineAccepted pres₂ sc' (relocateLine keep l) (sc'.push eNew) := by
                cases hLine with
                | decl hFresh hDeps =>
                    rename_i nm bd _
                    have hE : eNew = .declEntry nm bd := by
                      have := congrArg SessionScope.entries hSc1Eq
                      simp [SessionScope.push] at this
                      exact this.symm
                    subst hE
                    exact .decl (sliceScopeRel_hasName_false hRel hFresh)
                      (fun d hd => hTermDeps' d hd (hDeps d hd))
                | given hFresh hDeps =>
                    rename_i nm clm _
                    have hE : eNew = .givenEntry nm clm := by
                      have := congrArg SessionScope.entries hSc1Eq
                      simp [SessionScope.push] at this
                      exact this.symm
                    subst hE
                    exact .given (sliceScopeRel_hasName_false hRel hFresh)
                      (fun d hd => hTermDeps' d hd (hDeps d hd))
                | thm hRec hFresh hDeps hRefs hCheck =>
                    rename_i nm clm r w rs td ps
                    have hE : eNew = .thmEntry nm clm := by
                      have := congrArg SessionScope.entries hSc1Eq
                      simp [SessionScope.push] at this
                      exact this.symm
                    subst hE
                    have hRIn : r ∈ depRulesMask allLines keep :=
                      ⟨k, hk, hKeep, by rw [hAllK]; rfl⟩
                    have hNotEd : r ∉ edited := hDisj r hRIn
                    obtain ⟨hRecEq, hCheckEq⟩ := hAgree r hNotEd
                    have hRefs' : resolveRefs sc' (rs.map (newIdx keep)) = .ok ps :=
                      sliceScopeRel_resolveRefs hRel hRefs (fun j hj => (hDepsAtK.1 j (hAllK ▸ hj)).2)
                    exact .thm (hRecEq ▸ hRec) (sliceScopeRel_hasName_false hRel hFresh)
                      (fun d hd => hTermDeps' d hd (hDeps d hd)) hRefs' (hCheckEq ▸ hCheck)
              have hRel1 := sliceScopeRel_push hRel hKeepSc eNew
              rw [← hSc1Eq] at hRel1
              obtain ⟨sliceFinal, hSliceTail, hFinalRel⟩ :=
                ih (prefixLines ++ [l]) hSplitNext sc1 (sc'.push eNew) hRel1 hNewLen hNewNames hTail
              refine ⟨sliceFinal, .cons hLine2 ?_, hFinalRel⟩
              simpa [k] using hSliceTail

/-- **Rule-Edit Proof Survival (`rule_edit_proof_survival`).**
Given a presentation edit modifying rules `edited : Set R` (`AgreeOutside edited pres₁ pres₂`),
every dependency-closed slice `keep` (in particular `coneMask lines target`) of a session
accepted under `pres₁` whose used rules are disjoint from `edited` continues to replay cleanly
to `aAccepted` in pure HO Reflective Transform under `pres₂`, preserving every kept entry's
exact judgment at its compacted index! -/
theorem rule_edit_proof_survival [DecidableEq Name]
    {edited : Set R} {pres₁ pres₂ : SessionPres R W J}
    (hAgree : AgreeOutside edited pres₁ pres₂)
    {lines : List (SessionLine Name DefBody R W J)}
    {finalScope : SessionScope Name DefBody J}
    (hAcc1 : ∃ w₁,
      Relation.ReflTransGen
        (RuleSyntax.Transition (contextual SSig) Nat (declarations SSig) (sessionProgram pres₁))
        (initialSessionState lines) w₁ ∧
      CarriesBag w₁ {aAccepted (scLit finalScope)} ∧
      ∀ w'', ¬ RuleSyntax.Transition (contextual SSig) Nat (declarations SSig)
        (sessionProgram pres₁) w₁ w'')
    (keep : Nat → Bool) (hClosed : DepClosed lines keep)
    (hDisj : ∀ r ∈ depRulesMask lines keep, r ∉ edited) :
    ∃ sliceFinal w₂,
      Relation.ReflTransGen
        (RuleSyntax.Transition (contextual SSig) Nat (declarations SSig) (sessionProgram pres₂))
        (initialSessionState (sliceLines lines keep)) w₂ ∧
      CarriesBag w₂ {aAccepted (scLit sliceFinal)} ∧
      (∀ w'', ¬ RuleSyntax.Transition (contextual SSig) Nat (declarations SSig)
        (sessionProgram pres₂) w₂ w'') ∧
      (∀ k, k < finalScope.entries.length → keep k = true →
        sliceFinal.entries[newIdx keep k]? = finalScope.entries[k]?) := by
  have hSem1 : SessionAccepted pres₁ lines finalScope :=
    (session_transform_adequate pres₁ lines finalScope).mp hAcc1
  obtain ⟨sliceFinal, hSliceAcc, hFinalRel⟩ :=
    sliceLinesFrom_survives hAgree lines keep hClosed hDisj [] lines rfl
      SessionScope.empty SessionScope.empty finalScope (sliceScopeRel_empty keep) rfl
      (fun _ h => by cases h) hSem1
  obtain ⟨w₂, hRun₂, hCarry₂, hTerm₂⟩ :=
    (session_transform_adequate pres₂ (sliceLines lines keep) sliceFinal).mpr hSliceAcc
  exact ⟨sliceFinal, w₂, hRun₂, hCarry₂, hTerm₂, hFinalRel.keptAt⟩

/-- Corollary: specializing `rule_edit_proof_survival` to `coneMask lines target` for any
single line `target < lines.length`. -/
theorem rule_edit_line_cone_survival [DecidableEq Name]
    {edited : Set R} {pres₁ pres₂ : SessionPres R W J}
    (hAgree : AgreeOutside edited pres₁ pres₂)
    {lines : List (SessionLine Name DefBody R W J)}
    {finalScope : SessionScope Name DefBody J}
    (hAcc1 : ∃ w₁,
      Relation.ReflTransGen
        (RuleSyntax.Transition (contextual SSig) Nat (declarations SSig) (sessionProgram pres₁))
        (initialSessionState lines) w₁ ∧
      CarriesBag w₁ {aAccepted (scLit finalScope)} ∧
      ∀ w'', ¬ RuleSyntax.Transition (contextual SSig) Nat (declarations SSig)
        (sessionProgram pres₁) w₁ w'')
    {target : Nat} (hTarget : target < lines.length)
    (hDisj : ∀ r ∈ depRulesMask lines (coneMask lines target), r ∉ edited) :
    ∃ sliceFinal w₂,
      Relation.ReflTransGen
        (RuleSyntax.Transition (contextual SSig) Nat (declarations SSig) (sessionProgram pres₂))
        (initialSessionState (sliceLines lines (coneMask lines target))) w₂ ∧
      CarriesBag w₂ {aAccepted (scLit sliceFinal)} ∧
      sliceFinal.entries[newIdx (coneMask lines target) target]? = finalScope.entries[target]? := by
  have hSem1 := (session_transform_adequate pres₁ lines finalScope).mp hAcc1
  have hClosed := coneMask_depClosed hSem1 target
  obtain ⟨sliceFinal, w₂, hRun₂, hCarry₂, _, hAt⟩ :=
    rule_edit_proof_survival hAgree hAcc1 (coneMask lines target) hClosed hDisj
  have hLen := hSem1.len_eq
  simp only [SessionScope.empty, List.length_nil, Nat.zero_add] at hLen
  exact ⟨sliceFinal, w₂, hRun₂, hCarry₂,
    hAt target (hLen.symm ▸ hTarget) (coneMask_self lines target)⟩

/-- **Rule-Edit Invalidation (`rule_edit_invalidates_dependent`).**
Conversely, if a session `lines` has a theorem line `k` using a rule `r` whose edited
presentation `pres₂` invalidates that line (either `pres₂.recognized r = false` or
`pres₂.checkRule r w premises claim = false` for every premise list `premises` of matching
length, in particular for the exact premises at line `k`), then `lines` fails replay under
`pres₂` and NEVER reaches `aAccepted` in pure HO Reflective Transform. -/
theorem rule_edit_invalidates_dependent [DecidableEq Name]
    (pres₂ : SessionPres R W J)
    (lines : List (SessionLine Name DefBody R W J))
    {k : Nat} (hk : k < lines.length)
    {nm : Name} {clm : J} {r : R} {w : W} {rs : List Nat} {ds : List Name}
    (hLine : lines[k]'hk = .thm nm clm r w rs ds)
    (hBroken : pres₂.recognized r = false ∨ ∀ ps, pres₂.checkRule r w ps clm = false) :
    ∀ finalScope w₂,
      ¬ (Relation.ReflTransGen
          (RuleSyntax.Transition (contextual SSig) Nat (declarations SSig) (sessionProgram pres₂))
          (initialSessionState lines) w₂ ∧
        CarriesBag w₂ {aAccepted (scLit finalScope)}) := by
  intro finalScope w₂ ⟨hRun, hCarry⟩
  have hTerm : ∀ w'', ¬ RuleSyntax.Transition (contextual SSig) Nat (declarations SSig)
      (sessionProgram pres₂) w₂ w'' :=
    (bisim_terminal_iff (sessionProgram_wellFormed pres₂) hCarry).mpr
      (sessionStep_accepted_terminal pres₂ finalScope)
  have hAcc := (session_transform_adequate pres₂ lines finalScope).mp ⟨w₂, hRun, hCarry, hTerm⟩
  obtain ⟨sc_k, _, _, hLA⟩ := sessionAcceptedFrom_getElem hAcc k hk
  rw [hLine] at hLA
  cases hLA with
  | thm hRec _ _ _ hCheck =>
      rcases hBroken with hUnrec | hFail
      · rw [hUnrec] at hRec; cases hRec
      · rw [hFail _] at hCheck; cases hCheck

end RuleEditSurvival

/-! ### Bridges to `GSLTProofs`, `Systems.GSLTCalculus`, and `Rights.KStep` -/

section Bridges

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern RuleId)
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.InferenceExtension
open Mettapedia.GSLT.LanguageDef.InferenceChecker
open Mettapedia.Logic.TierZero.QDag
open Mettapedia.Logic.TierZero.Certification.Systems

/-- Any validated GSLT calculus induces a `SessionPres` whose recognized rules are
precisely the declared rule identifiers in `definition.1.lookupRule?` and whose rule
check is `InferenceChecker.checkNode`. -/
def gsltSessionPres (definition : ValidatedCalculusLanguageDef) :
    SessionPres RuleId (List Pattern) Pattern where
  recognized r := (definition.1.lookupRule? r).isSome
  checkRule r args premises claim := checkNode definition ⟨r, args⟩ premises claim

/-- Every statement in an accepted given-free proof-file session over a validated GSLT
calculus is provable in `GSLTCalculus.signature definition`, yields natively in
`GSLTProofs.Yields definition Store.empty`, and has a Type-valued `InferenceChecker.Derivation`. -/
theorem gslt_session_accepted_provable {Name DefBody : Type} [DecidableEq Name]
    (definition : ValidatedCalculusLanguageDef)
    {lines : List (SessionLine Name DefBody RuleId (List Pattern) Pattern)}
    {finalScope : SessionScope Name DefBody Pattern}
    (hNoGivens : ∀ l ∈ lines, ∀ n c ds, l ≠ .given n c ds)
    (hAcc : ∃ w',
      Relation.ReflTransGen
        (RuleSyntax.Transition (contextual (sessionSig Name DefBody RuleId (List Pattern) Pattern))
          Nat (declarations (sessionSig Name DefBody RuleId (List Pattern) Pattern))
          (sessionProgram (gsltSessionPres definition)))
        (initialSessionState lines) w' ∧
      CarriesBag w' {aAccepted (scLit finalScope)} ∧
      ∀ w'', ¬ RuleSyntax.Transition (contextual (sessionSig Name DefBody RuleId (List Pattern) Pattern))
        Nat (declarations (sessionSig Name DefBody RuleId (List Pattern) Pattern))
        (sessionProgram (gsltSessionPres definition)) w' w'') :
    ∀ claim ∈ finalScope.stmts,
      (GSLTCalculus.signature definition).Provable claim ∧
      GSLTProofs.Yields definition Store.empty claim ∧
      Nonempty (InferenceChecker.Derivation definition claim) := by
  have hSem := (session_transform_adequate (gsltSessionPres definition) lines finalScope).mp hAcc
  have hStep : ∀ (sc sc' : SessionScope Name DefBody Pattern)
      (ls : List (SessionLine Name DefBody RuleId (List Pattern) Pattern)),
      SessionAcceptedFrom (gsltSessionPres definition) sc ls sc' →
      (∀ l ∈ ls, ∀ n c ds, l ≠ .given n c ds) →
      (∀ j ∈ sc.stmts, Mettapedia.Logic.Derives (GSLTProofs.Rule definition) j) →
      ∀ j ∈ sc'.stmts, Mettapedia.Logic.Derives (GSLTProofs.Rule definition) j := by
    intro sc sc' ls hA
    induction hA with
    | nil _ => intro _ hPrior; exact hPrior
    | cons hLine hRest ih =>
        intro hNG hPrior
        apply ih (fun l hl => hNG l (List.mem_cons_of_mem _ hl))
        cases hLine with
        | decl =>
            intro j hj
            simp only [SessionScope.stmts, SessionScope.push, List.filterMap_append,
              List.filterMap_cons, List.filterMap_nil, ScopeEntry.stmt?, List.append_nil] at hj
            exact hPrior j hj
        | given =>
            exact absurd rfl (hNG _ List.mem_cons_self _ _ _)
        | thm hRec hFresh hDeps hRefs hCheck =>
            rename_i _ clm r args _ _ ps
            intro j hj
            simp only [SessionScope.stmts, SessionScope.push, List.filterMap_append,
              List.filterMap_cons, List.filterMap_nil, ScopeEntry.stmt?, List.mem_append,
              List.mem_singleton] at hj
            rcases hj with hOld | hEq
            · exact hPrior j hOld
            · rw [hEq]
              have hApp : RuleApplication definition ⟨r, args⟩ ps clm :=
                G1_checkNode_iff_application.mp hCheck
              exact .node ps clm ⟨⟨r, args⟩, hApp⟩
                (fun p hp => hPrior p (resolveRefs_mem_stmts hRefs p hp))
  have hDer : ∀ j ∈ finalScope.stmts, Mettapedia.Logic.Derives (GSLTProofs.Rule definition) j :=
    hStep SessionScope.empty finalScope lines hSem hNoGivens (fun _ h => by simp [SessionScope.stmts, SessionScope.empty] at h)
  intro claim hMem
  have hD := hDer claim hMem
  have hProv := (GSLTProofs.derives_iff_provable definition claim).mp hD
  have hYield := (GSLTProofs.derives_iff definition Store.empty
    (GSLTProofs.WitnessedBank.empty definition Unit).licensed claim).mpr hD
  have hDeriv := (GSLTProofs.derives_iff_nonempty_derivation definition claim).mp hD
  exact ⟨hProv, hYield, hDeriv⟩

/-- Completeness bridge from any `InferenceChecker.Derivation definition claim` into a
well-scoped proof-file session accepted by pure HO Reflective Transform (`sessionProgram`). -/
theorem gslt_derivation_to_session (definition : ValidatedCalculusLanguageDef)
    {claim : Pattern} (d : InferenceChecker.Derivation definition claim) :
    ∃ (lines : List (SessionLine Nat Unit RuleId (List Pattern) Pattern))
      (finalScope : SessionScope Nat Unit Pattern) (idx : Nat) (w' : _),
      Relation.ReflTransGen
        (RuleSyntax.Transition (contextual (sessionSig Nat Unit RuleId (List Pattern) Pattern))
          Nat (declarations (sessionSig Nat Unit RuleId (List Pattern) Pattern))
          (sessionProgram (gsltSessionPres definition)))
        (initialSessionState lines) w' ∧
      CarriesBag w' {aAccepted (scLit finalScope)} ∧
      finalScope.entries[idx]? = some (.thmEntry idx claim) := by
  -- Build a chronological session from any starting scope whose entry names are `0, ..., sc.len - 1`.
  have hBuild : ∀ {c : Pattern} (drv : InferenceChecker.Derivation definition c)
      (sc : SessionScope Nat Unit Pattern),
      (∀ e ∈ sc.entries, e.name < sc.entries.length) →
      ∃ (ls : List (SessionLine Nat Unit RuleId (List Pattern) Pattern))
        (sc' : SessionScope Nat Unit Pattern) (idx : Nat),
        SessionAcceptedFrom (gsltSessionPres definition) sc ls sc' ∧
        (∀ e ∈ sc'.entries, e.name < sc'.entries.length) ∧
        (∀ i < sc.entries.length, sc'.entries[i]? = sc.entries[i]?) ∧
        idx < sc'.entries.length ∧
        sc'.entries[idx]? = some (.thmEntry idx c) := by
    -- Inner mutual-style builder via `Derivation.sound_of_ruleApplications`.
    intro c drv
    let P : Pattern → Prop := fun p =>
      ∀ (sc : SessionScope Nat Unit Pattern),
        (∀ e ∈ sc.entries, e.name < sc.entries.length) →
        ∃ (ls : List (SessionLine Nat Unit RuleId (List Pattern) Pattern))
          (sc' : SessionScope Nat Unit Pattern) (idx : Nat),
          SessionAcceptedFrom (gsltSessionPres definition) sc ls sc' ∧
          (∀ e ∈ sc'.entries, e.name < sc'.entries.length) ∧
          (∀ i < sc.entries.length, sc'.entries[i]? = sc.entries[i]?) ∧
          idx < sc'.entries.length ∧
          sc'.entries[idx]? = some (.thmEntry idx p)
    have hAppend : ∀ {sc0 sc1 sc2 : SessionScope Nat Unit Pattern}
        {ls1 ls2 : List (SessionLine Nat Unit RuleId (List Pattern) Pattern)},
        SessionAcceptedFrom (gsltSessionPres definition) sc0 ls1 sc1 →
        SessionAcceptedFrom (gsltSessionPres definition) sc1 ls2 sc2 →
        SessionAcceptedFrom (gsltSessionPres definition) sc0 (ls1 ++ ls2) sc2 := by
      intro sc0 sc1 sc2 ls1 ls2 h1 h2
      induction h1 with
      | nil _ => exact h2
      | cons hL _ ih => exact .cons hL (ih h2)
    have hPremList : ∀ (ps : List Pattern), (∀ p ∈ ps, P p) →
        ∀ (sc : SessionScope Nat Unit Pattern),
          (∀ e ∈ sc.entries, e.name < sc.entries.length) →
          ∃ (ls : List (SessionLine Nat Unit RuleId (List Pattern) Pattern))
            (sc' : SessionScope Nat Unit Pattern) (idxs : List Nat),
            SessionAcceptedFrom (gsltSessionPres definition) sc ls sc' ∧
            (∀ e ∈ sc'.entries, e.name < sc'.entries.length) ∧
            (∀ i < sc.entries.length, sc'.entries[i]? = sc.entries[i]?) ∧
            resolveRefs sc' idxs = .ok ps := by
      intro ps
      induction ps with
      | nil =>
          intro _ sc hNm
          exact ⟨[], sc, [], .nil sc, hNm, fun _ _ => rfl, rfl⟩
      | cons p rest ih =>
          intro hAll sc hNm
          obtain ⟨ls1, sc1, idx, hAcc1, hNm1, hPres1, hIdxLt, hAtIdx⟩ :=
            hAll p List.mem_cons_self sc hNm
          obtain ⟨ls2, sc2, idxs, hAcc2, hNm2, hPres2, hRefs2⟩ :=
            ih (fun q hq => hAll q (List.mem_cons_of_mem _ hq)) sc1 hNm1
          have hLen1 : sc.entries.length ≤ sc1.entries.length := by
            have := hAcc1.len_eq; omega
          have hAtIdx2 : sc2.entries[idx]? = some (.thmEntry idx p) :=
            (hPres2 idx hIdxLt).trans hAtIdx
          refine ⟨ls1 ++ ls2, sc2, idx :: idxs, hAppend hAcc1 hAcc2, hNm2, ?_, ?_⟩
          · intro i hi
            exact (hPres2 i (Nat.lt_of_lt_of_le hi hLen1)).trans (hPres1 i hi)
          · simp [resolveRefs, resolveRef, hAtIdx2, ScopeEntry.stmt?, hRefs2]
    exact InferenceChecker.Derivation.sound_of_ruleApplications P (by
      intro inst ps concl app children sc hNm
      obtain ⟨ls, sc1, idxs, hAcc1, hNm1, hPres1, hRefs1⟩ := hPremList ps children sc hNm
      let k := sc1.entries.length
      have hFresh : sc1.hasName k = false := by
        cases h : sc1.hasName k with
        | false => rfl
        | true =>
            obtain ⟨e, he, hEq⟩ := (SessionScope.hasName_iff sc1 k).mp h
            have hLt := hNm1 e he
            omega
      have hCheck : checkNode definition inst ps concl = true :=
        G1_checkNode_iff_application.mpr app
      have hRec : (gsltSessionPres definition).recognized inst.ruleId = true := by
        obtain ⟨rule, hLook, _, _, _, _⟩ := app
        simp [gsltSessionPres, hLook]
      have hStep : LineAccepted (gsltSessionPres definition) sc1
          (.thm k concl inst.ruleId inst.arguments idxs []) (sc1.push (.thmEntry k concl)) :=
        .thm hRec hFresh (fun _ h => nomatch h) hRefs1 hCheck
      have hLen1 : sc.entries.length ≤ sc1.entries.length := by
        have := hAcc1.len_eq; omega
      refine ⟨ls ++ [.thm k concl inst.ruleId inst.arguments idxs []],
        sc1.push (.thmEntry k concl), k, hAppend hAcc1 (.cons hStep (.nil _)), ?_, ?_, ?_, ?_⟩
      · intro e he
        simp only [SessionScope.push, List.mem_append, List.mem_singleton, List.length_append,
          List.length_singleton] at he ⊢
        rcases he with heOld | rfl
        · exact Nat.lt_succ_of_lt (hNm1 e heOld)
        · simp [ScopeEntry.name, k]
      · intro i hi
        have hLt1 : i < sc1.entries.length := Nat.lt_of_lt_of_le hi hLen1
        simp only [SessionScope.push, List.getElem?_append_left hLt1]
        exact hPres1 i hi
      · simp [SessionScope.push, k]
      · simp [SessionScope.push, k]) drv
  obtain ⟨lines, finalScope, idx, hSem, _, _, _, hAt⟩ :=
    hBuild d SessionScope.empty (fun _ h => by simp [SessionScope.empty] at h)
  obtain ⟨w', hRun, hCarry, _⟩ :=
    (session_transform_adequate (gsltSessionPres definition) lines finalScope).mpr hSem
  exact ⟨lines, finalScope, idx, w', hRun, hCarry, hAt⟩

/-- Bridge from any `TierZero.Presentation` (with decidable judgment equality) into `SessionPres`. -/
def tierZeroSessionPres (P : Mettapedia.Logic.TierZero.Presentation.{0}) [DecidableEq P.J]
    (installed : P.R → Bool) : SessionPres P.R P.A P.J where
  recognized := installed
  checkRule r a premises claim :=
    match P.inst r a with
    | none => false
    | some (ps, c) =>
        decide (c = claim ∧ ps.filter (fun p => !P.side p) = premises)

private theorem kstep_discharge_list {P : Mettapedia.Logic.TierZero.Presentation.{0}}
    {thms : List P.J} {c : P.J} {rest : List (P.J × List P.J)} :
    ∀ {ps : List P.J},
      (∀ p ∈ ps, P.side p = true ∨ p ∈ thms) →
      Relation.ReflTransGen (Mettapedia.Logic.TierZero.KStep (P := P))
        ⟨(c, ps) :: rest, thms⟩ ⟨(c, []) :: rest, thms⟩
  | [], _ => .refl
  | p :: ps, hAll => by
      have hTail := kstep_discharge_list (c := c) (rest := rest) (thms := thms)
        (fun q hq => hAll q (List.mem_cons_of_mem _ hq))
      rcases hAll p List.mem_cons_self with hSide | hThm
      · exact .head (.dischargeSide rfl hSide) hTail
      · exact .head (.dischargeTheorem rfl hThm) hTail

/-- **Bridge to `Rights.KStep` & `TierZero.Derivable` (`session_simulates_kstep`).**
Every accepted proof-file session over `tierZeroSessionPres P installed` (including ordered
`.given` hypotheses!) simulates cleanly via `Relation.ReflTransGen Rights.KStep` starting from
`⟨[], finalScope.givens⟩`, placing every statement of `finalScope` into `finalKStore.thms`
and certifying `TierZero.Derivable P finalScope.givens claim`! -/
theorem session_simulates_kstep {Name DefBody : Type} [DecidableEq Name]
    (P : Mettapedia.Logic.TierZero.Presentation.{0}) [DecidableEq P.J]
    (installed : P.R → Bool)
    {lines : List (SessionLine Name DefBody P.R P.A P.J)}
    {finalScope : SessionScope Name DefBody P.J}
    (hAcc : ∃ w',
      Relation.ReflTransGen
        (RuleSyntax.Transition (contextual (sessionSig Name DefBody P.R P.A P.J))
          Nat (declarations (sessionSig Name DefBody P.R P.A P.J))
          (sessionProgram (tierZeroSessionPres P installed)))
        (initialSessionState lines) w' ∧
      CarriesBag w' {aAccepted (scLit finalScope)} ∧
      ∀ w'', ¬ RuleSyntax.Transition (contextual (sessionSig Name DefBody P.R P.A P.J))
        Nat (declarations (sessionSig Name DefBody P.R P.A P.J))
        (sessionProgram (tierZeroSessionPres P installed)) w' w'') :
    ∃ thms : List P.J,
      Relation.ReflTransGen (Mettapedia.Logic.TierZero.KStep (P := P))
        ⟨[], finalScope.givens⟩ ⟨[], thms⟩ ∧
      (∀ claim ∈ finalScope.stmts, claim ∈ thms) ∧
      (∀ claim ∈ finalScope.stmts,
        Mettapedia.Logic.TierZero.Derivable P finalScope.givens claim) := by
  have hSem := (session_transform_adequate (tierZeroSessionPres P installed) lines finalScope).mp hAcc
  -- Helper: givens of any prefix scope are a subset of `finalScope.givens`.
  have hSubGivens : ∀ {sc1 sc2 : SessionScope Name DefBody P.J} {ls},
      SessionAcceptedFrom (tierZeroSessionPres P installed) sc1 ls sc2 →
      ∀ g ∈ sc1.givens, g ∈ sc2.givens := by
    intro sc1 sc2 ls hA
    induction hA with
    | nil _ => intro _ h; exact h
    | cons hL _ ih =>
        intro g hg
        apply ih
        cases hL <;>
        · simp only [SessionScope.givens, SessionScope.push, List.filterMap_append, List.mem_append]
          exact Or.inl hg
  have hSim : ∀ {sc1 sc2 : SessionScope Name DefBody P.J} {ls}
      (hA : SessionAcceptedFrom (tierZeroSessionPres P installed) sc1 ls sc2)
      (thms0 : List P.J),
      (∀ g ∈ sc2.givens, g ∈ thms0) →
      (∀ s ∈ sc1.stmts, s ∈ thms0) →
      ∃ thms1 : List P.J,
        Relation.ReflTransGen (Mettapedia.Logic.TierZero.KStep (P := P))
          ⟨[], thms0⟩ ⟨[], thms1⟩ ∧
        (∀ s ∈ sc2.stmts, s ∈ thms1) := by
    intro sc1 sc2 ls hA
    induction hA with
    | nil _ => intro thms0 _ hStmts; exact ⟨thms0, .refl, hStmts⟩
    | cons hL hRest ih =>
        intro thms0 hGiv hStmts
        cases hL with
        | decl =>
            apply ih thms0 hGiv
            intro s hs
            simp only [SessionScope.stmts, SessionScope.push, List.filterMap_append,
              List.filterMap_cons, List.filterMap_nil, ScopeEntry.stmt?, List.append_nil] at hs
            exact hStmts s hs
        | given hFresh hDeps =>
            rename_i _ clm _
            apply ih thms0 hGiv
            intro s hs
            simp only [SessionScope.stmts, SessionScope.push, List.filterMap_append,
              List.filterMap_cons, List.filterMap_nil, ScopeEntry.stmt?, List.mem_append,
              List.mem_singleton] at hs
            rcases hs with hOld | hEq
            · exact hStmts s hOld
            · rw [hEq]
              apply hGiv clm
              apply hSubGivens hRest
              simp [SessionScope.givens, SessionScope.push]
        | thm hRec hFresh hDeps hRefs hCheck =>
            rename_i _ _ r a _ _ prems
            simp only [tierZeroSessionPres] at hCheck
            cases hInst : P.inst r a with
            | none => simp [hInst] at hCheck
            | some pair =>
                rcases pair with ⟨ps, c⟩
                simp only [hInst, decide_eq_true_eq] at hCheck
                obtain ⟨rfl, hFilt⟩ := hCheck
                have hPremIn : ∀ p ∈ ps, P.side p = true ∨ p ∈ thms0 := by
                  intro p hp
                  cases hS : P.side p with
                  | true => exact Or.inl rfl
                  | false =>
                      have hMemFilt : p ∈ prems := by
                        rw [← hFilt]
                        exact List.mem_filter.mpr ⟨hp, by simp [hS]⟩
                      exact Or.inr (hStmts p (resolveRefs_mem_stmts hRefs p hMemFilt))
                have hOne : Relation.ReflTransGen (Mettapedia.Logic.TierZero.KStep (P := P))
                    ⟨[], thms0⟩ ⟨[], c :: thms0⟩ :=
                  Relation.ReflTransGen.head (.open hInst)
                    ((kstep_discharge_list hPremIn).tail (.close rfl))
                obtain ⟨thms1, hTail, hAll⟩ := ih (c :: thms0)
                  (fun g hg => List.mem_cons_of_mem _ (hGiv g hg))
                  (fun s hs => by
                    simp only [SessionScope.stmts, SessionScope.push, List.filterMap_append,
                      List.filterMap_cons, List.filterMap_nil, ScopeEntry.stmt?, List.mem_append,
                      List.mem_singleton] at hs
                    rcases hs with hOld | rfl
                    · exact List.mem_cons_of_mem _ (hStmts s hOld)
                    · exact List.mem_cons_self)
                exact ⟨thms1, hOne.trans hTail, hAll⟩
  obtain ⟨thms, hKRun, hIn⟩ :=
    hSim hSem finalScope.givens (fun _ h => h) (fun _ h => by simp [SessionScope.stmts, SessionScope.empty] at h)
  exact ⟨thms, hKRun, hIn, fun claim hc =>
    Mettapedia.Logic.TierZero.reachable_derivable_from hKRun claim (hIn claim hc)⟩

end Bridges

end ScopedSessions

/-! ============================================================================
# Part II: Resumable Per-Rule Budgeted Turn Scheduling on Pure HO Transform
============================================================================ -/

namespace ResumableScheduling

section SearchAndUnrestricted

variable {R Cfg Ans : Type}

/-- A finitely branching rule-labeled search system whose answer states are terminal. -/
structure SearchSystem (R Cfg Ans : Type) where
  isAnswer : Cfg → Option Ans
  nextSteps : Cfg → List (R × Cfg)
  answer_terminal : ∀ c a, isAnswer c = some a → nextSteps c = []

/-- Exact `N`-step reachability in the unrestricted nondeterministic search system. -/
inductive ReachesIn (sys : SearchSystem R Cfg Ans) : Nat → Cfg → Cfg → Prop where
  | refl (c : Cfg) : ReachesIn sys 0 c c
  | step {N : Nat} {c c1 c2 : Cfg} {r : R}
      (hMem : (r, c1) ∈ sys.nextSteps c) (hRest : ReachesIn sys N c1 c2) :
      ReachesIn sys (N + 1) c c2

/-- Arbitrary-depth reachability in `sys`. -/
def Reaches (sys : SearchSystem R Cfg Ans) (c1 c2 : Cfg) : Prop :=
  ∃ N, ReachesIn sys N c1 c2

theorem Reaches.refl (sys : SearchSystem R Cfg Ans) (c : Cfg) : Reaches sys c c :=
  ⟨0, .refl c⟩

theorem ReachesIn.trans {sys : SearchSystem R Cfg Ans} {M N : Nat} {c1 c2 c3 : Cfg}
    (h1 : ReachesIn sys M c1 c2) (h2 : ReachesIn sys N c2 c3) :
    ReachesIn sys (M + N) c1 c3 := by
  induction h1 with
  | refl _ => simpa using h2
  | step hMem _ ih =>
      have := ih h2
      simpa [Nat.succ_add] using ReachesIn.step hMem this

theorem Reaches.tail {sys : SearchSystem R Cfg Ans} {c0 c1 c2 : Cfg} {r : R}
    (h1 : Reaches sys c0 c1) (hStep : (r, c2) ∈ sys.nextSteps c1) :
    Reaches sys c0 c2 := by
  obtain ⟨M, hM⟩ := h1
  exact ⟨M + 1, hM.trans (.step hStep (.refl c2))⟩

/-- Answer `a` is reachable from `c` in exactly `N` unrestricted steps. -/
def ReachesAnswerIn (sys : SearchSystem R Cfg Ans) (N : Nat) (c : Cfg) (a : Ans) : Prop :=
  ∃ c', ReachesIn sys N c c' ∧ sys.isAnswer c' = some a

/-- Answer `a` is reachable from `c` in finitely many unrestricted steps. -/
def ReachesAnswer (sys : SearchSystem R Cfg Ans) (c : Cfg) (a : Ans) : Prop :=
  ∃ N, ReachesAnswerIn sys N c a

/-! ### Unrestricted nondeterministic HO Transform program (`unrestrictedProgram`) -/

inductive UnrestSrt where
  | atom
deriving DecidableEq

inductive UnrestOp (Cfg Ans : Type) : UnrestSrt → Type where
  | uRun (c : Cfg) : UnrestOp Cfg Ans .atom
  | uAns (a : Ans) : UnrestOp Cfg Ans .atom

abbrev unrestSig (Cfg Ans : Type) : Signature where
  Srt := UnrestSrt
  Op := UnrestOp Cfg Ans
  arity := fun _ => []

def uRun {Cfg Ans : Type} (c : Cfg) : Term (unrestSig Cfg Ans) [] .atom := .op (.uRun c) .nil
def uAns {Cfg Ans : Type} (a : Ans) : Term (unrestSig Cfg Ans) [] .atom := .op (.uAns a) .nil

def mkUnrestRule {Cfg Ans : Type} (src dst : UnrestOp Cfg Ans .atom) :
    Rule (Terms (unrestSig Cfg Ans)) where
  locals := ground (unrestSig Cfg Ans)
  body := ⟨[observe (Γ := []) (.op (.inl src) .nil)], [], [], [],
           [observe (Γ := []) (.op (.inl dst) .nil)]⟩
  collect := []

inductive UnrestSite (sys : SearchSystem R Cfg Ans) : Type where
  | step (c : Cfg) (r : R) (c' : Cfg) (h : (r, c') ∈ sys.nextSteps c)
  | ans (c : Cfg) (a : Ans) (h : sys.isAnswer c = some a)

/-- Unrestricted nondeterministic Transform program for `sys`. -/
def unrestrictedProgram (sys : SearchSystem R Cfg Ans) :
    RuleSyntax.Program (Terms (unrestSig Cfg Ans)) where
  Site := UnrestSite sys
  rule
    | .step c _ c' _ => mkUnrestRule (.uRun c) (.uRun c')
    | .ans c a _ => mkUnrestRule (.uRun c) (.uAns a)

theorem unrestrictedProgram_wellFormed (sys : SearchSystem R Cfg Ans) :
    ∀ r ∈ unrestrictedProgram sys, WellFormedRule UnrestSrt.atom r := by
  rintro r ⟨site, rfl⟩
  cases site with
  | step c _ c' _ =>
      show WellFormedRule UnrestSrt.atom (mkUnrestRule (.uRun c) (.uRun c'))
      unfold mkUnrestRule
      exact {
        noTell := rfl, noChecks := rfl, noCollect := rfl, atMostOneRead := Nat.zero_le 1
        takeShape := by
          intro obs hobs
          cases hobs with
          | head => refine ⟨_, rfl, ?_⟩; exact RigidMatchable.op (S := unrestSig Cfg Ans) (UnrestOp.uRun c) .nil
          | tail _ h => cases h
        readShape := by intro _ h; cases h
        prodShape := by
          intro obs hobs
          cases hobs with
          | head => exact ⟨_, rfl⟩
          | tail _ h => cases h
        covered := fun v => nomatch v
      }
  | ans c a _ =>
      show WellFormedRule UnrestSrt.atom (mkUnrestRule (.uRun c) (.uAns a))
      unfold mkUnrestRule
      exact {
        noTell := rfl, noChecks := rfl, noCollect := rfl, atMostOneRead := Nat.zero_le 1
        takeShape := by
          intro obs hobs
          cases hobs with
          | head => refine ⟨_, rfl, ?_⟩; exact RigidMatchable.op (S := unrestSig Cfg Ans) (UnrestOp.uRun c) .nil
          | tail _ h => cases h
        readShape := by intro _ h; cases h
        prodShape := by
          intro obs hobs
          cases hobs with
          | head => exact ⟨_, rfl⟩
          | tail _ h => cases h
        covered := fun v => nomatch v
      }

def initialUnrestrictedState {Cfg Ans : Type} (c0 : Cfg) :
    RuleSyntax.State (Terms (unrestSig Cfg Ans)) Nat :=
  initialState (uRun c0) [uRun c0]

private theorem unrestStep_singleton_iff (sys : SearchSystem R Cfg Ans)
    (x : Term (unrestSig Cfg Ans) [] .atom) (M' : Multiset (Term (unrestSig Cfg Ans) [] .atom)) :
    MultisetStep UnrestSrt.atom (unrestrictedProgram sys) {x} M' ↔
      ∃ c, x = uRun c ∧
        ((∃ r c', (r, c') ∈ sys.nextSteps c ∧ M' = {uRun c'}) ∨
         (∃ a, sys.isAnswer c = some a ∧ M' = {uAns a})) := by
  classical
  constructor
  · rintro ⟨r, ⟨site, rfl⟩, taken, read, made, ⟨h, hTake, hRead, hProd⟩, hLe, rfl⟩
    have hReadNil : read = [] := by
      cases site <;> (cases read with | nil => rfl | cons _ _ => simp [unrestrictedProgram, mkUnrestRule] at hRead)
    subst hReadNil
    have hTakenCases : taken = [] ∨ taken = [x] :=
      multiset_ofList_le_singleton_cases (by simpa using hLe)
    cases site with
    | step c r0 c' hMem =>
        have hTakenEq : taken = [x] := by
          rcases hTakenCases with rfl | hEq
          · simp [unrestrictedProgram, mkUnrestRule] at hTake
          · exact hEq
        subst hTakenEq
        cases made with
        | nil => simp [unrestrictedProgram, mkUnrestRule] at hProd
        | cons m ms =>
            cases ms with
            | cons _ _ => simp [unrestrictedProgram, mkUnrestRule] at hProd
            | nil =>
                simp only [unrestrictedProgram, mkUnrestRule, List.map_cons, List.map_nil,
                  List.cons.injEq, and_true] at hTake hProd
                have hx : uRun c = x :=
                  Rigid.include_injective (ground (unrestSig Cfg Ans)).arity _ _
                    (instantiateObservation_observe_eq_label hTake)
                have hm : uRun c' = m :=
                  Rigid.include_injective (ground (unrestSig Cfg Ans)).arity _ _
                    (instantiateObservation_observe_eq_label hProd)
                subst hx; subst hm
                exact ⟨c, rfl, Or.inl ⟨r0, c', hMem, by simp⟩⟩
    | ans c a hAns =>
        have hTakenEq : taken = [x] := by
          rcases hTakenCases with rfl | hEq
          · simp [unrestrictedProgram, mkUnrestRule] at hTake
          · exact hEq
        subst hTakenEq
        cases made with
        | nil => simp [unrestrictedProgram, mkUnrestRule] at hProd
        | cons m ms =>
            cases ms with
            | cons _ _ => simp [unrestrictedProgram, mkUnrestRule] at hProd
            | nil =>
                simp only [unrestrictedProgram, mkUnrestRule, List.map_cons, List.map_nil,
                  List.cons.injEq, and_true] at hTake hProd
                have hx : uRun c = x :=
                  Rigid.include_injective (ground (unrestSig Cfg Ans)).arity _ _
                    (instantiateObservation_observe_eq_label hTake)
                have hm : uAns a = m :=
                  Rigid.include_injective (ground (unrestSig Cfg Ans)).arity _ _
                    (instantiateObservation_observe_eq_label hProd)
                subst hx; subst hm
                exact ⟨c, rfl, Or.inr ⟨a, hAns, by simp⟩⟩
  · rintro ⟨c, rfl, (⟨r0, c', hMem, rfl⟩ | ⟨a, hAns, rfl⟩)⟩
    · refine ⟨mkUnrestRule (.uRun c) (.uRun c'), ⟨.step c r0 c' hMem, rfl⟩,
        [uRun c], [], [uRun c'], ⟨(fun e => nomatch e), ?_, rfl, ?_⟩, by simp, by simp⟩
      · simp only [mkUnrestRule, List.map_cons, List.map_nil, List.cons.injEq, and_true]
        apply instantiateObservation_observe_of_eq; rfl
      · simp only [mkUnrestRule, List.map_cons, List.map_nil, List.cons.injEq, and_true]
        apply instantiateObservation_observe_of_eq; rfl
    · refine ⟨mkUnrestRule (.uRun c) (.uAns a), ⟨.ans c a hAns, rfl⟩,
        [uRun c], [], [uAns a], ⟨(fun e => nomatch e), ?_, rfl, ?_⟩, by simp, by simp⟩
      · simp only [mkUnrestRule, List.map_cons, List.map_nil, List.cons.injEq, and_true]
        apply instantiateObservation_observe_of_eq; rfl
      · simp only [mkUnrestRule, List.map_cons, List.map_nil, List.cons.injEq, and_true]
        apply instantiateObservation_observe_of_eq; rfl

/-- Exact equivalence between unrestricted nondeterministic HO Transform transitions
(`unrestrictedProgram sys`) and `ReachesAnswer sys`. -/
theorem unrestricted_transition_iff (sys : SearchSystem R Cfg Ans) (c0 : Cfg) (a : Ans) :
    (∃ w',
      Relation.ReflTransGen
        (RuleSyntax.Transition (contextual (unrestSig Cfg Ans)) Nat
          (declarations (unrestSig Cfg Ans)) (unrestrictedProgram sys))
        (initialUnrestrictedState c0) w' ∧
      CarriesBag w' {uAns a}) ↔
    ReachesAnswer sys c0 a := by
  have hInit : CarriesBag (initialUnrestrictedState (Ans := Ans) c0) {uRun (Ans := Ans) c0} := by
    simpa [initialUnrestrictedState] using carriesBag_initialState (uRun (Ans := Ans) c0) [uRun (Ans := Ans) c0]
  have hFwd : ∀ {N : Nat} {c : Cfg}, ReachesAnswerIn sys N c a →
      Relation.ReflTransGen (MultisetStep UnrestSrt.atom (unrestrictedProgram sys)) {uRun c} {uAns a} := by
    intro N
    induction N with
    | zero =>
        intro c ⟨c', hR, hA⟩
        cases hR
        exact .single ((unrestStep_singleton_iff sys _ _).mpr ⟨c, rfl, Or.inr ⟨a, hA, rfl⟩⟩)
    | succ N ih =>
        intro c ⟨c', hR, hA⟩
        cases hR with
        | step hMem hTail =>
            rename_i c1 r0
            have hS : MultisetStep UnrestSrt.atom (unrestrictedProgram sys) {uRun c} {uRun c1} :=
              (unrestStep_singleton_iff sys _ _).mpr ⟨c, rfl, Or.inl ⟨r0, c1, hMem, rfl⟩⟩
            exact .head hS (ih ⟨c', hTail, hA⟩)
  have hBwd : ∀ {M' : Multiset (Term (unrestSig Cfg Ans) [] .atom)},
      Relation.ReflTransGen (MultisetStep UnrestSrt.atom (unrestrictedProgram sys)) {uRun c0} M' →
      (∃ c, M' = {uRun c} ∧ Reaches sys c0 c) ∨ (∃ a', M' = {uAns a'} ∧ ReachesAnswer sys c0 a') := by
    intro M' hRun
    induction hRun with
    | refl => exact Or.inl ⟨c0, rfl, .refl sys c0⟩
    | tail _ hLast ih =>
        rcases ih with ⟨c, rfl, hRc⟩ | ⟨a', rfl, _⟩
        · obtain ⟨c1, hEq, hStep⟩ := (unrestStep_singleton_iff sys _ _).mp hLast
          have hc : c = c1 := UnrestOp.uRun.inj (Term.op.inj hEq).1
          subst hc
          rcases hStep with ⟨r0, c', hMem, rfl⟩ | ⟨a', hAns, rfl⟩
          · exact Or.inl ⟨c', rfl, hRc.tail hMem⟩
          · obtain ⟨N, hN⟩ := hRc
            exact Or.inr ⟨a', rfl, ⟨N, c, hN, hAns⟩⟩
        · obtain ⟨_, hEq, _⟩ := (unrestStep_singleton_iff sys _ _).mp hLast
          cases hEq
  constructor
  · rintro ⟨w', hRun, hCarry'⟩
    obtain ⟨M', hMRun, hMCarry⟩ :=
      bisim_runs_backward (unrestrictedProgram_wellFormed sys) hInit hRun
    have hBagEq : M' = {uAns a} := by
      obtain ⟨⟨b0, σ0, hSol0⟩, t1, ht1, hEq1⟩ := hCarry'
      obtain ⟨_, t2, ht2, hEq2⟩ := hMCarry
      rw [← hEq2, ← hEq1]
      apply Multiset.map_congr rfl
      intro o ho
      exact label_injective b0 ((ht2 o ho b0 σ0 hSol0).symm.trans (ht1 o ho b0 σ0 hSol0))
    subst hBagEq
    rcases hBwd hMRun with ⟨c, hEq, _⟩ | ⟨a', hEq, hRA⟩
    · cases multiset_singleton_inj hEq
    · have ha : a = a' := UnrestOp.uAns.inj (Term.op.inj (multiset_singleton_inj hEq)).1
      exact ha ▸ hRA
  · rintro ⟨N, hNA⟩
    obtain ⟨w', hRun, hCarry'⟩ :=
      bisim_runs_forward (unrestrictedProgram_wellFormed sys) hInit (hFwd hNA)
    exact ⟨w', hRun, hCarry'⟩

end SearchAndUnrestricted

/-! ### Constructive Resumable Per-Rule Turn Engine -/

section FunctionalScheduler

variable {R Cfg Ans : Type}

/-- A queued work item in the round-robin turn scheduler: either an active branch
node or a forked pending rule transition awaiting rule `r`'s allowance. -/
inductive WorkItem (R Cfg : Type) where
  | node (c : Cfg)
  | edge (r : R) (c' : Cfg)
deriving DecidableEq

/-- Consume one unit of rule `r`'s allowance. -/
def decBudget [DecidableEq R] (rem : R → Nat) (r : R) : R → Nat :=
  fun r' => if r' = r then rem r - 1 else rem r'

/-- Total remaining allowance across all rules in a finite rule set `R`. -/
def totalBudget [Fintype R] (rem : R → Nat) : Nat :=
  Finset.univ.sum rem

theorem totalBudget_decBudget [Fintype R] [DecidableEq R]
    (rem : R → Nat) (r : R) (hPos : 0 < rem r) :
    totalBudget (decBudget rem r) + 1 = totalBudget rem := by
  unfold totalBudget decBudget
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r),
      ← Finset.add_sum_erase _ rem (Finset.mem_univ r)]
  simp only [↓reduceIte]
  have hRest : (Finset.univ.erase r).sum (fun r' => if r' = r then rem r - 1 else rem r') =
      (Finset.univ.erase r).sum rem := by
    apply Finset.sum_congr rfl
    intro x hx
    simp [Finset.ne_of_mem_erase hx]
  rw [hRest]
  change rem r - 1 + (Finset.univ.erase r).sum rem + 1 = rem r + (Finset.univ.erase r).sum rem
  omega

/-- Outcome of a single resumable branch turn under a per-rule allowance budget. -/
inductive TurnOutcome (R Cfg Ans : Type) where
  | answered (a : Ans)
  | exhausted
  | yielded (suspended : List (WorkItem R Cfg))
deriving DecidableEq

/-- Execute a single branch's resumable turn under remaining per-rule budget `rem`.
Terminates constructively by `totalBudget rem`: every single rule firing consumes 1 unit. -/
def runTurn [Fintype R] [DecidableEq R] (sys : SearchSystem R Cfg Ans)
    (rem : R → Nat) : WorkItem R Cfg → TurnOutcome R Cfg Ans
  | .node c =>
      match sys.isAnswer c with
      | some a => .answered a
      | none =>
          match sys.nextSteps c with
          | [] => .exhausted
          | [(r, c')] =>
              if _hPos : 0 < rem r then
                runTurn sys (decBudget rem r) (.node c')
              else
                .yielded [.node c]
          | t1 :: t2 :: rest =>
              .yielded ((t1 :: t2 :: rest).map fun p => .edge p.1 p.2)
  | .edge r c' =>
      if _hPos : 0 < rem r then
        runTurn sys (decBudget rem r) (.node c')
      else
        .yielded [.edge r c']
termination_by totalBudget rem
decreasing_by
  all_goals
    have hDec := totalBudget_decBudget rem r ‹0 < rem r›
    omega

theorem runTurn_answer [Fintype R] [DecidableEq R] (sys : SearchSystem R Cfg Ans)
    (rem : R → Nat) {c : Cfg} {a : Ans} (h : sys.isAnswer c = some a) :
    runTurn sys rem (.node c) = .answered a := by
  rw [runTurn]; simp [h]

theorem runTurn_exhausted [Fintype R] [DecidableEq R] (sys : SearchSystem R Cfg Ans)
    (rem : R → Nat) {c : Cfg} (hA : sys.isAnswer c = none) (hN : sys.nextSteps c = []) :
    runTurn sys rem (.node c) = .exhausted := by
  rw [runTurn]; simp [hA, hN]

theorem runTurn_unary_step [Fintype R] [DecidableEq R] (sys : SearchSystem R Cfg Ans)
    (rem : R → Nat) {c c' : Cfg} {r : R}
    (hA : sys.isAnswer c = none) (hN : sys.nextSteps c = [(r, c')]) (hPos : 0 < rem r) :
    runTurn sys rem (.node c) = runTurn sys (decBudget rem r) (.node c') := by
  conv_lhs => rw [runTurn]
  simp [hA, hN, hPos]

theorem runTurn_unary_suspend [Fintype R] [DecidableEq R] (sys : SearchSystem R Cfg Ans)
    (rem : R → Nat) {c c' : Cfg} {r : R}
    (hA : sys.isAnswer c = none) (hN : sys.nextSteps c = [(r, c')]) (hZ : rem r = 0) :
    runTurn sys rem (.node c) = .yielded [.node c] := by
  rw [runTurn]; simp [hA, hN, hZ]

theorem runTurn_fork [Fintype R] [DecidableEq R] (sys : SearchSystem R Cfg Ans)
    (rem : R → Nat) {c : Cfg} {t1 t2 : R × Cfg} {rest : List (R × Cfg)}
    (hA : sys.isAnswer c = none) (hN : sys.nextSteps c = t1 :: t2 :: rest) :
    runTurn sys rem (.node c) = .yielded ((t1 :: t2 :: rest).map fun p => .edge p.1 p.2) := by
  rw [runTurn]; simp [hA, hN]

theorem runTurn_edge_fire [Fintype R] [DecidableEq R] (sys : SearchSystem R Cfg Ans)
    (rem : R → Nat) {r : R} {c' : Cfg} (hPos : 0 < rem r) :
    runTurn sys rem (.edge r c') = runTurn sys (decBudget rem r) (.node c') := by
  conv_lhs => rw [runTurn]
  simp [hPos]

theorem runTurn_edge_suspend [Fintype R] [DecidableEq R] (sys : SearchSystem R Cfg Ans)
    (rem : R → Nat) {r : R} {c' : Cfg} (hZ : rem r = 0) :
    runTurn sys rem (.edge r c') = .yielded [.edge r c'] := by
  rw [runTurn]; simp [hZ]

/-- State between scheduling rounds: FIFO queue of suspended branches plus collected answers. -/
structure RoundState (R Cfg Ans : Type) where
  queue : List (WorkItem R Cfg)
  answers : List Ans
deriving DecidableEq

def RoundState.init (roots : List Cfg) : RoundState R Cfg Ans :=
  ⟨roots.map .node, []⟩

/-- Execute one round over a queue `cur`, collecting new answers (prepended in discovery order)
and building the next-round FIFO queue. -/
def runRoundAux [Fintype R] [DecidableEq R] (sys : SearchSystem R Cfg Ans)
    (allowance : R → Nat) :
    List (WorkItem R Cfg) → List (WorkItem R Cfg) → List Ans → RoundState R Cfg Ans
  | [], revNext, ans => ⟨revNext.reverse, ans⟩
  | it :: cur, revNext, ans =>
      match runTurn sys allowance it with
      | .answered a => runRoundAux sys allowance cur revNext (a :: ans)
      | .exhausted => runRoundAux sys allowance cur revNext ans
      | .yielded items => runRoundAux sys allowance cur (items.foldl (fun acc x => x :: acc) revNext) ans

/-- Execute one full round-robin turn across every currently queued branch. -/
def runRound [Fintype R] [DecidableEq R] (sys : SearchSystem R Cfg Ans)
    (allowance : R → Nat) (st : RoundState R Cfg Ans) : RoundState R Cfg Ans :=
  runRoundAux sys allowance st.queue [] st.answers

/-- Execute `k` consecutive round-robin rounds. -/
def runRounds [Fintype R] [DecidableEq R] (sys : SearchSystem R Cfg Ans)
    (allowance : R → Nat) : Nat → RoundState R Cfg Ans → RoundState R Cfg Ans
  | 0, st => st
  | k + 1, st => runRounds sys allowance k (runRound sys allowance st)

/-- Three-way scheduler verdict distinguishing `answered`, `exhausted` (genuine negative proof),
and `suspended` (budget-paused work that may still answer in a later round). -/
inductive SchedVerdict (R Cfg Ans : Type) where
  | answered (answers : List Ans) (remaining : List (WorkItem R Cfg))
  | exhausted
  | suspended (remaining : List (WorkItem R Cfg))
deriving DecidableEq

/-- Classify a round-boundary scheduler state into the three-way verdict. -/
def verdictOf (st : RoundState R Cfg Ans) : SchedVerdict R Cfg Ans :=
  match st.answers with
  | a :: as => .answered (a :: as) st.queue
  | [] =>
      match st.queue with
      | [] => .exhausted
      | it :: rest => .suspended (it :: rest)

end FunctionalScheduler

/-! ### Pure HO Reflective Transform Realization (`schedSig` & `schedProgram`) -/

section HOSchedEncoding

variable {R Cfg Ans : Type}

/-- Sorts of the higher-order reflective resumable turn-scheduling calculus.
`cont` quotes (`@`) a suspended branch continuation abstracted over its next-turn `.budget`. -/
inductive SchedSrt where
  | atom
  | budget
  | item
  | queue
  | ansList
  | cont
deriving DecidableEq

inductive SchedOp (R Cfg Ans : Type) : SchedSrt → Type where
  | bLit (rem : R → Nat) : SchedOp R Cfg Ans .budget
  | iLit (it : WorkItem R Cfg) : SchedOp R Cfg Ans .item
  | qNil : SchedOp R Cfg Ans .queue
  | qCons : SchedOp R Cfg Ans .queue
  | ansNil : SchedOp R Cfg Ans .ansList
  | ansCons (a : Ans) : SchedOp R Cfg Ans .ansList
  | sQuote : SchedOp R Cfg Ans .cont
  | aRun : SchedOp R Cfg Ans .atom
  | aIdle : SchedOp R Cfg Ans .atom
  | aFrame : SchedOp R Cfg Ans .atom
  | aRev : SchedOp R Cfg Ans .atom
  | aDone : SchedOp R Cfg Ans .atom

def schedArity : {s : SchedSrt} → SchedOp R Cfg Ans s → List (List SchedSrt × SchedSrt)
  | _, .bLit _ => []
  | _, .iLit _ => []
  | _, .qNil => []
  | _, .qCons => [([], .cont), ([], .queue)]
  | _, .ansNil => []
  | _, .ansCons _ => [([], .ansList)]
  | _, .sQuote => [([.budget], .atom)]
  | _, .aRun => [([], .budget), ([], .item)]
  | _, .aIdle => [([], .queue), ([], .queue), ([], .ansList)]
  | _, .aFrame => [([], .queue), ([], .queue), ([], .ansList)]
  | _, .aRev => [([], .queue), ([], .queue), ([], .ansList)]
  | _, .aDone => [([], .ansList)]

/-- Native many-sorted binding signature for resumable per-rule turn scheduling. -/
abbrev schedSig (R Cfg Ans : Type) : Signature where
  Srt := SchedSrt
  Op := SchedOp R Cfg Ans
  arity := schedArity

local notation "TSig" => schedSig R Cfg Ans

def bLit {Γ : Ctx TSig} (rem : R → Nat) : Term TSig Γ .budget := .op (.bLit rem) .nil
def iLit {Γ : Ctx TSig} (it : WorkItem R Cfg) : Term TSig Γ .item := .op (.iLit it) .nil
def qNil {Γ : Ctx TSig} : Term TSig Γ .queue := .op .qNil .nil
def qCons {Γ : Ctx TSig} (hd : Term TSig Γ .cont) (tl : Term TSig Γ .queue) :
    Term TSig Γ .queue := .op .qCons (.cons hd (.cons tl .nil))
def ansNil {Γ : Ctx TSig} : Term TSig Γ .ansList := .op .ansNil .nil
def ansCons {Γ : Ctx TSig} (a : Ans) (tl : Term TSig Γ .ansList) : Term TSig Γ .ansList :=
  .op (.ansCons a) (.cons tl .nil)
def tQuote {Γ : Ctx TSig} (k : Term TSig (.budget :: Γ) .atom) : Term TSig Γ .cont :=
  .op .sQuote (.cons k .nil)
def aRun {Γ : Ctx TSig} (rem : Term TSig Γ .budget) (it : Term TSig Γ .item) :
    Term TSig Γ .atom := .op .aRun (.cons rem (.cons it .nil))
def aIdle {Γ : Ctx TSig} (cur rev : Term TSig Γ .queue) (ans : Term TSig Γ .ansList) :
    Term TSig Γ .atom := .op .aIdle (.cons cur (.cons rev (.cons ans .nil)))
def aFrame {Γ : Ctx TSig} (cur rev : Term TSig Γ .queue) (ans : Term TSig Γ .ansList) :
    Term TSig Γ .atom := .op .aFrame (.cons cur (.cons rev (.cons ans .nil)))
def aRev {Γ : Ctx TSig} (rev acc : Term TSig Γ .queue) (ans : Term TSig Γ .ansList) :
    Term TSig Γ .atom := .op .aRev (.cons rev (.cons acc (.cons ans .nil)))
def aDone {Γ : Ctx TSig} (ans : Term TSig Γ .ansList) : Term TSig Γ .atom :=
  .op .aDone (.cons ans .nil)

/-- Native activation (`*`) of a quoted branch continuation `k : [.budget] ⊢ .atom` at `rem`. -/
def instBudget (k : Term TSig [.budget] .atom) (rem : Term TSig [] .budget) :
    Term TSig [] .atom :=
  OSLF.Binding.bind (argsToSub (S := TSig) (.cons rem .nil)) k

/-- Quote (`@`) a suspended branch continuation abstracting over its next-round allowance. -/
def quoteItem (it : WorkItem R Cfg) : Term TSig [] .cont :=
  tQuote (aRun (.var .zero) (iLit it))

@[simp] theorem instBudget_quoteItem (Ans : Type) (it : WorkItem R Cfg) (rem : R → Nat) :
    instBudget (Ans := Ans) (aRun (.var .zero) (iLit it)) (bLit rem) = aRun (bLit rem) (iLit it) := rfl

def encodeQueue : List (WorkItem R Cfg) → Term TSig [] .queue
  | [] => qNil
  | it :: rest => qCons (quoteItem it) (encodeQueue rest)

def encodeAnswers : List Ans → Term TSig [] .ansList
  | [] => ansNil
  | a :: rest => ansCons a (encodeAnswers rest)

/-- Encode a round-boundary scheduler state as a ground HO reflective atom whose queue
entries are genuine `@`-quoted branch continuations. -/
def roundStateAtom (st : RoundState R Cfg Ans) : Term TSig [] .atom :=
  aIdle (encodeQueue st.queue) qNil (encodeAnswers st.answers)

def initialSchedState (roots : List Cfg) : RuleSyntax.State (Terms TSig) Nat :=
  initialState (aDone ansNil) [roundStateAtom (RoundState.init roots)]

/-! ### `RuleSyntax` helper constructors for `schedSig` -/

abbrev sFrameOf (arities : List (MetaArity TSig)) : Frame TSig where
  Names := Fin arities.length
  arity i := arities[i]

def smv {arities : List (MetaArity TSig)} (i : Fin arities.length) :
    Term (signature TSig (sFrameOf arities).arity) arities[i].1 arities[i].2 :=
  generator (sFrameOf arities).arity i

def fBLit {F : Frame TSig} {Γ : Ctx TSig} (rem : R → Nat) :
    Term (signature TSig F.arity) Γ .budget := .op (.inl (.bLit rem)) .nil
def fILit {F : Frame TSig} {Γ : Ctx TSig} (it : WorkItem R Cfg) :
    Term (signature TSig F.arity) Γ .item := .op (.inl (.iLit it)) .nil
def fQNil {F : Frame TSig} {Γ : Ctx TSig} :
    Term (signature TSig F.arity) Γ .queue := .op (.inl .qNil) .nil
def fQCons {F : Frame TSig} {Γ : Ctx TSig} (hd : Term (signature TSig F.arity) Γ .cont)
    (tl : Term (signature TSig F.arity) Γ .queue) : Term (signature TSig F.arity) Γ .queue :=
  .op (.inl .qCons) (.cons hd (.cons tl .nil))
def fAnsCons {F : Frame TSig} {Γ : Ctx TSig} (a : Ans)
    (tl : Term (signature TSig F.arity) Γ .ansList) : Term (signature TSig F.arity) Γ .ansList :=
  .op (.inl (.ansCons a)) (.cons tl .nil)
def fTQuote {F : Frame TSig} {Γ : Ctx TSig}
    (k : Term (signature TSig F.arity) (.budget :: Γ) .atom) : Term (signature TSig F.arity) Γ .cont :=
  .op (.inl .sQuote) (.cons k .nil)
def fARun {F : Frame TSig} {Γ : Ctx TSig} (rem : Term (signature TSig F.arity) Γ .budget)
    (it : Term (signature TSig F.arity) Γ .item) : Term (signature TSig F.arity) Γ .atom :=
  .op (.inl .aRun) (.cons rem (.cons it .nil))
def fAIdle {F : Frame TSig} {Γ : Ctx TSig} (cur rev : Term (signature TSig F.arity) Γ .queue)
    (ans : Term (signature TSig F.arity) Γ .ansList) : Term (signature TSig F.arity) Γ .atom :=
  .op (.inl .aIdle) (.cons cur (.cons rev (.cons ans .nil)))
def fAFrame {F : Frame TSig} {Γ : Ctx TSig} (cur rev : Term (signature TSig F.arity) Γ .queue)
    (ans : Term (signature TSig F.arity) Γ .ansList) : Term (signature TSig F.arity) Γ .atom :=
  .op (.inl .aFrame) (.cons cur (.cons rev (.cons ans .nil)))
def fARev {F : Frame TSig} {Γ : Ctx TSig} (rev acc : Term (signature TSig F.arity) Γ .queue)
    (ans : Term (signature TSig F.arity) Γ .ansList) : Term (signature TSig F.arity) Γ .atom :=
  .op (.inl .aRev) (.cons rev (.cons acc (.cons ans .nil)))
def fADone {F : Frame TSig} {Γ : Ctx TSig} (ans : Term (signature TSig F.arity) Γ .ansList) :
    Term (signature TSig F.arity) Γ .atom :=
  .op (.inl .aDone) (.cons ans .nil)

def fQuoteItem {F : Frame TSig} (it : WorkItem R Cfg) : Term (signature TSig F.arity) [] .cont :=
  fTQuote (fARun (.var .zero) (fILit it))

def fPushQuotedList {F : Frame TSig} (items : List (WorkItem R Cfg))
    (rev : Term (signature TSig F.arity) [] .queue) : Term (signature TSig F.arity) [] .queue :=
  items.foldl (fun acc it => fQCons (fQuoteItem it) acc) rev

def mkSchedRule (arities : List (MetaArity TSig))
    (takes produces : List (Term (signature TSig (sFrameOf arities).arity) [] .atom)) :
    Rule (Terms TSig) where
  locals := sFrameOf arities
  body := ⟨takes.map observe, [], [], [], produces.map observe⟩
  collect := []

/-- Named variables for `ruleResumeNext`: `$k : ([.budget], .atom)`, `$cur`, `$rev`, `$ans`. -/
inductive ResumeVar where
  | k
  | cur
  | rev
  | ans
deriving DecidableEq

/-- Frame for `ruleResumeNext`: `$k : ([.budget], .atom)`, `$cur`, `$rev`, `$ans`. -/
abbrev resumeFrame : Frame TSig where
  Names := ResumeVar
  arity
    | .k => ([.budget], .atom)
    | .cur => ([], .queue)
    | .rev => ([], .queue)
    | .ans => ([], .ansList)

/-- Native `*` activation of `$k` at fresh allowance `allowance`. -/
def appBudgetCont (rem : Term (signature TSig (resumeFrame (R := R) (Cfg := Cfg) (Ans := Ans)).arity) [] .budget) :
    Term (signature TSig (resumeFrame (R := R) (Cfg := Cfg) (Ans := Ans)).arity) [] .atom :=
  .op (.inr (.mk ResumeVar.k)) (.cons rem .nil)

/-- 1. `resumeNext`: pops a `@`-quoted continuation `$k` from `curQ` and activates `*($k allowance)`. -/
def ruleResumeNext (allowance : R → Nat) : Rule (Terms TSig) where
  locals := resumeFrame
  body := ⟨[observe (fAIdle (Γ := [])
              (fQCons (fTQuote (generator resumeFrame.arity .k)) (generator resumeFrame.arity .cur))
              (generator resumeFrame.arity .rev) (generator resumeFrame.arity .ans))],
           [], [], [],
           [observe (appBudgetCont (fBLit allowance)),
            observe (fAFrame (Γ := [])
              (generator resumeFrame.arity .cur) (generator resumeFrame.arity .rev)
              (generator resumeFrame.arity .ans))]⟩
  collect := []

/-- 2. `startNextRound`: when `curQ = qNil` and `revNext` is nonempty, start reversing `revNext` to FIFO. -/
def ruleStartNextRound : Rule (Terms TSig) :=
  let ar : List (MetaArity TSig) := [([], .cont), ([], .queue), ([], .ansList)]
  mkSchedRule ar
    [fAIdle fQNil (fQCons (smv ⟨0, by simp [ar]⟩) (smv ⟨1, by simp [ar]⟩)) (smv ⟨2, by simp [ar]⟩)]
    [fARev (fQCons (smv ⟨0, by simp [ar]⟩) (smv ⟨1, by simp [ar]⟩)) fQNil (smv ⟨2, by simp [ar]⟩)]

/-- 3. `revStep`: moves one `@`-quoted continuation while reversing `revNext` into `curQ`. -/
def ruleRevStep : Rule (Terms TSig) :=
  let ar : List (MetaArity TSig) := [([], .cont), ([], .queue), ([], .queue), ([], .ansList)]
  mkSchedRule ar
    [fARev (fQCons (smv ⟨0, by simp [ar]⟩) (smv ⟨1, by simp [ar]⟩)) (smv ⟨2, by simp [ar]⟩) (smv ⟨3, by simp [ar]⟩)]
    [fARev (smv ⟨1, by simp [ar]⟩) (fQCons (smv ⟨0, by simp [ar]⟩) (smv ⟨2, by simp [ar]⟩)) (smv ⟨3, by simp [ar]⟩)]

/-- 4. `revDone`: finishes queue reversal and opens the next round. -/
def ruleRevDone : Rule (Terms TSig) :=
  let ar : List (MetaArity TSig) := [([], .queue), ([], .ansList)]
  mkSchedRule ar
    [fARev fQNil (smv ⟨0, by simp [ar]⟩) (smv ⟨1, by simp [ar]⟩)]
    [fAIdle (smv ⟨0, by simp [ar]⟩) fQNil (smv ⟨1, by simp [ar]⟩)]

/-- 5. `finish`: when both queues are empty, emit terminal `aDone ans`. -/
def ruleFinish : Rule (Terms TSig) :=
  let ar : List (MetaArity TSig) := [([], .ansList)]
  mkSchedRule ar
    [fAIdle fQNil fQNil (smv ⟨0, by simp [ar]⟩)]
    [fADone (smv ⟨0, by simp [ar]⟩)]

/-- 6. `branchAnswer`: records an answer `a` and yields turn back to `aIdle`. -/
def ruleBranchAnswer (rem : R → Nat) (c : Cfg) (a : Ans) : Rule (Terms TSig) :=
  let ar : List (MetaArity TSig) := [([], .queue), ([], .queue), ([], .ansList)]
  mkSchedRule ar
    [fARun (fBLit rem) (fILit (.node c)),
     fAFrame (smv ⟨0, by simp [ar]⟩) (smv ⟨1, by simp [ar]⟩) (smv ⟨2, by simp [ar]⟩)]
    [fAIdle (smv ⟨0, by simp [ar]⟩) (smv ⟨1, by simp [ar]⟩) (fAnsCons a (smv ⟨2, by simp [ar]⟩))]

/-- 7. `branchExhausted`: retires a dead branch (`nextSteps c = []`) and yields turn. -/
def ruleBranchExhausted (rem : R → Nat) (c : Cfg) : Rule (Terms TSig) :=
  let ar : List (MetaArity TSig) := [([], .queue), ([], .queue), ([], .ansList)]
  mkSchedRule ar
    [fARun (fBLit rem) (fILit (.node c)),
     fAFrame (smv ⟨0, by simp [ar]⟩) (smv ⟨1, by simp [ar]⟩) (smv ⟨2, by simp [ar]⟩)]
    [fAIdle (smv ⟨0, by simp [ar]⟩) (smv ⟨1, by simp [ar]⟩) (smv ⟨2, by simp [ar]⟩)]

/-- 8. `branchStepUnary`: consumes 1 unit of rule `r` and advances in-turn to `c'`. -/
def ruleBranchStepUnary [DecidableEq R] (rem : R → Nat) (c : Cfg) (r : R) (c' : Cfg) :
    Rule (Terms TSig) :=
  mkSchedRule []
    [fARun (fBLit rem) (fILit (.node c))]
    [fARun (fBLit (decBudget rem r)) (fILit (.node c'))]

/-- 9. `branchSuspendUnary`: when `rem r = 0`, quotes `@(b. aRun b (node c))` onto `revNext`. -/
def ruleBranchSuspendUnary (rem : R → Nat) (c : Cfg) : Rule (Terms TSig) :=
  let ar : List (MetaArity TSig) := [([], .queue), ([], .queue), ([], .ansList)]
  mkSchedRule ar
    [fARun (fBLit rem) (fILit (.node c)),
     fAFrame (smv ⟨0, by simp [ar]⟩) (smv ⟨1, by simp [ar]⟩) (smv ⟨2, by simp [ar]⟩)]
    [fAIdle (smv ⟨0, by simp [ar]⟩) (fQCons (fQuoteItem (.node c)) (smv ⟨1, by simp [ar]⟩)) (smv ⟨2, by simp [ar]⟩)]

/-- 10. `branchFork`: quotes each forked transition `(r, c')` as `@(b. aRun b (edge r c'))` onto `revNext`. -/
def ruleBranchFork (rem : R → Nat) (c : Cfg) (items : List (WorkItem R Cfg)) : Rule (Terms TSig) :=
  let ar : List (MetaArity TSig) := [([], .queue), ([], .queue), ([], .ansList)]
  mkSchedRule ar
    [fARun (fBLit rem) (fILit (.node c)),
     fAFrame (smv ⟨0, by simp [ar]⟩) (smv ⟨1, by simp [ar]⟩) (smv ⟨2, by simp [ar]⟩)]
    [fAIdle (smv ⟨0, by simp [ar]⟩) (fPushQuotedList items (smv ⟨1, by simp [ar]⟩)) (smv ⟨2, by simp [ar]⟩)]

/-- 11. `edgeFire`: when `rem r > 0`, consumes 1 unit of rule `r` and activates `node c'`. -/
def ruleEdgeFire [DecidableEq R] (rem : R → Nat) (r : R) (c' : Cfg) : Rule (Terms TSig) :=
  mkSchedRule []
    [fARun (fBLit rem) (fILit (.edge r c'))]
    [fARun (fBLit (decBudget rem r)) (fILit (.node c'))]

/-- 12. `edgeSuspend`: when `rem r = 0`, re-quotes `@(b. aRun b (edge r c'))` onto `revNext`. -/
def ruleEdgeSuspend (rem : R → Nat) (r : R) (c' : Cfg) : Rule (Terms TSig) :=
  let ar : List (MetaArity TSig) := [([], .queue), ([], .queue), ([], .ansList)]
  mkSchedRule ar
    [fARun (fBLit rem) (fILit (.edge r c')),
     fAFrame (smv ⟨0, by simp [ar]⟩) (smv ⟨1, by simp [ar]⟩) (smv ⟨2, by simp [ar]⟩)]
    [fAIdle (smv ⟨0, by simp [ar]⟩) (fQCons (fQuoteItem (.edge r c')) (smv ⟨1, by simp [ar]⟩)) (smv ⟨2, by simp [ar]⟩)]

/-- Rule sites of the pure HO Reflective Transform round-robin scheduler. -/
inductive SchedSite [DecidableEq R] (sys : SearchSystem R Cfg Ans) : Type where
  | resumeNext
  | startNextRound
  | revStep
  | revDone
  | finish
  | branchAnswer (rem : R → Nat) (c : Cfg) (a : Ans) (h : sys.isAnswer c = some a)
  | branchExhausted (rem : R → Nat) (c : Cfg) (hA : sys.isAnswer c = none) (hN : sys.nextSteps c = [])
  | branchStepUnary (rem : R → Nat) (c : Cfg) (r : R) (c' : Cfg)
      (hA : sys.isAnswer c = none) (hN : sys.nextSteps c = [(r, c')]) (hPos : 0 < rem r)
  | branchSuspendUnary (rem : R → Nat) (c : Cfg) (r : R) (c' : Cfg)
      (hA : sys.isAnswer c = none) (hN : sys.nextSteps c = [(r, c')]) (hZ : rem r = 0)
  | branchFork (rem : R → Nat) (c : Cfg) (t1 t2 : R × Cfg) (rest : List (R × Cfg))
      (hA : sys.isAnswer c = none) (hN : sys.nextSteps c = t1 :: t2 :: rest)
  | edgeFire (rem : R → Nat) (r : R) (c' : Cfg) (hPos : 0 < rem r)
  | edgeSuspend (rem : R → Nat) (r : R) (c' : Cfg) (hZ : rem r = 0)

/-- Pure HO Reflective Transform program realizing resumable per-rule turn scheduling. -/
def schedProgram [DecidableEq R] (sys : SearchSystem R Cfg Ans) (allowance : R → Nat) :
    RuleSyntax.Program (Terms TSig) where
  Site := SchedSite sys
  rule
    | .resumeNext => ruleResumeNext allowance
    | .startNextRound => ruleStartNextRound
    | .revStep => ruleRevStep
    | .revDone => ruleRevDone
    | .finish => ruleFinish
    | .branchAnswer rem c a _ => ruleBranchAnswer rem c a
    | .branchExhausted rem c _ _ => ruleBranchExhausted rem c
    | .branchStepUnary rem c r c' _ _ _ => ruleBranchStepUnary rem c r c'
    | .branchSuspendUnary rem c _ _ _ _ _ => ruleBranchSuspendUnary rem c
    | .branchFork rem c t1 t2 rest _ _ =>
        ruleBranchFork rem c ((t1 :: t2 :: rest).map fun p => .edge p.1 p.2)
    | .edgeFire rem r c' _ => ruleEdgeFire rem r c'
    | .edgeSuspend rem r c' _ => ruleEdgeSuspend rem r c'

private theorem sched_wf_frame3 (rem : R → Nat) (it : WorkItem R Cfg)
    (prod : Term (signature TSig (sFrameOf [([], .queue), ([], .queue), ([], .ansList)]).arity) [] .atom) :
    WellFormedRule SchedSrt.atom
      (mkSchedRule [([], .queue), ([], .queue), ([], .ansList)]
        [fARun (fBLit rem) (fILit it),
         fAFrame (smv ⟨0, by simp⟩) (smv ⟨1, by simp⟩) (smv ⟨2, by simp⟩)]
        [prod]) := by
  unfold mkSchedRule
  exact {
    noTell := rfl
    noChecks := rfl
    noCollect := rfl
    atMostOneRead := Nat.zero_le 1
    takeShape := by
      intro obs hobs
      cases hobs with
      | head =>
          refine ⟨_, rfl, ?_⟩
          dsimp only [fARun, fBLit, fILit]
          exact RigidMatchable.op (S := TSig) SchedOp.aRun
            (.cons (RigidMatchable.op (S := TSig) (SchedOp.bLit rem) .nil)
              (.cons (RigidMatchable.op (S := TSig) (SchedOp.iLit it) .nil) .nil))
      | tail _ h2 =>
          cases h2 with
          | head =>
              refine ⟨_, rfl, ?_⟩
              dsimp only [fAFrame, smv]
              exact RigidMatchable.op (S := TSig) SchedOp.aFrame
                (.cons (.gen _) (.cons (.gen _) (.cons (.gen _) .nil)))
          | tail _ h3 => cases h3
    readShape := by intro _ h; cases h
    prodShape := by
      intro obs hobs
      cases hobs with
      | head => exact ⟨prod, rfl⟩
      | tail _ h => cases h
    covered := by
      intro v
      refine ⟨observe (fAFrame (Γ := []) (smv ⟨0, by simp⟩) (smv ⟨1, by simp⟩) (smv ⟨2, by simp⟩)),
        List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
      change Fin 3 at v
      fin_cases v
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr (Or.inl (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inl (Or.inl rfl)))
  }

theorem schedProgram_wellFormed [DecidableEq R] (sys : SearchSystem R Cfg Ans) (allowance : R → Nat) :
    ∀ r ∈ schedProgram sys allowance, WellFormedRule SchedSrt.atom r := by
  rintro r ⟨site, rfl⟩
  cases site with
  | resumeNext =>
      show WellFormedRule SchedSrt.atom (ruleResumeNext allowance)
      unfold ruleResumeNext
      exact {
        noTell := rfl, noChecks := rfl, noCollect := rfl, atMostOneRead := Nat.zero_le 1
        takeShape := by
          intro obs hobs
          cases hobs with
          | head =>
              refine ⟨_, rfl, ?_⟩
              dsimp only [fAIdle, fQCons, fTQuote]
              exact RigidMatchable.op (S := TSig) SchedOp.aIdle
                (.cons (RigidMatchable.op (S := TSig) SchedOp.qCons
                  (.cons (RigidMatchable.op (S := TSig) SchedOp.sQuote
                    (.cons (RigidMatchable.gen (S := TSig) (F := resumeFrame) ResumeVar.k) .nil))
                    (.cons (RigidMatchable.gen (S := TSig) (F := resumeFrame) ResumeVar.cur) .nil)))
                  (.cons (RigidMatchable.gen (S := TSig) (F := resumeFrame) ResumeVar.rev)
                    (.cons (RigidMatchable.gen (S := TSig) (F := resumeFrame) ResumeVar.ans) .nil)))
          | tail _ h => cases h
        readShape := by intro _ h; cases h
        prodShape := by
          intro obs hobs
          cases hobs with
          | head => exact ⟨_, rfl⟩
          | tail _ h2 =>
              cases h2 with
              | head => exact ⟨_, rfl⟩
              | tail _ h3 => cases h3
        covered := by
          intro v
          refine ⟨observe (fAIdle (Γ := [])
            (fQCons (fTQuote (generator resumeFrame.arity .k)) (generator resumeFrame.arity .cur))
            (generator resumeFrame.arity .rev) (generator resumeFrame.arity .ans)),
            List.mem_append_left _ List.mem_cons_self, ?_⟩
          cases v
          · exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
          · exact Or.inl (Or.inr (Or.inl (Or.inl rfl)))
          · exact Or.inr (Or.inl (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inl (Or.inl rfl)))
      }
  | startNextRound =>
      show WellFormedRule SchedSrt.atom ruleStartNextRound
      unfold ruleStartNextRound mkSchedRule
      exact {
        noTell := rfl, noChecks := rfl, noCollect := rfl, atMostOneRead := Nat.zero_le 1
        takeShape := by
          intro obs hobs
          cases hobs with
          | head =>
              refine ⟨_, rfl, ?_⟩
              dsimp only [fAIdle, fQNil, fQCons, smv]
              exact RigidMatchable.op (S := TSig) SchedOp.aIdle
                (.cons (RigidMatchable.op (S := TSig) SchedOp.qNil .nil)
                  (.cons (RigidMatchable.op (S := TSig) SchedOp.qCons (.cons (.gen _) (.cons (.gen _) .nil)))
                    (.cons (.gen _) .nil)))
          | tail _ h => cases h
        readShape := by intro _ h; cases h
        prodShape := by
          intro obs hobs
          cases hobs with
          | head => exact ⟨_, rfl⟩
          | tail _ h => cases h
        covered := by
          intro v
          refine ⟨_, List.mem_append_left _ List.mem_cons_self, ?_⟩
          change Fin 3 at v
          fin_cases v
          · exact Or.inr (Or.inl (Or.inl (Or.inl rfl)))
          · exact Or.inr (Or.inl (Or.inr (Or.inl (Or.inl rfl))))
          · exact Or.inr (Or.inr (Or.inl (Or.inl rfl)))
      }
  | revStep =>
      show WellFormedRule SchedSrt.atom ruleRevStep
      unfold ruleRevStep mkSchedRule
      exact {
        noTell := rfl, noChecks := rfl, noCollect := rfl, atMostOneRead := Nat.zero_le 1
        takeShape := by
          intro obs hobs
          cases hobs with
          | head =>
              refine ⟨_, rfl, ?_⟩
              dsimp only [fARev, fQCons, smv]
              exact RigidMatchable.op (S := TSig) SchedOp.aRev
                (.cons (RigidMatchable.op (S := TSig) SchedOp.qCons (.cons (.gen _) (.cons (.gen _) .nil)))
                  (.cons (.gen _) (.cons (.gen _) .nil)))
          | tail _ h => cases h
        readShape := by intro _ h; cases h
        prodShape := by
          intro obs hobs
          cases hobs with
          | head => exact ⟨_, rfl⟩
          | tail _ h => cases h
        covered := by
          intro v
          refine ⟨_, List.mem_append_left _ List.mem_cons_self, ?_⟩
          change Fin 4 at v
          fin_cases v
          · exact Or.inl (Or.inl (Or.inl rfl))
          · exact Or.inl (Or.inr (Or.inl (Or.inl rfl)))
          · exact Or.inr (Or.inl (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inl (Or.inl rfl)))
      }
  | revDone =>
      show WellFormedRule SchedSrt.atom ruleRevDone
      unfold ruleRevDone mkSchedRule
      exact {
        noTell := rfl, noChecks := rfl, noCollect := rfl, atMostOneRead := Nat.zero_le 1
        takeShape := by
          intro obs hobs
          cases hobs with
          | head =>
              refine ⟨_, rfl, ?_⟩
              dsimp only [fARev, fQNil, smv]
              exact RigidMatchable.op (S := TSig) SchedOp.aRev
                (.cons (RigidMatchable.op (S := TSig) SchedOp.qNil .nil) (.cons (.gen _) (.cons (.gen _) .nil)))
          | tail _ h => cases h
        readShape := by intro _ h; cases h
        prodShape := by
          intro obs hobs
          cases hobs with
          | head => exact ⟨_, rfl⟩
          | tail _ h => cases h
        covered := by
          intro v
          refine ⟨_, List.mem_append_left _ List.mem_cons_self, ?_⟩
          change Fin 2 at v
          fin_cases v
          · exact Or.inr (Or.inl (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inl (Or.inl rfl)))
      }
  | finish =>
      show WellFormedRule SchedSrt.atom ruleFinish
      unfold ruleFinish mkSchedRule
      exact {
        noTell := rfl, noChecks := rfl, noCollect := rfl, atMostOneRead := Nat.zero_le 1
        takeShape := by
          intro obs hobs
          cases hobs with
          | head =>
              refine ⟨_, rfl, ?_⟩
              dsimp only [fAIdle, fQNil, smv]
              exact RigidMatchable.op (S := TSig) SchedOp.aIdle
                (.cons (RigidMatchable.op (S := TSig) SchedOp.qNil .nil)
                  (.cons (RigidMatchable.op (S := TSig) SchedOp.qNil .nil) (.cons (.gen _) .nil)))
          | tail _ h => cases h
        readShape := by intro _ h; cases h
        prodShape := by
          intro obs hobs
          cases hobs with
          | head => exact ⟨_, rfl⟩
          | tail _ h => cases h
        covered := by
          intro v
          refine ⟨_, List.mem_append_left _ List.mem_cons_self, ?_⟩
          change Fin 1 at v
          fin_cases v; exact Or.inr (Or.inr (Or.inl (Or.inl rfl)))
      }
  | branchAnswer rem c a _ => exact sched_wf_frame3 rem (.node c) _
  | branchExhausted rem c _ _ => exact sched_wf_frame3 rem (.node c) _
  | branchStepUnary rem c r c' _ _ _ =>
      show WellFormedRule SchedSrt.atom (ruleBranchStepUnary rem c r c')
      unfold ruleBranchStepUnary mkSchedRule
      exact {
        noTell := rfl, noChecks := rfl, noCollect := rfl, atMostOneRead := Nat.zero_le 1
        takeShape := by
          intro obs hobs
          cases hobs with
          | head =>
              refine ⟨_, rfl, ?_⟩
              dsimp only [fARun, fBLit, fILit]
              exact RigidMatchable.op (S := TSig) SchedOp.aRun
                (.cons (RigidMatchable.op (S := TSig) (SchedOp.bLit rem) .nil)
                  (.cons (RigidMatchable.op (S := TSig) (SchedOp.iLit (.node c)) .nil) .nil))
          | tail _ h => cases h
        readShape := by intro _ h; cases h
        prodShape := by
          intro obs hobs
          cases hobs with
          | head => exact ⟨_, rfl⟩
          | tail _ h => cases h
        covered := fun v => Fin.elim0 v
      }
  | branchSuspendUnary rem c _ _ _ _ _ => exact sched_wf_frame3 rem (.node c) _
  | branchFork rem c t1 t2 rest _ _ => exact sched_wf_frame3 rem (.node c) _
  | edgeFire rem r c' _ =>
      show WellFormedRule SchedSrt.atom (ruleEdgeFire rem r c')
      unfold ruleEdgeFire mkSchedRule
      exact {
        noTell := rfl, noChecks := rfl, noCollect := rfl, atMostOneRead := Nat.zero_le 1
        takeShape := by
          intro obs hobs
          cases hobs with
          | head =>
              refine ⟨_, rfl, ?_⟩
              dsimp only [fARun, fBLit, fILit]
              exact RigidMatchable.op (S := TSig) SchedOp.aRun
                (.cons (RigidMatchable.op (S := TSig) (SchedOp.bLit rem) .nil)
                  (.cons (RigidMatchable.op (S := TSig) (SchedOp.iLit (.edge r c')) .nil) .nil))
          | tail _ h => cases h
        readShape := by intro _ h; cases h
        prodShape := by
          intro obs hobs
          cases hobs with
          | head => exact ⟨_, rfl⟩
          | tail _ h => cases h
        covered := fun v => Fin.elim0 v
      }
  | edgeSuspend rem r c' _ => exact sched_wf_frame3 rem (.edge r c') _

/-! ### Forward lifting: `runTurn` / `runRound` / `runRounds` realize in `RuleSyntax.Transition` -/

private theorem instantiate_fPushQuotedList {F : Frame TSig}
    (h : Assignment F.arity (ground TSig).arity)
    (items : List (WorkItem R Cfg)) (rev : Term (signature TSig F.arity) [] .queue)
    (revG : Term TSig [] .queue)
    (hRev : instantiate h rev = Rigid.includeTerm (ground TSig).arity revG) :
    instantiate h (fPushQuotedList items rev) =
      Rigid.includeTerm (ground TSig).arity
        (items.foldl (fun acc it => qCons (quoteItem it) acc) revG) := by
  induction items generalizing rev revG with
  | nil => exact hRev
  | cons it rest ih =>
      simp only [fPushQuotedList, List.foldl_cons]
      apply ih
      simp [fQCons, fQuoteItem, fTQuote, fARun, fILit, instantiate, instantiateArgs,
        Rigid.includeTerm, Rigid.includeArgs, qCons, quoteItem, tQuote, aRun, iLit, hRev]

private theorem encodeQueue_foldl (Ans : Type) (items revList : List (WorkItem R Cfg)) :
    items.foldl (fun acc it => qCons (Ans := Ans) (quoteItem it) acc) (encodeQueue revList) =
      encodeQueue (items.foldl (fun acc x => x :: acc) revList) := by
  induction items generalizing revList with
  | nil => rfl
  | cons it rest ih =>
      simp only [List.foldl_cons]
      exact ih (it :: revList)

private theorem instantiate_appBudgetCont (k : Term TSig [.budget] .atom)
    (cur rev : Term TSig [] .queue) (ans : Term TSig [] .ansList) (rem : R → Nat) :
    let h : Assignment (resumeFrame (R := R) (Cfg := Cfg) (Ans := Ans)).arity (ground TSig).arity :=
      fun
      | .k => Rigid.includeTerm (ground TSig).arity k
      | .cur => Rigid.includeTerm (ground TSig).arity cur
      | .rev => Rigid.includeTerm (ground TSig).arity rev
      | .ans => Rigid.includeTerm (ground TSig).arity ans
    instantiate h (appBudgetCont (fBLit rem)) =
      Rigid.includeTerm (ground TSig).arity (instBudget k (bLit rem)) := by
  intro h
  unfold instBudget
  rw [Rigid.include_bind]
  change OSLF.Binding.bind
    (argsToSub (S := signature TSig (ground TSig).arity) (bs := [.budget])
      (.cons (Rigid.includeTerm (ground TSig).arity (bLit rem)) .nil))
    (Rigid.includeTerm (ground TSig).arity k) = _
  congr 1
  funext srt idx
  cases idx with
  | zero => rfl
  | succ idx' => exact nomatch idx'

private theorem step_resumeNext [DecidableEq R] (sys : SearchSystem R Cfg Ans) (allowance : R → Nat)
    (it : WorkItem R Cfg) (cur rev : Term TSig [] .queue) (ans : Term TSig [] .ansList) :
    MultisetStep SchedSrt.atom (schedProgram sys allowance)
      {aIdle (qCons (quoteItem it) cur) rev ans}
      (Multiset.ofList [aRun (bLit allowance) (iLit it), aFrame cur rev ans]) := by
  let k : Term TSig [.budget] .atom := aRun (.var .zero) (iLit it)
  let h : Assignment (resumeFrame (R := R) (Cfg := Cfg) (Ans := Ans)).arity (ground TSig).arity :=
    fun
    | .k => Rigid.includeTerm (ground TSig).arity k
    | .cur => Rigid.includeTerm (ground TSig).arity cur
    | .rev => Rigid.includeTerm (ground TSig).arity rev
    | .ans => Rigid.includeTerm (ground TSig).arity ans
  refine ⟨ruleResumeNext allowance, ⟨.resumeNext, rfl⟩,
    [aIdle (qCons (quoteItem it) cur) rev ans], [],
    [aRun (bLit allowance) (iLit it), aFrame cur rev ans], ⟨h, ?_, rfl, ?_⟩, by simp, by simp⟩
  · simp only [ruleResumeNext, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    apply instantiateObservation_observe_of_eq
    simp [fAIdle, fQCons, fTQuote, instantiate, instantiateArgs, instantiate_generator,
      Rigid.includeTerm, Rigid.includeArgs, aIdle, qCons, quoteItem, tQuote, h, k]
  · simp only [ruleResumeNext, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    constructor
    · apply instantiateObservation_observe_of_eq
      exact instantiate_appBudgetCont k cur rev ans allowance
    · apply instantiateObservation_observe_of_eq
      simp [fAFrame, instantiate, instantiateArgs, instantiate_generator,
        Rigid.includeTerm, Rigid.includeArgs, aFrame, h]

private theorem step_rev_full [DecidableEq R] (sys : SearchSystem R Cfg Ans) (allowance : R → Nat)
    (rev acc : List (WorkItem R Cfg)) (ans : Term TSig [] .ansList) :
    Relation.ReflTransGen (MultisetStep SchedSrt.atom (schedProgram sys allowance))
      {aRev (encodeQueue rev) (encodeQueue acc) ans}
      {aIdle (encodeQueue (rev.reverse ++ acc)) qNil ans} := by
  induction rev generalizing acc with
  | nil =>
      simp only [List.reverse_nil, List.nil_append, encodeQueue]
      refine .single ⟨ruleRevDone, ⟨.revDone, rfl⟩,
        [aRev qNil (encodeQueue acc) ans], [], [aIdle (encodeQueue acc) qNil ans],
        ⟨fun | ⟨0, _⟩ => Rigid.includeTerm (ground TSig).arity (encodeQueue acc)
             | ⟨1, _⟩ => Rigid.includeTerm (ground TSig).arity ans, ?_, rfl, ?_⟩, by simp, by simp⟩
      · simp only [ruleRevDone, mkSchedRule, List.map_cons, List.map_nil, List.cons.injEq, and_true]
        apply instantiateObservation_observe_of_eq
        simp [fARev, fQNil, smv, instantiate, instantiateArgs, instantiate_generator,
          Rigid.includeTerm, Rigid.includeArgs, aRev, qNil]
      · simp only [ruleRevDone, mkSchedRule, List.map_cons, List.map_nil, List.cons.injEq, and_true]
        apply instantiateObservation_observe_of_eq
        simp [fAIdle, fQNil, smv, instantiate, instantiateArgs, instantiate_generator,
          Rigid.includeTerm, Rigid.includeArgs, aIdle, qNil]
  | cons hd tl ih =>
      have hOne : MultisetStep SchedSrt.atom (schedProgram sys allowance)
          {aRev (qCons (quoteItem hd) (encodeQueue tl)) (encodeQueue acc) ans}
          {aRev (encodeQueue tl) (qCons (quoteItem hd) (encodeQueue acc)) ans} := by
        refine ⟨ruleRevStep, ⟨.revStep, rfl⟩,
          [aRev (qCons (quoteItem hd) (encodeQueue tl)) (encodeQueue acc) ans], [],
          [aRev (encodeQueue tl) (qCons (quoteItem hd) (encodeQueue acc)) ans],
          ⟨fun | ⟨0, _⟩ => Rigid.includeTerm (ground TSig).arity (quoteItem hd)
               | ⟨1, _⟩ => Rigid.includeTerm (ground TSig).arity (encodeQueue tl)
               | ⟨2, _⟩ => Rigid.includeTerm (ground TSig).arity (encodeQueue acc)
               | ⟨3, _⟩ => Rigid.includeTerm (ground TSig).arity ans, ?_, rfl, ?_⟩, by simp, by simp⟩
        · simp only [ruleRevStep, mkSchedRule, List.map_cons, List.map_nil, List.cons.injEq, and_true]
          apply instantiateObservation_observe_of_eq
          simp [fARev, fQCons, smv, instantiate, instantiateArgs, instantiate_generator,
            Rigid.includeTerm, Rigid.includeArgs, aRev, qCons]
        · simp only [ruleRevStep, mkSchedRule, List.map_cons, List.map_nil, List.cons.injEq, and_true]
          apply instantiateObservation_observe_of_eq
          simp [fARev, fQCons, smv, instantiate, instantiateArgs, instantiate_generator,
            Rigid.includeTerm, Rigid.includeArgs, aRev, qCons]
      simpa [encodeQueue, List.reverse_cons, List.append_assoc] using .head hOne (ih (hd :: acc))

private theorem step_frame3_apply [DecidableEq R] (sys : SearchSystem R Cfg Ans) (allowance : R → Nat)
    (site : SchedSite sys) (rem : R → Nat) (it : WorkItem R Cfg)
    (cur rev : Term TSig [] .queue) (ans : Term TSig [] .ansList)
    (prod : Term (signature TSig (sFrameOf [([], .queue), ([], .queue), ([], .ansList)]).arity) [] .atom)
    (prodG : Term TSig [] .atom)
    (hRule : (schedProgram sys allowance).rule site =
      mkSchedRule [([], .queue), ([], .queue), ([], .ansList)]
        [fARun (fBLit rem) (fILit it),
         fAFrame (smv ⟨0, by simp⟩) (smv ⟨1, by simp⟩) (smv ⟨2, by simp⟩)] [prod])
    (hProdInst :
      let h : Assignment (sFrameOf [([], .queue), ([], .queue), ([], .ansList)]).arity (ground TSig).arity :=
        fun | ⟨0, _⟩ => Rigid.includeTerm (ground TSig).arity cur
            | ⟨1, _⟩ => Rigid.includeTerm (ground TSig).arity rev
            | ⟨2, _⟩ => Rigid.includeTerm (ground TSig).arity ans
      instantiate h prod = Rigid.includeTerm (ground TSig).arity prodG) :
    MultisetStep SchedSrt.atom (schedProgram sys allowance)
      (Multiset.ofList [aRun (bLit rem) (iLit it), aFrame cur rev ans])
      {prodG} := by
  let h : Assignment (sFrameOf [([], .queue), ([], .queue), ([], .ansList)]).arity (ground TSig).arity :=
    fun | ⟨0, _⟩ => Rigid.includeTerm (ground TSig).arity cur
        | ⟨1, _⟩ => Rigid.includeTerm (ground TSig).arity rev
        | ⟨2, _⟩ => Rigid.includeTerm (ground TSig).arity ans
  refine ⟨(schedProgram sys allowance).rule site, ⟨site, rfl⟩,
    [aRun (bLit rem) (iLit it), aFrame cur rev ans], [], [prodG], ?_, by simp, by simp⟩
  rw [hRule]
  refine ⟨h, ?_, rfl, ?_⟩
  · simp only [mkSchedRule, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    constructor
    · apply instantiateObservation_observe_of_eq
      simp [fARun, fBLit, fILit, instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs,
        aRun, bLit, iLit]
    · apply instantiateObservation_observe_of_eq
      simp [fAFrame, smv, instantiate, instantiateArgs, instantiate_generator,
        Rigid.includeTerm, Rigid.includeArgs, aFrame, h]
  · simp only [mkSchedRule, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    apply instantiateObservation_observe_of_eq
    exact hProdInst

private theorem runTurn_to_multisetRun [Fintype R] [DecidableEq R]
    (sys : SearchSystem R Cfg Ans) (allowance : R → Nat)
    (cur rev : Term TSig [] .queue) (ans : Term TSig [] .ansList) :
    ∀ (k : Nat) (rem : R → Nat) (it : WorkItem R Cfg),
      totalBudget rem ≤ k →
      Relation.ReflTransGen (MultisetStep SchedSrt.atom (schedProgram sys allowance))
        (Multiset.ofList [aRun (bLit rem) (iLit it), aFrame cur rev ans])
        (match runTurn sys rem it with
         | .answered a => {aIdle cur rev (ansCons a ans)}
         | .exhausted => {aIdle cur rev ans}
         | .yielded items => {aIdle cur (items.foldl (fun acc x => qCons (quoteItem x) acc) rev) ans}) := by
  classical
  intro k
  induction k with
  | zero =>
      intro rem it hLe
      have hZero : ∀ r : R, rem r = 0 := by
        intro r
        have h1 : rem r ≤ totalBudget rem :=
          Finset.single_le_sum (f := rem) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
        omega
      cases it with
      | node c =>
          cases hAns : sys.isAnswer c with
          | some a =>
              rw [runTurn_answer sys rem hAns]
              exact .single (step_frame3_apply sys allowance (.branchAnswer rem c a hAns)
                rem (.node c) cur rev ans _ _ rfl (by
                  simp [fAIdle, fAnsCons, smv, instantiate, instantiateArgs, instantiate_generator,
                    Rigid.includeTerm, Rigid.includeArgs, aIdle, ansCons]))
          | none =>
              cases hN : sys.nextSteps c with
              | nil =>
                  rw [runTurn_exhausted sys rem hAns hN]
                  exact .single (step_frame3_apply sys allowance (.branchExhausted rem c hAns hN)
                    rem (.node c) cur rev ans _ _ rfl (by
                      simp [fAIdle, smv, instantiate, instantiateArgs, instantiate_generator,
                        Rigid.includeTerm, Rigid.includeArgs, aIdle]))
              | cons t1 rest =>
                  cases rest with
                  | nil =>
                      rcases t1 with ⟨r, c'⟩
                      rw [runTurn_unary_suspend sys rem hAns hN (hZero r)]
                      exact .single (step_frame3_apply sys allowance
                        (.branchSuspendUnary rem c r c' hAns hN (hZero r))
                        rem (.node c) cur rev ans _ _ rfl (by
                          simp [fAIdle, fQCons, fQuoteItem, fTQuote, fARun, fILit, smv, instantiate,
                            instantiateArgs, instantiate_generator, Rigid.includeTerm,
                            Rigid.includeArgs, aIdle, qCons, quoteItem, tQuote, aRun, iLit]))
                  | cons t2 rest2 =>
                      rw [runTurn_fork sys rem hAns hN]
                      exact .single (step_frame3_apply sys allowance
                        (.branchFork rem c t1 t2 rest2 hAns hN)
                        rem (.node c) cur rev ans _ _ rfl (by
                          simp only [fAIdle, instantiate, instantiateArgs, Rigid.includeTerm,
                            Rigid.includeArgs, aIdle]
                          congr 1
                          refine congrArg₂ Args.cons (by simp [smv, instantiate_generator])
                            (congrArg₂ Args.cons ?_ (congrArg₂ Args.cons (by simp [smv, instantiate_generator]) rfl))
                          apply instantiate_fPushQuotedList (F := sFrameOf [([], .queue), ([], .queue), ([], .ansList)])
                          simp [smv, instantiate_generator]))
      | edge r c' =>
          rw [runTurn_edge_suspend sys rem (hZero r)]
          exact .single (step_frame3_apply sys allowance (.edgeSuspend rem r c' (hZero r))
            rem (.edge r c') cur rev ans _ _ rfl (by
              simp [fAIdle, fQCons, fQuoteItem, fTQuote, fARun, fILit, smv, instantiate,
                instantiateArgs, instantiate_generator, Rigid.includeTerm, Rigid.includeArgs,
                aIdle, qCons, quoteItem, tQuote, aRun, iLit]))
  | succ k ih =>
      intro rem it hLe
      cases it with
      | node c =>
          cases hAns : sys.isAnswer c with
          | some a =>
              rw [runTurn_answer sys rem hAns]
              exact .single (step_frame3_apply sys allowance (.branchAnswer rem c a hAns)
                rem (.node c) cur rev ans _ _ rfl (by
                  simp [fAIdle, fAnsCons, smv, instantiate, instantiateArgs, instantiate_generator,
                    Rigid.includeTerm, Rigid.includeArgs, aIdle, ansCons]))
          | none =>
              cases hN : sys.nextSteps c with
              | nil =>
                  rw [runTurn_exhausted sys rem hAns hN]
                  exact .single (step_frame3_apply sys allowance (.branchExhausted rem c hAns hN)
                    rem (.node c) cur rev ans _ _ rfl (by
                      simp [fAIdle, smv, instantiate, instantiateArgs, instantiate_generator,
                        Rigid.includeTerm, Rigid.includeArgs, aIdle]))
              | cons t1 rest =>
                  cases rest with
                  | nil =>
                      rcases t1 with ⟨r, c'⟩
                      by_cases hPos : 0 < rem r
                      · rw [runTurn_unary_step sys rem hAns hN hPos]
                        have hStep : MultisetStep SchedSrt.atom (schedProgram sys allowance)
                            (Multiset.ofList [aRun (bLit rem) (iLit (.node c)), aFrame cur rev ans])
                            (Multiset.ofList [aRun (bLit (decBudget rem r)) (iLit (.node c')), aFrame cur rev ans]) := by
                          refine ⟨ruleBranchStepUnary rem c r c',
                            ⟨.branchStepUnary rem c r c' hAns hN hPos, rfl⟩,
                            [aRun (bLit rem) (iLit (.node c))], [],
                            [aRun (bLit (decBudget rem r)) (iLit (.node c'))],
                            ⟨(fun v => Fin.elim0 v), ?_, rfl, ?_⟩, ?_, ?_⟩
                          · simp only [ruleBranchStepUnary, mkSchedRule, List.map_cons, List.map_nil,
                              List.cons.injEq, and_true]
                            apply instantiateObservation_observe_of_eq
                            simp [fARun, fBLit, fILit, instantiate, instantiateArgs,
                              Rigid.includeTerm, Rigid.includeArgs, aRun, bLit, iLit]
                          · simp only [ruleBranchStepUnary, mkSchedRule, List.map_cons, List.map_nil,
                              List.cons.injEq, and_true]
                            apply instantiateObservation_observe_of_eq
                            simp [fARun, fBLit, fILit, instantiate, instantiateArgs,
                              Rigid.includeTerm, Rigid.includeArgs, aRun, bLit, iLit]
                          · simp
                          · exact multiset_pair_replace _ _ _
                        have hDec := totalBudget_decBudget rem r hPos
                        exact .head hStep (ih (decBudget rem r) (.node c') (by omega))
                      · have hZ : rem r = 0 := by omega
                        rw [runTurn_unary_suspend sys rem hAns hN hZ]
                        exact .single (step_frame3_apply sys allowance
                          (.branchSuspendUnary rem c r c' hAns hN hZ)
                          rem (.node c) cur rev ans _ _ rfl (by
                            simp [fAIdle, fQCons, fQuoteItem, fTQuote, fARun, fILit, smv, instantiate,
                              instantiateArgs, instantiate_generator, Rigid.includeTerm,
                              Rigid.includeArgs, aIdle, qCons, quoteItem, tQuote, aRun, iLit]))
                  | cons t2 rest2 =>
                      rw [runTurn_fork sys rem hAns hN]
                      exact .single (step_frame3_apply sys allowance
                        (.branchFork rem c t1 t2 rest2 hAns hN)
                        rem (.node c) cur rev ans _ _ rfl (by
                          simp only [fAIdle, instantiate, instantiateArgs, Rigid.includeTerm,
                            Rigid.includeArgs, aIdle]
                          congr 1
                          refine congrArg₂ Args.cons (by simp [smv, instantiate_generator])
                            (congrArg₂ Args.cons ?_ (congrArg₂ Args.cons (by simp [smv, instantiate_generator]) rfl))
                          apply instantiate_fPushQuotedList (F := sFrameOf [([], .queue), ([], .queue), ([], .ansList)])
                          simp [smv, instantiate_generator]))
      | edge r c' =>
          by_cases hPos : 0 < rem r
          · rw [runTurn_edge_fire sys rem hPos]
            have hStep : MultisetStep SchedSrt.atom (schedProgram sys allowance)
                (Multiset.ofList [aRun (bLit rem) (iLit (.edge r c')), aFrame cur rev ans])
                (Multiset.ofList [aRun (bLit (decBudget rem r)) (iLit (.node c')), aFrame cur rev ans]) := by
              refine ⟨ruleEdgeFire rem r c', ⟨.edgeFire rem r c' hPos, rfl⟩,
                [aRun (bLit rem) (iLit (.edge r c'))], [],
                [aRun (bLit (decBudget rem r)) (iLit (.node c'))],
                ⟨(fun v => Fin.elim0 v), ?_, rfl, ?_⟩, ?_, ?_⟩
              · simp only [ruleEdgeFire, mkSchedRule, List.map_cons, List.map_nil, List.cons.injEq,
                  and_true]
                apply instantiateObservation_observe_of_eq
                simp [fARun, fBLit, fILit, instantiate, instantiateArgs, Rigid.includeTerm,
                  Rigid.includeArgs, aRun, bLit, iLit]
              · simp only [ruleEdgeFire, mkSchedRule, List.map_cons, List.map_nil, List.cons.injEq,
                  and_true]
                apply instantiateObservation_observe_of_eq
                simp [fARun, fBLit, fILit, instantiate, instantiateArgs, Rigid.includeTerm,
                  Rigid.includeArgs, aRun, bLit, iLit]
              · simp
              · exact multiset_pair_replace _ _ _
            have hDec := totalBudget_decBudget rem r hPos
            exact .head hStep (ih (decBudget rem r) (.node c') (by omega))
          · have hZ : rem r = 0 := by omega
            rw [runTurn_edge_suspend sys rem hZ]
            exact .single (step_frame3_apply sys allowance (.edgeSuspend rem r c' hZ)
              rem (.edge r c') cur rev ans _ _ rfl (by
                simp [fAIdle, fQCons, fQuoteItem, fTQuote, fARun, fILit, smv, instantiate,
                  instantiateArgs, instantiate_generator, Rigid.includeTerm, Rigid.includeArgs,
                  aIdle, qCons, quoteItem, tQuote, aRun, iLit]))

private theorem runRoundAux_to_multisetRun [Fintype R] [DecidableEq R]
    (sys : SearchSystem R Cfg Ans) (allowance : R → Nat)
    (cur revNext : List (WorkItem R Cfg)) (ans : List Ans) :
    Relation.ReflTransGen (MultisetStep SchedSrt.atom (schedProgram sys allowance))
      {aIdle (encodeQueue cur) (encodeQueue revNext) (encodeAnswers ans)}
      {roundStateAtom (runRoundAux sys allowance cur revNext ans)} := by
  induction cur generalizing revNext ans with
  | nil =>
      simp only [runRoundAux, roundStateAtom, encodeQueue]
      cases revNext with
      | nil => exact .refl
      | cons hd tl =>
          have hStart : MultisetStep SchedSrt.atom (schedProgram sys allowance)
              {aIdle qNil (qCons (quoteItem hd) (encodeQueue tl)) (encodeAnswers ans)}
              {aRev (qCons (quoteItem hd) (encodeQueue tl)) qNil (encodeAnswers ans)} := by
            refine ⟨ruleStartNextRound, ⟨.startNextRound, rfl⟩,
              [aIdle qNil (qCons (quoteItem hd) (encodeQueue tl)) (encodeAnswers ans)], [],
              [aRev (qCons (quoteItem hd) (encodeQueue tl)) qNil (encodeAnswers ans)],
              ⟨fun | ⟨0, _⟩ => Rigid.includeTerm (ground TSig).arity (quoteItem hd)
                   | ⟨1, _⟩ => Rigid.includeTerm (ground TSig).arity (encodeQueue tl)
                   | ⟨2, _⟩ => Rigid.includeTerm (ground TSig).arity (encodeAnswers ans),
                ?_, rfl, ?_⟩, by simp, by simp⟩
            · simp only [ruleStartNextRound, mkSchedRule, List.map_cons, List.map_nil,
                List.cons.injEq, and_true]
              apply instantiateObservation_observe_of_eq
              simp [fAIdle, fQNil, fQCons, smv, instantiate, instantiateArgs, instantiate_generator,
                Rigid.includeTerm, Rigid.includeArgs, aIdle, qNil, qCons]
            · simp only [ruleStartNextRound, mkSchedRule, List.map_cons, List.map_nil,
                List.cons.injEq, and_true]
              apply instantiateObservation_observe_of_eq
              simp [fARev, fQNil, fQCons, smv, instantiate, instantiateArgs, instantiate_generator,
                Rigid.includeTerm, Rigid.includeArgs, aRev, qNil, qCons]
          have hRev := step_rev_full sys allowance (hd :: tl) [] (encodeAnswers ans)
          simpa [encodeQueue, List.append_nil] using Relation.ReflTransGen.head hStart hRev
  | cons it rest ih =>
      simp only [runRoundAux, encodeQueue]
      have hPop := step_resumeNext sys allowance it (encodeQueue rest) (encodeQueue revNext) (encodeAnswers ans)
      have hTurn := runTurn_to_multisetRun sys allowance (encodeQueue rest) (encodeQueue revNext)
        (encodeAnswers ans) (totalBudget allowance) allowance it le_rfl
      cases hRes : runTurn sys allowance it with
      | answered a =>
          rw [hRes] at hTurn
          exact (Relation.ReflTransGen.head hPop hTurn).trans (ih revNext (a :: ans))
      | exhausted =>
          rw [hRes] at hTurn
          exact (Relation.ReflTransGen.head hPop hTurn).trans (ih revNext ans)
      | yielded items =>
          rw [hRes] at hTurn
          dsimp only at hTurn
          rw [encodeQueue_foldl Ans] at hTurn
          exact (Relation.ReflTransGen.head hPop hTurn).trans (ih (items.foldl (fun acc x => x :: acc) revNext) ans)

/-- Every `k`-round execution of the constructive round-robin scheduler lifts directly
to a genuine multi-step `RuleSyntax.Transition` execution of `schedProgram sys allowance`. -/
theorem runRounds_to_ruleSyntax [Fintype R] [DecidableEq R]
    (sys : SearchSystem R Cfg Ans) (allowance : R → Nat) (roots : List Cfg) (k : Nat) :
    ∃ w',
      Relation.ReflTransGen
        (RuleSyntax.Transition (contextual TSig) Nat (declarations TSig) (schedProgram sys allowance))
        (initialSchedState roots) w' ∧
      CarriesBag w' {roundStateAtom (runRounds sys allowance k (RoundState.init roots))} := by
  have hM : ∀ n (st : RoundState R Cfg Ans),
      Relation.ReflTransGen (MultisetStep SchedSrt.atom (schedProgram sys allowance))
        {roundStateAtom st} {roundStateAtom (runRounds sys allowance n st)} := by
    intro n
    induction n with
    | zero => intro _; exact .refl
    | succ n ih =>
        intro st
        exact (runRoundAux_to_multisetRun sys allowance st.queue [] st.answers).trans
          (ih (runRound sys allowance st))
  have hInit : CarriesBag (initialSchedState (R := R) (Ans := Ans) roots)
      {roundStateAtom (RoundState.init (R := R) (Ans := Ans) roots)} := by
    simpa [initialSchedState] using
      carriesBag_initialState (aDone (R := R) (Cfg := Cfg) (Ans := Ans) ansNil)
        [roundStateAtom (RoundState.init (R := R) (Ans := Ans) roots)]
  exact bisim_runs_forward (schedProgram_wellFormed sys allowance) hInit (hM k (RoundState.init roots))

/-! ### Soundness & Trace Preservation (`resumable_turn_sound`) -/

def ItemSound (sys : SearchSystem R Cfg Ans) (roots : List Cfg) : WorkItem R Cfg → Prop
  | .node c => ∃ c0 ∈ roots, Reaches sys c0 c
  | .edge _ c' => ∃ c0 ∈ roots, Reaches sys c0 c'

def ContSound (sys : SearchSystem R Cfg Ans) (roots : List Cfg) (k : Term TSig [.budget] .atom) : Prop :=
  ∃ it : WorkItem R Cfg, k = aRun (.var .zero) (iLit it) ∧ ItemSound sys roots it

inductive QueueSound (sys : SearchSystem R Cfg Ans) (roots : List Cfg) :
    Term TSig [] .queue → Prop where
  | nil : QueueSound sys roots qNil
  | cons {k : Term TSig [.budget] .atom} {tl : Term TSig [] .queue}
      (hk : ContSound sys roots k) (htl : QueueSound sys roots tl) :
      QueueSound sys roots (qCons (tQuote k) tl)

inductive AnsListSound (sys : SearchSystem R Cfg Ans) (roots : List Cfg) :
    Term TSig [] .ansList → Prop where
  | nil : AnsListSound sys roots ansNil
  | cons {a : Ans} {tl : Term TSig [] .ansList}
      (ha : ∃ c0 ∈ roots, ReachesAnswer sys c0 a) (htl : AnsListSound sys roots tl) :
      AnsListSound sys roots (ansCons a tl)

/-- Whether answer `a` occurs in an encoded answer list term. -/
inductive AnswerInTerm (a : Ans) : Term TSig [] .ansList → Prop where
  | head {tl : Term TSig [] .ansList} : AnswerInTerm a (ansCons a tl)
  | tail {a' : Ans} {tl : Term TSig [] .ansList} : AnswerInTerm a tl → AnswerInTerm a (ansCons a' tl)

/-- Whether an answer `a` is carried anywhere in a scheduler ground atom. -/
def AtomCarriesAnswer (a : Ans) : Term TSig [] .atom → Prop
  | .op .aIdle (.cons _ (.cons _ (.cons ans .nil))) => AnswerInTerm a ans
  | .op .aFrame (.cons _ (.cons _ (.cons ans .nil))) => AnswerInTerm a ans
  | .op .aRev (.cons _ (.cons _ (.cons ans .nil))) => AnswerInTerm a ans
  | .op .aDone (.cons ans .nil) => AnswerInTerm a ans
  | _ => False

theorem ansListSound_answerInTerm {sys : SearchSystem R Cfg Ans} {roots : List Cfg}
    {ans : Term TSig [] .ansList} (hS : AnsListSound sys roots ans)
    {a : Ans} (hIn : AnswerInTerm a ans) :
    ∃ c0 ∈ roots, ReachesAnswer sys c0 a := by
  induction hIn with
  | head =>
      cases hS with
      | cons ha _ => exact ha
  | tail _ ih =>
      cases hS with
      | cons _ htl => exact ih htl

def AtomSound (sys : SearchSystem R Cfg Ans) (roots : List Cfg) : Term TSig [] .atom → Prop
  | .op .aRun (.cons _ (.cons (.op (.iLit it) .nil) .nil)) => ItemSound sys roots it
  | .op .aIdle (.cons cur (.cons rev (.cons ans .nil))) =>
      QueueSound sys roots cur ∧ QueueSound sys roots rev ∧ AnsListSound sys roots ans
  | .op .aFrame (.cons cur (.cons rev (.cons ans .nil))) =>
      QueueSound sys roots cur ∧ QueueSound sys roots rev ∧ AnsListSound sys roots ans
  | .op .aRev (.cons rev (.cons acc (.cons ans .nil))) =>
      QueueSound sys roots rev ∧ QueueSound sys roots acc ∧ AnsListSound sys roots ans
  | .op .aDone (.cons ans .nil) => AnsListSound sys roots ans
  | _ => False

def BagSound (sys : SearchSystem R Cfg Ans) (roots : List Cfg) (M : Multiset (Term TSig [] .atom)) : Prop :=
  ∀ a ∈ M, AtomSound sys roots a

private theorem queueSound_encodeQueue {sys : SearchSystem R Cfg Ans} {roots : List Cfg}
    (items : List (WorkItem R Cfg)) (hAll : ∀ it ∈ items, ItemSound sys roots it) :
    QueueSound sys roots (encodeQueue items) := by
  induction items with
  | nil => exact .nil
  | cons it rest ih =>
      exact .cons ⟨it, rfl, hAll it List.mem_cons_self⟩
        (ih (fun x hx => hAll x (List.mem_cons_of_mem _ hx)))

private theorem queueSound_foldl {sys : SearchSystem R Cfg Ans} {roots : List Cfg}
    (items : List (WorkItem R Cfg)) (rev : Term TSig [] .queue)
    (hItems : ∀ it ∈ items, ItemSound sys roots it) (hRev : QueueSound sys roots rev) :
    QueueSound sys roots (items.foldl (fun acc it => qCons (quoteItem it) acc) rev) := by
  induction items generalizing rev with
  | nil => exact hRev
  | cons it rest ih =>
      simp only [List.foldl_cons]
      exact ih (qCons (quoteItem it) rev)
        (fun x hx => hItems x (List.mem_cons_of_mem _ hx))
        (.cons ⟨it, rfl, hItems it List.mem_cons_self⟩ hRev)

private theorem schedStep_preserves_bagSound [DecidableEq R]
    (sys : SearchSystem R Cfg Ans) (allowance : R → Nat) (roots : List Cfg)
    {M M' : Multiset (Term TSig [] .atom)}
    (hSound : BagSound sys roots M)
    (hStep : MultisetStep SchedSrt.atom (schedProgram sys allowance) M M') :
    BagSound sys roots M' := by
  classical
  obtain ⟨r, ⟨site, rfl⟩, taken, read, made, ⟨h, hTake, hRead, hProd⟩, hLe, rfl⟩ := hStep
  intro x hx
  rcases Multiset.mem_add.mp hx with hOld | hNew
  · exact hSound x (Multiset.mem_of_le (Multiset.sub_le_self _ _) hOld)
  · have hTakenMem : ∀ t ∈ taken, AtomSound sys roots t := fun t ht =>
      hSound t (Multiset.mem_of_le hLe (Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr ht))))
    cases site with
    | resumeNext =>
        cases taken with
        | nil => simp [schedProgram, ruleResumeNext] at hTake
        | cons t0 ts =>
            cases ts with
            | cons _ _ => simp [schedProgram, ruleResumeNext] at hTake
            | nil =>
                cases made with
                | nil => simp [schedProgram, ruleResumeNext] at hProd
                | cons m1 ms =>
                    cases ms with
                    | nil => simp [schedProgram, ruleResumeNext] at hProd
                    | cons m2 ms2 =>
                        cases ms2 with
                        | cons _ _ => simp [schedProgram, ruleResumeNext] at hProd
                        | nil =>
                            simp only [schedProgram, ruleResumeNext, List.map_cons, List.map_nil,
                              List.cons.injEq, and_true] at hTake hProd
                            dsimp only [schedProgram, ruleResumeNext] at h
                            let k : Term TSig [.budget] .atom := unincludeTerm (h ResumeVar.k)
                            let cur : Term TSig [] .queue := unincludeTerm (h ResumeVar.cur)
                            let rev : Term TSig [] .queue := unincludeTerm (h ResumeVar.rev)
                            let ans : Term TSig [] .ansList := unincludeTerm (h ResumeVar.ans)
                            have ht0 : t0 = aIdle (qCons (tQuote k) cur) rev ans :=
                              ground_eq_of_observe_eq hTake (by
                                simp only [fAIdle, fQCons, fTQuote, aIdle, qCons, tQuote,
                                  instantiate, instantiateArgs, Rigid.includeTerm, Rigid.includeArgs]
                                rw [instantiate_generator h ResumeVar.k, instantiate_generator h ResumeVar.cur,
                                  instantiate_generator h ResumeVar.rev, instantiate_generator h ResumeVar.ans]
                                simp only [k, cur, rev, ans, includeTerm_empty_unincludeTerm])
                            have hm1 : m1 = instBudget k (bLit allowance) := by
                              have hEqH : h = fun
                                | .k => Rigid.includeTerm (ground TSig).arity k
                                | .cur => Rigid.includeTerm (ground TSig).arity cur
                                | .rev => Rigid.includeTerm (ground TSig).arity rev
                                | .ans => Rigid.includeTerm (ground TSig).arity ans := by
                                funext i; cases i <;> exact (includeTerm_unincludeTerm _).symm
                              rw [hEqH] at hProd
                              exact ground_eq_of_observe_eq hProd.1 (instantiate_appBudgetCont k cur rev ans allowance)
                            have hm2 : m2 = aFrame cur rev ans :=
                              ground_eq_of_observe_eq hProd.2 (by
                                simp only [fAFrame, aFrame, instantiate, instantiateArgs,
                                  Rigid.includeTerm, Rigid.includeArgs]
                                rw [instantiate_generator h ResumeVar.cur, instantiate_generator h ResumeVar.rev,
                                  instantiate_generator h ResumeVar.ans]
                                simp only [cur, rev, ans, includeTerm_empty_unincludeTerm])
                            have hS0 := hTakenMem t0 List.mem_cons_self
                            rw [ht0] at hS0
                            obtain ⟨hQCur, hRev, hAns⟩ := hS0
                            cases hQCur with
                            | cons hk hCur =>
                                obtain ⟨it, hkEq, hIt⟩ := hk
                                simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hNew
                                rcases hNew with rfl | rfl
                                · rw [hm1, hkEq]; exact hIt
                                · rw [hm2]; exact ⟨hCur, hRev, hAns⟩
    | startNextRound =>
        cases taken with
        | nil => simp [schedProgram, ruleStartNextRound, mkSchedRule] at hTake
        | cons t0 ts =>
            cases ts with
            | cons _ _ => simp [schedProgram, ruleStartNextRound, mkSchedRule] at hTake
            | nil =>
                cases made with
                | nil => simp [schedProgram, ruleStartNextRound, mkSchedRule] at hProd
                | cons m0 ms =>
                    cases ms with
                    | cons _ _ => simp [schedProgram, ruleStartNextRound, mkSchedRule] at hProd
                    | nil =>
                        simp only [schedProgram, ruleStartNextRound, mkSchedRule, List.map_cons,
                          List.map_nil, List.cons.injEq, and_true] at hTake hProd
                        dsimp only [schedProgram, ruleStartNextRound, mkSchedRule] at h
                        let hd : Term TSig [] .cont := unincludeTerm (S := TSig) (Γ := []) (sort := SchedSrt.cont) (h 0)
                        let tl : Term TSig [] .queue := unincludeTerm (S := TSig) (Γ := []) (sort := SchedSrt.queue) (h 1)
                        let ans : Term TSig [] .ansList := unincludeTerm (S := TSig) (Γ := []) (sort := SchedSrt.ansList) (h 2)
                        have h0 : Rigid.includeTerm Empty.elim hd = h 0 := includeTerm_unincludeTerm (h 0)
                        have h1 : Rigid.includeTerm Empty.elim tl = h 1 := includeTerm_unincludeTerm (h 1)
                        have h2 : Rigid.includeTerm Empty.elim ans = h 2 := includeTerm_unincludeTerm (h 2)
                        have ht0 : t0 = aIdle qNil (qCons hd tl) ans :=
                          ground_eq_of_observe_eq hTake (by
                            simp only [fAIdle, fQNil, fQCons, smv, instantiate, instantiateArgs,
                              instantiate_generator, Rigid.includeTerm, Rigid.includeArgs, aIdle, qNil, qCons,
                              h0, h1, h2]; rfl)
                        have hm0 : m0 = aRev (qCons hd tl) qNil ans :=
                          ground_eq_of_observe_eq hProd (by
                            simp only [fARev, fQNil, fQCons, smv, instantiate, instantiateArgs,
                              instantiate_generator, Rigid.includeTerm, Rigid.includeArgs, aRev, qNil, qCons,
                              h0, h1, h2]; rfl)
                        have hS0 := hTakenMem t0 List.mem_cons_self
                        rw [ht0] at hS0
                        simp only [Multiset.mem_coe, List.mem_singleton] at hNew
                        rw [hNew, hm0]
                        exact ⟨hS0.2.1, .nil, hS0.2.2⟩
    | revStep =>
        cases taken with
        | nil => simp [schedProgram, ruleRevStep, mkSchedRule] at hTake
        | cons t0 ts =>
            cases ts with
            | cons _ _ => simp [schedProgram, ruleRevStep, mkSchedRule] at hTake
            | nil =>
                cases made with
                | nil => simp [schedProgram, ruleRevStep, mkSchedRule] at hProd
                | cons m0 ms =>
                    cases ms with
                    | cons _ _ => simp [schedProgram, ruleRevStep, mkSchedRule] at hProd
                    | nil =>
                        simp only [schedProgram, ruleRevStep, mkSchedRule, List.map_cons,
                          List.map_nil, List.cons.injEq, and_true] at hTake hProd
                        dsimp only [schedProgram, ruleRevStep, mkSchedRule] at h
                        let hd : Term TSig [] .cont := unincludeTerm (S := TSig) (Γ := []) (sort := SchedSrt.cont) (h 0)
                        let tl : Term TSig [] .queue := unincludeTerm (S := TSig) (Γ := []) (sort := SchedSrt.queue) (h 1)
                        let acc : Term TSig [] .queue := unincludeTerm (S := TSig) (Γ := []) (sort := SchedSrt.queue) (h 2)
                        let ans : Term TSig [] .ansList := unincludeTerm (S := TSig) (Γ := []) (sort := SchedSrt.ansList) (h 3)
                        have h0 : Rigid.includeTerm Empty.elim hd = h 0 := includeTerm_unincludeTerm (h 0)
                        have h1 : Rigid.includeTerm Empty.elim tl = h 1 := includeTerm_unincludeTerm (h 1)
                        have h2 : Rigid.includeTerm Empty.elim acc = h 2 := includeTerm_unincludeTerm (h 2)
                        have h3 : Rigid.includeTerm Empty.elim ans = h 3 := includeTerm_unincludeTerm (h 3)
                        have ht0 : t0 = aRev (qCons hd tl) acc ans :=
                          ground_eq_of_observe_eq hTake (by
                            simp only [fARev, fQCons, smv, instantiate, instantiateArgs,
                              instantiate_generator, Rigid.includeTerm, Rigid.includeArgs, aRev, qCons,
                              h0, h1, h2, h3]; rfl)
                        have hm0 : m0 = aRev tl (qCons hd acc) ans :=
                          ground_eq_of_observe_eq hProd (by
                            simp only [fARev, fQCons, smv, instantiate, instantiateArgs,
                              instantiate_generator, Rigid.includeTerm, Rigid.includeArgs, aRev, qCons,
                              h0, h1, h2, h3]; rfl)
                        have hS0 := hTakenMem t0 List.mem_cons_self
                        rw [ht0] at hS0
                        obtain ⟨hQ, hAcc, hAns⟩ := hS0
                        generalize hhd : hd = hd' at hQ hm0
                        cases hQ with
                        | cons hk htl =>
                            simp only [Multiset.mem_coe, List.mem_singleton] at hNew
                            rw [hNew, hm0]
                            exact ⟨htl, .cons hk hAcc, hAns⟩
    | revDone =>
        cases taken with
        | nil => simp [schedProgram, ruleRevDone, mkSchedRule] at hTake
        | cons t0 ts =>
            cases ts with
            | cons _ _ => simp [schedProgram, ruleRevDone, mkSchedRule] at hTake
            | nil =>
                cases made with
                | nil => simp [schedProgram, ruleRevDone, mkSchedRule] at hProd
                | cons m0 ms =>
                    cases ms with
                    | cons _ _ => simp [schedProgram, ruleRevDone, mkSchedRule] at hProd
                    | nil =>
                        simp only [schedProgram, ruleRevDone, mkSchedRule, List.map_cons,
                          List.map_nil, List.cons.injEq, and_true] at hTake hProd
                        dsimp only [schedProgram, ruleRevDone, mkSchedRule] at h
                        let acc : Term TSig [] .queue := unincludeTerm (S := TSig) (Γ := []) (sort := SchedSrt.queue) (h 0)
                        let ans : Term TSig [] .ansList := unincludeTerm (S := TSig) (Γ := []) (sort := SchedSrt.ansList) (h 1)
                        have h0 : Rigid.includeTerm Empty.elim acc = h 0 := includeTerm_unincludeTerm (h 0)
                        have h1 : Rigid.includeTerm Empty.elim ans = h 1 := includeTerm_unincludeTerm (h 1)
                        have ht0 : t0 = aRev qNil acc ans :=
                          ground_eq_of_observe_eq hTake (by
                            simp only [fARev, fQNil, smv, instantiate, instantiateArgs,
                              instantiate_generator, Rigid.includeTerm, Rigid.includeArgs, aRev, qNil,
                              h0, h1]; rfl)
                        have hm0 : m0 = aIdle acc qNil ans :=
                          ground_eq_of_observe_eq hProd (by
                            simp only [fAIdle, fQNil, smv, instantiate, instantiateArgs,
                              instantiate_generator, Rigid.includeTerm, Rigid.includeArgs, aIdle, qNil,
                              h0, h1]; rfl)
                        have hS0 := hTakenMem t0 List.mem_cons_self
                        rw [ht0] at hS0
                        simp only [Multiset.mem_coe, List.mem_singleton] at hNew
                        rw [hNew, hm0]
                        exact ⟨hS0.2.1, .nil, hS0.2.2⟩
    | finish =>
        cases taken with
        | nil => simp [schedProgram, ruleFinish, mkSchedRule] at hTake
        | cons t0 ts =>
            cases ts with
            | cons _ _ => simp [schedProgram, ruleFinish, mkSchedRule] at hTake
            | nil =>
                cases made with
                | nil => simp [schedProgram, ruleFinish, mkSchedRule] at hProd
                | cons m0 ms =>
                    cases ms with
                    | cons _ _ => simp [schedProgram, ruleFinish, mkSchedRule] at hProd
                    | nil =>
                        simp only [schedProgram, ruleFinish, mkSchedRule, List.map_cons,
                          List.map_nil, List.cons.injEq, and_true] at hTake hProd
                        dsimp only [schedProgram, ruleFinish, mkSchedRule] at h
                        let ans : Term TSig [] .ansList := unincludeTerm (S := TSig) (Γ := []) (sort := SchedSrt.ansList) (h 0)
                        have h0 : Rigid.includeTerm Empty.elim ans = h 0 := includeTerm_unincludeTerm (h 0)
                        have ht0 : t0 = aIdle qNil qNil ans :=
                          ground_eq_of_observe_eq hTake (by
                            simp only [fAIdle, fQNil, smv, instantiate, instantiateArgs,
                              instantiate_generator, Rigid.includeTerm, Rigid.includeArgs, aIdle, qNil, h0]; rfl)
                        have hm0 : m0 = aDone ans :=
                          ground_eq_of_observe_eq hProd (by
                            simp only [fADone, smv, instantiate, instantiateArgs,
                              instantiate_generator, Rigid.includeTerm, Rigid.includeArgs, aDone, h0]; rfl)
                        have hS0 := hTakenMem t0 List.mem_cons_self
                        rw [ht0] at hS0
                        simp only [Multiset.mem_coe, List.mem_singleton] at hNew
                        rw [hNew, hm0]
                        exact hS0.2.2
    | branchAnswer rem c a hAns =>
        cases taken with
        | nil => simp [schedProgram, ruleBranchAnswer, mkSchedRule] at hTake
        | cons t1 ts =>
            cases ts with
            | nil => simp [schedProgram, ruleBranchAnswer, mkSchedRule] at hTake
            | cons t2 ts2 =>
                cases ts2 with
                | cons _ _ => simp [schedProgram, ruleBranchAnswer, mkSchedRule] at hTake
                | nil =>
                    cases made with
                    | nil => simp [schedProgram, ruleBranchAnswer, mkSchedRule] at hProd
                    | cons m0 ms =>
                        cases ms with
                        | cons _ _ => simp [schedProgram, ruleBranchAnswer, mkSchedRule] at hProd
                        | nil =>
                            simp only [schedProgram, ruleBranchAnswer, mkSchedRule, List.map_cons,
                              List.map_nil, List.cons.injEq, and_true] at hTake hProd
                            dsimp only [schedProgram, ruleBranchAnswer, mkSchedRule] at h
                            let cur : Term TSig [] .queue := unincludeTerm (S := TSig) (Γ := []) (sort := SchedSrt.queue) (h 0)
                            let rev : Term TSig [] .queue := unincludeTerm (S := TSig) (Γ := []) (sort := SchedSrt.queue) (h 1)
                            let ans : Term TSig [] .ansList := unincludeTerm (S := TSig) (Γ := []) (sort := SchedSrt.ansList) (h 2)
                            have h0 : Rigid.includeTerm Empty.elim cur = h 0 := includeTerm_unincludeTerm (h 0)
                            have h1 : Rigid.includeTerm Empty.elim rev = h 1 := includeTerm_unincludeTerm (h 1)
                            have h2 : Rigid.includeTerm Empty.elim ans = h 2 := includeTerm_unincludeTerm (h 2)
                            have ht1 : t1 = aRun (bLit rem) (iLit (.node c)) :=
                              ground_eq_of_observe_eq hTake.1 (by
                                simp only [fARun, fBLit, fILit, instantiate, instantiateArgs,
                                  Rigid.includeTerm, Rigid.includeArgs, aRun, bLit, iLit])
                            have ht2 : t2 = aFrame cur rev ans :=
                              ground_eq_of_observe_eq hTake.2 (by
                                simp only [fAFrame, smv, instantiate, instantiateArgs, instantiate_generator,
                                  Rigid.includeTerm, Rigid.includeArgs, aFrame, h0, h1, h2]; rfl)
                            have hm0 : m0 = aIdle cur rev (ansCons a ans) :=
                              ground_eq_of_observe_eq hProd (by
                                simp only [fAIdle, fAnsCons, smv, instantiate, instantiateArgs,
                                  instantiate_generator, Rigid.includeTerm, Rigid.includeArgs, aIdle, ansCons,
                                  h0, h1, h2]; rfl)
                            have hS1 := hTakenMem t1 List.mem_cons_self
                            have hS2 := hTakenMem t2 (List.mem_cons_of_mem _ List.mem_cons_self)
                            rw [ht1] at hS1; rw [ht2] at hS2
                            obtain ⟨c0, hc0, N, hRN⟩ := hS1
                            simp only [Multiset.mem_coe, List.mem_singleton] at hNew
                            rw [hNew, hm0]
                            exact ⟨hS2.1, hS2.2.1, .cons ⟨c0, hc0, N, c, hRN, hAns⟩ hS2.2.2⟩
    | branchExhausted rem c _ _ =>
        cases taken with
        | nil => simp [schedProgram, ruleBranchExhausted, mkSchedRule] at hTake
        | cons t1 ts =>
            cases ts with
            | nil => simp [schedProgram, ruleBranchExhausted, mkSchedRule] at hTake
            | cons t2 ts2 =>
                cases ts2 with
                | cons _ _ => simp [schedProgram, ruleBranchExhausted, mkSchedRule] at hTake
                | nil =>
                    cases made with
                    | nil => simp [schedProgram, ruleBranchExhausted, mkSchedRule] at hProd
                    | cons m0 ms =>
                        cases ms with
                        | cons _ _ => simp [schedProgram, ruleBranchExhausted, mkSchedRule] at hProd
                        | nil =>
                            simp only [schedProgram, ruleBranchExhausted, mkSchedRule, List.map_cons,
                              List.map_nil, List.cons.injEq, and_true] at hTake hProd
                            dsimp only [schedProgram, ruleBranchExhausted, mkSchedRule] at h
                            let cur : Term TSig [] .queue := unincludeTerm (S := TSig) (Γ := []) (sort := SchedSrt.queue) (h 0)
                            let rev : Term TSig [] .queue := unincludeTerm (S := TSig) (Γ := []) (sort := SchedSrt.queue) (h 1)
                            let ans : Term TSig [] .ansList := unincludeTerm (S := TSig) (Γ := []) (sort := SchedSrt.ansList) (h 2)
                            have h0 : Rigid.includeTerm Empty.elim cur = h 0 := includeTerm_unincludeTerm (h 0)
                            have h1 : Rigid.includeTerm Empty.elim rev = h 1 := includeTerm_unincludeTerm (h 1)
                            have h2 : Rigid.includeTerm Empty.elim ans = h 2 := includeTerm_unincludeTerm (h 2)
                            have ht2 : t2 = aFrame cur rev ans :=
                              ground_eq_of_observe_eq hTake.2 (by
                                simp only [fAFrame, smv, instantiate, instantiateArgs, instantiate_generator,
                                  Rigid.includeTerm, Rigid.includeArgs, aFrame, h0, h1, h2]; rfl)
                            have hm0 : m0 = aIdle cur rev ans :=
                              ground_eq_of_observe_eq hProd (by
                                simp only [fAIdle, smv, instantiate, instantiateArgs, instantiate_generator,
                                  Rigid.includeTerm, Rigid.includeArgs, aIdle, h0, h1, h2]; rfl)
                            have hS2 := hTakenMem t2 (List.mem_cons_of_mem _ List.mem_cons_self)
                            rw [ht2] at hS2
                            simp only [Multiset.mem_coe, List.mem_singleton] at hNew
                            rw [hNew, hm0]
                            exact hS2
    | branchStepUnary rem c r0 c' _ hN _ =>
        cases taken with
        | nil => simp [schedProgram, ruleBranchStepUnary, mkSchedRule] at hTake
        | cons t0 ts =>
            cases ts with
            | cons _ _ => simp [schedProgram, ruleBranchStepUnary, mkSchedRule] at hTake
            | nil =>
                cases made with
                | nil => simp [schedProgram, ruleBranchStepUnary, mkSchedRule] at hProd
                | cons m0 ms =>
                    cases ms with
                    | cons _ _ => simp [schedProgram, ruleBranchStepUnary, mkSchedRule] at hProd
                    | nil =>
                        simp only [schedProgram, ruleBranchStepUnary, mkSchedRule, List.map_cons,
                          List.map_nil, List.cons.injEq, and_true] at hTake hProd
                        have ht0 : t0 = aRun (bLit rem) (iLit (.node c)) :=
                          ground_eq_of_observe_eq hTake (by
                            simp only [fARun, fBLit, fILit, instantiate, instantiateArgs,
                              Rigid.includeTerm, Rigid.includeArgs, aRun, bLit, iLit])
                        have hm0 : m0 = aRun (bLit (decBudget rem r0)) (iLit (.node c')) :=
                          ground_eq_of_observe_eq hProd (by
                            simp only [fARun, fBLit, fILit, instantiate, instantiateArgs,
                              Rigid.includeTerm, Rigid.includeArgs, aRun, bLit, iLit])
                        have hS0 := hTakenMem t0 List.mem_cons_self
                        rw [ht0] at hS0
                        obtain ⟨c0, hc0, hRc⟩ := hS0
                        simp only [Multiset.mem_coe, List.mem_singleton] at hNew
                        rw [hNew, hm0]
                        exact ⟨c0, hc0, hRc.tail (by rw [hN]; exact List.mem_cons_self)⟩
    | branchSuspendUnary rem c _ _ _ _ _ =>
        cases taken with
        | nil => simp [schedProgram, ruleBranchSuspendUnary, mkSchedRule] at hTake
        | cons t1 ts =>
            cases ts with
            | nil => simp [schedProgram, ruleBranchSuspendUnary, mkSchedRule] at hTake
            | cons t2 ts2 =>
                cases ts2 with
                | cons _ _ => simp [schedProgram, ruleBranchSuspendUnary, mkSchedRule] at hTake
                | nil =>
                    cases made with
                    | nil => simp [schedProgram, ruleBranchSuspendUnary, mkSchedRule] at hProd
                    | cons m0 ms =>
                        cases ms with
                        | cons _ _ => simp [schedProgram, ruleBranchSuspendUnary, mkSchedRule] at hProd
                        | nil =>
                            simp only [schedProgram, ruleBranchSuspendUnary, mkSchedRule, List.map_cons,
                              List.map_nil, List.cons.injEq, and_true] at hTake hProd
                            dsimp only [schedProgram, ruleBranchSuspendUnary, mkSchedRule] at h
                            let cur : Term TSig [] .queue := unincludeTerm (S := TSig) (Γ := []) (sort := SchedSrt.queue) (h 0)
                            let rev : Term TSig [] .queue := unincludeTerm (S := TSig) (Γ := []) (sort := SchedSrt.queue) (h 1)
                            let ans : Term TSig [] .ansList := unincludeTerm (S := TSig) (Γ := []) (sort := SchedSrt.ansList) (h 2)
                            have h0 : Rigid.includeTerm Empty.elim cur = h 0 := includeTerm_unincludeTerm (h 0)
                            have h1 : Rigid.includeTerm Empty.elim rev = h 1 := includeTerm_unincludeTerm (h 1)
                            have h2 : Rigid.includeTerm Empty.elim ans = h 2 := includeTerm_unincludeTerm (h 2)
                            have ht1 : t1 = aRun (bLit rem) (iLit (.node c)) :=
                              ground_eq_of_observe_eq hTake.1 (by
                                simp only [fARun, fBLit, fILit, instantiate, instantiateArgs,
                                  Rigid.includeTerm, Rigid.includeArgs, aRun, bLit, iLit])
                            have ht2 : t2 = aFrame cur rev ans :=
                              ground_eq_of_observe_eq hTake.2 (by
                                simp only [fAFrame, smv, instantiate, instantiateArgs, instantiate_generator,
                                  Rigid.includeTerm, Rigid.includeArgs, aFrame, h0, h1, h2]; rfl)
                            have hm0 : m0 = aIdle cur (qCons (quoteItem (.node c)) rev) ans :=
                              ground_eq_of_observe_eq hProd (by
                                simp only [fAIdle, fQCons, fQuoteItem, fTQuote, fARun, fILit, smv,
                                  instantiate, instantiateArgs, instantiate_generator,
                                  Rigid.includeTerm, Rigid.includeArgs, aIdle, qCons, quoteItem,
                                  tQuote, aRun, iLit, h0, h1, h2]; rfl)
                            have hS1 := hTakenMem t1 List.mem_cons_self
                            have hS2 := hTakenMem t2 (List.mem_cons_of_mem _ List.mem_cons_self)
                            rw [ht1] at hS1; rw [ht2] at hS2
                            simp only [Multiset.mem_coe, List.mem_singleton] at hNew
                            rw [hNew, hm0]
                            exact ⟨hS2.1, .cons ⟨.node c, rfl, hS1⟩ hS2.2.1, hS2.2.2⟩
    | branchFork rem c t1 t2 rest _ hN =>
        cases taken with
        | nil => simp [schedProgram, ruleBranchFork, mkSchedRule] at hTake
        | cons tk1 ts =>
            cases ts with
            | nil => simp [schedProgram, ruleBranchFork, mkSchedRule] at hTake
            | cons tk2 ts2 =>
                cases ts2 with
                | cons _ _ => simp [schedProgram, ruleBranchFork, mkSchedRule] at hTake
                | nil =>
                    cases made with
                    | nil => simp [schedProgram, ruleBranchFork, mkSchedRule] at hProd
                    | cons m0 ms =>
                        cases ms with
                        | cons _ _ => simp [schedProgram, ruleBranchFork, mkSchedRule] at hProd
                        | nil =>
                            simp only [schedProgram, ruleBranchFork, mkSchedRule, List.map_cons,
                              List.map_nil, List.cons.injEq, and_true] at hTake hProd
                            dsimp only [schedProgram, ruleBranchFork, mkSchedRule] at h
                            let cur : Term TSig [] .queue := unincludeTerm (S := TSig) (Γ := []) (sort := SchedSrt.queue) (h 0)
                            let rev : Term TSig [] .queue := unincludeTerm (S := TSig) (Γ := []) (sort := SchedSrt.queue) (h 1)
                            let ans : Term TSig [] .ansList := unincludeTerm (S := TSig) (Γ := []) (sort := SchedSrt.ansList) (h 2)
                            have h0 : Rigid.includeTerm Empty.elim cur = h 0 := includeTerm_unincludeTerm (h 0)
                            have h1 : Rigid.includeTerm Empty.elim rev = h 1 := includeTerm_unincludeTerm (h 1)
                            have h2 : Rigid.includeTerm Empty.elim ans = h 2 := includeTerm_unincludeTerm (h 2)
                            have ht1 : tk1 = aRun (bLit rem) (iLit (.node c)) :=
                              ground_eq_of_observe_eq hTake.1 (by
                                simp only [fARun, fBLit, fILit, instantiate, instantiateArgs,
                                  Rigid.includeTerm, Rigid.includeArgs, aRun, bLit, iLit])
                            have ht2 : tk2 = aFrame cur rev ans :=
                              ground_eq_of_observe_eq hTake.2 (by
                                simp only [fAFrame, smv, instantiate, instantiateArgs, instantiate_generator,
                                  Rigid.includeTerm, Rigid.includeArgs, aFrame, h0, h1, h2]; rfl)
                            have hm0 : m0 = aIdle cur
                                (((t1 :: t2 :: rest).map fun p => .edge p.1 p.2).foldl
                                  (fun acc it => qCons (quoteItem it) acc) rev) ans :=
                              ground_eq_of_observe_eq hProd (by
                                simp only [fAIdle, instantiate, instantiateArgs, Rigid.includeTerm,
                                  Rigid.includeArgs, aIdle]
                                congr 1
                                refine congrArg₂ Args.cons
                                    (by simp only [smv, instantiate_generator, h0]; rfl)
                                  (congrArg₂ Args.cons ?_
                                    (congrArg₂ Args.cons
                                      (by simp only [smv, instantiate_generator, h2]; rfl) rfl))
                                apply instantiate_fPushQuotedList (F := sFrameOf [([], .queue), ([], .queue), ([], .ansList)])
                                simp only [smv, instantiate_generator, h1]; rfl)
                            have hS1 := hTakenMem tk1 List.mem_cons_self
                            have hS2 := hTakenMem tk2 (List.mem_cons_of_mem _ List.mem_cons_self)
                            rw [ht1] at hS1; rw [ht2] at hS2
                            obtain ⟨c0, hc0, hRc⟩ := hS1
                            simp only [Multiset.mem_coe, List.mem_singleton] at hNew
                            rw [hNew, hm0]
                            refine ⟨hS2.1, queueSound_foldl _ rev ?_ hS2.2.1, hS2.2.2⟩
                            intro it hit
                            obtain ⟨⟨r1, c1⟩, hMem, rfl⟩ := List.mem_map.mp hit
                            exact ⟨c0, hc0, hRc.tail (hN.symm ▸ hMem)⟩
    | edgeFire rem r0 c' _ =>
        cases taken with
        | nil => simp [schedProgram, ruleEdgeFire, mkSchedRule] at hTake
        | cons t0 ts =>
            cases ts with
            | cons _ _ => simp [schedProgram, ruleEdgeFire, mkSchedRule] at hTake
            | nil =>
                cases made with
                | nil => simp [schedProgram, ruleEdgeFire, mkSchedRule] at hProd
                | cons m0 ms =>
                    cases ms with
                    | cons _ _ => simp [schedProgram, ruleEdgeFire, mkSchedRule] at hProd
                    | nil =>
                        simp only [schedProgram, ruleEdgeFire, mkSchedRule, List.map_cons,
                          List.map_nil, List.cons.injEq, and_true] at hTake hProd
                        have ht0 : t0 = aRun (bLit rem) (iLit (.edge r0 c')) :=
                          ground_eq_of_observe_eq hTake (by
                            simp only [fARun, fBLit, fILit, instantiate, instantiateArgs,
                              Rigid.includeTerm, Rigid.includeArgs, aRun, bLit, iLit])
                        have hm0 : m0 = aRun (bLit (decBudget rem r0)) (iLit (.node c')) :=
                          ground_eq_of_observe_eq hProd (by
                            simp only [fARun, fBLit, fILit, instantiate, instantiateArgs,
                              Rigid.includeTerm, Rigid.includeArgs, aRun, bLit, iLit])
                        have hS0 := hTakenMem t0 List.mem_cons_self
                        rw [ht0] at hS0
                        simp only [Multiset.mem_coe, List.mem_singleton] at hNew
                        rw [hNew, hm0]
                        exact hS0
    | edgeSuspend rem r0 c' _ =>
        cases taken with
        | nil => simp [schedProgram, ruleEdgeSuspend, mkSchedRule] at hTake
        | cons t1 ts =>
            cases ts with
            | nil => simp [schedProgram, ruleEdgeSuspend, mkSchedRule] at hTake
            | cons t2 ts2 =>
                cases ts2 with
                | cons _ _ => simp [schedProgram, ruleEdgeSuspend, mkSchedRule] at hTake
                | nil =>
                    cases made with
                    | nil => simp [schedProgram, ruleEdgeSuspend, mkSchedRule] at hProd
                    | cons m0 ms =>
                        cases ms with
                        | cons _ _ => simp [schedProgram, ruleEdgeSuspend, mkSchedRule] at hProd
                        | nil =>
                            simp only [schedProgram, ruleEdgeSuspend, mkSchedRule, List.map_cons,
                              List.map_nil, List.cons.injEq, and_true] at hTake hProd
                            dsimp only [schedProgram, ruleEdgeSuspend, mkSchedRule] at h
                            let cur : Term TSig [] .queue := unincludeTerm (S := TSig) (Γ := []) (sort := SchedSrt.queue) (h 0)
                            let rev : Term TSig [] .queue := unincludeTerm (S := TSig) (Γ := []) (sort := SchedSrt.queue) (h 1)
                            let ans : Term TSig [] .ansList := unincludeTerm (S := TSig) (Γ := []) (sort := SchedSrt.ansList) (h 2)
                            have h0 : Rigid.includeTerm Empty.elim cur = h 0 := includeTerm_unincludeTerm (h 0)
                            have h1 : Rigid.includeTerm Empty.elim rev = h 1 := includeTerm_unincludeTerm (h 1)
                            have h2 : Rigid.includeTerm Empty.elim ans = h 2 := includeTerm_unincludeTerm (h 2)
                            have ht1 : t1 = aRun (bLit rem) (iLit (.edge r0 c')) :=
                              ground_eq_of_observe_eq hTake.1 (by
                                simp only [fARun, fBLit, fILit, instantiate, instantiateArgs,
                                  Rigid.includeTerm, Rigid.includeArgs, aRun, bLit, iLit])
                            have ht2 : t2 = aFrame cur rev ans :=
                              ground_eq_of_observe_eq hTake.2 (by
                                simp only [fAFrame, smv, instantiate, instantiateArgs, instantiate_generator,
                                  Rigid.includeTerm, Rigid.includeArgs, aFrame, h0, h1, h2]; rfl)
                            have hm0 : m0 = aIdle cur (qCons (quoteItem (.edge r0 c')) rev) ans :=
                              ground_eq_of_observe_eq hProd (by
                                simp only [fAIdle, fQCons, fQuoteItem, fTQuote, fARun, fILit, smv,
                                  instantiate, instantiateArgs, instantiate_generator,
                                  Rigid.includeTerm, Rigid.includeArgs, aIdle, qCons, quoteItem,
                                  tQuote, aRun, iLit, h0, h1, h2]; rfl)
                            have hS1 := hTakenMem t1 List.mem_cons_self
                            have hS2 := hTakenMem t2 (List.mem_cons_of_mem _ List.mem_cons_self)
                            rw [ht1] at hS1; rw [ht2] at hS2
                            simp only [Multiset.mem_coe, List.mem_singleton] at hNew
                            rw [hNew, hm0]
                            exact ⟨hS2.1, .cons ⟨.edge r0 c', rfl, hS1⟩ hS2.2.1, hS2.2.2⟩

private theorem atomSound_carriesAnswer {sys : SearchSystem R Cfg Ans} {roots : List Cfg}
    {atom : Term TSig [] .atom} (hS : AtomSound sys roots atom)
    {a : Ans} (hAns : AtomCarriesAnswer a atom) :
    ∃ c0 ∈ roots, ReachesAnswer sys c0 a := by
  match atom with
  | .op .aIdle (.cons _ (.cons _ (.cons _ .nil))) => exact ansListSound_answerInTerm hS.2.2 hAns
  | .op .aFrame (.cons _ (.cons _ (.cons _ .nil))) => exact ansListSound_answerInTerm hS.2.2 hAns
  | .op .aRev (.cons _ (.cons _ (.cons _ .nil))) => exact ansListSound_answerInTerm hS.2.2 hAns
  | .op .aDone (.cons _ .nil) => exact ansListSound_answerInTerm hS hAns
  | .op .aRun (.cons _ (.cons _ .nil)) => exact False.elim hAns

/-- **Soundness & Trace Preservation (`resumable_turn_sound`).**
For ANY per-rule allowance vector `allowance : R → Nat` (even containing zeros), EVERY
answer `a` produced in ANY state reachable by pure HO Reflective Transform
(`RuleSyntax.Transition ... (schedProgram sys allowance)`) from `initialSchedState roots`
is a genuine answer of unrestricted nondeterministic HO Transform (`unrestrictedProgram sys`)! -/
theorem resumable_turn_sound [DecidableEq R]
    (sys : SearchSystem R Cfg Ans) (allowance : R → Nat) (roots : List Cfg)
    {w' : RuleSyntax.State (Terms TSig) Nat} {M' : Multiset (Term TSig [] .atom)}
    (hRun : Relation.ReflTransGen
      (RuleSyntax.Transition (contextual TSig) Nat (declarations TSig) (schedProgram sys allowance))
      (initialSchedState roots) w')
    (hCarry : CarriesBag w' M')
    {atom : Term TSig [] .atom} (hAtomMem : atom ∈ M')
    {a : Ans} (hAns : AtomCarriesAnswer a atom) :
    ∃ c0 ∈ roots,
      ReachesAnswer sys c0 a ∧
      ∃ u',
        Relation.ReflTransGen
          (RuleSyntax.Transition (contextual (unrestSig Cfg Ans)) Nat
            (declarations (unrestSig Cfg Ans)) (unrestrictedProgram sys))
          (initialUnrestrictedState c0) u' ∧
        CarriesBag u' {uAns a} := by
  have hInitCarry : CarriesBag (initialSchedState (R := R) (Ans := Ans) roots)
      {roundStateAtom (RoundState.init (R := R) (Ans := Ans) roots)} := by
    simpa [initialSchedState] using
      carriesBag_initialState (aDone (R := R) (Cfg := Cfg) (Ans := Ans) ansNil)
        [roundStateAtom (RoundState.init (R := R) (Ans := Ans) roots)]
  obtain ⟨M'', hMRun, hCarry''⟩ :=
    bisim_runs_backward (schedProgram_wellFormed sys allowance) hInitCarry hRun
  have hMEq : M'' = M' := by
    obtain ⟨⟨b0, σ0, hSol0⟩, t1, ht1, hEq1⟩ := hCarry
    obtain ⟨_, t2, ht2, hEq2⟩ := hCarry''
    rw [← hEq2, ← hEq1]
    apply Multiset.map_congr rfl
    intro o ho
    exact label_injective b0 ((ht2 o ho b0 σ0 hSol0).symm.trans (ht1 o ho b0 σ0 hSol0))
  subst hMEq
  have hInitSound : BagSound sys roots {roundStateAtom (RoundState.init roots)} := by
    intro at0 h0
    rw [Multiset.mem_singleton.mp h0]
    refine ⟨queueSound_encodeQueue _ ?_, .nil, .nil⟩
    intro it hit
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hit
    exact ⟨c0, hc0, .refl sys c0⟩
  have hEndSound : BagSound sys roots M'' := by
    clear hCarry hCarry'' hAtomMem
    induction hMRun with
    | refl => exact hInitSound
    | tail _ hStep ih => exact schedStep_preserves_bagSound sys allowance roots ih hStep
  have hRA : ∃ c0 ∈ roots, ReachesAnswer sys c0 a :=
    atomSound_carriesAnswer (hEndSound atom hAtomMem) hAns
  obtain ⟨c0, hc0, hReach⟩ := hRA
  exact ⟨c0, hc0, hReach, (unrestricted_transition_iff sys c0 a).mpr hReach⟩

/-- Helper connecting `a ∈ ans` with `AnswerInTerm a (encodeAnswers ans)`. -/
theorem answerInTerm_encodeAnswers {a : Ans} {ans : List Ans} (h : a ∈ ans) :
    AnswerInTerm (R := R) (Cfg := Cfg) a (encodeAnswers ans) := by
  induction ans with
  | nil => cases h
  | cons x xs ih =>
      rcases List.mem_cons.mp h with rfl | htail
      · exact .head
      · exact .tail (ih htail)

/-- Functional corollary of `resumable_turn_sound`: every answer produced by `runRounds`
is a genuine answer of unrestricted nondeterministic HO Transform. -/
theorem runRounds_sound [Fintype R] [DecidableEq R]
    (sys : SearchSystem R Cfg Ans) (allowance : R → Nat) (roots : List Cfg) (k : Nat)
    {a : Ans} (hMem : a ∈ (runRounds sys allowance k (RoundState.init roots)).answers) :
    ∃ c0 ∈ roots, ReachesAnswer sys c0 a := by
  obtain ⟨w', hRun, hCarry⟩ := runRounds_to_ruleSyntax sys allowance roots k
  have hCarries : AtomCarriesAnswer a (roundStateAtom (runRounds sys allowance k (RoundState.init roots))) :=
    answerInTerm_encodeAnswers hMem
  obtain ⟨c0, hc0, hRA, _⟩ :=
    resumable_turn_sound sys allowance roots hRun hCarry (Multiset.mem_singleton_self _) hCarries
  exact ⟨c0, hc0, hRA⟩

/-! ### Fairness & Completeness (`resumable_round_robin_complete`) -/

/-- Distance measure from a queued work item to answer `a`:
`node c` with `N` steps left has distance `2 * N`;
`edge r c'` awaiting rule `r` with `N` steps left after firing has distance `2 * N + 1`. -/
def ItemDist (sys : SearchSystem R Cfg Ans) (a : Ans) : Nat → WorkItem R Cfg → Prop
  | d, .node c => ∃ N, 2 * N ≤ d ∧ ReachesAnswerIn sys N c a
  | d, .edge _ c' => ∃ N, 2 * N + 1 ≤ d ∧ ReachesAnswerIn sys N c' a

private theorem itemDist_mono {sys : SearchSystem R Cfg Ans} {a : Ans} {d1 d2 : Nat}
    {it : WorkItem R Cfg} (h : ItemDist sys a d1 it) (hLe : d1 ≤ d2) :
    ItemDist sys a d2 it := by
  cases it with
  | node c => obtain ⟨N, hN, hR⟩ := h; exact ⟨N, Nat.le_trans hN hLe, hR⟩
  | edge r c' => obtain ⟨N, hN, hR⟩ := h; exact ⟨N, Nat.le_trans hN hLe, hR⟩

/-- Even with an arbitrary (possibly zero) remaining budget `rem`, a turn on `node c`
NEVER loses reachability of answer `a` and never increases distance `2 * N`. -/
private theorem runTurn_preserves_node [Fintype R] [DecidableEq R]
    (sys : SearchSystem R Cfg Ans) (a : Ans) :
    ∀ (k : Nat) (rem : R → Nat) (N : Nat) (c : Cfg),
      totalBudget rem ≤ k →
      ReachesAnswerIn sys N c a →
      runTurn sys rem (.node c) = .answered a ∨
        ∃ items, runTurn sys rem (.node c) = .yielded items ∧
          ∃ it' ∈ items, ItemDist sys a (2 * N) it' := by
  intro k
  induction k with
  | zero =>
      intro rem N c hLe ⟨cEnd, hReach, hAns⟩
      cases hReach with
      | refl =>
          rw [runTurn_answer sys rem hAns]
          exact Or.inl rfl
      | step hMem hTail =>
          rename_i m c1 r0
          have hNoAns : sys.isAnswer c = none := by
            cases hA : sys.isAnswer c with
            | none => rfl
            | some a' =>
                have hNil := sys.answer_terminal c a' hA
                rw [hNil] at hMem; cases hMem
          have hZ : rem r0 = 0 := by
            have h1 : rem r0 ≤ totalBudget rem :=
              Finset.single_le_sum (f := rem) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r0)
            omega
          cases hN : sys.nextSteps c with
          | nil => rw [hN] at hMem; cases hMem
          | cons t1 rest =>
              cases rest with
              | nil =>
                  rw [hN, List.mem_singleton] at hMem
                  subst hMem
                  rw [runTurn_unary_suspend sys rem hNoAns hN hZ]
                  exact Or.inr ⟨[.node c], rfl, .node c, List.mem_cons_self,
                    ⟨m + 1, le_rfl, ⟨cEnd, .step (by rw [hN]; exact List.mem_cons_self) hTail, hAns⟩⟩⟩
              | cons t2 rest2 =>
                  rw [runTurn_fork sys rem hNoAns hN]
                  refine Or.inr ⟨_, rfl, .edge r0 c1, ?_, ⟨m, by omega, ⟨cEnd, hTail, hAns⟩⟩⟩
                  exact List.mem_map.mpr ⟨(r0, c1), hN ▸ hMem, rfl⟩
  | succ k ih =>
      intro rem N c hLe ⟨cEnd, hReach, hAns⟩
      cases hReach with
      | refl =>
          rw [runTurn_answer sys rem hAns]
          exact Or.inl rfl
      | step hMem hTail =>
          rename_i m c1 r0
          have hNoAns : sys.isAnswer c = none := by
            cases hA : sys.isAnswer c with
            | none => rfl
            | some a' =>
                have hNil := sys.answer_terminal c a' hA
                rw [hNil] at hMem; cases hMem
          cases hN : sys.nextSteps c with
          | nil => rw [hN] at hMem; cases hMem
          | cons t1 rest =>
              cases rest with
              | nil =>
                  rw [hN, List.mem_singleton] at hMem
                  subst hMem
                  by_cases hPos : 0 < rem r0
                  · rw [runTurn_unary_step sys rem hNoAns hN hPos]
                    have hDec := totalBudget_decBudget rem r0 hPos
                    rcases ih (decBudget rem r0) m c1 (by omega) ⟨cEnd, hTail, hAns⟩ with hDone | ⟨items, hY, it', hIn, hDist⟩
                    · exact Or.inl hDone
                    · exact Or.inr ⟨items, hY, it', hIn, itemDist_mono hDist (by omega)⟩
                  · have hZ : rem r0 = 0 := by omega
                    rw [runTurn_unary_suspend sys rem hNoAns hN hZ]
                    exact Or.inr ⟨[.node c], rfl, .node c, List.mem_cons_self,
                      ⟨m + 1, le_rfl, ⟨cEnd, .step (by rw [hN]; exact List.mem_cons_self) hTail, hAns⟩⟩⟩
              | cons t2 rest2 =>
                  rw [runTurn_fork sys rem hNoAns hN]
                  refine Or.inr ⟨_, rfl, .edge r0 c1, ?_, ⟨m, by omega, ⟨cEnd, hTail, hAns⟩⟩⟩
                  exact List.mem_map.mpr ⟨(r0, c1), hN ▸ hMem, rfl⟩

/-- **Strict single-turn progress**: when `∀ r, 1 ≤ allowance r`, any item at distance `d`
from answer `a` EITHER answers `a` immediately OR yields an item at strictly smaller
distance `d' < d` (and when `d = 0`, it MUST answer `a` immediately!). -/
private theorem runTurn_strict_progress [Fintype R] [DecidableEq R]
    (sys : SearchSystem R Cfg Ans) {allowance : R → Nat} (hPos : ∀ r : R, 1 ≤ allowance r)
    {a : Ans} {d : Nat} {it : WorkItem R Cfg} (hDist : ItemDist sys a d it) :
    runTurn sys allowance it = .answered a ∨
      ∃ items, runTurn sys allowance it = .yielded items ∧
        ∃ d' < d, ∃ it' ∈ items, ItemDist sys a d' it' := by
  cases it with
  | node c =>
      obtain ⟨N, hNLe, ⟨cEnd, hReach, hAns⟩⟩ := hDist
      cases hReach with
      | refl =>
          rw [runTurn_answer sys allowance hAns]
          exact Or.inl rfl
      | step hMem hTail =>
          rename_i m c1 r0
          have hNoAns : sys.isAnswer c = none := by
            cases hA : sys.isAnswer c with
            | none => rfl
            | some a' =>
                have hNil := sys.answer_terminal c a' hA
                rw [hNil] at hMem; cases hMem
          cases hN : sys.nextSteps c with
          | nil => rw [hN] at hMem; cases hMem
          | cons t1 rest =>
              cases rest with
              | nil =>
                  rw [hN, List.mem_singleton] at hMem
                  subst hMem
                  have hP : 0 < allowance r0 := hPos r0
                  rw [runTurn_unary_step sys allowance hNoAns hN hP]
                  rcases runTurn_preserves_node sys a (totalBudget (decBudget allowance r0))
                      (decBudget allowance r0) m c1 le_rfl ⟨cEnd, hTail, hAns⟩ with hDone | ⟨items, hY, it', hIn, hD⟩
                  · exact Or.inl hDone
                  · exact Or.inr ⟨items, hY, 2 * m, by omega, it', hIn, hD⟩
              | cons t2 rest2 =>
                  rw [runTurn_fork sys allowance hNoAns hN]
                  refine Or.inr ⟨_, rfl, 2 * m + 1, by omega, .edge r0 c1, ?_, ⟨m, le_rfl, ⟨cEnd, hTail, hAns⟩⟩⟩
                  exact List.mem_map.mpr ⟨(r0, c1), hN ▸ hMem, rfl⟩
  | edge r0 c' =>
      obtain ⟨N, hNLe, hRA⟩ := hDist
      have hP : 0 < allowance r0 := hPos r0
      rw [runTurn_edge_fire sys allowance hP]
      rcases runTurn_preserves_node sys a (totalBudget (decBudget allowance r0))
          (decBudget allowance r0) N c' le_rfl hRA with hDone | ⟨items, hY, it', hIn, hD⟩
      · exact Or.inl hDone
      · exact Or.inr ⟨items, hY, 2 * N, by omega, it', hIn, hD⟩

private theorem mem_foldl_cons_iff {α : Type} (xs acc : List α) (y : α) :
    y ∈ xs.foldl (fun a x => x :: a) acc ↔ y ∈ xs ∨ y ∈ acc := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, ih, List.mem_cons]
      tauto

private theorem runRoundAux_answers_mono [Fintype R] [DecidableEq R]
    (sys : SearchSystem R Cfg Ans) (allowance : R → Nat)
    (cur revNext : List (WorkItem R Cfg)) (ans : List Ans) {a : Ans} (h : a ∈ ans) :
    a ∈ (runRoundAux sys allowance cur revNext ans).answers := by
  induction cur generalizing revNext ans with
  | nil => exact h
  | cons it rest ih =>
      simp only [runRoundAux]
      cases runTurn sys allowance it with
      | answered a' => exact ih revNext (a' :: ans) (List.mem_cons_of_mem _ h)
      | exhausted => exact ih revNext ans h
      | yielded items => exact ih _ ans h

private theorem runRoundAux_revNext_preserved [Fintype R] [DecidableEq R]
    (sys : SearchSystem R Cfg Ans) (allowance : R → Nat)
    (cur revNext : List (WorkItem R Cfg)) (ans : List Ans) {it : WorkItem R Cfg}
    (h : it ∈ revNext) :
    it ∈ (runRoundAux sys allowance cur revNext ans).queue := by
  induction cur generalizing revNext ans with
  | nil =>
      simp only [runRoundAux, List.mem_reverse]
      exact h
  | cons x rest ih =>
      simp only [runRoundAux]
      cases runTurn sys allowance x with
      | answered a' => exact ih revNext (a' :: ans) h
      | exhausted => exact ih revNext ans h
      | yielded items => exact ih _ ans ((mem_foldl_cons_iff items revNext it).mpr (Or.inr h))

/-- One full round strictly decreases distance `d` (or collects answer `a`),
regardless of how many diverging or forking siblings sit in `cur`! -/
private theorem runRoundAux_progress [Fintype R] [DecidableEq R]
    (sys : SearchSystem R Cfg Ans) {allowance : R → Nat} (hPos : ∀ r : R, 1 ≤ allowance r)
    (cur revNext : List (WorkItem R Cfg)) (ans : List Ans)
    {a : Ans} {d : Nat} {it : WorkItem R Cfg}
    (hMem : it ∈ cur) (hDist : ItemDist sys a d it) :
    a ∈ (runRoundAux sys allowance cur revNext ans).answers ∨
      ∃ d' < d, ∃ it' ∈ (runRoundAux sys allowance cur revNext ans).queue,
        ItemDist sys a d' it' := by
  induction cur generalizing revNext ans with
  | nil => cases hMem
  | cons x rest ih =>
      simp only [runRoundAux]
      rcases List.mem_cons.mp hMem with rfl | hTail
      · rcases runTurn_strict_progress sys hPos hDist with hDone | ⟨items, hY, d', hLt, it', hIn, hD'⟩
        · rw [hDone]
          exact Or.inl (runRoundAux_answers_mono sys allowance rest revNext (a :: ans) List.mem_cons_self)
        · rw [hY]
          refine Or.inr ⟨d', hLt, it', ?_, hD'⟩
          exact runRoundAux_revNext_preserved sys allowance rest _ ans
            ((mem_foldl_cons_iff items revNext it').mpr (Or.inl hIn))
      · cases runTurn sys allowance x with
        | answered a' => exact ih revNext (a' :: ans) hTail
        | exhausted => exact ih revNext ans hTail
        | yielded items => exact ih _ ans hTail

private theorem runRounds_answers_mono [Fintype R] [DecidableEq R]
    (sys : SearchSystem R Cfg Ans) (allowance : R → Nat)
    (k : Nat) (st : RoundState R Cfg Ans) {a : Ans} (h : a ∈ st.answers) :
    a ∈ (runRounds sys allowance k st).answers := by
  induction k generalizing st with
  | zero => exact h
  | succ k ih =>
      exact ih (runRound sys allowance st)
        (runRoundAux_answers_mono sys allowance st.queue [] st.answers h)

private theorem runRounds_complete_dist [Fintype R] [DecidableEq R]
    (sys : SearchSystem R Cfg Ans) {allowance : R → Nat} (hPos : ∀ r : R, 1 ≤ allowance r) :
    ∀ (d : Nat) (st : RoundState R Cfg Ans) {a : Ans} {it : WorkItem R Cfg},
      it ∈ st.queue → ItemDist sys a d it →
      a ∈ (runRounds sys allowance (d + 1) st).answers := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
      intro st a it hMem hDist
      simp only [runRounds]
      rcases runRoundAux_progress sys hPos st.queue [] st.answers hMem hDist with hFound | ⟨d', hLt, it', hMem', hDist'⟩
      · exact runRounds_answers_mono sys allowance d (runRound sys allowance st) hFound
      · have hReached : a ∈ (runRounds sys allowance (d' + 1) (runRound sys allowance st)).answers :=
          ih d' hLt (runRound sys allowance st) hMem' hDist'
        have hSplit : d = (d' + 1) + (d - (d' + 1)) := by omega
        have hAdd : ∀ m n (s : RoundState R Cfg Ans),
            runRounds sys allowance (m + n) s = runRounds sys allowance n (runRounds sys allowance m s) := by
          intro m
          induction m with
          | zero => intro _ _; simp [runRounds]
          | succ m ihm =>
              intro n s
              simp only [Nat.succ_add, runRounds]
              exact ihm n (runRound sys allowance s)
        rw [hSplit, hAdd]
        exact runRounds_answers_mono sys allowance _ _ hReached

/-- **Fairness & Non-Starvation Completeness
(`resumable_round_robin_complete`).**
Under round-robin resumable turn scheduling with ANY strictly positive per-rule allowance
vector (`∀ r, 1 ≤ allowance r`), EVERY answer `a` reachable in `N` steps of unrestricted
nondeterministic evaluation from any branch `c0 ∈ roots` is produced within at most
`2 * N + 1` rounds — EVEN when `roots` includes arbitrary infinitely diverging sibling
branches — and realized by a genuine `RuleSyntax.Transition` execution of `schedProgram`! -/
theorem resumable_round_robin_complete [Fintype R] [DecidableEq R]
    (sys : SearchSystem R Cfg Ans) {allowance : R → Nat} (hPos : ∀ r : R, 1 ≤ allowance r)
    (roots : List Cfg) {c0 : Cfg} (hc0 : c0 ∈ roots) {N : Nat} {a : Ans}
    (hReach : ReachesAnswerIn sys N c0 a) :
    a ∈ (runRounds sys allowance (2 * N + 1) (RoundState.init roots)).answers ∧
    ∃ w',
      Relation.ReflTransGen
        (RuleSyntax.Transition (contextual TSig) Nat (declarations TSig) (schedProgram sys allowance))
        (initialSchedState roots) w' ∧
      CarriesBag w' {roundStateAtom (runRounds sys allowance (2 * N + 1) (RoundState.init roots))} ∧
      AtomCarriesAnswer a (roundStateAtom (runRounds sys allowance (2 * N + 1) (RoundState.init roots))) := by
  have hMemInit : WorkItem.node c0 ∈ (RoundState.init (R := R) (Ans := Ans) roots).queue :=
    List.mem_map.mpr ⟨c0, hc0, rfl⟩
  have hInAns : a ∈ (runRounds sys allowance (2 * N + 1) (RoundState.init roots)).answers :=
    runRounds_complete_dist sys hPos (2 * N) (RoundState.init roots) hMemInit ⟨N, le_rfl, hReach⟩
  obtain ⟨w', hRun, hCarry⟩ := runRounds_to_ruleSyntax sys allowance roots (2 * N + 1)
  exact ⟨hInAns, w', hRun, hCarry, answerInTerm_encodeAnswers hInAns⟩

/-! ### Anti-False-Flag Theorem (`suspended_distinct_from_refused`) -/

private theorem runRounds_exhausted_stays_empty [Fintype R] [DecidableEq R]
    (sys : SearchSystem R Cfg Ans) (allowance : R → Nat) :
    ∀ k : Nat, runRounds sys allowance k (⟨[], []⟩ : RoundState R Cfg Ans) = ⟨[], []⟩
  | 0 => rfl
  | k + 1 => runRounds_exhausted_stays_empty sys allowance k

/-- Negative-proof soundness of `.exhausted`: when `∀ r, 1 ≤ allowance r` and round `k`
yields `.exhausted`, NO answer is reachable under unrestricted nondeterministic HO Transform
from ANY initial branch in `roots`. -/
theorem exhausted_implies_no_answer [Fintype R] [DecidableEq R]
    (sys : SearchSystem R Cfg Ans) {allowance : R → Nat} (hPos : ∀ r : R, 1 ≤ allowance r)
    (roots : List Cfg) (k : Nat)
    (hExh : verdictOf (runRounds sys allowance k (RoundState.init roots)) = .exhausted) :
    ∀ c0 ∈ roots, ∀ a, ¬ ReachesAnswer sys c0 a := by
  intro c0 hc0 a ⟨N, hReachN⟩
  have hEmpty : runRounds sys allowance k (RoundState.init roots) = ⟨[], []⟩ := by
    unfold verdictOf at hExh
    cases hA : (runRounds sys allowance k (RoundState.init roots)).answers with
    | cons _ _ => simp [hA] at hExh
    | nil =>
        cases hQ : (runRounds sys allowance k (RoundState.init roots)).queue with
        | cons _ _ => simp [hA, hQ] at hExh
        | nil =>
            cases hSt : runRounds sys allowance k (RoundState.init roots) with
            | mk q ans => simp_all
  have hAdd : ∀ m n (s : RoundState R Cfg Ans),
      runRounds sys allowance (m + n) s = runRounds sys allowance n (runRounds sys allowance m s) := by
    intro m
    induction m with
    | zero => intro _ _; simp [runRounds]
    | succ m ihm =>
        intro n s
        simp only [Nat.succ_add, runRounds]
        exact ihm n (runRound sys allowance s)
  have hAnsN := (resumable_round_robin_complete sys hPos roots hc0 hReachN).1
  by_cases hLe : 2 * N + 1 ≤ k
  · have hSplit : k = (2 * N + 1) + (k - (2 * N + 1)) := by omega
    have hInK : a ∈ (runRounds sys allowance k (RoundState.init roots)).answers := by
      rw [hSplit, hAdd]
      exact runRounds_answers_mono sys allowance _ _ hAnsN
    rw [hEmpty] at hInK
    cases hInK
  · have hSplit : 2 * N + 1 = k + (2 * N + 1 - k) := by omega
    rw [hSplit, hAdd, hEmpty, runRounds_exhausted_stays_empty] at hAnsN
    cases hAnsN

/-- **Anti-False-Flag Theorem (`suspended_distinct_from_refused`).**
1. The three verdicts (`answered`, `exhausted`, `suspended`) are pairwise disjoint.
2. `.exhausted` under positive allowances certifies that NO answer exists under unrestricted
   nondeterministic evaluation (`exhausted_implies_no_answer`).
3. By contrast, `.suspended` is strictly distinct from `.exhausted` (negative proof / refusal):
   there exists a constructive system with strictly positive allowance `b = 2` whose round-1
   verdict is `.suspended`, yet which harbors a valid answer produced in round 2 — proving
   that suspending on budget exhaustion MUST NEVER be conflated with refusal. -/
theorem suspended_distinct_from_refused :
    (∀ (R Cfg Ans : Type) (as : List Ans) (q1 q2 : List (WorkItem R Cfg)),
      SchedVerdict.suspended (Ans := Ans) q1 ≠ .exhausted ∧
      SchedVerdict.suspended q1 ≠ .answered as q2 ∧
      SchedVerdict.exhausted (R := R) (Cfg := Cfg) (Ans := Ans) ≠ .answered as q2) ∧
    (∃ (sys : SearchSystem Unit (Fin 4) Nat) (allowance : Unit → Nat),
      (∀ r, 1 ≤ allowance r) ∧
      (∃ rem, verdictOf (runRounds sys allowance 1 (RoundState.init [⟨0, by decide⟩])) = .suspended rem) ∧
      verdictOf (runRounds sys allowance 2 (RoundState.init [⟨0, by decide⟩])) = .answered [1] [] ∧
      ReachesAnswer sys ⟨0, by decide⟩ 1) := by
  refine ⟨fun _ _ _ _ _ _ => ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩, ?_⟩
  let sys : SearchSystem Unit (Fin 4) Nat := {
    isAnswer := fun
      | ⟨3, _⟩ => some 1
      | _ => none
    nextSteps := fun
      | ⟨0, _⟩ => [((), ⟨1, by decide⟩)]
      | ⟨1, _⟩ => [((), ⟨2, by decide⟩)]
      | ⟨2, _⟩ => [((), ⟨3, by decide⟩)]
      | ⟨3, _⟩ => []
    answer_terminal := by
      intro c a h
      fin_cases c <;> simp at h ⊢
  }
  let allowance : Unit → Nat := fun _ => 2
  have hT1 : runTurn sys allowance (.node 0) = .yielded [.node 2] := by
    rw [runTurn_unary_step sys allowance rfl rfl (by decide : 0 < allowance ())]
    rw [runTurn_unary_step sys (decBudget allowance ()) rfl rfl (by decide : 0 < decBudget allowance () ())]
    rw [runTurn_unary_suspend sys (decBudget (decBudget allowance ()) ()) rfl rfl
      (by rfl : decBudget (decBudget allowance ()) () () = 0)]
    rfl
  have hT2 : runTurn sys allowance (.node 2) = .answered 1 := by
    rw [runTurn_unary_step sys allowance rfl rfl (by decide : 0 < allowance ())]
    rw [runTurn_answer sys (decBudget allowance ()) rfl]
  refine ⟨sys, allowance, fun _ => by decide, ?_, ?_, ?_⟩
  · refine ⟨[.node 2], ?_⟩
    simp [runRounds, runRound, runRoundAux, RoundState.init, verdictOf, hT1]
  · simp [runRounds, runRound, runRoundAux, RoundState.init, verdictOf, hT1, hT2]
  · exact ⟨3, 3,
      .step (r := ()) (c1 := 1) (by simp [sys])
        (.step (r := ()) (c1 := 2) (by simp [sys])
          (.step (r := ()) (c1 := 3) (by simp [sys]) (.refl _))), rfl⟩

end HOSchedEncoding

end ResumableScheduling

/-! ============================================================================
# Part III: Positive & Negative Separating Controls
============================================================================ -/

namespace Controls

open ScopedSessions
open ResumableScheduling
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern RuleId)
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.InferenceExtension
open Mettapedia.GSLT.LanguageDef.InferenceChecker
open Mettapedia.Logic.TierZero.Certification.Systems

/-! ### Positive Control 1: Diverging sibling + resumable round-robin fairness -/

section PosControl1

inductive TwoBranchCfg where
  | loop
  | b0
  | b1
  | b2
  | bDone
deriving DecidableEq

/-- 2-rule, 2-branch search system:
* `loop` diverges forever on rule `0` (`loop --0--> loop`);
* `b0` reaches answer `42` in 3 steps (`b0 --0--> b1 --0--> b2 --1--> bDone`). -/
def twoBranchSys : SearchSystem (Fin 2) TwoBranchCfg Nat where
  isAnswer
    | .bDone => some 42
    | _ => none
  nextSteps
    | .loop => [(⟨0, by decide⟩, .loop)]
    | .b0 => [(⟨0, by decide⟩, .b1)]
    | .b1 => [(⟨0, by decide⟩, .b2)]
    | .b2 => [(⟨1, by decide⟩, .bDone)]
    | .bDone => []
  answer_terminal := by
    intro c a h
    cases c <;> simp at h ⊢

/-- Unbounded depth-first execution following the first branch for `n` steps. -/
def dfStep (sys : SearchSystem (Fin 2) TwoBranchCfg Nat) : Nat → TwoBranchCfg → Option Nat
  | 0, c => sys.isAnswer c
  | n + 1, c =>
      match sys.isAnswer c with
      | some a => some a
      | none =>
          match sys.nextSteps c with
          | [] => none
          | (_, c') :: _ => dfStep sys n c'

/-- **Positive Control 1 (`posControl1_diverging_sibling_fairness`).**
1. Unbounded depth-first execution of branch 1 (`loop`) NEVER reaches `42` at any finite depth `n`.
2. Under round-robin resumable scheduling with uniform per-rule allowance `b = 2`,
   branch 1 is suspended via `@` (`quoteItem (.node .loop)`) after 2 steps and branch 2
   delivers its exact answer `42` in round 1 — witnessed as a genuine `RuleSyntax.Transition`
   execution of `schedProgram twoBranchSys (fun _ => 2)`! -/
theorem posControl1_diverging_sibling_fairness :
    (∀ n : Nat, dfStep twoBranchSys n .loop ≠ some 42) ∧
    (let allowance : Fin 2 → Nat := fun _ => 2
     let after1 := runRounds twoBranchSys allowance 1 (RoundState.init [.loop, .b0])
     after1 = ⟨[.node .loop], [42]⟩ ∧
     verdictOf after1 = .answered [42] [.node .loop] ∧
     ∃ w',
       Relation.ReflTransGen
         (RuleSyntax.Transition (contextual (schedSig (Fin 2) TwoBranchCfg Nat)) Nat
           (declarations (schedSig (Fin 2) TwoBranchCfg Nat))
           (schedProgram twoBranchSys allowance))
         (initialSchedState [.loop, .b0]) w' ∧
       CarriesBag w' {aIdle (qCons (quoteItem (.node .loop)) qNil) qNil (ansCons 42 ansNil)}) := by
  have hDF : ∀ n : Nat, dfStep twoBranchSys n .loop = none := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => exact ih
  refine ⟨fun n h => (by rw [hDF n] at h; cases h), ?_⟩
  let allowance : Fin 2 → Nat := fun _ => 2
  have hLoop : runTurn twoBranchSys allowance (.node .loop) = .yielded [.node .loop] := by
    rw [runTurn_unary_step twoBranchSys allowance rfl rfl (by decide : 0 < allowance ⟨0, by decide⟩)]
    rw [runTurn_unary_step twoBranchSys (decBudget allowance ⟨0, by decide⟩) rfl rfl
      (by decide : 0 < decBudget allowance ⟨0, by decide⟩ ⟨0, by decide⟩)]
    rw [runTurn_unary_suspend twoBranchSys (decBudget (decBudget allowance ⟨0, by decide⟩) ⟨0, by decide⟩) rfl rfl
      (by decide : decBudget (decBudget allowance ⟨0, by decide⟩) ⟨0, by decide⟩ ⟨0, by decide⟩ = 0)]
  have hB0 : runTurn twoBranchSys allowance (.node .b0) = .answered 42 := by
    rw [runTurn_unary_step twoBranchSys allowance rfl rfl (by decide : 0 < allowance ⟨0, by decide⟩)]
    rw [runTurn_unary_step twoBranchSys (decBudget allowance ⟨0, by decide⟩) rfl rfl
      (by decide : 0 < decBudget allowance ⟨0, by decide⟩ ⟨0, by decide⟩)]
    rw [runTurn_unary_step twoBranchSys (decBudget (decBudget allowance ⟨0, by decide⟩) ⟨0, by decide⟩) rfl rfl
      (by decide : 0 < decBudget (decBudget allowance ⟨0, by decide⟩) ⟨0, by decide⟩ ⟨1, by decide⟩)]
    rw [runTurn_answer twoBranchSys _ rfl]
  have hEq : runRounds twoBranchSys allowance 1 (RoundState.init [.loop, .b0]) =
      ⟨[.node .loop], [42]⟩ := by
    simp [runRounds, runRound, runRoundAux, RoundState.init, hLoop, hB0]
  obtain ⟨w', hRun, hCarry⟩ := runRounds_to_ruleSyntax twoBranchSys allowance [.loop, .b0] 1
  rw [hEq] at hCarry
  exact ⟨hEq, by rw [hEq]; rfl, w', hRun, hCarry⟩

end PosControl1

/-! ### Positive Control 2: Multi-line scoped proof-file session + rule-edit survival -/

section PosControl2

/-- Concrete 3-line proof-file session over the real validated `GSLTCalculus.Controls.corpus`:
* Line 0: `Edge(TheoryState, A, B)` by rule `edge`;
* Line 1: `Edge(TheoryState, B, C)` by rule `edge`;
* Line 2: `Path(TheoryState, A, C)` by rule `step`, citing `[0, 1]`. -/
def corpus3LineSession : List (SessionLine String Unit RuleId (List Pattern) Pattern) :=
  [ .thm "edgeAB" (judgmentEdge theoryData aData bData)
      ⟨"edge"⟩ [theoryData, aData, bData] [] []
  , .thm "edgeBC" (judgmentEdge theoryData bData cData)
      ⟨"edge"⟩ [theoryData, bData, cData] [] []
  , .thm "pathAC" (judgmentPath theoryData aData cData)
      ⟨"step"⟩ [theoryData, aData, bData, cData] [0, 1] [] ]

/-- **Positive Control 2a (`posControl2a_corpus_3line_session`).**
The 3-line `GSLTCalculus.Controls.corpus` session is accepted on pure HO Reflective Transform
(`sessionProgram (gsltSessionPres corpus)`) and certifies `(GSLTCalculus.signature corpus).Provable`
for `Path(TheoryState, A, C)`. -/
theorem posControl2a_corpus_3line_session :
    ∃ finalScope w',
      Relation.ReflTransGen
        (RuleSyntax.Transition
          (contextual (sessionSig String Unit RuleId (List Pattern) Pattern)) Nat
          (declarations (sessionSig String Unit RuleId (List Pattern) Pattern))
          (sessionProgram (gsltSessionPres corpus)))
        (initialSessionState corpus3LineSession) w' ∧
      CarriesBag w' {aAccepted (scLit finalScope)} ∧
      (∀ w'', ¬ RuleSyntax.Transition
        (contextual (sessionSig String Unit RuleId (List Pattern) Pattern)) Nat
        (declarations (sessionSig String Unit RuleId (List Pattern) Pattern))
        (sessionProgram (gsltSessionPres corpus)) w' w'') ∧
      (GSLTCalculus.signature corpus).Provable (judgmentPath theoryData aData cData) := by
  have hCheckAB : checkNode corpus ⟨⟨"edge"⟩, [theoryData, aData, bData]⟩ []
      (judgmentEdge theoryData aData bData) = true := by
    simp [checkNode, corpus, corpusDefinition, factRule, edgeRule, instantiateRule?,
      CalculusLanguageDef.lookupRule?, argumentsValidAt, argumentValidAt,
      instantiateSchema?, instantiateSchemas?, instantiateSchemaAt?, instantiateSchemasAt?,
      lookupArgumentAt?, judgmentEdge, theoryData, aData, bData, InferenceChecker.ruleId,
      Pattern.isGroundAt, Pattern.isGroundListAt, Pattern.hasCanonicalBinderMetadata,
      Pattern.hasCanonicalBinderMetadataList]
  have hCheckBC : checkNode corpus ⟨⟨"edge"⟩, [theoryData, bData, cData]⟩ []
      (judgmentEdge theoryData bData cData) = true := by
    simp [checkNode, corpus, corpusDefinition, factRule, edgeRule, instantiateRule?,
      CalculusLanguageDef.lookupRule?, argumentsValidAt, argumentValidAt,
      instantiateSchema?, instantiateSchemas?, instantiateSchemaAt?, instantiateSchemasAt?,
      lookupArgumentAt?, judgmentEdge, theoryData, bData, cData, InferenceChecker.ruleId,
      Pattern.isGroundAt, Pattern.isGroundListAt, Pattern.hasCanonicalBinderMetadata,
      Pattern.hasCanonicalBinderMetadataList]
  have hCheckStep : checkNode corpus ⟨⟨"step"⟩, [theoryData, aData, bData, cData]⟩
      [judgmentEdge theoryData aData bData, judgmentEdge theoryData bData cData]
      (judgmentPath theoryData aData cData) = true := by
    simp [checkNode, corpus, corpusDefinition, factRule, edgeRule, stepRule, instantiateRule?,
      CalculusLanguageDef.lookupRule?, argumentsValidAt, argumentValidAt,
      instantiateSchema?, instantiateSchemas?, instantiateSchemaAt?, instantiateSchemasAt?,
      lookupArgumentAt?, judgmentEdge, judgmentPath, theoryData, aData, bData, cData,
      InferenceChecker.ruleId, Pattern.isGroundAt, Pattern.isGroundListAt,
      Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList]
  have hRecEdge : (gsltSessionPres corpus).recognized ⟨"edge"⟩ = true := by decide
  have hRecStep : (gsltSessionPres corpus).recognized ⟨"step"⟩ = true := by decide
  let sc1 : SessionScope String Unit Pattern :=
    SessionScope.empty.push (.thmEntry "edgeAB" (judgmentEdge theoryData aData bData))
  let sc2 : SessionScope String Unit Pattern :=
    sc1.push (.thmEntry "edgeBC" (judgmentEdge theoryData bData cData))
  let sc3 : SessionScope String Unit Pattern :=
    sc2.push (.thmEntry "pathAC" (judgmentPath theoryData aData cData))
  have hSem : SessionAccepted (gsltSessionPres corpus) corpus3LineSession sc3 :=
    .cons (.thm hRecEdge rfl (fun _ h => nomatch h) rfl hCheckAB)
      (.cons (.thm hRecEdge (by decide) (fun _ h => nomatch h) rfl hCheckBC)
        (.cons (.thm hRecStep (by decide) (fun _ h => nomatch h) rfl hCheckStep)
          (.nil sc3)))
  obtain ⟨w', hRun, hCarry, hTerm⟩ :=
    (session_transform_adequate (gsltSessionPres corpus) corpus3LineSession sc3).mpr hSem
  have hNoGivens : ∀ l ∈ corpus3LineSession, ∀ n c ds, l ≠ .given n c ds := by
    intro l hl n c ds hEq
    simp only [corpus3LineSession, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> cases hEq
  have hProv := (gslt_session_accepted_provable corpus hNoGivens ⟨w', hRun, hCarry, hTerm⟩
    (judgmentPath theoryData aData cData) (by simp [sc3, sc2, sc1, SessionScope.stmts, SessionScope.push, ScopeEntry.stmt?])).1
  exact ⟨sc3, w', hRun, hCarry, hTerm, hProv⟩

/-- Rules of a 2-path calculus (`rBase`, `rPath1`, `rPath2`). -/
inductive TwoPathRule where
  | rBase
  | rPath1
  | rPath2
deriving DecidableEq

/-- Claims of the 2-path calculus (`baseClaim` and `goalClaim`). -/
inductive TwoPathClaim where
  | baseClaim
  | goalClaim
deriving DecidableEq

/-- Original presentation `pres1`: both `rPath1` and `rPath2` validly derive `goalClaim`
from `baseClaim`. -/
def twoPathPres1 : SessionPres TwoPathRule Unit TwoPathClaim where
  recognized _ := true
  checkRule
    | .rBase, (), [], .baseClaim => true
    | .rPath1, (), [.baseClaim], .goalClaim => true
    | .rPath2, (), [.baseClaim], .goalClaim => true
    | _, _, _, _ => false

/-- Edited presentation `pres2`: editing ONLY `E = {rPath1}` invalidates `rPath1`
while leaving `rBase` and `rPath2` completely unchanged. -/
def twoPathPres2 : SessionPres TwoPathRule Unit TwoPathClaim where
  recognized _ := true
  checkRule
    | .rBase, (), [], .baseClaim => true
    | .rPath2, (), [.baseClaim], .goalClaim => true
    | _, _, _, _ => false

/-- 4-line scoped session (`decl → base → path1 → path2`):
`path1` (index 2) and `path2` (index 3) prove the SAME `goalClaim` from `base` (index 1)
using two distinct rules `rPath1` vs `rPath2`. -/
def twoPathSession : List (SessionLine String Unit TwoPathRule Unit TwoPathClaim) :=
  [ .decl "symA" () []
  , .thm "base" .baseClaim .rBase () [] ["symA"]
  , .thm "path1" .goalClaim .rPath1 () [1] ["symA"]
  , .thm "path2" .goalClaim .rPath2 () [1] ["symA"] ]

/-- **Positive Control 2b (`posControl2_scoped_session_and_rule_edit_survival`).**
1. Under `twoPathPres1`, the full 4-line session (`decl → base → path1 → path2`) is accepted
   on pure HO Reflective Transform.
2. After editing ONLY `E = {TwoPathRule.rPath1}` to obtain `twoPathPres2`:
   * Path 1's dependency cone (`coneMask twoPathSession 2`) **fails replay** under `twoPathPres2`
     (never reaches `aAccepted`, explicitly reaches `aRejected _ .ruleFailed`);
   * Path 2's dependency cone (`coneMask twoPathSession 3`) **continues to replay cleanly to
     `aAccepted`** on pure HO Reflective Transform with the identical conclusion `goalClaim`! -/
theorem posControl2_scoped_session_and_rule_edit_survival :
    (∃ finalScope w1,
      Relation.ReflTransGen
        (RuleSyntax.Transition
          (contextual (sessionSig String Unit TwoPathRule Unit TwoPathClaim)) Nat
          (declarations (sessionSig String Unit TwoPathRule Unit TwoPathClaim))
          (sessionProgram twoPathPres1))
        (initialSessionState twoPathSession) w1 ∧
      CarriesBag w1 {aAccepted (scLit finalScope)}) ∧
    (∀ finalScope w2,
      ¬ (Relation.ReflTransGen
          (RuleSyntax.Transition
            (contextual (sessionSig String Unit TwoPathRule Unit TwoPathClaim)) Nat
            (declarations (sessionSig String Unit TwoPathRule Unit TwoPathClaim))
            (sessionProgram twoPathPres2))
          (initialSessionState (sliceLines twoPathSession (coneMask twoPathSession 2))) w2 ∧
        CarriesBag w2 {aAccepted (scLit finalScope)})) ∧
    (∃ sliceFinal w2,
      Relation.ReflTransGen
        (RuleSyntax.Transition
          (contextual (sessionSig String Unit TwoPathRule Unit TwoPathClaim)) Nat
          (declarations (sessionSig String Unit TwoPathRule Unit TwoPathClaim))
          (sessionProgram twoPathPres2))
        (initialSessionState (sliceLines twoPathSession (coneMask twoPathSession 3))) w2 ∧
      CarriesBag w2 {aAccepted (scLit sliceFinal)} ∧
      sliceFinal.entries[newIdx (coneMask twoPathSession 3) 3]? =
        some (.thmEntry "path2" .goalClaim)) := by
  let sc1 : SessionScope String Unit TwoPathClaim := SessionScope.empty.push (.declEntry "symA" ())
  let sc2 : SessionScope String Unit TwoPathClaim := sc1.push (.thmEntry "base" .baseClaim)
  let sc3 : SessionScope String Unit TwoPathClaim := sc2.push (.thmEntry "path1" .goalClaim)
  let sc4 : SessionScope String Unit TwoPathClaim := sc3.push (.thmEntry "path2" .goalClaim)
  have hSem1 : SessionAccepted twoPathPres1 twoPathSession sc4 :=
    .cons (.decl rfl (fun _ h => nomatch h))
      (.cons (.thm rfl (by decide) (by intro d hd; simp at hd; subst hd; decide) rfl rfl)
        (.cons (.thm rfl (by decide) (by intro d hd; simp at hd; subst hd; decide) rfl rfl)
          (.cons (.thm rfl (by decide) (by intro d hd; simp at hd; subst hd; decide) rfl rfl)
            (.nil sc4))))
  have hAcc1 := (session_transform_adequate twoPathPres1 twoPathSession sc4).mpr hSem1
  have hAgree : AgreeOutside ({TwoPathRule.rPath1} : Set TwoPathRule) twoPathPres1 twoPathPres2 := by
    intro r hr
    cases r with
    | rBase =>
        refine ⟨rfl, ?_⟩
        funext w ps c; cases w; rcases ps with _ | ⟨p, _ | _⟩ <;> cases c <;> rfl
    | rPath1 => exact absurd rfl hr
    | rPath2 =>
        refine ⟨rfl, ?_⟩
        funext w ps c; cases w; rcases ps with _ | ⟨p, _ | _⟩
        · cases c <;> rfl
        · cases p <;> cases c <;> rfl
        · cases p <;> cases c <;> rfl
  -- Check exact mask values for path 1 (keeps 0, 1, 2) and path 2 (keeps 0, 1, 3).
  have hCone3_2 : coneMask twoPathSession 3 2 = false := by
    decide
  have hDisj3 : ∀ r ∈ depRulesMask twoPathSession (coneMask twoPathSession 3),
      r ∉ ({TwoPathRule.rPath1} : Set TwoPathRule) := by
    rintro r ⟨k, hk, hKept, hRule⟩ hEq
    have hR : r = .rPath1 := hEq
    subst hR
    have hkLt : k < 4 := hk
    interval_cases k
    · simp [twoPathSession, SessionLine.ruleId?] at hRule
    · simp [twoPathSession, SessionLine.ruleId?] at hRule
    · rw [hCone3_2] at hKept; cases hKept
    · simp [twoPathSession, SessionLine.ruleId?] at hRule
  obtain ⟨sliceFinal, w2, hRun2, hCarry2, hAt3⟩ :=
    rule_edit_line_cone_survival hAgree hAcc1 (target := 3) (by decide) hDisj3
  have hCone2_eq : sliceLines twoPathSession (coneMask twoPathSession 2) =
      [ .decl "symA" () []
      , .thm "base" .baseClaim .rBase () [] ["symA"]
      , .thm "path1" .goalClaim .rPath1 () [1] ["symA"] ] := by
    have m0 : coneMask twoPathSession 2 0 = true := by decide
    have m1 : coneMask twoPathSession 2 1 = true := by decide
    have m2 : coneMask twoPathSession 2 2 = true := by decide
    have m3 : coneMask twoPathSession 2 3 = false := by decide
    have ni1 : newIdx (coneMask twoPathSession 2) 1 = 1 := by
      simp [newIdx, List.range, List.range.loop, m0]
    have hUnf : sliceLines twoPathSession (coneMask twoPathSession 2) =
        sliceLinesFrom (coneMask twoPathSession 2) 0
          [ .decl "symA" () []
          , .thm "base" .baseClaim .rBase () [] ["symA"]
          , .thm "path1" .goalClaim .rPath1 () [1] ["symA"]
          , .thm "path2" .goalClaim .rPath2 () [1] ["symA"] ] := rfl
    rw [hUnf]
    simp only [sliceLinesFrom, relocateLine, m0, m1, m2, m3, ni1, Bool.false_eq_true, ↓reduceIte,
      List.map_nil, List.map_cons]
  have hInv1 : ∀ finalScope w2,
      ¬ (Relation.ReflTransGen
          (RuleSyntax.Transition
            (contextual (sessionSig String Unit TwoPathRule Unit TwoPathClaim)) Nat
            (declarations (sessionSig String Unit TwoPathRule Unit TwoPathClaim))
            (sessionProgram twoPathPres2))
          (initialSessionState (sliceLines twoPathSession (coneMask twoPathSession 2))) w2 ∧
        CarriesBag w2 {aAccepted (scLit finalScope)}) := by
    rw [hCone2_eq]
    exact rule_edit_invalidates_dependent twoPathPres2 _ (k := 2) (by decide) rfl
      (Or.inr (fun ps => rfl))
  obtain ⟨w1, hRun1, hCarry1, _⟩ := hAcc1
  exact ⟨⟨sc4, w1, hRun1, hCarry1⟩, hInv1,
    ⟨sliceFinal, w2, hRun2, hCarry2, by simpa [sc4, sc3, sc2, sc1, SessionScope.push, SessionScope.empty] using hAt3⟩⟩

end PosControl2

/-! ### Positive Control 3: Multi-round suspended-then-answered (zero recomputation) -/

section PosControl3

/-- 5-step linear branch (`0 → 1 → 2 → 3 → 4 → 5`, all on rule `()`), answering `7` at `5`. -/
def fiveStepSys : SearchSystem Unit (Fin 6) Nat where
  isAnswer
    | ⟨5, _⟩ => some 7
    | _ => none
  nextSteps
    | ⟨0, _⟩ => [((), ⟨1, by decide⟩)]
    | ⟨1, _⟩ => [((), ⟨2, by decide⟩)]
    | ⟨2, _⟩ => [((), ⟨3, by decide⟩)]
    | ⟨3, _⟩ => [((), ⟨4, by decide⟩)]
    | ⟨4, _⟩ => [((), ⟨5, by decide⟩)]
    | ⟨5, _⟩ => []
  answer_terminal := by
    intro c a h
    fin_cases c <;> simp at h ⊢

/-- **Positive Control 3 (`posControl3_multi_round_suspended_then_answered`).**
A 5-step branch with per-rule allowance `b = 2`:
* Round 1: `suspended` at step 2 (NOT `exhausted`);
* Round 2: resumes at step 2 via `*` (zero recomputation), `suspended` at step 4;
* Round 3: resumes at step 4 via `*`, reaches step 5 and produces `answered [7] []`,
  lifted to genuine `RuleSyntax.Transition`! -/
theorem posControl3_multi_round_suspended_then_answered :
    let allowance : Unit → Nat := fun _ => 2
    let r1 := runRounds fiveStepSys allowance 1 (RoundState.init [⟨0, by decide⟩])
    let r2 := runRounds fiveStepSys allowance 2 (RoundState.init [⟨0, by decide⟩])
    let r3 := runRounds fiveStepSys allowance 3 (RoundState.init [⟨0, by decide⟩])
    verdictOf r1 = .suspended [.node ⟨2, by decide⟩] ∧
    verdictOf r1 ≠ .exhausted ∧
    verdictOf r2 = .suspended [.node ⟨4, by decide⟩] ∧
    verdictOf r3 = .answered [7] [] ∧
    ∃ w',
      Relation.ReflTransGen
        (RuleSyntax.Transition (contextual (schedSig Unit (Fin 6) Nat)) Nat
          (declarations (schedSig Unit (Fin 6) Nat))
          (schedProgram fiveStepSys allowance))
        (initialSchedState [⟨0, by decide⟩]) w' ∧
      CarriesBag w' {aIdle qNil qNil (ansCons 7 ansNil)} := by
  let allowance : Unit → Nat := fun _ => 2
  have hT1 : runTurn fiveStepSys allowance (.node 0) = .yielded [.node 2] := by
    rw [runTurn_unary_step fiveStepSys allowance rfl rfl (by decide : 0 < allowance ())]
    rw [runTurn_unary_step fiveStepSys (decBudget allowance ()) rfl rfl (by decide : 0 < decBudget allowance () ())]
    rw [runTurn_unary_suspend fiveStepSys (decBudget (decBudget allowance ()) ()) rfl rfl
      (by rfl : decBudget (decBudget allowance ()) () () = 0)]
    rfl
  have hT2 : runTurn fiveStepSys allowance (.node 2) = .yielded [.node 4] := by
    rw [runTurn_unary_step fiveStepSys allowance rfl rfl (by decide : 0 < allowance ())]
    rw [runTurn_unary_step fiveStepSys (decBudget allowance ()) rfl rfl (by decide : 0 < decBudget allowance () ())]
    rw [runTurn_unary_suspend fiveStepSys (decBudget (decBudget allowance ()) ()) rfl rfl
      (by rfl : decBudget (decBudget allowance ()) () () = 0)]
    rfl
  have hT3 : runTurn fiveStepSys allowance (.node 4) = .answered 7 := by
    rw [runTurn_unary_step fiveStepSys allowance rfl rfl (by decide : 0 < allowance ())]
    rw [runTurn_answer fiveStepSys (decBudget allowance ()) rfl]
  have hr1 : runRounds fiveStepSys allowance 1 (RoundState.init [0]) =
      ⟨[.node 2], []⟩ := by
    simp [runRounds, runRound, runRoundAux, RoundState.init, hT1]
  have hr2 : runRounds fiveStepSys allowance 2 (RoundState.init [0]) =
      ⟨[.node 4], []⟩ := by
    simp [runRounds, runRound, runRoundAux, RoundState.init, hT1, hT2]
  have hr3 : runRounds fiveStepSys allowance 3 (RoundState.init [0]) =
      ⟨[], [7]⟩ := by
    simp [runRounds, runRound, runRoundAux, RoundState.init, hT1, hT2, hT3]
  obtain ⟨w', hRun, hCarry⟩ := runRounds_to_ruleSyntax fiveStepSys allowance [0] 3
  rw [hr3] at hCarry
  refine ⟨?_, ?_, ?_, ?_, w', hRun, hCarry⟩
  · change verdictOf (runRounds fiveStepSys allowance 1 (RoundState.init [0])) = _
    rw [hr1]; rfl
  · change verdictOf (runRounds fiveStepSys allowance 1 (RoundState.init [0])) ≠ _
    rw [hr1]; intro h; cases h
  · change verdictOf (runRounds fiveStepSys allowance 2 (RoundState.init [0])) = _
    rw [hr2]; rfl
  · change verdictOf (runRounds fiveStepSys allowance 3 (RoundState.init [0])) = _
    rw [hr3]; rfl

end PosControl3

/-! ### Negative Control 1: Forward citation refused even when later line is valid -/

section NegControl1

/-- 2-line session where line 0 cites line 1 (`refs := [1]`), even though line 1 is a valid
0-premise axiom on its own! -/
def forwardCiteSession : List (SessionLine String Unit TwoPathRule Unit TwoPathClaim) :=
  [ .thm "earlyGoal" .goalClaim .rPath1 () [1] []
  , .thm "lateBase" .baseClaim .rBase () [] [] ]

/-- **Negative Control 1 (`negControl1_forward_citation_refused`).**
1. Line 1 (`lateBase`) IS accepted on its own as a 1-line session.
2. Yet `forwardCiteSession` NEVER reaches `aAccepted` in pure HO Reflective Transform and
   deterministically reaches `aRejected _ .forwardCite`! -/
theorem negControl1_forward_citation_refused :
    (∃ sc w1,
      Relation.ReflTransGen
        (RuleSyntax.Transition
          (contextual (sessionSig String Unit TwoPathRule Unit TwoPathClaim)) Nat
          (declarations (sessionSig String Unit TwoPathRule Unit TwoPathClaim))
          (sessionProgram twoPathPres1))
        (initialSessionState [.thm "lateBase" .baseClaim .rBase () [] []]) w1 ∧
      CarriesBag w1 {aAccepted (scLit sc)}) ∧
    (∀ finalScope w',
      ¬ (Relation.ReflTransGen
          (RuleSyntax.Transition
            (contextual (sessionSig String Unit TwoPathRule Unit TwoPathClaim)) Nat
            (declarations (sessionSig String Unit TwoPathRule Unit TwoPathClaim))
            (sessionProgram twoPathPres1))
          (initialSessionState forwardCiteSession) w' ∧
        CarriesBag w' {aAccepted (scLit finalScope)})) ∧
    (∃ w',
      Relation.ReflTransGen
        (RuleSyntax.Transition
          (contextual (sessionSig String Unit TwoPathRule Unit TwoPathClaim)) Nat
          (declarations (sessionSig String Unit TwoPathRule Unit TwoPathClaim))
          (sessionProgram twoPathPres1))
        (initialSessionState forwardCiteSession) w' ∧
      CarriesBag w' {aRejected (scLit SessionScope.empty) (rLit .forwardCite)}) := by
  have hAlone : SessionAccepted twoPathPres1 [.thm "lateBase" .baseClaim .rBase () [] []]
      ((SessionScope.empty (Name := String) (DefBody := Unit) (J := TwoPathClaim)).push (.thmEntry "lateBase" .baseClaim)) :=
    .cons (.thm rfl rfl (fun _ h => nomatch h) rfl rfl) (.nil _)
  obtain ⟨w1, hR1, hC1, _⟩ := (session_transform_adequate twoPathPres1 _ _).mpr hAlone
  have hNoAcc := session_no_forward_citation twoPathPres1 forwardCiteSession
    (i := 0) (by decide) rfl (j := 1) List.mem_cons_self (by decide)
  have hRejEval : evalLine twoPathPres1 (SessionScope.empty (Name := String) (DefBody := Unit) (J := TwoPathClaim))
      (.thm "earlyGoal" .goalClaim .rPath1 () [1] []) = .reject .forwardCite := rfl
  obtain ⟨w2, hR2, hC2, _⟩ :=
    rejected_session_reaches_rejected twoPathPres1 (pre := []) (suffix := [.thm "lateBase" .baseClaim .rBase () [] []])
      (.nil SessionScope.empty) hRejEval
  exact ⟨⟨_, w1, hR1, hC1⟩, hNoAcc, ⟨w2, hR2, hC2⟩⟩

end NegControl1

/-! ### Negative Control 2: Unrecognized rule / empty rule corpus stays unevaluated -/

section NegControl2

/-- **Negative Control 2 (`negControl2_unrecognized_stays_unevaluated`).**
Over `GSLTCalculus.Controls.emptyRuleCorpus` (empty rule table — every rule is unrecognized!),
running `corpus3LineSession`:
1. stays immediately terminal (unevaluated) in `aStep` (ZERO transitions enabled),
2. NEVER reaches `aAccepted` (zero false acceptance), AND
3. NEVER reaches `aRejected` (zero spurious `"refused"` conflation)!
The same holds for an incomplete `.unknown` session line even over a populated presentation. -/
theorem negControl2_unrecognized_stays_unevaluated :
    (∀ w', ¬ RuleSyntax.Transition
      (contextual (sessionSig String Unit RuleId (List Pattern) Pattern)) Nat
      (declarations (sessionSig String Unit RuleId (List Pattern) Pattern))
      (sessionProgram (gsltSessionPres emptyRuleCorpus))
      (initialSessionState corpus3LineSession) w') ∧
    (∀ finalScope w',
      ¬ (Relation.ReflTransGen
          (RuleSyntax.Transition
            (contextual (sessionSig String Unit RuleId (List Pattern) Pattern)) Nat
            (declarations (sessionSig String Unit RuleId (List Pattern) Pattern))
            (sessionProgram (gsltSessionPres emptyRuleCorpus)))
          (initialSessionState corpus3LineSession) w' ∧
        CarriesBag w' {aAccepted (scLit finalScope)})) ∧
    (∀ scRej reason w',
      ¬ (Relation.ReflTransGen
          (RuleSyntax.Transition
            (contextual (sessionSig String Unit RuleId (List Pattern) Pattern)) Nat
            (declarations (sessionSig String Unit RuleId (List Pattern) Pattern))
            (sessionProgram (gsltSessionPres emptyRuleCorpus)))
          (initialSessionState corpus3LineSession) w' ∧
        CarriesBag w' {aRejected (scLit scRej) (rLit reason)})) ∧
    (∀ finalScope w',
      ¬ (Relation.ReflTransGen
          (RuleSyntax.Transition
            (contextual (sessionSig String Unit TwoPathRule Unit TwoPathClaim)) Nat
            (declarations (sessionSig String Unit TwoPathRule Unit TwoPathClaim))
            (sessionProgram twoPathPres1))
          (initialSessionState [.unknown "unparsed-directive"]) w' ∧
        CarriesBag w' {aAccepted (scLit finalScope)})) ∧
    (∀ scRej reason w',
      ¬ (Relation.ReflTransGen
          (RuleSyntax.Transition
            (contextual (sessionSig String Unit TwoPathRule Unit TwoPathClaim)) Nat
            (declarations (sessionSig String Unit TwoPathRule Unit TwoPathClaim))
            (sessionProgram twoPathPres1))
          (initialSessionState [.unknown "unparsed-directive"]) w' ∧
        CarriesBag w' {aRejected (scLit scRej) (rLit reason)})) := by
  have hUnEmpty : evalLine (gsltSessionPres emptyRuleCorpus)
      (SessionScope.empty (Name := String) (DefBody := Unit) (J := Pattern))
      (.thm "edgeAB" (judgmentEdge theoryData aData bData) ⟨"edge"⟩ [theoryData, aData, bData] [] []) =
      .unevaluated := by
    simp [evalLine, gsltSessionPres, emptyRuleCorpus, emptyRuleCorpusDefinition,
      CalculusLanguageDef.lookupRule?]
  have hStayEmpty := unrecognized_session_stays_unevaluated (gsltSessionPres emptyRuleCorpus)
    (pre := []) (suffix := corpus3LineSession.tail) (.nil SessionScope.empty) hUnEmpty
  have hInitEmpty : CarriesBag (initialSessionState corpus3LineSession)
      {aStep (scLit SessionScope.empty)
        (lLit (.thm "edgeAB" (judgmentEdge theoryData aData bData) ⟨"edge"⟩ [theoryData, aData, bData] [] []))
        (sQuote (compileSession corpus3LineSession.tail))} := by
    simpa [initialSessionState, initialSessionAtom, corpus3LineSession, instScope_compileSession_cons] using
      carriesBag_initialState (aAccepted (scLit SessionScope.empty)) [initialSessionAtom corpus3LineSession]
  have hTermEmpty : ∀ w', ¬ RuleSyntax.Transition
      (contextual (sessionSig String Unit RuleId (List Pattern) Pattern)) Nat
      (declarations (sessionSig String Unit RuleId (List Pattern) Pattern))
      (sessionProgram (gsltSessionPres emptyRuleCorpus))
      (initialSessionState corpus3LineSession) w' :=
    (bisim_terminal_iff (sessionProgram_wellFormed (gsltSessionPres emptyRuleCorpus)) hInitEmpty).mpr
      (sessionStep_unevaluated_terminal (gsltSessionPres emptyRuleCorpus) hUnEmpty _)
  have hStayUnknown := unrecognized_session_stays_unevaluated twoPathPres1
    (pre := []) (suffix := []) (bad := .unknown "unparsed-directive")
    (.nil (SessionScope.empty (Name := String) (DefBody := Unit) (J := TwoPathClaim))) rfl
  exact ⟨hTermEmpty, hStayEmpty.2.1, hStayEmpty.2.2, hStayUnknown.2.1, hStayUnknown.2.2⟩

end NegControl2

/-! ### Negative Control 3: Zero allowance causes complete starvation -/

section NegControl3

/-- Simple 1-step system (`0 --()--> 1`, answering `9` at `1`). -/
def oneStepSys : SearchSystem Unit (Fin 2) Nat where
  isAnswer
    | ⟨1, _⟩ => some 9
    | _ => none
  nextSteps
    | ⟨0, _⟩ => [((), ⟨1, by decide⟩)]
    | ⟨1, _⟩ => []
  answer_terminal := by
    intro c a h
    fin_cases c <;> simp at h ⊢

/-- **Negative Control 3 (`negControl3_zero_allowance_starvation`).**
Even though `oneStepSys` has an answer `9` reachable in just 1 step, setting `allowance () = 0`
causes round-robin scheduling to make ZERO progress across EVERY round `k : Nat` (always
re-suspending at `0` with empty answers), proving why strict positivity `∀ r, 1 ≤ allowance r`
is strictly necessary for `resumable_round_robin_complete`. -/
theorem negControl3_zero_allowance_starvation :
    ReachesAnswerIn oneStepSys 1 ⟨0, by decide⟩ 9 ∧
    ∀ k : Nat,
      runRounds oneStepSys (fun _ => 0) k (RoundState.init [⟨0, by decide⟩]) =
        ⟨[.node ⟨0, by decide⟩], []⟩ ∧
      verdictOf (runRounds oneStepSys (fun _ => 0) k (RoundState.init [⟨0, by decide⟩])) =
        .suspended [.node ⟨0, by decide⟩] := by
  have hReach : ReachesAnswerIn oneStepSys 1 0 9 :=
    ⟨1, .step (r := ()) (c1 := 1) (by simp [oneStepSys]) (.refl _), rfl⟩
  have hTurn : runTurn oneStepSys (fun _ => 0) (.node 0) =
      .yielded [.node 0] :=
    runTurn_unary_suspend oneStepSys (fun _ => 0) rfl rfl rfl
  have hFixed : ∀ k : Nat,
      runRounds oneStepSys (fun _ => 0) k (RoundState.init [0]) =
        ⟨[.node 0], []⟩ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        have hStep : runRound oneStepSys (fun _ => 0) (RoundState.init [0]) =
            RoundState.init [0] := by
          simp [runRound, runRoundAux, RoundState.init, hTurn]
        simpa [runRounds, hStep] using ih
  exact ⟨hReach, fun k => ⟨hFixed k, by
    change verdictOf (runRounds oneStepSys (fun _ => 0) k (RoundState.init [0])) = _
    rw [hFixed k]; rfl⟩⟩

end NegControl3

end Controls

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.SessionScheduling
