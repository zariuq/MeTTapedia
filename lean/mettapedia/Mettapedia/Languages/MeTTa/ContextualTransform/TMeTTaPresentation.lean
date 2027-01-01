module

public import Mettapedia.GSLT.Compilation.Correctness.ScopedContexts
public import Mettapedia.OSLF.MeTTaIL.LanguageDefDSL
public meta import Mettapedia.OSLF.MeTTaIL.LanguageDefDSL

/-!
# Invocation as a scoped language declaration

The relation supplies all visible opened equations, independently of
the request. Its middle column holds the occurrence identity. Matching
the first column and capturing the body belong to the declaration.
Definitions remain data, so a change of view leaves the rule untouched.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTa.Presentation

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Mettapedia.GSLT.Compilation.Correctness

def call (q : Pattern) := Pattern.apply "Call" [q]
def enter (i b : Pattern) := Pattern.apply "Enter" [i, b]
def columns : List Pattern := [.fvar "q", .fvar "i", .fvar "b"]
def premise := Premise.relationQuery "VisibleEquation" columns
def invoke : RewriteRule :=
  ⟨"Invoke", [], [premise], call (.fvar "q"), enter (.fvar "i") (.fvar "b"), none⟩

/-- Root rewriting immediately activates a selected body. More general
strategies can stop at Enter to observe the body as syntax. -/
def activate : RewriteRule :=
  ⟨"Activate", [], [], enter (.fvar "i") (.fvar "b"), call (.fvar "b"), none⟩

open LanguageDefDSL in
def language : LanguageDef.Source :=
  languageDef! {
    name : "TMeTTaInvocation"
    types {
      Atom
      Site
      Computation
    }
    terms {
      Call . q:Atom |- "call(" q ")" : Computation;
      Enter . i:Site, b:Atom |- "enter(" i "," b ")" : Computation;
    }
    equations {}
    rewrites {
      Invoke . | VisibleEquation(q, i, b) |- (Call q) ~> (Enter i b);
      Activate . |- (Enter i b) ~> (Call b);
    }
  }

theorem rules : language.rewrites = [invoke, activate] := by rfl

structure Entry where
  head : Pattern
  site : Pattern
  code : Pattern

def Entry.fields (e : Entry) := [e.head, e.site, e.code]

def visible (entries : List Entry) : Engine.RelationEnv where
  tuples name _ := if name = "VisibleEquation" then entries.map Entry.fields else []

def seed (q : Pattern) : Bindings := [("q", q)]
def reply (q i b : Pattern) : Bindings := [("b", b), ("i", i), ("q", q)]

abbrev frame := Inputs.schematic.start invoke

set_option maxRecDepth 3500 in
theorem initial (q : Pattern) :
    Inputs.schematic.matchLeft invoke (call q) = [seed q] := by
  change [seed (Substitution.liftBVars 0 0 q)] = _
  rw [Substitution.liftBVars_zero]

set_option maxRecDepth 3500 in
theorem finish (q i b : Pattern) :
    ruleReduct? invoke (reply q i b) .schematic = some (enter i b) := by
  change some (enter (Substitution.liftBVars 0 0 i) (Substitution.liftBVars 0 0 b)) = _
  rw [Substitution.liftBVars_zero, Substitution.liftBVars_zero]

set_option maxRecDepth 3500 in
theorem offered (entries : List Entry) (q : Pattern) :
    Guard.provided (some frame) (visible entries) language (seed q) "VisibleEquation" columns =
      entries.map Entry.fields := by
  rfl

set_option maxRecDepth 3500 in
theorem receive (e : Entry) (q : Pattern) :
    (Guard.accept (some frame) (seed q) columns e.fields).filterMap (mergeBindings (seed q)) =
      if Frame.agrees e.head q then [reply q e.site e.code] else [] := by
  have eq : frame.receive (seed q) 0 (.fvar "q") e.head =
      (if Frame.agrees e.head q then [[]] else []) := by
    change (if Frame.agrees e.head (Substitution.liftBVars 0 0 q) then _ else _) = _
    rw [Substitution.liftBVars_zero]
  simp only [Guard.accept, columns, Entry.fields, Frame.readFields, eq]
  split <;> try rfl
  change [reply q (Substitution.liftBVars 0 0 e.site) (Substitution.liftBVars 0 0 e.code)] = _
  rw [Substitution.liftBVars_zero, Substitution.liftBVars_zero]

def replies (entries : List Entry) (q : Pattern) :=
  Guard.observe (some frame) (visible entries) language (seed q) premise

/-- Even before forgetting multiplicity by passing to membership, the
premise gives one reply per matching occurrence in the visible order. -/
theorem replies_eq (entries : List Entry) (q : Pattern) :
    replies entries q =
      (entries.filter fun e => Frame.agrees e.head q).map fun e => reply q e.site e.code := by
  unfold replies premise
  rw [Guard.read_query, Guard.query, offered]
  induction entries with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons, List.flatMap_cons, receive, ih, List.filter_cons]
    split <;> simp

def witness (q i b : Pattern) : Witness :=
  .rule 0 (seed q) [.base (reply q i b)]

theorem valid (entries : List Entry) (q t : Pattern) (w : Witness) :
    StepValid (visible entries) language (call q) w t ↔
      ∃ e ∈ entries, Pattern.AlphaEquiv e.head q ∧
        w = witness q e.site e.code ∧ t = enter e.site e.code := by
  constructor
  · intro step
    cases step with
    | @rule _ _ index r initialBs final children atRule ok premises made =>
      rw [rules] at atRule
      cases index with
      | succ i =>
        cases i with
        | succ => simp at atRule
        | zero =>
          have same : r = activate := by simpa [eq_comm] using atRule
          subst r
          change initialBs ∈ ([] : List Bindings) at ok
          contradiction
      | zero =>
        have same : r = invoke := by simpa [eq_comm] using atRule
        subst r
        rw [initial, List.mem_singleton] at ok
        subst initialBs
        change PremisesValid _ _ _ _ [premise] _ _ at premises
        cases premises with
        | cons p tail =>
          cases tail
          cases p with
          | base _ h =>
            change _ ∈ replies entries q at h
            rw [replies_eq] at h
            obtain ⟨e, mem, rfl⟩ := List.mem_map.mp h
            rw [finish] at made
            exact ⟨e, (List.mem_filter.mp mem).1,
              Frame.agrees_iff.mp (List.mem_filter.mp mem).2, rfl, (Option.some.inj made).symm⟩
          | step endpoints => cases endpoints
  · rintro ⟨e, mem, eq, rfl, rfl⟩
    refine StepValid.rule (rule := invoke) (final := reply q e.site e.code)
      (by rw [rules]; rfl) (by rw [initial]; simp) ?_ (finish ..)
    apply PremisesValid.cons (middle := reply q e.site e.code) _ (PremisesValid.nil _)
    apply PremiseValid.base (by rfl)
    change _ ∈ replies entries q
    rw [replies_eq]
    exact List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨mem, Frame.agrees_iff.mpr eq⟩, rfl⟩

/-- A fixed invocation instruction, with visible definitions provided as data.
The choice of decomposition into evaluation contexts does not affect the
answer. A generated witness also determines the invoked site and body. -/
theorem fires_iff (entries : List Entry) (select : Nat → Bool) (q t : Pattern) (w : Witness) :
    ScopedContexts.fires .presentation select (ScopedContexts.compile (visible entries) language)
      (call q) w t ↔ ∃ e ∈ entries, Pattern.AlphaEquiv e.head q ∧
        w = witness q e.site e.code ∧ t = enter e.site e.code :=
  (ScopedContexts.fires_iff ..).trans (valid entries q t w)

def opened (i b : Pattern) : Bindings := [("b", b), ("i", i)]

theorem opened_eq (i b : Pattern) :
    Inputs.schematic.matchLeft activate (enter i b) = [opened i b] := by
  change [opened (Substitution.liftBVars 0 0 i) (Substitution.liftBVars 0 0 b)] = _
  rw [Substitution.liftBVars_zero, Substitution.liftBVars_zero]

theorem activate_body (i b : Pattern) :
    ruleReduct? activate (opened i b) .schematic = some (call b) := by
  change some (call (Substitution.liftBVars 0 0 b)) = _
  rw [Substitution.liftBVars_zero]

/-- Exactly one activation is possible, independently of any intervening
edits to the definition table. The new call may see those edits. -/
theorem activation_iff (entries : List Entry) (select : Nat → Bool) (i b t : Pattern) (w : Witness) :
    ScopedContexts.fires .presentation select (ScopedContexts.compile (visible entries) language)
      (enter i b) w t ↔ w = .rule 1 (opened i b) [] ∧ t = call b := by
  rw [ScopedContexts.fires_iff]
  change StepValid _ _ _ _ _ ↔ _
  constructor
  · intro step
    cases step with
    | @rule _ _ index r initialBs final children atRule ok premises made =>
      rw [rules] at atRule
      match index with
      | 0 =>
        have same : r = invoke := by simpa [eq_comm] using atRule
        subst r
        change initialBs ∈ ([] : List Bindings) at ok
        contradiction
      | 1 =>
        have same : r = activate := by simpa [eq_comm] using atRule
        subst r
        rw [opened_eq, List.mem_singleton] at ok
        subst initialBs
        change PremisesValid _ _ _ _ [] _ _ at premises
        cases premises
        rw [activate_body] at made
        exact ⟨rfl, (Option.some.inj made).symm⟩
      | _ + 2 => simp at atRule
  · rintro ⟨rfl,rfl⟩
    exact StepValid.rule (rule := activate) (by rw [rules]; rfl)
      (by rw [opened_eq]; simp) (PremisesValid.nil _) (activate_body ..)

end Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTa.Presentation
