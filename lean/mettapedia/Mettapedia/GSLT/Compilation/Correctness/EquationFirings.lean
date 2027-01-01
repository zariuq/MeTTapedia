module

public import Mettapedia.GSLT.Compilation.Correctness.EquationPatterns
public import Mettapedia.GSLT.Compilation.Correctness.SyntacticCalls
public import Mettapedia.GSLT.Compilation.Correctness.RequestInputs

/-!
# Equation instances by scoped calls

A declaration has two readings. Either can be unavailable for matching,
without removing the converse of a successful instance from conversion.
Conditional instances run their compiled tests using the same provider,
matcher and recursive call instructions as ordinary rewrites.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.EquationFirings

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open ScopedEquationExecution (Orientation orientedRule)
open Mettapedia.GSLT.LanguageDef.EquationSemantics (closedRoot extendClosed DerivedInstance)
open ScopedPremiseCorrespondence
open ScopedPremiseCorrespondence.ToTransform
open ScopedPatterns (Template Port outputPattern lowerAt build useBindings)
open ContextualMatching (Site locate)
open EquationPatterns (collect instantiate shift)
open Hosting.Premises.CallReturn.Enumeration (bodyAnswers)

variable {size : Nat}

/-- The final bindings at all successful returns. -/
def finish (image : Image size) (depth : Nat) (tests : List Test) (initial : Bindings) : List Bindings :=
  (bodyAnswers (enumerate image depth)
    (CallFirings.visit perform tests initial fun _ final => .yield (.inr final))).filterMap Sum.getRight?

variable (env : Engine.RelationEnv) (lang : LanguageDef.Source)

def testsAt (sites : Pattern) (ps : List Premise) := ps.map (test sites)

theorem finish_exact (depth : Nat) (sites : Pattern) (ps : List Premise) (initial : Bindings) :
    finish (translate env lang) depth (testsAt sites ps) initial =
      (premisesAtUsing env lang (stepsAt env lang depth) sites initial ps).map Prod.snd := by
  rw [finish, enumerate_eq_replies, testsAt, visit_tests,
    readPremises_answers env lang depth (replies_eq_stepsAt env lang depth)]
  simp only [bodyAnswers, ← List.map_eq_flatMap, List.filterMap_map]
  induction premisesAtUsing env lang (stepsAt env lang depth) sites initial ps with
  | nil => rfl
  | cons pair tail ih => cases pair; simp [ih]

theorem finish_iff (sites : Pattern) (ps : List Premise) (initial final : Bindings) :
    (∃ depth, final ∈ finish (translate env lang) depth (testsAt sites ps) initial) ↔
      ∃ ws, Fixed.PremisesValid env lang sites initial ps ws final := by
  simp only [finish_exact, List.mem_map]
  constructor
  · rintro ⟨depth, ⟨ws, result⟩, seen, rfl⟩
    exact ⟨ws, premisesValid_of_mem_premisesAtUsing env lang
      (fun h => stepValid_of_mem_stepsAt env lang h) seen⟩
  · rintro ⟨ws, valid⟩
    exact ⟨Witness.depthList ws, (ws,final), mem_premisesAtUsing_of_premisesValid env lang
      (fun h d => mem_stepsAt_of_stepValid env lang h d) valid
      (Witness.depthList_le_iff.mp le_rfl), rfl⟩

/-- An orientation over an explicitly scoped assignment checks both
ends in the ambient context. Capture-only laws act directly on open terms. -/
inductive Domain where
  | openTerm
  | inContext

def Domain.accepts : Domain → Nat → Pattern → Bool
  | .openTerm, _, _ => true
  | .inContext, n, t => t.isWellScopedAt n

inductive Reading where
  | disabled
  | rule (domain : Domain) (code : ToTransform.Code)
  | scoped (input : Inputs) (spec : RuleBindingSpec) (left : Template Site)
      (tests : List Test) (right : Template Site)

/-- A raw equation does no scope movement at the match. The
comparison of repeated values is still that of the reading. -/
def ordinaryMatcher (mode : Inputs) (p : Pattern) : ScopedPatterns.Matcher :=
  match mode with
  | .literal => outputPattern p
  | .schematic => ⟨.schematic,lowerAt (ScopedPatterns.backTo p) [] 0 p⟩

theorem ordinary_match (mode : Inputs) (p value : Pattern) :
    ScopedPatterns.run (ordinaryMatcher mode p) value = EquationClosure.ordinary mode p value := by
  cases mode with
  | literal => exact ScopedPatterns.output_exact _ _
  | schematic =>
    apply ScopedPatterns.runWith_lower (ScopedPatterns.backTo p)
      (Inputs.atBinding p) Frame.agrees (fun _ _ _ => rfl)
    intro x path d t
    simp only [ScopedPatterns.backTo,Inputs.atBinding,moveBVars]
    split <;> rfl

/-- Each orientation retains the same input telescope as a rewrite.
At fixed inputs the right side is known to keep every capture. A
schematic result may have to leave a binder and must be checked. -/
def ordinary (r : RewriteRule) (mode : Inputs := .literal) : Reading :=
  let sites := mode.sitesOf r.left r.premises
  let action := match mode with
    | .literal => shift sites
    | .schematic => ScopedPatterns.moved sites
  .rule .openTerm ⟨ordinaryMatcher mode r.left, RequestInputs.tests mode (mode.start r) r.premises,
    .move (lowerAt action [] 0 r.right)⟩

def declared (r : RewriteRule) (spec : RuleBindingSpec) (mode : Inputs := .literal) : Reading :=
  .scoped mode spec (lowerAt (locate r spec .left) [] 0 r.left)
    (RequestInputs.tests mode (EquationClosure.guardFrame mode r spec) r.premises) (lowerAt (locate r spec .right) [] 0 r.right)

def orient (e : Equation) (dir : Orientation) (mode : Inputs := .literal) : Reading :=
  let r := orientedRule e dir
  if readsRaw e then
    if EquationClosure.usable mode e dir then ordinary r mode else .disabled
  else if EquationClosure.needsAssignment mode r then
    .rule .inContext (RequestInputs.encode mode r)
  else
    match r.bindings with
    | none => .disabled
    | some spec => if RuleBinding.admittedFor r spec then declared r spec mode else .disabled

theorem fixed_tests (sites : Pattern) (ps : List Premise) :
    RequestInputs.tests .literal ⟨sites,none,0⟩ ps = testsAt sites ps :=
  RequestInputs.fixed_tests sites ps

def fire (image : Image size) (depth ambient : Nat) (source : Pattern) : Reading → List Pattern
  | .disabled => []
  | .rule domain code =>
    if domain.accepts ambient source then
      (ScopedPatterns.run code.left source).flatMap fun initial =>
        ((finish image depth code.tests initial).filterMap
          (ScopedPatterns.emit code.right)).filter (domain.accepts ambient)
    else []
  | .scoped input spec left tests right =>
    if source.isWellScopedAt ambient then
      (collect input ambient [] left source).flatMap fun captured =>
        let assignments := if tests.isEmpty then [captured] else
          (finish image depth tests (EquationClosure.arguments input captured)).filterMap
            (EquationClosure.reconcile input spec ambient captured)
        (assignments.filterMap (instantiate right ambient)).filter fun t => t.isWellScopedAt ambient
    else []

def Fires (image : Image size) (reading : Reading) (ambient : Nat) (s t : Pattern) : Prop :=
  ∃ depth, t ∈ fire image depth ambient s reading

theorem ordinary_iff (r : RewriteRule) (ambient : Nat) (s t : Pattern) :
    Fires (translate env lang) (ordinary r) ambient s t ↔
      ∃ initial ∈ matchPattern r.left s, ∃ final ws,
        Fixed.PremisesValid env lang (captureSitesOf r.left r.premises) initial r.premises ws final ∧
        applyBindingsScoped (captureSitesOf r.left r.premises) final 0 r.right = t := by
  simp only [Fires, ordinary, Inputs.start, fixed_tests, Inputs.sitesOf, fire, Domain.accepts,ite_true,List.mem_filter, and_true,ScopedPatterns.emit, ordinary_match, EquationClosure.ordinary, List.mem_flatMap, List.mem_filterMap,
    EquationPatterns.build_shift, Option.some.injEq]
  constructor
  · rintro ⟨depth, initial, seen, final, finished, rfl⟩
    obtain ⟨ws, valid⟩ := (finish_iff env lang _ _ _ _).mp ⟨depth, finished⟩
    exact ⟨initial, seen, final, ws, valid, rfl⟩
  · rintro ⟨initial, seen, final, ws, valid, rfl⟩
    obtain ⟨depth, finished⟩ := (finish_iff env lang _ _ _ _).mpr ⟨ws, valid⟩
    exact ⟨depth, initial, seen, final, finished, rfl⟩

open ScopedRuleMatching (matchRuleAt reduct?)

theorem unconditional (r : RewriteRule) (spec : RuleBindingSpec) (nil : r.premises = [])
    (ambient : Nat) (s t : Pattern) :
    Fires (translate env lang) (declared r spec) ambient s t ↔
      s.isWellScopedAt ambient = true ∧ t.isWellScopedAt ambient = true ∧
        ∃ captured ∈ matchRuleAt r spec ambient s, reduct? r spec ambient captured = some t := by
  simp only [Fires, declared, fire, nil, RequestInputs.tests, List.isEmpty_nil, ite_true]
  by_cases good : s.isWellScopedAt ambient = true
  · simp [good, EquationPatterns.captures_exact, EquationPatterns.instantiate_exact]
    exact ⟨fun ⟨a, m, eq, gt⟩ => ⟨gt, a, m, eq⟩, fun ⟨gt, a, m, eq⟩ => ⟨a, m, eq, gt⟩⟩
  · simp [good]

theorem conditional (r : RewriteRule) (spec : RuleBindingSpec) (ne : r.premises ≠ [])
    (ambient : Nat) (s t : Pattern) :
    Fires (translate env lang) (declared r spec) ambient s t ↔
      s.isWellScopedAt ambient = true ∧ t.isWellScopedAt ambient = true ∧
        ∃ captured ∈ matchRuleAt r spec ambient s, ∃ final ws,
          Fixed.PremisesValid env lang (closedSites r.premises) (closedRoot captured) r.premises ws final ∧
          reduct? r spec ambient (extendClosed ambient captured final) = some t := by
  have someTest : (testsAt (closedSites r.premises) r.premises).isEmpty = false := by
    simp [testsAt, ne]
  simp only [Fires, declared, fire, EquationClosure.guardFrame, EquationClosure.arguments, fixed_tests, show Inputs.literal.sitesOf (.apply "" []) = closedSites from rfl,
    someTest, Bool.false_eq_true, ite_false,
    show ∀ a : ScopedRuleMatching.Assignment, EquationClosure.reconcile .literal spec ambient a =
        Option.some ∘ extendClosed ambient a from fun _ => rfl, List.filterMap_eq_map]
  split
  next ok =>
    simp only [ok, true_and, EquationPatterns.captures_exact, List.mem_flatMap, List.mem_filter,
      List.mem_filterMap, List.mem_map, EquationPatterns.instantiate_exact]
    constructor
    · rintro ⟨depth, captured, seen, ⟨_, ⟨final, finished, rfl⟩, reduced⟩, fits⟩
      obtain ⟨ws, valid⟩ := (finish_iff env lang _ _ _ _).mp ⟨depth, finished⟩
      exact ⟨fits, captured, seen, final, ws, valid, reduced⟩
    · rintro ⟨fits, captured, seen, final, ws, valid, reduced⟩
      obtain ⟨depth, finished⟩ := (finish_iff env lang _ _ _ _).mpr ⟨ws, valid⟩
      exact ⟨depth, captured, seen, ⟨_, ⟨final, finished, rfl⟩, reduced⟩, fits⟩
  next bad => simp [bad]

theorem same_premises (e : Equation) (dir : Orientation) :
    (orientedRule e dir).premises = e.premises := by cases dir <;> rfl

theorem declared_iff (e : Equation) (dir : Orientation) (nonraw : readsRaw e = false)
    (ambient : Nat) (s t : Pattern) :
    Fires (translate env lang) (orient e dir) ambient s t ↔
      t ∈ ScopedEquationExecution.applyEquationAt lang ambient e dir s ∨
      (e.premises ≠ [] ∧ ∃ ws, DeclaredPremised env lang e dir ambient ws s t) := by
  rw [ScopedEquationExecution.mem_applyEquationAt_iff, orient]
  simp only [nonraw, EquationClosure.needsAssignment_literal, Bool.false_eq_true, ite_false, DeclaredPremised]
  cases decl : (orientedRule e dir).bindings with
  | none => simp [Fires, fire]
  | some spec =>
    by_cases ok : RuleBinding.admittedFor (orientedRule e dir) spec = true
    · simp only [ok, ite_true]
      by_cases empty : e.premises = []
      · rw [unconditional env lang _ _ ((same_premises e dir).trans empty)]
        simp [empty, ok]
      · have ne : (orientedRule e dir).premises ≠ [] := by rwa [same_premises]
        rw [conditional env lang _ _ ne, same_premises]
        simp only [empty, false_and, false_or, Option.some.injEq]
        constructor
        · rintro ⟨gs, gt, cap, matched, final, ws, valid, reduced⟩
          exact ⟨empty, ws, spec, cap, final, rfl, ok, gs, matched, valid, reduced, gt⟩
        · rintro ⟨_, ws, _, cap, final, rfl, _, gs, matched, valid, reduced, gt⟩
          exact ⟨gs, gt, cap, matched, final, ws, valid, reduced⟩
    · simp [ok, Fires, fire]

theorem ordinary_read (e : Equation) (dir : Orientation) (read : readsOriented e dir = true) :
    orient e dir = ordinary (orientedRule e dir) := by
  simp [orient, read, readsOriented_parts read |>.1, readsRaw]

/-- The order of declared equations is retained. The converse of an
instance is a direction of travel, separate from the choice of matcher. -/
structure Law where
  forward : Reading
  reverse : Reading

def Law.atSide (law : Law) : Orientation → Reading
  | .forward => law.forward
  | .reverse => law.reverse

def declareWith (mode : Inputs) (e : Equation) : Law :=
  ⟨orient e .forward mode, orient e .reverse mode⟩

theorem atSide_declareWith (mode : Inputs) (e : Equation) (dir : Orientation) :
    (declareWith mode e).atSide dir = orient e dir mode := by cases dir <;> rfl

def declare := declareWith .literal

theorem atSide_declare (e : Equation) (dir : Orientation) :
    (declare e).atSide dir = orient e dir := by cases dir <;> rfl

def Instance (image : Image size) (laws : List Law) (s t : Pattern) : Prop :=
  ∃ law ∈ laws, ∃ dir ambient, Fires image (law.atSide dir) ambient s t

theorem instance_iff (s t : Pattern) :
    Instance (translate env lang) (lang.equations.map declare) s t ↔ AuthoredEquation env lang s t := by
  constructor
  · rintro ⟨law, member, dir, ambient, found⟩
    obtain ⟨e, given, rfl⟩ := List.mem_map.mp member
    rw [atSide_declare] at found
    cases raw : readsRaw e with
    | false =>
      rcases (declared_iff env lang e dir raw ambient s t).mp found with h | ⟨ne, ws, h⟩
      · exact .declared given raw h
      · exact .premised given raw ne h
    | true =>
      by_cases read : readsOriented e dir = true
      · rw [ordinary_read e dir read, ordinary_iff] at found
        obtain ⟨bs, matched, final, ws, valid, rfl⟩ := found
        cases dir with
        | forward => exact .forward given read matched valid
        | reverse => exact .reverse given read matched valid
      · simp [orient, raw, read, Fires, fire] at found
  · intro step
    cases step with
    | @forward e source initial final ws given read matched valid =>
      refine ⟨declare e, List.mem_map.mpr ⟨e, given, rfl⟩, .forward, 0, ?_⟩
      rw [atSide_declare, ordinary_read e _ read, ordinary_iff]
      exact ⟨initial, matched, final, ws, valid, rfl⟩
    | @reverse e source initial final ws given read matched valid =>
      refine ⟨declare e, List.mem_map.mpr ⟨e, given, rfl⟩, .reverse, 0, ?_⟩
      rw [atSide_declare, ordinary_read e _ read, ordinary_iff]
      exact ⟨initial, matched, final, ws, valid, rfl⟩
    | @declared e dir ambient _ _ given raw member =>
      refine ⟨declare e, List.mem_map.mpr ⟨e, given, rfl⟩, dir, ambient, ?_⟩
      rw [atSide_declare, declared_iff env lang _ _ raw]
      exact .inl member
    | @premised e dir ambient ws _ _ given raw ne valid =>
      refine ⟨declare e, List.mem_map.mpr ⟨e, given, rfl⟩, dir, ambient, ?_⟩
      rw [atSide_declare, declared_iff env lang _ _ raw]
      exact .inr ⟨ne, ws, valid⟩

#print axioms finish_iff
#print axioms instance_iff

end Mettapedia.GSLT.Compilation.Correctness.EquationFirings
