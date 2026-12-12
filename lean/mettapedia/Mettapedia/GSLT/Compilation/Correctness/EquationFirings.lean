module

public import Mettapedia.GSLT.Compilation.Correctness.EquationPatterns
public import Mettapedia.GSLT.Compilation.Correctness.SyntacticCalls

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
open ScopedPatterns (Template Port Use outputPattern lowerAt build useBindings)
open EquationPatterns (Slot annotate collect instantiate shift)
open Hosting.Premises.CallReturn.Enumeration (bodyAnswers)

variable {size : Nat}

/-- The final bindings at all successful returns. -/
def finish (image : Image size) (depth : Nat) (tests : List Test) (initial : Bindings) : List Bindings :=
  (bodyAnswers (enumerate image depth)
    (CallFirings.visit perform tests initial fun _ final => .yield (.inr final))).filterMap Sum.getRight?

variable (env : Engine.RelationEnv) (lang : LanguageDef)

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
      ∃ ws, PremisesValid env lang sites initial ps ws final := by
  simp only [finish_exact, List.mem_map]
  constructor
  · rintro ⟨depth, ⟨ws, result⟩, seen, rfl⟩
    exact ⟨ws, premisesValid_of_mem_premisesAtUsing env lang
      (fun h => stepValid_of_mem_stepsAt env lang h) seen⟩
  · rintro ⟨ws, valid⟩
    exact ⟨Witness.depthList ws, (ws,final), mem_premisesAtUsing_of_premisesValid env lang
      (fun h d => mem_stepsAt_of_stepValid env lang h d) valid
      (Witness.depthList_le_iff.mp le_rfl), rfl⟩

inductive Reading where
  | disabled
  | ordinary (left : Template Port) (tests : List Test) (right : Template Use)
  | scoped (left : Template Slot) (tests : List Test) (right : Template Slot)

def ordinary (r : RewriteRule) : Reading :=
  let sites := captureSitesOf r.left r.premises
  .ordinary (outputPattern r.left) (testsAt sites r.premises) (lowerAt (shift sites) [] 0 r.right)

def declared (r : RewriteRule) (spec : RuleBindingSpec) : Reading :=
  .scoped (lowerAt (annotate r spec .left) [] 0 r.left)
    (testsAt (closedSites r.premises) r.premises) (lowerAt (annotate r spec .right) [] 0 r.right)

def orient (e : Equation) (dir : Orientation) : Reading :=
  let r := orientedRule e dir
  if readsRaw e then
    if readsOriented e dir then ordinary r else .disabled
  else
    match r.bindings with
    | none => .disabled
    | some spec => if RuleBinding.admittedFor r spec then declared r spec else .disabled

def fire (image : Image size) (depth ambient : Nat) (source : Pattern) : Reading → List Pattern
  | .disabled => []
  | .ordinary left tests right =>
    (ScopedPatterns.run left source).flatMap fun initial =>
      (finish image depth tests initial).filterMap fun final => build (useBindings final) right
  | .scoped left tests right =>
    if source.isWellScopedAt ambient then
      (collect ambient [] left source).flatMap fun captured =>
        let assignments := if tests.isEmpty then [captured] else
          (finish image depth tests (closedRoot captured)).map (extendClosed ambient captured)
        (assignments.filterMap (instantiate right ambient)).filter fun t => t.isWellScopedAt ambient
    else []

def Fires (image : Image size) (reading : Reading) (ambient : Nat) (s t : Pattern) : Prop :=
  ∃ depth, t ∈ fire image depth ambient s reading

theorem ordinary_iff (r : RewriteRule) (ambient : Nat) (s t : Pattern) :
    Fires (translate env lang) (ordinary r) ambient s t ↔
      ∃ initial ∈ matchPattern r.left s, ∃ final ws,
        PremisesValid env lang (captureSitesOf r.left r.premises) initial r.premises ws final ∧
        applyBindingsScoped (captureSitesOf r.left r.premises) final 0 r.right = t := by
  simp only [Fires, ordinary, fire, ScopedPatterns.output_exact, List.mem_flatMap, List.mem_filterMap,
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
  simp only [Fires, declared, fire, nil, testsAt, List.map_nil, List.isEmpty_nil, ite_true]
  by_cases good : s.isWellScopedAt ambient = true
  · simp [good, EquationPatterns.captures_exact, EquationPatterns.instantiate_exact]
    exact ⟨fun ⟨a, m, eq, gt⟩ => ⟨gt, a, m, eq⟩, fun ⟨gt, a, m, eq⟩ => ⟨a, m, eq, gt⟩⟩
  · simp [good]

theorem conditional (r : RewriteRule) (spec : RuleBindingSpec) (ne : r.premises ≠ [])
    (ambient : Nat) (s t : Pattern) :
    Fires (translate env lang) (declared r spec) ambient s t ↔
      s.isWellScopedAt ambient = true ∧ t.isWellScopedAt ambient = true ∧
        ∃ captured ∈ matchRuleAt r spec ambient s, ∃ final ws,
          PremisesValid env lang (closedSites r.premises) (closedRoot captured) r.premises ws final ∧
          reduct? r spec ambient (extendClosed ambient captured final) = some t := by
  have someTest : (testsAt (closedSites r.premises) r.premises).isEmpty = false := by
    simp [testsAt, ne]
  simp only [Fires, declared, fire, someTest, Bool.false_eq_true, ite_false]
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
  simp only [nonraw, Bool.false_eq_true, ite_false, DeclaredPremised]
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

def declare (e : Equation) : Law := ⟨orient e .forward, orient e .reverse⟩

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
