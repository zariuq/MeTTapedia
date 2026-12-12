module

public import Mettapedia.Machines.TIsa.Derivation.Conditions.Enumeration
public import Mettapedia.Machines.TIsa.Derivation.Conditions.StepAdequacy
public import Mettapedia.Machines.TIsa.Derivation.FirstOrderTerms
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ComputedConditions.GraphRelations
public import Mettapedia.GSLT.Contracts.OccurrenceExecution

/-!
# The machine on rows, against a Transform program with relation conditions

A Transform program of rules with relation conditions (`program R rules`) is a program of the step
theory: every rule specialized at points of the graph of the relations `R`. This module runs such
rules on the machine of `Conditions.Machine` and proves that its firings are exactly the program's
steps.

* **Rows** (`matcher`, `semantics`): patterns are rows with unknowns, values are ground rows, and
  matching and instantiation are the first-order matcher's, through the bijection between ground rows
  and ground first-order terms (`toGround`, `ofGround`). Its laws over the step theory's first-order
  action are `semantics`.
* **Answers** (`answers list`): a condition asks for the row of its function's table
  (`ComputedConditions.rows`); the values offered at bindings are a parameter, `list`. Sound answers
  offer only rows of the relations' graph; complete answers lose none at the bindings a rule reaches
  (`Conditions.Sound`, `Conditions.CompleteAt`). The rows of the graph are values (`ground`).
* **Range restriction** (`rangeRestricted`): a rule with conditions that is range restricted in the
  step theory's sense (`RangeRestrictedWith`) and has no collect pattern instantiates all its other
  terms on the machine after its premises and conditions.
* **The bridge**: a store reads as the bag of its values (`bagOf`). From a state that reads as that
  bag, every machine firing is one step of the program to a state that reads as the published bag
  (`theory_step_of_fires`, sound answers), and every step of the program is one machine firing
  (`fires_of_theory_step`, answers complete at the store).
* **Reports** (`reports_iff`): along the runs of the machine as a system of stores
  (`machineSystem`), from a store whose bag the start state reads as, every demand reports the same
  answers on both sides, provided the answers are sound and complete at every store the machine
  reaches.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.Conditions.Rows

open Mettapedia.Logic.LP
open Mettapedia.GSLT
open Mettapedia.GSLT.IndexedOperational (ExecutionPath)
open Mettapedia.GSLT.Contracts.OccurrenceExecution
  (MatchingSteps readCompleted reports reports_congr nodes realize_nodes reflect_nodes)
open Mettapedia.GSLT.Contracts.OccurrenceObservers (Demand Result Trace)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.OneFrame (Terms frames ext)
open RuleSyntax.Presentation.Schematic (rowSig RowConstant RowFunction toTerm toTerm_injective
  applyTerm_toTerm head tail body fin_app fin_code args2 args1 SState written isGuard)
open RuleSyntax.ComputedConditions (Condition RuleWithCondition Relations relationGraph rows groundRow
  specialized programSystem DeterminedPositive relations_fragment makesDetermined_of_writes
  readsBag_backward_determined readsBag_forward_determined mem_vars_callRow)
open RuleSyntax.Machines (Reads ReadsBag)
open NamesOnTheStep (Expr)

/-- Rows with unknowns. -/
local notation "RTm" => RuleSyntax.Presentation.Schematic.Tm

/-! ## Ground rows as ground terms -/

/-- **A ground row as a ground first-order term** of the signature of rows. -/
def toGround : Expr → GroundTerm rowSig
  | .sym k => .const (.sym k)
  | .app f a => .app .app ![toGround f, toGround a]
  | .name n => .const (.name n)
  | .code e => .app .code ![toGround e]

/-- **A ground first-order term of the signature of rows as a ground row.** -/
def ofGround : GroundTerm rowSig → Expr
  | .const (.sym k) => .sym k
  | .const (.name n) => .name n
  | .app .app ts => .app (ofGround (ts head)) (ofGround (ts tail))
  | .app .code ts => .code (ofGround (ts body))

theorem toGround_toTerm : ∀ e : Expr, (toGround e).toTerm = toTerm e
  | .sym _ => rfl
  | .app f a => by
      show Term.app RowFunction.app (fun i => (![toGround f, toGround a] i).toTerm) =
        Term.app RowFunction.app (args2 (toTerm f) (toTerm a))
      congr 1
      funext i
      rcases fin_app i with rfl | rfl
      · exact toGround_toTerm f
      · exact toGround_toTerm a
  | .name _ => rfl
  | .code e => by
      show Term.app RowFunction.code (fun i => (![toGround e] i).toTerm) =
        Term.app RowFunction.code (args1 (toTerm e))
      congr 1
      funext i
      rw [fin_code i]
      exact toGround_toTerm e

theorem toTerm_ofGround : ∀ g : GroundTerm rowSig, toTerm (ofGround g) = g.toTerm
  | .const (.sym _) => rfl
  | .const (.name _) => rfl
  | .app .app ts => by
      show Term.app RowFunction.app (args2 (toTerm (ofGround (ts head))) (toTerm (ofGround (ts tail)))) =
        Term.app RowFunction.app (fun i => (ts i).toTerm)
      congr 1
      funext i
      rcases fin_app i with rfl | rfl
      · exact toTerm_ofGround (ts head)
      · exact toTerm_ofGround (ts tail)
  | .app .code ts => by
      show Term.app RowFunction.code (args1 (toTerm (ofGround (ts body)))) =
        Term.app RowFunction.code (fun i => (ts i).toTerm)
      congr 1
      funext i
      rw [fin_code i]
      exact toTerm_ofGround (ts body)

/-! ## The matcher on rows and its laws -/

/-- Bindings: unknowns with ground first-order terms. -/
abbrev Bindings := FirstOrderTerms.Bindings rowSig

/-- **Matching rows with unknowns against ground rows**: the first-order matcher, through
`toGround`; instantiation reads its ground term back as a ground row. -/
def matcher : Matcher RTm Expr Bindings where
  empty := []
  extend θ p e := FirstOrderTerms.extend θ p (toGround e)
  instantiate θ t := (FirstOrderTerms.instantiate θ t).map ofGround

/-- **The laws of the matcher on rows** over the step theory's first-order action. -/
def semantics : Semantics (FirstOrder.action rowSig) matcher where
  embed := toTerm
  reflects a b := ⟨fun same => toTerm_injective same, fun same => same ▸ rfl⟩
  fixed τ a := applyTerm_toTerm τ a
  Denotes := FirstOrderTerms.Denotes
  denotes_empty := (FirstOrderTerms.semantics (σ := rowSig)).denotes_empty
  extend_iff θ p a τ := by
    change (∃ θ', FirstOrderTerms.extend θ p (toGround a) = some θ' ∧ FirstOrderTerms.Denotes θ' τ) ↔
      FirstOrderTerms.Denotes θ τ ∧ τ.applyTerm p = toTerm a
    rw [← toGround_toTerm]
    exact (FirstOrderTerms.semantics (σ := rowSig)).extend_iff θ p (toGround a) τ
  extend_inhabited θ p a θ' extended :=
    (FirstOrderTerms.semantics (σ := rowSig)).extend_inhabited θ p (toGround a) θ' extended
  instantiate_sound θ t a τ inst denoted := by
    obtain ⟨g, found, rfl⟩ := Option.map_eq_some_iff.mp inst
    change τ.applyTerm t = toTerm (ofGround g)
    rw [toTerm_ofGround]
    exact (FirstOrderTerms.semantics (σ := rowSig)).instantiate_sound θ t g τ found denoted

/-! ## Answers for relation conditions -/

/-- **Answers for relation conditions**: a condition asks for the row of its function's table; the
values offered at bindings are `list`. -/
def answers (list : Condition ℕ RTm → Bindings → List Expr) : Answers ℕ RTm Expr Bindings := ⟨rows, list⟩

/-- **No answers**: no value is offered for any condition. Sound for every graph. -/
def noAnswers : Condition ℕ RTm → Bindings → List Expr := fun _ _ => []

theorem noAnswers_sound (R : Relations) : Sound semantics (answers noAnswers) (relationGraph R) := by
  intro c θ point inside
  cases inside

/-- **The rows of a relations' graph are values.** -/
theorem ground (R : Relations) : Ground semantics (relationGraph R) := by
  rintro g ⟨f, arguments, value, _, rfl⟩
  exact ⟨groundRow f arguments value, rfl⟩

/-! ## Range restriction on the machine -/

/-- Matching keeps earlier bindings and binds every unknown of the pattern. -/
theorem extend_binds {θ θ' : Bindings} {p : RTm} {e : Expr} (extended : matcher.extend θ p e = some θ') :
    (∀ y g, (y, g) ∈ θ → (y, g) ∈ θ') ∧ ∀ x ∈ p.freeVars, ∃ g, (x, g) ∈ θ' := by
  obtain ⟨new, _, _, rfl⟩ := FirstOrderTerms.extend_some extended
  exact ⟨fun y g inside => List.mem_append_left _ inside, FirstOrderTerms.extend_binds extended⟩

/-- Accepted premises keep earlier bindings and bind every unknown of their patterns. -/
theorem attemptAll_binds (role : Role) :
    ∀ (ps : List RTm) (m m' : Match Expr Bindings) (xs : List (ℕ × Expr)),
      attemptAll matcher role ps m xs = some m' →
      (∀ y g, (y, g) ∈ m.bindings → (y, g) ∈ m'.bindings) ∧
        ∀ p ∈ ps, ∀ x ∈ p.freeVars, ∃ g, (x, g) ∈ m'.bindings
  | [], m, m', xs, accepted => by
      cases xs with
      | nil =>
          simp only [attemptAll, Option.some.injEq] at accepted
          subst accepted
          exact ⟨fun _ _ inside => inside, by simp⟩
      | cons _ _ => simp [attemptAll] at accepted
  | p :: ps, m, m', xs, accepted => by
      cases xs with
      | nil => simp [attemptAll] at accepted
      | cons x xs =>
          simp only [attemptAll] at accepted
          cases tried : attempt matcher role p m x with
          | none => simp [tried] at accepted
          | some m₁ =>
              rw [tried, Option.bind_some] at accepted
              obtain ⟨_, θ, extended, rfl⟩ := (attempt_some_iff role p m _ x).mp tried
              have bound : (m.select role x.1 θ).bindings = θ := by cases role <;> rfl
              obtain ⟨keeps, binds⟩ := attemptAll_binds role ps _ m' xs accepted
              rw [bound] at keeps
              obtain ⟨kept, here⟩ := extend_binds extended
              refine ⟨fun y g inside => keeps y g (kept y g inside), ?_⟩
              intro q member y mentions
              rcases List.mem_cons.mp member with rfl | later
              · obtain ⟨g, inside⟩ := here y mentions
                exact ⟨g, keeps y g inside⟩
              · exact binds q later y mentions

/-- Answered conditions keep earlier bindings and bind every unknown of their call rows. -/
theorem answerAll_binds (list : Condition ℕ RTm → Bindings → List Expr) :
    ∀ (cs : List (Condition ℕ RTm)) (m m' : PointedMatch Expr Bindings) (points : List Expr),
      answerAll matcher (answers list) cs m points = some m' →
      (∀ y g, (y, g) ∈ m.base.bindings → (y, g) ∈ m'.base.bindings) ∧
        ∀ c ∈ cs, ∀ x ∈ (RuleSyntax.ComputedConditions.callRow rows c).freeVars,
          ∃ g, (x, g) ∈ m'.base.bindings
  | [], m, m', [], accepted => by
      simp only [answerAll, Option.some.injEq] at accepted
      subst accepted
      exact ⟨fun _ _ inside => inside, by simp⟩
  | [], _, _, _ :: _, accepted => by simp [answerAll] at accepted
  | _ :: _, _, _, [], accepted => by simp [answerAll] at accepted
  | c :: cs, m, m', point :: points, accepted => by
      simp only [answerAll] at accepted
      cases tried : answer matcher (answers list) c m point with
      | none => simp [tried] at accepted
      | some m₁ =>
          rw [tried, Option.bind_some] at accepted
          obtain ⟨θ, extended, rfl⟩ := (answer_some_iff c m _ point).mp tried
          obtain ⟨keeps, binds⟩ := answerAll_binds list cs _ m' points accepted
          obtain ⟨kept, here⟩ := extend_binds extended
          refine ⟨fun y g inside => keeps y g (kept y g inside), ?_⟩
          intro c' member y mentions
          rcases List.mem_cons.mp member with rfl | later
          · obtain ⟨g, inside⟩ := here y mentions
            exact ⟨g, keeps y g inside⟩
          · exact binds c' later y mentions

/-- **Range restriction carries to the machine**: a rule with conditions without collect patterns
whose told, asked and made unknowns are bound by matching or by a condition's value instantiates all
its other terms after its premises and conditions. -/
theorem rangeRestricted (list : Condition ℕ RTm → Bindings → List Expr) (ρ : RuleWithCondition ℕ RTm)
    (noCollect : ρ.rule.collect = []) (restricted : ρ.RangeRestrictedWith) :
    RangeRestricted (M := matcher) (answers list) ρ := by
  intro xs ys points m₁ m₂ m₃ takes reads answered t inside
  obtain ⟨_, takeBinds⟩ := attemptAll_binds .take ρ.rule.body.take _ m₁ xs takes
  obtain ⟨keeps₂, readBinds⟩ := attemptAll_binds .read ρ.rule.body.read m₁ m₂ ys reads
  obtain ⟨keeps₃, callBinds⟩ := answerAll_binds list _ _ _ _ answered
  have isWritten : t ∈ written ρ.rule := by
    simp only [groundedTerms, noCollect, List.append_nil, written] at inside ⊢
    exact inside
  change ((FirstOrderTerms.instantiate m₃.base.bindings t).map ofGround).isSome = true
  rw [Option.isSome_map]
  apply FirstOrderTerms.instantiate_isSome
  intro x mentions
  rcases restricted t isWritten x mentions with ⟨p, member, inP⟩ | ⟨c, inConditions, inValue⟩
  · rcases List.mem_append.mp member with taken | read
    · obtain ⟨g, bound⟩ := takeBinds p taken x inP
      exact ⟨g, keeps₃ x g (keeps₂ x g bound)⟩
    · obtain ⟨g, bound⟩ := readBinds p read x inP
      exact ⟨g, keeps₃ x g bound⟩
  · exact callBinds c inConditions x ((mem_vars_callRow c).mpr (.inr inValue))

/-! ## Stores read as bags -/

/-- **The bag of rows a store holds.** -/
def bagOf (s : Store Expr) : Multiset Expr := (s.occurrences.map Prod.snd : Multiset Expr)

/-- A default row, used only for identities a store does not hold. -/
local instance : Inhabited RTm := ⟨.var 0⟩

theorem map_ids_eq {s : Store Expr} (distinct : s.Distinct) (rows' : ℕ → Expr)
    (valued : ∀ o ∈ s.ids, ∃ a, s.valueOf o = some a ∧ rows' o = a) :
    s.ids.toFinset.val.map rows' = bagOf s := by
  have dedup : s.ids.dedup = s.ids := List.dedup_eq_self.mpr distinct
  rw [List.toFinset_val, dedup, Multiset.map_coe]
  unfold bagOf Store.ids
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro x inside
  obtain ⟨a, value, same⟩ := valued x.1 (List.mem_map_of_mem inside)
  have : (x.1, a) ∈ s.occurrences := (Store.valueOf_eq_some distinct).mp value
  have equal : x = (x.1, a) := List.inj_on_of_nodup_map distinct inside this rfl
  simp only [Function.comp_apply, same]
  rw [equal]

/-- **A store with distinct identities, as a state of the step theory, reads as its bag.** -/
theorem readsBag_state (s : Store Expr) (distinct : s.Distinct) : ReadsBag (semantics.state s) (bagOf s) := by
  refine ⟨fun o => (s.valueOf o).getD (.sym 0), ⟨⟨Subst.id rowSig, fun e member => by cases member⟩, ?_⟩, ?_⟩
  · intro σ _ o present
    obtain ⟨a, value, _⟩ := Store.valueOf_isSome distinct (List.mem_toFinset.mp present)
    change σ.applyTerm ((s.valueOf o).elim default toTerm) = _
    rw [value]
    exact applyTerm_toTerm σ a
  · apply map_ids_eq distinct
    intro o present
    obtain ⟨a, value, _⟩ := Store.valueOf_isSome distinct present
    exact ⟨a, value, by rw [value]; rfl⟩

/-- **Some state of the step theory reads as the bag of a store with distinct identities.** -/
theorem exists_readsBag (s : Store Expr) (distinct : s.Distinct) : ∃ st : SState ℕ, ReadsBag st (bagOf s) :=
  ⟨_, readsBag_state s distinct⟩

/-- **A state reads as one bag**: the bag of a store it reads as. -/
theorem bag_eq_of_readsAs {st : SState ℕ} {s' : Store Expr} {bag : Multiset Expr}
    (reads : semantics.ReadsAs st s') (bagReads : ReadsBag st bag) : bag = bagOf s' := by
  obtain ⟨rows', ⟨⟨σ, solved⟩, readsRows⟩, rfl⟩ := bagReads
  obtain ⟨distinct, present, valued⟩ := reads
  rw [present]
  apply map_ids_eq distinct
  intro o inside
  have inPresent : o ∈ st.present := by rw [present]; exact List.mem_toFinset.mpr inside
  obtain ⟨a, value, equal⟩ := valued σ solved o inPresent
  refine ⟨a, value, ?_⟩
  have row := readsRows σ solved o inPresent
  change σ.applyTerm (st.label o) = toTerm a at equal
  exact toTerm_injective (row.symm.trans equal)

/-- **Publication with any made identities holds the same bag.** -/
theorem bagOf_publishWith {B : Type} (s : Store Expr) (m : Match Expr B) (ids : List ℕ)
    (lengths : ids.length = m.made.length) : bagOf (publishWith s m ids) = bagOf (publish s m) := by
  rw [publish_eq_publishWith]
  unfold bagOf publishWith
  simp only [List.map_append]
  rw [List.map_snd_zip (le_of_eq lengths.symm), List.map_snd_zip (by simp [freshIds])]

/-! ## The bridge -/

/-- **The Transform program of rules with relation conditions**: every rule specialized at rows of the
relations' graph. -/
abbrev program (R : Relations) (rules : List (RuleWithCondition ℕ RTm)) :
    RuleSyntax.Program (Terms RTm) :=
  specialized rows (relationGraph R) {r | r ∈ rules}

/-- **The shape the bridge needs**: no collect patterns, only equation checks, and range restriction
with conditions. -/
structure Fragment (rules : List (RuleWithCondition ℕ RTm)) : Prop where
  noCollect : ∀ ρ ∈ rules, ρ.rule.collect = []
  guards : ∀ ρ ∈ rules, ρ.rule.body.checks.all isGuard = true
  restricted : ∀ ρ ∈ rules, ρ.RangeRestrictedWith

variable {R : Relations} {rules : List (RuleWithCondition ℕ RTm)}
  {list : Condition ℕ RTm → Bindings → List Expr}

theorem positive (fragment : Fragment rules) : ∀ r ∈ program R rules, DeterminedPositive r :=
  relations_fragment fragment.noCollect fragment.guards fragment.restricted

/-- **Every machine firing is one step of the program**: with sound answers, from a state that reads
as the bag of a well-formed store, a firing of the machine is a step of the program to a state that
reads as the bag of the published store. -/
theorem theory_step_of_fires {O : Type} [DecidableEq O] [Infinite O] (fragment : Fragment rules)
    (sound : Sound semantics (answers list) (relationGraph R)) {st : SState O} {s s' : Store Expr}
    (wf : s.WellFormed) (reads : ReadsBag st (bagOf s)) (fired : Fires matcher (answers list) rules s s') :
    ∃ st', (programSystem O (program R rules)).Step st st' ∧ ReadsBag st' (bagOf s') := by
  obtain ⟨⟨ρ, m⟩, inside, rfl⟩ := (fires_iff matcher (answers list) rules s s').mp fired
  obtain ⟨member, admitted, readsAs⟩ := admits_conditionFiring sound rules s wf.1 ρ m inside
    (freshIds s m.base.made.length) (freshIds_nodup s _) (freshIds_fresh wf _) (by simp [freshIds])
  let g := conditionFiring (FirstOrder.action rowSig) rows (relationGraph R) rules _ member m.base
    (freshIds s m.base.made.length)
  obtain ⟨bag', rewrites, bagReads⟩ := readsBag_backward_determined (readsBag_state s wf.1) g admitted
    (makesDetermined_of_writes (positive fragment g.rule g.member).2.2)
  have same : bag' = bagOf (publish s m.base) := by
    rw [bag_eq_of_readsAs readsAs bagReads, bagOf_publishWith _ _ _ (by simp [freshIds])]
  rw [same] at rewrites
  obtain ⟨g', admitted', _, reads'⟩ :=
    readsBag_forward_determined g.member (positive fragment g.rule g.member) reads rewrites
  exact ⟨_, ⟨g', admitted', rfl⟩, reads'⟩

/-- **Every step of the program is one machine firing**: with answers complete at a well-formed store,
from a state that reads as its bag, a step of the program to a state is a firing of the machine to a
store whose bag the state reads as. -/
theorem fires_of_theory_step {O : Type} [DecidableEq O] (fragment : Fragment rules)
    {st st' : SState O} {s : Store Expr} (wf : s.WellFormed)
    (complete : CompleteAt semantics (answers list) (relationGraph R) rules s)
    (reads : ReadsBag st (bagOf s)) (stepped : (programSystem O (program R rules)).Step st st') :
    ∃ s', Fires matcher (answers list) rules s s' ∧ ReadsBag st' (bagOf s') := by
  obtain ⟨g, admitted, rfl⟩ := stepped
  obtain ⟨bag', rewrites, bagReads⟩ := readsBag_backward_determined reads g admitted
    (makesDetermined_of_writes (positive fragment g.rule g.member).2.2)
  obtain ⟨h, admittedH, _, readsH⟩ := readsBag_forward_determined (O := ℕ) g.member
    (positive fragment g.rule g.member) (readsBag_state s wf.1) rewrites
  obtain ⟨ρ, m, _, found, _, _, _, madeLength, readsAs⟩ :=
    conditionFiring_of_admits rules s wf.1 (ground R) complete
      (fun ρ inside => rangeRestricted list ρ (fragment.noCollect ρ inside) (fragment.restricted ρ inside))
      h admittedH
  refine ⟨publish s m.base, (fires_iff matcher (answers list) rules s _).mpr ⟨(ρ, m), found, rfl⟩, ?_⟩
  have same := bag_eq_of_readsAs readsAs readsH
  rw [bagOf_publishWith _ _ _ madeLength.symm] at same
  exact same ▸ bagReads

/-! ## Reports -/

/-- **The machine as a system of stores**: one step is one firing of the machine. -/
def machineSystem (list : Condition ℕ RTm → Bindings → List Expr) (rules : List (RuleWithCondition ℕ RTm)) :
    GSLT :=
  equalityGSLT (Store Expr) (Fires matcher (answers list) rules)

private theorem forall₂_transport {α β γ : Type*} {shows : α → β → Prop} {readA : α → γ → Prop}
    {readB : β → γ → Prop} (same : ∀ a b x, shows a b → (readA a x ↔ readB b x)) :
    ∀ (as : List α) (bs : List β) (xs : List γ), List.Forall₂ shows as bs →
      (List.Forall₂ readA as xs ↔ List.Forall₂ readB bs xs)
  | [], [], xs, .nil => by simp
  | a :: as, b :: bs, xs, .cons head tail => by
      cases xs with
      | nil => simp
      | cons x xs =>
          rw [List.forall₂_cons, List.forall₂_cons, same a b x head, forall₂_transport same as bs xs tail]

/-- **Completed observations transfer along matched steps** when the readings agree on matched
terms. -/
theorem readCompleted_transfer {source target : GSLT} {shows : source.Term → target.Term → Prop}
    {View : Type*} {Answer : Type} (law : MatchingSteps shows)
    (readS : source.Term → View → Prop) (readT : target.Term → View → Prop)
    (same : ∀ {a b x}, shows a b → (readS a x ↔ readT b x))
    {start : source.Term} {physical : target.Term} (initial : shows start physical)
    (done : View → Prop) (emit : View → View → List Answer) (trace : Trace Answer) :
    readCompleted readS done emit start trace ↔ readCompleted readT done emit physical trace := by
  constructor
  · rintro ⟨finish, run, views, readings, ⟨finalView, lastRead, finished⟩, traceEq⟩
    obtain ⟨final, realized, last, states⟩ := realize_nodes law initial run
    exact ⟨final, realized, views,
      (forall₂_transport (shows := shows) (readA := readS) (readB := readT)
        (fun _ _ _ related => same related) _ _ _ states).mp readings,
      ⟨finalView, (same last).mp lastRead, finished⟩, traceEq⟩
  · rintro ⟨final, run, views, readings, ⟨finalView, lastRead, finished⟩, traceEq⟩
    obtain ⟨finish, reflected, last, states⟩ := reflect_nodes law initial run
    exact ⟨finish, reflected, views,
      (forall₂_transport (shows := shows) (readA := readS) (readB := readT)
        (fun _ _ _ related => same related) _ _ _ states).mpr readings,
      ⟨finalView, (same last).mpr lastRead, finished⟩, traceEq⟩

/-- **The machine reports what the Transform program reports.** Started from a well-formed store whose
bag the start state reads as, with answers sound and complete at every store the machine reaches,
every demand reports the same answers on the program and on the machine, for readings that agree on
a state and a store whose bag it reads as. -/
theorem reports_iff {O : Type} [DecidableEq O] [Infinite O] (fragment : Fragment rules)
    (sound : Sound semantics (answers list) (relationGraph R)) {start : SState O} {s₀ : Store Expr}
    (wf : s₀.WellFormed) (reads : ReadsBag start (bagOf s₀))
    (complete : ∀ s, Relation.ReflTransGen (Fires matcher (answers list) rules) s₀ s →
      CompleteAt semantics (answers list) (relationGraph R) rules s)
    {View : Type*} {Answer : Type} (readTheory : SState O → View → Prop)
    (readMachine : Store Expr → View → Prop)
    (compatible : ∀ {st s x}, ReadsBag st (bagOf s) → (readTheory st x ↔ readMachine s x))
    (done : View → Prop) (emit : View → View → List Answer) (demand : Demand)
    (answer : Result Answer demand) :
    reports (readCompleted (sys := programSystem O (program R rules)) readTheory done emit start) demand answer ↔
      reports (readCompleted (sys := machineSystem list rules) readMachine done emit s₀) demand answer := by
  let shows : SState O → Store Expr → Prop := fun st s =>
    ReadsBag st (bagOf s) ∧ s.WellFormed ∧ Relation.ReflTransGen (Fires matcher (answers list) rules) s₀ s
  have law : MatchingSteps (source := programSystem O (program R rules)) (target := machineSystem list rules)
      shows := by
    refine ⟨?_, ?_⟩
    · rintro st st' s ⟨readsHere, wfHere, reached⟩ stepped
      obtain ⟨s', fired, reads'⟩ := fires_of_theory_step fragment wfHere (complete s reached) readsHere stepped
      have published : s'.WellFormed := by
        obtain ⟨f, _, rfl⟩ := (fires_iff matcher (answers list) rules s s').mp fired
        exact publish_wellFormed wfHere f.2.base
      exact ⟨s', fired, reads', published, reached.tail fired⟩
    · rintro st s s' ⟨readsHere, wfHere, reached⟩ fired
      obtain ⟨st', stepped, reads'⟩ := theory_step_of_fires fragment sound wfHere readsHere fired
      have published : s'.WellFormed := by
        obtain ⟨f, _, rfl⟩ := (fires_iff matcher (answers list) rules s s').mp fired
        exact publish_wellFormed wfHere f.2.base
      exact ⟨st', stepped, reads', published, reached.tail fired⟩
  apply reports_congr
  intro trace
  exact readCompleted_transfer law readTheory readMachine (fun related => compatible related.1)
    ⟨reads, wf, .refl⟩ done emit trace

end Mettapedia.Machines.TIsa.Derivation.Conditions.Rows
