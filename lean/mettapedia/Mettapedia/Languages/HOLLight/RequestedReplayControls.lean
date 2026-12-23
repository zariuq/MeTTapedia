module

public import Mettapedia.Languages.HOLLight.RequestedReplay
public import Mettapedia.Languages.HOLLight.RuleModuleStandardSoundness
import all Mettapedia.Languages.HOLLight.RuleModuleStandardSoundness

/-!
# Five streams with a common label

Each stream defines a Boolean selector, checks its own sequent, labels and
emits the theorem, and drops its last theorem slot. The external request
uses independently built terms and binder names. The intended stream and
an alpha variant pass. Changing just the definition, goal or hypotheses
is detected even though the stream's own expectation still holds.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.HOLLight.RequestedReplay.Controls

open RuleModulePrimitives RuleModuleKernelSyntax RuleModuleKernelSoundness RuleModuleComparisonLaws
open RuleModuleStandardSoundness.Controls (StreamBuilder execCtrl? execCtrl?_sound)
open ReplayOccupancy (Kept Prefix capture)

/-- Extend the control executor by the five additional operations these
streams require. Only successful validated steps can contribute a path. -/
def execute? (rp : Replay) : Record → Option Exec
  | .refl i => do
    let x ← getTerm? rp.tables i
    let eq ← safeMkEq? x x
    return .ok (putThm rp ⟨.tmnil,eq⟩ .nil)
  | .assume i => do
    let x ← getTerm? rp.tables i
    let ty ← typeOf? x
    if tyEq ty boolTy = .yes then return .ok (putThm rp ⟨.tmcons x .tmnil,x⟩ .nil)
    else none
  | .expectAlpha i js k => do
    let (th,_) ← getThm? rp.tables i
    let hs ← getTerms? rp.tables js
    let c ← getTerm? rp.tables k
    return execCheck (expectAlpha th hs c) rp
  | .label i j => do
    let label ← getName? rp.tables j
    return .ok {rp with book := {rp.book with labels := .cons i label rp.book.labels}}
  | .dropThm i =>
    some (.ok {rp with tables := {rp.tables with thms := tableSet rp.tables.thms i .dropped}})
  | other => execCtrl? rp other

theorem execute_sound {rp : Replay} {r : Record} {e : Exec} (ok : execute? rp r = some e) :
    ExecRel rp r e := by
  cases r <;> try (apply execCtrl?_sound; exact ok)
  case refl =>
    simp only [execute?,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨x,found,eq,made,outcome⟩ := ok
    cases outcome
    exact .refl found (.mk made)
  case assume =>
    simp only [execute?,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨x,found,ty,typed,cond⟩ := ok
    split at cond
    · rename_i yes
      cases cond
      exact .assume found (.ok typed yes)
    · contradiction
  case expectAlpha =>
    simp only [execute?,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨th,d⟩,found,hs,hyps,c,goal,outcome⟩ := ok
    cases outcome
    exact .expectAlpha found hyps goal
  case label =>
    simp only [execute?,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨s,found,outcome⟩ := ok
    cases outcome
    exact .label found
  case dropThm =>
    cases ok
    exact .dropThm

def replay? : Replay → Kept → List Record → Option (Replay × Kept)
  | rp, k, [] => some (rp,k)
  | rp, k, r :: rs =>
    if validate rp.tables r = .valid then
      match execute? rp r with
      | some (.ok next) =>
        let committed := commitOk next
        replay? committed (capture k rp r committed) rs
      | _ => none
    else none

def captures : Replay → Kept → List (Record × Replay) → Kept
  | _, k, [] => k
  | rp, k, (r,next) :: tail => captures next (capture k rp r next) tail

theorem trajectory {rp endState : Replay} {k saved : Kept} {rs : List Record}
    (result : replay? rp k rs = some (endState,saved)) :
    ∃ path, path.map Prod.fst = rs ∧ Prefix rp path endState ∧ captures rp k path = saved := by
  induction rs generalizing rp k with
  | nil =>
    cases result
    exact ⟨[],rfl,.empty,rfl⟩
  | cons r rs ih =>
    rw [replay?] at result
    split at result
    · rename_i valid
      split at result
      · rename_i next move
        obtain ⟨path,records,steps,held⟩ := ih result
        exact ⟨(r,commitOk next)::path,by simp [records],.next (.ok valid (execute_sound move)) steps,
          held⟩
      · contradiction
    · contradiction

inductive Variant
  | first
  | renamed
  | second
  | otherGoal
  | extraHyp
  deriving DecidableEq

def pick : Str :=
  .ncons (.byte .x7 .x0) (.ncons (.byte .x6 .x9)
    (.ncons (.byte .x6 .x3) (.ncons (.byte .x6 .xb) .nnil)))

def stream (v : Variant) : List Record :=
  let b : StreamBuilder := {}
  let (boolName,b) := b.pushName nmBool
  let (funName,b) := b.pushName nmFun
  let (eqName,b) := b.pushName nmEq
  let (op,b) := b.pushName pick
  let (label,b) := b.pushName nmT
  let (left,b) := b.pushName (if v = .renamed then nmSmallA else nmA)
  let (right,b) := b.pushName (if v = .renamed then nmSmallR else nmB)
  let (bit,b) := b.pushTyapp boolName .nil
  let (arrow,b) := b.pushFunTy funName bit bit
  let (pair,b) := b.pushFunTy funName bit arrow
  let (x,b) := b.pushVar left bit
  let (y,b) := b.pushVar right bit
  let (inside,b) := b.pushAbs y (if v = .second then y else x)
  let (body,b) := b.pushAbs x inside
  let (lhs,b) := b.pushVar op pair
  let (eq,b) := b.pushEq funName eqName pair lhs body bit
  let (definition,b) := b.pushNewDefinition eq
  let b := {b with revRecs := .dropThm definition :: b.revRecs}
  let (constant,b) := b.pushConst op pair
  let side := if v = .otherGoal then body else constant
  let (claim,b) := b.pushEq funName eqName pair side side bit
  let id := enc b.nThm
  let inference := if v = .extraHyp then Record.assume claim else .refl side
  let hypotheses := if v = .extraHyp then Ids.cons claim .nil else .nil
  b.revRecs.reverse ++ [inference, .expectAlpha id hypotheses claim, .label id label,
    .emit id, .dropThm id]

/-- The expected terms are built without consulting the stream's terms,
theorem IDs, emitted conclusion or declared body. -/
def request : Request :=
  let ty := mkFunTy boolTy (mkFunTy boolTy boolTy)
  let constant : HTerm := .Const pick ty
  let x : HTerm := .Var nmT boolTy
  let y : HTerm := .Var nmSmallA boolTy
  let selector : HTerm := .Abs x (.Abs y x)
  let defn : HThm := ⟨.tmnil,mkEqDirect ty constant selector⟩
  let env := {initialTheory with ccs := .cons pick ty initialTheory.ccs, defs := .cons defn .nil}
  ⟨0,nmT,.sealed,env,⟨.tmnil,mkEqDirect ty constant constant⟩,.nil⟩

def start := initialReplay .sealed .strict
def finish (v : Variant) := replay? start Kept.start (stream v)

def receives (v : Variant) (d : Demand) : Option Bool := do
  let (last,k) ← finish v
  return check d request last.kern k

set_option maxHeartbeats 1500000 in
theorem external :
    receives .first {} = some true ∧ receives .renamed {} = some true ∧
    receives .second {} = some false ∧ receives .otherGoal {} = some false ∧
    receives .extraHyp {} = some false := by decide +kernel

def verdict (d : Demand) : Variant → Bool
  | .first | .renamed => true
  | .second => !d.definitions
  | .otherGoal => !d.conclusion
  | .extraHyp => !d.hypotheses

set_option maxHeartbeats 2000000 in
/-- Each weakened test admits the stream differing on the omitted
coordinate. No omitted test is recovered from the stream's expectation. -/
theorem matrix (d : Demand) (v : Variant) : receives v d = some (verdict d v) := by
  obtain ⟨definitions,conclusion,hypotheses⟩ := d
  cases v <;> cases definitions <;> cases conclusion <;> cases hypotheses <;> decide +kernel

theorem sufficient_iff (d : Demand) :
    (∀ v, receives v d = receives v {}) ↔ d = {} := by
  constructor
  · intro same
    have defs := same .second
    have goal := same .otherGoal
    have hyps := same .extraHyp
    cases d
    simp [matrix,verdict] at defs goal hyps
    simp [defs,goal,hyps]
  · rintro rfl v
    rfl

open ReplayOccupancy (fullScan)

def dropped (v : Variant) : Bool :=
  match finish v with
  | some (last,k) => decide (fullScan last.tables.thms = []) &&
    decide (k.pending.length = 1) && decide (k.labels.length = 1)
  | none => false

set_option maxHeartbeats 1500000 in
theorem committed (v : Variant) :
    ∃ last k path, path.map Prod.fst = stream v ∧ Prefix start path last ∧
      captures start Kept.start path = k ∧ fullScan last.tables.thms = [] ∧
      k.pending.length = 1 ∧ k.labels.length = 1 ∧
      ReplayOccupancy.visit (ReplayOccupancy.run ReplayOccupancy.initial start path)
        last.tables k = ReplayOccupancy.scanAll last.tables k ∧
      ∀ d allocated, check d request last.kern (k.deliver allocated).2 = verdict d v := by
  have yes : dropped v = true := by cases v <;> decide +kernel
  unfold dropped at yes
  split at yes
  · rename_i last k done
    simp only [Bool.and_eq_true, decide_eq_true_eq] at yes
    obtain ⟨path,records,steps,held⟩ := trajectory done
    refine ⟨last,k,path,records,steps,held,yes.1.1,yes.1.2,yes.2,
      ReplayOccupancy.after_prefix steps k,?_⟩
    intro d allocated
    rw [delivery]
    have answer := matrix d v
    rw [receives,done] at answer
    exact Option.some.inj answer
  · contradiction

end Mettapedia.Languages.HOLLight.RequestedReplay.Controls
