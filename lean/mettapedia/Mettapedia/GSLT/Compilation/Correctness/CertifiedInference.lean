module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedLibrary
public import Mettapedia.GSLT.Compilation.Correctness.FormationLawModels
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentCalls

/-!
# Indexed inference receipts from an authored application

Each occurrence of a rule carries its own assignment. Each local
hypothesis is addressed in the telescope of the current subgoal.
The checker reads premises and assumptions through the same signature
as the source semantics. A successful read constructs its derivation
and thereby a tree returned by the compiled judgment program.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.LanguageDef.ModuleSource Judgments Meaning
open Mettapedia.TypeTheory.TelescopeJudgment
open Mettapedia.TypeTheory.JudgmentDerivation (Derivation)
open FormationLaws.Patterns (Guards model)
open ModuleGrammar.Proofs (Assembly)

/-- A finite test for primitive claims. The test only has to justify
its successes. It never grants a judgment or a local assumption. -/
structure Gate where
  guards : Guards
  check : Claim → TypeExpr → TypeExpr → Pattern → Pattern → Nat → Bool
  sound : ∀ c A B x y n, check c A B x y n →
    (model guards).claim c A B x y n

/-- A supplied witness is checked in this particular installed object
program. For equations the inexpensive test recognizes reflexivity. -/
def native (env : Engine.RelationEnv) (l : LanguageDef.Source) (offers : List Witness) : Gate where
  guards := {
    holds := fun r A B x y => x.isWellScopedAt 0 ∧ y.isWellScopedAt 0 ∧
      match r with
      | .step => Step env l x y
      | .equation => A = B ∧ Equivalent env l x y
    stable := by
      intro r A B x y f h
      rw [FormationLaws.Patterns.closed h.1, FormationLaws.Patterns.closed h.2.1]
      exact h }
  check c A B x y _ :=
    x.isWellScopedAt 0 && y.isWellScopedAt 0 &&
      match c with
      | .holds .step => offers.any (fun w => checkStep env l x w == some y)
      | .holds .equation | .path => decide (A = B ∧ x = y)
      | .apart => false
  sound := by
    intro c A B x y n h
    obtain ⟨hxy,ok⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨sx,sy⟩ := Bool.and_eq_true_iff.mp hxy
    cases c with
    | holds r =>
      refine ⟨sx,sy,?_⟩
      cases r with
      | step =>
        obtain ⟨w,_,step⟩ := List.any_eq_true.mp ok
        exact ⟨w,(checkStep_eq_some_iff _ _ _).mp (beq_iff_eq.mp step)⟩
      | equation =>
        obtain ⟨rfl,rfl⟩ := of_decide_eq_true ok
        exact ⟨rfl,(equivalentSetoid env l).iseqv.refl _⟩
    | path =>
      obtain ⟨rfl,rfl⟩ := of_decide_eq_true ok
      exact .refl _
    | apart => contradiction

structure Family where
  headers : List Declaration
  rules : List Judgments.Inference
  gate : Gate

def family (a : Assembly) (g : Gate) : Family :=
  ⟨FormationLaws.declarations a,a.inferences,g⟩

abbrev Values := List (String × Nat × Pattern)

inductive Receipt where
  | hyp (index : Nat)
  | rule (index : Nat) (args : Values) (kids : List Receipt)
  deriving Repr

namespace Family

variable (f : Family)

abbrev object := model f.gate.guards
abbrev J := Fin f.headers.length × List Pattern
abbrev telescope := signature f.object f.headers f.rules
abbrev system := f.telescope.signature weakening.wk
abbrev Question := Sequent (judgments f.object f.headers)
abbrev Evidence (q : f.Question) := Derivation f.system q

def layout : JudgmentCalls.Layout f.system where
  Site := Nat ⊕ Fin f.rules.length
  site
    | .inl h => .inl h.idx
    | .inr i => .inr i.1
  count
    | .inl _ => 0
    | .inr i => (slots (f.rules.get i.1)).length
  port
    | .inl _ => ⟨Fin.elim0,PEmpty.elim,fun i => Fin.elim0 i,fun e => nomatch e⟩
    | .inr _ => Equiv.refl _

def assign (args : Values) : Assign Pattern := fun name => args.lookup name

def permitted (a : Assign Pattern) (c : Condition) : Bool :=
  match f.object.read c.input (names c.scope) a c.left,
      f.object.read c.output (names c.scope) a c.right with
  | some x,some y => f.gate.check c.claim c.input c.output x y (names c.scope).length
  | _,_ => false

theorem permits {a : Assign Pattern} {c : Condition} (h : f.permitted a c) :
    ∃ x y, f.object.read c.input (names c.scope) a c.left = some x ∧
      f.object.read c.output (names c.scope) a c.right = some y ∧
      f.object.claim c.claim c.input c.output x y (names c.scope).length := by
  unfold permitted at h
  split at h
  · exact ⟨_,_,by assumption,by assumption,f.gate.sound _ _ _ _ _ _ h⟩
  · contradiction

/-- Assignments must be supplied in the declared order. The abstraction
width belongs to the argument and is checked in the caller's context. -/
def activate (q : f.Question) (i : Fin f.rules.length) (args : Values) :
    Option (Instance f.object f.headers (f.rules.get i) q.concl) :=
  let r := f.rules.get i
  let a := assign args
  if args.map Prod.fst ≠ r.context.map Prod.fst ∨
      !(args.all fun t => t.2.2.isWellScopedAt ((show Nat from q.vars) + t.2.1)) then none else
  if goal : (show Option f.J from readCall f.object f.headers [] a r.conclusion) = (some q.concl : Option f.J) then
    if pre : (slots r).all (fun p =>
        (readCall f.object f.headers (names p.scope) a p.call).isSome) then
      if hyps : (slots r).all (fun p =>
          (readFacts f.object f.headers p.scope.length a p.facts).isSome) then
        if claims : (conditionsList [] r.premises).all (f.permitted a) then
          some ⟨a,goal,List.all_eq_true.mp pre,List.all_eq_true.mp hyps,
            fun _ h => f.permits (List.all_eq_true.mp claims _ h)⟩
        else none
      else none
    else none
  else none

def variableAt {α : Type} [DecidableEq α] (j : α) : (xs : List α) → Nat → Option (Var xs j)
  | [],_ => none
  | x :: _,0 => if h : x = j then some (h ▸ Var.here) else none
  | _ :: xs,n+1 => (variableAt j xs n).map Var.there

theorem variable_index {α : Type} [DecidableEq α] {j : α} {xs : List α} {n : Nat}
    {v : Var xs j} (seen : variableAt j xs n = some v) : v.idx = n := by
  induction xs generalizing n with
  | nil => contradiction
  | cons x xs ih =>
    cases n with
    | zero =>
      rw [variableAt] at seen
      split at seen
      case isFalse => contradiction
      rename_i same
      subst x
      obtain rfl := Option.some.inj seen
      rfl
    | succ n =>
      obtain ⟨w,ok,rfl⟩ := Option.map_eq_some_iff.mp seen
      exact congrArg Nat.succ (ih ok)

def unpack {n : Nat} {goals : Fin n → f.Question}
    (ds : ∀ i : Fin (List.ofFn goals).length, f.Evidence ((List.ofFn goals).get i))
    (i : Fin n) : f.Evidence (goals i) := by
  have x := ds ⟨i.val,by rw [List.length_ofFn]; exact i.isLt⟩
  simpa only [List.get_eq_getElem,List.getElem_ofFn] using x

mutual
/-- Each child is checked against the *computed* premise of its parent,
including newly introduced variables, assumptions and weakened hypotheses. -/
def replay (q : f.Question) : Receipt → Option (f.Evidence q)
  | .hyp n => do
    let x ← variableAt (α := f.J) q.concl q.hyps n
    return .node (.inl x) (fun v => nomatch v)
  | .rule n args kids => do
    if bound : n < f.rules.length then
      let i := Fin.mk n bound
      let inst ← f.activate q i args
      let r : f.system.Rule q := .inr ⟨i,inst⟩
      let children := fun j : Fin (slots (f.rules.get i)).length => f.system.hypothesis r j
      let proofs ← forest (List.ofFn children) kids
      return .node r (f.unpack (goals := children) proofs)
    else none
termination_by structural d => d

def forest (qs : List f.Question) : List Receipt →
    Option (∀ j : Fin qs.length, f.Evidence (qs.get j))
  | [] => match qs with
    | [] => some (fun i => Fin.elim0 i)
    | _ :: _ => none
  | d :: ds => match qs with
    | [] => none
    | q :: more => do
      let proof ← replay q d
      let tail ← forest more ds
      return Fin.cases proof tail
termination_by structural ds => ds
end

theorem compiled {q : f.Question} {p : Receipt} {d : f.Evidence q}
    (seen : f.replay q p = some d) :
    ∃! accepted : f.Evidence q, f.replay q p = some accepted ∧
      JudgmentCalls.returns f.layout q (JudgmentCalls.emit f.layout accepted) := by
  refine ⟨d,⟨seen,(JudgmentCalls.returns_iff _ _ _).mpr
    ⟨d,rfl,fun _ e => JudgmentCalls.emit_injective _ e⟩⟩,?_⟩
  rintro d' ⟨other,_⟩
  exact Option.some.inj (other.symm.trans seen)

end Family

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference
