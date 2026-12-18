module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentSearch
public import Mettapedia.GSLT.Compilation.Correctness.DirectedEventually
public import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentsMeaningControls
meta import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentsMeaningControls
meta import Mettapedia.GSLT.Compilation.Correctness.JudgmentSearch

/-!
# From proposed assignments to checked judgment calls

A proposal names only values for the formals. The interpreter checks
the conclusion, reads each scoped premise and its assumptions, and
checks the equations and reductions in their own scopes. A proposal
cannot select a proof of a child. Recursive requests are compiled from
the declared slots, in order, and all in-scope hypothesis positions are
available independently.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.InferenceSearch

open Mettapedia.TypeTheory.TelescopeJudgment
open Mettapedia.OSLF.MeTTaIL.Syntax (TypeExpr)
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning
open OpenTypingSearch (Test)
open DirectedEventually (Eventually)

variable {α : Type}

def positions [DecidableEq α] (j : α) : (xs : List α) → List (Var xs j)
  | [] => []
  | x :: xs =>
    let tail := (positions j xs).map Var.there
    if e : x = j then (e ▸ Var.here) :: tail else tail

theorem position_mem [DecidableEq α] {xs : List α} {a : α} (x : Var xs a) :
    x ∈ positions a xs := by
  induction x with
  | here => simp [positions]
  | there y ih =>
    rw [positions]
    split
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,ih,rfl⟩)
    · exact List.mem_map.mpr ⟨_,ih,rfl⟩

def every {P : α → Prop} (test : ∀ a, Test (P a)) :
    (xs : List α) → Test (∀ a ∈ xs, P a)
  | [] => Test.known (by simp)
  | x :: rest => ((test x).both (every test rest)).via List.forall_mem_cons.symm

abbrev Tests (M : Model) :=
  ∀ c A B x y depth, Test (M.claim c A B x y depth)

variable {M : Model} (test : Tests M)

def condition (a : Assign M.Val) (c : Condition) : Test (∃ x y,
    M.read c.input (names c.scope) a c.left = some x ∧
    M.read c.output (names c.scope) a c.right = some y ∧
    M.claim c.claim c.input c.output x y (names c.scope).length) := by
  cases M.read c.input (names c.scope) a c.left with
  | none => exact Test.impossible (by simp)
  | some x =>
    cases M.read c.output (names c.scope) a c.right with
    | none => exact Test.impossible (by simp)
    | some y => exact (test c.claim c.input c.output x y (names c.scope).length).via (by simp)

variable (ds : List Declaration) [DecidableEq M.Val]

def admissible (r : Inference) (j : Judgment M ds) (a : Assign M.Val) :=
  (Test.exactTest (readCall M ds [] a r.conclusion = some j)).both
    ((Test.exactTest (∀ l ∈ slots r, (readCall M ds (names l.scope) a l.call).isSome)).both
      ((Test.exactTest (∀ l ∈ slots r, (readFacts M ds l.scope.length a l.facts).isSome)).both
        (every (condition test a) (conditionsList [] r.premises))))

def check (r : Inference) (j : Judgment M ds) (a : Assign M.Val) (n : Nat) :
    Option (Instance M ds r j) :=
  let verdict := admissible test ds r j a
  if e : verdict.run n = true then
    let h := verdict.sound n e
    some ⟨a,h.1,h.2.1,h.2.2.1,h.2.2.2⟩
  else none

theorem eventually_checked {r : Inference} {j : Judgment M ds} (i : Instance M ds r j) :
    ∃ n, ∀ b ≥ n, check test ds r j i.assign b = some i :=
  Eventually.dite_some (fun _ _ => rfl)
    ((admissible test ds r j i.assign).complete ⟨i.concl, i.premises, i.facts, i.conditions⟩)

variable (rules : List Inference)

abbrev source (M : Model) (ds : List Declaration) (rules : List Inference) :=
  (signature M ds rules).signature weakening.wk

abbrev Goal (M : Model) (ds : List Declaration) := Sequent (judgments M ds)

abbrev Propose (M : Model) (ds : List Declaration) :=
  Nat → Goal M ds → Inference → List (Assign M.Val)

variable (propose : Propose M ds)

def choose : JudgmentSearch.Choices (source M ds rules) :=
  fun n p =>
    ((positions (α := Judgment M ds) p.concl p.hyps).map Sum.inl) ++
    ((List.finRange rules.length).flatMap fun i =>
      (propose n p (rules.get i)).filterMap fun a =>
        (check test ds (rules.get i) p.concl a n).map fun inst => Sum.inr ⟨i,inst⟩)

def search := JudgmentSearch.level (TelescopeCalls.Authored.compiled M ds rules)
  (choose test ds rules propose)

theorem sound (n : Nat) (p : Goal M ds) (t : JudgmentCalls.Tree (source M ds rules))
    (seen : t ∈ search test ds rules propose n p) :
    JudgmentCalls.returns (TelescopeCalls.Authored.compiled M ds rules) p t :=
  JudgmentSearch.sound (TelescopeCalls.Authored.compiled M ds rules)
    (choose test ds rules propose) n p t seen

#print axioms sound
#print axioms eventually_checked

/-- Complete local proposals need only cover the ordered requests the
instantiation makes. Assignments invisible to all these requests and the
conclusion may be omitted. -/
def Supplies :=
  ∀ (p : Goal M ds) (i : Fin rules.length) (u : Instance M ds (rules.get i) p.concl),
    ∃ v : Instance M ds (rules.get i) p.concl,
      (∃ n, ∀ b ≥ n, v.assign ∈ propose b p (rules.get i)) ∧
      JudgmentSearch.questions (TelescopeCalls.Authored.compiled M ds rules) (j := p) (.inr ⟨i,v⟩) =
        JudgmentSearch.questions (TelescopeCalls.Authored.compiled M ds rules) (j := p) (.inr ⟨i,u⟩)

theorem covers (enough : Supplies ds rules propose) :
    JudgmentSearch.CoversQuestions (TelescopeCalls.Authored.compiled M ds rules)
      (choose test ds rules propose) := by
  intro p r
  rcases r with pos | ⟨i,u⟩
  · exact ⟨.inl pos, (Eventually.of_const (position_mem (α := Judgment M ds) pos)).mono fun _ h =>
      List.mem_append.mpr (.inl (List.mem_map.mpr ⟨pos, h, rfl⟩)), rfl⟩
  · obtain ⟨v, seen, same⟩ := enough p i u
    refine ⟨.inr ⟨i,v⟩, (Eventually.and seen (eventually_checked test ds v)).mono fun _ ⟨hs, hh⟩ => ?_, same⟩
    refine List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩))
    exact List.mem_filterMap.mpr ⟨_, hs, Option.map_eq_some_iff.mpr ⟨_, hh, rfl⟩⟩

def derive (enough : Supplies ds rules propose) (p : Goal M ds) :=
  JudgmentSearch.provable _ _ (covers test ds rules propose enough) p

#print axioms derive

omit [DecidableEq M.Val] in
/-- It suffices to test structural apartness after identifying all ambient
variables. An equality at any other renaming would survive postcomposition
with this one. The lifted map fixes the locally bound variables. -/
theorem apart_iff (A B : TypeExpr) (x y : M.Val) (depth : ℕ) :
    M.claim .apart A B x y depth ↔
      A = B ∧ M.ren (liftK depth (fun _ => 0)) x ≠ M.ren (liftK depth (fun _ => 0)) y := by
  constructor
  · exact fun h => ⟨h.1, h.2 _⟩
  · rintro ⟨eq, ne⟩
    refine ⟨eq, fun f h => ne ?_⟩
    have e := congrArg (M.ren (liftK depth (fun _ => 0))) h
    rw [← M.ren_comp, ← M.ren_comp, ← liftK_comp] at e
    exact e

def discrete (empty : ∀ r A B x y, ¬ M.holds r A B x y) : Tests M := by
  intro c A B x y depth
  cases c with
  | apart =>
    rw [apart_iff]
    exact Test.exactTest _
  | holds r => exact Test.impossible (empty r A B x y)
  | path =>
    refine (Test.exactTest (A = B ∧ x = y)).via ?_
    constructor
    · rintro ⟨rfl,rfl⟩; exact .refl _
    · intro p
      cases p with
      | refl => exact ⟨rfl,rfl⟩
      | tail _ step => exact (empty _ _ _ _ _ step).elim

namespace Examples

open FreshnessControls

def testLocal : Tests model := discrete (M := model) (fun _ _ _ _ _ => id)

#guard (testLocal .apart (.base "E") (.base "E") (.var 0) (.var 1) 2).run 0
#guard !(testLocal .apart (.base "E") (.base "E") (.var 0) (.var 1) 0).run 0

/-- The proposals contain no hypothesis positions or proof trees. -/
def assignments : Propose model decls :=
  fun _ _ _ => [fun y => if y = "A" then some (0, .atom "c") else
    if y = "x" then some (0, .var 0) else none]

def root : Goal model decls := ⟨(0 : ℕ), [], kJ (.atom "c")⟩

def tryIntro (r : Inference) (n : Nat) :=
  search testLocal decls [use,r] assignments n root

#guard (tryIntro intro 2).isEmpty
#guard (tryIntro intro 3).length == 1
#guard (tryIntro introBare 3).isEmpty

theorem no_lost_assumption (n : Nat) : tryIntro introBare n = [] := by
  by_contra notEmpty
  obtain ⟨t,mem⟩ := List.exists_mem_of_ne_nil _ notEmpty
  have positive := sound testLocal decls [use,introBare] assignments n root t mem
  exact bare_not_derivable.false ((JudgmentCalls.answers_iff _ _).mp ⟨t,positive⟩).some

end Examples

#print axioms Examples.no_lost_assumption

end Mettapedia.GSLT.Compilation.Correctness.InferenceSearch
