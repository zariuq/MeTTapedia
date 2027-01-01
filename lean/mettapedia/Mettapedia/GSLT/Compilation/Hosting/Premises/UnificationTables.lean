module

public import Mettapedia.GSLT.Compilation.Hosting.Premises.DescentCheck

/-!
# Finite tables of unification

Relations 7 to 16 of every compiled program are the library of unification: they solve equations between first-order
terms by the rules of Martelli and Montanari, with substitution, the occurs check and the pairing of arguments
(`UnificationClauses.unificationClauses`), and they tell unknowns apart (`TypingClauses.differClauses`). In every program
whose clauses of these relations are the library's (`LibraryOnly`), each call of them has finitely many instances,
answers and calls reached (`library_callFinite`), when the condition that tells two names apart has finitely many
values and holds only of different rows.

* **Relations 8 to 16 pass the check of descent** (`library_check`): each ask is to a relation of lower rank, or works on
  a smaller part of the input — the row a substitution or an occurs check works on, the whole input otherwise.
* **Solving descends in the order of Martelli and Montanari** (`bySolve`): fewer distinct unknowns in the equations,
  then a smaller row (`solve_descends`). Eliminating an unknown removes it: the occurs check keeps it out of the term
  (`notOccurs_sound`), and substituting brings in only the unknowns of the term (`substitute_unknowns`,
  `substituteEqs_unknowns`), since two unknowns told apart are different rows (`differ_sound`). Decomposing keeps the
  unknowns and shrinks the equations (`pairArgs_unknowns`).
* The unknowns of a row are read along the encoding of terms (`termUnknowns`); a row outside the encoding has none, so
  the order is defined at every row.

Every compiled program has only the library's clauses at relations 7 to 16 (`compiled_libraryOnly`), and its condition
that tells names apart is the source's freshness check, which holds only of different rows (`premiseRelations_apart`).
So the run rule by rule saturates whenever its clauses pass the check with the library settled
(`perRule_saturates_of_libraryCheck`).

Controls (`Controls`): the library alone has finite tables at every call (`library_finite`); with the ranks and parts that
settle relations 8 to 16, an elimination does not pass the check of descent, whose parts cannot see that the unknowns
decrease (`eliminate_not_checked`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Premises.UnificationTables

open Mettapedia.GSLT
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RootRewritesOnTheStep (symTerm appTerm inst_appTerm inst_symTerm)
open RuleSyntax
open RuleSyntax.Presentation.Schematic
open RuleSyntax.Machines
open RuleSyntax.ComputedConditions (Relations)
open Mettapedia.GSLT.Compilation.Uniform
open Mettapedia.GSLT.Compilation.Uniform.DemandTransformation
open Mettapedia.GSLT.Compilation.Uniform.UnificationClauses
open Mettapedia.GSLT.Compilation.Uniform.TypingClauses (differClauses differNames differLoose differPaths differSlots
  differKinds zeroSucc succZero succSucc nilCons consNil consHeads consTails numeralsDifferRelation
  pathsDifferRelation)
open Mettapedia.GSLT.Compilation.Hosting.Premises.Descent
open Mettapedia.GSLT.Compilation.Hosting.Premises.DescentCheck

/-! ## The unknowns of a row -/

mutual

/-- **The unknowns of a term row**, read along the encoding of terms: the row `x` of a variable `(sym 0) x`, and the
unknowns of the arguments of an application `(sym 2) (f arguments)`. A constant has none, and so has a row outside the
encoding. -/
def termUnknowns : Expr → Finset Expr
  | .app (.sym 0) x => {x}
  | .app (.sym 2) (.app _ arguments) => argsUnknowns arguments
  | _ => ∅

/-- The unknowns of a list of term rows. -/
def argsUnknowns : Expr → Finset Expr
  | .app first rest => termUnknowns first ∪ argsUnknowns rest
  | _ => ∅

end

/-- The unknowns of a list of equations. -/
def eqsUnknowns : Expr → Finset Expr
  | .app (.app left right) rest => termUnknowns left ∪ termUnknowns right ∪ eqsUnknowns rest
  | _ => ∅

@[simp] theorem termUnknowns_var (x : Expr) : termUnknowns (.app (.sym 0) x) = {x} := by
  simp [termUnknowns]

@[simp] theorem termUnknowns_const (x : Expr) : termUnknowns (.app (.sym 1) x) = ∅ := by
  simp [termUnknowns]

@[simp] theorem termUnknowns_app (f arguments : Expr) :
    termUnknowns (.app (.sym 2) (.app f arguments)) = argsUnknowns arguments := by
  simp [termUnknowns]

@[simp] theorem argsUnknowns_nil : argsUnknowns (.sym 0) = ∅ := by
  simp [argsUnknowns]

@[simp] theorem argsUnknowns_cons (first rest : Expr) :
    argsUnknowns (.app first rest) = termUnknowns first ∪ argsUnknowns rest := by
  simp [argsUnknowns]

@[simp] theorem eqsUnknowns_nil : eqsUnknowns (.sym 0) = ∅ := by
  simp [eqsUnknowns]

@[simp] theorem eqsUnknowns_cons (left right rest : Expr) :
    eqsUnknowns (.app (.app left right) rest) = termUnknowns left ∪ termUnknowns right ∪ eqsUnknowns rest := by
  simp [eqsUnknowns]

/-- A union of two parts, each with an unknown substituted away. -/
theorem union_erase_subset {A B C D T : Finset Expr} {x : Expr} (left : C ⊆ A.erase x ∪ T)
    (right : D ⊆ B.erase x ∪ T) : C ∪ D ⊆ (A ∪ B).erase x ∪ T := by
  intro y inside
  rcases Finset.mem_union.mp inside with inC | inD
  · rcases Finset.mem_union.mp (left inC) with inA | inT
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp inA).1,
        Finset.mem_union_left _ (Finset.mem_erase.mp inA).2⟩)
    · exact Finset.mem_union_right _ inT
  · rcases Finset.mem_union.mp (right inD) with inB | inT
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp inB).1,
        Finset.mem_union_right _ (Finset.mem_erase.mp inB).2⟩)
    · exact Finset.mem_union_right _ inT

/-! ## The order of Martelli and Montanari -/

/-- **The order of Martelli and Montanari** on calls: fewer distinct unknowns in the equations, then a smaller row. -/
def bySolve : ℕ × Expr → ℕ × Expr → Prop :=
  InvImage (Prod.Lex (· < ·) (· < ·)) fun call => ((eqsUnknowns call.2).card, nodes call.2)

theorem bySolve_wf : WellFounded bySolve :=
  InvImage.wf _ (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf

/-- Equations with fewer distinct unknowns are lower. -/
theorem bySolve_of_fewer {call next : ℕ × Expr} (fewer : (eqsUnknowns next.2).card < (eqsUnknowns call.2).card) :
    bySolve next call :=
  Prod.Lex.left _ _ fewer

/-- A smaller row whose unknowns are among the call's is lower. -/
theorem bySolve_of_smaller {call next : ℕ × Expr} (within : eqsUnknowns next.2 ⊆ eqsUnknowns call.2)
    (smaller : nodes next.2 < nodes call.2) : bySolve next call := by
  rcases (Finset.card_le_card within).lt_or_eq with fewer | same
  · exact bySolve_of_fewer fewer
  · show Prod.Lex _ _ ((eqsUnknowns next.2).card, nodes next.2) ((eqsUnknowns call.2).card, nodes call.2)
    rw [same]
    exact Prod.Lex.right _ smaller

/-- **Eliminating an unknown makes the call lower**: the unknowns asked are the call's but the one eliminated. -/
theorem bySolve_of_eliminated {call next : ℕ × Expr} {x : Expr} (inside : x ∈ eqsUnknowns call.2)
    (within : eqsUnknowns next.2 ⊆ (eqsUnknowns call.2).erase x) : bySolve next call :=
  bySolve_of_fewer ((Finset.card_le_card within).trans_lt (Finset.card_erase_lt_of_mem inside))

/-! ## The library -/

/-- **The clauses of unification and of telling unknowns apart**: relations 7 to 16. -/
def library : List Clause := unificationClauses ++ differClauses

/-- **A program whose relations 7 to 16 have only the library's clauses.** -/
def LibraryOnly (program : List Clause) : Prop :=
  ∀ c ∈ program, 7 ≤ c.relation → c.relation ≤ 16 → c ∈ library

theorem library_moded : ∀ c ∈ library, Moded c := fun c member =>
  (List.mem_append.mp member).elim (unificationClauses_moded c) (TypingClauses.differClauses_moded c)

theorem library_filter {c : Clause} (member : c ∈ library) {r : ℕ} (isR : c.relation = r) :
    c ∈ library.filter (fun d => d.relation == r) :=
  List.mem_filter.mpr ⟨member, by simp [isR]⟩

theorem solve_cases {c : Clause} (member : c ∈ library) (isR : c.relation = 7) :
    c = solveNil ∨ c = solveSameVar ∨ c = solveEliminate ∨ c = solveSameConst ∨ c = solveConstVar ∨
      c = solveAppVar ∨ c = solveDecompose := by
  have inside := library_filter member isR
  rw [show library.filter (fun d => d.relation == 7) = [solveNil, solveSameVar, solveEliminate, solveSameConst,
    solveConstVar, solveAppVar, solveDecompose] from rfl] at inside
  simpa using inside

theorem substitute_cases {c : Clause} (member : c ∈ library) (isR : c.relation = 8) :
    c = substituteSame ∨ c = substituteOther ∨ c = substituteConst ∨ c = substituteApp := by
  have inside := library_filter member isR
  rw [show library.filter (fun d => d.relation == 8) = [substituteSame, substituteOther, substituteConst,
    substituteApp] from rfl] at inside
  simpa using inside

theorem substituteEqs_cases {c : Clause} (member : c ∈ library) (isR : c.relation = 9) :
    c = substituteEqsNil ∨ c = substituteEqsCons := by
  have inside := library_filter member isR
  rw [show library.filter (fun d => d.relation == 9) = [substituteEqsNil, substituteEqsCons] from rfl] at inside
  simpa using inside

theorem notOccurs_cases {c : Clause} (member : c ∈ library) (isR : c.relation = 10) :
    c = notOccursVar ∨ c = notOccursConst ∨ c = notOccursApp := by
  have inside := library_filter member isR
  rw [show library.filter (fun d => d.relation == 10) = [notOccursVar, notOccursConst, notOccursApp] from rfl]
    at inside
  simpa using inside

theorem notOccursArgs_cases {c : Clause} (member : c ∈ library) (isR : c.relation = 11) :
    c = notOccursArgsNil ∨ c = notOccursArgsCons := by
  have inside := library_filter member isR
  rw [show library.filter (fun d => d.relation == 11) = [notOccursArgsNil, notOccursArgsCons] from rfl] at inside
  simpa using inside

theorem pairArgs_cases {c : Clause} (member : c ∈ library) (isR : c.relation = 12) :
    c = pairArgsNil ∨ c = pairArgsCons := by
  have inside := library_filter member isR
  rw [show library.filter (fun d => d.relation == 12) = [pairArgsNil, pairArgsCons] from rfl] at inside
  simpa using inside

theorem substituteArgs_cases {c : Clause} (member : c ∈ library) (isR : c.relation = 13) :
    c = substituteArgsNil ∨ c = substituteArgsCons := by
  have inside := library_filter member isR
  rw [show library.filter (fun d => d.relation == 13) = [substituteArgsNil, substituteArgsCons] from rfl] at inside
  simpa using inside

theorem differ_cases {c : Clause} (member : c ∈ library) (isR : c.relation = 14) :
    c = differNames ∨ c = differLoose ∨ c = differPaths ∨ c = differSlots ∨ c = differKinds 1 2 ∨
      c = differKinds 1 3 ∨ c = differKinds 2 1 ∨ c = differKinds 2 3 ∨ c = differKinds 3 1 ∨ c = differKinds 3 2 := by
  have inside := library_filter member isR
  rw [show library.filter (fun d => d.relation == 14) = [differNames, differLoose, differPaths, differSlots,
    differKinds 1 2, differKinds 1 3, differKinds 2 1, differKinds 2 3, differKinds 3 1, differKinds 3 2] from rfl]
    at inside
  simpa using inside

theorem numeralsDiffer_cases {c : Clause} (member : c ∈ library) (isR : c.relation = 15) :
    c = zeroSucc ∨ c = succZero ∨ c = succSucc := by
  have inside := library_filter member isR
  rw [show library.filter (fun d => d.relation == 15) = [zeroSucc, succZero, succSucc] from rfl] at inside
  simpa using inside

theorem pathsDiffer_cases {c : Clause} (member : c ∈ library) (isR : c.relation = 16) :
    c = nilCons ∨ c = consNil ∨ c = consHeads ∨ c = consTails := by
  have inside := library_filter member isR
  rw [show library.filter (fun d => d.relation == 16) = [nilCons, consNil, consHeads, consTails] from rfl] at inside
  simpa using inside

/-- Solving asks only itself and relations 8 to 16. -/
theorem solve_asks :
    library.all (fun c => c.relation != 7 || (asked c).all fun r => r == 7 || (8 ≤ r && r ≤ 16)) = true := by
  decide

/-- Relations 8 to 16 ask only among themselves. -/
theorem checked_asks :
    library.all (fun c => !(8 ≤ c.relation && c.relation ≤ 16) || (asked c).all fun r => 8 ≤ r && r ≤ 16) = true := by
  decide

/-- The library tests only the condition of name 0, which tells names apart. -/
theorem library_queries : library.all (fun c => (queried c).all (· == 0)) = true := by
  decide

theorem solve_asked {c : Clause} (member : c ∈ library) (isSolve : c.relation = 7) {r : ℕ} (inside : r ∈ asked c) :
    r = 7 ∨ (8 ≤ r ∧ r ≤ 16) := by
  have all := List.all_eq_true.mp solve_asks c member
  simp only [isSolve, bne_self_eq_false, Bool.false_or, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
    Bool.and_eq_true, decide_eq_true_eq] at all
  exact all r inside

theorem checked_asked {c : Clause} (member : c ∈ library) (low : 8 ≤ c.relation) (high : c.relation ≤ 16) {r : ℕ}
    (inside : r ∈ asked c) : 8 ≤ r ∧ r ≤ 16 := by
  have all := List.all_eq_true.mp checked_asks c member
  simp only [low, high, decide_true, Bool.and_self, Bool.not_true, Bool.false_or, List.all_eq_true,
    Bool.and_eq_true, decide_eq_true_eq] at all
  exact all r inside

theorem library_query {c : Clause} (member : c ∈ library) {name : ℕ} (inside : name ∈ queried c) : name = 0 := by
  have all := List.all_eq_true.mp library_queries c member
  simp only [List.all_eq_true, beq_iff_eq] at all
  exact all name inside

/-! ## What the library derives -/

section Facts

variable {R : Relations} {program : List Clause}

/-- A derivation at a relation of the library is an instance of a clause of the library. -/
theorem library_cases (only : LibraryOnly program) {depth relation : ℕ} {x y : Expr} (low : 7 ≤ relation)
    (high : relation ≤ 16) (derived : DerivesAt R program (depth + 1) relation x y) :
    ∃ c ∈ library, c.relation = relation ∧ ∃ θ : ℕ → Expr, inst θ c.input = x ∧ inst θ c.output = y ∧
      ∀ g ∈ c.body, goalHolds R (DerivesAt R program depth) θ g := by
  obtain ⟨c, member, isR, θ, atInput, atOutput, goals⟩ := derived
  exact ⟨c, only c member (isR ▸ low) (isR ▸ high), isR, θ, atInput, atOutput, goals⟩

/-- **Telling apart derives only different rows**, at relations 14 to 16, when the condition that tells names apart
holds only of different rows. -/
theorem differ_sound (only : LibraryOnly program) (apart : ∀ a b : Expr, R 0 [a, b] (.sym 0) → a ≠ b) :
    ∀ (depth relation : ℕ) {a b w : Expr}, 14 ≤ relation → relation ≤ 16 →
      DerivesAt R program depth relation (.app a b) w → a ≠ b := by
  intro depth
  induction depth with
  | zero => intro _ _ _ _ _ _ derived; exact derived.elim
  | succ depth ih =>
    intro relation a b w low high derived
    obtain ⟨c, member, isR, θ, atInput, -, goals⟩ := library_cases only (by omega) high derived
    have numbers : ∀ {a b w : Expr}, DerivesAt R program depth numeralsDifferRelation (.app a b) w → a ≠ b :=
      ih numeralsDifferRelation (by decide) (by decide)
    have positions : ∀ {a b w : Expr}, DerivesAt R program depth pathsDifferRelation (.app a b) w → a ≠ b :=
      ih pathsDifferRelation (by decide) (by decide)
    rcases (by omega : relation = 14 ∨ relation = 15 ∨ relation = 16) with rfl | rfl | rfl
    · rcases differ_cases member isR with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [differNames, differLoose, differPaths, differSlots, differKinds, unit, inst_appTerm, inst_symTerm,
          inst_unknown, Expr.app.injEq, List.forall_mem_cons, goalHolds, List.map_cons, List.map_nil] at atInput goals <;>
        obtain ⟨rfl, rfl⟩ := atInput
      · exact apart _ _ goals.1
      · exact fun same => numbers goals.1 (Expr.app.inj same).2
      · exact fun same => positions goals.1 (Expr.app.inj (Expr.app.inj same).2).1
      · exact fun same => numbers goals.1 (Expr.app.inj (Expr.app.inj same).2).2
      all_goals simp
    · rcases numeralsDiffer_cases member isR with rfl | rfl | rfl <;>
        simp only [zeroSucc, succZero, succSucc, unit, inst_appTerm, inst_symTerm, inst_unknown, Expr.app.injEq,
          List.forall_mem_cons, goalHolds] at atInput goals <;>
        obtain ⟨rfl, rfl⟩ := atInput
      · simp
      · simp
      · exact fun same => numbers goals.1 (Expr.app.inj same).2
    · rcases pathsDiffer_cases member isR with rfl | rfl | rfl | rfl <;>
        simp only [nilCons, consNil, consHeads, consTails, unit, inst_appTerm, inst_symTerm, inst_unknown,
          Expr.app.injEq, List.forall_mem_cons, goalHolds] at atInput goals <;>
        obtain ⟨rfl, rfl⟩ := atInput
      · simp
      · simp
      · exact fun same => numbers goals.1 (Expr.app.inj same).1
      · exact fun same => positions goals.1 (Expr.app.inj same).2

/-- **Substituting brings in only the unknowns of the term**: the unknowns of the result are those of the row but the
variable, and those of the term — for a term row and for a list of them. -/
theorem substitute_unknowns (only : LibraryOnly program) (apart : ∀ a b : Expr, R 0 [a, b] (.sym 0) → a ≠ b) :
    ∀ depth : ℕ,
      (∀ {x t s s' : Expr}, DerivesAt R program depth substituteRelation (.app (.app x t) s) s' →
        termUnknowns s' ⊆ (termUnknowns s).erase x ∪ termUnknowns t) ∧
      (∀ {x t s s' : Expr}, DerivesAt R program depth substituteArgsRelation (.app (.app x t) s) s' →
        argsUnknowns s' ⊆ (argsUnknowns s).erase x ∪ termUnknowns t) := by
  intro depth
  induction depth with
  | zero => exact ⟨fun derived => derived.elim, fun derived => derived.elim⟩
  | succ depth ih =>
    refine ⟨fun {x t s s'} derived => ?_, fun {x t s s'} derived => ?_⟩
    · obtain ⟨c, member, isR, θ, atInput, atOutput, goals⟩ := library_cases only (by decide) (by decide) derived
      rcases substitute_cases member isR with rfl | rfl | rfl | rfl <;>
        simp only [substituteSame, substituteOther, substituteConst, substituteApp, triple, varPattern, constPattern,
          appPattern, unit, inst_appTerm, inst_symTerm, inst_unknown, Expr.app.injEq, List.forall_mem_cons,
          goalHolds] at atInput atOutput goals <;>
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := atInput <;> subst atOutput
      · exact Finset.subset_union_right
      · have different := differ_sound only apart depth differRelation (by decide) (by decide) goals.1
        intro y inside
        rw [termUnknowns_var, Finset.mem_singleton] at inside
        subst inside
        exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun same => different same.symm, by simp⟩)
      · simp
      · simpa only [termUnknowns_app] using ih.2 goals.1
    · obtain ⟨c, member, isR, θ, atInput, atOutput, goals⟩ := library_cases only (by decide) (by decide) derived
      rcases substituteArgs_cases member isR with rfl | rfl <;>
        simp only [substituteArgsNil, substituteArgsCons, triple, inst_appTerm, inst_symTerm, inst_unknown,
          Expr.app.injEq, List.forall_mem_cons, goalHolds] at atInput atOutput goals <;>
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := atInput <;> subst atOutput
      · simp
      · simpa only [argsUnknowns_cons] using union_erase_subset (ih.1 goals.1) (ih.2 goals.2.1)

/-- **Substituting in equations brings in only the unknowns of the term.** -/
theorem substituteEqs_unknowns (only : LibraryOnly program) (apart : ∀ a b : Expr, R 0 [a, b] (.sym 0) → a ≠ b) :
    ∀ (depth : ℕ) {x t s s' : Expr}, DerivesAt R program depth substituteEqsRelation (.app (.app x t) s) s' →
      eqsUnknowns s' ⊆ (eqsUnknowns s).erase x ∪ termUnknowns t := by
  intro depth
  induction depth with
  | zero => intro _ _ _ _ derived; exact derived.elim
  | succ depth ih =>
    intro x t s s' derived
    obtain ⟨c, member, isR, θ, atInput, atOutput, goals⟩ := library_cases only (by decide) (by decide) derived
    rcases substituteEqs_cases member isR with rfl | rfl <;>
      simp only [substituteEqsNil, substituteEqsCons, triple, inst_appTerm, inst_symTerm, inst_unknown,
        Expr.app.injEq, List.forall_mem_cons, goalHolds] at atInput atOutput goals <;>
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := atInput <;> subst atOutput
    · simp
    · obtain ⟨left, right, rest, -⟩ := goals
      simpa only [eqsUnknowns_cons] using union_erase_subset (union_erase_subset
        ((substitute_unknowns only apart depth).1 left) ((substitute_unknowns only apart depth).1 right)) (ih rest)

/-- **The occurs check is sound**: it holds only when the variable is not among the unknowns of the term, or of the
list of terms. -/
theorem notOccurs_sound (only : LibraryOnly program) (apart : ∀ a b : Expr, R 0 [a, b] (.sym 0) → a ≠ b) :
    ∀ depth : ℕ,
      (∀ {x s w : Expr}, DerivesAt R program depth notOccursRelation (.app x s) w → x ∉ termUnknowns s) ∧
      (∀ {x s w : Expr}, DerivesAt R program depth notOccursArgsRelation (.app x s) w → x ∉ argsUnknowns s) := by
  intro depth
  induction depth with
  | zero => exact ⟨fun derived => derived.elim, fun derived => derived.elim⟩
  | succ depth ih =>
    refine ⟨fun {x s w} derived => ?_, fun {x s w} derived => ?_⟩
    · obtain ⟨c, member, isR, θ, atInput, -, goals⟩ := library_cases only (by decide) (by decide) derived
      rcases notOccurs_cases member isR with rfl | rfl | rfl <;>
        simp only [notOccursVar, notOccursConst, notOccursApp, varPattern, constPattern, appPattern, unit,
          inst_appTerm, inst_symTerm, inst_unknown, Expr.app.injEq, List.forall_mem_cons, goalHolds] at atInput goals <;>
        obtain ⟨rfl, rfl⟩ := atInput
      · have different := differ_sound only apart depth differRelation (by decide) (by decide) goals.1
        simpa using different
      · simp
      · simpa only [termUnknowns_app] using ih.2 goals.1
    · obtain ⟨c, member, isR, θ, atInput, -, goals⟩ := library_cases only (by decide) (by decide) derived
      rcases notOccursArgs_cases member isR with rfl | rfl <;>
        simp only [notOccursArgsNil, notOccursArgsCons, unit, inst_appTerm, inst_symTerm, inst_unknown,
          Expr.app.injEq, List.forall_mem_cons, goalHolds] at atInput goals <;>
        obtain ⟨rfl, rfl⟩ := atInput
      · simp
      · simp only [argsUnknowns_cons, Finset.mem_union, not_or]
        exact ⟨ih.1 goals.1, ih.2 goals.2.1⟩

/-- **Pairing arguments keeps their unknowns and shrinks them**: the equations returned have the unknowns of the two
lists and of the equations after them, and are no larger than these together. -/
theorem pairArgs_unknowns (only : LibraryOnly program) :
    ∀ (depth : ℕ) {a b rest out : Expr}, DerivesAt R program depth pairArgsRelation (.app (.app a b) rest) out →
      eqsUnknowns out ⊆ argsUnknowns a ∪ argsUnknowns b ∪ eqsUnknowns rest ∧
        nodes out ≤ nodes a + nodes b + nodes rest := by
  intro depth
  induction depth with
  | zero => intro _ _ _ _ derived; exact derived.elim
  | succ depth ih =>
    intro a b rest out derived
    obtain ⟨c, member, isR, θ, atInput, atOutput, goals⟩ := library_cases only (by decide) (by decide) derived
    rcases pairArgs_cases member isR with rfl | rfl <;>
      simp only [pairArgsNil, pairArgsCons, triple, inst_appTerm, inst_symTerm, inst_unknown, Expr.app.injEq,
        List.forall_mem_cons, goalHolds] at atInput atOutput goals <;>
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := atInput <;> subst atOutput
    · refine ⟨by simp, ?_⟩
      simp only [nodes]
      omega
    · obtain ⟨inner, smaller⟩ := ih goals.1
      refine ⟨fun y inside => ?_, ?_⟩
      · simp only [eqsUnknowns_cons, argsUnknowns_cons, Finset.mem_union] at inside ⊢
        rcases inside with (inFirst | inSecond) | inRest
        · exact .inl (.inl (.inl inFirst))
        · exact .inl (.inr (.inl inSecond))
        · have later := inner inRest
          simp only [Finset.mem_union] at later
          tauto
      · simp only [nodes]
        omega

/-- **Solving descends in the order of Martelli and Montanari**: each ask of a clause of solving to solve, at an
instance whose goals before it hold, has fewer distinct unknowns, or as many and a smaller row. -/
theorem solve_descends (only : LibraryOnly program) (apart : ∀ a b : Expr, R 0 [a, b] (.sym 0) → a ≠ b)
    {c : Clause} (member : c ∈ library) (isSolve : c.relation = 7) (θ : ℕ → Expr) {passed relation : ℕ}
    {input output : Tm} (goalFound : c.body[passed]? = some (.ask relation input output)) (inNext : relation = 7)
    (before : ∀ g ∈ c.body.take passed, goalHolds R (Derives R program) θ g) :
    bySolve (relation, inst θ input) (c.relation, inst θ c.input) := by
  have substituted : ∀ {x t s s' : Expr}, Derives R program substituteEqsRelation (.app (.app x t) s) s' →
      eqsUnknowns s' ⊆ (eqsUnknowns s).erase x ∪ termUnknowns t :=
    fun ⟨depth, derived⟩ => substituteEqs_unknowns only apart depth derived
  have absent : ∀ {x s w : Expr}, Derives R program notOccursRelation (.app x s) w → x ∉ termUnknowns s :=
    fun ⟨depth, derived⟩ => (notOccurs_sound only apart depth).1 derived
  have paired : ∀ {a b rest out : Expr}, Derives R program pairArgsRelation (.app (.app a b) rest) out →
      eqsUnknowns out ⊆ argsUnknowns a ∪ argsUnknowns b ∪ eqsUnknowns rest ∧
        nodes out ≤ nodes a + nodes b + nodes rest :=
    fun ⟨depth, derived⟩ => pairArgs_unknowns only depth derived
  subst inNext
  rcases solve_cases member isSolve with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [solveNil] at goalFound
  · -- `x = x`, then the rest
    rcases passed with _ | passed
    · simp only [solveSameVar, List.getElem?_cons_zero, Option.some.injEq, Goal.ask.injEq] at goalFound
      obtain ⟨-, rfl, -⟩ := goalFound
      refine bySolve_of_smaller (fun y inside => ?_) ?_
      · simp only [solveSameVar, varPattern, inst_appTerm, inst_symTerm, inst_unknown, eqsUnknowns_cons,
          Finset.mem_union]
        exact .inr inside
      · simp only [solveSameVar, varPattern, inst_appTerm, inst_symTerm, inst_unknown, nodes]
        omega
    · simp [solveSameVar] at goalFound
  · -- `x = t`: the occurs check, substituting `t` for `x` in the rest, and solving what is left
    rcases passed with _ | _ | _ | passed
    · simp [solveEliminate, notOccursRelation] at goalFound
    · simp [solveEliminate, substituteEqsRelation] at goalFound
    · simp only [solveEliminate, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Goal.ask.injEq] at goalFound
      obtain ⟨-, rfl, -⟩ := goalFound
      simp only [solveEliminate, List.take_succ_cons, List.take_zero, List.forall_mem_cons, goalHolds, triple,
        varPattern, unit, inst_appTerm, inst_symTerm, inst_unknown] at before
      obtain ⟨occurs, equations, -⟩ := before
      have notIn := absent occurs
      have within := substituted equations
      refine bySolve_of_eliminated (x := θ 0) (by simp [solveEliminate, varPattern]) fun y inside => ?_
      have inOut := within inside
      simp only [Finset.mem_union, Finset.mem_erase] at inOut
      simp only [solveEliminate, varPattern, inst_appTerm, inst_symTerm, inst_unknown, eqsUnknowns_cons,
        termUnknowns_var, Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
      rcases inOut with ⟨different, inRest⟩ | inTerm
      · exact ⟨different, .inr inRest⟩
      · exact ⟨fun same => notIn (same ▸ inTerm), .inl (.inr inTerm)⟩
    · simp [solveEliminate] at goalFound
  · -- `c = c`, then the rest
    rcases passed with _ | passed
    · simp only [solveSameConst, List.getElem?_cons_zero, Option.some.injEq, Goal.ask.injEq] at goalFound
      obtain ⟨-, rfl, -⟩ := goalFound
      refine bySolve_of_smaller (fun y inside => ?_) ?_
      · simp only [solveSameConst, constPattern, inst_appTerm, inst_symTerm, inst_unknown, eqsUnknowns_cons,
          Finset.mem_union]
        exact .inr inside
      · simp only [solveSameConst, constPattern, inst_appTerm, inst_symTerm, inst_unknown, nodes]
        omega
    · simp [solveSameConst] at goalFound
  · -- `c = x`: substituting `c` for `x` in the rest, and solving what is left
    rcases passed with _ | _ | passed
    · simp [solveConstVar, substituteEqsRelation] at goalFound
    · simp only [solveConstVar, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Goal.ask.injEq] at goalFound
      obtain ⟨-, rfl, -⟩ := goalFound
      simp only [solveConstVar, List.take_succ_cons, List.take_zero, List.forall_mem_cons, goalHolds, triple,
        varPattern, constPattern, inst_appTerm, inst_symTerm, inst_unknown] at before
      obtain ⟨equations, -⟩ := before
      have within := substituted equations
      refine bySolve_of_eliminated (x := θ 1) (by simp [solveConstVar, varPattern, constPattern]) fun y inside => ?_
      have inOut := within inside
      simp only [termUnknowns_const, Finset.union_empty, Finset.mem_erase] at inOut
      simp only [solveConstVar, varPattern, constPattern, inst_appTerm, inst_symTerm, inst_unknown, eqsUnknowns_cons,
        termUnknowns_var, termUnknowns_const, Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
      exact ⟨inOut.1, .inr inOut.2⟩
    · simp [solveConstVar] at goalFound
  · -- `f(args) = x`: the occurs check, substituting for `x` in the rest, and solving what is left
    rcases passed with _ | _ | _ | passed
    · simp [solveAppVar, notOccursRelation] at goalFound
    · simp [solveAppVar, substituteEqsRelation] at goalFound
    · simp only [solveAppVar, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Goal.ask.injEq] at goalFound
      obtain ⟨-, rfl, -⟩ := goalFound
      simp only [solveAppVar, List.take_succ_cons, List.take_zero, List.forall_mem_cons, goalHolds, triple,
        varPattern, appPattern, unit, inst_appTerm, inst_symTerm, inst_unknown] at before
      obtain ⟨occurs, equations, -⟩ := before
      have notIn := absent occurs
      have within := substituted equations
      refine bySolve_of_eliminated (x := θ 2) (by simp [solveAppVar, varPattern, appPattern]) fun y inside => ?_
      have inOut := within inside
      simp only [Finset.mem_union, Finset.mem_erase] at inOut
      simp only [solveAppVar, varPattern, appPattern, inst_appTerm, inst_symTerm, inst_unknown, eqsUnknowns_cons,
        termUnknowns_var, termUnknowns_app, Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
      rcases inOut with ⟨different, inRest⟩ | inTerm
      · exact ⟨different, .inr inRest⟩
      · simp only [termUnknowns_app] at notIn inTerm
        exact ⟨fun same => notIn (same ▸ inTerm), .inl (.inl inTerm)⟩
    · simp [solveAppVar] at goalFound
  · -- `f(as) = f(bs)`: pairing the arguments before the rest, and solving what is left
    rcases passed with _ | _ | passed
    · simp [solveDecompose, pairArgsRelation] at goalFound
    · simp only [solveDecompose, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Goal.ask.injEq] at goalFound
      obtain ⟨-, rfl, -⟩ := goalFound
      simp only [solveDecompose, List.take_succ_cons, List.take_zero, List.forall_mem_cons, goalHolds, triple,
        inst_appTerm, inst_unknown] at before
      obtain ⟨pairing, -⟩ := before
      obtain ⟨within, smaller⟩ := paired pairing
      refine bySolve_of_smaller (fun y inside => ?_) ?_
      · have inOut := within inside
        simpa only [solveDecompose, appPattern, inst_appTerm, inst_symTerm, inst_unknown, eqsUnknowns_cons,
          termUnknowns_app] using inOut
      · simp only [solveDecompose, appPattern, inst_appTerm, inst_symTerm, inst_unknown, nodes]
        omega
    · simp [solveDecompose] at goalFound

end Facts

/-! ## Finite tables -/

/-- Relations 8 to 16, which descend by the check. -/
def checkedRelations : List ℕ := [8, 9, 10, 11, 12, 13, 14, 15, 16]

/-- **Ranks for the check**: telling numbers and positions apart lowest, then telling unknowns apart, then substituting
and the occurs check, then substituting in equations. Pairing arguments asks only itself. -/
def libraryRank (relation : ℕ) : ℕ :=
  if relation = 9 then 4
  else if relation = 8 ∨ relation = 10 ∨ relation = 11 ∨ relation = 13 then 3
  else if relation = 14 then 2
  else if relation = 16 then 1
  else 0

/-- **Parts for the check**: the row a substitution or an occurs check works on, the whole input otherwise. -/
def libraryPath (relation : ℕ) : List Bool :=
  if relation = 8 ∨ relation = 9 ∨ relation = 10 ∨ relation = 11 ∨ relation = 13 then [true] else []

/-- **Relations 8 to 16 pass the check of descent**, with no size facts. -/
theorem library_check :
    library.all (clauseCheck (fun _ => none) libraryRank libraryPath checkedRelations []) = true := by
  decide

section Tables

variable {R : Relations} {program : List Clause}

theorem library_valued (only : LibraryOnly program)
    (valued : ∀ arguments : List Expr, {value | R 0 arguments value}.Finite) {index : ℕ} {c : Clause}
    (found : program[index]? = some c) (low : 7 ≤ c.relation) (high : c.relation ≤ 16)
    (condition : RuleSyntax.ComputedConditions.Condition ℕ Tm) (member : Goal.query condition ∈ c.body)
    (arguments : List Expr) : {value | R condition.name arguments value}.Finite := by
  rw [library_query (only c (List.mem_of_getElem? found) low high) (mem_queried member)]
  exact valued arguments

/-- **Relations 8 to 16 descend by rank and part.** -/
theorem checked_descent (only : LibraryOnly program)
    (valued : ∀ arguments : List Expr, {value | R 0 arguments value}.Finite) :
    CallsDescend R program [] [] (byPart libraryRank libraryPath) (· ∈ checkedRelations) (· ∈ ([] : List ℕ)) := by
  have bounds : ∀ {relation : ℕ}, relation ∈ checkedRelations → 7 ≤ relation ∧ relation ≤ 16 := by
    intro relation inside
    simp only [checkedRelations, List.mem_cons, List.not_mem_nil, or_false] at inside
    omega
  refine callsDescend_of_covered (fact := fun _ => none) (clauses := library)
    (fun _ c found relevant condition member arguments => ?_) (fun _ inside => absurd inside List.not_mem_nil)
    (fun c member relevant => ?_) library_check (fun _ inside => absurd inside List.not_mem_nil)
    (fun _ inside => absurd inside List.not_mem_nil)
  · rcases relevant with inside | inTop
    · exact library_valued only valued found (bounds inside).1 (bounds inside).2 condition member arguments
    · exact absurd inTop List.not_mem_nil
  · rcases relevant with known | inside | settled
    · exact absurd known (by simp)
    · exact only c member (bounds inside).1 (bounds inside).2
    · exact absurd settled List.not_mem_nil

/-- **Every call of relations 8 to 16 is finite.** -/
theorem checked_finite (only : LibraryOnly program)
    (valued : ∀ arguments : List Expr, {value | R 0 arguments value}.Finite) {relation : ℕ} (low : 8 ≤ relation)
    (high : relation ≤ 16) (v : Expr) : CallFinite R program (relation, v) :=
  call_finite (checked_descent only valued) (relation, v) (by
    simp only [checkedRelations, List.mem_cons, List.not_mem_nil, or_false]
    omega)

/-- **Solving descends in the order of Martelli and Montanari, over relations 8 to 16 settled.** -/
theorem solve_descent (only : LibraryOnly program) (apart : ∀ a b : Expr, R 0 [a, b] (.sym 0) → a ≠ b)
    (valued : ∀ arguments : List Expr, {value | R 0 arguments value}.Finite) :
    CallsDescend R program [] [] bySolve (fun relation => relation = 7)
      (fun relation => 8 ≤ relation ∧ relation ≤ 16) where
  wf := bySolve_wf
  seeds := fun _ inside => absurd inside List.not_mem_nil
  hosted := fun _ inside => absurd inside List.not_mem_nil
  closed := fun _ c found isSolve _ _ _ _ goalFound =>
    solve_asked (only c (List.mem_of_getElem? found) (by omega) (by omega)) isSolve (mem_asked goalFound)
  settledClosed := fun _ c found settledHere _ _ _ _ goalFound =>
    checked_asked (only c (List.mem_of_getElem? found) (by omega) settledHere.2) settledHere.1 settledHere.2
      (mem_asked goalFound)
  settledFinite := fun _ v settledHere => checked_finite only valued settledHere.1 settledHere.2 v
  descends := fun _ c found isSolve θ _ _ _ _ goalFound inNext before =>
    solve_descends only apart (only c (List.mem_of_getElem? found) (by omega) (by omega)) isSolve θ goalFound inNext
      before
  moded := fun _ c found relevant => relevant.elim
    (fun isSolve => library_moded c (only c (List.mem_of_getElem? found) (by omega) (by omega)))
    fun inTop => absurd inTop List.not_mem_nil
  valued := fun _ c found relevant condition member arguments => relevant.elim
    (fun isSolve => library_valued only valued found (by omega) (by omega) condition member arguments)
    fun inTop => absurd inTop List.not_mem_nil

/-- **Every call of the library is finite**: it has finitely many instances, answers and calls reached, in every
program whose relations 7 to 16 have only the library's clauses — when the condition that tells names apart holds only
of different rows and has finitely many values. -/
theorem library_callFinite (only : LibraryOnly program) (apart : ∀ a b : Expr, R 0 [a, b] (.sym 0) → a ≠ b)
    (valued : ∀ arguments : List Expr, {value | R 0 arguments value}.Finite) {relation : ℕ} (low : 7 ≤ relation)
    (high : relation ≤ 16) (v : Expr) : CallFinite R program (relation, v) := by
  rcases Nat.lt_or_eq_of_le low with above | same
  · exact checked_finite only valued above high v
  · subst same
    exact call_finite (solve_descent only apart valued) (7, v) rfl

end Tables

/-! ## The compiled programs -/

/-- **The source's freshness check holds only of different rows.** -/
theorem premiseRelations_apart (relEnv : RelationEnv) (language : LanguageDef.Source) :
    ∀ a b : Expr, DemandRules.premiseRelations relEnv language 0 [a, b] (.sym 0) → a ≠ b := by
  rintro a b (⟨relation, request, row, -, arguments, -, -⟩ | ⟨name, term, arguments, -, fresh⟩) same
  · simp at arguments
  · simp only [List.cons.injEq, and_true] at arguments
    obtain ⟨rfl, rfl⟩ := arguments
    obtain rfl := RootRewritesOnTheStep.encode_injective same
    exact Mettapedia.OSLF.MeTTaIL.Substitution.isFresh_fvar_neq fresh rfl

/-- **Every compiled program has only the library's clauses at relations 7 to 16**, and so has its run rule by rule. -/
theorem compiled_libraryOnly {language : LanguageDef.Source} {supply : List String} {program : List Clause}
    (computed : EquationRules.clausesOf language supply = .ok program) :
    LibraryOnly (Compiler.perRuleProgram language program) := by
  intro c inside low high
  rcases List.mem_append.mp inside with inProgram | inHosted
  · obtain ⟨ruleCs, equationCs, rulesComputed, equationsComputed, rfl⟩ := EquationRules.clausesOf_eq computed
    obtain ⟨-, rulesOnly⟩ := DemandRules.ruleClauses_spec rulesComputed
    obtain ⟨-, equationsOnly⟩ := EquationRules.allEquationClauses_spec equationsComputed
    have ruleRelation : ∀ c ∈ ruleCs, c.relation = 0 := fun c inside => by
      obtain ⟨rule, -, lowered⟩ := rulesOnly c inside
      exact DemandRules.readTriple_relation lowered
    have equationRelation : ∀ c ∈ equationCs, c.relation = 1 := fun c inside => by
      obtain ⟨e, eIn, isOf⟩ := equationsOnly c inside
      exact EquationRules.GeneratorClause.relation (.inl ⟨e, eIn, isOf⟩)
    rcases EquationRules.programOf_relation ruleRelation equationRelation inProgram with
      ⟨-, r⟩ | ⟨-, -, r⟩ | ⟨-, r, -⟩ | ⟨-, r, -⟩ | ⟨-, r, -⟩ | ⟨-, r, -⟩ | ⟨-, r⟩ |
      ⟨-, ⟨-, r⟩ | ⟨-, -, r⟩ | ⟨-, r⟩ | ⟨inLaw, -, -⟩ | ⟨-, r, -⟩ | ⟨-, r, -⟩⟩
    all_goals try omega
    rcases EquationRules.lawProgramClauses_relation inLaw with ⟨-, r, -⟩ | ⟨-, r⟩ | ⟨inUnification, -, -⟩ |
      ⟨inDiffer, -, -⟩ | ⟨-, r⟩ | ⟨-, r⟩ | ⟨-, r, -⟩ | ⟨-, r⟩
    all_goals try omega
    · exact List.mem_append_left _ inUnification
    · exact List.mem_append_right _ inDiffer
  · rcases Compiler.mem_hostedClauses.mp inHosted with ⟨d, -, -, rfl⟩ | ⟨-, rfl⟩
    · simp [Compiler.placedClause, EquationRules.moveRelation] at high
    · simp [EquationRules.equationMoveClause, EquationRules.moveRelation] at high

/-- The relations of the library. -/
def librarySettled : List ℕ := [7, 8, 9, 10, 11, 12, 13, 14, 15, 16]

/-- **A check that passes with the library settled saturates the run rule by rule**, at every term: the settled calls
are finite by `library_callFinite`. -/
theorem perRule_saturates_of_libraryCheck (relEnv : RelationEnv) {language : LanguageDef.Source} {supply : List String}
    {program : List Clause} (computed : EquationRules.clausesOf language supply = .ok program)
    {fact : ℕ → Option ℤ} {rank : ℕ → ℕ} {path : ℕ → List Bool} {within : List ℕ}
    (checked : descentCheck fact rank path within librarySettled (Compiler.perRuleProgram language program) []
      (Compiler.hostedIndices language program) = true) (terms : Expr → Prop) :
    Saturation.Saturates (DemandRules.premiseRelations relEnv language) terms
      (Compiler.perRuleRules language program) := by
  refine perRule_saturates_of_check relEnv language program (fun relation inside v => ?_) checked terms
  have bounds : 7 ≤ relation ∧ relation ≤ 16 := by
    simp only [librarySettled, List.mem_cons, List.not_mem_nil, or_false] at inside
    omega
  exact library_callFinite (compiled_libraryOnly computed) (premiseRelations_apart relEnv language)
    (premiseRelations_finite relEnv language 0) bounds.1 bounds.2 v

/-! ## Controls -/

namespace Controls

open Mettapedia.GSLT.Compilation.Hosting.Premises.DescentCheck.Controls (noConditions noConditions_finite)

/-- **The library alone has finite tables at every call**, with no conditions. -/
theorem library_finite {relation : ℕ} (low : 7 ≤ relation) (high : relation ≤ 16) (v : Expr) :
    CallFinite noConditions library (relation, v) :=
  library_callFinite (fun _ member _ _ => member) (fun _ _ holds => holds.elim) (noConditions_finite 0) low high v

/-- **An elimination does not pass the check of descent** with the ranks and parts that settle relations 8 to 16: it
asks to solve the equations a substitution returns, which no part of its input bounds. Its descent is in the number of
unknowns. -/
theorem eliminate_not_checked :
    clauseCheck (fun _ => none) libraryRank libraryPath (7 :: checkedRelations) [] solveEliminate = false := by
  decide

end Controls

#print axioms library_callFinite
#print axioms premiseRelations_apart
#print axioms compiled_libraryOnly
#print axioms perRule_saturates_of_libraryCheck
#print axioms Controls.library_finite
#print axioms Controls.eliminate_not_checked

end Mettapedia.GSLT.Compilation.Hosting.Premises.UnificationTables
