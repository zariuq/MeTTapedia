import Mettapedia.GSLT.Compilation.Uniform.ScopeClauses
import Mettapedia.GSLT.LanguageDef.ContextSubstitution

/-!
# Renaming bound indices, as clauses

A renaming acts on the indices of a term at or beyond a cutoff (`ContextSubstitution.renameAmbientBVarsAt`): an
index below the cutoff is bound inside the term and stays, and the index `cutoff + i` goes to `cutoff + ρ i`. A
renaming is finite data (`Renaming`): targets for the first indices past the cutoff, and a base that the indices past
the targets go to in order. So it is a row (`renamingRow`) that a clause reads. The exchange of the two innermost
binders, as in the exchange of two restrictions of the π-calculus, is `⟨[1, 0], 2⟩`.

The clauses derive exactly the renaming of a term (`rename_iff`), and its preimage: every term the renaming sends to a
given term (`preimage_iff`). A bound occurrence is handled by recursion on the cutoff, so no index is subtracted: at
cutoff zero the index itself is renamed (`renamedIndex_iff`, `preimageIndex_iff`), and under a positive cutoff index
zero stays and a successor index goes as its predecessor goes, one binder out.

Weakening is the renaming by a shift (`rename_shift`), so on a shift the clauses derive what the lift clauses derive
(`rename_shift_iff_lift`), and lowering is the preimage of a shift (`preimage_shift_iff_lower`).
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Uniform.RenamingClauses

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Substitution (liftBVars)
open Mettapedia.GSLT.LanguageDef.ContextSubstitution (renameAmbientBVarsAt renameAmbientBVarsAt_add_eq_liftBVars)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.Presentation.Schematic
open RuleSyntax.ComputedConditions (Relations)
open RootRewritesOnTheStep (symTerm appTerm encode encodeList numeral)
open DemandTransformation (Goal Clause Moded goalHolds DerivesAt Derives derives_of_clause pick)
open UnificationClauses (listRow unit triple)
open ScopeClauses (succTerm bvarTerm addRelation liftRelation lowerRelation ScopeProgram LowerProgram add_sound
  add_complete)
open PatternRows (numeral_zero_inv numeral_succ_inv encode_bvar_inv encode_fvar_inv encode_apply_inv
  encode_lambda_inv encode_multiLambda_inv encode_subst_inv encode_collection_inv encodeList_nil_inv
  encodeList_cons_inv)

/-! ## Renamings -/

/-- A renaming of the indices at or beyond a cutoff: past the cutoff, index `i` goes to `targets[i]` when
`i < targets.length`, and to `i - targets.length + base` otherwise. -/
structure Renaming where
  targets : List ℕ
  base : ℕ
  deriving DecidableEq, Repr

/-- Where a renaming sends an index past the cutoff. -/
def Renaming.apply (ρ : Renaming) (index : ℕ) : ℕ :=
  ρ.targets.getD index (index - ρ.targets.length + ρ.base)

/-- Weakening by `shift` binders, as a renaming. -/
def Renaming.shift (shift : ℕ) : Renaming := ⟨[], shift⟩

/-- The row of a renaming: the list of its targets and its base. -/
def renamingRow (ρ : Renaming) : Expr :=
  .app (UnificationClauses.listRow (ρ.targets.map numeral)) (numeral ρ.base)

/-- Index zero goes to the first target. -/
theorem Renaming.apply_cons_zero (target : ℕ) (targets : List ℕ) (base : ℕ) :
    (⟨target :: targets, base⟩ : Renaming).apply 0 = target :=
  List.getD_cons_zero

/-- A successor index goes where its predecessor goes under the later targets. -/
theorem Renaming.apply_cons_succ (target : ℕ) (targets : List ℕ) (base index : ℕ) :
    (⟨target :: targets, base⟩ : Renaming).apply (index + 1) = (⟨targets, base⟩ : Renaming).apply index := by
  show (target :: targets).getD (index + 1) (index + 1 - (targets.length + 1) + base) =
    targets.getD index (index - targets.length + base)
  rw [List.getD_cons_succ, Nat.add_sub_add_right]

/-- The shift by `shift` binders adds `shift` to every index. -/
theorem Renaming.apply_shift (shift index : ℕ) : (Renaming.shift shift).apply index = index + shift := by
  show index - 0 + shift = index + shift
  rw [Nat.sub_zero]

/-- Past the targets, base zero leaves every index. -/
theorem Renaming.apply_nil_zero (index : ℕ) : (⟨[], 0⟩ : Renaming).apply index = index :=
  Renaming.apply_shift 0 index

/-- Past the targets, a successor base adds one. -/
theorem Renaming.apply_nil_succ (base index : ℕ) :
    (⟨[], base + 1⟩ : Renaming).apply index = (⟨[], base⟩ : Renaming).apply index + 1 := by
  show (Renaming.shift (base + 1)).apply index = (Renaming.shift base).apply index + 1
  rw [Renaming.apply_shift, Renaming.apply_shift, Nat.add_assoc]

/-! ## Renaming a bound occurrence -/

/-- At cutoff zero, an index is renamed. -/
theorem rename_bvar_zero (rename : ℕ → ℕ) (index : ℕ) :
    renameAmbientBVarsAt rename 0 (.bvar index) = .bvar (rename index) := by
  rw [renameAmbientBVarsAt, ite_eq_right (by omega), Nat.zero_add, Nat.sub_zero]

/-- Index zero is below a positive cutoff, and stays. -/
theorem rename_succ_bvar_zero (rename : ℕ → ℕ) (cutoff : ℕ) :
    renameAmbientBVarsAt rename (cutoff + 1) (.bvar 0) = .bvar 0 := by
  rw [renameAmbientBVarsAt, ite_eq_left (by omega)]

/-- **Under one more binder, a successor index goes as its predecessor goes, one binder out.** -/
theorem rename_succ_bvar_succ (rename : ℕ → ℕ) (cutoff index renamed : ℕ)
    (out : renameAmbientBVarsAt rename cutoff (.bvar index) = .bvar renamed) :
    renameAmbientBVarsAt rename (cutoff + 1) (.bvar (index + 1)) = .bvar (renamed + 1) := by
  rw [renameAmbientBVarsAt] at out ⊢
  by_cases below : index < cutoff
  · rw [ite_eq_left below, Pattern.bvar.injEq] at out
    rw [ite_eq_left (by omega), out]
  · rw [ite_eq_right below, Pattern.bvar.injEq] at out
    rw [ite_eq_right (by omega), Nat.add_sub_add_right, ← out, Nat.add_right_comm]

/-- A bound occurrence renames to a bound occurrence. -/
theorem rename_bvar_exists (rename : ℕ → ℕ) (cutoff index : ℕ) :
    ∃ renamed, renameAmbientBVarsAt rename cutoff (.bvar index) = .bvar renamed := by
  by_cases below : index < cutoff
  · exact ⟨index, by rw [renameAmbientBVarsAt, ite_eq_left below]⟩
  · exact ⟨cutoff + rename (index - cutoff), by rw [renameAmbientBVarsAt, ite_eq_right below]⟩

/-- **Weakening is the renaming by a shift.** -/
theorem rename_shift (cutoff shift : ℕ) (pattern : Pattern) :
    renameAmbientBVarsAt (Renaming.shift shift).apply cutoff pattern = liftBVars cutoff shift pattern := by
  rw [show (Renaming.shift shift).apply = fun index => index + shift from funext (Renaming.apply_shift shift)]
  exact renameAmbientBVarsAt_add_eq_liftBVars cutoff shift pattern

/-! ## Reading renamings off their rows -/

theorem listRow_numerals_nil_inv {targets : List ℕ} (same : Expr.sym 0 = listRow (targets.map numeral)) :
    targets = [] := by
  cases targets with
  | nil => rfl
  | cons _ _ => simp [listRow] at same

theorem listRow_numerals_cons_inv {targets : List ℕ} {a b : Expr}
    (same : Expr.app a b = listRow (targets.map numeral)) :
    ∃ target rest, targets = target :: rest ∧ a = numeral target ∧ b = listRow (rest.map numeral) := by
  cases targets with
  | nil => simp [listRow] at same
  | cons target rest =>
      simp only [List.map_cons, listRow, Expr.app.injEq] at same
      exact ⟨target, rest, rfl, same.1, same.2⟩

/-- A row of a renaming with no targets is the row of its base. -/
theorem renamingRow_nil_inv {targets : List ℕ} {base : ℕ} {b : Expr}
    (same : Expr.app (.sym 0) b = renamingRow ⟨targets, base⟩) : targets = [] ∧ b = numeral base := by
  simp only [renamingRow, Expr.app.injEq] at same
  exact ⟨listRow_numerals_nil_inv same.1, same.2⟩

/-- A row of a renaming with a first target is that target and the row of the later targets. -/
theorem renamingRow_cons_inv {targets : List ℕ} {base : ℕ} {a b c : Expr}
    (same : Expr.app (.app a b) c = renamingRow ⟨targets, base⟩) :
    ∃ target rest, targets = target :: rest ∧ a = numeral target ∧ Expr.app b c = renamingRow ⟨rest, base⟩ := by
  simp only [renamingRow, Expr.app.injEq] at same
  obtain ⟨listIs, baseIs⟩ := same
  obtain ⟨target, rest, rfl, targetIs, restIs⟩ := listRow_numerals_cons_inv listIs
  subst restIs baseIs
  exact ⟨target, rest, rfl, targetIs, rfl⟩

/-! ## The clauses -/

/-- The relation of renaming the indices of a term. -/
def renameRelation : ℕ := 52

/-- The relation of renaming the indices of a list of terms. -/
def renameListRelation : ℕ := 53

/-- The relation of the index a renaming sends an index to. -/
def renamedIndexRelation : ℕ := 54

/-- The relation of the terms a renaming sends to a term: the converse of renaming. -/
def preimageRelation : ℕ := 55

/-- The relation of the lists of terms a renaming sends to a list of terms. -/
def preimageListRelation : ℕ := 56

/-- The relation of the indices a renaming sends to an index. -/
def preimageIndexRelation : ℕ := 57

/-- At cutoff zero, an index is renamed. -/
def renameHere : Clause :=
  { relation := renameRelation, input := triple (symTerm 0) (.var 0) (bvarTerm (.var 1)),
    output := bvarTerm (.var 2), body := [.ask renamedIndexRelation (appTerm (.var 0) (.var 1)) (.var 2)] }

/-- Index zero is below a positive cutoff, and stays. -/
def renameZero : Clause :=
  { relation := renameRelation, input := triple (succTerm (.var 0)) (.var 1) (bvarTerm (symTerm 0)),
    output := bvarTerm (symTerm 0), body := [] }

/-- Under a positive cutoff, a successor index goes as its predecessor goes, one binder out. -/
def renameSucc : Clause :=
  { relation := renameRelation, input := triple (succTerm (.var 0)) (.var 1) (bvarTerm (succTerm (.var 2))),
    output := bvarTerm (succTerm (.var 3)),
    body := [.ask renameRelation (triple (.var 0) (.var 1) (bvarTerm (.var 2))) (bvarTerm (.var 3))] }

def renameFvar : Clause :=
  { relation := renameRelation, input := triple (.var 0) (.var 1) (appTerm (symTerm 1) (.var 2)),
    output := appTerm (symTerm 1) (.var 2), body := [] }

def renameApply : Clause :=
  { relation := renameRelation,
    input := triple (.var 0) (.var 1) (appTerm (symTerm 2) (appTerm (.var 2) (.var 3))),
    output := appTerm (symTerm 2) (appTerm (.var 2) (.var 4)),
    body := [.ask renameListRelation (triple (.var 0) (.var 1) (.var 3)) (.var 4)] }

def renameLambda : Clause :=
  { relation := renameRelation,
    input := triple (.var 0) (.var 1) (appTerm (symTerm 3) (appTerm (.var 2) (.var 3))),
    output := appTerm (symTerm 3) (appTerm (.var 2) (.var 4)),
    body := [.ask renameRelation (triple (succTerm (.var 0)) (.var 1) (.var 3)) (.var 4)] }

def renameMultiLambda : Clause :=
  { relation := renameRelation,
    input := triple (.var 0) (.var 1) (appTerm (symTerm 4) (appTerm (.var 2) (appTerm (.var 3) (.var 4)))),
    output := appTerm (symTerm 4) (appTerm (.var 2) (appTerm (.var 3) (.var 6))),
    body := [.ask addRelation (appTerm (.var 0) (.var 2)) (.var 5),
      .ask renameRelation (triple (.var 5) (.var 1) (.var 4)) (.var 6)] }

def renameSubst : Clause :=
  { relation := renameRelation,
    input := triple (.var 0) (.var 1) (appTerm (symTerm 5) (appTerm (.var 2) (.var 3))),
    output := appTerm (symTerm 5) (appTerm (.var 4) (.var 5)),
    body := [.ask renameRelation (triple (succTerm (.var 0)) (.var 1) (.var 2)) (.var 4),
      .ask renameRelation (triple (.var 0) (.var 1) (.var 3)) (.var 5)] }

def renameCollection : Clause :=
  { relation := renameRelation,
    input := triple (.var 0) (.var 1) (appTerm (symTerm 6) (appTerm (.var 2) (appTerm (.var 3) (.var 4)))),
    output := appTerm (symTerm 6) (appTerm (.var 2) (appTerm (.var 5) (.var 4))),
    body := [.ask renameListRelation (triple (.var 0) (.var 1) (.var 3)) (.var 5)] }

def renameNil : Clause :=
  { relation := renameListRelation, input := triple (.var 0) (.var 1) (symTerm 0), output := symTerm 0,
    body := [] }

def renameCons : Clause :=
  { relation := renameListRelation, input := triple (.var 0) (.var 1) (appTerm (.var 2) (.var 3)),
    output := appTerm (.var 4) (.var 5),
    body := [.ask renameRelation (triple (.var 0) (.var 1) (.var 2)) (.var 4),
      .ask renameListRelation (triple (.var 0) (.var 1) (.var 3)) (.var 5)] }

/-- Index zero goes to the first target. -/
def renamedIndexHere : Clause :=
  { relation := renamedIndexRelation,
    input := appTerm (appTerm (appTerm (.var 0) (.var 1)) (.var 2)) (symTerm 0), output := .var 0, body := [] }

/-- A successor index goes where its predecessor goes under the later targets. -/
def renamedIndexLater : Clause :=
  { relation := renamedIndexRelation,
    input := appTerm (appTerm (appTerm (.var 0) (.var 1)) (.var 2)) (succTerm (.var 3)), output := .var 4,
    body := [.ask renamedIndexRelation (appTerm (appTerm (.var 1) (.var 2)) (.var 3)) (.var 4)] }

/-- Past the targets, base zero leaves an index. -/
def renamedIndexBeyondZero : Clause :=
  { relation := renamedIndexRelation, input := appTerm (appTerm (symTerm 0) (symTerm 0)) (.var 0),
    output := .var 0, body := [] }

/-- Past the targets, a successor base adds one. -/
def renamedIndexBeyondSucc : Clause :=
  { relation := renamedIndexRelation, input := appTerm (appTerm (symTerm 0) (succTerm (.var 0))) (.var 1),
    output := succTerm (.var 2),
    body := [.ask renamedIndexRelation (appTerm (appTerm (symTerm 0) (.var 0)) (.var 1)) (.var 2)] }

/-- At cutoff zero, the preimages of an index are the preimages under the renaming. -/
def preimageHere : Clause :=
  { relation := preimageRelation, input := triple (symTerm 0) (.var 0) (bvarTerm (.var 1)),
    output := bvarTerm (.var 2), body := [.ask preimageIndexRelation (appTerm (.var 0) (.var 1)) (.var 2)] }

/-- Under a positive cutoff, index zero is its own only preimage. -/
def preimageZero : Clause :=
  { relation := preimageRelation, input := triple (succTerm (.var 0)) (.var 1) (bvarTerm (symTerm 0)),
    output := bvarTerm (symTerm 0), body := [] }

/-- Under a positive cutoff, the preimages of a successor index are the successors of the preimages of its
predecessor, one binder out. -/
def preimageSucc : Clause :=
  { relation := preimageRelation, input := triple (succTerm (.var 0)) (.var 1) (bvarTerm (succTerm (.var 2))),
    output := bvarTerm (succTerm (.var 3)),
    body := [.ask preimageRelation (triple (.var 0) (.var 1) (bvarTerm (.var 2))) (bvarTerm (.var 3))] }

def preimageFvar : Clause :=
  { relation := preimageRelation, input := triple (.var 0) (.var 1) (appTerm (symTerm 1) (.var 2)),
    output := appTerm (symTerm 1) (.var 2), body := [] }

def preimageApply : Clause :=
  { relation := preimageRelation,
    input := triple (.var 0) (.var 1) (appTerm (symTerm 2) (appTerm (.var 2) (.var 3))),
    output := appTerm (symTerm 2) (appTerm (.var 2) (.var 4)),
    body := [.ask preimageListRelation (triple (.var 0) (.var 1) (.var 3)) (.var 4)] }

def preimageLambda : Clause :=
  { relation := preimageRelation,
    input := triple (.var 0) (.var 1) (appTerm (symTerm 3) (appTerm (.var 2) (.var 3))),
    output := appTerm (symTerm 3) (appTerm (.var 2) (.var 4)),
    body := [.ask preimageRelation (triple (succTerm (.var 0)) (.var 1) (.var 3)) (.var 4)] }

def preimageMultiLambda : Clause :=
  { relation := preimageRelation,
    input := triple (.var 0) (.var 1) (appTerm (symTerm 4) (appTerm (.var 2) (appTerm (.var 3) (.var 4)))),
    output := appTerm (symTerm 4) (appTerm (.var 2) (appTerm (.var 3) (.var 6))),
    body := [.ask addRelation (appTerm (.var 0) (.var 2)) (.var 5),
      .ask preimageRelation (triple (.var 5) (.var 1) (.var 4)) (.var 6)] }

def preimageSubst : Clause :=
  { relation := preimageRelation,
    input := triple (.var 0) (.var 1) (appTerm (symTerm 5) (appTerm (.var 2) (.var 3))),
    output := appTerm (symTerm 5) (appTerm (.var 4) (.var 5)),
    body := [.ask preimageRelation (triple (succTerm (.var 0)) (.var 1) (.var 2)) (.var 4),
      .ask preimageRelation (triple (.var 0) (.var 1) (.var 3)) (.var 5)] }

def preimageCollection : Clause :=
  { relation := preimageRelation,
    input := triple (.var 0) (.var 1) (appTerm (symTerm 6) (appTerm (.var 2) (appTerm (.var 3) (.var 4)))),
    output := appTerm (symTerm 6) (appTerm (.var 2) (appTerm (.var 5) (.var 4))),
    body := [.ask preimageListRelation (triple (.var 0) (.var 1) (.var 3)) (.var 5)] }

def preimageNil : Clause :=
  { relation := preimageListRelation, input := triple (.var 0) (.var 1) (symTerm 0), output := symTerm 0,
    body := [] }

def preimageCons : Clause :=
  { relation := preimageListRelation, input := triple (.var 0) (.var 1) (appTerm (.var 2) (.var 3)),
    output := appTerm (.var 4) (.var 5),
    body := [.ask preimageRelation (triple (.var 0) (.var 1) (.var 2)) (.var 4),
      .ask preimageListRelation (triple (.var 0) (.var 1) (.var 3)) (.var 5)] }

/-- Index zero is a preimage of the first target. -/
def preimageIndexHere : Clause :=
  { relation := preimageIndexRelation,
    input := appTerm (appTerm (appTerm (.var 0) (.var 1)) (.var 2)) (.var 0), output := symTerm 0, body := [] }

/-- The successor of a preimage under the later targets is a preimage. -/
def preimageIndexLater : Clause :=
  { relation := preimageIndexRelation,
    input := appTerm (appTerm (appTerm (.var 0) (.var 1)) (.var 2)) (.var 3), output := succTerm (.var 4),
    body := [.ask preimageIndexRelation (appTerm (appTerm (.var 1) (.var 2)) (.var 3)) (.var 4)] }

/-- Past the targets, base zero: an index is its own preimage. -/
def preimageIndexBeyondZero : Clause :=
  { relation := preimageIndexRelation, input := appTerm (appTerm (symTerm 0) (symTerm 0)) (.var 0),
    output := .var 0, body := [] }

/-- Past the targets, a successor base: the preimages of a successor are the preimages of its predecessor. -/
def preimageIndexBeyondSucc : Clause :=
  { relation := preimageIndexRelation,
    input := appTerm (appTerm (symTerm 0) (succTerm (.var 0))) (succTerm (.var 1)), output := .var 2,
    body := [.ask preimageIndexRelation (appTerm (appTerm (symTerm 0) (.var 0)) (.var 1)) (.var 2)] }

/-- **The clauses of renaming**: a term, a list of terms, an index. -/
def renameClauses : List Clause :=
  [renameHere, renameZero, renameSucc, renameFvar, renameApply, renameLambda, renameMultiLambda, renameSubst,
    renameCollection, renameNil, renameCons, renamedIndexHere, renamedIndexLater, renamedIndexBeyondZero,
    renamedIndexBeyondSucc]

/-- **The clauses of preimages**: the converse of renaming a term, a list of terms, an index. -/
def preimageClauses : List Clause :=
  [preimageHere, preimageZero, preimageSucc, preimageFvar, preimageApply, preimageLambda, preimageMultiLambda,
    preimageSubst, preimageCollection, preimageNil, preimageCons, preimageIndexHere, preimageIndexLater,
    preimageIndexBeyondZero, preimageIndexBeyondSucc]

/-- **The clauses of renamings.** -/
def renamingClauses : List Clause := renameClauses ++ preimageClauses

theorem renamingClauses_moded : ∀ c ∈ renamingClauses, Moded c := by
  intro c inside
  simp only [renamingClauses, renameClauses, preimageClauses, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact DemandTransformation.moded_of_check (by decide)

theorem renameClauses_relation :
    ∀ c ∈ renameClauses, renameRelation ≤ c.relation ∧ c.relation ≤ renamedIndexRelation := by decide

theorem preimageClauses_relation :
    ∀ c ∈ preimageClauses, preimageRelation ≤ c.relation ∧ c.relation ≤ preimageIndexRelation := by decide

theorem renamingClauses_relation :
    ∀ c ∈ renamingClauses, renameRelation ≤ c.relation ∧ c.relation ≤ preimageIndexRelation := by decide

/-- A program with the clauses of renamings. -/
structure RenamingProgram (program : List Clause) : Prop where
  scope : ScopeClauses.ScopeProgram program
  included : ∀ c ∈ renamingClauses, c ∈ program
  only : ∀ c ∈ program, renameRelation ≤ c.relation → c.relation ≤ preimageIndexRelation → c ∈ renamingClauses

section Derivations

variable {R : Relations} {program : List Clause}

theorem renameClause_of (renames : RenamingProgram program) {c : Clause} (member : c ∈ program) {r : ℕ}
    (isR : c.relation = r) (low : renameRelation ≤ r) (high : r ≤ renamedIndexRelation) : c ∈ renameClauses := by
  have inside := renames.only c member (by rw [isR]; exact low) (by rw [isR]; exact high.trans (by decide))
  rcases List.mem_append.mp inside with inRename | inPreimage
  · exact inRename
  · have bounds := preimageClauses_relation c inPreimage
    simp only [preimageRelation, renamedIndexRelation] at bounds high
    omega

theorem preimageClause_of (renames : RenamingProgram program) {c : Clause} (member : c ∈ program) {r : ℕ}
    (isR : c.relation = r) (low : preimageRelation ≤ r) (high : r ≤ preimageIndexRelation) :
    c ∈ preimageClauses := by
  have inside := renames.only c member
    (by rw [isR]; exact (show renameRelation ≤ preimageRelation by decide).trans low) (by rw [isR]; exact high)
  rcases List.mem_append.mp inside with inRename | inPreimage
  · have bounds := renameClauses_relation c inRename
    simp only [renamedIndexRelation, preimageRelation] at bounds low
    omega
  · exact inPreimage

/-! ## Renaming an index -/

/-- **A derived renamed index is the renamed index.** -/
theorem renamedIndex_sound (renames : RenamingProgram program) : ∀ (depth : ℕ) (ρ : Renaming) (index : ℕ)
    (w : Expr), DerivesAt R program depth renamedIndexRelation (.app (renamingRow ρ) (numeral index)) w →
      w = numeral (ρ.apply index)
  | 0, _, _, _, derived => derived.elim
  | depth + 1, ⟨targets, base⟩, index, w, derived => by
      obtain ⟨cl, member, isR, θ, input, output, goals⟩ := derived
      have inside := renameClause_of renames member isR (by decide) (le_refl _)
      simp only [renameClauses, List.mem_cons, List.not_mem_nil, or_false] at inside
      rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact absurd isR (by decide)
        | skip
      · simp only [renamedIndexHere, RootRewritesOnTheStep.inst_appTerm, RootRewritesOnTheStep.inst_symTerm,
          DemandTransformation.inst_unknown, Expr.app.injEq] at input output
        obtain ⟨rowIs, indexIs⟩ := input
        obtain ⟨target, rest, rfl, targetIs, -⟩ := renamingRow_cons_inv rowIs
        obtain rfl := numeral_zero_inv indexIs
        rw [← output, targetIs, Renaming.apply_cons_zero]
      · simp only [renamedIndexLater, succTerm, RootRewritesOnTheStep.inst_appTerm,
          RootRewritesOnTheStep.inst_symTerm, DemandTransformation.inst_unknown, Expr.app.injEq] at input output
        obtain ⟨rowIs, succIs⟩ := input
        obtain ⟨target, rest, rfl, -, restIs⟩ := renamingRow_cons_inv rowIs
        obtain ⟨index, rfl, indexIs⟩ := numeral_succ_inv succIs
        have asked := goals _ List.mem_cons_self
        simp only [goalHolds, RootRewritesOnTheStep.inst_appTerm, DemandTransformation.inst_unknown, restIs,
          indexIs] at asked
        rw [← output, renamedIndex_sound renames depth ⟨rest, base⟩ index _ asked, Renaming.apply_cons_succ]
      · simp only [renamedIndexBeyondZero, RootRewritesOnTheStep.inst_appTerm, RootRewritesOnTheStep.inst_symTerm,
          DemandTransformation.inst_unknown, Expr.app.injEq] at input output
        obtain ⟨rowIs, indexIs⟩ := input
        obtain ⟨rfl, baseIs⟩ := renamingRow_nil_inv rowIs
        obtain rfl := numeral_zero_inv baseIs
        rw [← output, indexIs, Renaming.apply_nil_zero]
      · simp only [renamedIndexBeyondSucc, succTerm, RootRewritesOnTheStep.inst_appTerm,
          RootRewritesOnTheStep.inst_symTerm, DemandTransformation.inst_unknown, Expr.app.injEq] at input output
        obtain ⟨rowIs, indexIs⟩ := input
        obtain ⟨rfl, succIs⟩ := renamingRow_nil_inv rowIs
        obtain ⟨base, rfl, baseIs⟩ := numeral_succ_inv succIs
        have asked := goals _ List.mem_cons_self
        simp only [goalHolds, RootRewritesOnTheStep.inst_appTerm, RootRewritesOnTheStep.inst_symTerm,
          DemandTransformation.inst_unknown, baseIs, indexIs] at asked
        rw [← output, renamedIndex_sound renames depth ⟨[], base⟩ index _ asked, Renaming.apply_nil_succ]
        rfl

/-- **Every renamed index is derived.** -/
theorem renamedIndex_complete (renames : RenamingProgram program) (ρ : Renaming) (index : ℕ) :
    Derives R program renamedIndexRelation (.app (renamingRow ρ) (numeral index)) (numeral (ρ.apply index)) := by
  obtain ⟨targets, base⟩ := ρ
  induction targets generalizing index with
  | nil =>
      induction base with
      | zero =>
          have clause := derives_of_clause (R := R)
            (renames.included renamedIndexBeyondZero (by simp [renamingClauses, renameClauses]))
            (pick [numeral index]) (fun _ inside => absurd inside List.not_mem_nil)
          rw [Renaming.apply_nil_zero]
          simpa [renamedIndexBeyondZero, pick, renamingRow, listRow, numeral] using clause
      | succ base inner =>
          have clause := derives_of_clause (R := R)
            (renames.included renamedIndexBeyondSucc (by simp [renamingClauses, renameClauses]))
            (pick [numeral base, numeral index, numeral ((⟨[], base⟩ : Renaming).apply index)])
            (fun g inside => by
              simp only [renamedIndexBeyondSucc, List.mem_cons, List.not_mem_nil, or_false] at inside
              subst inside
              simpa [goalHolds, pick, renamingRow, listRow] using inner)
          rw [Renaming.apply_nil_succ]
          simpa [renamedIndexBeyondSucc, succTerm, pick, renamingRow, listRow, numeral] using clause
  | cons target rest inner =>
      cases index with
      | zero =>
          have clause := derives_of_clause (R := R)
            (renames.included renamedIndexHere (by simp [renamingClauses, renameClauses]))
            (pick [numeral target, listRow (rest.map numeral), numeral base])
            (fun _ inside => absurd inside List.not_mem_nil)
          rw [Renaming.apply_cons_zero]
          simpa [renamedIndexHere, pick, renamingRow, listRow, numeral] using clause
      | succ index =>
          have clause := derives_of_clause (R := R)
            (renames.included renamedIndexLater (by simp [renamingClauses, renameClauses]))
            (pick [numeral target, listRow (rest.map numeral), numeral base, numeral index,
              numeral ((⟨rest, base⟩ : Renaming).apply index)]) (fun g inside => by
              simp only [renamedIndexLater, List.mem_cons, List.not_mem_nil, or_false] at inside
              subst inside
              simpa [goalHolds, pick, renamingRow] using inner index)
          rw [Renaming.apply_cons_succ]
          simpa [renamedIndexLater, succTerm, pick, renamingRow, listRow, numeral] using clause

/-- **The clauses derive exactly the renamed index.** -/
theorem renamedIndex_iff (renames : RenamingProgram program) (ρ : Renaming) (index : ℕ) (w : Expr) :
    Derives R program renamedIndexRelation (.app (renamingRow ρ) (numeral index)) w ↔
      w = numeral (ρ.apply index) := by
  constructor
  · rintro ⟨depth, derived⟩
    exact renamedIndex_sound renames depth ρ index w derived
  · rintro rfl
    exact renamedIndex_complete renames ρ index

/-! ## Renaming a term -/

mutual
  /-- **A derived renaming of a term is its renaming.** -/
  theorem rename_sound (renames : RenamingProgram program) : ∀ (depth cutoff : ℕ) (ρ : Renaming) (p : Pattern)
      (w : Expr), DerivesAt R program depth renameRelation (.app (.app (numeral cutoff) (renamingRow ρ)) (encode p))
        w → w = encode (renameAmbientBVarsAt ρ.apply cutoff p)
    | 0, _, _, _, _, derived => derived.elim
    | depth + 1, cutoff, ρ, p, w, derived => by
        obtain ⟨cl, member, isR, θ, input, output, goals⟩ := derived
        have inside := renameClause_of renames member isR (le_refl _) (by decide)
        simp only [renameClauses, List.mem_cons, List.not_mem_nil, or_false] at inside
        rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl <;>
          first
          | exact absurd isR (by decide)
          | skip
        · simp only [renameHere, triple, bvarTerm, RootRewritesOnTheStep.inst_appTerm,
            RootRewritesOnTheStep.inst_symTerm, DemandTransformation.inst_unknown, Expr.app.injEq] at input output
          obtain ⟨⟨cutoffIs, ρIs⟩, pIs⟩ := input
          obtain rfl := numeral_zero_inv cutoffIs
          obtain ⟨index, rfl, indexIs⟩ := encode_bvar_inv pIs
          have asked := goals _ List.mem_cons_self
          simp only [goalHolds, RootRewritesOnTheStep.inst_appTerm, DemandTransformation.inst_unknown, ρIs,
            indexIs] at asked
          rw [← output, renamedIndex_sound renames depth ρ index _ asked, rename_bvar_zero]
          rfl
        · simp only [renameZero, triple, succTerm, bvarTerm, RootRewritesOnTheStep.inst_appTerm,
            RootRewritesOnTheStep.inst_symTerm, DemandTransformation.inst_unknown, Expr.app.injEq] at input output
          obtain ⟨⟨cutoffIs, -⟩, pIs⟩ := input
          obtain ⟨cutoff, rfl, -⟩ := numeral_succ_inv cutoffIs
          obtain ⟨index, rfl, indexIs⟩ := encode_bvar_inv pIs
          obtain rfl := numeral_zero_inv indexIs
          rw [← output, rename_succ_bvar_zero]
          rfl
        · simp only [renameSucc, triple, succTerm, bvarTerm, RootRewritesOnTheStep.inst_appTerm,
            RootRewritesOnTheStep.inst_symTerm, DemandTransformation.inst_unknown, Expr.app.injEq] at input output
          obtain ⟨⟨succCutoffIs, ρIs⟩, pIs⟩ := input
          obtain ⟨cutoff, rfl, cutoffIs⟩ := numeral_succ_inv succCutoffIs
          obtain ⟨succIndex, rfl, succIndexIs⟩ := encode_bvar_inv pIs
          obtain ⟨index, rfl, indexIs⟩ := numeral_succ_inv succIndexIs
          have asked := goals _ List.mem_cons_self
          simp only [goalHolds, triple, bvarTerm, RootRewritesOnTheStep.inst_appTerm,
            RootRewritesOnTheStep.inst_symTerm, DemandTransformation.inst_unknown, cutoffIs, ρIs, indexIs] at asked
          obtain ⟨renamed, renamedIs, outIs⟩ := encode_bvar_inv (rename_sound renames depth cutoff ρ (.bvar index) _
            asked)
          rw [← output, outIs, rename_succ_bvar_succ ρ.apply cutoff index renamed renamedIs]
          rfl
        · simp only [renameFvar, triple, RootRewritesOnTheStep.inst_appTerm, RootRewritesOnTheStep.inst_symTerm,
            DemandTransformation.inst_unknown, Expr.app.injEq] at input output
          obtain ⟨-, pIs⟩ := input
          obtain ⟨name, rfl, nameIs⟩ := encode_fvar_inv pIs
          rw [← output, nameIs, renameAmbientBVarsAt]
          rfl
        · simp only [renameApply, triple, RootRewritesOnTheStep.inst_appTerm, RootRewritesOnTheStep.inst_symTerm,
            DemandTransformation.inst_unknown, Expr.app.injEq] at input output
          obtain ⟨⟨cutoffIs, ρIs⟩, pIs⟩ := input
          obtain ⟨label, arguments, rfl, labelIs, argumentsIs⟩ := encode_apply_inv pIs
          have asked := goals _ List.mem_cons_self
          simp only [goalHolds, triple, RootRewritesOnTheStep.inst_appTerm, DemandTransformation.inst_unknown,
            cutoffIs, ρIs, argumentsIs] at asked
          rw [← output, labelIs, renameList_sound renames depth cutoff ρ arguments _ asked, renameAmbientBVarsAt]
          rfl
        · simp only [renameLambda, triple, RootRewritesOnTheStep.inst_appTerm, RootRewritesOnTheStep.inst_symTerm,
            DemandTransformation.inst_unknown, Expr.app.injEq] at input output
          obtain ⟨⟨cutoffIs, ρIs⟩, pIs⟩ := input
          obtain ⟨binder, body, rfl, binderIs, bodyIs⟩ := encode_lambda_inv pIs
          have asked := goals _ List.mem_cons_self
          simp only [goalHolds, triple, succTerm, RootRewritesOnTheStep.inst_appTerm,
            RootRewritesOnTheStep.inst_symTerm, DemandTransformation.inst_unknown, cutoffIs, ρIs, bodyIs] at asked
          rw [← output, binderIs, rename_sound renames depth (cutoff + 1) ρ body _ asked, renameAmbientBVarsAt]
          rfl
        · simp only [renameMultiLambda, triple, RootRewritesOnTheStep.inst_appTerm,
            RootRewritesOnTheStep.inst_symTerm, DemandTransformation.inst_unknown, Expr.app.injEq] at input output
          obtain ⟨⟨cutoffIs, ρIs⟩, pIs⟩ := input
          obtain ⟨arity, binders, body, rfl, arityIs, bindersIs, bodyIs⟩ := encode_multiLambda_inv pIs
          have first := goals _ List.mem_cons_self
          have second := goals _ (List.mem_cons_of_mem _ List.mem_cons_self)
          simp only [goalHolds, RootRewritesOnTheStep.inst_appTerm, DemandTransformation.inst_unknown, cutoffIs,
            arityIs] at first
          simp only [goalHolds, triple, RootRewritesOnTheStep.inst_appTerm, DemandTransformation.inst_unknown, ρIs,
            bodyIs, add_sound renames.scope depth cutoff arity _ first] at second
          rw [← output, arityIs, bindersIs, rename_sound renames depth (cutoff + arity) ρ body _ second,
            renameAmbientBVarsAt]
          rfl
        · simp only [renameSubst, triple, RootRewritesOnTheStep.inst_appTerm, RootRewritesOnTheStep.inst_symTerm,
            DemandTransformation.inst_unknown, Expr.app.injEq] at input output
          obtain ⟨⟨cutoffIs, ρIs⟩, pIs⟩ := input
          obtain ⟨body, value, rfl, bodyIs, valueIs⟩ := encode_subst_inv pIs
          have first := goals _ List.mem_cons_self
          have second := goals _ (List.mem_cons_of_mem _ List.mem_cons_self)
          simp only [goalHolds, triple, succTerm, RootRewritesOnTheStep.inst_appTerm,
            RootRewritesOnTheStep.inst_symTerm, DemandTransformation.inst_unknown, cutoffIs, ρIs, bodyIs,
            valueIs] at first second
          rw [← output, rename_sound renames depth (cutoff + 1) ρ body _ first,
            rename_sound renames depth cutoff ρ value _ second, renameAmbientBVarsAt]
          rfl
        · simp only [renameCollection, triple, RootRewritesOnTheStep.inst_appTerm,
            RootRewritesOnTheStep.inst_symTerm, DemandTransformation.inst_unknown, Expr.app.injEq] at input output
          obtain ⟨⟨cutoffIs, ρIs⟩, pIs⟩ := input
          obtain ⟨kind, elements, rest, rfl, kindIs, elementsIs, restIs⟩ := encode_collection_inv pIs
          have asked := goals _ List.mem_cons_self
          simp only [goalHolds, triple, RootRewritesOnTheStep.inst_appTerm, DemandTransformation.inst_unknown,
            cutoffIs, ρIs, elementsIs] at asked
          rw [← output, kindIs, restIs, renameList_sound renames depth cutoff ρ elements _ asked,
            renameAmbientBVarsAt]
          rfl

  theorem renameList_sound (renames : RenamingProgram program) : ∀ (depth cutoff : ℕ) (ρ : Renaming)
      (ps : List Pattern) (w : Expr), DerivesAt R program depth renameListRelation
        (.app (.app (numeral cutoff) (renamingRow ρ)) (encodeList ps)) w →
        w = encodeList (ps.map (renameAmbientBVarsAt ρ.apply cutoff))
    | 0, _, _, _, _, derived => derived.elim
    | depth + 1, cutoff, ρ, ps, w, derived => by
        obtain ⟨cl, member, isR, θ, input, output, goals⟩ := derived
        have inside := renameClause_of renames member isR (by decide) (by decide)
        simp only [renameClauses, List.mem_cons, List.not_mem_nil, or_false] at inside
        rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl <;>
          first
          | exact absurd isR (by decide)
          | skip
        · simp only [renameNil, triple, RootRewritesOnTheStep.inst_appTerm, RootRewritesOnTheStep.inst_symTerm,
            DemandTransformation.inst_unknown, Expr.app.injEq] at input output
          obtain ⟨-, psIs⟩ := input
          rw [encodeList_nil_inv psIs, ← output]
          rfl
        · simp only [renameCons, triple, RootRewritesOnTheStep.inst_appTerm, DemandTransformation.inst_unknown,
            Expr.app.injEq] at input output
          obtain ⟨⟨cutoffIs, ρIs⟩, psIs⟩ := input
          obtain ⟨x, rest, rfl, xIs, restIs⟩ := encodeList_cons_inv psIs
          have first := goals _ List.mem_cons_self
          have second := goals _ (List.mem_cons_of_mem _ List.mem_cons_self)
          simp only [goalHolds, triple, RootRewritesOnTheStep.inst_appTerm, DemandTransformation.inst_unknown,
            cutoffIs, ρIs, xIs, restIs] at first second
          rw [← output, rename_sound renames depth cutoff ρ x _ first,
            renameList_sound renames depth cutoff ρ rest _ second]
          rfl
end

/-- **Every renaming of a bound occurrence is derived.** -/
theorem renameBVar_complete (renames : RenamingProgram program) (ρ : Renaming) : ∀ (cutoff index : ℕ),
    Derives R program renameRelation (.app (.app (numeral cutoff) (renamingRow ρ)) (encode (.bvar index)))
      (encode (renameAmbientBVarsAt ρ.apply cutoff (.bvar index)))
  | 0, index => by
      have renamed := renamedIndex_complete (R := R) renames ρ index
      have clause := derives_of_clause (R := R)
        (renames.included renameHere (by simp [renamingClauses, renameClauses]))
        (pick [renamingRow ρ, numeral index, numeral (ρ.apply index)]) (fun g inside => by
          simp only [renameHere, List.mem_cons, List.not_mem_nil, or_false] at inside
          subst inside
          simpa [goalHolds, pick] using renamed)
      rw [rename_bvar_zero]
      simpa [renameHere, triple, bvarTerm, pick, encode, numeral] using clause
  | cutoff + 1, 0 => by
      have clause := derives_of_clause (R := R)
        (renames.included renameZero (by simp [renamingClauses, renameClauses]))
        (pick [numeral cutoff, renamingRow ρ]) (fun _ inside => absurd inside List.not_mem_nil)
      rw [rename_succ_bvar_zero]
      simpa [renameZero, triple, succTerm, bvarTerm, pick, encode, numeral] using clause
  | cutoff + 1, index + 1 => by
      obtain ⟨renamed, renamedIs⟩ := rename_bvar_exists ρ.apply cutoff index
      have inner := renameBVar_complete renames ρ cutoff index
      rw [renamedIs] at inner
      have clause := derives_of_clause (R := R)
        (renames.included renameSucc (by simp [renamingClauses, renameClauses]))
        (pick [numeral cutoff, renamingRow ρ, numeral index, numeral renamed]) (fun g inside => by
          simp only [renameSucc, List.mem_cons, List.not_mem_nil, or_false] at inside
          subst inside
          simpa [goalHolds, triple, bvarTerm, pick, encode] using inner)
      rw [rename_succ_bvar_succ ρ.apply cutoff index renamed renamedIs]
      simpa [renameSucc, triple, succTerm, bvarTerm, pick, encode, numeral] using clause

mutual
  /-- **Every renaming of a term is derived.** -/
  theorem rename_complete (renames : RenamingProgram program) (ρ : Renaming) : ∀ (cutoff : ℕ) (p : Pattern),
      Derives R program renameRelation (.app (.app (numeral cutoff) (renamingRow ρ)) (encode p))
        (encode (renameAmbientBVarsAt ρ.apply cutoff p))
    | cutoff, .bvar index => renameBVar_complete renames ρ cutoff index
    | cutoff, .fvar name => by
        have clause := derives_of_clause (R := R)
          (renames.included renameFvar (by simp [renamingClauses, renameClauses]))
          (pick [numeral cutoff, renamingRow ρ, .sym (RootRewritesOnTheStep.labelCode name)])
          (fun _ inside => absurd inside List.not_mem_nil)
        rw [renameAmbientBVarsAt]
        simpa [renameFvar, triple, pick, encode] using clause
    | cutoff, .apply label arguments => by
        have inner := renameList_complete renames ρ cutoff arguments
        have clause := derives_of_clause (R := R)
          (renames.included renameApply (by simp [renamingClauses, renameClauses]))
          (pick [numeral cutoff, renamingRow ρ, .sym (RootRewritesOnTheStep.labelCode label), encodeList arguments,
            encodeList (arguments.map (renameAmbientBVarsAt ρ.apply cutoff))]) (fun g inside => by
            simp only [renameApply, List.mem_cons, List.not_mem_nil, or_false] at inside
            subst inside
            simpa [goalHolds, triple, pick] using inner)
        rw [renameAmbientBVarsAt]
        simpa [renameApply, triple, pick, encode] using clause
    | cutoff, .lambda binder body => by
        have inner := rename_complete renames ρ (cutoff + 1) body
        have clause := derives_of_clause (R := R)
          (renames.included renameLambda (by simp [renamingClauses, renameClauses]))
          (pick [numeral cutoff, renamingRow ρ, RootRewritesOnTheStep.optionRow binder, encode body,
            encode (renameAmbientBVarsAt ρ.apply (cutoff + 1) body)]) (fun g inside => by
            simp only [renameLambda, List.mem_cons, List.not_mem_nil, or_false] at inside
            subst inside
            simpa [goalHolds, triple, succTerm, pick, numeral] using inner)
        rw [renameAmbientBVarsAt]
        simpa [renameLambda, triple, pick, encode] using clause
    | cutoff, .multiLambda arity binders body => by
        have added := add_complete (R := R) renames.scope cutoff arity
        have inner := rename_complete renames ρ (cutoff + arity) body
        have clause := derives_of_clause (R := R)
          (renames.included renameMultiLambda (by simp [renamingClauses, renameClauses]))
          (pick [numeral cutoff, renamingRow ρ, numeral arity, RootRewritesOnTheStep.namesRow binders,
            encode body, numeral (cutoff + arity), encode (renameAmbientBVarsAt ρ.apply (cutoff + arity) body)])
          (fun g inside => by
            simp only [renameMultiLambda, List.mem_cons, List.not_mem_nil, or_false] at inside
            rcases inside with rfl | rfl
            · simpa [goalHolds, pick] using added
            · simpa [goalHolds, triple, pick] using inner)
        rw [renameAmbientBVarsAt]
        simpa [renameMultiLambda, triple, pick, encode] using clause
    | cutoff, .subst body value => by
        have first := rename_complete renames ρ (cutoff + 1) body
        have second := rename_complete renames ρ cutoff value
        have clause := derives_of_clause (R := R)
          (renames.included renameSubst (by simp [renamingClauses, renameClauses]))
          (pick [numeral cutoff, renamingRow ρ, encode body, encode value,
            encode (renameAmbientBVarsAt ρ.apply (cutoff + 1) body),
            encode (renameAmbientBVarsAt ρ.apply cutoff value)]) (fun g inside => by
            simp only [renameSubst, List.mem_cons, List.not_mem_nil, or_false] at inside
            rcases inside with rfl | rfl
            · simpa [goalHolds, triple, succTerm, pick, numeral] using first
            · simpa [goalHolds, triple, pick] using second)
        rw [renameAmbientBVarsAt]
        simpa [renameSubst, triple, pick, encode] using clause
    | cutoff, .collection kind elements rest => by
        have inner := renameList_complete renames ρ cutoff elements
        have clause := derives_of_clause (R := R)
          (renames.included renameCollection (by simp [renamingClauses, renameClauses]))
          (pick [numeral cutoff, renamingRow ρ, .sym (Mettapedia.OSLF.MeTTaIL.PatternCode.collectionCode kind),
            encodeList elements, RootRewritesOnTheStep.optionRow rest,
            encodeList (elements.map (renameAmbientBVarsAt ρ.apply cutoff))]) (fun g inside => by
            simp only [renameCollection, List.mem_cons, List.not_mem_nil, or_false] at inside
            subst inside
            simpa [goalHolds, triple, pick] using inner)
        rw [renameAmbientBVarsAt]
        simpa [renameCollection, triple, pick, encode] using clause

  theorem renameList_complete (renames : RenamingProgram program) (ρ : Renaming) : ∀ (cutoff : ℕ)
      (ps : List Pattern), Derives R program renameListRelation
        (.app (.app (numeral cutoff) (renamingRow ρ)) (encodeList ps))
        (encodeList (ps.map (renameAmbientBVarsAt ρ.apply cutoff)))
    | cutoff, [] => by
        have clause := derives_of_clause (R := R)
          (renames.included renameNil (by simp [renamingClauses, renameClauses]))
          (pick [numeral cutoff, renamingRow ρ]) (fun _ inside => absurd inside List.not_mem_nil)
        simpa [renameNil, triple, pick, encodeList] using clause
    | cutoff, x :: rest => by
        have first := rename_complete renames ρ cutoff x
        have second := renameList_complete renames ρ cutoff rest
        have clause := derives_of_clause (R := R)
          (renames.included renameCons (by simp [renamingClauses, renameClauses]))
          (pick [numeral cutoff, renamingRow ρ, encode x, encodeList rest,
            encode (renameAmbientBVarsAt ρ.apply cutoff x),
            encodeList (rest.map (renameAmbientBVarsAt ρ.apply cutoff))]) (fun g inside => by
            simp only [renameCons, List.mem_cons, List.not_mem_nil, or_false] at inside
            rcases inside with rfl | rfl
            · simpa [goalHolds, triple, pick] using first
            · simpa [goalHolds, triple, pick] using second)
        simpa [renameCons, triple, pick, encodeList] using clause
end

/-- **The renaming clauses derive exactly the renaming of a term.** -/
theorem rename_iff (renames : RenamingProgram program) (cutoff : ℕ) (ρ : Renaming) (pattern : Pattern)
    (w : Expr) :
    Derives R program renameRelation (.app (.app (numeral cutoff) (renamingRow ρ)) (encode pattern)) w ↔
      w = encode (renameAmbientBVarsAt ρ.apply cutoff pattern) := by
  constructor
  · rintro ⟨depth, derived⟩
    exact rename_sound renames depth cutoff ρ pattern w derived
  · rintro rfl
    exact rename_complete renames ρ cutoff pattern

/-- **The renaming clauses derive exactly the renaming of a list of terms.** -/
theorem renameList_iff (renames : RenamingProgram program) (cutoff : ℕ) (ρ : Renaming) (patterns : List Pattern)
    (w : Expr) :
    Derives R program renameListRelation (.app (.app (numeral cutoff) (renamingRow ρ)) (encodeList patterns)) w ↔
      w = encodeList (patterns.map (renameAmbientBVarsAt ρ.apply cutoff)) := by
  constructor
  · rintro ⟨depth, derived⟩
    exact renameList_sound renames depth cutoff ρ patterns w derived
  · rintro rfl
    exact renameList_complete renames ρ cutoff patterns

/-! ## The preimage of an index -/

/-- **A derived preimage of an index is sent to it.** -/
theorem preimageIndex_sound (renames : RenamingProgram program) : ∀ (depth : ℕ) (ρ : Renaming) (image : ℕ)
    (w : Expr), DerivesAt R program depth preimageIndexRelation (.app (renamingRow ρ) (numeral image)) w →
      ∃ index, w = numeral index ∧ ρ.apply index = image
  | 0, _, _, _, derived => derived.elim
  | depth + 1, ⟨targets, base⟩, image, w, derived => by
      obtain ⟨cl, member, isR, θ, input, output, goals⟩ := derived
      have inside := preimageClause_of renames member isR (by decide) (le_refl _)
      simp only [preimageClauses, List.mem_cons, List.not_mem_nil, or_false] at inside
      rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact absurd isR (by decide)
        | skip
      · simp only [preimageIndexHere, RootRewritesOnTheStep.inst_appTerm, RootRewritesOnTheStep.inst_symTerm,
          DemandTransformation.inst_unknown, Expr.app.injEq] at input output
        obtain ⟨rowIs, imageIs⟩ := input
        obtain ⟨target, rest, rfl, targetIs, -⟩ := renamingRow_cons_inv rowIs
        refine ⟨0, output.symm, ?_⟩
        rw [Renaming.apply_cons_zero]
        exact RootRewritesOnTheStep.numeral_injective (targetIs.symm.trans imageIs)
      · simp only [preimageIndexLater, succTerm, RootRewritesOnTheStep.inst_appTerm,
          RootRewritesOnTheStep.inst_symTerm, DemandTransformation.inst_unknown, Expr.app.injEq] at input output
        obtain ⟨rowIs, imageIs⟩ := input
        obtain ⟨target, rest, rfl, -, restIs⟩ := renamingRow_cons_inv rowIs
        have asked := goals _ List.mem_cons_self
        simp only [goalHolds, RootRewritesOnTheStep.inst_appTerm, DemandTransformation.inst_unknown, restIs,
          imageIs] at asked
        obtain ⟨index, indexIs, sent⟩ := preimageIndex_sound renames depth ⟨rest, base⟩ image _ asked
        refine ⟨index + 1, by rw [← output, indexIs]; rfl, ?_⟩
        rw [Renaming.apply_cons_succ, sent]
      · simp only [preimageIndexBeyondZero, RootRewritesOnTheStep.inst_appTerm,
          RootRewritesOnTheStep.inst_symTerm, DemandTransformation.inst_unknown, Expr.app.injEq] at input output
        obtain ⟨rowIs, imageIs⟩ := input
        obtain ⟨rfl, baseIs⟩ := renamingRow_nil_inv rowIs
        obtain rfl := numeral_zero_inv baseIs
        exact ⟨image, by rw [← output, imageIs], Renaming.apply_nil_zero image⟩
      · simp only [preimageIndexBeyondSucc, succTerm, RootRewritesOnTheStep.inst_appTerm,
          RootRewritesOnTheStep.inst_symTerm, DemandTransformation.inst_unknown, Expr.app.injEq] at input output
        obtain ⟨rowIs, succImageIs⟩ := input
        obtain ⟨rfl, succBaseIs⟩ := renamingRow_nil_inv rowIs
        obtain ⟨base, rfl, baseIs⟩ := numeral_succ_inv succBaseIs
        obtain ⟨image, rfl, imageIs⟩ := numeral_succ_inv succImageIs
        have asked := goals _ List.mem_cons_self
        simp only [goalHolds, RootRewritesOnTheStep.inst_appTerm, RootRewritesOnTheStep.inst_symTerm,
          DemandTransformation.inst_unknown, baseIs, imageIs] at asked
        obtain ⟨index, indexIs, sent⟩ := preimageIndex_sound renames depth ⟨[], base⟩ image _ asked
        refine ⟨index, by rw [← output, indexIs], ?_⟩
        rw [Renaming.apply_nil_succ, sent]

/-- **Every index is a derived preimage of the index it is sent to.** -/
theorem preimageIndex_complete (renames : RenamingProgram program) (ρ : Renaming) (index : ℕ) :
    Derives R program preimageIndexRelation (.app (renamingRow ρ) (numeral (ρ.apply index))) (numeral index) := by
  obtain ⟨targets, base⟩ := ρ
  induction targets generalizing index with
  | nil =>
      induction base with
      | zero =>
          have clause := derives_of_clause (R := R)
            (renames.included preimageIndexBeyondZero (by simp [renamingClauses, preimageClauses]))
            (pick [numeral index]) (fun _ inside => absurd inside List.not_mem_nil)
          rw [Renaming.apply_nil_zero]
          simpa [preimageIndexBeyondZero, pick, renamingRow, listRow, numeral] using clause
      | succ base inner =>
          have clause := derives_of_clause (R := R)
            (renames.included preimageIndexBeyondSucc (by simp [renamingClauses, preimageClauses]))
            (pick [numeral base, numeral ((⟨[], base⟩ : Renaming).apply index), numeral index])
            (fun g inside => by
              simp only [preimageIndexBeyondSucc, List.mem_cons, List.not_mem_nil, or_false] at inside
              subst inside
              simpa [goalHolds, pick, renamingRow, listRow] using inner)
          rw [Renaming.apply_nil_succ]
          simpa [preimageIndexBeyondSucc, succTerm, pick, renamingRow, listRow, numeral] using clause
  | cons target rest inner =>
      cases index with
      | zero =>
          have clause := derives_of_clause (R := R)
            (renames.included preimageIndexHere (by simp [renamingClauses, preimageClauses]))
            (pick [numeral target, listRow (rest.map numeral), numeral base])
            (fun _ inside => absurd inside List.not_mem_nil)
          rw [Renaming.apply_cons_zero]
          simpa [preimageIndexHere, pick, renamingRow, listRow, numeral] using clause
      | succ index =>
          have clause := derives_of_clause (R := R)
            (renames.included preimageIndexLater (by simp [renamingClauses, preimageClauses]))
            (pick [numeral target, listRow (rest.map numeral), numeral base,
              numeral ((⟨rest, base⟩ : Renaming).apply index), numeral index]) (fun g inside => by
              simp only [preimageIndexLater, List.mem_cons, List.not_mem_nil, or_false] at inside
              subst inside
              simpa [goalHolds, pick, renamingRow] using inner index)
          rw [Renaming.apply_cons_succ]
          simpa [preimageIndexLater, succTerm, pick, renamingRow, listRow, numeral] using clause

/-- **The clauses derive exactly the indices a renaming sends to an index.** -/
theorem preimageIndex_iff (renames : RenamingProgram program) (ρ : Renaming) (image : ℕ) (w : Expr) :
    Derives R program preimageIndexRelation (.app (renamingRow ρ) (numeral image)) w ↔
      ∃ index, w = numeral index ∧ ρ.apply index = image := by
  constructor
  · rintro ⟨depth, derived⟩
    exact preimageIndex_sound renames depth ρ image w derived
  · rintro ⟨index, rfl, rfl⟩
    exact preimageIndex_complete renames ρ index

/-! ## The preimage of a term -/

mutual
  /-- **A derived preimage of a term renames to it.** -/
  theorem preimage_sound (renames : RenamingProgram program) : ∀ (depth cutoff : ℕ) (ρ : Renaming)
      (image : Pattern) (w : Expr), DerivesAt R program depth preimageRelation
        (.app (.app (numeral cutoff) (renamingRow ρ)) (encode image)) w →
        ∃ pattern, w = encode pattern ∧ renameAmbientBVarsAt ρ.apply cutoff pattern = image
    | 0, _, _, _, _, derived => derived.elim
    | depth + 1, cutoff, ρ, image, w, derived => by
        obtain ⟨cl, member, isR, θ, input, output, goals⟩ := derived
        have inside := preimageClause_of renames member isR (le_refl _) (by decide)
        simp only [preimageClauses, List.mem_cons, List.not_mem_nil, or_false] at inside
        rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl <;>
          first
          | exact absurd isR (by decide)
          | skip
        · simp only [preimageHere, triple, bvarTerm, RootRewritesOnTheStep.inst_appTerm,
            RootRewritesOnTheStep.inst_symTerm, DemandTransformation.inst_unknown, Expr.app.injEq] at input output
          obtain ⟨⟨cutoffIs, ρIs⟩, imageIs⟩ := input
          obtain rfl := numeral_zero_inv cutoffIs
          obtain ⟨imageIndex, rfl, imageIndexIs⟩ := encode_bvar_inv imageIs
          have asked := goals _ List.mem_cons_self
          simp only [goalHolds, RootRewritesOnTheStep.inst_appTerm, DemandTransformation.inst_unknown, ρIs,
            imageIndexIs] at asked
          obtain ⟨index, indexIs, sent⟩ := preimageIndex_sound renames depth ρ imageIndex _ asked
          refine ⟨.bvar index, by rw [← output, indexIs]; rfl, ?_⟩
          rw [rename_bvar_zero, sent]
        · simp only [preimageZero, triple, succTerm, bvarTerm, RootRewritesOnTheStep.inst_appTerm,
            RootRewritesOnTheStep.inst_symTerm, DemandTransformation.inst_unknown, Expr.app.injEq] at input output
          obtain ⟨⟨cutoffIs, -⟩, imageIs⟩ := input
          obtain ⟨cutoff, rfl, -⟩ := numeral_succ_inv cutoffIs
          obtain ⟨imageIndex, rfl, imageIndexIs⟩ := encode_bvar_inv imageIs
          obtain rfl := numeral_zero_inv imageIndexIs
          exact ⟨.bvar 0, output.symm, rename_succ_bvar_zero ρ.apply cutoff⟩
        · simp only [preimageSucc, triple, succTerm, bvarTerm, RootRewritesOnTheStep.inst_appTerm,
            RootRewritesOnTheStep.inst_symTerm, DemandTransformation.inst_unknown, Expr.app.injEq] at input output
          obtain ⟨⟨succCutoffIs, ρIs⟩, imageIs⟩ := input
          obtain ⟨cutoff, rfl, cutoffIs⟩ := numeral_succ_inv succCutoffIs
          obtain ⟨succImage, rfl, succImageIs⟩ := encode_bvar_inv imageIs
          obtain ⟨imageIndex, rfl, imageIndexIs⟩ := numeral_succ_inv succImageIs
          have asked := goals _ List.mem_cons_self
          simp only [goalHolds, triple, bvarTerm, RootRewritesOnTheStep.inst_appTerm,
            RootRewritesOnTheStep.inst_symTerm, DemandTransformation.inst_unknown, cutoffIs, ρIs,
            imageIndexIs] at asked
          obtain ⟨pattern, patternIs, renamed⟩ := preimage_sound renames depth cutoff ρ (.bvar imageIndex) _ asked
          obtain ⟨index, rfl, indexIs⟩ := encode_bvar_inv patternIs
          refine ⟨.bvar (index + 1), by rw [← output, indexIs]; rfl, ?_⟩
          exact rename_succ_bvar_succ ρ.apply cutoff index imageIndex renamed
        · simp only [preimageFvar, triple, RootRewritesOnTheStep.inst_appTerm, RootRewritesOnTheStep.inst_symTerm,
            DemandTransformation.inst_unknown, Expr.app.injEq] at input output
          obtain ⟨-, imageIs⟩ := input
          obtain ⟨name, rfl, nameIs⟩ := encode_fvar_inv imageIs
          refine ⟨.fvar name, by rw [← output, nameIs]; rfl, ?_⟩
          rw [renameAmbientBVarsAt]
        · simp only [preimageApply, triple, RootRewritesOnTheStep.inst_appTerm, RootRewritesOnTheStep.inst_symTerm,
            DemandTransformation.inst_unknown, Expr.app.injEq] at input output
          obtain ⟨⟨cutoffIs, ρIs⟩, imageIs⟩ := input
          obtain ⟨label, arguments, rfl, labelIs, argumentsIs⟩ := encode_apply_inv imageIs
          have asked := goals _ List.mem_cons_self
          simp only [goalHolds, triple, RootRewritesOnTheStep.inst_appTerm, DemandTransformation.inst_unknown,
            cutoffIs, ρIs, argumentsIs] at asked
          obtain ⟨patterns, patternsIs, renamed⟩ := preimageList_sound renames depth cutoff ρ arguments _ asked
          refine ⟨.apply label patterns, by rw [← output, labelIs, patternsIs]; rfl, ?_⟩
          rw [renameAmbientBVarsAt, renamed]
        · simp only [preimageLambda, triple, RootRewritesOnTheStep.inst_appTerm,
            RootRewritesOnTheStep.inst_symTerm, DemandTransformation.inst_unknown, Expr.app.injEq] at input output
          obtain ⟨⟨cutoffIs, ρIs⟩, imageIs⟩ := input
          obtain ⟨binder, body, rfl, binderIs, bodyIs⟩ := encode_lambda_inv imageIs
          have asked := goals _ List.mem_cons_self
          simp only [goalHolds, triple, succTerm, RootRewritesOnTheStep.inst_appTerm,
            RootRewritesOnTheStep.inst_symTerm, DemandTransformation.inst_unknown, cutoffIs, ρIs, bodyIs] at asked
          obtain ⟨pattern, patternIs, renamed⟩ := preimage_sound renames depth (cutoff + 1) ρ body _ asked
          refine ⟨.lambda binder pattern, by rw [← output, binderIs, patternIs]; rfl, ?_⟩
          rw [renameAmbientBVarsAt, renamed]
        · simp only [preimageMultiLambda, triple, RootRewritesOnTheStep.inst_appTerm,
            RootRewritesOnTheStep.inst_symTerm, DemandTransformation.inst_unknown, Expr.app.injEq] at input output
          obtain ⟨⟨cutoffIs, ρIs⟩, imageIs⟩ := input
          obtain ⟨arity, binders, body, rfl, arityIs, bindersIs, bodyIs⟩ := encode_multiLambda_inv imageIs
          have first := goals _ List.mem_cons_self
          have second := goals _ (List.mem_cons_of_mem _ List.mem_cons_self)
          simp only [goalHolds, RootRewritesOnTheStep.inst_appTerm, DemandTransformation.inst_unknown, cutoffIs,
            arityIs] at first
          simp only [goalHolds, triple, RootRewritesOnTheStep.inst_appTerm, DemandTransformation.inst_unknown, ρIs,
            bodyIs, add_sound renames.scope depth cutoff arity _ first] at second
          obtain ⟨pattern, patternIs, renamed⟩ := preimage_sound renames depth (cutoff + arity) ρ body _ second
          refine ⟨.multiLambda arity binders pattern, by rw [← output, arityIs, bindersIs, patternIs]; rfl, ?_⟩
          rw [renameAmbientBVarsAt, renamed]
        · simp only [preimageSubst, triple, RootRewritesOnTheStep.inst_appTerm, RootRewritesOnTheStep.inst_symTerm,
            DemandTransformation.inst_unknown, Expr.app.injEq] at input output
          obtain ⟨⟨cutoffIs, ρIs⟩, imageIs⟩ := input
          obtain ⟨body, value, rfl, bodyIs, valueIs⟩ := encode_subst_inv imageIs
          have first := goals _ List.mem_cons_self
          have second := goals _ (List.mem_cons_of_mem _ List.mem_cons_self)
          simp only [goalHolds, triple, succTerm, RootRewritesOnTheStep.inst_appTerm,
            RootRewritesOnTheStep.inst_symTerm, DemandTransformation.inst_unknown, cutoffIs, ρIs, bodyIs,
            valueIs] at first second
          obtain ⟨bodyPattern, bodyPatternIs, bodyRenamed⟩ := preimage_sound renames depth (cutoff + 1) ρ body _
            first
          obtain ⟨valuePattern, valuePatternIs, valueRenamed⟩ := preimage_sound renames depth cutoff ρ value _
            second
          refine ⟨.subst bodyPattern valuePattern, by rw [← output, bodyPatternIs, valuePatternIs]; rfl, ?_⟩
          rw [renameAmbientBVarsAt, bodyRenamed, valueRenamed]
        · simp only [preimageCollection, triple, RootRewritesOnTheStep.inst_appTerm,
            RootRewritesOnTheStep.inst_symTerm, DemandTransformation.inst_unknown, Expr.app.injEq] at input output
          obtain ⟨⟨cutoffIs, ρIs⟩, imageIs⟩ := input
          obtain ⟨kind, elements, rest, rfl, kindIs, elementsIs, restIs⟩ := encode_collection_inv imageIs
          have asked := goals _ List.mem_cons_self
          simp only [goalHolds, triple, RootRewritesOnTheStep.inst_appTerm, DemandTransformation.inst_unknown,
            cutoffIs, ρIs, elementsIs] at asked
          obtain ⟨patterns, patternsIs, renamed⟩ := preimageList_sound renames depth cutoff ρ elements _ asked
          refine ⟨.collection kind patterns rest, by rw [← output, kindIs, restIs, patternsIs]; rfl, ?_⟩
          rw [renameAmbientBVarsAt, renamed]

  theorem preimageList_sound (renames : RenamingProgram program) : ∀ (depth cutoff : ℕ) (ρ : Renaming)
      (images : List Pattern) (w : Expr), DerivesAt R program depth preimageListRelation
        (.app (.app (numeral cutoff) (renamingRow ρ)) (encodeList images)) w →
        ∃ patterns, w = encodeList patterns ∧ patterns.map (renameAmbientBVarsAt ρ.apply cutoff) = images
    | 0, _, _, _, _, derived => derived.elim
    | depth + 1, cutoff, ρ, images, w, derived => by
        obtain ⟨cl, member, isR, θ, input, output, goals⟩ := derived
        have inside := preimageClause_of renames member isR (by decide) (by decide)
        simp only [preimageClauses, List.mem_cons, List.not_mem_nil, or_false] at inside
        rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl <;>
          first
          | exact absurd isR (by decide)
          | skip
        · simp only [preimageNil, triple, RootRewritesOnTheStep.inst_appTerm, RootRewritesOnTheStep.inst_symTerm,
            DemandTransformation.inst_unknown, Expr.app.injEq] at input output
          obtain ⟨-, imagesIs⟩ := input
          rw [encodeList_nil_inv imagesIs]
          exact ⟨[], by rw [← output]; rfl, rfl⟩
        · simp only [preimageCons, triple, RootRewritesOnTheStep.inst_appTerm, DemandTransformation.inst_unknown,
            Expr.app.injEq] at input output
          obtain ⟨⟨cutoffIs, ρIs⟩, imagesIs⟩ := input
          obtain ⟨x, rest, rfl, xIs, restIs⟩ := encodeList_cons_inv imagesIs
          have first := goals _ List.mem_cons_self
          have second := goals _ (List.mem_cons_of_mem _ List.mem_cons_self)
          simp only [goalHolds, triple, RootRewritesOnTheStep.inst_appTerm, DemandTransformation.inst_unknown,
            cutoffIs, ρIs, xIs, restIs] at first second
          obtain ⟨pattern, patternIs, renamed⟩ := preimage_sound renames depth cutoff ρ x _ first
          obtain ⟨patterns, patternsIs, restRenamed⟩ := preimageList_sound renames depth cutoff ρ rest _ second
          refine ⟨pattern :: patterns, by rw [← output, patternIs, patternsIs]; rfl, ?_⟩
          rw [List.map_cons, renamed, restRenamed]
end

/-- **Every bound occurrence is a derived preimage of its renaming.** -/
theorem preimageBVar_complete (renames : RenamingProgram program) (ρ : Renaming) : ∀ (cutoff index : ℕ),
    Derives R program preimageRelation
      (.app (.app (numeral cutoff) (renamingRow ρ)) (encode (renameAmbientBVarsAt ρ.apply cutoff (.bvar index))))
      (encode (.bvar index))
  | 0, index => by
      have sent := preimageIndex_complete (R := R) renames ρ index
      have clause := derives_of_clause (R := R)
        (renames.included preimageHere (by simp [renamingClauses, preimageClauses]))
        (pick [renamingRow ρ, numeral (ρ.apply index), numeral index]) (fun g inside => by
          simp only [preimageHere, List.mem_cons, List.not_mem_nil, or_false] at inside
          subst inside
          simpa [goalHolds, pick] using sent)
      rw [rename_bvar_zero]
      simpa [preimageHere, triple, bvarTerm, pick, encode, numeral] using clause
  | cutoff + 1, 0 => by
      have clause := derives_of_clause (R := R)
        (renames.included preimageZero (by simp [renamingClauses, preimageClauses]))
        (pick [numeral cutoff, renamingRow ρ]) (fun _ inside => absurd inside List.not_mem_nil)
      rw [rename_succ_bvar_zero]
      simpa [preimageZero, triple, succTerm, bvarTerm, pick, encode, numeral] using clause
  | cutoff + 1, index + 1 => by
      obtain ⟨renamed, renamedIs⟩ := rename_bvar_exists ρ.apply cutoff index
      have inner := preimageBVar_complete renames ρ cutoff index
      rw [renamedIs] at inner
      have clause := derives_of_clause (R := R)
        (renames.included preimageSucc (by simp [renamingClauses, preimageClauses]))
        (pick [numeral cutoff, renamingRow ρ, numeral renamed, numeral index]) (fun g inside => by
          simp only [preimageSucc, List.mem_cons, List.not_mem_nil, or_false] at inside
          subst inside
          simpa [goalHolds, triple, bvarTerm, pick, encode] using inner)
      rw [rename_succ_bvar_succ ρ.apply cutoff index renamed renamedIs]
      simpa [preimageSucc, triple, succTerm, bvarTerm, pick, encode, numeral] using clause

mutual
  /-- **Every term is a derived preimage of its renaming.** -/
  theorem preimage_complete (renames : RenamingProgram program) (ρ : Renaming) : ∀ (cutoff : ℕ) (p : Pattern),
      Derives R program preimageRelation
        (.app (.app (numeral cutoff) (renamingRow ρ)) (encode (renameAmbientBVarsAt ρ.apply cutoff p))) (encode p)
    | cutoff, .bvar index => preimageBVar_complete renames ρ cutoff index
    | cutoff, .fvar name => by
        have clause := derives_of_clause (R := R)
          (renames.included preimageFvar (by simp [renamingClauses, preimageClauses]))
          (pick [numeral cutoff, renamingRow ρ, .sym (RootRewritesOnTheStep.labelCode name)])
          (fun _ inside => absurd inside List.not_mem_nil)
        rw [renameAmbientBVarsAt]
        simpa [preimageFvar, triple, pick, encode] using clause
    | cutoff, .apply label arguments => by
        have inner := preimageList_complete renames ρ cutoff arguments
        have clause := derives_of_clause (R := R)
          (renames.included preimageApply (by simp [renamingClauses, preimageClauses]))
          (pick [numeral cutoff, renamingRow ρ, .sym (RootRewritesOnTheStep.labelCode label),
            encodeList (arguments.map (renameAmbientBVarsAt ρ.apply cutoff)), encodeList arguments])
          (fun g inside => by
            simp only [preimageApply, List.mem_cons, List.not_mem_nil, or_false] at inside
            subst inside
            simpa [goalHolds, triple, pick] using inner)
        rw [renameAmbientBVarsAt]
        simpa [preimageApply, triple, pick, encode] using clause
    | cutoff, .lambda binder body => by
        have inner := preimage_complete renames ρ (cutoff + 1) body
        have clause := derives_of_clause (R := R)
          (renames.included preimageLambda (by simp [renamingClauses, preimageClauses]))
          (pick [numeral cutoff, renamingRow ρ, RootRewritesOnTheStep.optionRow binder,
            encode (renameAmbientBVarsAt ρ.apply (cutoff + 1) body), encode body]) (fun g inside => by
            simp only [preimageLambda, List.mem_cons, List.not_mem_nil, or_false] at inside
            subst inside
            simpa [goalHolds, triple, succTerm, pick, numeral] using inner)
        rw [renameAmbientBVarsAt]
        simpa [preimageLambda, triple, pick, encode] using clause
    | cutoff, .multiLambda arity binders body => by
        have added := add_complete (R := R) renames.scope cutoff arity
        have inner := preimage_complete renames ρ (cutoff + arity) body
        have clause := derives_of_clause (R := R)
          (renames.included preimageMultiLambda (by simp [renamingClauses, preimageClauses]))
          (pick [numeral cutoff, renamingRow ρ, numeral arity, RootRewritesOnTheStep.namesRow binders,
            encode (renameAmbientBVarsAt ρ.apply (cutoff + arity) body), numeral (cutoff + arity), encode body])
          (fun g inside => by
            simp only [preimageMultiLambda, List.mem_cons, List.not_mem_nil, or_false] at inside
            rcases inside with rfl | rfl
            · simpa [goalHolds, pick] using added
            · simpa [goalHolds, triple, pick] using inner)
        rw [renameAmbientBVarsAt]
        simpa [preimageMultiLambda, triple, pick, encode] using clause
    | cutoff, .subst body value => by
        have first := preimage_complete renames ρ (cutoff + 1) body
        have second := preimage_complete renames ρ cutoff value
        have clause := derives_of_clause (R := R)
          (renames.included preimageSubst (by simp [renamingClauses, preimageClauses]))
          (pick [numeral cutoff, renamingRow ρ, encode (renameAmbientBVarsAt ρ.apply (cutoff + 1) body),
            encode (renameAmbientBVarsAt ρ.apply cutoff value), encode body, encode value]) (fun g inside => by
            simp only [preimageSubst, List.mem_cons, List.not_mem_nil, or_false] at inside
            rcases inside with rfl | rfl
            · simpa [goalHolds, triple, succTerm, pick, numeral] using first
            · simpa [goalHolds, triple, pick] using second)
        rw [renameAmbientBVarsAt]
        simpa [preimageSubst, triple, pick, encode] using clause
    | cutoff, .collection kind elements rest => by
        have inner := preimageList_complete renames ρ cutoff elements
        have clause := derives_of_clause (R := R)
          (renames.included preimageCollection (by simp [renamingClauses, preimageClauses]))
          (pick [numeral cutoff, renamingRow ρ, .sym (Mettapedia.OSLF.MeTTaIL.PatternCode.collectionCode kind),
            encodeList (elements.map (renameAmbientBVarsAt ρ.apply cutoff)), RootRewritesOnTheStep.optionRow rest,
            encodeList elements]) (fun g inside => by
            simp only [preimageCollection, List.mem_cons, List.not_mem_nil, or_false] at inside
            subst inside
            simpa [goalHolds, triple, pick] using inner)
        rw [renameAmbientBVarsAt]
        simpa [preimageCollection, triple, pick, encode] using clause

  theorem preimageList_complete (renames : RenamingProgram program) (ρ : Renaming) : ∀ (cutoff : ℕ)
      (ps : List Pattern), Derives R program preimageListRelation
        (.app (.app (numeral cutoff) (renamingRow ρ)) (encodeList (ps.map (renameAmbientBVarsAt ρ.apply cutoff))))
        (encodeList ps)
    | cutoff, [] => by
        have clause := derives_of_clause (R := R)
          (renames.included preimageNil (by simp [renamingClauses, preimageClauses]))
          (pick [numeral cutoff, renamingRow ρ]) (fun _ inside => absurd inside List.not_mem_nil)
        simpa [preimageNil, triple, pick, encodeList] using clause
    | cutoff, x :: rest => by
        have first := preimage_complete renames ρ cutoff x
        have second := preimageList_complete renames ρ cutoff rest
        have clause := derives_of_clause (R := R)
          (renames.included preimageCons (by simp [renamingClauses, preimageClauses]))
          (pick [numeral cutoff, renamingRow ρ, encode (renameAmbientBVarsAt ρ.apply cutoff x),
            encodeList (rest.map (renameAmbientBVarsAt ρ.apply cutoff)), encode x, encodeList rest])
          (fun g inside => by
            simp only [preimageCons, List.mem_cons, List.not_mem_nil, or_false] at inside
            rcases inside with rfl | rfl
            · simpa [goalHolds, triple, pick] using first
            · simpa [goalHolds, triple, pick] using second)
        simpa [preimageCons, triple, pick, encodeList] using clause
end

/-- **The preimage clauses derive exactly the terms a renaming sends to a given term.** -/
theorem preimage_iff (renames : RenamingProgram program) (cutoff : ℕ) (ρ : Renaming) (image : Pattern)
    (w : Expr) :
    Derives R program preimageRelation (.app (.app (numeral cutoff) (renamingRow ρ)) (encode image)) w ↔
      ∃ pattern, w = encode pattern ∧ renameAmbientBVarsAt ρ.apply cutoff pattern = image := by
  constructor
  · rintro ⟨depth, derived⟩
    exact preimage_sound renames depth cutoff ρ image w derived
  · rintro ⟨pattern, rfl, rfl⟩
    exact preimage_complete renames ρ cutoff pattern

/-- **The preimage clauses derive exactly the lists of terms a renaming sends to a given list.** -/
theorem preimageList_iff (renames : RenamingProgram program) (cutoff : ℕ) (ρ : Renaming) (images : List Pattern)
    (w : Expr) :
    Derives R program preimageListRelation (.app (.app (numeral cutoff) (renamingRow ρ)) (encodeList images)) w ↔
      ∃ patterns, w = encodeList patterns ∧ patterns.map (renameAmbientBVarsAt ρ.apply cutoff) = images := by
  constructor
  · rintro ⟨depth, derived⟩
    exact preimageList_sound renames depth cutoff ρ images w derived
  · rintro ⟨patterns, rfl, rfl⟩
    exact preimageList_complete renames ρ cutoff patterns

/-! ## Shifts -/

/-- **Renaming by a shift is lifting**: on a shift, the renaming clauses derive what the lift clauses derive. -/
theorem rename_shift_iff_lift (renames : RenamingProgram program) (cutoff shift : ℕ) (pattern : Pattern)
    (w : Expr) :
    Derives R program renameRelation
        (.app (.app (numeral cutoff) (renamingRow (Renaming.shift shift))) (encode pattern)) w ↔
      Derives R program liftRelation (.app (.app (numeral cutoff) (numeral shift)) (encode pattern)) w := by
  rw [rename_iff renames, ScopeClauses.lift_iff renames.scope, rename_shift]

/-- **Lowering is the preimage of a shift**: on a shift, the preimage clauses derive what the lowering clauses
derive. -/
theorem preimage_shift_iff_lower (lowers : LowerProgram program) (renames : RenamingProgram program)
    (cutoff shift : ℕ) (image : Pattern) (w : Expr) :
    Derives R program preimageRelation
        (.app (.app (numeral cutoff) (renamingRow (Renaming.shift shift))) (encode image)) w ↔
      Derives R program lowerRelation (.app (.app (numeral cutoff) (numeral shift)) (encode image)) w := by
  rw [preimage_iff renames]
  constructor
  · rintro ⟨pattern, rfl, renamed⟩
    rw [rename_shift] at renamed
    obtain ⟨depth, lifted⟩ := ScopeClauses.lift_complete (R := R) lowers.scope cutoff shift pattern
    rw [renamed] at lifted
    exact ScopeClauses.lift_lower lowers depth _ shift _ _ lifted
  · rintro ⟨depth, lowered⟩
    obtain ⟨liftDepth, lifted⟩ := ScopeClauses.lower_lift lowers depth _ _ _ lowered
    obtain ⟨pattern, rfl⟩ := ScopeClauses.lift_decode lowers.scope liftDepth _ shift _ image lifted
    refine ⟨pattern, rfl, ?_⟩
    rw [rename_shift]
    exact (RootRewritesOnTheStep.encode_injective
      (ScopeClauses.lift_sound lowers.scope liftDepth cutoff shift pattern _ lifted)).symm

end Derivations

end Mettapedia.GSLT.Compilation.Uniform.RenamingClauses
