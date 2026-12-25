module

public import Mettapedia.Validation.Dedukti.KernelPage
public import Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.TheoryAnswers
public import Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.Levels
public meta import Mettapedia.Validation.Dedukti.KernelPage
import all Init.Data.Repr

/-!
# A file with an associative and commutative symbol

The file has a symbol `max` that is associative and commutative and has the unit `zero`. Its theorem needs these
equations and a definition. Dedukti's kernel page accepts the file (`Levels.accepted`), so the theorem has a proof from
the constants and rewrite rules of the file (`Levels.proved`).

One function of the file leaves out the type of its variable. The kernel answers with the function that has it
(`Levels.double_accepted`).

The first four entries of the file declare the theory of levels that stands on the page of the logic
(`Levels.theory_eq`). So what the kernel page answers about sums, the page of the logic derives with this theory:
`Levels.sums_on_page`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false

namespace Mettapedia.Validation.Dedukti.KernelPage

open Mettapedia.GSLT
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.Logic.TierZero.Adequacy
open DeduktiComputationSource
open Mettapedia.GSLT.Dedukti (Theory Conv LambdaPiModulo RewriteRule Interpretation commutes associates absorbs
  orthogonal_of_check normal_of_normalTest wellScoped_of_test confluent_of_orthogonal not_conv_of_normal)
open Mettapedia.OSLF.Binding hiding instantiate Ctx
open GuardedPremises (Query Facts unit empty supply request)
open CodedDerivations
open SortInstantiation (strictAt strictUnder)
open FamilyFormation (DerivesWith EqualityLaw Instances reconstructed derivesWith_closed)
open FamilyFormation.WrittenOut (T noSorts)
open ParametricDecode (Declarations)
open DeduktiLogicSource (declare)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

namespace Levels

abbrev level : LF.Term := .con "Level"
/-- The greater one of two levels. -/
abbrev join (x y : LF.Term) : LF.Term := .app (.app (.con "max") x) y
abbrev family (x : LF.Term) : LF.Term := .app (.con "F") x
/-- `max b (max a zero)`. -/
abbrev other : LF.Term := join (.con "b") (join (.con "a") (.con "zero"))

/-- The file as it is written, with its last entry first. Only `x => max x x` leaves something out. -/
def file : List WrittenEntry := [
  .statement "y" (.full (family other)) (.con "x"),
  .constant "x" (.full (family (.con "c"))),
  .definition "c" (some (.full level)) (.full (join (.con "a") (.con "b"))),
  .constant "b" (.full level),
  .constant "a" (.full level),
  .constant "F" (.full (.pi level (.srt .type))),
  .definition "double" (some (.full (.pi level level))) (.function (.app (.app (.con "max") (.var 0)) (.var 0))),
  .rules [commutes "max", associates "max", absorbs "max" (.con "zero")],
  .constant "max" (.full (.pi level (.pi level level))),
  .constant "zero" (.full level),
  .constant "Level" (.full (.srt .type))]

/-- Its entries with the terms that the kernel answers. -/
def entries : List Entry := [
  .statement "y" (family other) (.con "x"),
  .constant "x" (family (.con "c")),
  .definition "c" level (join (.con "a") (.con "b")),
  .constant "b" level,
  .constant "a" level,
  .constant "F" (.pi level (.srt .type)),
  .definition "double" (.pi level level) (.lam level (join (.var 0) (.var 0))),
  .rules [commutes "max", associates "max", absorbs "max" (.con "zero")],
  .constant "max" (.pi level (.pi level level)),
  .constant "zero" level,
  .constant "Level" (.srt .type)]

/-- What its first four entries declare. -/
def theory : Theory :=
  addRules (declare (declare (declare .empty "Level" (.srt .type) none) "zero" level none) "max"
    (.pi level (.pi level level)) none) [commutes "max", associates "max", absorbs "max" (.con "zero")]

/-- What the file declares before its theorem. -/
def signature : Theory :=
  declare (declare (declare (declare (declare (declare theory "double" (.pi level level)
    (some (.lam level (join (.var 0) (.var 0))))) "F" (.pi level (.srt .type)) none) "a" level none) "b" level none)
      "c" level (some (join (.con "a") (.con "b")))) "x" (family (.con "c")) none

section
set_option smartUnfolding false
variable {C : GuardedPremises.Interpretation (names (V := Empty))} {Θ : Theory}
local notation "L" => (constant "Level" : T (names (V := Empty)) [] expr)
local notation "F" => (constant "F" : T (names (V := Empty)) [] expr)

/-- For `x => max x x` the kernel answers `x : Level => max x x`. -/
theorem double_accepted (known : Θ.constType "Level" = some (.srt .type))
    (max : Θ.constType "max" = some (.pi level (.pi level level))) :
    AcceptedTerm C Θ (.pi level level) (.function (.app (.app (.con "max") (.var 0)) (.var 0)))
      (.lam level (join (.var 0) (.var 0))) :=
  term_answered (.pi .con .con) (.function (.app (.app .con (.var (by decide))) (.var (by decide))))
    (.lam .con (.app (.app .con (.var (by decide))) (.var (by decide)))) (kernel! answer (C := C) (Θ := Θ)
    (question% "Double") plain (kernel! (L, con "max", ()))
    (fun τ => checksAt τ (FunAt τ (AppAt τ (AppAt τ (constant "max") (.var .zero)) (.var .zero)))
      (PiAt τ L (constant "Level")) (LamAt τ L (AppAt τ (AppAt τ (constant "max") (.var .zero)) (.var .zero))))
    (fun τ => [⟨[], [], declaresAt τ L (sortAt τ (typeAt τ))⟩,
      ⟨[], [], declaresAt τ (constant "max") (PiAt τ L (PiAt τ (constant "Level") (constant "Level")))⟩])
    (by kernel_rfl) (by kernel_rfl) (forall_cons (constant_used known) (forall_cons (constant_used max) forall_none)))

theorem greater_accepted (max : Θ.constType "max" = some (.pi level (.pi level level)))
    (a : Θ.constType "a" = some level) (b : Θ.constType "b" = some level) :
    AcceptedTerm C Θ level (.full (join (.con "a") (.con "b"))) (join (.con "a") (.con "b")) :=
  term_written .con (.app (.app .con .con) .con) (kernel!
    answer (C := C) (Θ := Θ) (question% "Greater") plain (kernel! (L, con "max", con "a", con "b", ()))
    (fun τ => checksAt τ (AppAt τ (AppAt τ (constant "max") (constant "a")) (constant "b")) L
      (AppAt τ (AppAt τ (constant "max") (constant "a")) (constant "b")))
    (fun τ => [⟨[], [], declaresAt τ (constant "max") (PiAt τ L (PiAt τ (constant "Level") (constant "Level")))⟩,
      ⟨[], [], declaresAt τ (constant "a") L⟩, ⟨[], [], declaresAt τ (constant "b") L⟩]) (by kernel_rfl)
    (by kernel_rfl) (forall_cons (constant_used max) (forall_cons (constant_used a) (forall_cons (constant_used b)
      forall_none))))

theorem member_accepted (family : Θ.constType "F" = some (.pi level (.srt .type)))
    (c : Θ.constType "c" = some level) :
    AcceptedType C Θ (.full (Levels.family (.con "c"))) (Levels.family (.con "c")) :=
  type_written (.app .con .con) .type (kernel! answer (C := C) (Θ := Θ)
    (question% "Member") plain (kernel! (L, F, con "c", ()))
    (fun τ => sortedAt τ (AppAt τ F (constant "c")) (AppAt τ F (constant "c")) (typeAt τ))
    (fun τ => [⟨[], [], declaresAt τ F (PiAt τ L (sortAt τ (typeAt τ)))⟩, ⟨[], [], declaresAt τ (constant "c") L⟩])
    (by kernel_rfl) (by kernel_rfl) (forall_cons (constant_used family) (forall_cons (constant_used c) forall_none)))

/-- `max b (max a zero)` on the page. -/
abbrev otherAt (τ : Parameter [] → Ty K Empty) : T (names (V := Empty)) [] expr :=
  AppAt τ (AppAt τ (constant "max") (constant "b"))
    (AppAt τ (AppAt τ (constant "max") (constant "a")) (constant "zero"))

/-- `F (max b (max a zero))`. -/
abbrev statementAt (τ : Parameter [] → Ty K Empty) : T (names (V := Empty)) [] expr := AppAt τ F (otherAt τ)

theorem statement_sorted (zero : Θ.constType "zero" = some level)
    (max : Θ.constType "max" = some (.pi level (.pi level level)))
    (family : Θ.constType "F" = some (.pi level (.srt .type))) (a : Θ.constType "a" = some level)
    (b : Θ.constType "b" = some level) :
    Answered C Θ ⟨[], [], sorted (statementAt noSorts) (statementAt noSorts) type⟩ :=
  kernel! answer (C := C) (Θ := Θ) (question% "Statement") plain
    (kernel! (L, con "zero", con "max", F, con "a", con "b", ()))
    (fun τ => sortedAt τ (statementAt τ) (statementAt τ) (typeAt τ))
    (fun τ => [⟨[], [], declaresAt τ (constant "zero") L⟩,
      ⟨[], [], declaresAt τ (constant "max") (PiAt τ L (PiAt τ (constant "Level") (constant "Level")))⟩,
      ⟨[], [], declaresAt τ F (PiAt τ L (sortAt τ (typeAt τ)))⟩, ⟨[], [], declaresAt τ (constant "a") L⟩,
      ⟨[], [], declaresAt τ (constant "b") L⟩]) (by kernel_rfl) (by kernel_rfl)
    (forall_cons (constant_used zero) (forall_cons (constant_used max) (forall_cons (constant_used family)
      (forall_cons (constant_used a) (forall_cons (constant_used b) forall_none)))))

/-- `x` is a proof of `F (max b (max a zero))`: the definition of `c` is opened, and the two sums are compared. -/
theorem proof_accepted (x : Θ.constType "x" = some (family (.con "c")))
    (c : Θ.body "c" = some (join (.con "a") (.con "b"))) (sum : Θ.IsSum "max") (unit : Θ.HasUnit "max" (.con "zero"))
    (type : Answered C Θ ⟨[], [], sorted (statementAt noSorts) (statementAt noSorts) type⟩) :
    AcceptedTerm C Θ (family other) (.full (.con "x")) (.con "x") :=
  term_written (.app .con (.app (.app .con .con) (.app (.app .con .con) .con))) .con (kernel!
    answer (C := C) (Θ := Θ) (question% "Proof") plain
    (kernel! (L, con "zero", con "max", F, con "a", con "b", con "c", con "x", ()))
    (fun τ => checksAt τ (constant "x") (statementAt τ) (constant "x"))
    (fun τ => [⟨[], [], declaresAt τ (constant "x") (AppAt τ F (constant "c"))⟩,
      ⟨[], [], firesAt τ (constant "c") (AppAt τ (AppAt τ (constant "max") (constant "a")) (constant "b"))⟩,
      ⟨[], [], acAt τ (constant "max")⟩, ⟨[], [], unitAt τ (constant "max") (constant "zero")⟩,
      ⟨[], [], sortedAt τ (statementAt τ) (statementAt τ) (typeAt τ)⟩]) (by kernel_rfl) (by kernel_rfl)
    (forall_cons (constant_used x) (forall_cons (used (.definition c [] noVariables) forall_none)
      (forall_cons (used (.sum sum []) forall_none) (forall_cons (used (.unit unit [] noVariables) forall_none)
        (forall_cons type forall_none))))))

/-- **The page accepts the file.** -/
theorem accepted : ∃ Θ Θ₀ I, Accepts C file entries Θ Θ₀ I ∧
    Θ₀.constType "x" = some (family (join (.con "a") (.con "b"))) ∧
    I.apply (.con "x") = .con "x" ∧ I.apply (family other) = family other := by
  have e := Accepts.constant (C := C) .start (Accepts.new (C := C) .start (by decide)) (c := "Level") type_accepted
  have e := e.constant (c := "zero") (e.new (by decide)) (known_accepted (c := "Level") rfl)
  have e := e.constant (c := "max") (e.new (by decide)) (operation_accepted (c := "Level") rfl)
  have e := e.rules [commutes "max", associates "max", absorbs "max" (.con "zero")]
  have e := e.definition (c := "double") (w := some _) (e.new (by decide)) (function_accepted (c := "Level") rfl)
    (double_accepted rfl rfl)
  have e := e.constant (c := "F") (e.new (by decide)) (family_accepted (c := "Level") rfl)
  have e := e.constant (c := "a") (e.new (by decide)) (known_accepted (c := "Level") rfl)
  have e := e.constant (c := "b") (e.new (by decide)) (known_accepted (c := "Level") rfl)
  have e := e.definition (c := "c") (w := some _) (e.new (by decide)) (known_accepted (c := "Level") rfl)
    (greater_accepted rfl rfl rfl)
  have e := e.constant (c := "x") (e.new (by decide)) (member_accepted rfl rfl)
  have type := statement_sorted (C := C) (Θ := signature) rfl rfl rfl rfl rfl
  have e := e.statement (c := "y") (e.new (by decide))
    (type_written (.app .con (.app (.app .con .con) (.app (.app .con .con) .con))) .type (kernel! type))
    (proof_accepted rfl rfl ⟨.inr (by simp), .inr (by simp)⟩ ⟨.con, .inr (by simp)⟩ type)
  exact ⟨_, _, _, e, rfl, rfl, rfl⟩

/-- **So the theorem of the file has a proof** from the constants and the rewrite rules of the file alone. There `x` has
the type `F (max a b)`, and `c` does not stand in it any more. -/
theorem proved : ∃ Θ₀ : Theory, Θ₀.constType "x" = some (family (join (.con "a") (.con "b"))) ∧
    LambdaPiModulo Θ₀ [] (.con "x") (family other) := by
  obtain ⟨C⟩ := exists_interpretation (names (V := Empty))
  obtain ⟨_, Θ₀, I, accepts, member, term, type⟩ := accepted (C := C)
  refine ⟨Θ₀, member, ?_⟩
  obtain ⟨A, t, statement, written, proof⟩ := (checked_of_accepts accepts).theorem_proved (c := "y")
    (w := .full (family other)) (v := .full (.con "x")) List.mem_cons_self
  rwa [completes_full.mp statement, completes_full.mp written, term, type] at proof

/-! ## The same theory on the page of the logic -/

/-- **The first four entries of the file declare the theory of levels**, as it stands on the page of the logic. -/
theorem theory_eq : theory = DeduktiLogicSource.Levels.text.theory := by
  refine congr (congr (congrArg GSLT.Dedukti.Theory.mk (funext fun n => ?_)) (funext fun n => ?_))
    (funext fun r => propext ?_)
  · by_cases level : n = "Level"
    · subst level
      rfl
    by_cases zero : n = "zero"
    · subst zero
      rfl
    by_cases max : n = "max"
    · subst max
      rfl
    have other {m : String} (different : n ≠ m) {A : LF.Term} {rest : List (String × LF.Term)} :
        List.lookup n ((m, A) :: rest) = List.lookup n rest := by
      rw [List.lookup_cons, beq_false_of_ne different]
    have absent : DeduktiLogicSource.Levels.text.constants.lookup n = none := by
      rw [show DeduktiLogicSource.Levels.text.constants = [("Level", _), ("zero", _), ("max", _)] from rfl,
        other level, other zero, other max, List.lookup_nil]
    refine .trans (b := none) ?_ absent.symm
    simp [declare, Theory.empty, level, zero, max]
  · simp [declare, Theory.empty]
  · constructor
    · rintro (none | mem)
      · exact none.elim
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl
        · exact ⟨_, .tail _ (.head _), rfl⟩
        · exact ⟨_, .head _, rfl⟩
        · exact ⟨_, .tail _ (.tail _ (.head _)), rfl⟩
    · rintro ⟨e, mem, rfl⟩
      simp only [DeduktiLogicSource.Levels.text, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl
      · exact .inr (.tail _ (.head _))
      · exact .inr (.head _)
      · exact .inr (.tail _ (.tail _ (.head _)))

/-- The kernel page answers that `max a b` and `max b (max a zero)` are the same. -/
theorem sums_answered (sum : Θ.IsSum "max") (unit : Θ.HasUnit "max" (.con "zero")) :
    Answered C Θ ⟨[], [], same (writtenOut (join (.con "a") (.con "b"))) (writtenOut other)⟩ :=
  kernel! answer (C := C) (Θ := Θ) (question% "Sums") plain
    (kernel! (con "zero", con "max", con "a", con "b", ()))
    (fun τ => sameAt τ (AppAt τ (AppAt τ (constant "max") (constant "a")) (constant "b")) (otherAt τ))
    (fun τ => [⟨[], [], acAt τ (constant "max")⟩, ⟨[], [], unitAt τ (constant "max") (constant "zero")⟩])
    (by kernel_rfl) (by kernel_rfl) (forall_cons (used (.sum sum []) forall_none)
      (forall_cons (used (.unit unit [] noVariables) forall_none) forall_none))

/-- **So the page of the logic derives it with its theory of levels.** -/
theorem sums_on_page (D : GuardedPremises.Interpretation (DeduktiLogicSource.Theories.names (V := Empty)
    DeduktiLogicSource.Levels.text.declared)) :
    DeduktiLogicSource.Levels.text.Derives DeduktiLogicSource.Levels.rules D ⟨[], [],
      FamilyFormation.equation (DeduktiLogicSource.Theories.expression [] (join (.con "a") (.con "b")))
        (DeduktiLogicSource.Theories.expression [] other)⟩ := by
  have left : LF.WellScoped 0 (join (.con "a") (.con "b")) := .app (.app .con .con) .con
  have right : LF.WellScoped 0 other := .app (.app .con .con) (.app (.app .con .con) .con)
  obtain ⟨C⟩ := exists_interpretation (names (V := Empty))
  refine equal_on_page (C := C) DeduktiLogicSource.Levels.proper DeduktiLogicSource.Levels.inferences_read D
    (Δ := []) hasContext_nil trivial left right ?_
  rw [expression_closed left noVariables, expression_closed right noVariables]
  exact sums_answered DeduktiLogicSource.Levels.isSum DeduktiLogicSource.Levels.hasUnit
end
end Levels

end Mettapedia.Validation.Dedukti.KernelPage
