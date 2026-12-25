module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.RuleAnswers
public import Mettapedia.GSLT.Dedukti.LawsOfRuleTyping
public import Mettapedia.GSLT.Dedukti.LeanMinusExplicit
public import Mettapedia.GSLT.Dedukti.ConfluenceApplied
public meta import Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.Claims
import all Init.Data.Repr

/-!
# Premises that the inferences about rewrite rules need

The inferences of the theory `Rules` are right in every typing that has the laws (`rules_right`). Here one of them loses
one premise, and then it is not right in the typing that compares types, for a signature that has seven constants and no
rewrite rules. So its proof cannot be compiled.

There is one example for every judgment of the theory that says something. In each of them there are terms for the
unknowns of the inference. The premises that are left hold there, and the conclusion does not.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.RuleValues

open Mettapedia.GSLT
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Theory
open Mettapedia.GSLT.LanguageDef.LFTyping (Ctx Sig lift subst0)
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (TreeValues)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Dedukti (Theory Conv ConvApplied PatternFact RuleForm RigidHead HasTypeUpTo RuleTypingLaws upToLaws
  applications_of_undefined closedBodies_of_test closedTypes_of_test ofSig_orthogonal confluent_of_orthogonal
  normalTest normal_of_normalTest not_conv_of_normal)
open Mettapedia.Logic.Relation (Confluent)
open CodedDerivations
open FamilyFormation (forall_one forall_two)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

namespace NecessaryPremises

/-! ## A signature without rewrite rules -/

/-- `n`, `m : N`, `d : D`, and `s`, `g : N → N`. -/
def declarations : Sig := [.const "N" (.srt .type), .const "D" (.srt .type), .const "n" (.con "N"),
  .const "m" (.con "N"), .const "d" (.con "D"), .const "s" (.pi (.con "N") (.con "N")),
  .const "g" (.pi (.con "N") (.con "N"))]

def signature : Theory := .ofSig declarations []

theorem closedBodies : signature.ClosedBodies := closedBodies_of_test [] (by decide +kernel)

theorem closedTypes : signature.ClosedTypes := closedTypes_of_test [] (by decide +kernel)

theorem confluent : Confluent (Dedukti.Step signature) := confluent_of_orthogonal (ofSig_orthogonal closedBodies)

theorem headed : signature.Headed := fun _ none => absurd none List.not_mem_nil

theorem products : signature.InjectiveProducts := signature.injectiveProducts confluent headed

/-- The constant `g` is static. -/
def static (c : String) : Prop := c = "g"

/-- **The typing that compares types has the laws here.** -/
def laws : RuleTypingLaws signature signature static :=
  upToLaws (.refl _) closedBodies closedTypes products (applications_of_undefined confluent headed (by
    rintro _ rfl (found | ⟨_, none, _⟩)
    · exact found rfl
    · exact absurd none List.not_mem_nil)) []

/-- Different constants are not convertible. -/
theorem constants_apart {c c' : String} (different : c ≠ c') : ¬ Conv signature (.con c) (.con c') :=
  let cover := Theory.coverOfRules declarations [] fun _ => rfl
  not_conv_of_normal confluent (normal_of_normalTest cover _ rfl) (normal_of_normalTest cover _ rfl)
    fun same => different (LF.Term.con.inj same)

theorem unique {t A B : LF.Term} (first : HasTypeUpTo signature [] t A) (second : HasTypeUpTo signature [] t B) :
    Conv signature A B := first.unique closedBodies products second

/-! ## Inferences without a premise -/

/-- An inference without the premise at the place `n`. -/
def _root_.Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.InferenceCode.without (c : InferenceCode)
    (n : Nat) : InferenceCode := { c with premises := c.premises.eraseIdx n }

/-- The names of the constants, by their numbers. -/
def constantName (i : Nat) : String := ["n", "m", "d", "N", "D", "s", "g"].getD i "n"

/-- The operation with this name, in numbers. -/
local macro "head% " name:str : term => `(HeadCode.operation (evaluated% (operationNames.idxOf $name)) [])

/-- The inference of the page with this name, in numbers. -/
local macro "clause% " name:str : term =>
  `(((evaluated% (inferences[inferenceNames.idxOf $name]'(by decide +kernel))) : InferenceCode))

abbrev constant (c : String) : Tree := .node (.unknown (["n", "m", "d", "N", "D", "s", "g"].idxOf c)) .nil
abbrev nothing : Tree := .node (head% "Nothing") .nil
abbrev here : Tree := .node (head% "Here") .nil
abbrev are (a b : Tree) : Tree := .node (head% "Are") (.cons 0 a (.cons 0 b .nil))
abbrev wanted (W r B : Tree) : Tree := .node (head% "Wanted") (.cons 0 W (.cons 0 r (.cons 0 B .nil)))
abbrev app (f a : Tree) : Tree := .node (head% "App") (.cons 0 f (.cons 0 a .nil))
abbrev lam (A t : Tree) : Tree := .node (head% "Lam") (.cons 0 A (.cons 1 t .nil))
abbrev pi (A B : Tree) : Tree := .node (head% "Pi") (.cons 0 A (.cons 1 B .nil))

/-- The values of the unknowns, from their terms. -/
abbrev valuesOf (ts : List Tree) (i : Nat) (ν : Nat → Value) : Value :=
  (values constantName).eval ν (ts.getD i (constant "n"))

/-- No variable has a value that matters. -/
abbrev noValues : Nat → Value := fun _ => ⟨{}, {}⟩

/-- The empty context, where terms are compared strictly. -/
abbrev start : Stage := ⟨[], true⟩

/-- **An inference is not right if at some terms its premises hold and its conclusion does not.** No unknown stands for
a sort. -/
theorem not_right {c : InferenceCode} (ts : List Tree)
    (plain : (c.unknowns.all fun a => decide (a.2.subst [] ≠ universeCode)) = true)
    (given : ∀ p ∈ c.premises, (model laws constantName).PremiseSays [] (valuesOf ts) start noValues p)
    (fails : ¬ (model laws constantName).SaysOf [] (valuesOf ts) 0 start noValues c.conclusion) :
    ¬ (model laws constantName).Right c := by
  intro right
  refine fails (SequentValues.implies_iff.mp (right [] (valuesOf ts) (SequentValues.natural_trees _) start noValues ?_)
    (List.forall_mem_map.mpr given))
  exact fun m q there same =>
    absurd same (of_decide_eq_true (List.all_eq_true.mp plain _ (List.mem_of_getElem? there)))

/-- Without the premise about the left side, a rule with sides of different types is accepted: `n --> d`. -/
theorem keepsArrow : ¬ (model laws constantName).Right ((clause% "KeepsArrow").without 1) := by
  refine not_right [constant "n", constant "d", nothing, nothing, constant "n", constant "D", nothing, constant "d"]
    (by kernel_rfl) (forall_two.mpr ⟨fun _ _ _ _ _ _ => trivial, fun s _ _ _ _ _ => ?_⟩) fun meant => ?_
  · have typed : Under laws s .nothing (.both .nothing .nothing) .nothing (.con "D") (.con "d") :=
      fun _ _ _ _ => .con rfl
    exact kernel! typed
  · have keeps : Keeps laws start .nothing (.arrow (.con "n") (.con "d")) := kernel! meant
    obtain ⟨B, first, second⟩ := keeps rfl trivial (.con "N") .nil (.con rfl)
    exact constants_apart (c := "N") (c' := "D") (by decide)
      (.trans _ _ _ (unique (.con rfl) first) (unique second (.con rfl)))

/-- Without the premise about the type of the function, an application gets any type: `s n` would have the type `D`. -/
theorem patternApplication : ¬ (model laws constantName).Right ((clause% "PatternApplication").without 1) := by
  refine not_right [constant "s", constant "n", constant "s", constant "n", pi (constant "N") (constant "N"),
    constant "N", constant "D", nothing, nothing] (by kernel_rfl)
    (forall_two.mpr ⟨fun s _ _ _ _ _ => ?_, fun s _ _ _ _ _ => ?_⟩) fun meant => ?_
  · have function : Pattern laws s ⟨{ term := .con "s" }, {}⟩ ⟨{ term := .pi (.con "N") (.con "N") }, {}⟩
        ⟨{ fact := .nothing }, {}⟩ := fun _ _ _ _ => ⟨.con rfl, trivial⟩
    exact kernel! function
  · have argument : Suits laws s ⟨{ term := .con "N" }, {}⟩ ⟨{ term := .con "n" }, {}⟩ ⟨{ fact := .nothing }, {}⟩ :=
      fun _ _ _ => trivial
    exact kernel! argument
  · have application : Pattern laws start ⟨{ term := .app (.con "s") (.con "n") }, {}⟩ ⟨{ term := .con "D" }, {}⟩
        ⟨{ fact := .both .nothing .nothing }, {}⟩ := kernel! meant
    have typed : HasTypeUpTo signature [] (.app (.con "s") (.con "n")) (.con "N") :=
      .app (A := .con "N") (B := .con "N") (.con rfl) (.con rfl)
    exact constants_apart (c := "N") (c' := "D") (by decide) (unique typed (application rfl .nil _ typed).1)

/-- Without the premise about the term, two types would be the same wherever the term has one of them. -/
theorem suitsOther : ¬ (model laws constantName).Right ((clause% "SuitsOther").without 0) := by
  refine not_right [constant "n", constant "n", constant "N", constant "D", nothing] (by kernel_rfl)
    (fun _ mem => (List.not_mem_nil mem).elim) fun meant => ?_
  have suits : Suits laws start ⟨{ term := .con "N" }, {}⟩ ⟨{ term := .con "n" }, {}⟩
      ⟨{ fact := .both .nothing (.are (.con "D") (.con "N")) }, {}⟩ := kernel! meant
  exact constants_apart (c := "D") (c' := "N") (by decide) (suits rfl .nil (.con rfl)).2

/-- Without the premise about the second fact, anything can be said in its place. -/
theorem closesBoth : ¬ (model laws constantName).Right ((clause% "ClosesBoth").without 1) := by
  refine not_right [constant "N", nothing, nothing, nothing, are (constant "N") (constant "D")] (by kernel_rfl)
    (forall_one.mpr fun s _ _ _ _ _ => ?_) fun meant => ?_
  · have closes : Closes laws s ⟨{ term := .con "N" }, {}⟩ ⟨{}, {}⟩ ⟨{}, {}⟩ := fun holds => holds
    exact kernel! closes
  · have closes : Closes laws start ⟨{ term := .con "N" }, {}⟩ ⟨{}, { fact := .both .nothing .nothing }⟩
        ⟨{ fact := .both .nothing (.are (.con "N") (.con "D")) }, {}⟩ := kernel! meant
    exact constants_apart (c := "N") (c' := "D") (by decide) (closes ⟨trivial, trivial⟩).2

/-- Without the premise about the variable that is left, anything can be said in place of the fact. -/
theorem leavesEach : ¬ (model laws constantName).Right ((clause% "LeavesEach").without 1) := by
  refine not_right [constant "N", constant "N", nothing, nothing, are (constant "N") (constant "D")] (by kernel_rfl)
    (forall_one.mpr fun s _ _ _ _ _ => ?_) fun meant => ?_
  · have leaves : Closes laws s ⟨{ term := .con "N" }, {}⟩ ⟨{}, {}⟩ ⟨{}, {}⟩ := fun holds => holds
    exact kernel! leaves
  · have leaves : Closes laws start ⟨{ term := .con "N" }, {}⟩ ⟨{}, { fact := .each (.con "N") .nothing }⟩
        ⟨{ fact := .are (.con "N") (.con "D") }, {}⟩ := kernel! meant
    exact constants_apart (c := "N") (c' := "D") (by decide) (leaves trivial)

/-- Without the premise that computes the first term, something else would be compared: from `n == n` would follow
`m == n`. -/
theorem splits : ¬ (model laws constantName).Right ((clause% "Splits").without 0) := by
  refine not_right [constant "n", constant "n", constant "m", constant "n", are (constant "m") (constant "n")]
    (by kernel_rfl) (forall_two.mpr ⟨fun s _ _ _ _ _ => ?_, fun s _ _ _ _ _ => ?_⟩) fun meant => ?_
  · have same : Same laws s (.con "n") (.con "n") := .refl _
    exact kernel! same
  · have parts : Splits laws s ⟨{ term := .con "m" }, {}⟩ ⟨{ term := .con "n" }, {}⟩
        ⟨{ fact := .are (.con "m") (.con "n") }, {}⟩ := fun same => same
    exact kernel! parts
  · have splits : Splits laws start ⟨{ term := .con "n" }, {}⟩ ⟨{ term := .con "n" }, {}⟩
        ⟨{ fact := .are (.con "m") (.con "n") }, {}⟩ := kernel! meant
    exact constants_apart (c := "m") (c' := "n") (by decide) (splits (.refl _))

/-- Without the premise that the first function is rigid, its argument need not matter: `(x => g n) m` is `g n`, and
`m` is not `n`. -/
theorem partsApplication : ¬ (model laws constantName).Right ((clause% "PartsApplication").without 0) := by
  refine not_right [lam (constant "N") (app (constant "g") (constant "n")), constant "m", constant "g", constant "n",
    nothing, are (constant "m") (constant "n")] (by kernel_rfl)
    (List.forall_mem_cons.mpr ⟨fun s _ _ _ _ _ => ?_, forall_two.mpr ⟨fun s _ _ _ _ _ => ?_, fun s _ _ _ _ _ => ?_⟩⟩)
    fun meant => ?_
  · have rigid : RigidHead static (.con "g") := .con rfl
    exact kernel! rigid
  · have functions : Splits laws s ⟨{ term := .lam (.con "N") (.app (.con "g") (.con "n")) }, {}⟩
        ⟨{ term := .con "g" }, {}⟩ ⟨{ fact := .nothing }, {}⟩ := fun _ => trivial
    exact kernel! functions
  · have arguments : Splits laws s ⟨{ term := .con "m" }, {}⟩ ⟨{ term := .con "n" }, {}⟩
        ⟨{ fact := .are (.con "m") (.con "n") }, {}⟩ := fun same => same
    exact kernel! arguments
  · have applications : Splits laws start
        ⟨{ term := .app (.lam (.con "N") (.app (.con "g") (.con "n"))) (.con "m") }, {}⟩
        ⟨{ term := .app (.con "g") (.con "n") }, {}⟩
        ⟨{ fact := .both .nothing (.are (.con "m") (.con "n")) }, {}⟩ := kernel! meant
    have same : Conv signature (.app (.lam (.con "N") (.app (.con "g") (.con "n"))) (.con "m"))
        (.app (.con "g") (.con "n")) := .rel _ _ (.root (.beta (.con "N") (.app (.con "g") (.con "n")) (.con "m")))
    exact constants_apart (c := "m") (c' := "n") (by decide) (applications same).2

/-- Without its premise, a function that is always `n` would also be the one that is always `m`. -/
theorem expandsBelow : ¬ (model laws constantName).Right ((clause% "ExpandsBelow").without 0) := by
  refine not_right [here, lam (constant "N") (constant "n"), constant "N", constant "n", constant "m"] (by kernel_rfl)
    (fun _ mem => (List.not_mem_nil mem).elim) fun meant => ?_
  have expands : Expands laws 1 (.lam (.con "N") (.con "n")) (.lam (.con "N") (.con "n"))
    (.lam (.con "N") (.con "m")) := kernel! meant
  have same : Conv signature (.lam (.con "N") (.con "m")) (.lam (.con "N") (.con "n")) := expands (.refl _)
  have applied := Conv.app same (.refl (.con "n"))
  exact constants_apart (c := "m") (c' := "n") (by decide)
    (.trans _ _ _ (.symm _ _ (.rel _ _ (.root (.beta (.con "N") (.con "m") (.con "n")))))
      (.trans _ _ _ applied (.rel _ _ (.root (.beta (.con "N") (.con "n") (.con "n"))))))

/-- Without the premise about the declared type, a term would have two types that need not be the same. -/
theorem underTyped : ¬ (model laws constantName).Right ((clause% "UnderTyped").without 0) := by
  refine not_right [constant "n", constant "N", constant "D", nothing, nothing,
    wanted nothing (constant "m") (constant "D"), constant "m"] (by kernel_rfl)
    (forall_one.mpr fun s _ _ _ _ _ => ?_) fun meant => ?_
  · have under : Under laws s (.are (.con "D") (.con "N")) .nothing .nothing (.con "D") (.con "m") :=
      fun same => (constants_apart (c := "D") (c' := "N") (by decide) same).elim
    exact kernel! under
  · have under : Under laws start (.has (.con "n") (.con "N")) .nothing .nothing (.con "D") (.con "m") := kernel! meant
    have typed : HasTypeUpTo signature [] (.con "m") (.con "D") := under ⟨.nil, .con rfl⟩ trivial trivial .nil
    exact constants_apart (c := "N") (c' := "D") (by decide) (unique (.con rfl) typed)

/-- Without the premise that checks the right side, it would have any type. -/
theorem lastNothing : ¬ (model laws constantName).Right ((clause% "LastNothing").without 1) := by
  refine not_right [nothing, constant "n", constant "D", constant "n"] (by kernel_rfl)
    (forall_one.mpr fun _ _ _ _ _ _ => trivial) fun meant => ?_
  have last : PatternFact.nothing.Holds laws [] → Typed laws start (.con "n") (.con "D") := kernel! meant
  exact constants_apart (c := "N") (c' := "D") (by decide) (unique (.con rfl) (last trivial .nil))

end NecessaryPremises
end Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.RuleValues
