module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.OneThing
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.OneThing
import all Init.Data.Repr

/-!
# With a motive that is given, a name says two things

`one_thing` says that one thing can be derived of a head from a list of judgments that are not about declarations. This
file shows that the condition on the list cannot be left out. One line declares a proposition without constructors, and
the list has one judgment: that `Prop` is a motive for it. Then the recursor of this proposition has two types. In the
right one the motive is the variable that the recursor binds, in the other one it is `Prop`.

* `whyRecursor`: the derivation, as data. Its two forms differ in the premise that says what the motive is: what the
  inference for the type of a recursor assumes, or what is given.
* `two_types`: **both types are derived**, and they are different.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.GivenMotive

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table supplied
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open CodedDerivations
open ParametricSource (objects)

/-! ## The declaration, and what is said of it -/

/-- An operation with a term, and with another one below a variable. -/
def binderOf (label : String) (first second : SchemeTree) : SchemeTree :=
  .node (.inl (operationNamed label)) (.cons 0 first (.cons 1 second .nil))

/-- The level zero, the sort `Prop`, and the first place. -/
def zeroLevel : SchemeTree := termOf "lean:zero" []
def propSort : SchemeTree := termOf "lean:sort" [zeroLevel]
def firstPlace : SchemeTree := termOf "First" []

/-- What is declared: a proposition without constructors, whose recursor goes into all sorts. -/
def emptyBody : SchemeTree := binderOf "Former" propSort (termOf "Where" [termOf "Done" []])
def emptyBlock : SchemeTree :=
  termOf "Inductive" [zeroLevel, termOf "Large" [], termOf "NonRecursive" [], emptyBody]
def emptyName : SchemeTree := termOf "Declared" [termOf "lean:anonymous" []]

/-- The type at the first place of the block `h` as a term, and its recursor into `Prop`. -/
def typeIn (h : SchemeTree) : SchemeTree := termOf "Const" [termOf "Member" [h, firstPlace]]
def recursorOf (h : SchemeTree) : SchemeTree := termOf "Recursor" [h, zeroLevel]

/-- The empty proposition. -/
def emptyMember : SchemeTree := termOf "Member" [emptyName, firstPlace]
def emptyType : SchemeTree := typeIn emptyName

/-- The type of its motives. -/
def motiveType : SchemeTree := binderOf "lean:pi" emptyType propSort

/-- The functions from the empty proposition with values in `v`. -/
def valuesIn (v : SchemeTree) : SchemeTree := binderOf "lean:pi" emptyType (termOf "lean:app" [v, .idx 0])

/-- The recursor for a motive `P`, applied to it. -/
def recursorAt (P : SchemeTree) : SchemeTree := termOf "lean:app" [termOf "Const" [recursorOf emptyMember], P]

/-- The place of an inference in the list of all. -/
def placeOf (name : String) : Nat := groundAndMore.idxOf (codeOf name)

/-- A step by the inference at this place. -/
def stepAt (place : Nat) (values : List SchemeTree) (parts : List Reasoning.Proof) : Reasoning.Proof :=
  .step (.clause place values) (parts.foldr .cons .nil)

/-- What the variables of the inference for the premises of a recursor stand for, when `P` is the motive of the empty
proposition. -/
def motiveFields (P : SchemeTree) : List SchemeTree :=
  [emptyName, firstPlace, firstPlace, termOf "NonRecursive" [], termOf "Const" [.idx 0],
    termOf "lean:app" [termOf "Const" [recursorOf (.idx 0)], P], emptyMember, propSort, typeIn (.idx 0), emptyType, P,
    valuesIn P]

/-- That `P` is a motive for the empty proposition, as this inference asks it. -/
def motiveOf (P : SchemeTree) : SchemeTree := fill Sum.inl (valueOf (motiveFields P)) 0
  (premiseOf (evaluated% (codeOf "MethodsType")) 0).judgment

/-- The only line. -/
def emptyLine : SchemeTree :=
  .node (.inl (.judgment issuedNumber [])) (.cons 0 (termOf "lean:anonymous" []) (.cons 0 emptyBlock .nil))

/-- **From the line and the motive that is given, the recursor has a type** with the values `v`. -/
def recursorSays (v : SchemeTree) : InferenceCode where
  parameters := 0
  unknowns := []
  premises := [plainPremise emptyLine, plainPremise (motiveOf propSort)]
  conclusion := .node (.inl (.judgment saysNumber [])) (.cons 0 (recursorOf emptyMember)
    (.cons 0 (termOf "Says" [binderOf "lean:pi" motiveType (valuesIn v), termOf "Primitive" []]) .nil))

/-- **Its derivation.** The motive `v` of the type is `P` in the derivation, and `k` is the place of the premise that
says so. The unknown `0` is the variable for the motive. -/
def whyRecursor (v P : SchemeTree) (k : Nat) : Reasoning.Proof :=
  let result (P : SchemeTree) := recursorAt P
  stepAt (evaluated% (placeOf "RecursorMember"))
    [emptyName, firstPlace, zeroLevel, zeroLevel, termOf "Large" [], termOf "NonRecursive" [], emptyBody,
      binderOf "lean:lam" motiveType (result (.idx 0)), binderOf "lean:lam" motiveType (result (.idx 0)),
      binderOf "lean:pi" motiveType (valuesIn v)]
    [stepAt (evaluated% (placeOf "Start")) [termOf "lean:anonymous" [], emptyBlock] [premiseAt 0],
      stepAt (evaluated% (placeOf "IntoAny")) [zeroLevel] [stepAt (evaluated% (placeOf "Zero")) [] []],
      stepAt (evaluated% (placeOf "RecursionType"))
        [emptyName, zeroLevel, firstPlace, termOf "NonRecursive" [], termOf "Const" [.idx 0],
          termOf "Const" [recursorOf (.idx 0)], propSort, motiveType, termOf "Where" [termOf "Done" []],
          termOf "Where" [termOf "Done" []], termOf "TypeOf" [emptyMember], result (.idx 0), result (.idx 0),
          valuesIn v]
        [stepAt (evaluated% (placeOf "EverySort")) [zeroLevel, emptyType, emptyType, propSort] [],
          stepAt (evaluated% (placeOf "RecursionWhere"))
            [emptyName, zeroLevel, termOf "Next" [firstPlace], termOf "NonRecursive" [], termOf "Const" [.idx 0],
              termOf "lean:app" [termOf "Const" [recursorOf (.idx 0)], unknownAt 0], termOf "Done" [], termOf "Done" [],
              termOf "TypeOf" [emptyMember], result (unknownAt 0), result (unknownAt 0), valuesIn P]
            [stepAt (evaluated% (placeOf "MethodsType"))
              [emptyName, firstPlace, firstPlace, termOf "NonRecursive" [], termOf "Const" [.idx 0],
                termOf "lean:app" [termOf "Const" [recursorOf (.idx 0)], unknownAt 0], emptyMember, propSort,
                typeIn (.idx 0), emptyType, P, valuesIn P]
              [premiseAt k, stepAt (evaluated% (placeOf "EverySort")) [zeroLevel, emptyType, P, .idx 0] []]]]]

/-- What these derivations rest on: all inferences of the logic. -/
def allGround : Reasoning where
  arity := arityIn table judgmentArities
  kinds := wideKinds.kinds levelSemantics formers.arities
  logic := groundAndMore
  layers := ⟨[], fun _ => 0, 0⟩
  text _ := false
  fuel := 0

theorem allGround_right : allGround.Right where
  fits := rfl
  apart _ _ := rfl
  sorted := groundAndMore_tested.sorted
  consists := List.all_eq_true.mp (by kernel_reflexivity)
  textual := rfl
  ranked _ no := nomatch no

/-- **Both derivations are right**: the one with the motive that the recursor binds, and the one with `Prop`. -/
theorem recursor_shown :
    ([(.idx 1, unknownAt 0, 3), (propSort, propSort, 1)] : List (SchemeTree × SchemeTree × Nat)).all (fun x =>
      (recursorSays x.1).sorted (arityIn table judgmentArities) &&
        (whyRecursor x.1 x.2.1 x.2.2).proves allGround (groundAndMore[·]?) (recursorSays x.1)) = true := by
  kernel_reflexivity

variable {B : Frame (objects text Empty)} (M : Places B.Names)

/-- A closed scheme as a tree. -/
def closedTree (t : SchemeTree) : Tree := fill id (fun _ => .idx 0) 0 t

/-- What the recursor says. -/
def recursorTold (v : SchemeTree) : Tree :=
  closedTree (termOf "Says" [binderOf "lean:pi" motiveType (valuesIn v), termOf "Primitive" []])

theorem wide_kept {A : ClosedJudgment (JudgmentsWithProofs.table TextJudgments (nothing K)) B → Prop} :
    CodedWorlds.Kept (W := wideWorlds M A) LogicWorld.Holds := fun later t holds => later.2 t holds

/-- **With a motive that is given, the recursor of an empty proposition has two types**, although only one line is
known. So `one_thing` needs its condition on the list. -/
theorem two_types : ∃ (j m : ClosedJudgment (JudgmentsWithProofs.table TextJudgments (nothing K)) B)
    (h S R : Tree), inNumbers.place j.head.index = issuedNumber ∧ inNumbers.place m.head.index = motiveNumber ∧
      derivedFrom inNumbers noParameters M ((logic.recorded text).DerivesBy (Lines (· = j))) [m] (saysTree h S) ∧
      derivedFrom inNumbers noParameters M ((logic.recorded text).DerivesBy (Lines (· = j))) [m] (saysTree h R) ∧
      S ≠ R := by
  obtain ⟨j, line⟩ := exists_line M (t := closedTree emptyLine) (by kernel_reflexivity)
  obtain ⟨m, motive⟩ := exists_line M (t := closedTree (motiveOf propSort)) (by kernel_reflexivity)
  have issued : inNumbers.place j.head.index = issuedNumber :=
    Option.some.inj ((statedBy_code inNumbers noParameters M j).symm.trans (congrArg statedBy line))
  have about : inNumbers.place m.head.index = motiveNumber :=
    Option.some.inj ((statedBy_code inNumbers noParameters M m).symm.trans (congrArg statedBy motive))
  have usual : levelSemantics.usual (inNumbers.place m.head.index) = true := by rw [about]; decide
  have given : Given inNumbers noParameters M levelSemantics wideKinds
      ((logic.recorded text).DerivesBy (Lines (· = j))) (Γ := []) [m] :=
    ⟨fun h mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨motiveNumber, (statedBy_code _ _ _ h).trans (congrArg some about), by decide, by decide,
        fun no => absurd no Bool.false_ne_true⟩,
    fun h mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨fun _ => (derivedFrom_code _ _ _).mpr
          ((logic.recorded text).derivesBy_closed.hypothesis List.mem_cons_self),
        levelSemantics.formed_usual (statedBy_code _ _ _ h) usual _ _,
        levelSemantics.says_old (statedBy_code _ _ _ h) (levelSemantics.usual_old usual)⟩⟩
  have admits : wideKinds.Admits levelSemantics issuedNumber := fun _ => ⟨by decide, by decide, by decide⟩
  have derived (v P : SchemeTree) (k : Nat) (shown : ((recursorSays v).sorted (arityIn table judgmentArities) &&
      (whyRecursor v P k).proves allGround (groundAndMore[·]?) (recursorSays v)) = true)
      (told : closedTree (recursorSays v).conclusion =
        saysTree (closedTree (recursorOf emptyMember)) (recursorTold v)) :
      derivedFrom inNumbers noParameters M ((logic.recorded text).DerivesBy (Lines (· = j))) [m]
        (saysTree (closedTree (recursorOf emptyMember)) (recursorTold v)) := by
    obtain ⟨sorted, proves⟩ := Bool.and_eq_true_iff.mp shown
    have valid : CodedWorlds.Valid (W := wideWorlds M (· = j)) LogicWorld.Holds (recursorSays v) :=
      Reasoning.Proof.valid (R := allGround)
        (levelSemantics.ground (arities_right M) operationsAlone_coded logic_inside groundAndMore_tested
          fun i is => by rw [is, issued]; exact admits)
        allGround_right (fun k r found => ⟨groundAndMore_tested.sorted r (List.mem_of_getElem? found),
          groundAndMore_valid M r (List.mem_of_getElem? found)⟩) _ _ sorted proves
    have made := valid.used (wide_kept M) sorted (w := ⟨[], .inl ⟨[m], given⟩⟩) (fun _ => .idx 0)
      (fun n a found => by cases (show (none : Option Arity) = some a from found)) fun p mem => by
        rcases List.mem_cons.mp mem with rfl | mem
        · exact ⟨rfl, rfl, (congrArg (LogicWorld.Holds _) line).mp
              (holds_of_line (A' := (· = j)) rfl (by rw [issued]; decide) _)⟩
        · rw [List.mem_singleton.mp mem]
          exact ⟨rfl, rfl, (congrArg (LogicWorld.Holds _) motive).mp (given.holds m List.mem_cons_self)⟩
    exact told ▸ Semantics.Holds.derived made rfl
  have all := List.all_eq_true.mp recursor_shown
  exact ⟨j, m, closedTree (recursorOf emptyMember), recursorTold (.idx 1), recursorTold propSort, issued, about,
    derived _ _ _ (all _ List.mem_cons_self) (by kernel_reflexivity),
    derived _ _ _ (all _ (List.mem_cons_of_mem _ List.mem_cons_self)) (by kernel_reflexivity),
    fun same => absurd (congrArg (partAt [0, 1, 1, 0]) same) (by decide)⟩

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.GivenMotive
