module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.RuleModel
public meta import Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.Claims
import all Init.Data.Repr

/-!
# The inferences about rewrite rules are right
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.RuleValues

open Mettapedia.GSLT
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.LFTyping (Ctx lift subst0)
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.TreeValues (consValue)
open Mettapedia.GSLT.Dedukti (Theory Conv ConvApplied PatternFact RuleForm RuleTypingLaws RigidHead consAssignment)
open Mettapedia.GSLT.Compilation.Correctness.CodedDerivations
open Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.SequentValues (Implies)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

variable {told used : Theory} {static : String → Prop} {L : RuleTypingLaws told used static} {name : Nat → String}
  {s : Stage} {sorts : List SortCode} {value : Nat → (Nat → Value) → Value} {ν : Nat → Value}

/-! ## Terms that are compared -/

theorem conv_told {t u : LF.Term} (same : Same L s t u) (strict : s.strict = true) : Conv told t u :=
  match s, strict with
  | ⟨_, true⟩, _ => same

theorem conv_used {t u : LF.Term} (same : Same L s t u) : Conv used t u :=
  match s with
  | ⟨_, true⟩ => Conv.mono L.contained same
  | ⟨_, false⟩ => same

/-! ## Values of unknowns -/

section Unknowns
variable (natural : (model L name).Natural value)
include natural

theorem move_value (κ : Nat → LF.Term) (m : Nat) (ν : Nat → Value) :
    (value m ν).move κ = value m fun i => (ν i).move κ := natural.moved κ m ν

/-- An unknown below a new variable that it does not mention. -/
theorem value_raised (m : Nat) :
    (value m fun i => (ν i).move Dedukti.raised).here.term = lift 1 0 (value m ν).here.term :=
  (congrArg (·.here.term) (move_value natural _ m ν).symm).trans (Dedukti.inst_raised _)

/-- The value of an unknown whose first variable stands for the term `a`. -/
theorem value_term (a : LF.Term) (m : Nat) : value m (consValue ⟨{ term := a }, {}⟩ ν) =
    (value m (fresh ν)).move (consAssignment a .var) := by
  refine ((move_value natural (consAssignment a .var) m _).trans (congrArg (value m) (funext fun i => ?_))).symm
  cases i with
  | zero => exact congrArg (fun t => (⟨{ term := t }, {}⟩ : Value)) (Dedukti.inst_var _ 0)
  | succ i =>
    refine (Value.move_move _ _ (ν i)).trans
      ((congrArg (Value.move · (ν i)) (funext fun j => ?_)).trans (ν i).move_self)
    exact Dedukti.inst_var _ (j + 1)

/-- **An unknown whose first variable stands for a value** has an instance of the unknown as its term. -/
theorem value_at (s : Stage) (v : Value) (m : Nat) :
    Same L s (subst0 v.here.term (value m (fresh ν)).here.term)
      (value m (consValue v ν)).here.term := by
  have first : subst0 v.here.term (value m (fresh ν)).here.term =
      (value m (consValue ⟨{ term := v.here.term }, {}⟩ ν)).here.term :=
    (Dedukti.subst0_eq_inst _ _).trans (congrArg (·.here.term) (value_term natural v.here.term m).symm)
  rw [first]
  exact natural.related (kept L name s) m fun | 0 => .refl _ | _ + 1 => .refl _

/-! ## Hypotheses -/

theorem always_typed {i j : Nat} (typed : L.Ty s.context (value i ν).here.term (value j ν).here.term) (s' : Stage)
    (κ : Nat → LF.Term) (after : Later s s' κ) :
    Typed L s' (value i fun k => (ν k).move κ).here.term (value j fun k => (ν k).move κ).here.term := fun _ => by
  rw [← move_value natural, ← move_value natural]
  exact after.ty L typed

theorem always_same {i j : Nat} (same : Same L s (value i ν).here.term (value j ν).here.term) (s' : Stage)
    (κ : Nat → LF.Term) (after : Later s s' κ) :
    Same L s' (value i fun k => (ν k).move κ).here.term (value j fun k => (ν k).move κ).here.term := by
  rw [← move_value natural, ← move_value natural]
  exact after.same L same

theorem always_given {k i j : Nat} (d : Nat → Nat)
    (given : ConvApplied (s.theory told used) (d (value k ν).here.depth) (value i ν).here.term (value j ν).here.term)
    (s' : Stage) (κ : Nat → LF.Term) (after : Later s s' κ) : ConvApplied (s'.theory told used)
      (d (value k fun l => (ν l).move κ).here.depth) (value i fun l => (ν l).move κ).here.term
      (value j fun l => (ν l).move κ).here.term := by
  rw [← move_value natural, ← move_value natural, ← move_value natural]
  have moved := ConvApplied.instantiate (closed L s) κ given
  obtain ⟨_, _, _, strict⟩ := after
  match s, s', strict with
  | ⟨_, true⟩, ⟨_, true⟩, _ | ⟨_, false⟩, ⟨_, false⟩, _ => exact moved
  | ⟨_, true⟩, ⟨_, false⟩, _ => exact moved.mono L.contained
  | ⟨_, false⟩, ⟨_, true⟩, strict => exact nomatch strict rfl

/-- The type of a new variable. -/
theorem always_new {i : Nat} (s' : Stage) (κ : Nat → LF.Term)
    (after : Later ⟨(value i ν).here.term :: s.context, s.strict⟩ s' κ) :
    Typed L s' (Dedukti.inst κ (.var 0)) (value i fun k => ((ν k).move Dedukti.raised).move κ).here.term := fun _ => by
  have typed := after.ty L (L.first (value i ν).here.term s.context)
  rw [← Dedukti.inst_raised] at typed
  rw [← move_value natural, ← move_value natural]
  exact typed
end Unknowns

omit L in
theorem always_bound (s s' : Stage) (κ : Nat → LF.Term) :
    Later s s' κ → ∃ i, Dedukti.inst κ (.var 0) = .var i := by
  rintro ⟨Ξ, _, rfl, _⟩
  exact ⟨_, Dedukti.inst_var _ 0⟩

/-! ## Premises -/

section Premises
variable {hs : List SchemeTree} {j : SchemeTree}

/-- Any value can stand for a variable for an expression. -/
theorem exprs_fit : ∀ (n i : Nat) (q : SortCode),
    (SortCode.substAll sorts (List.replicate n (.former 0 [])))[i]? = some q → q ≠ universeCode
  | 0, _, _, there => nomatch there
  | _ + 1, 0, _, there => by
      cases there
      exact nofun
  | n + 1, i + 1, q, there => exprs_fit n i q there

/-- **A premise below a new variable** of the type `D`. -/
theorem premise_fresh (premise : (model L name).PremiseSays sorts value s ν ⟨[.former 0 []], hs, j⟩) (D : LF.Term) :
    Implies (hs.map ((model L name).AlwaysOf sorts value 1 ⟨D :: s.context, s.strict⟩ (fresh ν)))
      ((model L name).SaysOf sorts value 1 ⟨D :: s.context, s.strict⟩ (fresh ν) j) :=
  premise ⟨D :: s.context, s.strict⟩ Dedukti.raised _ ⟨[D], rfl, rfl, id⟩
    (fun i q there same => absurd same (exprs_fit 1 i q there)) fun _ => rfl

/-- **A premise for a value of its variable.** -/
theorem premise_at (premise : (model L name).PremiseSays sorts value s ν ⟨[.former 0 []], hs, j⟩) (v : Value) :
    Implies (hs.map ((model L name).AlwaysOf sorts value 1 s (consValue v ν)))
      ((model L name).SaysOf sorts value 1 s (consValue v ν) j) :=
  premise s .var _ ⟨[], rfl, rfl, id⟩ (fun i q there same => absurd same (exprs_fit 1 i q there))
    fun i => (ν i).move_self.symm

/-- **A premise where terms are compared by all that is convertible in the end.** -/
theorem premise_loosened (premise : (model L name).PremiseSays sorts value s ν ⟨[], hs, j⟩) :
    Implies (hs.map ((model L name).AlwaysOf sorts value 0 ⟨s.context, false⟩ ν))
      ((model L name).SaysOf sorts value 0 ⟨s.context, false⟩ ν j) :=
  premise ⟨s.context, false⟩ .var ν ⟨[], rfl, rfl, nofun⟩ (fun _ _ none => nomatch none) fun i => (ν i).move_self.symm
end Premises

/-- An inference is right if its conclusion holds for all values of its unknowns for which its premises hold. -/
theorem right_of {c : InferenceCode}
    (right : ∀ (sorts : List SortCode) (value : Nat → (Nat → Value) → Value), (model L name).Natural value →
      ∀ (s : Stage) (ν : Nat → Value),
        (∀ (m : Nat) q, c.unknowns[m]? = some ([], q) → (model L name).Fits (q.subst sorts) (value m ν)) →
          Implies (c.premises.map ((model L name).PremiseSays sorts value s ν))
            ((model L name).SaysOf sorts value 0 s ν c.conclusion)) : (model L name).Right c := right

/-- The inference of the page with this name, in numbers. -/
local macro "clause% " name:str : term =>
  `((evaluated% (inferences[inferenceNames.idxOf $name]'(by decide +kernel))))

/-! ## The left side of a rule -/

theorem placeVariable : (model L name).Right (clause% "PlaceVariable") := fun _ _ _ _ _ _ _ => trivial

theorem placeApplied : (model L name).Right (clause% "PlaceApplied") := fun _ _ _ _ _ _ _ _ => trivial

theorem rigidConstant : (model L name).Right (clause% "RigidConstant") := by
  refine right_of fun sorts value _ s ν _ => ?_
  intro known
  obtain ⟨n, known, same⟩ : ∃ n, static n ∧ (value 0 ν).here.term = .con n := known.here
  show RigidHead static (value 0 ν).here.term
  rw [same]
  exact .con known

theorem rigidBound : (model L name).Right (clause% "RigidBound") := by
  refine right_of fun sorts value _ s ν _ => ?_
  intro known
  obtain ⟨n, same⟩ : ∃ i, (value 0 ν).here.term = .var i := known.here
  show RigidHead static (value 0 ν).here.term
  rw [same]
  exact .var n

theorem rigidApplication : (model L name).Right (clause% "RigidApplication") := by
  refine right_of fun sorts value _ s ν _ => ?_
  intro function
  have function : RigidHead static (value 0 ν).here.term := function.here
  exact RigidHead.app _ function

theorem looseConstant : (model L name).Right (clause% "LooseConstant") := fun _ _ _ _ _ _ _ => trivial

theorem looseVariable : (model L name).Right (clause% "LooseVariable") := fun _ _ _ _ _ _ _ => trivial

theorem looseApplication : (model L name).Right (clause% "LooseApplication") := fun _ _ _ _ _ _ _ => trivial

theorem patternConstant : (model L name).Right (clause% "PatternConstant") := by
  refine right_of fun sorts value _ s ν _ => ?_
  intro known _ entries _ _
  have known : Typed L s (value 0 ν).here.term (value 1 ν).here.term := known.here
  exact ⟨known entries, trivial⟩

theorem patternApplication : (model L name).Right (clause% "PatternApplication") := by
  refine right_of fun sorts value natural s ν _ => ?_
  intro function head argument strict entries T typed
  have function : Pattern L s (value 2 ν) (value 4 ν) (value 7 ν) := function.here
  have head : Same L s (value 4 ν).here.term
    (.pi (value 5 ν).here.term (value 6 (fresh ν)).here.term) := head.here
  have argument : Suits L s (value 5 ν) (value 3 ν) (value 8 ν) := argument.here
  obtain ⟨typed, facts⟩ := Dedukti.typed_pattern_app entries (function strict entries) (conv_told head strict)
    (argument strict entries) typed
  exact ⟨L.convert typed (conv_told (value_at natural s _ 6) strict), facts⟩

theorem suitsPlace : (model L name).Right (clause% "SuitsPlace") :=
  fun _ _ _ _ _ _ _ _ entries typed => ⟨entries, typed⟩

theorem suitsOther : (model L name).Right (clause% "SuitsOther") := by
  refine right_of fun sorts value _ s ν _ => ?_
  intro known strict entries typed
  have known : Pattern L s (value 1 ν) (value 3 ν) (value 4 ν) := known.here
  exact Dedukti.typed_pattern_other entries (known strict entries) typed

theorem suitsFunction : (model L name).Right (clause% "SuitsFunction") := by
  refine right_of fun sorts value natural s ν _ => ?_
  intro head body closes strict entries typed
  have head : Same L s (value 2 ν).here.term
    (.pi (value 3 ν).here.term (value 4 (fresh ν)).here.term) := head.here
  have body : Suits L ⟨(value 3 ν).here.term :: s.context, s.strict⟩ (value 4 (fresh ν))
      (value 1 (fresh ν)) (value 5 (fresh ν)) :=
    premise_fresh body (value 3 ν).here.term (always_bound _) (always_new natural)
  have closes : Closes L s (value 3 ν) ⟨{}, (value 5 (fresh ν)).here⟩ (value 6 ν) := closes.here
  exact Dedukti.typed_pattern_lam entries (conv_told head strict) (body strict) closes typed

/-! ## Leaving the scope of a variable -/

theorem closesApart : (model L name).Right (clause% "ClosesApart") := by
  refine right_of fun sorts value natural s ν _ => ?_
  intro holds
  have holds : (value 1 fun i => (ν i).move Dedukti.raised).here.fact.Holds L ((value 0 ν).here.term :: s.context) :=
    holds
  rw [← move_value natural] at holds
  exact PatternFact.of_raised holds

theorem closesBoth : (model L name).Right (clause% "ClosesBoth") := by
  refine right_of fun sorts value _ s ν _ => ?_
  intro first second holds
  have first : Closes L s (value 0 ν) ⟨{}, (value 1 (fresh ν)).here⟩ (value 3 ν) := first.here
  have second : Closes L s (value 0 ν) ⟨{}, (value 2 (fresh ν)).here⟩ (value 4 ν) := second.here
  exact ⟨first holds.1, second holds.2⟩

theorem closesLeaves : (model L name).Right (clause% "ClosesLeaves") := by
  refine right_of fun sorts value _ s ν _ => ?_
  intro leaves
  exact leaves.here

theorem closesItself : (model L name).Right (clause% "ClosesItself") := fun _ _ _ _ _ _ holds => holds

theorem leavesHas : (model L name).Right (clause% "LeavesHas") := by
  refine right_of fun sorts value natural s ν _ => ?_
  intro holds
  have holds : (PatternFact.has (.app (value 1 fun i => (ν i).move Dedukti.raised).here.term (.var 0))
      (value 2 (fresh ν)).here.term).Holds L ((value 0 ν).here.term :: s.context) := holds
  rw [value_raised natural] at holds
  exact PatternFact.holds_applied holds

theorem leavesGives : (model L name).Right (clause% "LeavesGives") := by
  refine right_of fun sorts value natural s ν _ => ?_
  intro holds
  have holds : (PatternFact.gives (value 1 fun i => (ν i).move Dedukti.raised).here.depth
      (.app (value 2 fun i => (ν i).move Dedukti.raised).here.term (.var 0))
      (value 3 (fresh ν)).here.term).Holds L ((value 0 ν).here.term :: s.context) := holds
  rw [value_raised natural, ← move_value natural _ 1 ν] at holds
  exact PatternFact.holds_given holds

theorem leavesAre : (model L name).Right (clause% "LeavesAre") :=
  fun _ _ _ _ _ _ holds => PatternFact.holds_same holds

theorem leavesWaits : (model L name).Right (clause% "LeavesWaits") :=
  fun _ _ _ _ _ _ holds => PatternFact.holds_same holds

/-- The value of an unknown with two variables, if the variables change places. -/
theorem value_exchanged (natural : (model L name).Natural value) (m : Nat) :
    (value m (consValue (fresh (fresh ν) 1) (consValue (fresh (fresh ν) 0)
      fun i => fresh (fresh ν) (i + 2)))).move Dedukti.exchanged =
      value m (consValue (fresh (fresh ν) 0) (consValue (fresh (fresh ν) 1)
        fun i => fresh (fresh ν) (i + 2))) := by
  refine (move_value natural _ m _).trans (congrArg (value m) (funext fun i => ?_))
  match i with
  | 0 | 1 => rfl
  | i + 2 =>
    change (((ν i).move Dedukti.raised).move Dedukti.raised).move Dedukti.exchanged =
      ((ν i).move Dedukti.raised).move Dedukti.raised
    rw [Value.move_move, Value.move_move, Value.move_move]
    refine congrArg (Value.move · (ν i)) (funext fun j => ?_)
    exact ((Dedukti.inst_var _ (j + 1)).trans (Dedukti.inst_var _ (j + 2))).trans
      (Dedukti.inst_var Dedukti.raised (j + 1)).symm

theorem leavesEach : (model L name).Right (clause% "LeavesEach") := by
  refine right_of fun sorts value natural s ν _ => ?_
  intro inner outer holds
  have inner : Closes L ⟨(value 1 ν).here.term :: s.context, s.strict⟩ (value 0 fun i => (ν i).move Dedukti.raised)
      ⟨{}, (value 2 (consValue (fresh (fresh ν) 0) (consValue (fresh (fresh ν) 1)
        fun i => fresh (fresh ν) (i + 2)))).here⟩ (value 3 (fresh ν)) :=
    premise_fresh inner (value 1 ν).here.term
  have outer : Closes L s (value 1 ν) ⟨{}, (value 3 (fresh ν)).here⟩ (value 4 ν) := outer.here
  have holds : (PatternFact.each (value 1 fun i => (ν i).move Dedukti.raised).here.term
      (value 2 (consValue (fresh (fresh ν) 1) (consValue (fresh (fresh ν) 0)
        fun i => fresh (fresh ν) (i + 2)))).here.fact).Holds L ((value 0 ν).here.term :: s.context) := holds
  rw [value_raised natural] at holds
  refine outer (inner ?_)
  rw [value_raised natural, ← value_exchanged natural]
  exact PatternFact.holds_exchanged holds

/-! ## Parts of convertible terms -/

theorem splits : (model L name).Right (clause% "Splits") := by
  refine right_of fun sorts value _ s ν _ => ?_
  intro first second parts same
  have first : Same L s (value 0 ν).here.term (value 2 ν).here.term := first.here
  have second : Same L s (value 1 ν).here.term (value 3 ν).here.term := second.here
  have parts : Splits L s (value 2 ν) (value 3 ν) (value 4 ν) := parts.here
  exact parts (.trans _ _ _ (.symm _ _ (conv_used first)) (.trans _ _ _ same (conv_used second)))

theorem partsNothing : (model L name).Right (clause% "PartsNothing") := fun _ _ _ _ _ _ _ => trivial

theorem partsLeft : (model L name).Right (clause% "PartsLeft") := fun _ _ _ _ _ _ _ same => same

theorem partsRight : (model L name).Right (clause% "PartsRight") := fun _ _ _ _ _ _ _ same => .symm _ _ same

theorem partsPi : (model L name).Right (clause% "PartsPi") := by
  refine right_of fun sorts value _ s ν _ => ?_
  intro domains codomains closes same
  have domains : Splits L s (value 0 ν) (value 2 ν) (value 4 ν) := domains.here
  have codomains : Splits L ⟨(value 0 ν).here.term :: s.context, s.strict⟩ (value 1 (fresh ν))
      (value 3 (fresh ν)) (value 5 (fresh ν)) :=
    premise_fresh codomains (value 0 ν).here.term (always_bound _)
  have closes : Closes L s (value 0 ν) ⟨{}, (value 5 (fresh ν)).here⟩ (value 6 ν) := closes.here
  exact Dedukti.conv_parts_pi domains codomains closes same

theorem partsLam : (model L name).Right (clause% "PartsLam") := by
  refine right_of fun sorts value _ s ν _ => ?_
  intro bodies closes same
  have bodies : Splits L ⟨(value 0 ν).here.term :: s.context, s.strict⟩ (value 1 (fresh ν))
      (value 3 (fresh ν)) (value 4 (fresh ν)) :=
    premise_fresh bodies (value 0 ν).here.term (always_bound _)
  have closes : Closes L s (value 0 ν) ⟨{}, (value 4 (fresh ν)).here⟩ (value 5 ν) := closes.here
  exact Dedukti.conv_parts_lam bodies closes same

theorem partsApplication : (model L name).Right (clause% "PartsApplication") := by
  refine right_of fun sorts value _ s ν _ => ?_
  intro left right functions arguments same
  have left : RigidHead static (value 0 ν).here.term := left.here
  have right : RigidHead static (value 2 ν).here.term := right.here
  have functions : Splits L s (value 0 ν) (value 2 ν) (value 4 ν) := functions.here
  have arguments : Splits L s (value 1 ν) (value 3 ν) (value 5 ν) := arguments.here
  exact Dedukti.conv_parts_app left right functions arguments same

theorem partsLooseLeft : (model L name).Right (clause% "PartsLooseLeft") := fun _ _ _ _ _ _ _ same => same

theorem partsLooseRight : (model L name).Right (clause% "PartsLooseRight") :=
  fun _ _ _ _ _ _ _ same => .symm _ _ same

theorem partsApart : (model L name).Right (clause% "PartsApart") := fun _ _ _ _ _ _ _ => trivial

/-! ## The right side of a rule -/

theorem knownFires : (model L name).Right (clause% "KnownFires") := fun _ _ _ _ _ _ _ => trivial

theorem knownGives : (model L name).Right (clause% "KnownGives") := fun _ _ _ _ _ _ _ => trivial

theorem knownBelow : (model L name).Right (clause% "KnownBelow") := fun _ _ _ _ _ _ _ => trivial

theorem expandsHere : (model L name).Right (clause% "ExpandsHere") := fun _ _ _ _ _ _ same => same

theorem expandsBelow : (model L name).Right (clause% "ExpandsBelow") := by
  refine right_of fun sorts value natural s ν _ => ?_
  intro inner same
  have inner : Expands L (value 0 fun i => (ν i).move Dedukti.raised).here.depth
      (.app (value 1 fun i => (ν i).move Dedukti.raised).here.term (.var 0))
      (value 3 (fresh ν)).here.term (value 4 (fresh ν)).here.term :=
    premise_fresh inner (value 2 ν).here.term
  rw [value_raised natural, ← move_value natural _ 0 ν] at inner
  exact Dedukti.conv_expanded L.closed inner same

theorem underBoth : (model L name).Right (clause% "UnderBoth") := by
  refine right_of fun sorts value _ s ν _ => ?_
  intro next facts others waits
  have next : Under L s (value 0 ν).here.fact (.both (value 1 ν).here.fact (value 2 ν).here.fact)
    (value 3 ν).here.fact (value 4 ν).here.term (value 5 ν).here.term := next.here
  exact next facts.1 ⟨facts.2, others⟩ waits

theorem underNext : (model L name).Right (clause% "UnderNext") := by
  refine right_of fun sorts value _ s ν _ => ?_
  intro next _ others waits
  have next : Under L s (value 0 ν).here.fact (value 1 ν).here.fact (value 2 ν).here.fact (value 3 ν).here.term
    (value 4 ν).here.term := next.here
  exact next others.1 others.2 waits

theorem underNothing : (model L name).Right (clause% "UnderNothing") := by
  refine right_of fun sorts value _ s ν _ => ?_
  intro last _ _ waits
  have last : (value 0 ν).here.fact.Holds L s.context → Typed L s (value 2 ν).here.term (value 1 ν).here.term :=
    last.here
  exact last waits

theorem underTyped : (model L name).Right (clause% "UnderTyped") := by
  refine right_of fun sorts value _ s ν _ => ?_
  intro known next typed others waits
  have known : Typed L s (value 0 ν).here.term (value 2 ν).here.term := known.here
  have next : Under L s (.are (value 2 ν).here.term (value 1 ν).here.term) (value 3 ν).here.fact
    (value 4 ν).here.fact (value 5 ν).here.term (value 6 ν).here.term := next.here
  exact next (L.unique typed.1 (known typed.1) typed.2) others waits

theorem underHas : (model L name).Right (clause% "UnderHas") := by
  refine right_of fun sorts value natural s ν _ => ?_
  intro next typed others waits
  have next := next.here (always_typed natural typed.2)
  have next : Under L s .nothing (value 2 ν).here.fact (value 3 ν).here.fact (value 4 ν).here.term
    (value 5 ν).here.term := next
  exact next trivial others waits

theorem underKnown : (model L name).Right (clause% "UnderKnown") := by
  refine right_of fun sorts value _ s ν _ => ?_
  intro _ expands next given others waits
  have expands : Expands L (value 0 ν).here.depth (value 1 ν).here.term (value 2 ν).here.term (value 3 ν).here.term :=
    expands.here
  have next : Under L s (.are (value 3 ν).here.term (value 2 ν).here.term) (value 4 ν).here.fact
    (value 5 ν).here.fact (value 6 ν).here.term (value 7 ν).here.term := next.here
  exact next (expands given) others waits

theorem underFires : (model L name).Right (clause% "UnderFires") := by
  refine right_of fun sorts value natural s ν _ => ?_
  intro next same others waits
  have next := premise_loosened next (always_same (s := ⟨s.context, false⟩) natural same)
  have next : Under L ⟨s.context, false⟩ (value 3 ν).here.fact (value 2 ν).here.fact .nothing (value 4 ν).here.term
    (value 5 ν).here.term := next
  exact next waits others trivial

theorem underGives : (model L name).Right (clause% "UnderGives") := by
  refine right_of fun sorts value natural s ν _ => ?_
  intro next given others waits
  have next := premise_loosened next (always_given (s := ⟨s.context, false⟩) natural (· + 1) given)
  have next : Under L ⟨s.context, false⟩ (value 4 ν).here.fact (value 3 ν).here.fact .nothing (value 5 ν).here.term
    (value 6 ν).here.term := next
  exact next waits others trivial

theorem underAre : (model L name).Right (clause% "UnderAre") := by
  refine right_of fun sorts value _ s ν _ => ?_
  intro parts next same others waits
  have parts : Splits L s (value 0 ν) (value 1 ν) (value 2 ν) := parts.here
  have next : Under L s (value 2 ν).here.fact (value 3 ν).here.fact (value 4 ν).here.fact (value 5 ν).here.term
    (value 6 ν).here.term := next.here
  exact next (parts same) others waits

theorem underWaits : (model L name).Right (clause% "UnderWaits") := by
  refine right_of fun sorts value _ s ν _ => ?_
  intro next same others waits
  have next : Under L s .nothing (value 2 ν).here.fact
    (.both (.are (value 0 ν).here.term (value 1 ν).here.term) (value 3 ν).here.fact) (value 4 ν).here.term
    (value 5 ν).here.term := next.here
  exact next trivial others ⟨same, waits⟩

theorem underEach : (model L name).Right (clause% "UnderEach") := by
  refine right_of fun sorts value _ s ν _ => ?_
  intro next _ others waits
  have next : Under L s .nothing (value 2 ν).here.fact (value 3 ν).here.fact (value 4 ν).here.term
    (value 5 ν).here.term := next.here
  exact next trivial others waits

theorem lastWaits : (model L name).Right (clause% "LastWaits") := by
  refine right_of fun sorts value natural s ν _ => ?_
  intro next waits
  have next := premise_loosened next (always_same (s := ⟨s.context, false⟩) natural waits.1)
  have next : (value 2 ν).here.fact.Holds L s.context → Typed L s (value 4 ν).here.term (value 3 ν).here.term := next
  exact next waits.2

theorem lastNothing : (model L name).Right (clause% "LastNothing") := by
  refine right_of fun sorts value _ s ν _ => ?_
  intro _ checked _
  exact checked.here

theorem heldNothing : (model L name).Right (clause% "HeldNothing") := fun _ _ _ _ _ _ => trivial

theorem heldBoth : (model L name).Right (clause% "HeldBoth") := fun _ _ _ _ _ _ _ _ _ => trivial

/-! ## Rules -/

/-- An instance of a rule keeps types if the rule does so for these terms. -/
theorem keeps_moved (natural : (model L name).Natural value) {a : LF.Term} {m : Nat} {Δ : Ctx}
    (keeps : (value m (consValue ⟨{ term := a }, {}⟩ ν)).here.rule.Keeps L Δ .var) :
    (value m (fresh ν)).here.rule.Keeps L Δ (consAssignment a .var) := by
  rw [value_term natural] at keeps
  have keeps := (RuleForm.keeps_inst L _ _ _).mp keeps
  rwa [show (fun i => Dedukti.inst .var (consAssignment a .var i)) = consAssignment a .var from
    funext fun i => Dedukti.inst_self _] at keeps

theorem keepsVariable : (model L name).Right (clause% "KeepsVariable") := by
  refine right_of fun sorts value natural s ν _ => ?_
  intro next strict facts a
  have next := premise_at next ⟨{ term := a }, {}⟩ fun _ _ _ => trivial
  have next : Keeps L s (value 2 ν).here.fact (value 1 (consValue ⟨{ term := a }, {}⟩ ν)).here.rule := next
  exact keeps_moved natural (next strict facts)

theorem keepsAnnotated : (model L name).Right (clause% "KeepsAnnotated") := by
  refine right_of fun sorts value natural s ν _ => ?_
  intro next strict facts a
  have next := premise_at next ⟨{ term := a }, {}⟩ fun _ _ _ => trivial
  have next : Keeps L s (value 3 ν).here.fact (value 2 (consValue ⟨{ term := a }, {}⟩ ν)).here.rule := next
  exact keeps_moved natural (next strict facts)

theorem keepsGuarded : (model L name).Right (clause% "KeepsGuarded") := by
  refine right_of fun sorts value natural s ν _ => ?_
  intro next strict facts a same
  have next := premise_at next ⟨{ term := a }, {}⟩ fun _ _ _ => trivial
  have next : Keeps L s (.both (.gives 0 a (value 0 ν).here.term) (value 3 ν).here.fact)
    (value 2 (consValue ⟨{ term := a }, {}⟩ ν)).here.rule := next
  have same : Conv used a (Dedukti.inst .var (value 0 ν).here.term) := same
  rw [Dedukti.inst_self] at same
  exact keeps_moved natural (next strict ⟨same, facts⟩)

theorem keepsArrow : (model L name).Right (clause% "KeepsArrow") := by
  refine right_of fun sorts value _ s ν _ => ?_
  intro _ left right strict facts T entries typed
  have left : Pattern L s (value 4 ν) (value 5 ν) (value 6 ν) := left.here
  have right : Under L s (value 2 ν).here.fact (.both (value 6 ν).here.fact .nothing) .nothing (value 5 ν).here.term
    (value 7 ν).here.term := right.here
  have typed : L.Ty s.context (Dedukti.inst .var (value 4 ν).here.term) T := typed
  show ∃ B, L.Ty s.context (Dedukti.inst .var (value 4 ν).here.term) B ∧
    L.Ty s.context (Dedukti.inst .var (value 7 ν).here.term) B
  rw [Dedukti.inst_self] at typed
  rw [Dedukti.inst_self, Dedukti.inst_self]
  obtain ⟨known, more⟩ := left strict entries T typed
  exact ⟨_, known, right facts ⟨more, trivial⟩ trivial entries⟩

end Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.RuleValues
