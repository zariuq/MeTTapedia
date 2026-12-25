module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.RuleInferences
public meta import Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.Claims
import all Init.Data.Repr

/-!
# The logic and the definitions about terms of the calculus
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

/-! ## The definitions -/

variable (L name) in
/-- **The definition says what is said of its judgment**, in both directions. -/
def Defines (c : InferenceCode) : Prop :=
  (c.statesAll = true ∧ (model L name).Right c) ∧ (model L name).Explained c

theorem defines_of {c : InferenceCode} (states : c.statesAll = true)
    (right : ∀ (sorts : List SortCode) (value : Nat → (Nat → Value) → Value), (model L name).Natural value →
      ∀ (s : Stage) (ν : Nat → Value), Implies (c.premises.map ((model L name).PremiseSays sorts value s ν))
        ((model L name).SaysOf sorts value 0 s ν c.conclusion))
    (explained : ∀ (sorts : List SortCode) (value : Nat → (Nat → Value) → Value), (model L name).Natural value →
      ∀ (s : Stage), ∀ p ∈ c.premises, ∀ ν : Nat → Value,
        (model L name).AlwaysOf sorts value 0 s (fun i => ν (i + p.binders.length)) c.conclusion →
          Implies (p.hypotheses.map ((model L name).AlwaysOf sorts value p.binders.length s ν))
            ((model L name).SaysOf sorts value p.binders.length s ν p.judgment)) : Defines L name c :=
  ⟨⟨states, fun sorts value natural s ν _ => right sorts value natural s ν⟩, explained⟩

/-- A definition by a judgment that says the same. -/
theorem defines_of_iff {c : InferenceCode} {j : SchemeTree} (states : c.statesAll = true)
    (premise : c.premises = [⟨[], [], j⟩])
    (same : ∀ (sorts : List SortCode) (value : Nat → (Nat → Value) → Value), (model L name).Natural value →
      ∀ (s : Stage) (ν : Nat → Value),
        (model L name).SaysOf sorts value 0 s ν j ↔ (model L name).SaysOf sorts value 0 s ν c.conclusion) :
    Defines L name c := by
  refine defines_of states (fun sorts value natural s ν => ?_) fun sorts value natural s p mem ν concluded => ?_
  · rw [premise]
    exact fun known => (same sorts value natural s ν).mp known.here
  · rw [premise] at mem
    obtain rfl := List.mem_singleton.mp mem
    exact (same sorts value natural s ν).mpr concluded.now

/-- A premise with several variables, for values of them. -/
theorem premise_values {hs : List SchemeTree} {j : SchemeTree} {bs : List SortCode}
    (fit : ∀ (i : Nat) (q : SortCode), (SortCode.substAll sorts bs)[i]? = some q → q ≠ universeCode)
    (premise : (model L name).PremiseSays sorts value s ν ⟨bs, hs, j⟩) (ν' : Nat → Value)
    (same : ∀ i, ν' (i + bs.length) = ν i) :
    Implies (hs.map ((model L name).AlwaysOf sorts value bs.length s ν'))
      ((model L name).SaysOf sorts value bs.length s ν' j) :=
  premise s .var ν' ⟨[], rfl, rfl, id⟩ (fun i q there same => absurd same (fit i q there))
    fun i => (same i).trans (ν i).move_self.symm

/-- The definition of the page with this name, in numbers. -/
local macro "definition% " name:str : term =>
  `((evaluated% (definitions[definitionNames.idxOf $name]'(by decide +kernel))))

theorem givesBelow : Defines L name (definition% "GivesBelow") := by
  refine defines_of rfl (fun sorts value natural s ν premise => ?_) fun sorts value natural s p mem ν concluded => ?_
  · have premise : ConvApplied (s.theory told used) (value 0 fun i => (ν i).move Dedukti.raised).here.depth
        (.app (value 1 fun i => (ν i).move Dedukti.raised).here.term (.var 0))
        (.app (value 2 fun i => (ν i).move Dedukti.raised).here.term (.var 0)) :=
      premise_fresh premise (.srt .type)
    rw [value_raised natural, value_raised natural, ← move_value natural _ 0 ν] at premise
    exact premise
  · obtain rfl := List.mem_singleton.mp mem
    have concluded : ConvApplied (s.theory told used) ((value 0 fun i => ν (i + 1)).here.depth + 1)
      (value 1 fun i => ν (i + 1)).here.term (value 2 fun i => ν (i + 1)).here.term := concluded.now
    have there := ConvApplied.instantiate (k := (value 0 fun i => ν (i + 1)).here.depth) (closed L s)
      (consAssignment (ν 0).here.term .var) concluded
    have applied (t : LF.Term) : Dedukti.inst (consAssignment (ν 0).here.term .var) (.app (lift 1 0 t) (.var 0)) =
        .app t (ν 0).here.term :=
      congrArg₂ LF.Term.app ((Dedukti.inst_cons_lift _ _ t).trans (Dedukti.inst_self t)) (Dedukti.inst_var _ 0)
    rw [applied, applied] at there
    exact there

/-- The body of a function is convertible with a term that does not mention the variable. -/
theorem defines_without {c : InferenceCode} {j : SchemeTree} (states : c.statesAll = true)
    (premise : c.premises = [⟨[.former 0 []], [], j⟩])
    (asked : ∀ (sorts : List SortCode) (value : Nat → (Nat → Value) → Value) (s : Stage) (ν : Nat → Value),
      (model L name).SaysOf sorts value 1 s ν j ↔
        Same L s (value 0 (consValue (ν 0) fun i => ν (i + 1))).here.term (value 1 fun i => ν (i + 1)).here.term)
    (concludes : ∀ (sorts : List SortCode) (value : Nat → (Nat → Value) → Value) (s : Stage) (ν : Nat → Value),
      (model L name).SaysOf sorts value 0 s ν c.conclusion ↔
        Without L s ⟨{}, (value 0 (fresh ν)).here⟩ (value 1 ν)) : Defines L name c := by
  refine defines_of states (fun sorts value natural s ν => ?_) fun sorts value natural s p mem ν concluded => ?_
  · rw [premise]
    refine fun known => (concludes sorts value s ν).mpr fun a => ?_
    have known := (asked sorts value s _).mp (premise_at known ⟨{ term := a }, {}⟩)
    change Same L s (value 0 (consValue ⟨{ term := a }, {}⟩ ν)).here.term (value 1 ν).here.term at known
    rw [value_term natural] at known
    exact known
  · rw [premise] at mem
    obtain rfl := List.mem_singleton.mp mem
    refine (asked sorts value s ν).mpr (.trans _ _ _ (.symm _ _ (value_at natural s (ν 0) 0)) ?_)
    rw [Dedukti.subst0_eq_inst]
    exact (concludes sorts value s fun i => ν (i + 1)).mp concluded.now (ν 0).here.term

theorem defAc : Defines L name (definition% "DefAc") := by
  refine defines_of rfl (fun sorts value natural s ν swap assoc => And.intro (fun a b => ?_) fun a b d => ?_)
    fun sorts value natural s p mem ν concluded => ?_
  · exact premise_values (exprs_fit 2) swap (consValue ⟨{ term := b }, {}⟩ (consValue ⟨{ term := a }, {}⟩ ν))
      fun _ => rfl
  · exact premise_values (exprs_fit 3) assoc (consValue ⟨{ term := d }, {}⟩ (consValue ⟨{ term := b }, {}⟩
      (consValue ⟨{ term := a }, {}⟩ ν))) fun _ => rfl
  · rcases List.mem_cons.mp mem with rfl | mem
    · have concluded : IsSum L s (value 0 fun i => ν (i + 2)).here.term := concluded.now
      exact concluded.1 (ν 1).here.term (ν 0).here.term
    · obtain rfl := List.mem_singleton.mp mem
      have concluded : IsSum L s (value 0 fun i => ν (i + 3)).here.term := concluded.now
      exact concluded.2 (ν 2).here.term (ν 1).here.term (ν 0).here.term

theorem defUnit : Defines L name (definition% "DefUnit") := by
  refine defines_of rfl (fun sorts value natural s ν premise a => ?_) fun sorts value natural s p mem ν concluded => ?_
  · exact premise_at premise ⟨{ term := a }, {}⟩
  · obtain rfl := List.mem_singleton.mp mem
    have concluded : ∀ a, Same L s (.app (.app (value 0 fun i => ν (i + 1)).here.term a)
      (value 1 fun i => ν (i + 1)).here.term) a := concluded.now
    exact concluded (ν 0).here.term

theorem defFits : Defines L name (definition% "DefFits") := by
  refine defines_of_iff rfl rfl fun sorts value natural s ν => ?_
  have same : Same L s
      (.app (.app (value 0 ν).here.term (value 5 ν).here.term)
        (subst0 (value 5 ν).here.term (value 4 (fresh ν)).here.term))
      (.app (.app (value 0 ν).here.term (value 5 ν).here.term) (value 4 (consValue (value 5 ν) ν)).here.term) :=
    Conv.app (.refl _) (value_at natural s (value 5 ν) 4)
  exact ⟨fun known => .trans _ _ _ known (.symm _ _ same), fun known => .trans _ _ _ known same⟩

/-- **All definitions of the page say what is said of their judgments.** -/
theorem definitions_right : definitions.Forall (Defines L name) := by
  have simple {c : InferenceCode} {j : SchemeTree} := defines_of_iff (L := L) (name := name) (c := c) (j := j)
  refine ⟨simple rfl rfl fun _ _ _ _ _ => Iff.rfl, simple rfl rfl fun _ _ _ _ _ => Iff.rfl,
    simple rfl rfl fun _ _ _ _ _ => Iff.rfl, simple rfl rfl fun _ _ _ _ _ => Iff.rfl, givesBelow,
    simple rfl rfl fun _ _ _ _ _ => Iff.rfl, simple rfl rfl fun _ _ _ _ _ => Iff.rfl,
    simple rfl rfl fun _ _ _ _ _ => Iff.rfl,
    defines_without rfl rfl (fun _ _ _ _ => Iff.rfl) fun _ _ _ _ => Iff.rfl,
    defines_without rfl rfl (fun _ _ _ _ => Iff.rfl) fun _ _ _ _ => Iff.rfl, defAc, defUnit,
    simple rfl rfl fun _ _ _ _ _ => Iff.rfl, simple rfl rfl fun _ _ _ _ _ => Iff.rfl,
    simple rfl rfl fun _ _ _ _ _ => Iff.rfl, simple rfl rfl fun _ _ _ _ _ => Iff.rfl,
    simple rfl rfl fun _ _ _ _ _ => Iff.rfl, simple rfl rfl fun _ _ _ _ _ => Iff.rfl,
    simple rfl rfl fun _ _ _ _ _ => Iff.rfl, simple rfl rfl fun _ _ _ _ _ => Iff.rfl, defFits,
    simple rfl rfl fun _ _ _ _ _ => Iff.rfl, simple rfl rfl fun _ _ _ _ _ => Iff.rfl,
    simple rfl rfl fun _ _ _ _ _ => Iff.rfl, simple rfl rfl fun _ _ _ _ _ => Iff.rfl,
    simple rfl rfl fun _ _ _ _ _ => Iff.rfl⟩

/-! ## The logic -/

/-- The inferences of the logic on the page, in numbers. -/
def logicCodes : List InferenceCode := evaluated% ((found DeduktiLogicSource.signature).map (codeLogic formers logic))

theorem logicCodes_eq : (found DeduktiLogicSource.signature).map (codeLogic formers logic) = logicCodes := by
  kernel_reflexivity

/-- **All inferences of the logic are right.** -/
theorem logic_right : logicCodes.Forall fun c => c.statesAll = true ∧ (model L name).Right c := by
  refine ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩
  · refine right_of fun sorts value natural s ν _ => ?_
    exact Relation.EqvGen.trans _ _ _ (Conv.beta _ _ _) (value_at natural s (value 2 ν) 1)
  · exact fun _ _ _ s _ _ _ => L.type s.context
  · refine right_of fun sorts value natural s ν fits => ?_
    intro domain codomain entries
    obtain ⟨u, sort⟩ := fits 2 universeCode rfl rfl
    have domain : Typed L s (value 0 ν).here.term (.srt .type) := domain.here
    have codomain : Typed L ⟨(value 0 ν).here.term :: s.context, s.strict⟩ (value 1 (fresh ν)).here.term
      (value 2 fun i => (ν i).move Dedukti.raised).here.term := premise_fresh codomain _ (always_new natural)
    rw [value_raised natural, sort] at codomain
    change L.Ty s.context (.pi (value 0 ν).here.term (value 1 (fresh ν)).here.term) (value 2 ν).here.term
    rw [sort]
    exact L.pi entries (domain entries) (codomain (.cons entries (domain entries)))
  · refine right_of fun sorts value natural s ν fits => ?_
    intro domain codomain body entries
    obtain ⟨u, sort⟩ := fits 3 universeCode rfl rfl
    have domain : Typed L s (value 0 ν).here.term (.srt .type) := domain.here
    have codomain : Typed L ⟨(value 0 ν).here.term :: s.context, s.strict⟩ (value 2 (fresh ν)).here.term
      (value 3 fun i => (ν i).move Dedukti.raised).here.term := premise_fresh codomain _ (always_new natural)
    have body : Typed L ⟨(value 0 ν).here.term :: s.context, s.strict⟩ (value 1 (fresh ν)).here.term
      (value 2 (fresh ν)).here.term := premise_fresh body _ (always_new natural)
    rw [value_raised natural, sort] at codomain
    exact L.lam entries (domain entries) (body (.cons entries (domain entries)))
      (codomain (.cons entries (domain entries)))
  · refine right_of fun sorts value natural s ν _ => ?_
    intro function argument entries
    have function : Typed L s (value 0 ν).here.term
      (.pi (value 2 ν).here.term (value 3 (fresh ν)).here.term) := function.here
    have argument : Typed L s (value 1 ν).here.term (value 2 ν).here.term := argument.here
    exact L.convert (L.app entries (function entries) (argument entries))
      (value_at natural ⟨s.context, true⟩ (value 1 ν) 3)
  · refine right_of fun sorts value natural s ν fits => ?_
    intro typed formed same entries
    obtain ⟨u, sort⟩ := fits 3 universeCode rfl rfl
    have typed : Typed L s (value 0 ν).here.term (value 1 ν).here.term := typed.here
    have formed : Typed L s (value 2 ν).here.term (value 3 ν).here.term := formed.here
    have same : Same L s (value 1 ν).here.term (value 2 ν).here.term := same.here
    rw [sort] at formed
    exact L.conv entries (typed entries) (conv_used same) (formed entries)

end Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.RuleValues
