module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SeenDefinitions
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SeenDefinitions
import all Init.Data.Repr

/-!
# An inference of Lean's kernel that needs its premises

In Lean's kernel the judgment `agree(A, B)` means that the types `A` and `B` have the same elements, and that the same
of them are equal. The inference that says this has two premises (`agree_eq`): what is equal in `A` is equal in `B`, and
what is equal in `B` is equal in `A`. Suppose the kernel had the same inference without premises, so that it answered
`agree(A, B)` for all types. All inferences of the kernel are valid in the worlds of the logic (`rules_valid`), and this
one is not (`careless_fails`). So there is no proof of it.

It fails after the declaration of one constant `c : Prop`. Then `c` is an element of `Prop`. If `agree(d, Prop)` held
for a name `d` that no line declares, then `c` would also be an element of `d`, and the logic would derive this from the
one declaration. But no inference of the logic makes up a name (`UnseenValues.keeps_claims`).
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false

namespace Mettapedia.Validation.Lean.KernelPage

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme (fill schemeArity)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table supplied stated
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
open CodedDerivations
open CodedWorlds (stands_plain)
open FamilyFormation
open ParametricSource (objects)
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms J issued)
open Files (Names Issued)
open UnseenValues
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

/-! ## The inference -/

/-- The numbers of three judgments. -/
def agree : Nat := evaluated% (judgmentNames.idxOf "agree")
def eq : Nat := evaluated% (judgmentNames.idxOf "eq")

/-- The inference that says what `agree` means. -/
def agreeMeans : InferenceCode := evaluated% (codeOf "DefAgree")

/-- For all `x` and `y`: if `x ≡ y` in the type that is the unknown `a`, then in the one that is `b`. -/
def fromTo (a b : Nat) : PremiseCode := ⟨agreeMeans.unknowns.map (·.2),
  [.node (.inl (.judgment eq [])) (.cons 0 (.idx 1) (.cons 0 (.idx 0) (.cons 0 (unknownAt a) .nil)))],
  .node (.inl (.judgment eq [])) (.cons 0 (.idx 1) (.cons 0 (.idx 0) (.cons 0 (unknownAt b) .nil)))⟩

/-- **Its premises** lead from the first type to the second and back. -/
theorem agree_eq : agreeMeans = ⟨0, agreeMeans.unknowns, [fromTo 0 1, fromTo 1 0],
    .node (.inl (.judgment agree [])) (.cons 0 (unknownAt 0) (.cons 0 (unknownAt 1) .nil))⟩ := by kernel_reflexivity

/-- **The same inference without its premises.** -/
def careless : InferenceCode := { agreeMeans with premises := [] }

/-! ## One declaration -/

/-- The constant 0 is an element of `Prop`. The constants 1 and 2 are not declared. -/
abbrev before : List (Fin 3 × Files.Says (Fin 3)) := [(0, saying prop assumed)]

abbrev names : Places (Fin 3) := Places.fin 3

theorem lines : DeclaresOnce (B := movedFrame logic.withSplices (Names (Fin 3))) names
    (recordedLines logic (Issued before)) :=
  Files.declaresOnce names (List.nodup_singleton _)

/-- The world of the logic in which nothing is given but the declaration. -/
noncomputable abbrev here : (leanWorlds names (recordedLines logic (Issued before))).World := LogicWorld.nothingGiven

/-- The judgment `e ≡ e : A`, where `e` is the declared constant. -/
abbrev elementOf (A : T (Names (Fin 3)) ([] : List (Ty H Empty)) expr) : J (Names (Fin 3)) ([] : List (Ty H Empty)) :=
  convert (one_of 0) (one_of 0) A

/-! ### In numbers -/

/-- A constant, `Prop`, and what the line says. -/
def constantNumber (n : Fin 3) : Tree := partAt [0] (inNumbersOf (convert (one_of n) (one_of n) prop))
def propNumber : Tree := partAt [2] (inNumbersOf (elementOf prop))
def schemeNumber : Tree := partAt [1] (inNumbersOf (issued (constant 0) (saying prop assumed)))

/-- The values `ts` of the unknowns. -/
def giving (ts : List Tree) (n : Nat) : Tree := ts[n]?.getD (.idx 0)

/-- The terms of the page over the three names, in numbers. -/
abbrev inThree := coding (A := movedFrame logic.withSplices (Names (Fin 3))) inNumbers noParameters names

/-- One of the three names, as an operation of these terms. -/
abbrev nameHead (i : Fin 3) : Mettapedia.OSLF.Binding.CommonABT.Head (ParametricSource.ParameterTerms
    (CollectionSplices.extend (Schemes.ofList text.constructors)) (movedFrame logic.withSplices (Names (Fin 3)))) :=
  ⟨_, .inr (.mk i)⟩

/-- The fields and the results of the operations and of the three names. -/
def sorts : HeadCode → Option (List Arity × SortCode)
  | .unknown i => if small : i < 3 then some (inThree.declared (nameHead ⟨i, small⟩)) else none
  | h => arityIn table judgmentArities h

theorem sorts_right (h : HeadCode) (x : List Arity × SortCode) (found : sorts h = some x) :
    (leanWorlds names (recordedLines logic (Issued before))).arity h = some x := by
  have ofPage (known : arityIn table judgmentArities h = some x) :
      (leanWorlds names (recordedLines logic (Issued before))).arity h = some x :=
    arities_right (B := movedFrame logic.withSplices (Names (Fin 3))) names h x known
  match h with
  | .unknown i =>
      by_cases small : i < 3
      · obtain rfl := Option.some.inj ((dite_eq_left small).symm.trans found)
        exact treeArity_operation (B := movedFrame logic.withSplices (Names (Fin 3))) inNumbers noParameters names
          (inThree.fieldsOf_head (nameHead ⟨i, small⟩))
      · exact nomatch (dite_eq_right small).symm.trans found
  | .judgment _ _ | .operation _ _ | .splice _ _ _ | .lambda _ _ | .multiLambda _ _ _ | .substitute _ _
  | .collection _ _ _ | .test _ _ => exact ofPage found

/-- Whether the terms `ts` have the sorts of the unknowns and no variables. -/
def conforms (us : List Arity) (ts : List Tree) : Bool :=
  (List.range us.length).all fun n => (us[n]?).all fun a => (giving ts n).sorted sorts a.1 a.2

theorem values_of {us : List Arity} {ts : List Tree} (passes : conforms us ts = true) :
    (leanWorlds names (recordedLines logic (Issued before))).Values us here (giving ts) := by
  intro n a found
  have fits := List.all_eq_true.mp passes n (List.mem_range.mpr (List.getElem?_eq_some_iff.mp found).1)
  rw [found] at fits
  exact (congrArg (fun Γ => (giving ts n).sorted _ Γ a.2) (List.append_nil a.1)).trans
    (SignatureIndexedABT.Term.sorted_mono sorts_right fits)

theorem terms_of {ts : List Tree} {qs : List SortCode} (count : ts.length = qs.length)
    (passes : conforms (qs.map fun q => ([], q)) ts = true) :
    TermsOf (leanWorlds names (recordedLines logic (Issued before))).arity
      ((leanWorlds names (recordedLines logic (Issued before))).context here) ts qs := by
  refine ⟨count, fun i q found => ⟨giving ts i, ?_, ?_⟩⟩
  · rw [giving, List.getElem?_eq_getElem (count ▸ (List.getElem?_eq_some_iff.mp found).1)]
    rfl
  · have fits := List.all_eq_true.mp passes i (List.mem_range.mpr (by
      rw [List.length_map]
      exact (List.getElem?_eq_some_iff.mp found).1))
    rw [List.getElem?_map, found] at fits
    exact SignatureIndexedABT.Term.sorted_mono sorts_right fits

/-! ### What holds after the declaration -/

/-- **An inference of the logic leads from what holds to what holds.** Its premises have no variables. -/
theorem conclude {c : InferenceCode} {ts asked : List Tree} {t : Tree} (ofLogic : ground.any (·.same c) = true)
    (values : conforms c.unknowns ts = true)
    (plainly : c.premises.all (fun p => p.binders.isEmpty && (p.hypotheses.isEmpty &&
      p.judgment.sorted (schemeArity (arityIn table judgmentArities) c.unknowns) [] stated)) = true)
    (asks : c.premises.map (fun p => fill id (giving ts) 0 p.judgment) = asked)
    (gives : fill id (giving ts) 0 c.conclusion = t) (holds : ∀ u ∈ asked, Meaning lines here u) :
    Meaning lines here t := by
  obtain ⟨c', mem, same⟩ := List.any_eq_true.mp ofLogic
  obtain rfl := (InferenceCode.same_iff _ _).mp same
  rw [← gives]
  refine (ground_holds names lines.admits).valid_logic reasoning_right.apart mem (reasoning_right.consists _ mem) here
    (giving ts) (values_of values) fun p there => ?_
  have passes := List.all_eq_true.mp plainly p there
  have holds := holds _ (asks ▸ List.mem_map_of_mem there)
  obtain ⟨Γ, hs, j⟩ := p
  rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff] at passes
  obtain rfl := List.isEmpty_iff.mp passes.1
  obtain rfl := List.isEmpty_iff.mp passes.2.1
  exact (stands_plain (meaning_kept lines) passes.2.2).mpr holds

set_option smartUnfolding false in
/-- The declaration. -/
theorem declaration : Meaning lines here (inNumbersOf (issued (constant 0) (saying prop assumed))) :=
  have line : recordedLines logic (Issued before)
      (plain (onKernel logic (issued (constant 0) (saying prop assumed)))) :=
    ⟨_, ⟨(0, saying prop assumed), List.mem_cons_self, rfl⟩, rfl⟩
  Layers.holds_of_already (holds_of_line line rfl here)

/-- **The constant `c` is an element of `Prop`.** -/
theorem element_holds : Meaning lines here (inNumbersOf (elementOf prop)) := by
  have alone {u v : Tree} (holds : Meaning lines here u) : ∀ w ∈ [u], Meaning lines here w :=
    fun _ mem => List.mem_singleton.mp mem ▸ holds
  have typed := conclude (c := codeOf "Start") (ts := [partAt [0] (partAt [0] (constantNumber 0)), schemeNumber])
    (by kernel_reflexivity) (by kernel_reflexivity) (by kernel_reflexivity) (by kernel_reflexivity) rfl
    (alone (v := .idx 0) declaration)
  have same := conclude (c := codeOf "SameStart") (ts := [partAt [0] (partAt [0] (constantNumber 0)), schemeNumber])
    (by kernel_reflexivity) (by kernel_reflexivity) (by kernel_reflexivity) (by kernel_reflexivity) rfl
    (alone (v := .idx 0) declaration)
  exact conclude (c := codeOf "Constant")
    (ts := [partAt [0] (constantNumber 0), partAt [0] (constantNumber 0), propNumber, partAt [1] schemeNumber])
    (by kernel_reflexivity) (by kernel_reflexivity) (by kernel_reflexivity) (by kernel_reflexivity)
    (by kernel_reflexivity) (List.forall_mem_cons.mpr ⟨typed, List.forall_mem_cons.mpr
      ⟨same, fun _ none => (List.not_mem_nil none).elim⟩⟩)

/-! ### What does not hold -/

theorem line_satisfies :
    satisfies claimed avoided (inNumbersOf (issued (constant 0) (saying prop assumed))) = true := by
  kernel_reflexivity

theorem element_does_not : satisfies claimed avoided (inNumbersOf (elementOf (one_of 1))) = false := by
  kernel_reflexivity

set_option smartUnfolding false in
/-- **The logic does not derive that `c` is an element of `d`.** No line mentions `d`. -/
theorem not_derived (C : GuardedPremises.Interpretation (Names (Fin 3))) :
    ¬ DerivesWith (reconstructed logicText) (Names (Fin 3)) C (EqualityLaw ⊔ Lines (Issued before))
      ⟨[], [], elementOf (one_of 1)⟩ := by
  intro derived
  have passes : ∀ r ∈ found logicText, (codeLogic formers logic r).keepsClaims claimed otherSchemes = true :=
    fun r mem => List.all_eq_true.mp keeps_claims _ (logic_coded.2 ▸ List.mem_map_of_mem mem)
  have right := respected_of_derived (X := noParameters) fits_logic (readings_found logic_coded.1) claims_no_equation
    passes (fun n => n == 1) names C (fun j line => ?_) derived
  · exact Bool.false_ne_true (element_does_not.symm.trans (right fun _ none => (List.not_mem_nil none).elim))
  · obtain ⟨e, mem, rfl⟩ := line
    obtain rfl := List.mem_singleton.mp mem
    exact line_satisfies

set_option smartUnfolding false in
/-- So it does not hold in the world of the logic. -/
theorem element_fails : ¬ Meaning lines here (inNumbersOf (elementOf (one_of 1))) := by
  intro holds
  obtain ⟨C⟩ := exists_interpretation (Names (Fin 3))
  refine not_derived C (derived_of_recorded formers fits_logic (Files.wayBack Empty) Files.newToOpen C
    (A₀ := Issued before) (q := ⟨[], [], elementOf (one_of 1)⟩) ?_)
  exact derived_of_holds rfl ((Layers.holds_already (i := eq) rfl (by kernel_reflexivity)).mp holds)

/-! ## The inference without its premises -/

/-- No other inference says what `agree` means. -/
theorem only_agree : (meanings.all fun c => !(judgmentOf c.conclusion == some agree) || c.same agreeMeans) = true := by
  kernel_reflexivity

/-- The values of the two unknowns of `agree(A, B)` where `A` is `d` and `B` is `Prop`. -/
def undeclaredAndProp : List Tree := [constantNumber 1, propNumber]

/-- The second premise in this case: its hypothesis and its judgment at the constant `c`. -/
theorem premise_here :
    schemeAt (giving undeclaredAndProp) [constantNumber 0, constantNumber 0]
      (.node (.inl (.judgment eq [])) (.cons 0 (.idx 1) (.cons 0 (.idx 0) (.cons 0 (unknownAt 1) .nil)))) =
        inNumbersOf (elementOf prop) ∧
    schemeAt (giving undeclaredAndProp) [constantNumber 0, constantNumber 0]
      (.node (.inl (.judgment eq [])) (.cons 0 (.idx 1) (.cons 0 (.idx 0) (.cons 0 (unknownAt 0) .nil)))) =
        inNumbersOf (elementOf (one_of 1)) := by
  constructor <;> kernel_reflexivity

/-- **Without its premises the inference is not valid.** It would make every element of `Prop` an element of `d`. -/
theorem careless_fails : ¬ CodedWorlds.Valid (Meaning lines) careless := by
  intro valid
  have holds := valid here (giving undeclaredAndProp) (values_of (by kernel_reflexivity))
    fun _ none => (List.not_mem_nil none).elim
  obtain ⟨c, mem, concludes, ρ, _, same, stands⟩ :=
    (ground_holds names lines.admits).only_by_inference reasoning_right.fits reasoning_right.apart (w := here)
      (fun state => nomatch state) (i := agree) rfl
      (by decide +kernel : rankAt agree ≠ 0) holds
  have is := List.all_eq_true.mp only_agree c mem
  rw [concludes, beq_self_eq_true, Bool.not_true, Bool.false_or] at is
  obtain rfl := (InferenceCode.same_iff _ _).mp is
  have value (n : Nat) : fill id ρ 0 (unknownAt n) = ρ n :=
    (SignatureIndexedABT.Scheme.fill_unknown id ρ 0 n).trans (SignatureIndexedABT.Scheme.lift_nothing _)
  have first : ρ 0 = constantNumber 1 := (value 0).symm.trans (congrArg (partAt [0]) same)
  have second : ρ 1 = propNumber := (value 1).symm.trans (congrArg (partAt [1]) same)
  have both : ∀ n < 2, ρ n = giving undeclaredAndProp n
    | 0, _ => first
    | 1, _ => second
  have reads (t : SchemeTree) (passes : t.sorted (schemeArity (arityIn table judgmentArities) agreeMeans.unknowns)
      (agreeMeans.unknowns.map (·.2)) stated = true) :
      schemeAt ρ [constantNumber 0, constantNumber 0] t =
        schemeAt (giving undeclaredAndProp) [constantNumber 0, constantNumber 0] t :=
    schemeAt_congr (by kernel_reflexivity)
      (fun n small => both n (small.trans_eq (by kernel_reflexivity : agreeMeans.unknowns.length = 2))) passes
  rw [agree_eq] at stands
  have used := (stands _ (List.mem_cons_of_mem _ List.mem_cons_self)).use
    (terms := [constantNumber 0, constantNumber 0]) (terms_of (by kernel_reflexivity) (by kernel_reflexivity))
  refine element_fails (cast (congrArg (Meaning lines here) ((reads _ (by kernel_reflexivity)).trans premise_here.2))
    (used fun h mem => ?_))
  obtain rfl := List.mem_singleton.mp mem
  exact cast (congrArg (Meaning lines here) ((reads _ (by kernel_reflexivity)).trans premise_here.1).symm) element_holds

end Mettapedia.Validation.Lean.KernelPage
