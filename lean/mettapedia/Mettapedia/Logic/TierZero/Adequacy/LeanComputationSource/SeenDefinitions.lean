module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.NamesInDerivations
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.UnseenValues
public meta import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.WrittenValues
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr

/-!
# The value of a definition is seen

The proof of a theorem makes no difference to what Lean's logic derives after it (`UnseenValues.derives_iff`). For the
value of a definition this is false.

* `unfolds`: after `issued(c, Says T (Defined v))` the logic derives `Const (Declared c) ≡ v : T`.
* `keeps_claims`: no inference of the logic makes up a name. If the names that a judgment mentions stand in one of the
  fields that are listed in `claimed`, then they stand in a line.
* `definition_is_seen`: so the equation is not derived if the constant is defined by something else. The two schemes
  differ only in the value.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts Local unit empty)
open CodedDerivations
open FamilyFormation
open ParametricSource (objects)
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J name scheme issued issuedAt image)
open Files (Names Issued onPage)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

namespace UnseenValues

/-! ## A definition gives an equation -/

/-- `Unfold` as it is written. -/
abbrev unfoldRules : List (Scheme H ParametricDecode.Rule) :=
  part logicText.rules (evaluated% (["Unfold"].map names.idxOf))

/-- A constant is equal to the value that defines it. -/
def unfoldReading : Reading (withRules logicText unfoldRules) :=
  let E := scope (names := []) [("h", head), ("T", expr), ("v", expr)]
  let h : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 3))) .nil
  let A : T (unknowns E) [] expr := .op (.inr (.mk (1 : Fin 3))) .nil
  let v : T (unknowns E) [] expr := .op (.inr (.mk (2 : Fin 3))) .nil
  .mk [] E ([premise [] (headSays h (saying A (defined v)))], convert (const h) v A)

/-- **It is an inference of the logic.** -/
theorem unfold_read : readings (withRules logicText unfoldRules) = .ok [unfoldReading] := by kernel_reflexivity

section Uses
variable {V : Type} [DecidableEq V] {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}
  {C : GuardedPremises.Interpretation B} {D : Query Judged B → Prop} (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V)

theorem unfold_use
    (θ : OpenAssignment ((SortInstantiation.change Terms Judged σ).frame (unknowns unfoldReading.scope)).arity
      B.arity Ω) :
    let h : T B Ω head := kernel! θ (0 : Fin 3)
    let A : T B Ω expr := kernel! θ (1 : Fin 3)
    let v : T B Ω expr := kernel! θ (2 : Fin 3)
    ((∀ p ∈ unfoldReading.body.1, GuardedPremises.Requires C σ θ D p (unit B) (empty B) hs) →
      D ⟨Ω, hs, GuardedPremises.supply θ (unit B) (empty B) (SortInstantiation.atContext σ unfoldReading.body.2)⟩) ↔
        (D ⟨Ω, hs, headSays h (saying A (defined v))⟩ → D ⟨Ω, hs, convert (const h) v A⟩) := by
  intro h A v
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω, writtenHyps hs,
      saysAt (image σ) (written h) (sayingAt (image σ) (written A) (definedAt (image σ) (written v)))⟩) (by kernel_rfl)
      (by rw [sorts_none (image σ), writtenHyps_eq, written_eq, written_eq, written_eq])
  · exact .trans (b := convertAt (image σ) (constAt (image σ) (written h)) (written v) (written A)) (by kernel_rfl)
      (by rw [sorts_none (image σ), written_eq, written_eq, written_eq])
end Uses

section Unfolds
variable {V : Type} [DecidableEq V] {B : Frame (Constructor.signature Terms V)} {C : GuardedPremises.Interpretation B}
  {D : Query Judged B → Prop}

set_option smartUnfolding false in
/-- A set that keeps the inferences of the logic keeps `Unfold`. -/
theorem unfold_holds (holds : ∀ r ∈ found logicText, r.Holds B C D) :
    unfoldReading.Holds (d := withRules logicText unfoldRules) B C D := by
  have inside : ∀ p ∈ [evaluated% (names.idxOf "Unfold")], p < logicText.rules.length := by
    have passes : [evaluated% (names.idxOf "Unfold")].all (Nat.blt · logicText.rules.length) = true := by
      kernel_reflexivity
    exact fun p mem => Nat.blt_eq.mp (List.all_eq_true.mp passes p mem)
  have same : [unfoldReading] = (part (found logicText) _).map (·.within unfoldRules) :=
    Except.ok.inj (unfold_read.symm.trans (readings_part logic_coded.1 inside))
  have all : ∀ r ∈ [unfoldReading], r.Holds B C D := by
    rw [same]
    exact List.forall_mem_map.mpr fun r mem => holds r (mem_of_part mem)
  exact all _ List.mem_cons_self

set_option smartUnfolding false in
/-- **After a definition the constant is equal to its value**, whatever the value is. -/
theorem unfolds {A : ClosedJudgment Judged B → Prop} {c : T B [] name} {R v : T B [] expr}
    (line : A (issued c (saying R (defined v)))) :
    DerivesWith (reconstructed logicText) B C (EqualityLaw ⊔ Lines A)
      ⟨[], [], convert (const (declared c)) v R⟩ := by
  intro D closed further
  have holds := ((closed_iff_readings (readings_found logic_coded.1) B C D).mp closed).2
  have known : D ⟨[], [], issued c (saying R (defined v))⟩ :=
    line_holds ((Instances.holds_sup _ _ _).mp further).2 line
  have said := (start_use [] noSorts (two (kernel! c) (kernel! (saying R (defined v))))).mp
    (handled_holds holds _ List.mem_cons_self _ _ _ []) known
  exact (unfold_use [] noSorts (three (kernel! (declared c)) (kernel! R) (kernel! v))).mp
    (unfold_holds holds _ _ _ []) said
end Unfolds

/-! ## No inference makes up a name -/

/-- The judgments whose three fields mention only names of the lines. -/
def threeFields : List Nat := evaluated% (["eq", "vlookup"].map judgmentNames.idxOf)
/-- The judgments whose two fields mention only names of the lines. -/
def twoFields : List Nat := evaluated% (["lookup", "level", "issued", "says"].map judgmentNames.idxOf)
/-- The judgment `same`. A name in its second field is one of the first field. -/
def sameJudgment : Nat := evaluated% (judgmentNames.idxOf "same")
/-- The judgments that ask for an inductive type or for numerals. They are not derived if no line has such a scheme. -/
def neverDerived : List Nat :=
  evaluated% (["instance", "structure", "numerals", "computes", "takes"].map judgmentNames.idxOf)

/-- **What is claimed about the judgments of the logic.** The fields are counted from 0. -/
def claimed (i : Nat) : Claimed :=
  if threeFields.contains i then .implies [] [0, 1, 2]
  else if twoFields.contains i then .implies [] [0, 1]
  else if i == sameJudgment then .implies [0] [1]
  else if neverDerived.contains i then .never
  else .nothing

/-- The operations that make schemes for inductive types, for quotients and for texts. No line has one of them. -/
def otherSchemes : List Nat := evaluated% (["Inductive", "Quotient", "Texts"].map operationNames.idxOf)

/-- **Every inference of the logic keeps the claims.** -/
theorem keeps_claims : ((codes.take firstOwn).all fun c => c.keepsClaims claimed otherSchemes) = true := by
  kernel_reflexivity

theorem claims_no_equation (c : Judgments.Claim) :
    claimed (text.judgments.length + claimNumber c) = .nothing := by
  rw [firstClaim_eq]
  rcases c with (⟨_ | _⟩ | _ | _) <;> rfl

/-! ## The example -/

section
variable {U : Type} {F : Frame (Constructor.signature Terms U)} {Γ : List (Ty H U)}

section
variable (τ : Parameter [] → Ty H U)
def zeroAt : T F Γ level := .op (.inl ⟨.declared ⟨.inl (operation% "lean:zero"), τ⟩, rfl⟩) .nil
def sortAt (l : T F Γ level) : T F Γ expr :=
  .op (.inl ⟨.declared ⟨.inl (operation% "lean:sort"), τ⟩, rfl⟩) (.cons l .nil)
end

/-- `lean:sort(lean:zero)`: the type of propositions. -/
abbrev prop : T F Γ expr := sortAt noSorts (zeroAt noSorts)
end

/-- One of three constants as an expression. -/
abbrev one_of (n : Fin 3) : T (Names (Fin 3)) ([] : List (Ty H Empty)) expr := const (declared (constant n))

/-- The definition of the constant 0 by the constant `n`. -/
abbrev definedBy (n : Fin 3) : Files.Says (Fin 3) := saying prop (defined (one_of n))

/-- The equation between the constants 0 and 1. -/
abbrev equal : J (Names (Fin 3)) ([] : List (Ty H Empty)) := convert (one_of 0) (one_of 1) prop

theorem equal_shows_none : ShowsNone equal := convert_shows _ _ _

/-- The heads to be avoided: the three operations, and the constant 1. -/
abbrev avoided : HeadCode → Bool := among otherSchemes fun n => n == 1

set_option smartUnfolding false in
/-- The closed judgment `j` in numbers, on the page of the kernel. -/
abbrev inNumbersOf (j : J (Names (Fin 3)) ([] : List (Ty H Empty))) : Tree :=
  codeJudgment (provedNumbers formers text.constructors text.judgments) noParameters (Places.fin 3)
    (plain ((logic.declared.withTests (claims K)).judgment (inKernel logic j)))

theorem line_satisfies : satisfies claimed avoided (inNumbersOf (issued (constant 0) (definedBy 2))) = true := by
  kernel_reflexivity

theorem equal_does_not : satisfies claimed avoided (inNumbersOf equal) = false := by kernel_reflexivity

set_option smartUnfolding false in
/-- **The value of a definition is seen.** Two schemes differ only in the value: one defines the constant 0 by the
constant 1 and the other by the constant 2. After the first Lean's logic derives that 0 and 1 are equal, and after the
second it does not. This judgment shows no scheme. So `derives_iff` is false for schemes with different definitions. -/
theorem definition_is_seen (C : GuardedPremises.Interpretation (Names (Fin 3))) :
    ShowsNone equal ∧
      DerivesWith (reconstructed logicText) (Names (Fin 3)) C (EqualityLaw ⊔ Lines (Issued [(0, definedBy 1)]))
        ⟨[], [], equal⟩ ∧
      ¬DerivesWith (reconstructed logicText) (Names (Fin 3)) C (EqualityLaw ⊔ Lines (Issued [(0, definedBy 2)]))
        ⟨[], [], equal⟩ := by
  refine ⟨equal_shows_none, unfolds ⟨_, List.mem_cons_self, rfl⟩, fun derived => ?_⟩
  have passes : ∀ r ∈ found logicText, (codeLogic formers logic r).keepsClaims claimed otherSchemes = true :=
    fun r mem => List.all_eq_true.mp keeps_claims _ (logic_coded.2 ▸ List.mem_map_of_mem mem)
  have right := respected_of_derived (X := noParameters) fits_logic (readings_found logic_coded.1) claims_no_equation
    passes (fun n => n == 1) (Places.fin 3) C (fun j line => ?_) derived
  · exact Bool.false_ne_true (equal_does_not.symm.trans (right fun _ none => (List.not_mem_nil none).elim))
  · obtain ⟨e, mem, rfl⟩ := line
    obtain rfl := List.mem_singleton.mp mem
    exact line_satisfies

end UnseenValues

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
