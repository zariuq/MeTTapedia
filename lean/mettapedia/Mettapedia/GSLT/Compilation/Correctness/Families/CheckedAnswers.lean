module

public import Mettapedia.GSLT.Compilation.Correctness.Families.CheckedInterpretations
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.AnsweredRules

/-!
# Action of an admitted interpretation on answers

A question about a path may be answered by several local proofs.
The declarations determine which of these paths are themselves
premises of a rule.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ConstantExpansion (expand)
open DependentJudgments IndCompiler.Contextual

namespace FamilyReading.Receiving

open Program (Shows)

variable {A B : Program} {a : ActionOf A B} {h : Hop} {k : Nat}

/-! ### Every admitted map -/

namespace Installation

/-- Two readings of one installation display the same questions. -/
theorem same_displays (read : action h A B = some a.val) (yes : identityAt a h)
    (x y : A.Claim) (shown : Shows y x) : Shows (a.claim y) (a.claim x) := by
  obtain ⟨⟨⟨_,kept⟩,all⟩,same⟩ := (by
    simpa only [identityAt,Bool.and_eq_true] using yes :
      ((_ ∧ keepsSymbols a) ∧ ports a) ∧ Installation.same A B)
  have sym := unchanged read kept
  obtain ⟨f,ok,rfl⟩ : ∃ f, ∃ ok : agrees A f, B = reread A f ok :=
    ⟨_,_,replace A B same⟩
  have id : a.val = OpenAction.identity A.root.judgments :=
    OpenAction.ext _ (congrFun sym) fun i =>
      ports_eq i _ (of_decide_eq_true (List.all_eq_true.mp all i (List.mem_finRange i)))
  have claims (q : A.Claim) : (a.claim q).val = q.val :=
    (congrArg (fun b : MapOf A A => b.sequent q.val) id).trans (OpenAction.identity_sequent _)
  obtain ⟨fuel,test⟩ := shown
  obtain ⟨k,again⟩ := preservesDisplay A f ok test
  exact ⟨k,by rw [claims x,claims y]; exact again⟩

end Installation

theorem open_displays (read : action h A B = some a.val) (yes : openAt a h k)
    (x y : A.Claim) (shown : Shows y x) : Shows (a.claim y) (a.claim x) := by
  rcases Bool.or_eq_true_iff.mp yes with same | exact
  · exact Installation.same_displays read same x y shown
  · rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp exact).1 with literal | reduced
    · exact (strict_services read literal).display x y shown
    · exact PositionFrame.displays read reduced x y shown

/-- An admitted map acts on answers, if the paths that the source rules ask
for start, at the receiver, where paths compose. -/
theorem admitted_acts (read : action h A B = some a.val)
    (source : A.root.Formed) (formed : B.root.Formed) (paths : PathInputs a)
    (yes : admits a h k) : Acts a := by
  rcases Bool.or_eq_true_iff.mp yes with initial | extra
  case inr =>
    obtain ⟨both,roots⟩ := Bool.and_eq_true_iff.mp extra
    have checked := (Bool.and_eq_true_iff.mp both).1
    exact Interleaved.acts read roots formed (direct_services read source checked) paths
  simp only [Bool.and_eq_true,Bool.or_eq_true] at initial
  rcases initial with (strict | ⟨⟨⟨alone,_⟩,checks⟩,roots⟩) | ⟨checks,roots⟩
  · exact (maps_open read strict).acts (open_displays read strict) paths
  · have all : Interleaved.checked a h k := by
      obtain ⟨rows,written,every⟩ := written_rows roots
      unfold Interleaved.checked
      rw [written]
      exact List.all_eq_true.mpr fun i hi => by
        have result := List.all_eq_true.mp every i hi
        simp only [Bool.and_eq_true,Bool.or_eq_true] at result ⊢
        exact .inl (result.imp_right And.left)
    exact Interleaved.acts read all formed
      (Interleaved.of_services (strict_services read checks).toServices (independent_places alone))
      paths
  · have data := sequence_data read source checks
    rcases roots with path | ⟨quiet,free⟩
    · exact (acts_iff (Program.retypes_of_plain data.terms (scalar_heads data.scalar))).mpr
        (data.supports formed read path)
    · exact Interleaved.acts read free formed (Interleaved.of_isolated data formed quiet) paths

#print axioms admitted_acts

end FamilyReading.Receiving

end Mettapedia.GSLT.Compilation.Correctness
