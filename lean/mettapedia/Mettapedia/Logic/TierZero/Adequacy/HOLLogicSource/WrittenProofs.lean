module

public import Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource.Developments
public import Mettapedia.Logic.TierZero.Adequacy.SystemPrograms
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.WrittenProofs
public meta import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.WrittenProofs
import all Init.Data.Repr

/-!
# HOL Light proves `T`

A proof of `⊢ T` for the checker that is computed from HOL Light's page, written with the names of the page. HOL Light
defines `T` as `(λp. p) = (λp. p)`. This equation holds by reflexivity, and the definition, read from right to left,
turns it into `T`.

HOL Light has no inference for symmetry. It is a derived inference, and here it is a function from proofs to proofs
(`symmetric`), as in HOL Light itself.

The page asks for no equation `l == r`, because equality is a judgment there. So nothing is left when the program has
gone through the proof. It approves the proof for `T` (`truth_approved`) and refuses it for `F` (`truth_refused`), and
by `proves_iff_approved` HOL Light proves `T` (`truth_proved`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource.WrittenProofs

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.Languages.OpenTheory
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open ParametricSource (objects)
open JudgmentsWithProofs
open scoped WrittenNotation

/-! ## The proofs -/

/-- The sorts of the checker: those of the page, and `Proof`. -/
abbrev S := Ty (withSort standard.H "Proof") AtomicTy

/-- The formulas, the predicates of formulas, and the relations between formulas. -/
abbrev formula : S := (bool : Srt standard).weaken (extends_withSort no_proofs)
abbrev predicate : S := (fn bool bool : Srt standard).weaken (extends_withSort no_proofs)
abbrev relation : S := (fn bool (fn bool bool) : Srt standard).weaken (extends_withSort no_proofs)

/-- **Symmetry is derived**: from a formula `p` and a proof `h` of `p ≡ q`, a proof of `q ≡ p`. By congruence
`(=) p p ≡ (=) q p`, and `(=) p p` holds. -/
def symmetric (p h : WrittenTerm S) : WrittenTerm S := written%
  (DEST_EQ {A := formula} (EQ_MP
    (MK_COMB {A := formula, B := formula}
      (MK_COMB {A := formula, B := predicate} (REFL {A := relation} (Equal {A := formula})) !h)
      (REFL {A := formula} !p))
    (MK_EQ {A := formula} (REFL {A := formula} !p))))

/-- `λp. p`. -/
def identity : WrittenTerm S := written% (Abs {A := formula, B := formula} [p] p)

/-- `T ≡ (=) (λp. p) (λp. p)`: the definitions of `T` and of `=` between its arguments. -/
def unfolded : WrittenTerm S := written% (TRANS {A := formula} T_DEF (EQ_DEF {A := predicate} !identity !identity))

/-- **A proof of `T`.** -/
def truth : WrittenTerm S := written%
  (EQ_MP !(symmetric (written% T) unfolded) (MK_EQ {A := predicate} (REFL {A := predicate} !identity)))

/-! ## What the program says -/

variable {B : Frame (objects (signature standard) AtomicTy)} [DecidableEq AtomicTy] [DecidableEq B.Names]

/-- **The program approves it**, as a proof of `T` without hypotheses. -/
theorem truth_approved : (truth.proof (d := signature standard) (B := B) no_proofs ⟨[], [], «theorem» Page.T⟩ []).map
    (approves no_proofs _) = some true := by kernel_rfl

/-- **It is no proof of `F`.** -/
theorem truth_refused : (truth.proof (d := signature standard) (B := B) no_proofs ⟨[], [], «theorem» Page.F⟩ []).map
    (approves no_proofs _) = some false := by kernel_rfl

/-- **HOL Light proves `T`.** -/
theorem truth_proved (S : Constants standard) : Proves Standard ∅ (noVariables.term S Page.T) :=
  have ⟨proof, _, approved⟩ := Option.map_eq_some_iff.mp (truth_approved (B := S.frame))
  (proves_iff_approved S noVariables [] Page.T fun _ mem => List.mem_singleton.mp mem ▸ plain_truth S).mpr
    ⟨proof, approved⟩

end Mettapedia.Logic.TierZero.Adequacy.HOLLogicSource.WrittenProofs
