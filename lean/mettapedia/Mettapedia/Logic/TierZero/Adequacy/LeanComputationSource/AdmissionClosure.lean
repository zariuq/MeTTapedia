module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.AdmissionCases
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.AdmissionCases
import all Init.Data.Repr
import all Lean.Level

/-!
# All introductions of the admission judgment

The three permissions referring to specific assumptions require
the distinguished types to have been declared. In their absence the
premises of those introductions cannot be met.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level)
open FieldIndices (Scope)
open Elimination (under)
open ConstructorLookup (pos first following)
open Mettapedia.Languages.Lean

namespace AdmissionClosure

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open LogicRange (numbers codeOfReading Scattered Exhausts)
open ConstantInformation (obstructed)
open AdmissionCases (Explained applicable)

def requests (i : Nat) := Nat.beq i 4
def selected (i : Nat) := requests i || OrdinaryClosure.required i

def admissions : List (Nat × InferenceCode) := evaluated%
  ((((codes.take firstOwn).zipIdx).filter fun c =>
    (judgmentOf c.1.conclusion).any requests).map Prod.swap)

theorem covered : Scattered requests admissions where
  read := by kernel_reflexivity
  only := by kernel_reflexivity

def relevant := admissions.map Prod.snd ++ OrdinaryClosure.entries.map Prod.snd

theorem all_sites : Exhausts selected relevant := by
  intro s i tag required
  rcases Bool.or_eq_true_iff.mp required with admission | ordinary
  · exact List.mem_append_left _ (covered.contains s tag admission)
  · exact List.mem_append_right _ (OrdinaryClosure.cover.contains s tag ordinary)

variable {D : ConstantTable.Table} {c : InferenceCode}

theorem admitted (mem : c ∈ admissions.map Prod.snd) : c.Keeps (Explained D) := by
  have check : (admissions.map Prod.snd).all (fun r =>
      (judgmentOf r.conclusion).any requests && (obstructed r || applicable.any (·.same r))) = true := by
    kernel_reflexivity
  obtain ⟨hit,kind⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp check _ mem)
  obtain ⟨i,tag,yes⟩ := exists_judgment hit
  obtain rfl := Nat.eq_of_beq_eq_true yes
  rcases Bool.or_eq_true_iff.mp kind with no | applies
  · exact AdmissionCases.excluded tag no
  obtain ⟨r,h,is⟩ := List.any_eq_true.mp applies
  obtain rfl := (InferenceCode.same_iff _ _).mp is
  exact AdmissionCases.direct _ h

theorem ordinary (mem : c ∈ OrdinaryClosure.entries.map Prod.snd) :
    c.Keeps (Explained D) := by
  have other : (OrdinaryClosure.entries.map Prod.snd).all (fun r =>
      (judgmentOf r.conclusion).any (· != 4)) = true := by kernel_reflexivity
  obtain ⟨i,tag,away⟩ := exists_judgment (List.all_eq_true.mp other _ mem)
  intro sorts vs Δ hs args
  exact AdmissionCases.ordinary
    (OrdinaryClosure.kept c mem sorts vs Δ hs (fun a h => (args a h).valid))
    (statedBy_instanceOf _ _ _ tag) (bne_iff_ne.mp away)

theorem outside {q : SequentCode} {i : Nat}
    (tag : statedBy q.conclusion = some i) (other : selected i = false) :
    Explained D q := by
  rw [selected,Bool.or_eq_false_iff] at other
  refine AdmissionCases.ordinary (OrdinaryClosure.beyond tag other.2) tag ?_
  rintro rfl
  cases other.1

theorem closed {N : Type} (M : Places N) (D : ConstantTable.Table) :
    (pageOf logicText).Closed (Files.Names N) fun q =>
      Explained D (codeSequent noParameters M numbers (allProved q)) := by
  refine all_sites.closed (B := Files.Names N) (P := Explained D) noParameters M ?_
    (fun _ _ _ mem => AdmissionCases.hyp mem) (fun _ _ => outside) ?_
  · rintro (⟨_ | _⟩ | _ | _) <;> decide +kernel
  intro c mem
  exact (List.mem_append.mp mem).elim admitted ordinary

end AdmissionClosure
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
