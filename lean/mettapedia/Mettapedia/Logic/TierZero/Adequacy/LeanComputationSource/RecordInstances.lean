module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecordSources
import all Init.Data.Repr
import all Lean.Level

/-!
# Instances of the introductions for record views

The group head is a bound argument of the expression used to
instantiate a constructor. Its substitution into the family block
precedes the inspection of the constructor rows.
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

namespace RecordInstances

private theorem forall_four {α : Type} {P : α → Prop} {a b c d : α} :
    (∀ p ∈ [a,b,c,d], P p) ↔ P a ∧ P b ∧ P c ∧ P d := by simp

private theorem forall_six {α : Type} {P : α → Prop} {a b c d e f : α} :
    (∀ p ∈ [a,b,c,d,e,f], P p) ↔ P a ∧ P b ∧ P c ∧ P d ∧ P e ∧ P f := by simp

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open GuardedPremises (Query Facts unit empty)
open CodedDerivations
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open scoped UnseenValues
open Articles (name)
open UnseenValues (head declared atLevel declaredAt atLevelAt sameLevel sameLevelAt headSays saysAt)
open ConstructorLookup (seqTy eta after ctor stop marker flag)
open ConstructorFormation (entryAt closeAt)
open CopiedConstructors (nameAt nextAt)
open InductiveAdmission (abstractHead memberAt firstAt declarationAt declaration)
open DeclaredFeatures (recTy)
open EquationPermission (elimination)
open Elimination (block whereAt formerAt markedAt oneAt)
open BlockFormation (nestedAt)
open AppliedFamily (appAt)
open ContainerInstance (beneath substitute)
open ProjectionInputs (structureAt earlierAt record earlier Rule rulesAt)
open RecordSources
open Introductions (Predicate)

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)}
  [DecidableEq V] {C : GuardedPremises.Interpretation B} {D : Predicate B}
  (hs : Facts Judged B Γ) (σ : Parameter [] → Ty H V)

theorem start_use (θ : Given start σ B Γ) :
    let c : T B Γ name := kernel! θ (0 : Fin 1)
    Goes C D hs start σ θ ↔
      D ⟨Γ, hs, named (declared c) c⟩ := by
  intro c
  refine (imp_iff_right fun _ none => (List.not_mem_nil none).elim).trans (conclusion_strict σ θ hs _ ?_)
  exact .trans (b := namedAt (image σ) (declaredAt (image σ) (written c)) (written c))
      (by kernel_rfl) (by simp only [sorts_none (image σ), written_eq])

theorem more_use (θ : Given more σ B Γ) :
    let h : T B Γ head := kernel! θ (0 : Fin 3)
    let l : T B Γ level := kernel! θ (1 : Fin 3)
    let c : T B Γ name := kernel! θ (2 : Fin 3)
    Goes C D hs more σ θ ↔
      (D ⟨Γ, hs, named h c⟩ →
       D ⟨Γ, hs, named (atLevel h l) c⟩) := by
  intro h l c
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ, writtenHyps hs,
      namedAt (image σ) (written h) (written c)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ), written_eq, writtenHyps_eq])
  · exact .trans (b := namedAt (image σ) (atLevelAt (image σ) (written h) (written l)) (written c))
      (by kernel_rfl) (by simp only [sorts_none (image σ), written_eq])

theorem family_use (θ : Given family σ B Γ) :
    let h : T B Γ head := kernel! θ (0 : Fin 6)
    let k : T B Γ pos := kernel! θ (1 : Fin 6)
    let p : T B (head :: Γ) expr := kernel! θ (2 : Fin 6)
    let t : T B Γ expr := kernel! θ (3 : Fin 6)
    let b : T B (expr :: Γ) block := kernel! θ (4 : Fin 6)
    let cs : T B Γ seqTy := kernel! θ (5 : Fin 6)
    Goes C D hs family σ θ ↔
      (D ⟨Γ, hs, rows h (following k) p (substitute b (substitute p (memberAt noSorts h k))) cs⟩ →
       D ⟨Γ, hs, rows h k p (formerAt noSorts t b) cs⟩) := by
  intro h k p t b cs
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ, writtenHyps hs,
      rowsAt (image σ) (written h) (nextAt (image σ) (written k)) (writtenAtVar p)
        (writtenAt (writtenAt (memberAt (image σ) (written h) (written k)) p) b) (written cs)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ), written_eq, writtenAtVar_eq, writtenAt_eq, writtenHyps_eq]; rfl)
  · exact .trans (b := rowsAt (image σ) (written h) (written k) (writtenAtVar p)
        (formerAt (image σ) (written t) (writtenAtVar b)) (written cs))
      (by kernel_rfl) (by simp only [sorts_none (image σ), written_eq, writtenAtVar_eq])

theorem finish_use (θ : Given finish σ B Γ) :
    let h : T B Γ head := kernel! θ (0 : Fin 4)
    let k : T B Γ pos := kernel! θ (1 : Fin 4)
    let p : T B (head :: Γ) expr := kernel! θ (2 : Fin 4)
    let cs : T B Γ seqTy := kernel! θ (3 : Fin 4)
    Goes C D hs finish σ θ ↔
      D ⟨Γ, hs, rows h k p (whereAt noSorts cs) cs⟩ := by
  intro h k p cs
  refine (imp_iff_right fun _ none => (List.not_mem_nil none).elim).trans (conclusion_strict σ θ hs _ ?_)
  exact .trans (b := rowsAt (image σ) (written h) (written k) (writtenAtVar p) (whereAt (image σ) (written cs))
        (written cs))
      (by kernel_rfl) (by simp only [sorts_none (image σ), written_eq, writtenAtVar_eq])

theorem nested_use (θ : Given nested σ B Γ) :
    let h : T B Γ head := kernel! θ (0 : Fin 7)
    let k : T B Γ pos := kernel! θ (1 : Fin 7)
    let p : T B (head :: Γ) expr := kernel! θ (2 : Fin 7)
    let f : T B Γ expr := kernel! θ (3 : Fin 7)
    let t : T B Γ expr := kernel! θ (4 : Fin 7)
    let b : T B (expr :: Γ) block := kernel! θ (5 : Fin 7)
    let cs : T B Γ seqTy := kernel! θ (6 : Fin 7)
    Goes C D hs nested σ θ ↔
      (D ⟨Γ, hs, rows h (following k) p (substitute b f) cs⟩ →
       D ⟨Γ, hs, rows h k p (nestedAt noSorts f t b) cs⟩) := by
  intro h k p f t b cs
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ, writtenHyps hs,
      rowsAt (image σ) (written h) (nextAt (image σ) (written k)) (writtenAtVar p)
        (writtenAt (written f) b) (written cs)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ), written_eq, writtenAtVar_eq, writtenAt_eq, writtenHyps_eq]; rfl)
  · exact .trans (b := rowsAt (image σ) (written h) (written k) (writtenAtVar p)
        (nestedAt (image σ) (written f) (written t) (writtenAtVar b)) (written cs))
      (by kernel_rfl) (by simp only [sorts_none (image σ), written_eq, writtenAtVar_eq])

theorem fromBlock_use (θ : Given fromBlock σ B Γ) :
    let s : T B Γ expr := kernel! θ (0 : Fin 13)
    let g : T B Γ head := kernel! θ (1 : Fin 13)
    let k : T B Γ pos := kernel! θ (2 : Fin 13)
    let q : T B (head :: Γ) expr := kernel! θ (3 : Fin 13)
    let b : T B Γ block := kernel! θ (4 : Fin 13)
    let c : T B Γ name := kernel! θ (5 : Fin 13)
    let cs : T B Γ seqTy := kernel! θ (6 : Fin 13)
    let l : T B Γ level := kernel! θ (7 : Fin 13)
    let e : T B Γ elimination := kernel! θ (8 : Fin 13)
    let r : T B Γ recTy := kernel! θ (9 : Fin 13)
    let init : T B Γ block := kernel! θ (10 : Fin 13)
    let t : T B Γ expr := kernel! θ (11 : Fin 13)
    let rest : T B Γ seqTy := kernel! θ (12 : Fin 13)
    Goes C D hs fromBlock σ θ ↔
      (D ⟨Γ, hs, ContainerInstance.ask s g k q b⟩ ∧
       D ⟨Γ, hs, headSays g (declaration l e r init)⟩ ∧
       D ⟨Γ, hs, EliminationTags.ask .earlier e⟩ ∧
       D ⟨Γ, hs, named g c⟩ ∧
       D ⟨Γ, hs, rows g first q b cs⟩ ∧
       D ⟨Γ, hs, after k cs (ctor t (stop rest))⟩ →
       D ⟨Γ, hs, earlier s c k (substitute q (nameAt noSorts g k first)) t l⟩) := by
  intro s g k q b c cs l e r init t rest
  refine imp_congr (forall_six.trans (and_congr (premise_strict σ θ hs _ ?_)
        (and_congr (premise_strict σ θ hs _ ?_)
        (and_congr (premise_strict σ θ hs _ ?_)
        (and_congr (premise_strict σ θ hs _ ?_)
        (and_congr (premise_strict σ θ hs _ ?_)
        (premise_strict σ θ hs _ ?_)))))))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ, writtenHyps hs,
      ContainerInstance.askAt (image σ) (written s) (written g) (written k) (writtenAtVar q) (written b)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ), written_eq, writtenAtVar_eq, writtenHyps_eq])
  · exact .trans (b := ⟨Γ, writtenHyps hs,
      saysAt (image σ) (written g)
        (declarationAt (image σ) (written l) (written e) (written r) (written init))⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ), written_eq, writtenHyps_eq])
  · exact .trans (b := ⟨Γ, writtenHyps hs,
      inferredAt (image σ) (written e)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ), written_eq, writtenHyps_eq]; rfl)
  · exact .trans (b := ⟨Γ, writtenHyps hs,
      namedAt (image σ) (written g) (written c)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ), written_eq, writtenHyps_eq])
  · exact .trans (b := ⟨Γ, writtenHyps hs,
      rowsAt (image σ) (written g) (firstAt (image σ)) (writtenAtVar q) (written b) (written cs)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ), written_eq, writtenAtVar_eq, writtenHyps_eq]; rfl)
  · exact .trans (b := ⟨Γ, writtenHyps hs,
      afterAt (image σ) (written k) (written cs)
        (entryAt (image σ) (written t) (closeAt (image σ) (written rest)))⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ), written_eq, writtenHyps_eq]; rfl)
  · exact .trans (b := earlierAt (image σ) (written s) (written c) (written k)
        (writtenAt (nameAt (image σ) (written g) (written k) (firstAt (image σ))) q) (written t)
        (written l))
      (by kernel_rfl) (by simp only [sorts_none (image σ), written_eq, writtenAt_eq]; rfl)

theorem index_use (θ : Given index σ B Γ) :
    let f : T B Γ expr := kernel! θ (0 : Fin 7)
    let i : T B Γ expr := kernel! θ (1 : Fin 7)
    let c : T B Γ name := kernel! θ (2 : Fin 7)
    let k : T B Γ pos := kernel! θ (3 : Fin 7)
    let b : T B Γ expr := kernel! θ (4 : Fin 7)
    let t : T B Γ expr := kernel! θ (5 : Fin 7)
    let l : T B Γ level := kernel! θ (6 : Fin 7)
    Goes C D hs index σ θ ↔
      (D ⟨Γ, hs, earlier f c k b t l⟩ →
       D ⟨Γ, hs, earlier (appAt noSorts f i) c k b t l⟩) := by
  intro f i c k b t l
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ, writtenHyps hs,
      earlierAt (image σ) (written f) (written c) (written k) (written b) (written t) (written l)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ), written_eq, writtenHyps_eq])
  · exact .trans (b := earlierAt (image σ) (appAt (image σ) (written f) (written i)) (written c) (written k) (written b)
        (written t) (written l))
      (by kernel_rfl) (by simp only [sorts_none (image σ), written_eq])

theorem explicit_use (θ : Given explicit σ B Γ) :
    let s : T B Γ expr := kernel! θ (0 : Fin 10)
    let g : T B Γ head := kernel! θ (1 : Fin 10)
    let k : T B Γ pos := kernel! θ (2 : Fin 10)
    let q : T B (head :: Γ) expr := kernel! θ (3 : Fin 10)
    let init : T B Γ block := kernel! θ (4 : Fin 10)
    let c : T B Γ name := kernel! θ (5 : Fin 10)
    let cs : T B Γ seqTy := kernel! θ (6 : Fin 10)
    let w : T B Γ eta := kernel! θ (7 : Fin 10)
    let t : T B Γ expr := kernel! θ (8 : Fin 10)
    let rest : T B Γ seqTy := kernel! θ (9 : Fin 10)
    Goes C D hs explicit σ θ ↔
      (D ⟨Γ, hs, ContainerInstance.ask s g k q init⟩ ∧
       D ⟨Γ, hs, named g c⟩ ∧
       D ⟨Γ, hs, rows g first q init cs⟩ ∧
       D ⟨Γ, hs, after k cs (marker w (ctor t rest))⟩ →
       D ⟨Γ, hs, record s c k w (substitute q (nameAt noSorts g k first)) t⟩) := by
  intro s g k q init c cs w t rest
  refine imp_congr (forall_four.trans (and_congr (premise_strict σ θ hs _ ?_)
        (and_congr (premise_strict σ θ hs _ ?_)
        (and_congr (premise_strict σ θ hs _ ?_)
        (premise_strict σ θ hs _ ?_)))))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ, writtenHyps hs,
      ContainerInstance.askAt (image σ) (written s) (written g) (written k) (writtenAtVar q)
        (written init)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ), written_eq, writtenAtVar_eq, writtenHyps_eq])
  · exact .trans (b := ⟨Γ, writtenHyps hs,
      namedAt (image σ) (written g) (written c)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ), written_eq, writtenHyps_eq])
  · exact .trans (b := ⟨Γ, writtenHyps hs,
      rowsAt (image σ) (written g) (firstAt (image σ)) (writtenAtVar q) (written init) (written cs)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ), written_eq, writtenAtVar_eq, writtenHyps_eq]; rfl)
  · exact .trans (b := ⟨Γ, writtenHyps hs,
      afterAt (image σ) (written k) (written cs)
        (markedAt (image σ) (written w) (entryAt (image σ) (written t) (written rest)))⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ), written_eq, writtenHyps_eq]; rfl)
  · exact .trans (b := structureAt (image σ) (written s) (written c) (written k) (written w)
        (writtenAt (nameAt (image σ) (written g) (written k) (firstAt (image σ))) q) (written t))
      (by kernel_rfl) (by simp only [sorts_none (image σ), written_eq, writtenAt_eq]; rfl)

theorem bounded_use (θ : Given bounded σ B Γ) :
    let s : T B Γ expr := kernel! θ (0 : Fin 6)
    let c : T B Γ name := kernel! θ (1 : Fin 6)
    let k : T B Γ pos := kernel! θ (2 : Fin 6)
    let b : T B Γ expr := kernel! θ (3 : Fin 6)
    let t : T B Γ expr := kernel! θ (4 : Fin 6)
    let l : T B Γ level := kernel! θ (5 : Fin 6)
    Goes C D hs bounded σ θ ↔
      (D ⟨Γ, hs, earlier s c k b t l⟩ ∧
       D ⟨Γ, hs, sameLevel (FieldLevels.sup (oneAt noSorts) l) l⟩ →
       D ⟨Γ, hs, record s c k (flag false) b t⟩) := by
  intro s c k b t l
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ, writtenHyps hs,
      earlierAt (image σ) (written s) (written c) (written k) (written b) (written t) (written l)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ), written_eq, writtenHyps_eq])
  · exact .trans (b := ⟨Γ, writtenHyps hs,
      sameLevelAt (image σ) (FieldLevels.supAt (image σ) (oneAt (image σ)) (written l)) (written l)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ), written_eq, writtenHyps_eq])
  · exact .trans (b := structureAt (image σ) (written s) (written c) (written k) (withoutAt (image σ)) (written b)
        (written t))
      (by kernel_rfl) (by simp only [sorts_none (image σ), written_eq]; rfl)

end RecordInstances
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
