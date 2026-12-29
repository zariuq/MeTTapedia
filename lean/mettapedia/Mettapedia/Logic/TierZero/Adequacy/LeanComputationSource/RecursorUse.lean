module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecursorConclusions
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# From calculated recursors to uses of their equations

The public type and a step of typed conversion are conclusions
of different clauses. Each has its own permission premises.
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
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts unit empty)
open CodedDerivations FamilyFormation
open ParametricSource (objects)
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open UnseenValues (expr level sameLevel sameLevelAt zeroAt)
open scoped UnseenValues
open Ordinary (From from_iff)
open EquationPermission (elimination large small unbounded withK inferred)
open ConstructorLookup (seqTy eta)
open Lean4Lean (VLevel)
open Mettapedia.Languages.Lean.Spec

namespace RecursorUse

open Elimination (under block paramAt formerAt whereAt)
open BlockFormation (nestedAt)
open UnseenValues (head headSays saysAt)
open InductiveAdmission (declaration declarationAt firstAt)
open ContainerInstance (beneath shift substitute)
open DeclaredFeatures (recTy)
open ConstructorLookup (pos first following)
open CopiedConstructors (nextAt)

open UnseenValues (const constAt convert convertAt primitive primitiveAt saying sayingAt)
open CopiedConstructors (nameAt)
open InductiveAdmission (goal memberAt typeOfAt recursorAt)
open MethodSources (ruleOfAt)
open RecursionInputs (askAt)

open Introductions (Predicate)
open RecursorConclusions

private theorem premises {α : Type} {P : α → Prop} {a b c d e : α} :
    (∀ p ∈ [a,b,c,d,e], P p) ↔ P a ∧ P b ∧ P c ∧ P d ∧ P e := by simp

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)}
  [DecidableEq V] {C : GuardedPremises.Interpretation B} {D : Predicate B}
section
variable (hs : Facts Judged B Γ) (σ : Parameter [] → Ty H V)

theorem recursor_use (θ : Given recursor σ B Γ) :
    let h : T B Γ head := kernel! θ (0 : Fin 10)
    let k : T B Γ pos := kernel! θ (1 : Fin 10)
    let l : T B Γ level := kernel! θ (2 : Fin 10)
    let m : T B Γ level := kernel! θ (3 : Fin 10)
    let e : T B Γ elimination := kernel! θ (4 : Fin 10)
    let r : T B Γ recTy := kernel! θ (5 : Fin 10)
    let b : T B Γ block := kernel! θ (6 : Fin 10)
    let x : T B Γ expr := kernel! θ (7 : Fin 10)
    let y : T B Γ expr := kernel! θ (8 : Fin 10)
    let t : T B Γ expr := kernel! θ (9 : Fin 10)
    Goes C D hs recursor σ θ ↔
      (D ⟨Γ,hs,headSays h (declaration l e r b)⟩ ∧ D ⟨Γ,hs,RecursorTarget.ask e m⟩ ∧
        D ⟨Γ,hs,demand h m r b (typeOfAt noSorts (memberAt noSorts h k)) x y t⟩ →
        D ⟨Γ,hs,headSays (recursorAt noSorts (memberAt noSorts h k) m) (saying t primitive)⟩) := by
  intro h k l m e r b x y t
  refine imp_congr (forall_three.trans (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_))))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,saysAt (image σ) (written h)
      (declarationAt (image σ) (written l) (written e) (written r) (written b))⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenHyps_eq])
  · exact .trans (b := ⟨Γ,writtenHyps hs,intoAt (image σ) (written e) (written m)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenHyps_eq]; rfl)
  · exact .trans (b := ⟨Γ,writtenHyps hs,startAt (image σ) (written h) (written m) (written r)
      (writtenBelow head m) (writtenBelow head b) (written b)
      (typeOfAt (image σ) (memberAt (image σ) (written h) (written k))) (written x) (written y) (written t)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenHyps_eq,writtenBelow_eq])
  · exact .trans (b := saysAt (image σ)
      (recursorAt (image σ) (memberAt (image σ) (written h) (written k)) (written m))
      (sayingAt (image σ) (written t) (primitiveAt (image σ))))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq])

theorem computation_use (θ : Given computation σ B Γ) :
    let h : T B Γ head := kernel! θ (0 : Fin 11)
    let k : T B Γ pos := kernel! θ (1 : Fin 11)
    let i : T B Γ pos := kernel! θ (2 : Fin 11)
    let l : T B Γ level := kernel! θ (3 : Fin 11)
    let m : T B Γ level := kernel! θ (4 : Fin 11)
    let e : T B Γ elimination := kernel! θ (5 : Fin 11)
    let r : T B Γ recTy := kernel! θ (6 : Fin 11)
    let b : T B Γ block := kernel! θ (7 : Fin 11)
    let x : T B Γ expr := kernel! θ (8 : Fin 11)
    let y : T B Γ expr := kernel! θ (9 : Fin 11)
    let t : T B Γ expr := kernel! θ (10 : Fin 11)
    Goes C D hs computation σ θ ↔
      (D ⟨Γ,hs,headSays h (declaration l e r b)⟩ ∧ D ⟨Γ,hs,RecursorTarget.ask e m⟩ ∧
        D ⟨Γ,hs,demand h m r b (ruleOfAt noSorts (nameAt noSorts h k i)) x y t⟩ ∧
        D ⟨Γ,hs,EquationPermission.ask e⟩ ∧ D ⟨Γ,hs,MajorInputs.ask b k⟩ →
        D ⟨Γ,hs,convert x y t⟩) := by
  intro h k i l m e r b x y t
  refine imp_congr (premises.trans (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_) (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_))))))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,saysAt (image σ) (written h)
      (declarationAt (image σ) (written l) (written e) (written r) (written b))⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenHyps_eq])
  · exact .trans (b := ⟨Γ,writtenHyps hs,intoAt (image σ) (written e) (written m)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenHyps_eq]; rfl)
  · exact .trans (b := ⟨Γ,writtenHyps hs,startAt (image σ) (written h) (written m) (written r)
      (writtenBelow head m) (writtenBelow head b) (written b)
      (ruleOfAt (image σ) (nameAt (image σ) (written h) (written k) (written i))) (written x) (written y) (written t)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenHyps_eq,writtenBelow_eq])
  · exact .trans (b := ⟨Γ,writtenHyps hs,MajorInputs.permitsAt (image σ) (written e)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenHyps_eq]; rfl)
  · exact .trans (b := ⟨Γ,writtenHyps hs,MajorInputs.askAt (image σ) (written b) (written k)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenHyps_eq])
  · exact .trans (b := convertAt (image σ) (written x) (written y) (written t))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq])

end

/- An unrelated route such as transitivity might also establish
the same conversion. This condition is for the direct use of the
constructor equation. -/
variable {hs : Facts Judged B Γ}
    {h : T B Γ head} {k i : T B Γ pos} {l m : T B Γ level} {e : T B Γ elimination}
    {r : T B Γ recTy} {b : T B Γ block} {x y t : T B Γ expr}

theorem recovered (closed : (pageOf logicText).Closed B D) :
    recursor.Holds B C D ∧ computation.Holds B C D := by
  have known := ((closed_iff_readings (readings_found logic_coded.1) B C D).mp
    ((closedOf_split _ C (ofClaims_of_fits fits_logic) D).mp
      (((pageOf logicText).closed_logic B C D).mpr closed))).2
  have pairs := (Introductions.selected read (by kernel_reflexivity) C D).mp
    (fun a h => known a (mem_of_part h))
  simpa only [allSites,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] using pairs

theorem recursor (closed : (pageOf logicText).Closed B D)
    (line : D ⟨Γ,hs,headSays h (declaration l e r b)⟩)
    (authorized : D ⟨Γ,hs,RecursorTarget.ask e m⟩)
    (proof : D ⟨Γ,hs,demand h m r b (typeOfAt noSorts (memberAt noSorts h k)) x y t⟩) :
    D ⟨Γ,hs,headSays (recursorAt noSorts (memberAt noSorts h k) m) (saying t primitive)⟩ := by
  obtain ⟨sem⟩ := exists_interpretation B
  exact (recursor_use (C := sem) (D := D) hs noSorts
    (Fin.cons (kernel! h) (Fin.cons (kernel! k)
      (Fin.cons (kernel! l) (Fin.cons (kernel! m)
      (Fin.cons (kernel! e) (Fin.cons (kernel! r)
      (four (kernel! b) (kernel! x) (kernel! y) (kernel! t))))))))).mp
    ((recovered (C := sem) closed).1 _ _ _ hs) ⟨line,authorized,proof⟩

theorem computation (closed : (pageOf logicText).Closed B D)
    (line : D ⟨Γ,hs,headSays h (declaration l e r b)⟩)
    (authorized : D ⟨Γ,hs,RecursorTarget.ask e m⟩)
    (proof : D ⟨Γ,hs,demand h m r b (ruleOfAt noSorts (nameAt noSorts h k i)) x y t⟩)
    (blockPermission : D ⟨Γ,hs,EquationPermission.ask e⟩)
    (major : D ⟨Γ,hs,MajorInputs.ask b k⟩) :
    D ⟨Γ,hs,convert x y t⟩ := by
  obtain ⟨sem⟩ := exists_interpretation B
  exact (computation_use (C := sem) (D := D) hs noSorts
    (Fin.cons (kernel! h) (Fin.cons (kernel! k)
      (Fin.cons (kernel! i) (Fin.cons (kernel! l)
      (Fin.cons (kernel! m) (Fin.cons (kernel! e)
      (Fin.cons (kernel! r) (four (kernel! b) (kernel! x) (kernel! y) (kernel! t)))))))))).mp
    ((recovered (C := sem) closed).2 _ _ _ hs) ⟨line,authorized,proof,blockPermission,major⟩

end RecursorUse
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
