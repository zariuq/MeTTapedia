module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ConstructorMember
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecordSteps
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Inverting member and type-former questions

A parameter is opened under a genuinely fresh variable. Passing a
type former instantiates the rest of the block by the head of the
member just crossed. At a constructor the two ordinal selections
refer to the same table.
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

namespace MemberSources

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
open Elimination (block paramAt whereAt formerAt markedAt oneAt)
open BlockFormation (nestedAt)
open AppliedFamily (appAt)
open ContainerInstance (beneath substitute)
open ProjectionInputs (structureAt earlierAt record earlier Rule rulesAt)
open RecordSources
open Introductions (Predicate ReadingOf)
open RecordInstances
open Ordinary (From)

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)}

open FamilyMember (lookup former formerAtType)
open ConstructorMember (ctorName)
open MethodInstances (supplied)
open AppliedFamily (field)
open UnseenValues (const)

noncomputable section

def memberSites : List Nat := evaluated%
  (["MemberParameter","MemberType","MemberConstructor"].map names.idxOf)
def formerSites : List Nat := evaluated% (["FormerHere","FormerAfter"].map names.idxOf)

def later : Rule formerSites :=
  let E := scope (names := [])
    [("h",head),("n",pos),("k",pos),("p",.arrow head expr),("U",expr),("B",.arrow expr block),("T",expr)]
    [("p",1),("B",1),("p",1),("p",1),("B",1),("h",0),("n",0),("k",0),("p",0),("U",0),("B",0),("T",0)]
  let h : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 7))) .nil
  let n : T (unknowns E) [] pos := .op (.inr (.mk (1 : Fin 7))) .nil
  let k : T (unknowns E) [] pos := .op (.inr (.mk (2 : Fin 7))) .nil
  let p {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (3 : Fin 7))) (.cons x .nil)
  let u : T (unknowns E) [] expr := .op (.inr (.mk (4 : Fin 7))) .nil
  let b {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω block :=
    .op (.inr (.mk (5 : Fin 7))) (.cons x .nil)
  let t : T (unknowns E) [] expr := .op (.inr (.mk (6 : Fin 7))) .nil
  .mk [] E ([premise [] (former h n (following k) (p (.var .zero)) (b (p (memberAt noSorts h k))) t)],
    former h n k (p (.var .zero)) (formerAt noSorts u (b (.var .zero))) t)

theorem members_read : readings (withRules logicText (part logicText.rules memberSites)) =
    .ok [FamilyMember.parameter.within _,FamilyMember.declaredType.within _,ConstructorMember.entry.within _] :=
  by kernel_reflexivity

theorem formers_read : readings (withRules logicText (part logicText.rules formerSites)) =
    .ok [FamilyMember.here.within _,later] := by kernel_reflexivity

variable [DecidableEq V] in
theorem later_use {C : GuardedPremises.Interpretation B} {D : Predicate B}
    (hs : Facts Judged B Γ) (σ : Parameter [] → Ty H V) (θ : Given later σ B Γ) :
    let h : T B Γ head := kernel! θ (0 : Fin 7)
    let n : T B Γ pos := kernel! θ (1 : Fin 7)
    let k : T B Γ pos := kernel! θ (2 : Fin 7)
    let p : T B (head :: Γ) expr := kernel! θ (3 : Fin 7)
    let u : T B Γ expr := kernel! θ (4 : Fin 7)
    let b : T B (expr :: Γ) block := kernel! θ (5 : Fin 7)
    let t : T B Γ expr := kernel! θ (6 : Fin 7)
    Goes C D hs later σ θ ↔
      (D ⟨Γ,hs,former h n (following k) p (substitute b (substitute p (memberAt noSorts h k))) t⟩ →
       D ⟨Γ,hs,former h n k p (formerAt noSorts u b) t⟩) := by
  intro h n k p u b t
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,
      formerAtType (image σ) (written h) (written n) (nextAt (image σ) (written k)) (writtenAtVar p)
        (writtenAt (writtenAt (memberAt (image σ) (written h) (written k)) p) b) (written t)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenAtVar_eq,writtenAt_eq,writtenHyps_eq]; rfl)
  · exact .trans (b := formerAtType (image σ) (written h) (written n) (written k) (writtenAtVar p)
        (formerAt (image σ) (written u) (writtenAtVar b)) (written t))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenAtVar_eq])

inductive Member (D : Predicate B) : Predicate B
  | param {Ω : List (Ty H V)} {hs : Facts Judged B Ω} (h e : T B Ω head)
      (p : T B (head :: Ω) expr) (a : T B Ω expr) (b : T B (expr :: Ω) block) (t : T B (expr :: Ω) expr) :
      D ⟨expr :: Ω,FamilyFormation.below expr hs,FamilyMember.lookup (under h) (under e) (MethodInstances.supplied p) b t⟩ →
      Member D ⟨Ω,hs,FamilyMember.lookup h e p (paramAt noSorts a b) (field a t)⟩
  | typeAt {Ω : List (Ty H V)} {hs : Facts Judged B Ω} (h : T B Ω head) (k : T B Ω pos)
      (p : T B (head :: Ω) expr) (b : T B Ω block) (t : T B Ω expr) :
      D ⟨Ω,hs,former h k first p b t⟩ →
      Member D ⟨Ω,hs,FamilyMember.lookup h (memberAt noSorts h k) p b t⟩
  | ctorAt {Ω : List (Ty H V)} {hs : Facts Judged B Ω} (h : T B Ω head) (k i : T B Ω pos)
      (p : T B (head :: Ω) expr) (b : T B Ω block) (g z : T B Ω seqTy) (t : T B Ω expr) :
      D ⟨Ω,hs,rows h first p b g⟩ → D ⟨Ω,hs,after k g z⟩ → D ⟨Ω,hs,ConstructorLookup.nth i z t⟩ →
      Member D ⟨Ω,hs,FamilyMember.lookup h (ctorName h k i) p b t⟩

inductive Former (D : Predicate B) : Predicate B
  | here {Ω : List (Ty H V)} {hs : Facts Judged B Ω} (h : T B Ω head) (k : T B Ω pos)
      (p : T B (head :: Ω) expr) (t : T B Ω expr) (b : T B (expr :: Ω) block) :
      Former D ⟨Ω,hs,former h k k p (formerAt noSorts t b) t⟩
  | later {Ω : List (Ty H V)} {hs : Facts Judged B Ω} (h : T B Ω head) (n k : T B Ω pos)
      (p : T B (head :: Ω) expr) (u : T B Ω expr) (b : T B (expr :: Ω) block) (t : T B Ω expr) :
      D ⟨Ω,hs,former h n (following k) p (substitute b (substitute p (memberAt noSorts h k))) t⟩ →
      Former D ⟨Ω,hs,former h n k p (formerAt noSorts u b) t⟩

variable [DecidableEq V]

theorem members : ReadingOf (B := B) (judgment% "member") memberSites Member where
  cover := ⟨by kernel_reflexivity,by simp⟩
  weaken := by
    intro _ _ lift _ step
    cases step with
    | param _ _ _ _ _ _ p => exact .param _ _ _ _ _ _ (lift _ p)
    | typeAt _ _ _ _ _ p => exact .typeAt _ _ _ _ _ (lift _ p)
    | ctorAt _ _ _ _ _ _ _ _ p q z => exact .ctorAt _ _ _ _ _ _ _ _ (lift _ p) (lift _ q) (lift _ z)
  exactRead := by
    intro C D
    rw [Introductions.selected members_read (by kernel_reflexivity) C D]
    simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    constructor
    · rintro ⟨one,two,three⟩ _ step
      cases step with
      | @param Ω hs h e p a b t q =>
        exact (FamilyMember.parameter_use hs noSorts (Fin.cons (kernel! h) (Fin.cons (kernel! e)
          (four (kernel! p) (kernel! a) (kernel! b) (kernel! t))))).mp (one _ _ _ hs) q
      | @typeAt Ω hs h k p b t q =>
        exact (FamilyMember.type_use hs noSorts (Fin.cons (kernel! h)
          (four (kernel! k) (kernel! p) (kernel! b) (kernel! t)))).mp (two _ _ _ hs) q
      | @ctorAt Ω hs h k i p b g z t h₁ h₂ h₃ =>
        exact (ConstructorMember.select hs noSorts (Fin.cons (kernel! h) (Fin.cons (kernel! k)
          (Fin.cons (kernel! i) (Fin.cons (kernel! p) (four (kernel! b) (kernel! g) (kernel! z)
            (kernel! t))))))).mp (three _ _ _ hs) ⟨h₁,h₂,h₃⟩
    · intro use
      exact ⟨fun _ σ θ hs => (FamilyMember.parameter_use hs σ θ).mpr (fun p => use (.param _ _ _ _ _ _ p)),
        fun _ σ θ hs => (FamilyMember.type_use hs σ θ).mpr (fun p => use (.typeAt _ _ _ _ _ p)),
        fun _ σ θ hs => (ConstructorMember.select hs σ θ).mpr
          (fun ⟨a,b,c⟩ => use (.ctorAt _ _ _ _ _ _ _ _ a b c))⟩

theorem formers : ReadingOf (B := B) (judgment% "former") formerSites Former where
  cover := ⟨by kernel_reflexivity,by simp⟩
  weaken := by
    intro _ _ lift _ step
    cases step with
    | here => exact .here _ _ _ _ _
    | later _ _ _ _ _ _ _ p => exact .later _ _ _ _ _ _ _ (lift _ p)
  exactRead := by
    intro C D
    rw [Introductions.selected formers_read (by kernel_reflexivity) C D]
    simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    constructor
    · rintro ⟨one,two⟩ _ step
      cases step with
      | @here Ω hs h k p t b =>
        exact (FamilyMember.here_use hs noSorts (Fin.cons (kernel! h)
          (four (kernel! k) (kernel! p) (kernel! t) (kernel! b)))).mp (one _ _ _ hs)
      | @later Ω hs h n k p u b t q =>
        exact (later_use hs noSorts (Fin.cons (kernel! h) (Fin.cons (kernel! n)
          (Fin.cons (kernel! k) (four (kernel! p) (kernel! u) (kernel! b) (kernel! t)))))).mp
          (two _ _ _ hs) q
    · intro use
      exact ⟨fun _ σ θ hs => (FamilyMember.here_use hs σ θ).mpr (use (.here _ _ _ _ _)),
        fun _ σ θ hs => (later_use hs σ θ).mpr (fun p => use (.later _ _ _ _ _ _ _ p))⟩

end
end MemberSources
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
