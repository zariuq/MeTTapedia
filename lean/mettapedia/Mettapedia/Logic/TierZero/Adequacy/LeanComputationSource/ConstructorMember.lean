module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecordSteps
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FamilyMember
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The type of a constructor after opening its family

The declaration supplies the family table and the head of the constructor. Its two positions select a type in that table. The body of a parameterized block continues to bind the parameters natively.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr Theory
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

namespace ConstructorMember

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open GuardedPremises (Query Facts unit empty)
open Mettapedia.GSLT.LanguageDef
open CodedDerivations
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open scoped UnseenValues
open ParametricSource (objects)
open Ordinary (From)
open Introductions (Predicate)
open UnseenValues (head sameHead headSays constAt saysAt sayingAt primitiveAt const saying primitive)
open InductiveAdmission (abstractHead firstAt declaration declarationAt memberAt)
open DeclaredFeatures (recTy)
open EquationPermission (elimination)
open Elimination (block paramAt formerAt)
open ContainerInstance (beneath)
open CopiedConstructors (nameAt)
open RecordSources (rows rowsAt afterAt)
open FamilyMember (memberAtType)
open ConstructorLookup (seqTy nth after)

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)}

noncomputable section

def nthAt (τ : Parameter [] → Ty H V)
    (i : T B Γ pos) (s : T B Γ seqTy) (t : T B Γ expr) : J B Γ :=
  ⟨⟨.inl (judgment% "nth"),τ⟩,.cons i (.cons s (.cons t .nil))⟩

abbrev ctorName (h : T B Γ head) (k i : T B Γ pos) := nameAt noSorts h k i

def sites : List Nat := evaluated% (["ConstructorMember","MemberConstructor"].map names.idxOf)
abbrev sourceRules : List (Scheme H ParametricDecode.Rule) := part logicText.rules sites
abbrev Rule := Reading (withRules logicText sourceRules)

def statement : Rule :=
  let E := scope (names := []) [("h",head),("k",pos),("i",pos),("l",level),("E",elimination),
    ("r",recTy),("B",block),("T",expr)]
  let h : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 8))) .nil
  let k : T (unknowns E) [] pos := .op (.inr (.mk (1 : Fin 8))) .nil
  let i : T (unknowns E) [] pos := .op (.inr (.mk (2 : Fin 8))) .nil
  let l : T (unknowns E) [] level := .op (.inr (.mk (3 : Fin 8))) .nil
  let e : T (unknowns E) [] elimination := .op (.inr (.mk (4 : Fin 8))) .nil
  let r : T (unknowns E) [] recTy := .op (.inr (.mk (5 : Fin 8))) .nil
  let b : T (unknowns E) [] block := .op (.inr (.mk (6 : Fin 8))) .nil
  let t : T (unknowns E) [] expr := .op (.inr (.mk (7 : Fin 8))) .nil
  .mk [] E ([premise [] (headSays h (declaration l e r b)),
    premise [] (memberAtType noSorts h (ctorName h k i) (const (.var .zero)) b t)],
    headSays (ctorName h k i) (saying t primitive))

def entry : Rule :=
  let E := beneath (selection := sourceRules) [("p",[head])] <|
    scope (names := []) [("h",head),("k",pos),("i",pos),("p",.arrow head expr),
      ("B",block),("G",seqTy),("H",seqTy),("C",expr)]
      [("p",1),("p",1),("h",0),("k",0),("i",0),("p",0),("B",0),("G",0),("H",0),("C",0)]
  let h : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 8))) .nil
  let k : T (unknowns E) [] pos := .op (.inr (.mk (1 : Fin 8))) .nil
  let i : T (unknowns E) [] pos := .op (.inr (.mk (2 : Fin 8))) .nil
  let p : T (unknowns E) [head] expr := .op (.inr (.mk (3 : Fin 8))) (.cons (.var .zero) .nil)
  let b : T (unknowns E) [] block := .op (.inr (.mk (4 : Fin 8))) .nil
  let g : T (unknowns E) [] seqTy := .op (.inr (.mk (5 : Fin 8))) .nil
  let s : T (unknowns E) [] seqTy := .op (.inr (.mk (6 : Fin 8))) .nil
  let t : T (unknowns E) [] expr := .op (.inr (.mk (7 : Fin 8))) .nil
  .mk [] E ([premise [] (rows h first p b g),premise [] (after k g s),premise [] (nth i s t)],
    memberAtType noSorts h (ctorName h k i) p b t)

theorem read : readings (withRules logicText sourceRules) = .ok [statement,entry] := by
  kernel_reflexivity

variable [DecidableEq V] {C : GuardedPremises.Interpretation B} {D : Predicate B}
    (hs : Facts Judged B Γ) (σ : Parameter [] → Ty H V)

theorem publish (θ : Given statement σ B Γ) :
    let h : T B Γ head := kernel! θ (0 : Fin 8)
    let k : T B Γ pos := kernel! θ (1 : Fin 8)
    let i : T B Γ pos := kernel! θ (2 : Fin 8)
    let l : T B Γ level := kernel! θ (3 : Fin 8)
    let e : T B Γ elimination := kernel! θ (4 : Fin 8)
    let r : T B Γ recTy := kernel! θ (5 : Fin 8)
    let b : T B Γ block := kernel! θ (6 : Fin 8)
    let t : T B Γ expr := kernel! θ (7 : Fin 8)
    Goes C D hs statement σ θ ↔
      (D ⟨Γ,hs,headSays h (declaration l e r b)⟩ ∧
        D ⟨Γ,hs,memberAtType noSorts h (ctorName h k i) (const (.var .zero)) b t⟩ →
        D ⟨Γ,hs,headSays (ctorName h k i) (saying t primitive)⟩) := by
  intro h k i l e r b t
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_)
    (premise_strict σ θ hs _ ?_))) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,saysAt (image σ) (written h)
      (declarationAt (image σ) (written l) (written e) (written r) (written b))⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨Γ,writtenHyps hs,memberAtType (image σ) (written h)
      (nameAt (image σ) (written h) (written k) (written i)) (constAt (image σ) (.var .zero))
      (written b) (written t)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := saysAt (image σ) (nameAt (image σ) (written h) (written k) (written i))
      (sayingAt (image σ) (written t) (primitiveAt (image σ))))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq])

theorem select (θ : Given entry σ B Γ) :
    let h : T B Γ head := kernel! θ (0 : Fin 8)
    let k : T B Γ pos := kernel! θ (1 : Fin 8)
    let i : T B Γ pos := kernel! θ (2 : Fin 8)
    let p : T B (head :: Γ) expr := kernel! θ (3 : Fin 8)
    let b : T B Γ block := kernel! θ (4 : Fin 8)
    let g : T B Γ seqTy := kernel! θ (5 : Fin 8)
    let s : T B Γ seqTy := kernel! θ (6 : Fin 8)
    let t : T B Γ expr := kernel! θ (7 : Fin 8)
    Goes C D hs entry σ θ ↔
      (D ⟨Γ,hs,rows h first p b g⟩ ∧ D ⟨Γ,hs,after k g s⟩ ∧ D ⟨Γ,hs,nth i s t⟩ →
        D ⟨Γ,hs,memberAtType noSorts h (ctorName h k i) p b t⟩) := by
  intro h k i p b g s t
  refine imp_congr (forall_three.trans (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_))))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,rowsAt (image σ) (written h)
      (firstAt (image σ)) (writtenAtVar p) (written b) (written g)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq,writtenAtVar_eq]; rfl)
  · exact .trans (b := ⟨Γ,writtenHyps hs,afterAt (image σ) (written k) (written g) (written s)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq]; rfl)
  · exact .trans (b := ⟨Γ,writtenHyps hs,nthAt (image σ) (written i) (written s) (written t)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq]; rfl)
  · exact .trans (b := memberAtType (image σ) (written h)
      (nameAt (image σ) (written h) (written k) (written i)) (writtenAtVar p) (written b) (written t))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenAtVar_eq])

private def eight {P : Fin 8 → Type} (a : P 0) (b : P 1) (c : P 2) (d : P 3)
    (e : P 4) (f : P 5) (g : P 6) (h : P 7) : ∀ i, P i :=
  fun | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | 6 => g | 7 => h

theorem find (closed : (pageOf logicText).Closed B D) {h : T B Γ head} {k i : T B Γ pos}
    {l : T B Γ level} {e : T B Γ elimination} {r : T B Γ recTy} {b : T B Γ block} {t : T B Γ expr}
    {g s : T B Γ seqTy} (line : D ⟨Γ,hs,headSays h (declaration l e r b)⟩)
    (opened : D ⟨Γ,hs,rows h first (const (.var .zero)) b g⟩)
    (atFamily : D ⟨Γ,hs,after k g s⟩) (atCtor : D ⟨Γ,hs,nth i s t⟩) :
    D ⟨Γ,hs,headSays (ctorName h k i) (saying t primitive)⟩ := by
  obtain ⟨I⟩ := exists_interpretation B
  have hold := LocalBinding.included read (by kernel_reflexivity) closed I
  have typed := (select hs noSorts (eight (kernel! h) (kernel! k) (kernel! i)
    (kernel! (const (.var .zero) : T B (head::Γ) expr)) (kernel! b)
    (kernel! g) (kernel! s) (kernel! t))).mp
      (hold entry (List.mem_cons_of_mem _ List.mem_cons_self) _ _ _ hs) ⟨opened,atFamily,atCtor⟩
  exact (publish hs noSorts (eight (kernel! h) (kernel! k) (kernel! i) (kernel! l)
    (kernel! e) (kernel! r) (kernel! b) (kernel! t))).mp
      (hold statement List.mem_cons_self _ _ _ hs) ⟨line,typed⟩

end

end ConstructorMember
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
