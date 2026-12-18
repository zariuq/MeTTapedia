module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.ProviderDeclaration
public import Mathlib.CategoryTheory.Yoneda
public import Mettapedia.TypeTheory.SetFamilyComprehensionMap

/-! # The open provider as a contextual comparison

Contexts here supply input environments. Reindexing precomposes a
family of submissions. The logical face stores the actual admitted
source, not the result of observing a completed run.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.ProviderSemantics
open Mettapedia.Machines.BranchLocalNeed
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased
open PolarizedNeedInferenceService PolarizedNeedProviderWorkload
open Presentation PolarizedNeed PolarizedNeedMachine
open Mettapedia.Logic.MetaInterpretiveLearning.CumulativeTheory
open ProviderDeclaration
open _root_.CategoryTheory Mettapedia.Computability ComputationalTrinity

abbrev Request := Policy × Candidate
abbrev Answer := Option (Tower.Tm 0)

def support (q : Request) : Set Answer := {v | ∃ h, (v, h) ∈ report q.1 q.2}

theorem support_exact (q : Request) : support q = {some (reply q.2)} := by
  rcases q with ⟨p,c⟩
  ext x
  cases p <;> simp [support, report_exact, histories, exists_or]

structure Admitted where
  input : Candidate
  program : Source
  origin : ∃ p, program = submit p input
  judgment : ComputationTyping NativeWireData.rules signature .nil Fin.elim0 Fin.elim0
    program (.returns (.native pairType))

def elaborate (q : Request) : Admitted :=
  ⟨q.2, submit q.1 q.2, ⟨q.1, rfl⟩, typed q.1 q.2⟩

def predict (a : Admitted) : Set Answer := {some (reply a.input)}

theorem program_onto : Function.Surjective elaborate := by
  rintro ⟨c, s, ⟨p, rfl⟩, _⟩
  exact ⟨(p, c), rfl⟩

theorem independent : (TypeCat.ofHom elaborate) ≫ (TypeCat.ofHom predict) =
    TypeCat.ofHom support := by
  ext q v
  exact (Set.ext_iff.mp (support_exact q).symm v)

def triangle : Comparison (Type) where
  program := yoneda.obj Request
  logic := yoneda.obj Admitted
  space := yoneda.obj (Set Answer)
  programToLogic := yoneda.map (TypeCat.ofHom elaborate)
  logicToSpace := yoneda.map (TypeCat.ofHom predict)
  programToSpace := yoneda.map (TypeCat.ofHom support)
  coherence := by rw [← Functor.map_comp, independent]

/-- Every natural reading on arbitrary input environments is determined
by its value at the generic request. -/
theorem determined {R : Face.{1,0,0} (Type)}
    (f g : triangle.program ⟶ R)
    (same : f.app (Opposite.op Request) (𝟙 Request) =
      g.app (Opposite.op Request) (𝟙 Request)) : f = g :=
  yonedaEquiv.injective same

/-- No conversion of environments can recover the submitted
evaluation convention from the mathematical answer. -/
theorem loses : triangle.LosesProgramInformation := by
  let k (p : Policy) := TypeCat.ofHom (fun _ : Bool => (p, acceptedCandidate))
  refine ⟨Opposite.op Bool, k .eager, k .need, ?_, ?_⟩
  · intro eq
    have := congrArg (fun f : Bool ⟶ Request => (f true).1) eq
    exact (by decide : Policy.eager ≠ .need) this
  · apply ConcreteCategory.hom_ext
    intro x
    exact (support_exact (.eager, acceptedCandidate)).trans
      (support_exact (.need, acceptedCandidate)).symm

theorem no_complete_denotation :
    ¬ Function.Surjective predict := by
  intro hit
  obtain ⟨a, eq⟩ := hit ∅
  have : some (reply a.input) ∈ predict a := Set.mem_singleton _
  rw [eq] at this
  exact this

def clock (p : Policy) (c : Candidate) :=
  (frontier scope 96 (submit p c)).map (fun m => (NeedReference.isHalted m, m.work.transitions))

theorem effects_iff (c : Candidate) (p q : Policy) :
    report p c = report q c ↔ histories p = histories q := by
  rw [report_exact, report_exact]
  exact ⟨fun eq => by simpa [Function.comp_def] using congrArg (List.map Prod.snd) eq,
    fun eq => by rw [eq]⟩

theorem clock_iff (c : Candidate) (p q : Policy) :
    clock p c = clock q c ↔ p = q := by
  unfold clock
  rw [work_exact, work_exact]
  cases p <;> cases q <;> decide +kernel

theorem choice_of_observer (c : Candidate) :
    report .eager c = report .need c ∧ report .name c = report .delayed c ∧
    report .eager c ≠ report .name c ∧ clock .eager c ≠ clock .need c ∧
    clock .name c ≠ clock .delayed c := by
  simp only [ne_eq, effects_iff, clock_iff]
  decide +kernel

/-- Constructor inspection, not evaluation of either operand. -/
def inspect : Code 2 0 → Option Policy
  | .emit .selecting _ => some .eager
  | .letNeed _ _ => some .need
  | .sequenceSigma (.nativeApply (.forceThunk _) _) _ => some .delayed
  | .sequenceSigma (.nativeApply (.emit .selecting _) _) _ => some .name
  | _ => none

def inspectClosed : Source → Option Policy
  | .nativeApply (.nativeApply (.nativeLambda (.nativeLambda f)) _) _ => inspect f
  | _ => none

theorem read_back (p : Policy) (c : Candidate) :
    inspect (body p) = some p ∧ inspectClosed (submit p c) = some p := by
  cases p <;> exact ⟨rfl, rfl⟩

theorem elaboration_injective : Function.Injective elaborate := by
  rintro ⟨p,c⟩ ⟨q,d⟩ h
  have eq : inspectClosed (submit p c) = inspectClosed (submit q d) :=
    congrArg (fun t => inspectClosed t.program) h
  rw [(read_back ..).2, (read_back ..).2] at eq
  exact Prod.ext (Option.some.inj eq) (congrArg Admitted.input h)

def recover (a : Admitted) : Request :=
  ((inspectClosed a.program).get (by
    obtain ⟨p,h⟩ := a.origin
    rw [h, (read_back ..).2]; rfl), a.input)

theorem recover_elaborate (q : Request) : recover (elaborate q) = q := by
  obtain ⟨p,c⟩ := q
  cases p <;> rfl

/-- In the fibre over any answer set, syntactic inspection recovers
exactly the submissions realizing it; there is no selection of an
arbitrary representative from the answer alone. -/
def realizers (s : Set Answer) :
    {q : Request // support q = s} ≃ {a : Admitted // predict a = s} where
  toFun q := ⟨elaborate q.val, (support_exact q.val).symm.trans q.property⟩
  invFun a := ⟨recover a.val, by
    obtain ⟨q, eq⟩ := program_onto a.val
    rw [← eq, recover_elaborate]
    exact (support_exact q).trans ((congrArg predict eq).trans a.property)⟩
  left_inv q := Subtype.ext (recover_elaborate q.val)
  right_inv a := by
    apply Subtype.ext
    change elaborate (recover a.val) = a.val
    obtain ⟨q, eq⟩ := program_onto a.val
    rw [← eq, recover_elaborate]

open FragmentwiseComputationalTrinity

/-- Constraints on open environments by substitution, including
weakening and repeated inputs. -/
def everywhere {X : Type} (P : X → Prop) : Constraint (yoneda.obj X) where
  holds a s := ∀ i : a.unop, P ((show a.unop ⟶ X from s) i)
  map_closed := by intro a b f s h i; exact h (f.unop i)

def shares (q : Request) := q.1 = .eager ∨ q.1 = .need

def diagonal : FragmentwiseComputationalTrinity.ComputationalTrinity.FragmentwiseComparison
    triangle where
  programFragment := everywhere shares
  logicFragment := everywhere fun a : Admitted => shares (recover a)
  spaceFragment := everywhere fun s : Set Answer => ∃ c, s = {some (reply c)}
  programLogicCompatible := by
    rintro a _ ⟨s,h,rfl⟩ i
    change shares (recover (elaborate _))
    rw [recover_elaborate]
    exact h i
  logicSpaceCompatible := by
    rintro a _ ⟨t,_,rfl⟩ i
    exact ⟨_, rfl⟩

/-- The diagonal constraint survives typed elaboration, but its
extensionalization by answer sets admits even independent requests. -/
theorem sharing_boundary :
    diagonal.programFragment.FibreClosed triangle.programToLogic ∧
    ¬ diagonal.programFragment.FibreClosed triangle.programToSpace := by
  constructor
  · intro a x y eq h i
    have e := congrArg (fun f : a.unop ⟶ Admitted => f i) eq
    exact Eq.mp (congrArg shares (elaboration_injective e)) (h i)
  · intro ok
    let ask (p : Policy) := TypeCat.ofHom (fun _ : Bool => (p, acceptedCandidate))
    have same : triangle.programToSpace.app (Opposite.op Bool) (ask .need) =
        triangle.programToSpace.app _ (ask .name) := by
      apply ConcreteCategory.hom_ext
      exact fun _ => (support_exact (.need, _)).trans (support_exact (.name, _)).symm
    have bad : shares (.name, acceptedCandidate) :=
      ok _ _ _ same (fun _ => Or.inr rfl) false
    cases bad <;> contradiction

section ContextExtension

open Mettapedia.TypeTheory.SetFamilyComprehensionMap
open Mettapedia.GSLT.Core.ContextualLadder Mettapedia.TypeTheory.CwfTermJointObservation

variable {Γ Δ : Type}
abbrev submissions (s : Γ → Set Answer) (i : Γ) := {q : Request // support q = s i}
abbrev derivations (s : Γ → Set Answer) (i : Γ) := {a : Admitted // predict a = s i}

/-- Change of representation over an arbitrary varying requirement.
The selected arguments, not just existence of a section, are preserved. -/
def display (s : Γ → Set Answer) :
    (⟨submissions s⟩ : TypeOver familiesCwf Γ) ≅
    (⟨derivations s⟩ : TypeOver familiesCwf Γ) :=
  displayIso (fun i => realizers (s i))

def pull {X : Γ → Type} (σ : Δ → Γ) : Sigma (X ∘ σ) → Sigma X
  | ⟨i,x⟩ => ⟨σ i,x⟩

theorem display_subst (s : Γ → Set Answer) (σ : Δ → Γ)
    (t : Sigma (submissions (s ∘ σ))) :
    pull (X := derivations s) σ ((display (s ∘ σ)).hom.substitution t) =
      (display s).hom.substitution (pull (X := submissions s) σ t) := by
  obtain ⟨i,q⟩ := t
  rfl

theorem loses_witness (c : Candidate) :
    ¬ Subsingleton (derivations (fun _ : Bool => support (.need,c)) true) := by
  intro unique
  let e := realizers (support (.need,c))
  let x : {q // support q = support (.need,c)} := ⟨(.need,c),rfl⟩
  let y : {q // support q = support (.need,c)} :=
    ⟨(.eager,c),(support_exact (.eager,c)).trans (support_exact (.need,c)).symm⟩
  have mismatch : Policy.need = Policy.eager :=
    congrArg (fun q => q.val.1) (e.injective (unique.elim (e x) (e y)))
  contradiction

end ContextExtension

end Mettapedia.Languages.MeTTa.PrimeComparisons.ProviderSemantics
