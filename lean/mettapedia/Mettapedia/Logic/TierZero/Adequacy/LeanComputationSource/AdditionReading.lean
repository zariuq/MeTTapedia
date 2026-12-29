module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NumericReading
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.QuotientMembers
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The two open equations authorizing addition

The second equation has two nested binders. Its older variable still denotes the first argument when the second enters scope.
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

namespace AdditionReading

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
open UnseenValues (head convert convertAt)
open Arithmetic (operation)
open AppliedFamily (appAt)
open NumericReading (numeralsAt computesAt)
open Elimination (inside bindsAt)
open QuotientMembers (writtenUnder underN writtenUnder_replicate)

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}

noncomputable section

section
variable (τ : Parameter [] → Ty H V)
def addAt : T B Ω operation := .op (.inl ⟨.declared ⟨.inl (operation% "Add"),τ⟩,rfl⟩) .nil

def startAt (f z N : T B (expr::Ω) expr) : J B (expr::Ω) :=
  convertAt τ (appAt τ (appAt τ f (.var .zero)) z) (.var .zero) N

def stepAt (f s N : T B (expr::expr::Ω) expr) : J B (expr::expr::Ω) :=
  let x : T B (expr::expr::Ω) expr := .var (.succ .zero)
  let y : T B (expr::expr::Ω) expr := .var .zero
  convertAt τ (appAt τ (appAt τ f x) (appAt τ s y))
    (appAt τ s (appAt τ (appAt τ f x) y)) N
end

abbrev start (f z N : T B Ω expr) := startAt noSorts (under f) (under z) (under N)
abbrev step (f s N : T B Ω expr) :=
  stepAt noSorts (under (under f)) (under (under s)) (under (under N))

def sites : List Nat := evaluated% [names.idxOf "Addition"]

def clause : ProjectionInputs.Rule sites :=
  let E := scope (names := []) [("h",head),("f",expr),("N",expr),("Z",expr),("S",expr)]
    [("h",0),("f",0),("N",0),("Z",0),("S",0)]
  let h : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 5))) .nil
  let f {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (1 : Fin 5))) .nil
  let N {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (2 : Fin 5))) .nil
  let Z {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (3 : Fin 5))) .nil
  let S {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (4 : Fin 5))) .nil
  .mk [] E ([premise [] (numeralsAt noSorts h N Z S),
    .claim ⟨[expr],[bindsAt noSorts (.var .zero) N],startAt noSorts f Z N⟩,
    .claim ⟨[expr,expr],[bindsAt noSorts (.var .zero) N,bindsAt noSorts (.var (.succ .zero)) N],
      stepAt noSorts f S N⟩],computesAt noSorts h (addAt noSorts) f)

theorem read :
    readings (withRules logicText (part logicText.rules sites)) = .ok [clause] := by
  kernel_reflexivity

theorem under_two {k : Ty H V} (t : T B Ω k) :
    writtenUnder [expr,expr] t = under (under t) :=
  writtenUnder_replicate 2 t

def twice (hs : Facts Judged B Ω) :=
  hs.map (·.weaken [expr,expr])

theorem twice_eq (hs : Facts Judged B Ω) :
    twice hs = FamilyFormation.below expr (FamilyFormation.below expr hs) := by
  unfold twice FamilyFormation.below
  simp only [List.map_map]
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_apply,HypotheticalJudgments.JudgmentAt.weaken,renameArgs_comp]
  rfl
variable [DecidableEq V] {C : GuardedPremises.Interpretation B} {D : Predicate B}

theorem use (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V) (θ : Given clause σ B Ω) :
    let h : T B Ω head := kernel! θ (0 : Fin 5)
    let f : T B Ω expr := kernel! θ (1 : Fin 5)
    let N : T B Ω expr := kernel! θ (2 : Fin 5)
    let Z : T B Ω expr := kernel! θ (3 : Fin 5)
    let S : T B Ω expr := kernel! θ (4 : Fin 5)
    Goes C D hs clause σ θ ↔
      (D ⟨Ω,hs,numeralsAt noSorts h N Z S⟩ ∧
        D ⟨expr::Ω,inside hs N,start f Z N⟩ ∧
        D ⟨expr::expr::Ω,inside (inside hs N) (under N),step f S N⟩ →
        D ⟨Ω,hs,computesAt noSorts h (addAt noSorts) f⟩) := by
  intro h f N Z S
  refine imp_congr (forall_three.trans (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_))))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω,writtenHyps hs,numeralsAt (image σ) (written h) (written N) (written Z) (written S)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨expr::Ω,
      bindsAt (image σ) (.var .zero) (writtenBelow expr N) :: FamilyFormation.below expr hs,
      startAt (image σ) (writtenBelow expr f) (writtenBelow expr Z) (writtenBelow expr N)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenBelow_eq]; rfl)
  · exact .trans (b := ⟨expr::expr::Ω,
      bindsAt (image σ) (.var .zero) (writtenUnder [expr,expr] N) ::
      bindsAt (image σ) (.var (.succ .zero)) (writtenUnder [expr,expr] N) :: twice hs,
      stepAt (image σ) (writtenUnder [expr,expr] f) (writtenUnder [expr,expr] S)
        (writtenUnder [expr,expr] N)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),under_two,twice_eq]; rfl)
  · exact .trans (b := computesAt (image σ) (written h) (addAt (image σ)) (written f))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq])

private def five {P : Fin 5 → Type} (a : P 0) (b : P 1) (c : P 2) (d : P 3)
    (e : P 4) : ∀ i, P i := fun | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e

theorem addition {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Ω}
    {h : T B Ω head} {f N Z S : T B Ω expr}
    (family : From A ⟨Ω,hs,numeralsAt noSorts h N Z S⟩)
    (base : From A ⟨expr::Ω,inside hs N,start f Z N⟩)
    (next : From A ⟨expr::expr::Ω,inside (inside hs N) (under N),step f S N⟩) :
    From A ⟨Ω,hs,computesAt noSorts h (addAt noSorts) f⟩ := by
  obtain ⟨I⟩ := exists_interpretation B
  have hold := LocalBinding.included (D := From A) read (by kernel_reflexivity)
    (pageOf logicText).derivesBy_closed I clause List.mem_cons_self
  exact (use hs noSorts (five (kernel! h) (kernel! f) (kernel! N) (kernel! Z) (kernel! S))).mp
    (hold _ _ _ hs) ⟨family,base,next⟩

end

end AdditionReading
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
