module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RoundsReading
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Euclidean descent in the bounded worker

At zero the result is the second operand. In the successor case
the smaller bound indexes the proof for the actual remainder.
The two premises use that same proof term.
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

namespace EuclidReading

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

open LoopTerms (scopeAt useOne useTwo useThree)
open LoopInputs (x₀ x₁ x₂ x₃ x₄ fiveAt old)
open LoopJudgments (rounds roundsAt)
open RelationReading (test testAt)
open Arithmetic (Operation)
open Returned (fieldAt)
open IterationReading (opAt)

open LoopInputs (fourAt shiftTwo old_succ old_zero)
open RoundsReading (callAt)
open ResidueReading (modOp)

section
variable (τ : Parameter [] → Ty H V)
def gcdOp : T B Ω operation := .op (.inl ⟨.declared ⟨.inl (operation% "Gcd"),τ⟩,rfl⟩) .nil

def operand (next : Bool) (S Z x : T B Ω expr) := if next then appAt τ S x else Z

def initialAt (g S Z : T B (scopeAt 3 Ω) expr) :=
  callAt τ g (appAt τ S x₁) Z x₂ x₀

def diffAt (r S : T B (scopeAt 4 Ω) expr) :=
  appAt τ (appAt τ r x₃) (appAt τ S x₁)

def currentAt (g S : T B (scopeAt 4 Ω) expr) :=
  callAt τ g (appAt τ S x₂) (appAt τ S x₁) x₃ x₀

def nextAt (g r S c : T B (scopeAt 4 Ω) expr) :=
  callAt τ g x₂ (diffAt τ r S) (appAt τ S x₁) c
end

abbrev pair (hs : Facts Judged B Ω) (N : T B Ω expr) := inside (inside hs N) (under N)
abbrev triple (hs : Facts Judged B Ω) (N : T B Ω expr) := inside (pair hs N) (underN 2 N)

abbrev secondType (next : Bool) (S Z : T B Ω expr) (Q : T B (scopeAt 2 Ω) expr) :=
  useTwo 2 Q (appAt noSorts (underN 2 S) x₀) (operand noSorts next (underN 2 S) (underN 2 Z) x₁)

abbrev thirdType (S : T B Ω expr) (Q : T B (scopeAt 2 Ω) expr) :=
  useTwo 3 Q (appAt noSorts (underN 3 S) x₁) (appAt noSorts (underN 3 S) x₀)

abbrev second (hs : Facts Judged B Ω) (next : Bool) (N S Z : T B Ω expr) (Q : T B (scopeAt 2 Ω) expr) :=
  inside (pair hs N) (secondType next S Z Q)

abbrev third (hs : Facts Judged B Ω) (N S : T B Ω expr) (Q : T B (scopeAt 2 Ω) expr) :=
  inside (triple hs N) (thirdType S Q)

abbrev up (n : Nat) (x : T B Ω expr) := writtenUnder (List.replicate n expr) x

def afterPair (τ : Parameter [] → Ty H V) (hs : Facts Judged B Ω) (next : Bool)
    (N S Z : T B Ω expr) (Q : T B (scopeAt 2 Ω) expr) :=
  bindsAt τ x₀ (useTwo 3 Q (appAt τ (up 3 S) x₁) (operand τ next (up 3 S) (up 3 Z) x₂)) ::
    bindsAt τ x₁ (up 3 N) :: bindsAt τ x₂ (up 3 N) :: old 3 hs

def afterTriple (τ : Parameter [] → Ty H V) (hs : Facts Judged B Ω)
    (N S : T B Ω expr) (Q : T B (scopeAt 2 Ω) expr) :=
  bindsAt τ x₀ (useTwo 4 Q (appAt τ (up 4 S) x₂) (appAt τ (up 4 S) x₁)) ::
    bindsAt τ x₁ (up 4 N) :: bindsAt τ x₂ (up 4 N) :: bindsAt τ x₃ (up 4 N) :: old 4 hs

theorem written_pair (τ : Parameter [] → Ty H V) (hs : Facts Judged B Ω) (next : Bool)
    (N S Z : T B Ω expr) (Q : T B (scopeAt 2 Ω) expr) :
    afterPair τ hs next N S Z Q = second hs next N S Z Q := by
  rw [afterPair,sorts_none τ]
  simp only [up,writtenUnder_replicate]
  have change : useTwo 3 Q (appAt noSorts (underN 3 S) x₁)
      (operand noSorts next (underN 3 S) (underN 3 Z) x₂) = under (secondType next S Z Q) := by
    cases next
    · exact shiftTwo 2 Q (appAt noSorts (underN 2 S) x₀) (underN 2 Z)
    · exact shiftTwo 2 Q (appAt noSorts (underN 2 S) x₀) (appAt noSorts (underN 2 S) x₁)
  rw [change,old_succ,old_succ,old_succ,old_zero]
  rfl

theorem written_triple (τ : Parameter [] → Ty H V) (hs : Facts Judged B Ω)
    (N S : T B Ω expr) (Q : T B (scopeAt 2 Ω) expr) :
    afterTriple τ hs N S Q = third hs N S Q := by
  rw [afterTriple,sorts_none τ]
  simp only [up,writtenUnder_replicate]
  have change : useTwo 4 Q (appAt noSorts (underN 4 S) x₂) (appAt noSorts (underN 4 S) x₁) =
      under (thirdType S Q) :=
    shiftTwo 3 Q (appAt noSorts (underN 3 S) x₁) (appAt noSorts (underN 3 S) x₀)
  rw [change,old_succ,old_succ,old_succ,old_succ,old_zero]
  rfl

def sites : List Nat := evaluated% [names.idxOf "Euclid"]

def clause : ProjectionInputs.Rule sites :=
  let E := scope (names := []) [("h",head),("f",expr),("g",expr),("r",expr),("N",expr),("Z",expr),
    ("S",expr),("Q",.arrow expr (.arrow expr expr)),("c",.arrow expr (.arrow expr (.arrow expr (.arrow expr expr))))]
    [("Q",2),("Q",2),("Q",2),("c",4),("c",4),("Q",2),("c",4),
      ("h",0),("f",0),("g",0),("r",0),("N",0),("Z",0),("S",0),("Q",0),("c",0)]
  let h : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 9))) .nil
  let f : T (unknowns E) [] expr := .op (.inr (.mk (1 : Fin 9))) .nil
  let g {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (2 : Fin 9))) .nil
  let r {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (3 : Fin 9))) .nil
  let N {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (4 : Fin 9))) .nil
  let Z {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (5 : Fin 9))) .nil
  let S {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (6 : Fin 9))) .nil
  let Q {Γ} (x y : T (unknowns E) Γ expr) : T (unknowns E) Γ expr :=
    .op (.inr (.mk (7 : Fin 9))) (.cons x (.cons y .nil))
  let c : T (unknowns E) (scopeAt 4 []) expr :=
    .op (.inr (.mk (8 : Fin 9))) (.cons (bs := []) x₃ (.cons (bs := []) x₂
      (.cons (bs := []) x₁ (.cons (bs := []) x₀ .nil))))
  let first := [bindsAt noSorts x₀ (Q (appAt noSorts S x₁) Z),bindsAt noSorts x₁ N,
    bindsAt noSorts (x₂ (Ω := [])) N]
  let later := [bindsAt noSorts x₀ (Q (appAt noSorts S x₂) (appAt noSorts S x₁)),bindsAt noSorts x₁ N,
    bindsAt noSorts x₂ N,bindsAt noSorts (x₃ (Ω := [])) N]
  .mk [] E ([premise [] (numeralsAt noSorts h N Z S),
    premise [] (computesAt noSorts h (modOp noSorts) r),
    premise [] (rounds h f g (Q x₁ x₀)),
    .claim ⟨[expr,expr,expr],first,convert (initialAt noSorts g S Z) x₂ N⟩,
    .claim ⟨[expr,expr,expr,expr],later,convert c c (Q x₂ (diffAt noSorts r S))⟩,
    .claim ⟨[expr,expr,expr,expr],later,convert (currentAt noSorts g S) (nextAt noSorts g r S c) N⟩],
    computesAt noSorts h (gcdOp noSorts) f)

theorem read : readings (withRules logicText (part logicText.rules sites)) = .ok [clause] := by
  kernel_reflexivity

private theorem six {α : Type} {P : α → Prop} {a b c d e f : α} :
    (∀ p ∈ [a,b,c,d,e,f], P p) ↔ P a ∧ P b ∧ P c ∧ P d ∧ P e ∧ P f := by simp

variable [DecidableEq V] {C : GuardedPremises.Interpretation B} {D : Predicate B}

set_option maxHeartbeats 1500000 in
theorem use (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V) (θ : Given clause σ B Ω) :
    let h : T B Ω head := kernel! θ (0 : Fin 9)
    let f : T B Ω expr := kernel! θ (1 : Fin 9)
    let g : T B Ω expr := kernel! θ (2 : Fin 9)
    let r : T B Ω expr := kernel! θ (3 : Fin 9)
    let N : T B Ω expr := kernel! θ (4 : Fin 9)
    let Z : T B Ω expr := kernel! θ (5 : Fin 9)
    let S : T B Ω expr := kernel! θ (6 : Fin 9)
    let Q : T B (scopeAt 2 Ω) expr := kernel! θ (7 : Fin 9)
    let C₀ : T B (scopeAt 4 Ω) expr := kernel! θ (8 : Fin 9)
    let c := fourAt C₀
    Goes C D hs clause σ θ ↔
      (D ⟨Ω,hs,numeralsAt noSorts h N Z S⟩ ∧
       D ⟨Ω,hs,computesAt noSorts h Operation.mod.term r⟩ ∧
       D ⟨Ω,hs,rounds h f g (swapFirst Q)⟩ ∧
       D ⟨scopeAt 3 Ω,second hs false N S Z Q,
         convert (initialAt noSorts (underN 3 g) (underN 3 S) (underN 3 Z)) x₂ (underN 3 N)⟩ ∧
       D ⟨scopeAt 4 Ω,third hs N S Q,
         convert c c (useTwo 4 Q x₂ (diffAt noSorts (underN 4 r) (underN 4 S)))⟩ ∧
       D ⟨scopeAt 4 Ω,third hs N S Q,convert (currentAt noSorts (underN 4 g) (underN 4 S))
         (nextAt noSorts (underN 4 g) (underN 4 r) (underN 4 S) c) (underN 4 N)⟩ →
       D ⟨Ω,hs,computesAt noSorts h Operation.gcd.term f⟩) := by
  intro h f g r N Z S Q C₀ c
  refine imp_congr (six.trans
    (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))))))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω,writtenHyps hs,numeralsAt (image σ) (written h) (written N) (written Z) (written S)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨Ω,writtenHyps hs,computesAt (image σ) (written h) (modOp (image σ)) (written r)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq];rfl)
  · exact .trans (b := ⟨Ω,writtenHyps hs,roundsAt (image σ) (written h) (written f) (written g)
        (useTwo 2 Q x₁ x₀)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq,LoopTerms.pair_base])
  · exact .trans (b := ⟨scopeAt 3 Ω,afterPair (image σ) hs false N S Z Q,
      convertAt (image σ) (initialAt (image σ) (up 3 g) (up 3 S) (up 3 Z)) x₂ (up 3 N)⟩)
      (by kernel_rfl) (by simp only [written_pair,sorts_none (image σ),up,writtenUnder_replicate])
  · exact .trans (b := ⟨scopeAt 4 Ω,afterTriple (image σ) hs N S Q,
      convertAt (image σ) c c (useTwo 4 Q x₂ (diffAt (image σ) (up 4 r) (up 4 S)))⟩)
      (by kernel_rfl) (by simp only [written_triple,sorts_none (image σ),up,writtenUnder_replicate])
  · exact .trans (b := ⟨scopeAt 4 Ω,afterTriple (image σ) hs N S Q,
      convertAt (image σ) (currentAt (image σ) (up 4 g) (up 4 S))
        (nextAt (image σ) (up 4 g) (up 4 r) (up 4 S) c) (up 4 N)⟩)
      (by kernel_rfl) (by simp only [written_triple,sorts_none (image σ),up,writtenUnder_replicate])
  · exact .trans (b := computesAt (image σ) (written h) (gcdOp (image σ)) (written f))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq];rfl)

end
end EuclidReading
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
