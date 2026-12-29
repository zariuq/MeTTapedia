module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LoopInputs
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RelationReading
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The bounded-rounds inference

The same bound appears in the type of the proof argument and the
initial worker call. The equation identifying that bound is conditional
on the equality test at two copies of the successor.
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

namespace RoundsReading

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

section
variable (τ : Parameter [] → Ty H V)
def signatureAt (N : T B Ω expr) (N₁ : T B (expr :: Ω) expr)
    (N₂ : T B (scopeAt 2 Ω) expr) (Q : T B (scopeAt 3 Ω) expr) (N₄ : T B (scopeAt 4 Ω) expr) :=
  fieldAt τ N (fieldAt τ N₁ (fieldAt τ N₂ (fieldAt τ Q N₄)))

def guardAt (e S w R : T B (expr::Ω) expr) :=
  let step := appAt τ S x₀
  convertAt τ (appAt τ (appAt τ e step) step) w R

def callAt (g n x y q : T B Ω expr) :=
  appAt τ (appAt τ (appAt τ (appAt τ g n) x) y) q

def wrapperAt (f : T B (scopeAt 2 Ω) expr) := appAt τ (appAt τ f x₁) x₀
end

abbrev signature (N : T B Ω expr) (Q : T B (scopeAt 2 Ω) expr) :=
  signatureAt noSorts N (under N) (underN 2 N) (under (swapFirst Q)) (underN 4 N)

abbrev branch (hs : Facts Judged B Ω) (N e S w R : T B Ω expr) :=
  guardAt noSorts (under e) (under S) (under w) (under R) :: inside hs N

def sites : List Nat := evaluated% [names.idxOf "Rounds"]

def clause : ProjectionInputs.Rule sites :=
  let E := scope (names := []) [("h",head),("f",expr),("g",expr),("e",expr),
    ("N",expr),("Z",expr),("S",expr),("B",expr),("T",expr),("F",expr),
    ("W",.arrow expr expr),("Q",.arrow expr (.arrow expr expr)),("a",.arrow expr (.arrow expr expr))]
    [("Q",2),("W",1),("a",2),("a",2),("Q",2),("W",1),("W",1),("a",2),("Q",2),("h",0),
      ("f",0),("g",0),("e",0),("N",0),("Z",0),("S",0),("B",0),("T",0),("F",0),("W",0),("Q",0),("a",0)]
  let h : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 13))) .nil
  let f {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (1 : Fin 13))) .nil
  let g {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (2 : Fin 13))) .nil
  let e {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (3 : Fin 13))) .nil
  let N {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (4 : Fin 13))) .nil
  let Z {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (5 : Fin 13))) .nil
  let S {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (6 : Fin 13))) .nil
  let R {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (7 : Fin 13))) .nil
  let yes {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (8 : Fin 13))) .nil
  let no : T (unknowns E) [] expr := .op (.inr (.mk (9 : Fin 13))) .nil
  let W {Γ} (x : T (unknowns E) Γ expr) : T (unknowns E) Γ expr :=
    .op (.inr (.mk (10 : Fin 13))) (.cons x .nil)
  let Q {Γ} (x y : T (unknowns E) Γ expr) : T (unknowns E) Γ expr :=
    .op (.inr (.mk (11 : Fin 13))) (.cons x (.cons y .nil))
  let a : T (unknowns E) (scopeAt 2 []) expr :=
    .op (.inr (.mk (12 : Fin 13))) (.cons (bs := []) x₁ (.cons (bs := []) x₀ .nil))
  .mk [] E ([premise [] (numeralsAt noSorts h N Z S),
    premise [] (computesAt noSorts h (test .equal R yes no) e),
    premise [] (convert g g (signatureAt noSorts N N N (Q x₂ x₁) N)),
    .claim ⟨[expr],[guardAt noSorts e S yes R,bindsAt noSorts x₀ N],
      convert (W x₀) (appAt noSorts S x₀) N⟩,
    .claim ⟨[expr,expr],[bindsAt noSorts x₀ N,bindsAt noSorts x₁ N],convert a a (Q (W x₁) x₁)⟩,
    .claim ⟨[expr,expr],[bindsAt noSorts x₀ N,bindsAt noSorts x₁ N],
      convert (wrapperAt noSorts f) (callAt noSorts g (W x₁) x₁ x₀ a) N⟩],
    rounds h f g (Q x₁ x₀))

theorem read : readings (withRules logicText (part logicText.rules sites)) = .ok [clause] := by
  kernel_reflexivity

private theorem six {α : Type} {P : α → Prop} {a b c d e f : α} :
    (∀ p ∈ [a,b,c,d,e,f], P p) ↔ P a ∧ P b ∧ P c ∧ P d ∧ P e ∧ P f := by simp

variable [DecidableEq V] {C : GuardedPremises.Interpretation B} {D : Predicate B}

open AdditionReading (twice twice_eq under_two)

omit [DecidableEq V] in
theorem older (W : T B (expr::Ω) expr) : useOne 2 W x₁ = under W :=
  underPair_first expr W

set_option maxHeartbeats 1500000 in
theorem use (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V) (θ : Given clause σ B Ω) :
    let h : T B Ω head := kernel! θ (0 : Fin 13)
    let f : T B Ω expr := kernel! θ (1 : Fin 13)
    let g : T B Ω expr := kernel! θ (2 : Fin 13)
    let e : T B Ω expr := kernel! θ (3 : Fin 13)
    let N : T B Ω expr := kernel! θ (4 : Fin 13)
    let Z : T B Ω expr := kernel! θ (5 : Fin 13)
    let S : T B Ω expr := kernel! θ (6 : Fin 13)
    let R : T B Ω expr := kernel! θ (7 : Fin 13)
    let yes : T B Ω expr := kernel! θ (8 : Fin 13)
    let no : T B Ω expr := kernel! θ (9 : Fin 13)
    let W : T B (expr::Ω) expr := kernel! θ (10 : Fin 13)
    let Q : T B (scopeAt 2 Ω) expr := kernel! θ (11 : Fin 13)
    let a : T B (scopeAt 2 Ω) expr := kernel! θ (12 : Fin 13)
    let p := useTwo 2 a x₁ x₀
    Goes C D hs clause σ θ ↔
      (D ⟨Ω,hs,numeralsAt noSorts h N Z S⟩ ∧
       D ⟨Ω,hs,computesAt noSorts h (test .equal R yes no) e⟩ ∧
       D ⟨Ω,hs,convert g g (signature N Q)⟩ ∧
       D ⟨expr::Ω,branch hs N e S yes R,convert W (appAt noSorts (under S) x₀) (under N)⟩ ∧
       D ⟨scopeAt 2 Ω,inside (inside hs N) (under N),convert p p (useTwo 2 Q (under W) x₁)⟩ ∧
       D ⟨scopeAt 2 Ω,inside (inside hs N) (under N),convert (wrapperAt noSorts (underN 2 f))
         (callAt noSorts (underN 2 g) (under W) x₁ x₀ p) (underN 2 N)⟩ →
       D ⟨Ω,hs,rounds h f g (swapFirst Q)⟩) := by
  intro h f g e N Z S R yes no W Q a p
  refine imp_congr (six.trans
    (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))))))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω,writtenHyps hs,numeralsAt (image σ) (written h) (written N) (written Z) (written S)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨Ω,writtenHyps hs,computesAt (image σ) (written h)
        (testAt (image σ) .equal (written R) (written yes) (written no)) (written e)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨Ω,writtenHyps hs,convertAt (image σ) (written g) (written g)
        (signatureAt (image σ) (written N) (writtenBelow expr N) (writtenUnder [expr,expr] N)
          (useTwo 3 Q x₂ x₁) (writtenUnder (List.replicate 4 expr) N))⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq,writtenBelow_eq,
        LoopTerms.under_pair,under_two,writtenUnder_replicate];rfl)
  · exact .trans (b := ⟨expr::Ω,guardAt (image σ) (writtenBelow expr e) (writtenBelow expr S)
        (writtenBelow expr yes) (writtenBelow expr R) :: bindsAt (image σ) x₀ (writtenBelow expr N) ::
        FamilyFormation.below expr hs,
      convertAt (image σ) (writtenAtVar W) (appAt (image σ) (writtenBelow expr S) x₀) (writtenBelow expr N)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenBelow_eq,writtenAtVar_eq];rfl)
  · exact .trans (b := ⟨scopeAt 2 Ω,bindsAt (image σ) x₀ (writtenUnder [expr,expr] N) ::
      bindsAt (image σ) x₁ (writtenUnder [expr,expr] N) :: twice hs,
      convertAt (image σ) p p (useTwo 2 Q (useOne 2 W x₁) x₁)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),older,under_two,twice_eq];rfl)
  · exact .trans (b := ⟨scopeAt 2 Ω,bindsAt (image σ) x₀ (writtenUnder [expr,expr] N) ::
      bindsAt (image σ) x₁ (writtenUnder [expr,expr] N) :: twice hs,
      convertAt (image σ) (wrapperAt (image σ) (writtenUnder [expr,expr] f))
        (callAt (image σ) (writtenUnder [expr,expr] g) (useOne 2 W x₁) x₁ x₀ p)
        (writtenUnder [expr,expr] N)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),older,under_two,twice_eq];rfl)
  · exact .trans (b := roundsAt (image σ) (written h) (written f) (written g) (useTwo 2 Q x₁ x₀))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,LoopTerms.pair_base])

end
end RoundsReading
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
