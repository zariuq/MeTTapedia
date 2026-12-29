module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LoopInputs
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RelationReading
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The repeated subtraction inference

The same bound family occurs in the worker signature, the
initial call, the hypotheses of both inner branches, and the proof
argument supplied at the recursive call. In the last occurrence the
bound is smaller and the dividend has changed.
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

namespace RepetitionReading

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
open LoopJudgments (takes takesAt)
open RelationReading (test testAt)
open Arithmetic (Operation)
open Returned (fieldAt)
open IterationReading (opAt)

section
variable (τ : Parameter [] → Ty H V)

def signatureAt (N : T B Ω expr) (P : T B (expr :: Ω) expr)
    (N₂ : T B (scopeAt 2 Ω) expr) (N₃ : T B (scopeAt 3 Ω) expr) (Q : T B (scopeAt 4 Ω) expr)
    (N₅ : T B (scopeAt 5 Ω) expr) :=
  fieldAt τ N (fieldAt τ P (fieldAt τ N₂ (fieldAt τ N₃ (fieldAt τ Q N₅))))

def entryAt (e S Z answer R : T B (scopeAt 2 Ω) expr) :=
  convertAt τ (appAt τ (appAt τ e (appAt τ S Z)) x₁) answer R

def testAtStep (e answer R : T B (scopeAt 5 Ω) expr) :=
  convertAt τ (appAt τ (appAt τ e x₄) x₃) answer R

def applyAt (g y p n x q : T B Ω expr) :=
  appAt τ (appAt τ (appAt τ (appAt τ (appAt τ g y) p) n) x) q

def wrapperAt (f : T B (scopeAt 2 Ω) expr) := appAt τ (appAt τ f x₀) x₁

def initialAt (g a S b : T B (scopeAt 2 Ω) expr) :=
  applyAt τ g x₁ a (appAt τ S x₀) x₀ b

def currentAt (g S : T B (scopeAt 5 Ω) expr) := applyAt τ g x₄ x₂ (appAt τ S x₁) x₃ x₀

def diffAt (u : T B (scopeAt 5 Ω) expr) := appAt τ (appAt τ u x₃) x₄

def recurseAt (g u c : T B (scopeAt 5 Ω) expr) := applyAt τ g x₄ x₂ x₁ (diffAt τ u) c
end

def sites : List Nat := evaluated% [names.idxOf "Repetition"]

def clause : ProjectionInputs.Rule sites :=
  let E := scope (names := []) [("h",head),("f",expr),("W",.arrow expr expr),("K",.arrow expr expr),
    ("g",expr),("e",expr),("u",expr),("N",expr),("Z",expr),("S",expr),("B",expr),("T",expr),("F",expr),
    ("P",.arrow expr expr),("Q",.arrow expr (.arrow expr (.arrow expr expr))),
    ("a",.arrow expr (.arrow expr expr)),("b",.arrow expr (.arrow expr expr)),
    ("c",.arrow expr (.arrow expr (.arrow expr (.arrow expr (.arrow expr expr)))))]
    [("P",1),("Q",3),("W",1),("a",2),("a",2),("P",1),("b",2),("b",2),("Q",3),("a",2),("b",2),
      ("P",1),("Q",3),("W",1),("c",5),("c",5),("Q",3),("K",1),("c",5),("W",1),("K",1),
      ("h",0),("f",0),("W",0),("K",0),("g",0),("e",0),("u",0),("N",0),("Z",0),("S",0),
      ("B",0),("T",0),("F",0),("P",0),("Q",0),("a",0),("b",0),("c",0)]
  let h : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 18))) .nil
  let f {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (1 : Fin 18))) .nil
  let W {Γ} (x : T (unknowns E) Γ expr) : T (unknowns E) Γ expr :=
    .op (.inr (.mk (2 : Fin 18))) (.cons x .nil)
  let K {Γ} (x : T (unknowns E) Γ expr) : T (unknowns E) Γ expr :=
    .op (.inr (.mk (3 : Fin 18))) (.cons x .nil)
  let g {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (4 : Fin 18))) .nil
  let e {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (5 : Fin 18))) .nil
  let u {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (6 : Fin 18))) .nil
  let N {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (7 : Fin 18))) .nil
  let Z {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (8 : Fin 18))) .nil
  let S {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (9 : Fin 18))) .nil
  let R {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (10 : Fin 18))) .nil
  let yes {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (11 : Fin 18))) .nil
  let no {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (12 : Fin 18))) .nil
  let P {Γ} (x : T (unknowns E) Γ expr) : T (unknowns E) Γ expr :=
    .op (.inr (.mk (13 : Fin 18))) (.cons x .nil)
  let Q {Γ} (x y z : T (unknowns E) Γ expr) : T (unknowns E) Γ expr :=
    .op (.inr (.mk (14 : Fin 18))) (.cons x (.cons y (.cons z .nil)))
  let a : T (unknowns E) (scopeAt 2 []) expr :=
    .op (.inr (.mk (15 : Fin 18))) (.cons (bs := []) x₁ (.cons (bs := []) x₀ .nil))
  let b : T (unknowns E) (scopeAt 2 []) expr :=
    .op (.inr (.mk (16 : Fin 18))) (.cons (bs := []) x₁ (.cons (bs := []) x₀ .nil))
  let c : T (unknowns E) (scopeAt 5 []) expr :=
    .op (.inr (.mk (17 : Fin 18))) (.cons (bs := []) x₄ (.cons (bs := []) x₃ (.cons (bs := []) x₂ (.cons (bs := []) x₁ (.cons (bs := []) x₀ .nil)))))
  let beginWith (w : T (unknowns E) (scopeAt 2 []) expr) :=
    [entryAt noSorts e S Z w R,bindsAt noSorts x₀ N,bindsAt noSorts x₁ N]
  let continueWith (w : T (unknowns E) (scopeAt 5 []) expr) :=
    [testAtStep noSorts e w R,bindsAt noSorts x₀ (Q x₄ (appAt noSorts S x₁) x₃),
      bindsAt noSorts x₁ N,bindsAt noSorts x₂ (P x₄),bindsAt noSorts x₃ N,bindsAt noSorts x₄ N]
  .mk [] E ([premise [] (numeralsAt noSorts h N Z S),
    premise [] (computesAt noSorts h (test .atMost R yes no) e),
    premise [] (computesAt noSorts h (opAt noSorts .sub) u),
    premise [] (convert g g (signatureAt noSorts N (P x₀) N N (Q x₃ x₁ x₀) N)),
    .claim ⟨[expr,expr],beginWith no,convert (wrapperAt noSorts f) (W x₀) N⟩,
    .claim ⟨[expr,expr],beginWith yes,convert a a (P x₁)⟩,
    .claim ⟨[expr,expr],beginWith yes,convert b b (Q x₁ (appAt noSorts S x₀) x₀)⟩,
    .claim ⟨[expr,expr],beginWith yes,convert (wrapperAt noSorts f) (initialAt noSorts g a S b) N⟩,
    .claim ⟨[expr,expr,expr,expr,expr],continueWith no,convert (currentAt noSorts g S) (W x₃) N⟩,
    .claim ⟨[expr,expr,expr,expr,expr],continueWith yes,convert c c (Q x₄ x₁ (diffAt noSorts u))⟩,
    .claim ⟨[expr,expr,expr,expr,expr],continueWith yes,convert (currentAt noSorts g S)
      (K (recurseAt noSorts g u c)) N⟩],
    takes h f (W x₀) (K x₀))

set_option maxHeartbeats 1500000 in
theorem read : readings (withRules logicText (part logicText.rules sites)) = .ok [clause] := by
  kernel_reflexivity

end
end RepetitionReading
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
