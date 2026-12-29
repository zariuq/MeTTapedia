module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EuclidReading
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ChosenBit
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The binary-digits method in the written logic

The three choices are read in the order false/true, true/false,
true/true. The zero cases supply different pairs to the operator.
In the last branch the same earlier result is supplied twice to
addition, and the bound proof uses the half of the first operand.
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

namespace HalvesReading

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

open Arithmetic (bit digitwiseTerm)
open LoopJudgments (chosen chosenAt)
open IterationReading (helperAt)
open AdditionReading (addAt)
open EuclidReading (initialAt)

section
variable (τ : Parameter [] → Ty H V)
def digitsAt (i j k : T B Ω bit) : T B Ω operation :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Digitwise"),τ⟩,rfl⟩) (.cons i (.cons j (.cons k .nil)))

def binaryAt (f a b : T B Ω expr) := appAt τ (appAt τ f a) b
def selectAt (c v x y : T B Ω expr) := appAt τ (binaryAt τ c v x) y

def highAt (d S Z : T B (expr :: Ω) expr) :=
  binaryAt τ d (appAt τ S x₀) (appAt τ S (appAt τ S Z))

def lowAt (e m S Z : T B (expr :: Ω) expr) :=
  binaryAt τ e (highAt τ m S Z) (appAt τ S Z)

def rightAt (g S Z : T B (scopeAt 3 Ω) expr) :=
  callAt τ g (appAt τ S x₁) (appAt τ S x₂) Z x₀

def bothAt (g S : T B (scopeAt 4 Ω) expr) :=
  callAt τ g (appAt τ S x₂) (appAt τ S x₃) (appAt τ S x₀) x₁

def resultAt (c t S u a b r : T B Ω expr) :=
  let twice := binaryAt τ u r r
  selectAt τ c (binaryAt τ t a b) (appAt τ S twice) twice
end

def sites : List Nat := evaluated% [names.idxOf "Halves"]

set_option maxHeartbeats 1500000 in
def clause : ProjectionInputs.Rule sites :=
  let E := scope (names := []) [("h",head),("f",expr),("g",expr),("e",expr),("d",expr),("m",expr),
    ("u",expr),("t",expr),("c",expr),("i",bit),("j",bit),("k",bit),("I",expr),("J",expr),("K",expr),
    ("N",expr),("Z",expr),("S",expr),("B",expr),("T",expr),("F",expr),
    ("Q",.arrow expr (.arrow expr expr)),("E",.arrow expr expr),("H",.arrow expr expr),
    ("p",.arrow expr (.arrow expr (.arrow expr (.arrow expr expr)))),
    ("r",.arrow expr (.arrow expr (.arrow expr (.arrow expr expr))))]
    [("Q",2),("E",1),("H",1),("Q",2),("Q",2),("p",4),("p",4),("Q",2),("H",1),
      ("r",4),("H",1),("H",1),("p",4),("E",1),("E",1),("r",4),("r",4),("r",4),("r",4),
      ("h",0),("f",0),("g",0),("e",0),("d",0),("m",0),("u",0),("t",0),("c",0),
      ("i",0),("j",0),("k",0),("I",0),("J",0),("K",0),("N",0),("Z",0),("S",0),
      ("B",0),("T",0),("F",0),("Q",0),("E",0),("H",0),("p",0),("r",0)]
  let h : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 26))) .nil
  let f : T (unknowns E) [] expr := .op (.inr (.mk (1 : Fin 26))) .nil
  let g {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (2 : Fin 26))) .nil
  let e {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (3 : Fin 26))) .nil
  let d {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (4 : Fin 26))) .nil
  let m {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (5 : Fin 26))) .nil
  let u {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (6 : Fin 26))) .nil
  let t {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (7 : Fin 26))) .nil
  let c {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (8 : Fin 26))) .nil
  let i : T (unknowns E) [] bit := .op (.inr (.mk (9 : Fin 26))) .nil
  let j : T (unknowns E) [] bit := .op (.inr (.mk (10 : Fin 26))) .nil
  let k : T (unknowns E) [] bit := .op (.inr (.mk (11 : Fin 26))) .nil
  let I : T (unknowns E) [] expr := .op (.inr (.mk (12 : Fin 26))) .nil
  let J : T (unknowns E) [] expr := .op (.inr (.mk (13 : Fin 26))) .nil
  let K : T (unknowns E) [] expr := .op (.inr (.mk (14 : Fin 26))) .nil
  let N {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (15 : Fin 26))) .nil
  let Z {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (16 : Fin 26))) .nil
  let S {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (17 : Fin 26))) .nil
  let R {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (18 : Fin 26))) .nil
  let yes {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (19 : Fin 26))) .nil
  let no {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (20 : Fin 26))) .nil
  let Q {Γ} (x y : T (unknowns E) Γ expr) : T (unknowns E) Γ expr :=
    .op (.inr (.mk (21 : Fin 26))) (.cons x (.cons y .nil))
  let low {Γ} (x : T (unknowns E) Γ expr) : T (unknowns E) Γ expr :=
    .op (.inr (.mk (22 : Fin 26))) (.cons x .nil)
  let high {Γ} (x : T (unknowns E) Γ expr) : T (unknowns E) Γ expr :=
    .op (.inr (.mk (23 : Fin 26))) (.cons x .nil)
  let p : T (unknowns E) (scopeAt 4 []) expr :=
    .op (.inr (.mk (24 : Fin 26))) (.cons (bs := []) x₃ (.cons (bs := []) x₂
      (.cons (bs := []) x₁ (.cons (bs := []) x₀ .nil))))
  let r : T (unknowns E) (scopeAt 4 []) expr :=
    .op (.inr (.mk (25 : Fin 26))) (.cons (bs := []) x₃ (.cons (bs := []) x₂
      (.cons (bs := []) x₁ (.cons (bs := []) x₀ .nil))))
  let both := [bindsAt noSorts x₀ N,bindsAt noSorts (x₁ (Ω := [])) N]
  let withProof (operand : T (unknowns E) (scopeAt 3 []) expr) :=
    [bindsAt noSorts x₀ (Q (appAt noSorts S x₁) operand),bindsAt noSorts x₁ N,bindsAt noSorts x₂ N]
  let last := [bindsAt noSorts x₀ N,bindsAt noSorts x₁ (Q (appAt noSorts S x₂) (appAt noSorts S x₃)),
    bindsAt noSorts x₂ N,bindsAt noSorts (x₃ (Ω := [])) N]
  .mk [] E ([premise [] (numeralsAt noSorts h N Z S),
    premise [] (computesAt noSorts h (test .equal R yes no) e),
    premise [] (computesAt noSorts h (helperAt noSorts .right) d),
    premise [] (computesAt noSorts h (modOp noSorts) m),
    premise [] (computesAt noSorts h (addAt noSorts) u),
    premise [] (rounds h f g (Q x₁ x₀)),
    premise [] (convert (binaryAt noSorts t no no) no R),
    premise [] (chosen i yes no I),premise [] (convert (binaryAt noSorts t no yes) I R),
    premise [] (chosen j yes no J),premise [] (convert (binaryAt noSorts t yes no) J R),
    premise [] (chosen k yes no K),premise [] (convert (binaryAt noSorts t yes yes) K R),
    .claim ⟨[expr],[bindsAt noSorts x₀ N],convert (low x₀) (lowAt noSorts e m S Z) R⟩,
    .claim ⟨[expr],[bindsAt noSorts x₀ N],convert (high x₀) (highAt noSorts d S Z) N⟩,
    .claim ⟨[expr,expr],both,convert (selectAt noSorts c yes x₁ x₀) x₁ N⟩,
    .claim ⟨[expr,expr],both,convert (selectAt noSorts c no x₁ x₀) x₀ N⟩,
    .claim ⟨[expr,expr,expr],withProof Z,convert (initialAt noSorts g S Z)
      (selectAt noSorts c (binaryAt noSorts t no yes) x₂ Z) N⟩,
    .claim ⟨[expr,expr,expr],withProof (appAt noSorts S x₂),convert (rightAt noSorts g S Z)
      (selectAt noSorts c (binaryAt noSorts t yes no) (appAt noSorts S x₂) Z) N⟩,
    .claim ⟨[expr,expr,expr,expr],last,convert p p (Q x₂ (high x₃))⟩,
    .claim ⟨[expr,expr,expr,expr],last,convert r (callAt noSorts g x₂ (high x₃) (high x₀) p) N⟩,
    .claim ⟨[expr,expr,expr,expr],last,convert (bothAt noSorts g S)
      (resultAt noSorts c t S u (low x₃) (low x₀) r) N⟩],
    computesAt noSorts h (digitsAt noSorts i j k) f)

set_option maxHeartbeats 1500000 in
theorem read : readings (withRules logicText (part logicText.rules sites)) = .ok [clause] := by
  kernel_reflexivity

end
end HalvesReading
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
