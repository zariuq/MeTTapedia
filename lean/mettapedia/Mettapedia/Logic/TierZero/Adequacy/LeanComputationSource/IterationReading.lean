module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.AdditionReading
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Arithmetic through a helper function

Subtraction, multiplication, exponentiation and both shifts differ in their auxiliary function, initial value and next expression. Their binding and context actions are the same.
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

namespace IterationReading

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
open Arithmetic (operation Operation)
open AppliedFamily (appAt)
open NumericReading (numeralsAt computesAt)
open Elimination (inside bindsAt)
open QuotientMembers (writtenUnder)
open AdditionReading (twice twice_eq under_two)

inductive Shape
  | sub | mul | pow | left | right

def Shape.helper : Shape → String
  | .sub => "p"
  | .mul => "a"
  | .pow | .left => "m"
  | .right => "d"

def Shape.operation : Shape → Operation
  | .sub => .sub
  | .mul => .mul
  | .pow => .pow
  | .left => .shiftLeft
  | .right => .shiftRight

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}

noncomputable section

section
variable (τ : Parameter [] → Ty H V)
def opAt : Shape → T B Ω operation
  | .sub => .op (.inl ⟨.declared ⟨.inl (operation% "Sub"),τ⟩,rfl⟩) .nil
  | .mul => .op (.inl ⟨.declared ⟨.inl (operation% "Mul"),τ⟩,rfl⟩) .nil
  | .pow => .op (.inl ⟨.declared ⟨.inl (operation% "Pow"),τ⟩,rfl⟩) .nil
  | .left => .op (.inl ⟨.declared ⟨.inl (operation% "ShiftLeft"),τ⟩,rfl⟩) .nil
  | .right => .op (.inl ⟨.declared ⟨.inl (operation% "ShiftRight"),τ⟩,rfl⟩) .nil

def helperAt : Shape → T B Ω operation
  | .sub => .op (.inl ⟨.declared ⟨.inl (operation% "Pred"),τ⟩,rfl⟩) .nil
  | .mul => AdditionReading.addAt τ
  | .pow | .left => opAt τ .mul
  | .right => .op (.inl ⟨.declared ⟨.inl (operation% "Div"),τ⟩,rfl⟩) .nil

def startAt (q : Shape) (f z s N : T B (expr::Ω) expr) : J B (expr::Ω) :=
  let x : T B (expr::Ω) expr := .var .zero
  let value := match q with
    | .mul => z
    | .pow => appAt τ s z
    | _ => x
  convertAt τ (appAt τ (appAt τ f x) z) value N

def stepAt (q : Shape) (f g z s N : T B (expr::expr::Ω) expr) : J B (expr::expr::Ω) :=
  let x : T B (expr::expr::Ω) expr := .var (.succ .zero)
  let y : T B (expr::expr::Ω) expr := .var .zero
  let two := appAt τ s (appAt τ s z)
  let here := appAt τ (appAt τ f x) y
  let value := match q with
    | .sub => appAt τ g here
    | .mul | .pow => appAt τ (appAt τ g here) x
    | .left => appAt τ (appAt τ f (appAt τ (appAt τ g two) x)) y
    | .right => appAt τ (appAt τ g here) two
  convertAt τ (appAt τ (appAt τ f x) (appAt τ s y)) value N

end

theorem op_eq (q : Shape) :
    opAt noSorts q = (q.operation.term : T B Ω operation) := by cases q <;> rfl

abbrev start (q : Shape) (f z s N : T B Ω expr) :=
  startAt noSorts q (under f) (under z) (under s) (under N)
abbrev step (q : Shape) (f g z s N : T B Ω expr) :=
  stepAt noSorts q (under (under f)) (under (under g)) (under (under z))
    (under (under s)) (under (under N))

def sites : List Nat := evaluated%
  (["Subtraction","Multiplication","Exponentiation","Doubling","Halving"].map names.idxOf)
abbrev Rule := ProjectionInputs.Rule sites

abbrev parameters (q : Shape) :
    ParametricSource.Environment (withRules logicText (part logicText.rules sites)) (Parameter []) :=
  scope (names := []) [("h",head),("f",expr),(q.helper,expr),("N",expr),("Z",expr),("S",expr)]

def slotHead (q : Shape) {Γ} : T (unknowns (parameters q)) Γ head := by
  cases q <;> exact .op (.inr (.mk (0 : Fin 6))) .nil

def slotFunction (q : Shape) {Γ} : T (unknowns (parameters q)) Γ expr := by
  cases q <;> exact .op (.inr (.mk (1 : Fin 6))) .nil

def slotHelper (q : Shape) {Γ} : T (unknowns (parameters q)) Γ expr := by
  cases q <;> exact .op (.inr (.mk (2 : Fin 6))) .nil

def slotType (q : Shape) {Γ} : T (unknowns (parameters q)) Γ expr := by
  cases q <;> exact .op (.inr (.mk (3 : Fin 6))) .nil

def slotZero (q : Shape) {Γ} : T (unknowns (parameters q)) Γ expr := by
  cases q <;> exact .op (.inr (.mk (4 : Fin 6))) .nil

def slotSuccessor (q : Shape) {Γ} : T (unknowns (parameters q)) Γ expr := by
  cases q <;> exact .op (.inr (.mk (5 : Fin 6))) .nil

def clause (q : Shape) : Rule :=
  let h {Γ} : T (unknowns (parameters q)) Γ head := slotHead q
  let f {Γ} : T (unknowns (parameters q)) Γ expr := slotFunction q
  let g {Γ} : T (unknowns (parameters q)) Γ expr := slotHelper q
  let N {Γ} : T (unknowns (parameters q)) Γ expr := slotType q
  let Z {Γ} : T (unknowns (parameters q)) Γ expr := slotZero q
  let S {Γ} : T (unknowns (parameters q)) Γ expr := slotSuccessor q
  .mk [] (parameters q) ([premise [] (numeralsAt noSorts h N Z S),
    premise [] (computesAt noSorts h (helperAt noSorts q) g),
    .claim ⟨[expr],[bindsAt noSorts (.var .zero) N],startAt noSorts q f Z S N⟩,
    .claim ⟨[expr,expr],[bindsAt noSorts (.var .zero) N,bindsAt noSorts (.var (.succ .zero)) N],
      stepAt noSorts q f g Z S N⟩],computesAt noSorts h (opAt noSorts q) f)

def all : List Shape := [.sub,.mul,.pow,.left,.right]

theorem read :
    readings (withRules logicText (part logicText.rules sites)) = .ok (all.map clause) := by
  kernel_reflexivity

private theorem four_premises {α : Type} {P : α → Prop} {a b c d : α} :
    (∀ p ∈ [a,b,c,d], P p) ↔ P a ∧ P b ∧ P c ∧ P d := by simp

variable [DecidableEq V] {C : GuardedPremises.Interpretation B} {D : Predicate B}

def readHead (q : Shape) (σ : Parameter [] → Ty H V)
    (θ : Given (clause q) σ B Ω) : T B Ω head := by
  cases q <;> exact kernel! θ (0 : Fin 6)

def readFunction (q : Shape) (σ : Parameter [] → Ty H V)
    (θ : Given (clause q) σ B Ω) : T B Ω expr := by
  cases q <;> exact kernel! θ (1 : Fin 6)

def readHelper (q : Shape) (σ : Parameter [] → Ty H V)
    (θ : Given (clause q) σ B Ω) : T B Ω expr := by
  cases q <;> exact kernel! θ (2 : Fin 6)

def readType (q : Shape) (σ : Parameter [] → Ty H V)
    (θ : Given (clause q) σ B Ω) : T B Ω expr := by
  cases q <;> exact kernel! θ (3 : Fin 6)

def readZero (q : Shape) (σ : Parameter [] → Ty H V)
    (θ : Given (clause q) σ B Ω) : T B Ω expr := by
  cases q <;> exact kernel! θ (4 : Fin 6)

def readSuccessor (q : Shape) (σ : Parameter [] → Ty H V)
    (θ : Given (clause q) σ B Ω) : T B Ω expr := by
  cases q <;> exact kernel! θ (5 : Fin 6)

set_option maxHeartbeats 700000 in
theorem use (q : Shape) (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V) (θ : Given (clause q) σ B Ω) :
    let h : T B Ω head := readHead q σ θ
    let f : T B Ω expr := readFunction q σ θ
    let g : T B Ω expr := readHelper q σ θ
    let N : T B Ω expr := readType q σ θ
    let Z : T B Ω expr := readZero q σ θ
    let S : T B Ω expr := readSuccessor q σ θ
    Goes C D hs (clause q) σ θ ↔
      (D ⟨Ω,hs,numeralsAt noSorts h N Z S⟩ ∧
        D ⟨Ω,hs,computesAt noSorts h (helperAt noSorts q) g⟩ ∧
        D ⟨expr::Ω,inside hs N,start q f Z S N⟩ ∧
        D ⟨expr::expr::Ω,inside (inside hs N) (under N),step q f g Z S N⟩ →
        D ⟨Ω,hs,computesAt noSorts h (opAt noSorts q) f⟩) := by
  intro h f g N Z S
  refine imp_congr (four_premises.trans (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_)
      (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω,writtenHyps hs,numeralsAt (image σ) (written h) (written N) (written Z) (written S)⟩)
      (by cases q <;> kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨Ω,writtenHyps hs,
      computesAt (image σ) (written h) (helperAt (image σ) q) (written g)⟩)
      (by cases q <;> kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨expr::Ω,
      bindsAt (image σ) (.var .zero) (writtenBelow expr N) :: FamilyFormation.below expr hs,
      startAt (image σ) q (writtenBelow expr f) (writtenBelow expr Z) (writtenBelow expr S) (writtenBelow expr N)⟩)
      (by cases q <;> kernel_rfl) (by simp only [sorts_none (image σ),writtenBelow_eq]; rfl)
  · exact .trans (b := ⟨expr::expr::Ω,
      bindsAt (image σ) (.var .zero) (writtenUnder [expr,expr] N) ::
      bindsAt (image σ) (.var (.succ .zero)) (writtenUnder [expr,expr] N) :: twice hs,
      stepAt (image σ) q (writtenUnder [expr,expr] f) (writtenUnder [expr,expr] g)
        (writtenUnder [expr,expr] Z) (writtenUnder [expr,expr] S) (writtenUnder [expr,expr] N)⟩)
      (by cases q <;> kernel_rfl) (by simp only [sorts_none (image σ),under_two,twice_eq]; rfl)
  · exact .trans (b := computesAt (image σ) (written h) (opAt (image σ) q) (written f))
      (by cases q <;> kernel_rfl) (by simp only [sorts_none (image σ),written_eq])

private def six {P : Fin 6 → Type} (a : P 0) (b : P 1) (c : P 2) (d : P 3) (e : P 4)
    (f : P 5) : ∀ i, P i := fun | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f

theorem iteration {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Ω}
    {h : T B Ω head} {f g N Z S : T B Ω expr} (q : Shape)
    (family : From A ⟨Ω,hs,numeralsAt noSorts h N Z S⟩)
    (helper : From A ⟨Ω,hs,computesAt noSorts h (helperAt noSorts q) g⟩)
    (base : From A ⟨expr::Ω,inside hs N,start q f Z S N⟩)
    (next : From A ⟨expr::expr::Ω,inside (inside hs N) (under N),step q f g Z S N⟩) :
    From A ⟨Ω,hs,computesAt noSorts h q.operation.term f⟩ := by
  obtain ⟨I⟩ := exists_interpretation B
  have within : q ∈ all := by cases q <;> simp [all]
  have hold := LocalBinding.included (D := From A) read (by kernel_reflexivity)
    (pageOf logicText).derivesBy_closed I (clause q) (List.mem_map_of_mem within)
  rw [← op_eq]
  let θ : Given (clause q) noSorts B Ω := by
    cases q <;> exact six (kernel! h) (kernel! f) (kernel! g) (kernel! N) (kernel! Z) (kernel! S)
  have asked := (use q hs noSorts θ).mp (hold _ _ _ hs)
  cases q <;> exact asked ⟨family,helper,base,next⟩

end

end IterationReading
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
