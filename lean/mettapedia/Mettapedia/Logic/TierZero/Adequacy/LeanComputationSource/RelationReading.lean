module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.AdditionReading
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# How zero and successor determine two comparisons

Equality and order share the cancellation step and differ when zero is compared with a successor. Both results and their type remain expressions in the original scope.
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

namespace RelationReading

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
open Arithmetic (operation digits Statement)
open AppliedFamily (appAt)
open NumericReading (numeralsAt computesAt numeralAt appliedAt)
open Elimination (inside bindsAt)
open QuotientMembers (writtenUnder)
open AdditionReading (twice twice_eq under_two)

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}

noncomputable section

inductive Relation
  | equal | atMost

def Relation.atZero {α : Type} (r : Relation) (yes no : α) : α :=
  match r with
  | .equal => no
  | .atMost => yes

def Relation.ask (r : Relation) (m n : Nat) : Bool :=
  match r with
  | .equal => Nat.beq m n
  | .atMost => Nat.ble m n

section
variable (τ : Parameter [] → Ty H V)
def testAt (r : Relation) (R yes no : T B Ω expr) : T B Ω operation :=
  match r with
  | .equal => .op (.inl ⟨.declared ⟨.inl (operation% "Equal"),τ⟩,rfl⟩)
      (.cons R (.cons yes (.cons no .nil)))
  | .atMost => .op (.inl ⟨.declared ⟨.inl (operation% "AtMost"),τ⟩,rfl⟩)
      (.cons R (.cons yes (.cons no .nil)))

def bothZero (f z R yes : T B Ω expr) :=
  convertAt τ (appAt τ (appAt τ f z) z) yes R

def zeroSucc (r : Relation) (f z s R yes no : T B (expr::Ω) expr) :=
  convertAt τ (appAt τ (appAt τ f z) (appAt τ s (.var .zero))) (r.atZero yes no) R

def succZero (f z s R no : T B (expr::Ω) expr) :=
  convertAt τ (appAt τ (appAt τ f (appAt τ s (.var .zero))) z) no R

def bothSucc (f s R : T B (expr::expr::Ω) expr) :=
  let x : T B (expr::expr::Ω) expr := .var (.succ .zero)
  let y : T B (expr::expr::Ω) expr := .var .zero
  convertAt τ (appAt τ (appAt τ f (appAt τ s x)) (appAt τ s y))
    (appAt τ (appAt τ f x) y) R
end

abbrev test (r : Relation) (R yes no : T B Ω expr) := testAt noSorts r R yes no
abbrev rightSucc (r : Relation) (f z s R yes no : T B Ω expr) :=
  zeroSucc noSorts r (under f) (under z) (under s) (under R) (under yes) (under no)
abbrev leftSucc (f z s R no : T B Ω expr) :=
  succZero noSorts (under f) (under z) (under s) (under R) (under no)
abbrev cancel (f s R : T B Ω expr) :=
  bothSucc noSorts (under (under f)) (under (under s)) (under (under R))

def sites : List Nat := evaluated% (["Equality","Order"].map names.idxOf)
abbrev Rule := ProjectionInputs.Rule sites

def clause (r : Relation) : Rule :=
  let E := scope (names := []) [("h",head),("f",expr),("N",expr),("Z",expr),("S",expr),("B",expr),("T",expr),("F",expr)]
  let h : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 8))) .nil
  let f {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (1 : Fin 8))) .nil
  let N {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (2 : Fin 8))) .nil
  let Z {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (3 : Fin 8))) .nil
  let S {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (4 : Fin 8))) .nil
  let R {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (5 : Fin 8))) .nil
  let yes {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (6 : Fin 8))) .nil
  let F {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (7 : Fin 8))) .nil
  .mk [] E ([premise [] (numeralsAt noSorts h N Z S),
    premise [] (bothZero noSorts f Z R yes),
    .claim ⟨[expr],[bindsAt noSorts (.var .zero) N],zeroSucc noSorts r f Z S R yes F⟩,
    .claim ⟨[expr],[bindsAt noSorts (.var .zero) N],succZero noSorts f Z S R F⟩,
    .claim ⟨[expr,expr],[bindsAt noSorts (.var .zero) N,bindsAt noSorts (.var (.succ .zero)) N],
      bothSucc noSorts f S R⟩],computesAt noSorts h (test r R yes F) f)

theorem read :
    readings (withRules logicText (part logicText.rules sites)) =
      .ok [clause .equal, clause .atMost] := by
  kernel_reflexivity

private theorem five {α : Type} {P : α → Prop} {a b c d e : α} :
    (∀ p ∈ [a,b,c,d,e], P p) ↔ P a ∧ P b ∧ P c ∧ P d ∧ P e := by simp

variable [DecidableEq V] {C : GuardedPremises.Interpretation B} {D : Predicate B}

theorem use (r : Relation) (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V)
    (θ : Given (clause r) σ B Ω) :
    let h : T B Ω head := kernel! θ (0 : Fin 8)
    let f : T B Ω expr := kernel! θ (1 : Fin 8)
    let N : T B Ω expr := kernel! θ (2 : Fin 8)
    let Z : T B Ω expr := kernel! θ (3 : Fin 8)
    let S : T B Ω expr := kernel! θ (4 : Fin 8)
    let R : T B Ω expr := kernel! θ (5 : Fin 8)
    let yes : T B Ω expr := kernel! θ (6 : Fin 8)
    let F : T B Ω expr := kernel! θ (7 : Fin 8)
    Goes C D hs (clause r) σ θ ↔
      (D ⟨Ω,hs,numeralsAt noSorts h N Z S⟩ ∧ D ⟨Ω,hs,bothZero noSorts f Z R yes⟩ ∧
        D ⟨expr::Ω,inside hs N,rightSucc r f Z S R yes F⟩ ∧
        D ⟨expr::Ω,inside hs N,leftSucc f Z S R F⟩ ∧
        D ⟨expr::expr::Ω,inside (inside hs N) (under N),cancel f S R⟩ →
        D ⟨Ω,hs,computesAt noSorts h (test r R yes F) f⟩) := by
  intro h f N Z S R yes F
  refine imp_congr (five.trans (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_) (and_congr (premise_strict σ θ hs _ ?_)
      (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_))))))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω,writtenHyps hs,numeralsAt (image σ) (written h) (written N) (written Z) (written S)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨Ω,writtenHyps hs,bothZero (image σ) (written f) (written Z) (written R) (written yes)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨expr::Ω,
      bindsAt (image σ) (.var .zero) (writtenBelow expr N) :: FamilyFormation.below expr hs,
      zeroSucc (image σ) r (writtenBelow expr f) (writtenBelow expr Z) (writtenBelow expr S)
        (writtenBelow expr R) (writtenBelow expr yes) (writtenBelow expr F)⟩)
      (by cases r <;> kernel_rfl) (by simp only [sorts_none (image σ),writtenBelow_eq]; rfl)
  · exact .trans (b := ⟨expr::Ω,
      bindsAt (image σ) (.var .zero) (writtenBelow expr N) :: FamilyFormation.below expr hs,
      succZero (image σ) (writtenBelow expr f) (writtenBelow expr Z) (writtenBelow expr S)
        (writtenBelow expr R) (writtenBelow expr F)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenBelow_eq]; rfl)
  · exact .trans (b := ⟨expr::expr::Ω,
      bindsAt (image σ) (.var .zero) (writtenUnder [expr,expr] N) ::
      bindsAt (image σ) (.var (.succ .zero)) (writtenUnder [expr,expr] N) :: twice hs,
      bothSucc (image σ) (writtenUnder [expr,expr] f) (writtenUnder [expr,expr] S) (writtenUnder [expr,expr] R)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),under_two,twice_eq]; rfl)
  · exact .trans (b := computesAt (image σ) (written h)
      (testAt (image σ) r (written R) (written yes) (written F)) (written f))
      (by cases r <;> kernel_rfl) (by simp only [sorts_none (image σ),written_eq])

private def eight {P : Fin 8 → Type} (a : P 0) (b : P 1) (c : P 2) (d : P 3)
    (e : P 4) (f : P 5) (g : P 6) (h : P 7) : ∀ i, P i :=
  fun | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | 6 => g | 7 => h

theorem form {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Ω}
    {h : T B Ω head} {f N Z S R yes no : T B Ω expr} (r : Relation)
    (family : From A ⟨Ω,hs,numeralsAt noSorts h N Z S⟩)
    (zz : From A ⟨Ω,hs,bothZero noSorts f Z R yes⟩)
    (zs : From A ⟨expr::Ω,inside hs N,rightSucc r f Z S R yes no⟩)
    (sz : From A ⟨expr::Ω,inside hs N,leftSucc f Z S R no⟩)
    (ss : From A ⟨expr::expr::Ω,inside (inside hs N) (under N),cancel f S R⟩) :
    From A ⟨Ω,hs,computesAt noSorts h (test r R yes no) f⟩ := by
  obtain ⟨I⟩ := exists_interpretation B
  have within : clause r ∈ [clause .equal,clause .atMost] := by cases r <;> simp
  have hold := LocalBinding.included (D := From A) read (by kernel_reflexivity)
    (pageOf logicText).derivesBy_closed I (clause r) within
  exact (use r hs noSorts (eight (kernel! h) (kernel! f) (kernel! N) (kernel! Z)
    (kernel! S) (kernel! R) (kernel! yes) (kernel! no))).mp (hold _ _ _ hs) ⟨family,zz,zs,sz,ss⟩

end

end RelationReading
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
