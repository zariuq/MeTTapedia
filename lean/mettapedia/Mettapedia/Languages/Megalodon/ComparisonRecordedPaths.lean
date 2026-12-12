module

public import Mettapedia.Languages.Megalodon.ComparisonRecordedMeaning
meta import Mettapedia.Tools.ExposedRepr

@[expose] public section

/-! # A positive comparison is a finite derivation from its own records

A frame changes one term occurrence. A type annotation or the type argument
of an application is a parameter of the frame. The quotient by contextual
uses of the recorded equations is itself an interpretation of all the term
constructors, giving a ground derivation from the finite-snapshot theorem.
-/
set_option autoImplicit false
namespace Mettapedia.Languages.Megalodon.ComparisonText.RecordedPaths
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.Compilation
open EvaluationLocalWords.Payload (raw)
open EvaluationLocalWords.SetExecution (rounds)
open EvaluationLocalWords.FiniteRounds (begin_ Meter Observer.outcome_iff)
open AuthoredTerms (Spelling)
open AuthoredConversion (Places)
open RuleModuleBindings (Tm)
open RuleModuleLazyConv (TermTrie)
open RecordedMeaning (sides Algebra Models)

/-- The immediate contexts with a term hole in the comparison language. -/
inductive ContextFrame (Term TypeField : Type) where
  | function (arg : Term) | argument (fn : Term) | typeFunction (arg : TypeField)
  | lambdaBody (domain : TypeField) | typeLambdaBody
  | antecedent (right : Term) | consequent (left : Term)
  | forallBody (domain : TypeField) | typeForallBody
  deriving DecidableEq

derive_exposed_repr _root_.Mettapedia.Languages.Megalodon.ComparisonText.RecordedPaths.ContextFrame

abbrev Frame := ContextFrame Atom Atom

def Frame.fill (f : Frame) (t : Atom) : Atom := match f with
  | .function a => app t a | .argument fn => app fn t | .typeFunction a => typeApp t a
  | .lambdaBody a => lam a t | .typeLambdaBody => typeLam t
  | .antecedent q => imp t q | .consequent p => imp p t
  | .forallBody a => all a t | .typeForallBody => typeAll t

def fill (context : List Frame) (t : Atom) := context.foldl (fun u f => f.fill u) t

/-- A single use cites a row of this store and preserves the surrounding
context. `Path` also permits reversing and composing such uses. -/
def Use (rows : Set Atom) (u v : Atom) : Prop :=
  ∃ rec_ ∈ rows, ∃ a b, sides rec_ = some (a,b) ∧ ∃ c : List Frame, u = fill c a ∧ v = fill c b

abbrev Path (rows : Set Atom) := Relation.EqvGen (Use rows)

theorem under_frame {rows u v} (h : Path rows u v) (f : Frame) : Path rows (f.fill u) (f.fill v) := by
  induction h with
  | rel x y use_ =>
    obtain ⟨rec_,present,a,b,read_,c,rfl,rfl⟩ := use_
    exact .rel _ _ ⟨rec_,present,a,b,read_,c ++ [f],by simp [fill],by simp [fill]⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih jk => exact .trans _ _ _ ih jk

abbrev Classes (rows : Set Atom) := Quotient (Relation.EqvGen.setoid (Use rows))

def frameMap {rows} (f : Frame) : Classes rows → Classes rows :=
  Quotient.map f.fill (fun {_ _} h => under_frame h f)

private def binary {rows : Set Atom} (ctor : Atom → Atom → Atom)
    (maps : ∀ {a b c d}, Path rows a b → Path rows c d → Path rows (ctor a c) (ctor b d)) :
    Classes rows → Classes rows → Classes rows := Quotient.map₂ ctor (fun {_ _} l {_ _} r => maps l r)

/-- Terms modulo exactly the observed contextual equations. -/
private def quotientAlgebra (rows : Set Atom) : Algebra (Classes rows) where
  denote := Quotient.mk _
  applyTerm := binary app fun {_ b c _} x y => .trans _ _ _ (under_frame x (.function c)) (under_frame y (.argument b))
  applyType f t := frameMap (.typeFunction t) f
  abstractTerm a := frameMap (.lambdaBody a)
  abstractType := frameMap .typeLambdaBody
  imply := binary imp fun {_ b c _} x y => .trans _ _ _ (under_frame x (.antecedent c)) (under_frame y (.consequent b))
  forallTerm a := frameMap (.forallBody a)
  forallType := frameMap .typeForallBody
  onApp _ _ := rfl
  onTypeApp _ _ := rfl
  onLam _ _ := rfl
  onTypeLam _ := rfl
  onImp _ _ := rfl
  onAll _ _ := rfl
  onTypeAll _ := rfl

private theorem models (rows : Set Atom) : Models (quotientAlgebra rows) rows := by
  intro rec_ present a b equation
  apply Quotient.sound
  exact Relation.EqvGen.rel _ _ ⟨rec_,present,a,b,equation,[],rfl,rfl⟩

/-- Completeness of the records at any qualified executable snapshot
that contains the original positive verdict. -/
theorem of_snapshot {s : Spelling} {tt : TermTrie} {w : Places} {a b : Tm} {script q}
    (qualified : Recording.read (asked s tt w a b) script = some q) (n : Nat)
    (positive : verdict yes ∈ (ProgramText.Execution.stage Recording.rules (begin_ q.initial) n).rows) :
    Path {x | x ∈ (ProgramText.Execution.stage Recording.rules (begin_ q.initial) n).rows}
      (raw (w.write s a)) (raw (w.write s b)) := by
  let rows := (ProgramText.Execution.stage Recording.rules (begin_ q.initial) n).rows
  obtain ⟨same,ground⟩ := Recording.loaded qualified
  have stage := ProgramText.Execution.stage_exact Recording.covered ground n
  rw [same] at stage
  have hit := (Set.ext_iff.mp stage (verdict yes)).mp positive
  have ordinary := (Recording.ordinary_iff _ _ _ (show ProgramText.Recording.head (verdict yes) ≠ some Recording.tag by decide)).mp hit
  apply Quotient.exact (s := Relation.EqvGen.setoid (Use {x | x ∈ rows}))
  apply RecordedMeaning.verdict_sound (quotientAlgebra {x | x ∈ rows}) _ _ _ _ n ordinary
  change Models _ (rounds (ProgramText.consequence (rules := Recording.rules)) (asked s tt w a b) n)
  rw [←stage]
  exact models _

/-- The actual outcome at any work allowance which returned yes carries
all equations of a finite path between its two original terms. -/
theorem of_delivery {s : Spelling} {tt : TermTrie} {w : Places} {a b : Tm} {script q limit rows}
    (qualified : Recording.read (asked s tt w a b) script = some q)
    (finished : (Recording.run limit q.initial).outcome = some rows)
    (positive : Query.readout (Recording.run limit q.initial) = .answer true) :
    Path {x | x ∈ rows} (raw (w.write s a)) (raw (w.write s b)) := by
  have found := Query.answer_mem finished positive
  obtain ⟨n,_,_,_,rfl⟩ := EvaluationLocalWords.FiniteRounds.Observer.outcome_iff.mp finished
  exact of_snapshot qualified n found

end Mettapedia.Languages.Megalodon.ComparisonText.RecordedPaths
