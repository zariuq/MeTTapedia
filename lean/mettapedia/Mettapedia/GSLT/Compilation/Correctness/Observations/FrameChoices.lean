module

public import Mettapedia.GSLT.Compilation.Correctness.Observations.CompatiblePositions
public import Mettapedia.GSLT.Compilation.Correctness.Families.ModalQuestions
public import Mettapedia.GSLT.Compilation.Correctness.Observations.ConservativeGrowth

/-!
# Local observations on the source graph and on Transform

Even a negative modal question is about the actual transition
relation. Absence of an answer in a finite search cannot decide it.
The graph of Transform calls has the very same equations and
successors as the graph with the chosen context permissions.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation.Frames

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open IndCompiler.Contextual
open OperationalColimits (Test)
open Observations.LocalModal

inductive Scope where
  | declared
  | compatible

def Scope.read : Atom → Decode Scope
  | .symbol "declared" => .ok .declared
  | .symbol "compatible" => .ok .compatible
  | _ => .error "expected a frame policy"

def Scope.positions (s : Scope) (P : Program) : Positions P := match s with
  | .declared => Frames.declared P
  | .compatible => Frames.compatible P

abbrev Scope.source (s : Scope) (P : Program) := graph (s.positions P)

variable (s : Scope) (P : Program)
    {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Interface.Frames Tm Hom) (z : Obj) (prior : G)

def Scope.machine : OperationalComparison (s.source P) where
  conversion a b := CallFirings.Live.Answers (program (s.positions P)).entry X z prior (.equivalent,a,b) ()
  reduction a b := CallFirings.Live.Answers (program (s.positions P)).entry X z prior (.contraction,a,b) ()
  converts a b := execution _ X z prior (.equivalent,a,b)
  steps a b := execution _ X z prior (.contraction,a,b)

/-- Keep the state type fixed when changing the interpretation of
the local calls. This allows the very same points and formulas on
both sides of the comparison. -/
abbrev Semantics := ∀ s : Scope, ∀ P : Program, OperationalComparison (s.source P)

def source : Semantics := fun s P => {
  conversion := (s.source P).Equiv
  reduction := (s.source P).Step
  converts := fun _ _ => Iff.rfl
  steps := fun _ _ => Iff.rfl }

def live : Semantics := fun s P => s.machine P X z prior

theorem live_eq : live X z prior = source := by
  funext side A
  change side.machine A X z prior = _
  have law : (side.machine A X z prior).conversion = (side.source A).Equiv :=
    funext fun a => funext fun b => propext ((side.machine A X z prior).converts a b)
  have step : (side.machine A X z prior).reduction = (side.source A).Step :=
    funext fun a => funext fun b => propext ((side.machine A X z prior).steps a b)
  generalize side.machine A X z prior = m at law step ⊢
  cases m
  dsimp only at law step
  subst_vars
  rfl

theorem scope_test (q : Question P) :
    CallFirings.Live.Answers (program (s.positions P)).entry X z prior q () ↔
      q.1.holds (source s P).target q.2.1 q.2.2 := by
  refine (execution _ X z prior q).trans ?_
  let cmp := source s P
  exact ⟨q.1.carry cmp.iso.hom,q.1.carry cmp.iso.inv⟩

variable {P}

/-- Modal atoms and regions compare displays of typed points. A
successor can have a convertible spelling of the sort even when no
equation of the object language changes that spelling. -/
def shown (V : Semantics) (s : Scope) (P : Program) : GSLT :=
  generated (fun x y => (V s P).conversion x y ∨
    Observations.ConservativeGrowth.DisplayPointRelated P x y) (V s P).reduction

open Observations.ConservativeGrowth (displayGraph sourceStep_to_displayStep)

theorem shown_equiv (s : Scope) (x y : P.State) :
    (shown source s P).Equiv x y ↔ (displayGraph P).Equiv x y := Iff.rfl

theorem shown_step (x y : P.State) :
    (shown source .declared P).Step x y ↔ (displayGraph P).Step x y := by
  constructor
  · rintro ⟨a,b,left,move,right⟩
    have step := sourceStep_to_displayStep ((declared_step a b).mp move)
    obtain ⟨l,r,beginning,act,ending⟩ := step
    exact ⟨l,r,.trans _ _ _ left beginning,act,.trans _ _ _ ending right⟩
  · rintro ⟨a,b,left,move,right⟩
    exact ⟨a,b,left,Move.declared ⟨a,b,.refl _,move,.refl _⟩,right⟩

/-- On the visible state graph a change of spelling is free at both
ends. It cannot convert a path into one step. -/
theorem live_shown_step (x y : P.State) :
    (shown (live X z prior) .declared P).Step x y ↔ (displayGraph P).Step x y := by
  rw [live_eq]
  exact shown_step x y

/-- A region is closed up to the equations. Every local edge has
an image and every edge out of an image has a lift. -/
def Region {A : Program} (V : Semantics) (s : Scope)
    (f : A.State → P.State) (xs : List A.State) : Prop :=
  let S := shown V s A
  let T := shown V s P
  ∀ x ∈ xs,
    (∀ y, S.Step x y → ∃ z ∈ xs, S.Equiv y z) ∧
    PreservesStepsAt S T f x ∧ CoversOutgoingAt S T f x

inductive Observation (P : Program) where
  | test (policy : Scope) (q : Question P)
  | behavior (policy : Scope) (x y : P.State)
  | modal (policy : Scope) (q : Modal.Question P)
  | cover (policy : Scope) (A : Program) (f : A.State → P.State) (points : List A.State)

def Observation.holds (V : Semantics) : Observation P → Prop
  | .test w q => q.1.holds (V w P).target q.2.1 q.2.2
  | .behavior w x y => (shown V w P).Bisimilar x y
  | .modal w q =>
    match q.sign with
    | .pos => satPoint (shown V w P) q.body q.focus
    | .neg => ¬ satPoint (shown V w P) q.body q.focus
  | .cover w A f xs => Region (P := P) (A := A) V w f xs

theorem Observation.execution (q : Observation P) :
    q.holds (live X z prior) ↔ q.holds source := by
  rw [live_eq]

#print axioms live_shown_step
#print axioms live_eq
#print axioms scope_test
#print axioms Observation.execution

end Mettapedia.GSLT.FamilyInterpretation.Frames
