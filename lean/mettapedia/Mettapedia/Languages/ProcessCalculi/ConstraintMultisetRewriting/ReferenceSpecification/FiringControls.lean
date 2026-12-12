module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ReferenceSpecification.FiringSoundness

/-!
# Controls of T3 on ground stores

One rule, with one metavariable `X` without parameters: take `(f X)`, ask the guard `X = a`, make
`(g X)` with identifier `2`. The specification runs it as the firing `firing`.
* **Positive** (`positive`): at the store `{1 : (f a)}` the specification admits the firing, by its
  own computation (`admitted_fa`), and the firing meets `GroundFiring` (`ground_fa`); so the
  calculus admits the canonical firing of the rule (`ground_firing_sound`).
* **Positive, beyond the equations** (`positive_xy`): the rule "take `(f X)`, make `(g X Y)`", whose
  made atom mentions `Y`, which no equation mentions, and names no identifier (the specification
  gives it `2`), is admitted at `{1 : (f a)}` by both.
* **Negative** (`negative`): at the store `{1 : (f b)}` the specification does not admit the firing
  (`refused_fb`), and the calculus does not admit the canonical firing either: the solution
  `X ↦ b` solves its information and breaks the guard.
* **Bindings outside the equations** (`bindsWithin_controls`, `outside_binding_no_verdict`): the
  check that a most general solution binds only what the firing's equations bind
  (`hoBindsWithin`) passes a solver's record that binds the equation's unknown or a local of its
  own, and fails one that binds a variable of the state or a local of a made atom that no equation
  mentions; such a record gets no verdict where it would otherwise publish the extra binding.
* **Renaming apart outside the equations** (`apartOutside_controls`): the check that the solution
  leaves the firing's other unknowns free (`hoApartOutside`) fails a value on an equation's unknown
  that mentions one of them, a value of one of them that is no unknown, and two of them sent to one
  unknown.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ReferenceSpecification

namespace FiringControls

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open TCalcSpec.HigherOrder
open Interface (Frames)
open Interface.Frames (Frame)

/-- One metavariable `X` without parameters. -/
abbrev oneX : Frame tcalcSignature := ⟨Unit, fun _ => ([], ())⟩

/-- The symbols of the controls. -/
def symF : Symbol := ⟨"f", by decide⟩
def symG : Symbol := ⟨"g", by decide⟩
def symA : Symbol := ⟨"a", by decide⟩
def symB : Symbol := ⟨"b", by decide⟩

/-- The metavariable `X`. -/
def mX : Closed oneX := .op (.inr (.mk ())) .nil

/-- A constant, at any frame. -/
def const {F : Frame tcalcSignature} (c : Symbol) : Closed F := .op (.inl (.app c 0)) .nil

/-- A symbol applied to one argument, at any frame. -/
def unary {F : Frame tcalcSignature} (c : Symbol) (t : Closed F) : Closed F :=
  .op (.inl (.app c 1)) (.cons t .nil)

/-- The rule: take `(f X)`, guard `X = a`, make `(g X)`. -/
abbrev rule : RuleSyntax.Rule (RuleSyntax.Contextual.Terms tcalcSignature) :=
  ruleOf oneX [unary symF mX] [] [] [(mX, const symA)] [unary symG mX]

/-- The key map of the rule: `X` is the firing's local `$0`. -/
def keyX : oneX.Names → TCalcSpec.VarKey := fun _ => .vLocal 0

/-- The store with one atom, identifier `1`. -/
def stateWith (atom : Raw) : HOState :=
  { base := { nextId := 2, born := [1], occs := [⟨1, 0, atom, 0⟩] } }

/-- The rule's terms as the specification writes them: one local, the take `(f $0)` of atom `1`,
the guard `$0 = a`, the made atom `(g $0)` with identifier `2`. -/
def firingBase : TCalcSpec.Firing where
  locals := 1
  takes := [(.app "f" [.loc 0], 1)]
  checks := [.cEqual (.loc 0) (.app "a" [])]
  makes := [{ label := .app "g" [.loc 0], id := some 2 }]

/-- The specification's firing of the rule, asking for a most general solution. -/
def firing : HOFiring where
  base := firingBase
  general := true

/-- The ground state's label `(f a)`. -/
def labelFa : TCalcSpec.OccId → Closed groundFrame := fun _ => unary symF (const symA)

/-- The ground state's label `(f b)`. -/
def labelFb : TCalcSpec.OccId → Closed groundFrame := fun _ => unary symF (const symB)

/-- **The specification admits the firing at `{1 : (f a)}`.** -/
theorem admitted_fa : ∃ res, hoStepDecideFuel TCalcSpec.defaultEvalFuel true false
    (stateWith (.app "f" [.app "a" []])) firing = .admitted res := by
  have admitted : hoIsAdmitted (hoFire (stateWith (.app "f" [.app "a" []])) firing) = true := by
    decide +kernel
  cases verdict : hoFire (stateWith (.app "f" [.app "a" []])) firing with
  | admitted res => exact ⟨res, verdict⟩
  | refused _ | noVerdict | budgetExhausted => simp [verdict, hoIsAdmitted] at admitted

/-- **The specification does not admit the firing at `{1 : (f b)}`.** -/
theorem refused_fb : hoIsAdmitted (hoFire (stateWith (.app "f" [.app "b" []])) firing) = false := by
  decide +kernel

/-- **The firing at `{1 : (f a)}` is a ground firing of the rule.** -/
theorem ground_fa : GroundFiring (stateWith (.app "f" [.app "a" []])) firing TCalcSpec.defaultEvalFuel
    oneX keyX
    [unary symF mX] [] [] [(mX, const symA)] [unary symG mX] {1} labelFa [1] [] [2] where
  noEta := rfl
  noPairEta := rfl
  finite := rfl
  noBubbles := rfl
  noNameLevels := rfl
  noVars := rfl
  noBinds := rfl
  noApart := rfl
  distinct := by decide
  presentIds := by decide
  labels := by
    intro o inside
    simp only [stateWith, List.mem_singleton] at inside
    subst inside
    rfl
  noSchema := by
    intro o inside
    simp only [stateWith, List.mem_singleton] at inside
    subst inside
    rfl
  born := by
    intro o inside
    simp only [stateWith, List.mem_singleton] at inside
    subst inside
    decide
  labelSteps := by
    intro o inside
    simp only [stateWith, List.mem_singleton] at inside
    subst inside
    decide
  noFresh := rfl
  noFiringApart := rfl
  baseGuards := rfl
  general := rfl
  injective := fun _ _ _ => rfl
  takes_eq := rfl
  takes_length := rfl
  reads_eq := rfl
  reads_length := rfl
  tells_eq := rfl
  checks_eq := rfl
  makes_labels := rfl
  made_eq := rfl
  makes_schema := by
    intro m inside
    simp only [firing, firingBase, List.mem_singleton] at inside
    subst inside
    rfl
  steps := by decide

/-- **Positive: the calculus admits the canonical firing at `{1 : (f a)}`**, read off the
specification's verdict. -/
theorem positive :
    (RuleSyntax.step (Frames.contextual tcalcSignature) TCalcSpec.OccId
        (RuleSyntax.Contextual.declarations tcalcSignature)
        ({rule} : RuleSyntax.Program (RuleSyntax.Contextual.Terms tcalcSignature))).Admits
      (s := groundState {1} labelFa)
      (groundFiring (RuleSyntax.Program.singletonOccurrence rule) [1] [] [2]) := by
  obtain ⟨res, admitted⟩ := admitted_fa
  exact (ground_firing_sound _ ground_fa admitted).1

/-! ### A made atom with an unknown of its own

The rule "take `(f X)`, make `(g X Y)`": `Y` occurs in no equation. The specification promotes it
to a new variable of the store; the calculus keeps it free in the principal answer. -/

/-- Two metavariables without parameters: `X` (`false`) and `Y` (`true`). -/
abbrev twoXY : Frame tcalcSignature := ⟨Bool, fun _ => ([], ())⟩

/-- The metavariable `X` or `Y`. -/
def metaXY (b : Bool) : Closed twoXY := .op (.inr (.mk b)) .nil

/-- A symbol applied to two arguments, at any frame. -/
def binary {F : Frame tcalcSignature} (c : Symbol) (t u : Closed F) : Closed F :=
  .op (.inl (.app c 2)) (.cons t (.cons u .nil))

/-- The rule: take `(f X)`, make `(g X Y)`. -/
abbrev ruleXY : RuleSyntax.Rule (RuleSyntax.Contextual.Terms tcalcSignature) :=
  ruleOf twoXY [unary symF (metaXY false)] [] [] [] [binary symG (metaXY false) (metaXY true)]

/-- The key map: `X` is `$0`, `Y` is `$1`. -/
def keyXY : twoXY.Names → TCalcSpec.VarKey := fun b => .vLocal (if b then 1 else 0)

/-- The specification's firing of `ruleXY`. -/
def firingXYBase : TCalcSpec.Firing where
  locals := 2
  takes := [(.app "f" [.loc 0], 1)]
  makes := [{ label := .app "g" [.loc 0, .loc 1] }]

/-- The specification's firing of `ruleXY`, asking for a most general solution. -/
def firingXY : HOFiring where
  base := firingXYBase
  general := true

theorem admitted_xy : ∃ res, hoStepDecideFuel TCalcSpec.defaultEvalFuel true false
    (stateWith (.app "f" [.app "a" []])) firingXY = .admitted res := by
  have admitted : hoIsAdmitted (hoFire (stateWith (.app "f" [.app "a" []])) firingXY) = true := by
    decide +kernel
  cases verdict : hoFire (stateWith (.app "f" [.app "a" []])) firingXY with
  | admitted res => exact ⟨res, verdict⟩
  | refused _ | noVerdict | budgetExhausted => simp [verdict, hoIsAdmitted] at admitted

theorem ground_xy : GroundFiring (stateWith (.app "f" [.app "a" []])) firingXY
    TCalcSpec.defaultEvalFuel twoXY keyXY [unary symF (metaXY false)] [] [] []
    [binary symG (metaXY false) (metaXY true)] {1} labelFa [1] [] [2] where
  noEta := rfl
  noPairEta := rfl
  finite := rfl
  noBubbles := rfl
  noNameLevels := rfl
  noVars := rfl
  noBinds := rfl
  noApart := rfl
  distinct := by decide
  presentIds := by decide
  labels := by
    intro o inside
    simp only [stateWith, List.mem_singleton] at inside
    subst inside
    rfl
  noSchema := by
    intro o inside
    simp only [stateWith, List.mem_singleton] at inside
    subst inside
    rfl
  born := by
    intro o inside
    simp only [stateWith, List.mem_singleton] at inside
    subst inside
    decide
  labelSteps := by
    intro o inside
    simp only [stateWith, List.mem_singleton] at inside
    subst inside
    decide
  noFresh := rfl
  noFiringApart := rfl
  baseGuards := rfl
  general := rfl
  injective := by
    intro a b same
    cases a <;> cases b <;> simp_all [keyXY]
  takes_eq := rfl
  takes_length := rfl
  reads_eq := rfl
  reads_length := rfl
  tells_eq := rfl
  checks_eq := rfl
  makes_labels := rfl
  made_eq := rfl
  makes_schema := by
    intro m inside
    simp only [firingXY, firingXYBase, List.mem_singleton] at inside
    subst inside
    rfl
  steps := by decide

/-- **Positive, beyond equations: the calculus admits the canonical firing of `ruleXY`**, whose made
atom mentions `Y`, which no equation mentions. -/
theorem positive_xy :
    (RuleSyntax.step (Frames.contextual tcalcSignature) TCalcSpec.OccId
        (RuleSyntax.Contextual.declarations tcalcSignature)
        ({ruleXY} : RuleSyntax.Program (RuleSyntax.Contextual.Terms tcalcSignature))).Admits
      (s := groundState {1} labelFa)
      (groundFiring (RuleSyntax.Program.singletonOccurrence ruleXY) [1] [] [2]) := by
  obtain ⟨res, admitted⟩ := admitted_xy
  exact (ground_firing_sound _ ground_xy admitted).1

/-- The solution `X ↦ b` of the extended frame, into the frame with no name. -/
def answerB : Assignment (RuleSyntax.Contextual.extend tcalcSignature groundFrame oneX).arity
    groundFrame.arity
  | .inl e => e.elim
  | .inr () => const symB

/-- **Negative: the calculus does not admit the canonical firing at `{1 : (f b)}`.** The
solution `X ↦ b` solves its information and breaks the guard `X = a`. -/
theorem negative :
    ¬ (RuleSyntax.step (Frames.contextual tcalcSignature) TCalcSpec.OccId
        (RuleSyntax.Contextual.declarations tcalcSignature)
        ({rule} : RuleSyntax.Program (RuleSyntax.Contextual.Terms tcalcSignature))).Admits
      (s := groundState {1} labelFb)
      (groundFiring (RuleSyntax.Program.singletonOccurrence rule) [1] [] [2]) := by
  intro admitted
  obtain ⟨-, -, -, -, checks, -⟩ := (RuleSyntax.admits_iff _).mp admitted
  have solves : (Frames.contextual tcalcSignature).Models answerB
      ((groundFiring (RuleSyntax.Program.singletonOccurrence rule) [1] [] [2]).information
        (Frames.contextual tcalcSignature) (groundState {1} labelFb)) := by
    rw [information_groundFiring]
    intro e inside
    simp only [observeStore, firingStore, List.zipWith_cons_cons, List.zipWith_nil_right,
      List.map_nil, List.append_nil, List.map_cons, List.mem_singleton] at inside
    subst inside
    rfl
  have broken := checks _ List.mem_cons_self _ answerB solves
  have erased := congrArg (eraseObservation (fun e : Empty => e.elim)) broken
  change TCalcSpec.Term.app "b" [] = TCalcSpec.Term.app "a" [] at erased
  exact absurd (TCalcSpec.Term.app.inj erased).1 (by decide)

/-! ## The check that the solver binds only what the equations bind

The state has the atom `1 : (f ?0)` and a second variable `?1` that no equation mentions; the firing
takes `(f $0)` from atom `1` and makes `(g $0 $1)`. A solver's record that binds `$0` to `?0` passes
`hoBindsWithin`; one that also binds `?1`, or the made atom's own local `$1`, does not; one that also
binds a local the firing does not mention (the solver's own, as pruning makes) passes. At the commit,
the record that binds `?1` would publish the binding `?1 = a`, which no equation of the firing
asks for. The firing asks for a most general solution, so it now gets no verdict. -/

/-- The state of the binding controls. -/
def bindsState : HOState :=
  { base := { nvars := 2, nextId := 2, born := [1], occs := [⟨1, 0, .app "f" [.var 0], 0⟩] } }

/-- A solver's record of the firing of the binding controls, ending with the bindings `vbinds`. -/
def bindsRecord (vbinds : List (TCalcSpec.VarKey × Raw)) : HOSolved :=
  { finalEnv := { vbinds := vbinds }, usePairs := [(.app "f" [.loc 0], .app "f" [.var 0])],
    otells := [], omakes := [{ label := .app "g" [.loc 0, .loc 1] }], oapart := [], takeIds := [1],
    explicitIds0 := [], initNameLvls := [], baseName := 0, asked := [], sames := [], wilds := [] }

/-- The rule's terms of the binding controls: take `(f $0)` from atom `1`, make `(g $0 $1)`. -/
def bindsFiringBase : TCalcSpec.Firing where
  locals := 2
  takes := [(.app "f" [.loc 0], 1)]
  makes := [{ label := .app "g" [.loc 0, .loc 1] }]

/-- The firing of the binding controls, asking for a most general solution. -/
def bindsFiring : HOFiring where
  base := bindsFiringBase
  general := true

/-- **Controls of `hoBindsWithin`.** -/
theorem bindsWithin_controls :
    (hoBindsWithin bindsState (bindsRecord [(.vLocal 0, .var 0)]) &&
      !hoBindsWithin bindsState (bindsRecord [(.vLocal 0, .var 0), (.vFrame 1, .app "a" [])]) &&
      !hoBindsWithin bindsState (bindsRecord [(.vLocal 0, .var 0), (.vLocal 1, .app "a" [])]) &&
      hoBindsWithin bindsState
        (bindsRecord [(.vLocal 0, .app "h" [.loc 7]), (.vLocal 7, .var 0)])) = true := by
  decide +kernel

/-- **A record that binds a variable no equation mentions gets no verdict** where the firing asks
for a most general solution; the record that binds only the equation's unknown is admitted. -/
theorem outside_binding_no_verdict :
    (hoStepCommit TCalcSpec.defaultEvalFuel false bindsState bindsFiring
        (bindsRecord [(.vLocal 0, .var 0), (.vFrame 1, .app "a" [])]) == .noVerdict) = true ∧
      hoIsAdmitted (hoStepCommit TCalcSpec.defaultEvalFuel false bindsState bindsFiring
        (bindsRecord [(.vLocal 0, .var 0)])) = true := by
  constructor <;> decide +kernel

/-- The solution with the given values, every other unknown standing for itself. -/
def valuesSolution (vals : List (TCalcSpec.VarKey × Raw)) : HOSolution := fun k =>
  TCalcSpec.lookupVar k vals

/-- **Controls of `hoApartOutside`.** With the equations' unknowns `$0`, `?0` and the firing's other
unknown `$1`: a solution leaving `$1` alone passes; one whose value at `$0` mentions `$1`, or whose
value at `$1` is no unknown, fails. With two other unknowns `$1`, `$2`: sending them to one unknown
fails; sending them to two passes. -/
theorem apartOutside_controls :
    (hoApartOutside [.vLocal 0, .vFrame 0] [.vLocal 0, .vLocal 1]
        (valuesSolution [(.vLocal 0, .var 0)]) &&
      !hoApartOutside [.vLocal 0, .vFrame 0] [.vLocal 0, .vLocal 1]
        (valuesSolution [(.vLocal 0, .app "h" [.loc 1])]) &&
      !hoApartOutside [.vLocal 0, .vFrame 0] [.vLocal 0, .vLocal 1]
        (valuesSolution [(.vLocal 0, .var 0), (.vLocal 1, .app "a" [])]) &&
      !hoApartOutside [.vLocal 0] [.vLocal 1, .vLocal 2]
        (valuesSolution [(.vLocal 1, .var 5), (.vLocal 2, .var 5)]) &&
      hoApartOutside [.vLocal 0] [.vLocal 1, .vLocal 2]
        (valuesSolution [(.vLocal 1, .var 5), (.vLocal 2, .var 6)])) = true := by
  decide +kernel

end FiringControls

#print axioms FiringControls.apartOutside_controls
#print axioms FiringControls.bindsWithin_controls
#print axioms FiringControls.outside_binding_no_verdict
#print axioms FiringControls.admitted_fa
#print axioms FiringControls.refused_fb
#print axioms FiringControls.ground_fa
#print axioms FiringControls.positive
#print axioms FiringControls.positive_xy
#print axioms FiringControls.negative

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ReferenceSpecification
