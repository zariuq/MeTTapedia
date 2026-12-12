module

public import Mettapedia.GSLT.Compilation.Hosting.EvaluationContexts.ScopedFrames
public import Mettapedia.GSLT.Control.DeclaredFramesControls

/-!
# Controls: ports, elements and cuts have addresses

**FullLambda.** The redex under `Lam` has no address in the value encoding
(`UnrestrictedControls.fullLambda_body_unaddressed`). In the scoped encoding it has one, the port
of `Lam`'s argument: `λx. (λy. y) x` steps to `λx. x` at `[port 0]` (`fullLambda_body_addressed`).
`Beta` is name-generic, so on scoped values FullLambda's addressed step is its framed step
(`fullLambda_scoped_iff`). Under a binder of two variables the redex has the address `[port 0]`
too, opened at two distinct names (`twoBinder_body_addressed`).

**Rho.** A process inside a parallel bag steps at the occurrence that holds it
(`rho_bag_addressed`). `Comm` as written reads a bag of exactly an input and an output: beside a
third process the two are the part of the cut `[group [consume, consume, stay]]`
(`rho_cut_addressed`), while in the bag of the two alone they are the root, and no cut
(`rho_whole_no_cut`). A quoted process has no address that steps, whatever it holds
(`rho_quote_inert_addressed`).

**Sets keep, bags consume.** With a set's elements as frames, the element `A` of `{A}` turning
into `B` gives `{B}` when consumed and `{B, A}` when kept (`set_consume`, `set_keep`); an element
of a bag cannot be kept (`bag_no_keep`). A cut of a set may keep its whole part
(`set_cut_keeps`); a cut of a bag cannot keep (`bag_cut_no_retain`).

**Vectors cut segments, and the empty part is the unit.** A segment of a vector contracts in its
place (`vec_segment`), and the empty part of a bag is its unit, so a rule from the unit adds its
contractum beside the members (`bag_unit_part`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EvaluationContexts.ScopedFramesControls

open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Substitution (openBVar)
open Mettapedia.GSLT.LanguageDef.Pattern (renameFVars)
open Mettapedia.GSLT.Control (FrameSet Framed FramedAt framed_of_framedAt Equivariant swapName
  renameFVars_openBVar declared_equivariant frameIf)
open Mettapedia.GSLT.LanguageDef.NamedFreeContext (openNames)
open Mettapedia.GSLT.Control.DeclaredFramesControls
open Mettapedia.GSLT.Corpus (fullLambda)
open Mettapedia.GSLT.Compilation.EvaluationScopedValues (scope)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions
  (Selector Address)

/-! ## FullLambda: the body of `Lam` has an address -/

/-- **Positive control: a lambda body steps through its port.** -/
theorem fullLambda_body_addressed :
    ScopedFramed (FrameSet.declared fullLambda) beta (scope lamRedex) [.port 0] (scope lamId) :=
  scoped_of_framedAt _ _ (FramedAt.port (i := 0)
    (b := .lambda none (.apply "App" [.apply "Lam" [.lambda none (.bvar 0)], .bvar 0])) (body' := .bvar 0)
    [] rfl rfl rfl fun xs length _ _ => match xs, length with
      | [x], _ => .root ⟨.bvar 0, .fvar x, by simp [openNames, openBVar], by simp [openNames, openBVar]⟩)

/-- **Positive control: a redex under a binder of two variables steps through its port.** -/
theorem twoBinder_body_addressed :
    ScopedFramed twoBinderFrames beta (scope twoRedex) [.port 0] (scope twoReduct) :=
  scoped_of_framedAt _ _ (FramedAt.port (i := 0)
    (b := .multiLambda 2 [] (.apply "App" [.apply "Lam" [.lambda none (.bvar 0)], .bvar 1]))
    (body' := .bvar 1) [] rfl rfl rfl fun xs length _ _ => match xs, length with
      | [x, y], _ => .root ⟨.bvar 0, .fvar y, by simp [openNames, openBVar], by simp [openNames, openBVar]⟩)

/-- `Beta` reads no names. -/
theorem beta_equivariant : Equivariant beta := by
  rintro a b r r' ⟨body, arg, rfl, rfl⟩
  exact ⟨renameFVars (swapName a b) body, renameFVars (swapName a b) arg, by simp [renameFVars],
    renameFVars_openBVar _ _ _ 0⟩

/-- **On scoped values FullLambda's addressed step is its framed step.** -/
theorem fullLambda_scoped_iff (s : Pattern) (z : Tree) :
    (∃ p, ScopedFramed (FrameSet.declared fullLambda) beta (scope s) p z) ↔
      ∃ v, Framed (FrameSet.declared fullLambda) beta s v ∧ scope v = z :=
  scoped_framed_iff (declared_equivariant fullLambda) beta_equivariant s z

/-! ## Rho: bag elements have addresses, quotes stay inert -/

/-- **Positive control: a Rho bag element steps at its occurrence.** -/
theorem rho_bag_addressed :
    ScopedFramed (FrameSet.declared rhoCalc) comm (scope (.collection .hashBag [redex, .apply "PZero" []] none))
      [.consume 0] (scope (.collection .hashBag [reduct, .apply "PZero" []] none)) :=
  scoped_of_framedAt _ _ (FramedAt.consume (i := 0) rfl rfl (.root comm_redex))

/-- **Positive control: a cut of a Rho bag has an address.** `Comm` contracts the input and the
output, the part of the cut that consumes them, and the reduct is merged beside `q`. -/
theorem rho_cut_addressed (q : Pattern) :
    ScopedFramed (FrameSet.declared rhoCalc) comm
      (scope (.collection .hashBag
        [.apply "PInput" [chan, .lambda none (.apply "PDrop" [.bvar 0])],
          .apply "POutput" [chan, .apply "PZero" []], q] none))
      [.group [.consume, .consume, .stay]]
      (scope (.collection .hashBag [.apply "PDrop" [chan], q] none)) :=
  scoped_of_framedAt _ _ (FramedAt.group (y := reduct) (rho_cuts _ _) (by decide)
    ⟨rfl, by decide, by decide, by decide⟩ comm_redex)

/-- **Negative control: the bag of the redex alone has no cut that consumes it**: that is the
root. -/
theorem rho_whole_no_cut (z : Tree) :
    ¬ ScopedFramed (FrameSet.declared rhoCalc) comm (scope redex) [.group [.consume, .consume]] z := by
  intro step
  obtain ⟨v, at', -⟩ := (scoped_framedAt_iff _ _ _ _ z).mp step
  cases at' with
  | group _ _ cut => exact not_cut_whole cut

/-- **Negative control: a quoted process stays inert**: no address of `@{ @0?(y). *y | @0!(0) }`
steps under Rho's frames. -/
theorem rho_quote_inert_addressed (p : Address) (z : Tree) :
    ¬ ScopedFramed (FrameSet.declared rhoCalc) comm (scope (.apply "NQuote" [redex])) p z := by
  intro step
  obtain ⟨v, at', -⟩ := (scoped_framedAt_iff _ _ _ p z).mp step
  exact rho_quote_inert v (framed_of_framedAt at')

/-- `Comm` reads no names. -/
theorem comm_equivariant : Equivariant comm := by
  rintro a b r r' ⟨n, p, q, rfl, rfl⟩
  exact ⟨renameFVars (swapName a b) n, renameFVars (swapName a b) p, renameFVars (swapName a b) q,
    by simp [renameFVars], by simp [renameFVars, renameFVars_openBVar]⟩

/-! ## Sets keep, bags consume -/

/-- Every element of a set is a frame; nothing else is. -/
def setFrames : FrameSet :=
  ⟨fun _ _ _ _ => none, fun _ _ _ _ => none, fun _ ct _ _ _ => frameIf (ct == .hashSet),
    fun _ _ _ _ => none⟩

/-- `A ~> B`. -/
def turn (t u : Pattern) : Prop := t = .apply "A" [] ∧ u = .apply "B" []

/-- A consumed element of a set is replaced. -/
theorem set_consume :
    ScopedFramed setFrames turn (scope (.collection .hashSet [.apply "A" []] none)) [.consume 0]
      (scope (.collection .hashSet [.apply "B" []] none)) :=
  scoped_of_framedAt _ _ (FramedAt.consume (i := 0) rfl rfl (.root ⟨rfl, rfl⟩))

/-- A kept element of a set stays beside its contractum. -/
theorem set_keep :
    ScopedFramed setFrames turn (scope (.collection .hashSet [.apply "A" []] none)) [.keep 0]
      (scope (.collection .hashSet [.apply "B" [], .apply "A" []] none)) :=
  scoped_of_framedAt _ _ (FramedAt.keep (i := 0) rfl rfl (.root ⟨rfl, rfl⟩))

/-- **Negative control: an element of a bag cannot be kept.** -/
theorem bag_no_keep (frames : FrameSet) (p : Address) (z : Tree) :
    ¬ ScopedFramed frames turn (scope (.collection .hashBag [.apply "A" []] none)) (.keep 0 :: p) z := by
  intro step
  obtain ⟨v, at', -⟩ := (scoped_framedAt_iff _ _ _ _ z).mp step
  cases at'

/-! ## Cuts of sets, bags and vectors -/

/-- Every element of a collection is a frame, and every collection flattens with unit `Zero`, so its
cuts are places. -/
def cutFrames : FrameSet :=
  ⟨fun _ _ _ _ => none, fun _ _ _ _ => none, fun _ _ _ _ _ => some (),
    fun _ _ _ _ => some (some "Zero", ())⟩

/-- A constant. -/
def atom (label : String) : Pattern := .apply label []

/-- `{A, B} ~> C`, on a set. -/
def both (t u : Pattern) : Prop := t = .collection .hashSet [atom "A", atom "B"] none ∧ u = atom "C"

/-- **A cut of a set keeps its part**: `{A, B}` gives `{C, A, B}`. -/
theorem set_cut_keeps :
    ScopedFramed cutFrames both (scope (.collection .hashSet [atom "A", atom "B"] none))
      [.group [.retain, .retain]] (scope (.collection .hashSet [atom "C", atom "A", atom "B"] none)) := by
  have step : FramedAt cutFrames both (.collection .hashSet [atom "A", atom "B"] none) [.group [.retain, .retain]]
      (.collection .hashSet [atom "C", atom "A", atom "B"] none) :=
    FramedAt.group (ct := .hashSet) (elems := [atom "A", atom "B"]) (rest := none) (unit := some "Zero")
      (codes := [.retain, .retain]) (y := atom "C") rfl (by decide) ⟨rfl, by decide, by decide, by decide⟩
      ⟨rfl, rfl⟩
  exact scoped_of_framedAt _ _ step

/-- **Negative control: a cut of a bag cannot keep.** -/
theorem bag_cut_no_retain (root : Pattern → Pattern → Prop) (z : Tree) :
    ¬ ScopedFramed cutFrames root (scope (.collection .hashBag [atom "A", atom "B"] none))
      [.group [.retain, .retain]] z := by
  intro step
  obtain ⟨v, at', -⟩ := (scoped_framedAt_iff _ _ _ _ z).mp step
  cases at' with
  | group _ _ cut => exact absurd (cut.retain .retain (by simp) rfl) (by decide)

/-- `[A, B] ~> D`, on a vector. -/
def joinAB (t u : Pattern) : Prop := t = .collection .vec [atom "A", atom "B"] none ∧ u = atom "D"

/-- **A segment of a vector contracts in its place**: `[X, A, B]` gives `[X, D]`. -/
theorem vec_segment :
    ScopedFramed cutFrames joinAB (scope (.collection .vec [atom "X", atom "A", atom "B"] none))
      [.segment 1 2] (scope (.collection .vec [atom "X", atom "D"] none)) := by
  have step : FramedAt cutFrames joinAB (.collection .vec [atom "X", atom "A", atom "B"] none) [.segment 1 2]
      (.collection .vec [atom "X", atom "D"] none) :=
    FramedAt.segment (elems := [atom "X", atom "A", atom "B"]) (rest := none) (unit := some "Zero")
      (start := 1) (len := 2) (y := atom "D") rfl ⟨by decide, by decide, by decide⟩ ⟨rfl, rfl⟩
  exact scoped_of_framedAt _ _ step

/-- `Zero ~> A`, from the unit. -/
def spawn (t u : Pattern) : Prop := t = atom "Zero" ∧ u = atom "A"

/-- **The empty part of a bag is its unit**: a rule from the unit contracts the empty part of `{B}`,
and its contractum is merged beside `B`. -/
theorem bag_unit_part :
    ScopedFramed cutFrames spawn (scope (.collection .hashBag [atom "B"] none)) [.group [.stay]]
      (scope (.collection .hashBag [atom "A", atom "B"] none)) := by
  have step : FramedAt cutFrames spawn (.collection .hashBag [atom "B"] none) [.group [.stay]]
      (.collection .hashBag [atom "A", atom "B"] none) :=
    FramedAt.group (ct := .hashBag) (elems := [atom "B"]) (rest := none) (unit := some "Zero")
      (codes := [.stay]) (y := atom "A") rfl (by decide) ⟨rfl, by decide, by decide, by decide⟩ ⟨rfl, rfl⟩
  exact scoped_of_framedAt _ _ step

/-! ## Axiom audit -/

#print axioms fullLambda_body_addressed
#print axioms twoBinder_body_addressed
#print axioms fullLambda_scoped_iff
#print axioms rho_bag_addressed
#print axioms rho_cut_addressed
#print axioms rho_whole_no_cut
#print axioms rho_quote_inert_addressed
#print axioms comm_equivariant
#print axioms set_consume
#print axioms set_keep
#print axioms bag_no_keep
#print axioms set_cut_keeps
#print axioms bag_cut_no_retain
#print axioms vec_segment
#print axioms bag_unit_part

end Mettapedia.GSLT.Compilation.Hosting.EvaluationContexts.ScopedFramesControls
