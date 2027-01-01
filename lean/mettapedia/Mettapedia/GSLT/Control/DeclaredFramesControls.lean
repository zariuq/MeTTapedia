module

public import Mettapedia.GSLT.Control.DeclaredFrames
public import Mettapedia.GSLT.Corpus.FullLambda

/-!
# Controls: the frames FullLambda and Rho declare

**FullLambda** declares both arguments of `App` and the body of `Lam`, by its congruence rules
`AppLeft`, `AppRight` and `LamBody`. The body is a port, entered by opening the bound variable,
never an argument entered as it stands (`fullLambda_frames`). So a redex under a binder contracts:
`Lam(^. App(Lam(^.#0), #0))` steps to `Lam(^.#0)` by `Beta` at every opened name
(`fullLambda_body_contracts`).

**A binder of two variables** is a port opened at two distinct names: a redex under it contracts
(`twoBinder_body_contracts`), and a rule that needs its two variables to be one name never fires
under it, because the names are distinct (`twoBinder_names_distinct`). A congruence rule under such
a binder declares the port whatever the display names (`twoBody_declares_port`); one whose sides
bind different numbers of variables declares none (`arity_mismatch_no_port`).

**Rho** declares the elements of a parallel bag, by `ParCong`, and, since its bags flatten with
unit `0`, their cuts (`rho_frames`). A process inside a bag steps (`rho_bag_contracts`). `Comm` as
written reads a bag of exactly an input and an output; inside a larger bag, the cut that consumes
the two contracts them and merges the reduct beside the process that stays (`rho_cut_contracts`).
The whole bag and a single consumed member are no cuts (`not_cut_whole`, `not_cut_single`). A
quoted process does not step, whatever it holds (`rho_quote_inert`), although the unrestricted
step, which enters every argument, contracts inside the same quote (`rho_quote_unrestricted`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.DeclaredFramesControls

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Substitution (openBVar)
open Mettapedia.GSLT.Control (FrameSet Framed SortedFramed framed_apply_root framed_apply_cases
  binderOf binderOf_multiLambda withBody)
open Mettapedia.GSLT.LanguageDef.NamedFreeContext (openNames)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions
  (Take Cut)
open Mettapedia.GSLT.Corpus (fullLambda)

/-! ## FullLambda: a redex under a binder contracts -/

/-- **The frames FullLambda declares**: both arguments of `App`, and the body of `Lam` as a port,
not as an argument. -/
theorem fullLambda_frames (f a b : Pattern) :
    (FrameSet.declared fullLambda).argument () "App" [f, a] 0 = some () ∧
      (FrameSet.declared fullLambda).argument () "App" [f, a] 1 = some () ∧
      ((FrameSet.declared fullLambda).port () "Lam" [b] 0).isSome = true ∧
      (FrameSet.declared fullLambda).argument () "Lam" [b] 0 = none :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `Beta` of FullLambda: `App(Lam(^.b), a)` contracts to `b` with `a` for its bound variable. -/
def beta (t u : Pattern) : Prop :=
  ∃ b a, t = .apply "App" [.apply "Lam" [.lambda none b], a] ∧ u = openBVar 0 a b

/-- `λx. (λy. y) x`. -/
def lamRedex : Pattern :=
  .apply "Lam" [.lambda none (.apply "App" [.apply "Lam" [.lambda none (.bvar 0)], .bvar 0])]

/-- `λx. x`. -/
def lamId : Pattern := .apply "Lam" [.lambda none (.bvar 0)]

/-- **Positive control: a lambda body contracts under FullLambda.** The body of `λx. (λy. y) x`,
opened at any name `x`, is the redex `(λy. y) x`; it contracts to `x`, closed back to `λx. x`. -/
theorem fullLambda_body_contracts : Framed (FrameSet.declared fullLambda) beta lamRedex lamId := by
  refine SortedFramed.port (i := 0)
    (b := .lambda none (.apply "App" [.apply "Lam" [.lambda none (.bvar 0)], .bvar 0])) (body' := .bvar 0)
    [] rfl rfl rfl (fun xs length _ _ => ?_)
  match xs, length with
  | [x], _ => exact .root ⟨.bvar 0, .fvar x, by simp [openNames, openBVar], by simp [openNames, openBVar]⟩

/-! ## A binder of two variables -/

/-- The body of a binder of two variables is a port, and nothing else is a frame. -/
def twoBinderFrames : FrameSet :=
  ⟨fun _ _ _ _ => none, fun _ c _ i => if c = "Two" ∧ i = 0 then some fun _ => () else none,
    fun _ _ _ _ _ => none, fun _ _ _ _ => none⟩

/-- `Two(^(x, y). (λz. z) y)`. -/
def twoRedex : Pattern :=
  .apply "Two" [.multiLambda 2 [] (.apply "App" [.apply "Lam" [.lambda none (.bvar 0)], .bvar 1])]

/-- `Two(^(x, y). y)`. -/
def twoReduct : Pattern := .apply "Two" [.multiLambda 2 [] (.bvar 1)]

/-- **Positive control: a redex under a binder of two variables contracts.** Its body, opened at
any two distinct names `x, y`, is `(λz. z) y`; it contracts to `y`, closed back over both. -/
theorem twoBinder_body_contracts : Framed twoBinderFrames beta twoRedex twoReduct := by
  refine SortedFramed.port (i := 0)
    (b := .multiLambda 2 [] (.apply "App" [.apply "Lam" [.lambda none (.bvar 0)], .bvar 1]))
    (body' := .bvar 1) [] rfl rfl rfl (fun xs length _ _ => ?_)
  match xs, length with
  | [x, y], _ =>
      exact .root ⟨.bvar 0, .fvar y, by simp [openNames, openBVar], by simp [openNames, openBVar]⟩

/-- A congruence under a binder of two variables, with other display names on each side. -/
def twoBody (k : Nat) : RewriteRule :=
  { name := "TwoBody", typeContext := [], premises := [.congruence (.fvar "S") (.fvar "T")],
    left := .apply "Two" [.multiLambda 2 ["a", "b"] (.fvar "S")],
    right := .apply "Two" [.multiLambda k ["c", "d"] (.fvar "T")] }

/-- A language whose only rule is `twoBody k`. -/
def twoBodyLang (k : Nat) : LanguageDef.Source :=
  { name := "TwoBody", types := [], terms := [], equations := [], rewrites := [twoBody k] }

/-- **A congruence under a binder of two variables declares the port**, whatever the display
names. -/
theorem twoBody_declares_port (b : Pattern) :
    ((FrameSet.declared (twoBodyLang 2)).port () "Two" [b] 0).isSome = true := rfl

/-- **Negative control: sides binding different numbers of variables declare no port.** -/
theorem arity_mismatch_no_port (b : Pattern) :
    (FrameSet.declared (twoBodyLang 3)).port () "Two" [b] 0 = none := rfl

/-- A rule that needs both arguments of `Pair` to be one term. -/
def same (t u : Pattern) : Prop := ∃ a, t = .apply "Pair" [a, a] ∧ u = .apply "Done" []

/-- **Negative control: the two variables are opened at distinct names.** Under
`Two(^(x, y). Pair(x, y))` the rule `same` would fire if both variables were one name; they never
are, so nothing steps. -/
theorem twoBinder_names_distinct (u : Pattern) :
    ¬ Framed twoBinderFrames same (.apply "Two" [.multiLambda 2 [] (.apply "Pair" [.bvar 0, .bvar 1])]) u := by
  intro step
  rcases framed_apply_cases step with ⟨_, same, -⟩ | ⟨_, _, _, frame, -⟩ |
      ⟨i, b, n, body, body', avoid, opened, frame, at', binder, inner, -⟩
  · simp at same
  · cases frame
  · obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset avoid.toFinset
    obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (x :: avoid).toFinset
    simp only [List.mem_toFinset, List.mem_cons, not_or] at hx hy
    rcases i with _ | i
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at at'
      subst at'
      simp only [binderOf_multiLambda, Option.some.injEq, Prod.mk.injEq] at binder
      obtain ⟨rfl, rfl⟩ := binder
      have moved := inner [x, y] rfl (by simp [Ne.symm hy.1])
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro z (rfl | rfl); exacts [hx, hy.2])
      simp [openNames, openBVar] at moved
      rcases framed_apply_cases moved with ⟨_, same, -⟩ | ⟨_, _, _, frame, -⟩ |
          ⟨_, _, _, _, _, _, _, frame, -⟩
      · cases same
        exact hy.1 rfl
      · cases frame
      · simp [twoBinderFrames] at frame
    · simp at at'

/-! ## Rho: a quoted process is inert -/

/-- Rho's parallel bags flatten with unit `0`, and their elements are frames, so their cuts are
places. -/
theorem rho_cutUnit : FrameSet.cutUnit rhoCalc .hashBag = some (some "PZero") := by decide

theorem rho_cuts (elems : List Pattern) (rest : Option String) :
    (FrameSet.declared rhoCalc).group () .hashBag elems rest = some (some "PZero", ()) := by
  simp [FrameSet.declared, rho_cutUnit]

/-- **The frames Rho declares**: the elements of a parallel bag and its cuts, and no argument of a
quote, an output or an input, and no port. -/
theorem rho_frames (p n q b : Pattern) (elems : List Pattern) (rest : Option String) (i : Nat) :
    (FrameSet.declared rhoCalc).element () .hashBag elems rest i = some () ∧
      (FrameSet.declared rhoCalc).group () .hashBag elems rest = some (some "PZero", ()) ∧
      (FrameSet.declared rhoCalc).argument () "NQuote" [p] i = none ∧
      (FrameSet.declared rhoCalc).argument () "POutput" [n, q] i = none ∧
      (FrameSet.declared rhoCalc).port () "PInput" [n, b] i = none ∧
      (FrameSet.declared rhoCalc).port () "NQuote" [p] i = none :=
  ⟨rfl, rho_cuts elems rest, rfl, rfl, rfl, rfl⟩

/-- `Comm` of Rho on a bag of an input and an output on one name: the input's body, with the
quoted output for its bound name. -/
def comm (t u : Pattern) : Prop :=
  ∃ n p q, t = .collection .hashBag [.apply "PInput" [n, .lambda none p], .apply "POutput" [n, q]] none ∧
    u = .collection .hashBag [openBVar 0 (.apply "NQuote" [q]) p] none

/-- The name `@0`. -/
def chan : Pattern := .apply "NQuote" [.apply "PZero" []]

/-- `{ @0?(y). *y | @0!(0) }`. -/
def redex : Pattern :=
  .collection .hashBag
    [.apply "PInput" [chan, .lambda none (.apply "PDrop" [.bvar 0])], .apply "POutput" [chan, .apply "PZero" []]]
    none

/-- `{ *@0 }`. -/
def reduct : Pattern := .collection .hashBag [.apply "PDrop" [chan]] none

theorem comm_redex : comm redex reduct :=
  ⟨chan, .apply "PDrop" [.bvar 0], .apply "PZero" [], rfl, by simp [reduct, chan, openBVar]⟩

/-- **A process inside a parallel bag steps.** -/
theorem rho_bag_contracts :
    Framed (FrameSet.declared rhoCalc) comm (.collection .hashBag [redex, .apply "PZero" []] none)
      (.collection .hashBag [reduct, .apply "PZero" []] none) :=
  SortedFramed.element (i := 0) rfl rfl (.root comm_redex)

/-- **Positive control: a cut contracts a sub-bag.** `Comm` reads a bag of exactly an input and an
output; beside another process `q`, the cut that consumes the two contracts them, and the reduct is
merged beside `q`. -/
theorem rho_cut_contracts (q : Pattern) :
    Framed (FrameSet.declared rhoCalc) comm
      (.collection .hashBag
        [.apply "PInput" [chan, .lambda none (.apply "PDrop" [.bvar 0])],
          .apply "POutput" [chan, .apply "PZero" []], q] none)
      (.collection .hashBag [.apply "PDrop" [chan], q] none) :=
  SortedFramed.group (codes := [.consume, .consume, .stay]) (y := reduct) (rho_cuts _ _) (by decide)
    ⟨rfl, by decide, by decide, by decide⟩ comm_redex

/-- **Negative control: the whole bag is no cut**; it is the root. -/
theorem not_cut_whole : ¬ Cut false [.consume, .consume] 2 := fun cut => by
  obtain ⟨k, member, kept⟩ := cut.stays
  simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at member
  exact kept member

/-- **Negative control: a single consumed member is no cut**; it is an element. -/
theorem not_cut_single : ¬ Cut false [.consume, .stay] 2 := fun cut => cut.notOccurrence (by decide)

/-- **Negative control: a quoted process is inert under Rho.** Rho declares no frame inside a
quote, and `Comm` contracts bags only, so `@{ @0?(y). *y | @0!(0) }` does not step. -/
theorem rho_quote_inert (u : Pattern) :
    ¬ Framed (FrameSet.declared rhoCalc) comm (.apply "NQuote" [redex]) u := by
  intro step
  obtain ⟨_, _, _, same, -⟩ := framed_apply_root (fun _ => rfl) (fun _ => rfl) step
  cases same

/-- The unrestricted step, which enters every argument, contracts inside the quote. -/
theorem rho_quote_unrestricted :
    Framed FrameSet.arguments comm (.apply "NQuote" [redex]) (.apply "NQuote" [reduct]) :=
  SortedFramed.argument (i := 0) rfl rfl (.root comm_redex)

/-! ## Axiom audit -/

#print axioms fullLambda_frames
#print axioms fullLambda_body_contracts
#print axioms twoBinder_body_contracts
#print axioms twoBinder_names_distinct
#print axioms twoBody_declares_port
#print axioms arity_mismatch_no_port
#print axioms rho_frames
#print axioms rho_cut_contracts
#print axioms not_cut_whole
#print axioms not_cut_single
#print axioms rho_bag_contracts
#print axioms rho_quote_inert
#print axioms rho_quote_unrestricted

end Mettapedia.GSLT.Control.DeclaredFramesControls
