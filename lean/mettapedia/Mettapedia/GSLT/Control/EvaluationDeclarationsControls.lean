module

public import Mettapedia.GSLT.Control.EvaluationDeclarations

/-!
# Controls for evaluation declarations

Terms are constructor trees (`ConTree`) with de Bruijn variables; `Lam` binds in its body and `Let` in its second argument.
Each declaration below is one point of the family of evaluation orders a declaration states.

* Call by value left to right, call by value right to left and call by name on the same beta rule: `K I Ω` reaches
  `I` by name, and by value its successor is itself.
* A pair of two reducible components: left-to-right and right-to-left evaluation step it to different terms.
* Short circuit: a lazy second operand is never evaluated, while declaring it strict loops.
* A cross-sort, binder-carrying evaluation context: a Boolean redex inside an `If` (an expression) inside a `Let`
  whose body is a binder.
* The frame machine's own decisions on these terms: focus, step to the next strict position, finish to a redex.
* Refusals: a strict value constructor, a repeated strict position, and a rule rewriting a value, each with the
  consequence that breaks the theorems when it is allowed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.Controls

open Mettapedia.Machines.Refocusing Declaration

/-- The constructors of the controls' languages. -/
inductive Op where
  | Lam | App | Let | If | Not | True | False | Zero | Succ | A | A' | B | B' | Pair | And | Loop | Rewritten
  deriving DecidableEq

/-- Constructor trees over the controls' constructors. -/
abbrev Tree : Type := ConTree Op

/-- Their term structure. -/
noncomputable abbrev tree : TermView := TermView.ofConTree Op

/-- The argument positions a constructor binds in. -/
def binds : Op → Nat → Bool
  | .Lam, 0 => true
  | .Let, 1 => true
  | _, _ => false

mutual
/-- Substitution of a closed term for the variable `k`. -/
def Tree.subst (v : Tree) : Nat → Tree → Tree
  | k, .var n => if n = k then v else if n < k then .var n else .var (n - 1)
  | k, .node c args => .node c (substArgs v c k 0 args)

/-- Substitution in the arguments of a constructor, from position `i`. -/
def substArgs (v : Tree) (c : Op) (k : Nat) : Nat → List Tree → List Tree
  | _, [] => []
  | i, a :: rest => Tree.subst v (if binds c i then k + 1 else k) a :: substArgs v c k (i + 1) rest
end

abbrev lam (b : Tree) : Tree := .node .Lam [b]
abbrev app (f a : Tree) : Tree := .node .App [f, a]
abbrev con (c : Op) : Tree := .node c []

/-! ## Beta under three evaluation orders -/

/-- The beta rule, at the root. -/
def beta : Tree → List Tree
  | .node .App [.node .Lam [b], a] => [Tree.subst a 0 b]
  | _ => []

/-- Strict positions of application, in an evaluation order. -/
def applicationOrder (order : List Nat) : Op → List Nat
  | .App => order
  | _ => []

def cbv : Declaration tree := ⟨[.Lam], applicationOrder [0, 1]⟩
def rightToLeft : Declaration tree := ⟨[.Lam], applicationOrder [1, 0]⟩
def cbn : Declaration tree := ⟨[.Lam], applicationOrder [0]⟩

theorem applicationOrder_wf {order : List Nat} (nodup : order.Nodup) :
    (⟨[.Lam], applicationOrder order⟩ : Declaration tree).WellFormed :=
  ⟨fun c => by cases c <;> first | exact nodup | exact List.nodup_nil, by
    intro c member
    obtain rfl := List.mem_singleton.mp member
    rfl⟩

theorem cbv_wf : cbv.WellFormed := applicationOrder_wf (by decide)
theorem rightToLeft_wf : rightToLeft.WellFormed := applicationOrder_wf (by decide)
theorem cbn_wf : cbn.WellFormed := applicationOrder_wf (by decide)

/-- One candidate per redex: the rule set. -/
abbrev rules (contract : Tree → List Tree) : Tree → Unit → List Tree := fun t _ => contract t

abbrev one : Tree → List Unit := fun _ => [()]

def identity : Tree := lam (.var 0)
def constant : Tree := lam (lam (.var 1))
def selfApply : Tree := lam (app (.var 0) (.var 0))
def omega : Tree := app selfApply selfApply

/-- `K I Ω`. -/
def kio : Tree := app (app constant identity) omega

/-- `(λ. I) Ω`, the term `K I Ω` reaches in one step under every order here. -/
def dropOmega : Tree := app (lam identity) omega

/-- Root of the source in the controls. -/
abbrev here : Unit := ()

theorem beta_constant : beta (app constant identity) = [lam identity] := rfl
theorem beta_drop : beta dropOmega = [identity] := rfl
theorem beta_omega : beta omega = [omega] := rfl

/-- Under call by name, `K I Ω` steps to `(λ. I) Ω` and then to `I`, a value. -/
theorem cbn_kio :
    ((cbn.strategy cbn_wf one (rules beta)).source (cbn.decompose here)).step kio = [dropOmega] ∧
    ((cbn.strategy cbn_wf one (rules beta)).source (cbn.decompose here)).step dropOmega = [identity] ∧
    ((cbn.strategy cbn_wf one (rules beta)).source (cbn.decompose here)).halted identity = true := by
  refine ⟨?_, ?_, ?_⟩
  · let f : (cbn.signature).Frame here here := ⟨⟨.App, 0, [], [omega]⟩, by decide⟩
    let r : (cbn.signature).Redex here := ⟨app constant identity, by decide, rfl⟩
    have law : cbn.decompose here kio = .redex (frameContext f) r := (cbn.unique cbn_wf here).redex (frameContext f) r
    simp only [BranchingStrategy.source, law]
    rfl
  · let r : (cbn.signature).Redex here := ⟨dropOmega, by decide, rfl⟩
    have law : cbn.decompose here dropOmega = .redex .nil r := (cbn.unique cbn_wf here).redex .nil r
    simp only [BranchingStrategy.source, law]
    rfl
  · have law : cbn.decompose here identity = .value ⟨identity, rfl⟩ := (cbn.unique cbn_wf here).value ⟨identity, rfl⟩
    simp only [BranchingStrategy.source, law]

/-- Under call by value, the argument `Ω` of `(λ. I) Ω` is evaluated first: the term's only successor is itself. -/
theorem cbv_dropOmega :
    ((cbv.strategy cbv_wf one (rules beta)).source (cbv.decompose here)).step dropOmega = [dropOmega] := by
  let f : (cbv.signature).Frame here here := ⟨⟨.App, 1, [lam identity], []⟩, by decide⟩
  let r : (cbv.signature).Redex here := ⟨omega, by decide, rfl⟩
  have law : cbv.decompose here dropOmega = .redex (frameContext f) r := (cbv.unique cbv_wf here).redex (frameContext f) r
  simp only [BranchingStrategy.source, law]
  rfl

/-- The guard is the declaration's: the root rule matches `(λ. I) Ω`, but call by value does not contract it there. -/
theorem cbv_guards_beta : beta dropOmega = [identity] ∧
    ¬ Lowered cbv (fun r r' => r' ∈ contracta one (rules beta) r) dropOmega identity := by
  refine ⟨rfl, fun lowered => ?_⟩
  have irreducible : ∀ r r', r' ∈ contracta one (rules beta) r → cbv.isValue r = false := by
    intro r r' member
    cases r with
    | var _ => rfl
    | node c args => cases c <;> first | rfl | exact absurd (show r' ∈ ([] : List Tree) from member) List.not_mem_nil
  have := (source_step_iff cbv_wf here irreducible dropOmega identity).mpr lowered
  rw [cbv_dropOmega] at this
  exact absurd (List.mem_singleton.mp this) (by intro same; cases same)

/-- Call by value right to left also evaluates `Ω` before contracting. -/
theorem rightToLeft_dropOmega :
    ((rightToLeft.strategy rightToLeft_wf one (rules beta)).source (rightToLeft.decompose here)).step dropOmega =
      [dropOmega] := by
  let f : (rightToLeft.signature).Frame here here := ⟨⟨.App, 0, [lam identity], []⟩, by decide⟩
  let r : (rightToLeft.signature).Redex here := ⟨omega, by decide, rfl⟩
  have law : rightToLeft.decompose here dropOmega = .redex (frameContext f) r :=
    (rightToLeft.unique rightToLeft_wf here).redex (frameContext f) r
  simp only [BranchingStrategy.source, law]
  rfl

/-! ## The order of evaluation is observable -/

/-- Two reducible constants and a strict pair. -/
def components : Tree → List Tree
  | .node .A [] => [con .A']
  | .node .B [] => [con .B']
  | _ => []

/-- Strict positions of a pair, in an evaluation order. -/
def pairOrder (order : List Nat) : Op → List Nat
  | .Pair => order
  | _ => []

def pairLeft : Declaration tree := ⟨[.A', .B'], pairOrder [0, 1]⟩
def pairRight : Declaration tree := ⟨[.A', .B'], pairOrder [1, 0]⟩

theorem pairOrder_wf {order : List Nat} (nodup : order.Nodup) :
    (⟨[.A', .B'], pairOrder order⟩ : Declaration tree).WellFormed :=
  ⟨fun c => by cases c <;> first | exact nodup | exact List.nodup_nil, by
    intro c member
    cases c <;> first | rfl | exact absurd (show _ ∈ ([.A', .B'] : List Op) from member) (by decide)⟩

theorem pairLeft_wf : pairLeft.WellFormed := pairOrder_wf (by decide)
theorem pairRight_wf : pairRight.WellFormed := pairOrder_wf (by decide)

def pairAB : Tree := .node .Pair [con .A, con .B]

/-- **Left to right and right to left differ**: the same pair steps to different terms. -/
theorem order_witness :
    ((pairLeft.strategy pairLeft_wf one (rules components)).source (pairLeft.decompose here)).step pairAB =
      [.node .Pair [con .A', con .B]] ∧
    ((pairRight.strategy pairRight_wf one (rules components)).source (pairRight.decompose here)).step pairAB =
      [.node .Pair [con .A, con .B']] := by
  constructor
  · let f : (pairLeft.signature).Frame here here := ⟨⟨.Pair, 0, [], [con .B]⟩, by decide⟩
    let r : (pairLeft.signature).Redex here := ⟨con .A, by decide, rfl⟩
    have law : pairLeft.decompose here pairAB = .redex (frameContext f) r := (pairLeft.unique pairLeft_wf here).redex (frameContext f) r
    simp only [BranchingStrategy.source, law]
    rfl
  · let f : (pairRight.signature).Frame here here := ⟨⟨.Pair, 0, [con .A], []⟩, by decide⟩
    let r : (pairRight.signature).Redex here := ⟨con .B, by decide, rfl⟩
    have law : pairRight.decompose here pairAB = .redex (frameContext f) r :=
      (pairRight.unique pairRight_wf here).redex (frameContext f) r
    simp only [BranchingStrategy.source, law]
    rfl

/-! ## Short circuit -/

def shortRules : Tree → List Tree
  | .node .And [.node .True [], y] => [y]
  | .node .And [.node .False [], _] => [con .False]
  | .node .Loop [] => [con .Loop]
  | _ => []

/-- Strict positions of a conjunction, in an evaluation order. -/
def conjunctionOrder (order : List Nat) : Op → List Nat
  | .And => order
  | _ => []

def shortCircuit : Declaration tree := ⟨[.True, .False], conjunctionOrder [0]⟩
def bothStrict : Declaration tree := ⟨[.True, .False], conjunctionOrder [0, 1]⟩

theorem conjunctionOrder_wf {order : List Nat} (nodup : order.Nodup) :
    (⟨[.True, .False], conjunctionOrder order⟩ : Declaration tree).WellFormed :=
  ⟨fun c => by cases c <;> first | exact nodup | exact List.nodup_nil, by
    intro c member
    cases c <;> first | rfl | exact absurd (show _ ∈ ([.True, .False] : List Op) from member) (by decide)⟩

theorem shortCircuit_wf : shortCircuit.WellFormed := conjunctionOrder_wf (by decide)
theorem bothStrict_wf : bothStrict.WellFormed := conjunctionOrder_wf (by decide)

def falseAndLoop : Tree := .node .And [con .False, con .Loop]

/-- The lazy operand is not evaluated: `False ∧ Loop` steps to `False`. Declared strict, it loops. -/
theorem shortCircuit_witness :
    ((shortCircuit.strategy shortCircuit_wf one (rules shortRules)).source (shortCircuit.decompose here)).step
        falseAndLoop = [con .False] ∧
    ((bothStrict.strategy bothStrict_wf one (rules shortRules)).source (bothStrict.decompose here)).step
        falseAndLoop = [falseAndLoop] := by
  constructor
  · let r : (shortCircuit.signature).Redex here := ⟨falseAndLoop, by decide, rfl⟩
    have law : shortCircuit.decompose here falseAndLoop = .redex .nil r :=
      (shortCircuit.unique shortCircuit_wf here).redex .nil r
    simp only [BranchingStrategy.source, law]
    rfl
  · let f : (bothStrict.signature).Frame here here := ⟨⟨.And, 1, [con .False], []⟩, by decide⟩
    let r : (bothStrict.signature).Redex here := ⟨con .Loop, by decide, rfl⟩
    have law : bothStrict.decompose here falseAndLoop = .redex (frameContext f) r :=
      (bothStrict.unique bothStrict_wf here).redex (frameContext f) r
    simp only [BranchingStrategy.source, law]
    rfl

/-! ## A cross-sort, binder-carrying context -/

def letRules : Tree → List Tree
  | .node .Let [v, b] => [Tree.subst v 0 b]
  | .node .If [.node .True [], t, _] => [t]
  | .node .If [.node .False [], _, e] => [e]
  | .node .Not [.node .True []] => [con .False]
  | .node .Not [.node .False []] => [con .True]
  | _ => []

/-- `Let` evaluates its bound expression, `If` its Boolean condition and `Not` its operand. -/
def letOrder : Op → List Nat
  | .Let | .If | .Not => [0]
  | _ => []

/-- Booleans and numerals are values. -/
def multiSortLet : Declaration tree := ⟨[.True, .False, .Zero, .Succ], letOrder⟩

theorem multiSortLet_wf : multiSortLet.WellFormed :=
  ⟨fun c => by cases c <;> decide, by
    intro c member
    cases c <;> first | rfl |
      exact absurd (show _ ∈ ([.True, .False, .Zero, .Succ] : List Op) from member) (by decide)⟩

abbrev zero : Tree := con .Zero
abbrev succ (n : Tree) : Tree := .node .Succ [n]

/-- `let x = (if not True then 0 else 1) in Succ x`. -/
def program : Tree := .node .Let [.node .If [.node .Not [con .True], zero, succ zero], succ (.var 0)]

/-- The Boolean redex is found under an `If` frame (an expression with a Boolean hole) under a `Let` frame that
carries the binder body; the run ends in the value `Succ (Succ Zero)`. -/
theorem multiSortLet_run :
    ((multiSortLet.strategy multiSortLet_wf one (rules letRules)).source (multiSortLet.decompose here)).step program =
      [.node .Let [.node .If [con .False, zero, succ zero], succ (.var 0)]] ∧
    ((multiSortLet.strategy multiSortLet_wf one (rules letRules)).source (multiSortLet.decompose here)).step
        (.node .Let [.node .If [con .False, zero, succ zero], succ (.var 0)]) =
      [.node .Let [succ zero, succ (.var 0)]] ∧
    ((multiSortLet.strategy multiSortLet_wf one (rules letRules)).source (multiSortLet.decompose here)).step
        (.node .Let [succ zero, succ (.var 0)]) = [succ (succ zero)] ∧
    ((multiSortLet.strategy multiSortLet_wf one (rules letRules)).source (multiSortLet.decompose here)).halted
        (succ (succ zero)) = true := by
  let bindLet : (multiSortLet.signature).Frame here here := ⟨⟨.Let, 0, [], [succ (.var 0)]⟩, by decide⟩
  let condition : (multiSortLet.signature).Frame here here := ⟨⟨.If, 0, [], [zero, succ zero]⟩, by decide⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · let r : (multiSortLet.signature).Redex here := ⟨.node .Not [con .True], by decide, rfl⟩
    have law : multiSortLet.decompose here program = .redex ((frameContext bindLet).cons condition) r :=
      (multiSortLet.unique multiSortLet_wf here).redex ((frameContext bindLet).cons condition) r
    simp only [BranchingStrategy.source, law]
    rfl
  · let r : (multiSortLet.signature).Redex here := ⟨.node .If [con .False, zero, succ zero], by decide, rfl⟩
    have law : multiSortLet.decompose here (.node .Let [.node .If [con .False, zero, succ zero], succ (.var 0)]) =
        .redex (frameContext bindLet) r := (multiSortLet.unique multiSortLet_wf here).redex (frameContext bindLet) r
    simp only [BranchingStrategy.source, law]
    rfl
  · let r : (multiSortLet.signature).Redex here := ⟨.node .Let [succ zero, succ (.var 0)], by decide, rfl⟩
    have law : multiSortLet.decompose here (.node .Let [succ zero, succ (.var 0)]) = .redex .nil r :=
      (multiSortLet.unique multiSortLet_wf here).redex .nil r
    simp only [BranchingStrategy.source, law]
    rfl
  · have law : multiSortLet.decompose here (succ (succ zero)) = .value ⟨succ (succ zero), rfl⟩ :=
      (multiSortLet.unique multiSortLet_wf here).value ⟨succ (succ zero), rfl⟩
    simp only [BranchingStrategy.source, law]

/-! ## The frame machine's decisions -/

/-- Focus: a strict constructor descends to its first strict position. -/
theorem focus_decision :
    (cbv.traversal cbv_wf).inspect here dropOmega =
      .descend (inner := here) (lam identity) (⟨⟨.App, 0, [], [omega]⟩, by decide⟩ : (cbv.signature).Frame here here) := rfl

/-- Step: a value at the first strict position resumes at the next one. -/
theorem step_decision :
    ((cbv.traversal cbv_wf).resume (outer := here) (inner := here) (⟨⟨.App, 0, [], [omega]⟩, by decide⟩ : (cbv.signature).Frame here here)
        (⟨lam identity, rfl⟩ : (cbv.signature).Value here) : Decision cbv.signature here) =
      .descend (inner := here) omega (⟨⟨.App, 1, [lam identity], []⟩, by decide⟩ : (cbv.signature).Frame here here) := rfl

/-- Finish: after the last strict position, the filled term is a redex. -/
theorem finish_decision :
    ((cbv.traversal cbv_wf).resume (outer := here) (inner := here) (⟨⟨.App, 1, [lam identity], []⟩, by decide⟩ : (cbv.signature).Frame here here)
        (⟨identity, rfl⟩ : (cbv.signature).Value here) : Decision cbv.signature here) =
      .redex ⟨app (lam identity) identity, by decide, rfl⟩ := rfl

/-- A lazy constructor that is no value is contracted in place. -/
theorem lazy_decision : (shortCircuit.traversal shortCircuit_wf).inspect here (con .Loop) =
    .redex ⟨con .Loop, by decide, rfl⟩ := rfl

/-! ## Refusals -/

/-- **A strict value constructor** is refused: filling its licensed frame gives a value, which resumption would
present as a redex. -/
def strictValue : Declaration tree := ⟨[.Lam], fun | .Lam => [0] | _ => []⟩

theorem strictValue_refused : ¬ strictValue.WellFormed ∧
    Licensed (d := strictValue) ⟨.Lam, 0, [], []⟩ ∧
    strictValue.isValue (Slot.plug ⟨.Lam, 0, [], []⟩ (.var 0)) = true :=
  ⟨fun wf => by simpa [strictValue] using wf.valuesLazy .Lam (List.mem_singleton.mpr rfl), by decide, rfl⟩

/-- **A repeated strict position** is refused: after its first visit, the frame at its second has no licence, since
the position it waits on is its own hole. -/
def repeated : Declaration tree := ⟨[.A', .B'], pairOrder [0, 0]⟩

theorem repeated_refused : ¬ repeated.WellFormed ∧
    Licensed (d := repeated) ⟨.Pair, 0, [], [con .B]⟩ ∧
    ¬ Licensed (d := repeated) ⟨.Pair, 1, [], [con .B]⟩ :=
  ⟨fun wf => by simpa [repeated, pairOrder] using wf.nodup .Pair, by decide,
    by decide⟩

/-- **A rule rewriting a value** is refused: the elaborated rules step the value, the reduction semantics does not. -/
def valueRule : Tree → List Tree
  | .node .Lam [_] => [con .Rewritten]
  | _ => []

theorem valueRule_refused :
    Lowered cbv (fun r r' => r' ∈ contracta one (rules valueRule) r) identity (con .Rewritten) ∧
    ((cbv.strategy cbv_wf one (rules valueRule)).source (cbv.decompose here)).step identity = [] := by
  refine ⟨.rule (by decide)
    (show con .Rewritten ∈ valueRule identity ++ [] from List.mem_append_left _ (List.mem_singleton.mpr rfl)), ?_⟩
  have law : cbv.decompose here identity = .value ⟨identity, rfl⟩ := (cbv.unique cbv_wf here).value ⟨identity, rfl⟩
  simp only [BranchingStrategy.source, law]

/-! ## Readiness and licensing are decided -/

/-- `Ω`'s strict arguments are values; those of `(λ. I) Ω` are not. -/
theorem ready_decided : cbv.Ready omega ∧ ¬ cbv.Ready dropOmega := by decide

/-- The second position of an application is licensed only after a value at the first. -/
theorem licensed_decided :
    Licensed (d := cbv) ⟨.App, 1, [lam identity], []⟩ ∧ ¬ Licensed (d := cbv) ⟨.App, 1, [omega], []⟩ := by decide

end Mettapedia.GSLT.Control.Controls
