import Mettapedia.Logic.TierZero.EvidenceCalls
import Lean.Data.Json

/-!
# Readback of the iterated congruence specimen

This interprets the exported syntax of the fixture. The same ordinary graph
checker checks the leaf rules and the expanded call. Identities in the
publication report are checked as data, and give no native permission.
-/

set_option autoImplicit false

namespace EvidenceCallSpecimen

open Lean Mettapedia.Logic Mettapedia.Logic.DerivationGraph
open Mettapedia.Logic.TierZero.EvidenceCalls

inductive Expr
  | input
  | id (child : Expr)
  | wrap (child : Expr)
  deriving DecidableEq, Repr

structure Claim where
  scope : Nat
  left : Expr
  right : Expr
  support : List Nat
  deriving DecidableEq, Repr

inductive Op
  | unfoldId
  | foldId
  | compose
  | lift
  deriving DecidableEq

def Claim.lift (p : Claim) : Claim :=
  {p with left := .wrap p.left, right := .wrap p.right}

def Claim.compose (p q : Claim) : Claim :=
  ⟨p.scope, p.left, q.right, p.support ++ q.support⟩

def accepts : Op → List Claim → Claim → Bool
  | .unfoldId, [], c => decide (c.left = .id c.right)
  | .foldId, [], c => decide (c.right = .id (.id c.left))
  | .compose, [p, q], c =>
    decide (p.scope = q.scope ∧ p.right = q.left ∧ c = p.compose q)
  | .lift, [p], c => decide (c = p.lift)
  | _, _, _ => false

def rules (ps : List Claim) (c : Claim) : Prop := ∃ op, accepts op ps c = true

def interface : RuleWitness rules where
  W := Op
  isInstance := accepts
  sound op _ _ ok := ⟨op, ok⟩
  complete _ _ := id

abbrev ProofNode := Node Claim interface.W Unit

def Expr.denote {A : Type} (f : A → A) (x : A) : Expr → A
  | .input => x
  | .id e => e.denote f x
  | .wrap e => f (e.denote f x)

def Claim.holds {A : Type} (f : A → A) (x : A) (c : Claim) : Prop :=
  c.left.denote f x = c.right.denote f x

theorem rule_denotes {A : Type} (f : A → A) (x : A) (ps : List Claim) (c : Claim)
    (rule : rules ps c) (prem : ∀ p ∈ ps, p.holds f x) : c.holds f x := by
  obtain ⟨op, valid⟩ := rule
  cases op with
  | unfoldId =>
    cases ps with
    | cons => simp [accepts] at valid
    | nil =>
      have eq : c.left = .id c.right := of_decide_eq_true valid
      simp [Claim.holds, eq, Expr.denote]
  | foldId =>
    cases ps with
    | cons => simp [accepts] at valid
    | nil =>
      have eq : c.right = .id (.id c.left) := of_decide_eq_true valid
      simp [Claim.holds, eq, Expr.denote]
  | compose =>
    match ps with
    | [] | [_] | _ :: _ :: _ :: _ => simp [accepts] at valid
    | [p, q] =>
      have join : p.scope = q.scope ∧ p.right = q.left ∧ c = p.compose q :=
        of_decide_eq_true valid
      have before := prem p (by simp)
      have after := prem q (by simp)
      change p.left.denote f x = p.right.denote f x at before
      change q.left.denote f x = q.right.denote f x at after
      rw [join.2.2]
      exact before.trans ((congrArg (Expr.denote f x) join.2.1).trans after)
  | lift =>
    match ps with
    | [] | _ :: _ :: _ => simp [accepts] at valid
    | [p] =>
      have eq : c = p.lift := of_decide_eq_true valid
      subst c
      exact congrArg f (prem p (by simp))

theorem derives_denotes {A : Type} (f : A → A) (x : A) {c : Claim}
    (proof : Derives rules c) : c.holds f x :=
  Derives.least _ (rule_denotes f x) proof

structure PortFact where
  occurrence : Nat
  equality : Claim
  deriving DecidableEq

abbrev View := PortFact × PortFact

structure Packet where
  exponent : Nat
  first : PortFact
  second : PortFact
  grant : Nat
  invocation : Nat
  answer : Claim

def readExpr : Nat → Json → Option Expr
  | 0, _ => none
  | _ + 1, .str "x" => some .input
  | fuel + 1, .arr #[.str "id", child] => (readExpr fuel child).map .id
  | fuel + 1, .arr #[.str "wrap", child] => (readExpr fuel child).map .wrap
  | fuel + 1, .arr #[.str "pow", power, child] => do
    let k ← power.getNat?.toOption
    guard (k ≤ 8)
    let inner ← readExpr fuel child
    return Nat.iterate Expr.wrap (2 ^ k) inner
  | _, _ => none

def readPort (fuel : Nat) : Json → Option PortFact
  | .arr #[occ, .arr #[.str "eq", scope, left, right, stamp]] => do
    return ⟨← occ.getNat?.toOption,
      ⟨← scope.getNat?.toOption, ← readExpr fuel left, ← readExpr fuel right,
        [← stamp.getNat?.toOption]⟩⟩
  | _ => none

def readView (fuel : Nat) : Json → Option View
  | .arr #[first, second] => do return (← readPort fuel first, ← readPort fuel second)
  | _ => none

def packet (fuel : Nat) (json : Json) : Option Packet := do
  let exponent ← (json.getObjValAs? Nat "exponent").toOption
  guard (exponent ≤ 8)
  let .arr #[first, second] ← (json.getObjVal? "ports").toOption | none
  let .arr #[.str "answer", scope, grant, invocation, left, right,
      .arr #[.str "pair", p, q]] ← (json.getObjVal? "answer").toOption | none
  return ⟨exponent, ← readPort fuel first, ← readPort fuel second, ← grant.getNat?.toOption,
    ← invocation.getNat?.toOption,
    ⟨← scope.getNat?.toOption, ← readExpr fuel left, ← readExpr fuel right,
      [← p.getNat?.toOption, ← q.getNat?.toOption]⟩⟩

def congruences : Nat → Nat → Claim → List ProofNode
  | 0, _, _ => []
  | n + 1, parent, c =>
    ⟨c.lift, .lift, [parent], ()⟩ :: congruences n (parent + 1) c.lift

def block (p : Packet) : Block (O := Unit) interface :=
  let a := p.first.equality
  let b := p.second.equality
  let joined := a.compose b
  let depth := 2 ^ p.exponent
  ⟨#[a, b], ⟨joined, .compose, [0,1], ()⟩ :: congruences depth 2 joined, 2 + depth⟩

def receiver (scope exponent grant : Nat) (view : View) : Receiver Claim :=
  ⟨⟨scope, exponent, grant⟩,
    #[⟨view.1.equality, view.1.occurrence⟩, ⟨view.2.equality, view.2.occurrence⟩]⟩

def captured (p : Packet) : Call :=
  ⟨⟨p.answer.scope, p.exponent, p.grant⟩, #[⟨0,p.first.occurrence⟩,⟨1,p.second.occurrence⟩]⟩

def qualified (view : View) (p : Packet) (nonce : Nat) : Bool :=
  decide (p.invocation = nonce ∧ p.first.occurrence ≠ 0 ∧ p.second.occurrence ≠ 0 ∧
    p.first.occurrence ≠ p.second.occurrence) &&
  accepts .unfoldId [] view.1.equality && accepts .foldId [] view.2.equality

def check (scope grant nonce exponent : Nat) (view : View) (p : Packet) : Bool :=
  qualified view p nonce &&
    match prepare interface (block p) with
    | none => false
    | some proof =>
      match complete interface (receiver scope exponent grant view) (some ⟨proof, captured p⟩) with
      | none => false
      | some (answer, _) => decide (answer.judgment interface = p.answer)

theorem checked_meaning {scope grant nonce exponent : Nat} {view : View} {p : Packet}
    (ok : check scope grant nonce exponent view p = true) {A : Type} (f : A → A) (x : A) :
    p.answer.holds f x := by
  have good := (Bool.and_eq_true_iff.mp ok).1
  have left := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp good).1).2
  have right := (Bool.and_eq_true_iff.mp good).2
  unfold check at ok
  simp only [good, Bool.true_and] at ok
  cases ready : prepare interface (block p) with
  | none => simp [ready] at ok
  | some proof =>
    simp only [ready] at ok
    cases issued : complete interface (receiver scope exponent grant view) (some ⟨proof, captured p⟩) with
    | none => simp [issued] at ok
    | some result =>
      obtain ⟨claim, waiting⟩ := result
      have answer : claim.judgment interface = p.answer := of_decide_eq_true (by simpa [issued] using ok)
      have known : ∀ j ∈ (receiver scope exponent grant view).judgments, Derives rules j := by
        intro j mem
        simp [receiver, Receiver.judgments, Array.mem_def] at mem
        rcases mem with rfl | rfl
        · exact .node [] _ ⟨.unfoldId, left⟩ (by simp)
        · exact .node [] _ ⟨.foldId, right⟩ (by simp)
      exact answer ▸ derives_denotes f x (complete_sound interface known issued)

def validate (scope grant nonce exponent : Nat) (view : View) (text : String) : Bool :=
  match (Json.parse text).toOption.bind (packet (text.length + 1)) with
  | some data => check scope grant nonce exponent view data
  | none => false

private def reflexive : Claim := ⟨0, .input, .input, [11]⟩

private def live : Receiver Claim := ⟨⟨2, 5, 51⟩, #[⟨reflexive, 11⟩, ⟨reflexive, 12⟩]⟩

private def expandedUses (ports : Array Nat) : Option (List (List Nat)) := do
  let program : Block (O := Unit) interface :=
    ⟨#[reflexive, reflexive],
      [⟨reflexive.compose reflexive, .compose, [0, 1], ()⟩], 2⟩
  let proof ← prepare interface program
  let call ← capture live ports
  let (receipt, _) ← complete interface live (some ⟨proof, call⟩)
  let (expanded, _) ← receipt.expand interface live
  return expanded.map (·.parents)

#guard expandedUses #[0, 0] == some [[0, 0]]
#guard expandedUses #[1, 0] == some [[1, 0]]

private def frameControl : Bool :=
  match capture live #[0] with
  | none => false
  | some call =>
    let updated := { live with entries := #[⟨reflexive, 11⟩, ⟨reflexive, 99⟩] }
    let replaced := { live with entries := #[⟨reflexive, 99⟩, ⟨reflexive, 12⟩] }
    let replacedProgram := { live with authority := { live.authority with programRevision := 6 } }
    let differentWorld := { live with authority := { live.authority with world := 3 } }
    call.ready updated #[reflexive] && !call.ready replaced #[reflexive] &&
      !call.ready replacedProgram #[reflexive] && !call.ready differentWorld #[reflexive]

#guard frameControl

#print axioms checked_meaning

end EvidenceCallSpecimen

def main (args : List String) : IO Unit := do
  let viewFile :: file :: scope :: grant :: nonce :: exponent :: negatives := args |
    throw (IO.userError "expected a pinned view, receipt, scope, grant, nonce, exponent and optional refusals")
  let [some scope, some grant, some nonce, some exponent] :=
    [scope, grant, nonce, exponent].map String.toNat? |
    throw (IO.userError "non-numeric receiver fields")
  let viewText ← IO.FS.readFile viewFile
  let some view := (Lean.Json.parse viewText).toOption.bind (EvidenceCallSpecimen.readView (viewText.length + 1)) |
    throw (IO.userError "malformed pinned view")
  let ok := EvidenceCallSpecimen.validate scope grant nonce exponent view (← IO.FS.readFile file)
  unless ok do throw (IO.userError "the exported receipt was refused")
  for bad in negatives do
    if EvidenceCallSpecimen.validate scope grant nonce exponent view (← IO.FS.readFile bad) then
      throw (IO.userError s!"accepted changed receipt {bad}")
  IO.println s!"Checked the returned proof against its pinned view. Refused {negatives.length} changed receipts."
