module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedExportPublication
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpeningPublication
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualFrameControls

/-! # A temporary matcher, an exported unknown, and a captured caller
The exported unknown occurs twice underneath a binder in the result. A
later assignment to it must affect both uses but not another activation.
The shared caller occurs in both results. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpening.Controls
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open ContextualFamily
open Activation (key)
abbrev S := ContextualFrame.Controls.signature
inductive Slot | matcher | output deriving DecidableEq, Repr
def localAr : Slot → MetaArity S
  | .matcher => ([()],())
  | .output => ([],())
def sharedAr (_ : Nat) : MetaArity S := ([],())
abbrev D := Activation.decl localAr sharedAr
abbrev T := ContextualFreshening.declarations localAr sharedAr
abbrev E := Ext S D
abbrev scope : Ctx S := [()]
local instance : DecidableEq S.Srt := inferInstanceAs (DecidableEq Unit)
local instance : DecidableEq E.Srt := inferInstanceAs (DecidableEq Unit)

def pair {Γ : Ctx S} (l r : Term E Γ ()) : Term E Γ () :=
  .op (.inl .pair) (.cons l (.cons r .nil))
def lam {Γ : Ctx S} (t : Term E (()::Γ) ()) : Term E Γ () :=
  .op (.inl .lam) (.cons t .nil)
def caller {Γ} : Term E Γ () := .op (.inr (.mk (.inr 9))) .nil
def exportAt {Γ} (n : Nat) : Term E Γ () := .op (.inr (.mk (key n .output))) .nil
def input : Term E scope () :=
  lam (pair (pair (.var (.succ .zero)) (.var (.succ .zero))) caller)
def result (n : Nat) : Term E scope () := lam (pair (pair (exportAt n) (exportAt n)) caller)
def pack (src a b : Term E scope ()) : Term E [] () := pair (lam src) (pair (lam a) (lam b))
def blank : Term E scope () := .var .zero
def initial := pack input blank blank
def cs : PartTransfer.Spine E scope scope := .cons (.var .zero) .nil
def us : PartTransfer.Spine (Ext S T) scope scope := .cons (.op (.inr (.mk (.inl .output))) .nil) .nil
def srcPath : List Nat := [0,0]
def dest (i : Nat) : List Nat := [1,i,0]
def escaping (root : Term E [] ()) (event n : Nat) : Option (Term E [] ()) :=
  (ScopedRuleUse.run? (key n Slot.matcher) root srcPath root (dest event) cs
    (Export.opened n us)).map Prod.snd

theorem formal_does_not_escape (n : Nat) : key n Slot.matcher ∉ support (result n) := by
  simp [result,lam,pair,caller,exportAt,support,supportArgs,Activation.key,Mettapedia.Logic.LP.ScopedVar.at]

theorem export_survives_twice (n : Nat) :
    support (result n) = [key n Slot.output,key n Slot.output,.inr 9] := rfl

theorem separated_outputs (a b : Nat) (ne : a ≠ b) : result a ≠ result b := by
  intro eq
  have words := congrArg support eq
  rw [export_survives_twice,export_survives_twice] at words
  exact ne (congrArg Mettapedia.Logic.LP.ScopedVar.scope (Sum.inl.inj (List.cons.inj words).1))

def outer (_ : Nat) : ScopedEncoding.Scope E := ([],())
def roots : ScopedOccurrences.Roots (S:=E) outer := fun i => if i=0 then some initial else none
abbrev P := Activation.Program localAr sharedAr Nat Nat
def spec (i : Nat) : Schema D Nat (localAr .matcher) where
  source := (0,srcPath)
  dest := (0,dest (i % 2))
  captureCtx := scope
  useCtx := scope
  cs := cs
  us := if i=1 then .cons (exportAt 6) .nil else cs
  demand := if i=2 then .pure false else .read ((0,srcPath),(scope,())) (fun r => .pure r.isSome)
  writer := fun body => if i=4 then .pure false else if i=3 then
    .read ((0,dest 0),(scope,())) (fun r => .pure r.isSome)
    else .pure (decide (Sum.inr 9 ∈ support body))
def program : P := ⟨fun _ => .matcher,spec⟩
def held (_ : Nat) : Finset Nat := {7}
abbrev Machine := Activation.Machine D outer Nat
def start (reserve : List Nat) : Machine := ⟨roots,reserve.toFinset,[]⟩

/-- A raw assignment observer can tell which private name was chosen.
It is not the observer of the exchange theorem. -/
def sniffer (n : Nat) : ScopedTransfers.Live.Rule S D Nat :=
  { Activation.ticketRule program (0,n) with
    writer := fun a => .pure (decide ((Sum.inr 9 : Activation.Names Slot Nat) ∈ support (a (key 0 Slot.matcher)))) }

def colliding : Term E scope () :=
  .op (.inr (.mk (key 0 Slot.matcher))) cs

theorem occurs_boundary :
    (ScopedRuleUse.match? (key 0 Slot.matcher) cs colliding).isNone ∧
    (ScopedRuleUse.match? (key 1 Slot.matcher) cs colliding).isSome := ⟨rfl,rfl⟩

/-- A collision confined to the use spine is subtler than an occurs-check
refusal: both computations succeed, with different returned terms. -/
def useCollision (n : Nat) : Option (Term E scope ()) :=
  (ScopedRuleUse.match? (key n Slot.matcher) cs blank).map fun a =>
    instantiate a (.op (.inr (.mk (key n Slot.matcher))) (.cons colliding .nil))

theorem use_only_collision :
    useCollision 0 = some blank ∧
    useCollision 1 = some colliding ∧ blank ≠ colliding :=
  ⟨rfl,rfl,by intro h; cases h⟩

theorem unused_export (n : Nat) :
    PartTransfer.move? cs (Export.opened n us) (caller (Γ:=scope)) = some caller := rfl

inductive Mark | left | right | caller deriving DecidableEq
def marker {Γ : Ctx S} : Mark → Term E Γ ()
  | .left => .op (.inl .constant) .nil
  | .right => pair (.op (.inl .constant) .nil) (.op (.inl .constant) .nil)
  | .caller => lam (.var .zero)

/-- A later caller grounds the two exports differently and shares its own
input across both. With a reused activation, no assignment can do this. -/
def later (a b : Nat) : Assignment D D
  | .inl ⟨n,.output⟩ => if n=a then marker .left else if n=b then marker .right else generator D (key n .output)
  | .inr 9 => marker .caller
  | other => generator D other

theorem future_iff (a b : Nat) :
    (∃ h : Assignment D D, h (key a Slot.output) = marker .left ∧
      h (key b Slot.output) = marker .right ∧ h (.inr 9) = marker .caller) ↔ a ≠ b := by
  constructor
  · rintro ⟨h,l,r,_⟩ rfl
    have same := l.symm.trans r
    cases same
  · intro different
    refine ⟨later a b,?_,?_,rfl⟩
    · change (if a=a then marker .left else _) = _
      exact ite_eq_left rfl
    · change (if b=a then _ else if b=b then marker .right else _) = _
      exact (ite_eq_right different.symm).trans (ite_eq_left rfl)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpening.Controls
