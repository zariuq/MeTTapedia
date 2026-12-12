module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AddressedRuleData
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GroundRuleAdmission

/-! # Check the regular route and captured text at the selected occurrence
Indices pick an entry of the proposed take/read list, not just any atom
with an equal label. A missing symbol codec, wrong spelling, bad span or
wrong number of captures refuses this proposal. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleRouteAdmission
open RuleDomains RulePositions RuleDomains.ClosedValues
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Computability.RegularLanguages (Regex)
local instance : DecidableEq Tree := Interchange.Ground.structuralEq
variable {O : Type} [DecidableEq O]
abbrev Route := Input × Regex RegularParts.Letter

def route (m : Policy) (s : State T O) (sel : Selection (Slot O)) (r : Route) :=
  match r.1.slot sel with
  | some (.site (o,p)) => decide (o ∈ s.present ∧ p ∈ RegularParts.find m r.2 (s.label o))
  | _ => false

private theorem route_exact (m : Policy) (s : State T O) (sel : Selection (Slot O)) (r : Route) :
    route m s sel r = true ↔ ∃ o p, r.1.slot sel = some (.site (o,p)) ∧ o ∈ s.present ∧ p ∈ RegularParts.find m r.2 (s.label o) := by
  cases h : r.1.slot sel with
  | none => simp [route,h]
  | some slot => cases slot with
    | output _ => simp [route,h]
    | site a => rcases a with ⟨o,p⟩; simp [route,h]

def matchesCapture (m : Policy) (sym : Option SymbolCodec) (s : State T O) (sel : Selection (Slot O))
    (k : Capture) (v : Captured) : Prop :=
  ∃ codec o p bs word, sym = some codec ∧ k.input.slot sel = some (.site (o,p)) ∧ o ∈ s.present ∧
    probe m (s.label o) p = some (.leaf bs) ∧ codec.spell bs = some word ∧
    (v.start,v.length) ∈ k.group.spans word ∧ v.value = .leaf (codec.literal ((word.drop v.start).take v.length))

def capture (m : Policy) (sym : Option SymbolCodec) (s : State T O) (sel : Selection (Slot O))
    (k : Capture) (v : Captured) : Bool :=
  match sym,k.input.slot sel with
  | some codec,some (.site (o,p)) =>
    match probe m (s.label o) p with
    | some (.leaf bs) =>
      match codec.spell bs with
      | some w => decide (o ∈ s.present ∧ (v.start,v.length) ∈ k.group.spans w ∧
          v.value = .leaf (codec.literal ((w.drop v.start).take v.length)))
      | none => false
    | _ => false
  | _,_ => false

theorem capture_exact (m : Policy) (sym : Option SymbolCodec) (s : State T O) (sel : Selection (Slot O))
    (k : Capture) (v : Captured) : capture m sym s sel k v = true ↔ matchesCapture m sym s sel k v := by
  cases sym with
  | none => simp [capture,matchesCapture]
  | some codec =>
    cases h : k.input.slot sel with
    | none => simp [capture,matchesCapture,h]
    | some slot => cases slot with
      | output _ => simp [capture,matchesCapture,h]
      | site addr =>
        obtain ⟨o,p⟩ := addr
        cases pr : probe m (s.label o) p with
        | none => simp [capture,matchesCapture,h,pr]
        | some t => cases t with
          | node _ _ => simp [capture,matchesCapture,h,pr]
          | leaf bs => cases sp : codec.spell bs <;> simp [capture,matchesCapture,h,pr,sp]

def checkBoth (test : A → B → Bool) : List A → List B → Bool
  | [],[] => true
  | k::ks,v::vs => test k v && checkBoth test ks vs
  | _,_ => false

theorem both_exact (test : A → B → Bool) (R : A → B → Prop) (correct : ∀ a b, test a b = true ↔ R a b)
    (xs : List A) (ys : List B) : checkBoth test xs ys = true ↔ List.Forall₂ R xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [checkBoth]
  | cons x xs ih => cases ys <;> simp [checkBoth,ih,correct]

def checked (m : Policy) (sym : Option SymbolCodec) (s : State T O) (sel : Selection (Slot O))
    (c : Clause Unit) (cs : List Captured) :=
  c.routes.all (route m s sel) && checkBoth (capture m sym s sel) c.captures cs

theorem checked_exact (m : Policy) (sym : Option SymbolCodec) (s : State T O) (sel : Selection (Slot O))
    (c : Clause Unit) (cs : List Captured) : checked m sym s sel c cs = true ↔ c.Checked m sym s sel cs := by
  simp only [checked,Clause.Checked,Bool.and_eq_true,List.all_eq_true,route_exact,
    both_exact _ _ (capture_exact m sym s sel)]
  rfl

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleRouteAdmission
