module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProductCollections

/-!
# Exact witnesses under weaker requests

A tightened answer can use fewer inputs while retaining every
actual argument on the output spine. A witness for such an answer
can check the result type at those exact arguments. In particular
a function never has to assign types to irrelevant extra inputs
introduced by weakening.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec

namespace ProductObservation

variable {w : Target} {D E x y : Expr}
  {p q r : Probe} {I J K : Inputs} {s : Side} {X Y Z : Data}

inductive Tight (w : Target) : Probe → Probe → Prop
  | refl (p : Probe) : Tight w p p
  | row {D x : Expr} {I J : Inputs} {p q : Probe} :
      Supplies (Given w J) I → Tight w p q →
      Tight w (.row .value D x I p) (.row .value D x J q)

theorem Tight.covers (h : Tight w p q) : Covers w p q := by
  induction h with
  | refl => exact .refl _
  | row more _ ih => exact .relax .same (.inl rfl) more ih

theorem Tight.trans (h : Tight w p q) (next : Tight w q r) : Tight w p r := by
  induction h generalizing r with
  | refl => exact next
  | row enough hold ih =>
    cases next with
    | refl => exact .row enough hold
    | row more later => exact .row (more.trans (Given.closed _ _) enough) (ih later)

theorem Tight.inspect (h : Tight w p (.row .value D x I q)) :
    ∃ J r, p = .row .value D x J r ∧ Supplies (Given w I) J ∧ Tight w r q := by
  cases h with
  | refl => exact ⟨_,_,rfl,Given.supplies _ _,.refl _⟩
  | row move low => exact ⟨_,_,rfl,move,low⟩

theorem Kind.fixed (kind : Kind p q) (h : Tight w r q) : r = q := by
  cases h with
  | refl => rfl
  | row => cases kind

def vary : Index → Probe → Probe
  | .pair (.pair (.term E) (.term y)) k, .row .value _ _ I o =>
    .row .value E y I (vary k o)
  | _,p => p

def depth : Probe → Nat
  | .row .value _ _ _ p => depth p + 1
  | _ => 0

theorem Covers.factor (h : Covers w p q) :
    ∃ k, Covers w p (vary k p) ∧ Tight w (vary k p) q := by
  generalize size : depth p = n
  induction n using Nat.strongRecOn generalizing p q with
  | ind n ih =>
  cases p with
  | level => cases h.level; exact ⟨.root,.refl _,.refl _⟩
  | product => cases h.product; exact ⟨.root,.refl _,.refl _⟩
  | row s D x I o =>
    cases s with
    | type => cases h.request; exact ⟨.root,.refl _,.refl _⟩
    | value =>
      obtain ⟨E,y,J,r,rfl,path,arg,inputs,out⟩ := h.inspect rfl
      obtain ⟨k,represent,shrink⟩ := ih (depth o) (by rw [← size]; simp [depth]) out rfl
      exact ⟨.pair (.pair (.term E) (.term y)) k,
        .relax path arg (Given.supplies _ _) represent,.row inputs shrink⟩

def Witness (w : Target) (X Y : Data) (p : Probe) :=
  ∃ r q, X r ∧ Tight w r p ∧ Kind r q ∧ Y q

def Realizes (w : Target) (X Y : Data) := ∀ ⦃p⦄, X p → Witness w X Y p

theorem Witness.weaken (h : Witness w X Y p) (lower : Tight w p q) : Witness w X Y q := by
  obtain ⟨_,_,read,above,kind,ty⟩ := h
  exact ⟨_,_,read,above.trans lower,kind,ty⟩

theorem Realizes.mono (h : Realizes w X Y) (step : Y ≤ Z) : Realizes w X Z := by
  intro p present
  obtain ⟨_,_,read,above,kind,ty⟩ := h present
  exact ⟨_,_,read,above,kind,step _ ty⟩

theorem Realizes.inputs
    (ready : ∀ p, Inputs.member I p → ∀ k, Covers w p (vary k p) →
      Witness w (Given w I) X (vary k p)) : Realizes w (Given w I) X := by
  rintro q ⟨p,hit,covered⟩
  obtain ⟨k,changed,larger⟩ := covered.factor
  exact (ready p hit k changed).weaken larger

theorem Realizes.none (X : Data) : Realizes w (Given w Empty) X := by
  rintro _ ⟨_,bad,_⟩
  exact (not_empty bad).elim

end ProductObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
