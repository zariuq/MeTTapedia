module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProductProbes

/-!
# Weakening an observation

An arrow can consume more hypotheses about its argument and
supply less about the result. Changes of domain and of argument
are justified by the reference comparison in the target context.
The matching request of a type retains its exact input family.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec

namespace ProductObservation

variable {w : Target} {A B D E x y z a b : Expr} {i j : Nat}
  {p q r : Probe} {I J K : Inputs} {s : Side} {X Y Z : Data}

def SameArgument (w : Target) (D x y : Expr) := x = y ∨ w.typed x y D

theorem SameArgument.trans (p : SameArgument w D x y) (q : SameArgument w D y z) :
    SameArgument w D x z := by
  rcases p with rfl | l
  · exact q
  rcases q with rfl | r
  · exact .inr l
  exact .inr (l.trans r)

theorem SameArgument.cast (p : SameArgument w D x y) (path : w.path D E) :
    SameArgument w E x y := p.imp_right path.cast

theorem SameArgument.change (p : SameArgument w D x y) (q : w.typed x z D) :
    w.typed y z D := by
  rcases p with rfl | h
  · exact q
  exact h.symm.trans q

inductive Covers (w : Target) : Probe → Probe → Prop
  | refl (p : Probe) : Covers w p p
  | trans {p q r : Probe} : Covers w p q → Covers w q r → Covers w p r
  | row {D E x y : Expr} {I J : Inputs} {p q : Probe}
      (dom : w.path D E) (arg : SameArgument w D x y)
      (pick : ∀ r, Inputs.member I r → Probe)
      (present : ∀ r h, Inputs.member J (pick r h))
      (under : ∀ r h, Covers w (pick r h) r) (result : Covers w p q) :
      Covers w (.row .value D x I p) (.row .value E y J q)

def Closed (w : Target) (X : Data) := ∀ ⦃p q⦄, Covers w p q → X p → X q

def Given (w : Target) (I : Inputs) : Data := fun p => ∃ q, Inputs.member I q ∧ Covers w q p

theorem Given.closed (w : Target) (I : Inputs) : Closed w (Given w I) := by
  rintro p q low ⟨r,there,h⟩
  exact ⟨r,there,h.trans low⟩

theorem Given.supplies (w : Target) (I : Inputs) : Supplies (Given w I) I :=
  fun p h => ⟨_,h,.refl p⟩

theorem Supplies.use (seen : Supplies X I) (closed : Closed w X) (h : Given w I p) : X p := by
  obtain ⟨_,member,low⟩ := h
  exact closed low (seen member)

theorem Supplies.trans (seen : Supplies X I) (closed : Closed w X) (before : Supplies (Given w I) J) :
    Supplies X J := fun _ h => seen.use closed (before h)

theorem Covers.relax (dom : w.path D E) (arg : SameArgument w D x y)
    (inputs : Supplies (Given w J) I) (result : Covers w p q) :
    Covers w (.row .value D x I p) (.row .value E y J q) := by
  refine .row dom arg (fun _ h => (inputs h).choose) ?_ ?_ result
  · exact fun _ h => (inputs h).choose_spec.1
  · exact fun _ h => (inputs h).choose_spec.2

theorem Covers.inspect (h : Covers w p q) (source : p = .row .value D x I r) :
    ∃ E y J o, q = .row .value E y J o ∧ w.path D E ∧
      SameArgument w D x y ∧ Supplies (Given w J) I ∧ Covers w r o := by
  induction h generalizing D x I r with
  | refl => exact ⟨_,_,_,_,source,.same,.inl rfl,Given.supplies _ _,.refl _⟩
  | row dom arg pick present under result =>
    cases source
    exact ⟨_,_,_,_,rfl,dom,arg,fun _ h => ⟨_,present _ h,under _ h⟩,result⟩
  | trans _ _ left right =>
    obtain ⟨_,_,_,_,eq,l,a,i,f⟩ := left source
    obtain ⟨_,_,_,_,eq',r,b,j,g⟩ := right eq
    exact ⟨_,_,_,_,eq',l.trans r,a.trans (b.cast l.symm),j.trans (Given.closed _ _) i,f.trans g⟩

theorem Covers.level {k : Bool} (h : Covers w (.level k) p) : p = .level k := by
  generalize eq : Probe.level k = a at h
  induction h with
  | refl => rfl
  | trans _ _ first second => exact (second (eq.trans (first eq).symm)).trans (first eq)
  | row => cases eq

theorem Covers.product (h : Covers w (.product A B) p) : p = .product A B := by
  generalize eq : Probe.product A B = a at h
  induction h with
  | refl => rfl
  | trans _ _ first second => exact (second (eq.trans (first eq).symm)).trans (first eq)
  | row => cases eq

theorem Covers.request (h : Covers w (.row .type D x I p) q) : q = .row .type D x I p := by
  generalize eq : Probe.row .type D x I p = a at h
  induction h with
  | refl => rfl
  | trans _ _ first second => exact (second (eq.trans (first eq).symm)).trans (first eq)
  | row => cases eq

end ProductObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
