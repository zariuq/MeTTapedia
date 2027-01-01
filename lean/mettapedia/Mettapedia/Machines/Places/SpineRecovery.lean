module

public import Mettapedia.Machines.Places.SpineExposure

/-!
# Discharging earlier caller checks from independent types

A later argument can expose a checked spine of its own. Reading the
position that contains an earlier caller argument gives a typing in
the exposed domain. An equality from the declaration transports that
typing to the caller's domain after the earlier prefix has been checked.

The selected argument is literal. Other positions need agree only
where read. They may also be converted by a typed prefix comparison.
The construction never replaces the selected argument by its reduct.
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places.SpineDomains

open Lean4Lean
open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Closures
open Mettapedia.Languages.Lean.Spec.NatWeakHead
open Mettapedia.Machines.Places.SpineCongruence
open Mettapedia.Machines.Places.TelescopeFormation

variable {n m : Nat} {s : Signature n} {shape : Signature m}
    {x : Row n} {inner rep : Row m} {i : Fin n} {k : Fin m}
    {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {U V : Nat} {safety : DefinitionSafety} {Γ : List LocalDecl}

local notation "J" => TypedDefEq ext pg E eqs U safety
local notation "Slot" => At ext pg E eqs U safety Γ
local notation "Pair" => ComparedLeftSpine ext pg E eqs U safety Γ
local notation "Lift" => Check.Lift ext pg E eqs U safety Γ

/-- Only changed occupants require a new comparison. In particular
the other arguments of an independent certificate need not be the
ones written at the caller. -/
theorem sibling_lift {R : Expr} {levels : List VLevel}
    (closed : EnvClosed E eqs)
    (formed : FormedTelescope ext pg E eqs V safety [] shape.domains levels)
    (legal : ∀ l ∈ shape.us, l.WF U) (stable : ext = true → ProjGuardStable pg shape.us)
    (independent : Pair shape.full inner.args inner.args R)
    (change : ∀ j, j < k → inner.atArg j ≠ rep.atArg j → Slot shape inner rep j) :
    Lift (shape.opened inner k) (shape.opened rep k) := by
  apply Check.Lift.of_sort
  apply domain closed formed legal stable k
  intro j before
  by_cases same : inner.atArg j = rep.atArg j
  · unfold At
    rw [← same]
    exact individual independent j
  · exact change j before same

/-- A position is justified by an ordinary typing result, or by
a typed occurrence in a different checked application. The latter
carries a declaration-time equality in the scope before i.
There is no typing premise for the outer call as a whole. -/
inductive Origin (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqs : Equation → Prop)
    (U : Nat) (safety : DefinitionSafety) (Γ : List LocalDecl)
    (s : Signature n) (x : Row n) (i : Fin n) : Prop where
  | ordinary {T : Expr} :
      TypedHasType ext pg E eqs U safety Γ (x.atArg i) T →
      Check.Lift ext pg E eqs U safety Γ T (s.opened x i) →
      Origin ext pg E eqs U safety Γ s x i
  | occurrence {m : Nat} {shape : Signature m} {inner rep : Row m}
      {R : Expr} {u : VLevel} (k : Fin m) (template : Subst) :
      ComparedLeftSpine ext pg E eqs U safety Γ shape.full inner.args inner.args R →
      inner.atArg k = x.atArg i →
      Check.Lift ext pg E eqs U safety Γ (shape.opened inner k) (shape.opened rep k) →
      TypedDefEq ext pg E eqs U safety ((s.before i.val).map .cdecl ++ Γ)
        (esubst template (shape.entry k)) (s.entry i) (.sort u) →
      (∀ q ∈ slots (shape.entry k),
        rep.atPrefix k.val q = esubst (x.atPrefix i.val) (template q)) →
      Origin ext pg E eqs U safety Γ s x i

local notation "Source" => Origin ext pg E eqs U safety Γ

theorem Origin.valid (closed : EnvClosed E eqs) (evidence : Source s x i)
    (prior : ∀ j, j < i → Slot s x x j) : Slot s x x i := by
  cases evidence with
  | ordinary result cast => exact cast _ _ result
  | @occurrence m shape inner rep R u k template spine literal change declared reads =>
    have recorded := individual (s := shape) (x := inner) (y := inner) spine k
    have result := change _ _ recorded
    rw [literal,(reads_through x i shape rep k template).mpr reads] at result
    exact .defeqDF ((fill_before i prior).substitute_top closed declared) result

/-- Induction is on caller order. The evidence can come from later
operands because the displayed spine has already been checked on its own. -/
theorem recover_slots (closed : EnvClosed E eqs) (evidence : ∀ i, Source s x i) :
    ∀ i, Slot s x x i := by
  intro i
  induction i using (measure fun k : Fin n => k.val).wf.induction with
  | h i ih => exact (evidence i).valid closed fun j lt => ih j lt

theorem recover_spine (closed : EnvClosed E eqs) (evidence : ∀ i, Source s x i) :
    Pair s.full x.args x.args (s.result x) :=
  complete (recover_slots closed evidence)

theorem recover_application (closed : EnvClosed E eqs) {f : Expr}
    (fn : J Γ f f s.full) (evidence : ∀ i, Source s x i) :
    J Γ (f.appN x.args) (f.appN x.args) (s.result x) :=
  left_spine_appN_congr fn (recover_spine closed evidence)

/-- Every ordinary valid spine can also be represented by this
interface. A missing shortcut never removes a valid check. -/
theorem coverage (closed : EnvClosed E eqs) :
    (∀ i, Source s x i) ↔ ∃ T, Pair s.full x.args x.args T := by
  refine ⟨fun h => ⟨_,recover_spine closed h⟩,?_⟩
  rintro ⟨T,spine⟩ i
  exact .ordinary (T := s.opened x i) (individual spine i) (.refl _)

end Mettapedia.Machines.Places.SpineDomains
