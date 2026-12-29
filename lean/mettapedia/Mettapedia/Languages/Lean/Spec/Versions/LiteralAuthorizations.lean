module

public import Mettapedia.Languages.Lean.Spec.Versions.LiteralPremises
public import Mettapedia.Languages.Lean.Spec.Versions.ReplayControls
public import Mettapedia.Languages.Lean.Spec.LiteralAdmissionControls

/-!
# The equations select the operation

Replay small declaration histories with the reference admission relation. Two different definitions can use the same name. The same definition can have two names.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.LiteralAuthorizations

open NatLitArith LiteralFunctions LiteralPremises
open Core HistoryControls CheckControls
open _root_.Lean (Name)

theorem historical (pg : ProjGuardPolicy) (op : NatOp) :
    let t := Theory.legacy pg opsEnv natEqs
    Basis t 0 .safe [] ∧ Laws t 0 .safe [] op (.const op.name []) := by
  apply earlier (fuel := 40) opsEnv_closed natEqs_of_mem
  rw [ops_admitted]
  cases op <;> simp [NatOp.all]

/-- Only the equations enabled by this history are supplied.
Neither arithmetic nor an extended reduction is available to the
checks of the defining clauses. -/
def clauses (t : Theory) (permitted : List Equation) (fuel : Nat) (cs : List OpClaim) : Bool :=
  cs.all fun c => Check.check false t.guard t.visible permitted [] 0 .safe fuel
    (c.ctx.map .cdecl) c.lhs c.rhs c.ty

theorem clauses_sound {t : Theory} {eqs : List Equation} {fuel : Nat} {cs : List OpClaim}
    (allowed : ∀ df ∈ eqs, t.equations df) (yes : clauses t eqs fuel cs = true) :
    Proves t 0 .safe [] cs := by
  intro c present
  rw [List.append_nil]
  exact Core.typed allowed (List.all_eq_true.mp yes c present)

def program (info : ConstInfo) : List Event := [.family largeNat,.constant info]
def state (info : ConstInfo) := result Theory.empty (program info)
def permitsPlus (info : ConstInfo) :=
  clauses (state info) (rulesAfter [] (program info)) 48 NatOp.add.claims

set_option maxHeartbeats 2400000 in
theorem revised_declarations :
    replay .standard 60 Theory.empty [] (program addInfo) = true ∧
    replay .standard 60 Theory.empty [] (program badAddInfo) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem separates : permitsPlus addInfo = true ∧ permitsPlus badAddInfo = false := by
  decide +kernel

theorem available :
    History .standard (state addInfo) ∧ Basis (state addInfo) 0 .safe [] ∧
      Laws (state addInfo) 0 .safe [] .add (.const `Nat.add []) := by
  obtain ⟨prior,enabled⟩ := from_empty revised_declarations.1
  have nat : (state addInfo).visible.lookup natName = some natInductInfo := by
    apply Check.foundB_iff.mp
    decide +kernel
  exact ⟨prior,equations (op := .add) prior.valid.hidden nat
    (clauses_sound enabled.laws separates.1)⟩

/-- Admitting a well typed constant with this name does not license
the optimization. Its successor equation still has to check. -/
theorem wrong_definition :
    History .standard (state badAddInfo) ∧ permitsPlus badAddInfo = false :=
  ⟨(from_empty revised_declarations.2).1,separates.2⟩

theorem revised_add (m n : Nat) :
    Derives (state addInfo) 0 .safe [] (app2 `Nat.add (litE m) (litE n)) (litE (m+n)) natE :=
  available.2.2.eval available.2.1 m n

/-- A new name with the original definition still satisfies the two
open equations. -/
def renamed := ConstInfo.defnInfo `otherPlus 0 (binTy natE) addVal .safe

def namedClaims (name : Name) : List OpClaim :=
  recClaims name natName (.bvar 0) (succE (app2 name (.bvar 1) (.bvar 0)))

set_option maxHeartbeats 2400000 in
theorem renamed_checked :
    replay .standard 60 Theory.empty [] (program renamed) = true ∧
    clauses (state renamed) (rulesAfter [] (program renamed)) 48
      (litClaims ++ namedClaims `otherPlus) = true := by
  decide +kernel

theorem renamed_laws :
    History .standard (state renamed) ∧ Basis (state renamed) 0 .safe [] ∧
      Laws (state renamed) 0 .safe [] .add (.const `otherPlus []) := by
  obtain ⟨history,enabled⟩ := from_empty renamed_checked.1
  obtain ⟨literals,eqs⟩ := LiteralPremises.append.mp (clauses_sound enabled.laws renamed_checked.2)
  have visible : (state renamed).visible.lookup natName = some natInductInfo := by
    apply Check.foundB_iff.mp
    decide +kernel
  exact ⟨history,LiteralPremises.basis history.valid.hidden visible literals,
    .add (recursion (f := `otherPlus) (z := .bvar 0)
      (i := succE (app2 `otherPlus (.bvar 1) (.bvar 0))) eqs)⟩

theorem renamed_add (m n : Nat) :
    Derives (state renamed) 0 .safe [] (app2 `otherPlus (litE m) (litE n)) (litE (m+n)) natE :=
  renamed_laws.2.2.eval renamed_laws.2.1 m n

end Mettapedia.Languages.Lean.Spec.Revision.LiteralAuthorizations
