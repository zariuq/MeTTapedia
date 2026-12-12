module

public import Mettapedia.Validation.Lean.PreludeReplay
public meta import Mettapedia.Validation.Lean.PreludeReplay

/-!
# `Init.Prelude`'s `Nat.add` on literals

The declarations of `Init.Prelude` that `Nat.add` rests on, as Lean's kernel received them, read
and checked in order from the empty environment (`replayB`). In the environment they build, whose
`Nat` is the Prelude's, the checker decides the claims of `Nat.add`'s arithmetic (`NatOp.claims`:
the typings of `Nat.zero`, `Nat.succ` and `Nat.add`, and its two recurrences over variables), so
`NatOp.family` applies: the real `Nat.add` computes on literals there (`add_family`).

The successor recurrence is decided in links, through points on the checker's own reduction of its
left side (`claim_point%`): terms computed where the module is elaborated, which the kernel checks
like any other, joined by transitivity (`links_sound`). Each claim and link is evaluated by the
kernel, minutes in all, so nothing imports this module.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.PreludeReplayArith

open Mettapedia.Languages.Lean.Spec Mettapedia.Validation.Lean.PreludeReplay
open Mettapedia.Tools.Formats.Lean Mettapedia.Tools.Formats.Lean.KernelRead
open NatLitArith

/-- `Nat` in the environment the declarations read build is the Prelude's. -/
def natB (rs : List (Except String Check.Decl)) : Bool :=
  match (Check.envOf (stateOf rs).1 (stateOf rs).2.1).lookup natName with
  | some ci => ci.isNatInductB
  | none => false

theorem lookup_nat_of_natB {rs : List (Except String Check.Decl)} (h : natB rs = true) :
    (envsOf rs).1.lookup natName = some natInductInfo := by
  rw [(envsOf_state rs).1]
  unfold natB at h
  split at h
  · next ci hci => rw [hci, ConstInfo.isNatInductB_iff.mp h]
  · cases h

/-- **An operation's claims, holding in a replayed environment whose `Nat` is the Prelude's, give
its literal family.** -/
theorem family_of_claims {fuel : Nat} {rs : List (Except String Check.Decl)} {op : NatOp}
    (hr : replayB fuel rs = true) (hn : natB rs = true)
    (h : ∀ c ∈ op.claims, c.Holds true .semEqZero (envsOf rs).1 (envsOf rs).2 0 .safe) :
    op.Family true .semEqZero (envsOf rs).1 (envsOf rs).2 0 .safe :=
  NatOp.family rfl (lookup_nat_of_natB hn) (envClosed_of_replayB hr) h

/-- `k` steps along the checker's own reduction of `e` (`stepJ`, with unfolding), the premises of
each step searched at `fuel`, or where the reduction stops. -/
meta def pointAt (E : Env) (eqL : List Equation) (Γ : List LocalDecl) (fuel : Nat) :
    Nat → Expr → Expr
  | 0, e => e
  | k + 1, e =>
    match Check.stepJ true .semEqZero E eqL [] 0 .safe
        (Check.run true .semEqZero E eqL [] 0 .safe fuel) Γ true false e with
    | .ok p => pointAt E eqL Γ fuel k p.1
    | _ => e

/-- The point `k` steps along the checker's reduction of the left side of the claim `i` of the
operation named `n` (`NatOp.claims`), in the environment of the declarations of `Init.Prelude` that
`n` rests on. -/
scoped elab "claim_point% " n:ident i:num k:num : term => do
  let env ← PreludeRun.preludeEnv
  let some op := NatOp.all.find? (·.name == n.getId)
    | _root_.Lean.throwError "{n} is no operation on literals"
  let some c := op.claims[i.getNat]? | _root_.Lean.throwError "{n} has no claim {i.getNat}"
  let rs ← readGroups env (PreludeRun.closure env `Init.Prelude [n.getId]).toList
  let ds ← match allR id rs with
    | .ok ds => pure ds
    | .error m => _root_.Lean.throwError m
  let st := Check.Decl.state ds ([], false, [])
  return KernelEnv.quoteSpecExpr
    (pointAt (Check.envOf st.1 st.2.1) st.2.2 (c.ctx.map .cdecl) 40 k.getNat c.lhs)

/-! ## `Nat.add` -/

/-- The declarations of `Init.Prelude` that `Nat.add` rests on: `Nat`, `PUnit`, `PProd`,
`Nat.below`, `Nat.brecOn.go`, `Nat.brecOn`, `Nat.casesOn`, `Nat.add`'s matcher and functional,
and `Nat.add`. -/
def addRs : List (Except String Check.Decl) := prelude_closure% Nat.add

/-- The point 12 steps along the reduction of `Nat.add x (Nat.succ y)`. -/
def addSucc₁ : Expr := claim_point% Nat.add 4 12

/-- The point 24 steps along. -/
def addSucc₂ : Expr := claim_point% Nat.add 4 24

/-- The point 36 steps along. -/
def addSucc₃ : Expr := claim_point% Nat.add 4 36

theorem add_replayed : replayB 32 addRs = true := by decide +kernel

theorem add_nat : natB addRs = true := by decide +kernel

theorem add_zero_typed : checkIn addRs 32 [] zeroE zeroE natE = true := by decide +kernel

theorem add_succ_typed : checkIn addRs 32 [] succC succC (.forallE natE natE) = true := by
  decide +kernel

theorem add_typed :
    checkIn addRs 32 [] (.const `Nat.add []) (.const `Nat.add []) (binTy natE) = true := by
  decide +kernel

/-- `Nat.add x Nat.zero ≡ x : Nat`. -/
theorem add_zero_eq :
    checkIn addRs 32 [.cdecl natE] (app2 `Nat.add (.bvar 0) zeroE) (.bvar 0) natE = true := by
  decide +kernel

/-- `Nat.add x (Nat.succ y)` to the first point. -/
theorem add_succ_eq₀ : checkIn addRs 32 [.cdecl natE, .cdecl natE]
    (app2 `Nat.add (.bvar 1) (succE (.bvar 0))) addSucc₁ natE = true := by decide +kernel

theorem add_succ_eq₁ :
    checkIn addRs 32 [.cdecl natE, .cdecl natE] addSucc₁ addSucc₂ natE = true := by
  decide +kernel

theorem add_succ_eq₂ :
    checkIn addRs 32 [.cdecl natE, .cdecl natE] addSucc₂ addSucc₃ natE = true := by
  decide +kernel

/-- The last point to `Nat.succ (Nat.add x y)`. -/
theorem add_succ_eq₃ : checkIn addRs 32 [.cdecl natE, .cdecl natE] addSucc₃
    (succE (app2 `Nat.add (.bvar 1) (.bvar 0))) natE = true := by decide +kernel

/-- **`Init.Prelude`'s `Nat.add` computes on literals**, in the environment its declarations
build: `Nat.add (lit m) (lit n) ≡ lit (m + n) : Nat` in every context. -/
theorem add_family :
    NatOp.add.Family true .semEqZero (envsOf addRs).1 (envsOf addRs).2 0 .safe :=
  family_of_claims add_replayed add_nat fun c hc => by
    simp only [NatOp.claims, litClaims, addClaims, recClaims, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact checkIn_sound add_zero_typed
    · exact checkIn_sound add_succ_typed
    · exact checkIn_sound add_typed
    · exact checkIn_sound add_zero_eq
    · exact links_sound (ws := [addSucc₁, addSucc₂, addSucc₃])
        ⟨add_succ_eq₀, add_succ_eq₁, add_succ_eq₂, add_succ_eq₃⟩

end Mettapedia.Validation.Lean.PreludeReplayArith
