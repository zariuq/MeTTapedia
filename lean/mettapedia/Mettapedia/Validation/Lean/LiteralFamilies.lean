module

public import Mettapedia.Validation.Lean.ProjectionJudgments

/-!
# Families of the literal operations

A family node proves one family theorem of `CompactNatOpsSemantics` from role nodes: the literal family of
an operation constant, or a Boolean helper that the operations share. Each role node is an ordinary
derivation, read at the context that the theorem's hypothesis fixes and compared with that hypothesis
exactly. The readers are generated from the theorems' own hypotheses. Nothing is searched and no constant
is trusted by its name: the Prelude's `Nat` and the structural operations `Nat.add`, `Nat.sub`, `Nat.ble`
and `Nat.beq` are checked by their defining equations, as for the structural literal steps.

`readFamily` reads a family, `familyStep` computes an operation that a family licenses.
-/

public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.ProjectionReplay

open Lean4Lean
open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.MM0.LeanLogic.ProjStatement
open Mettapedia.Languages.MM0.LeanLogic.ProjDerive
open Mettapedia.Languages.MM0.LeanLogic.ProjApartEncoding
open Mettapedia.Tools.Formats.Lean.ArenaProjNDJSON (specClosedN specClosedN_iff specLevelWF specLevelWF_iff)
open Mettapedia.Languages.MM0.LeanLogic.CompactNatLitSemantics
open Mettapedia.Languages.MM0.LeanLogic.CompactNatOpsSemantics
open NatLitArith (natE zeroE succC succE litE app2 binTy)

variable {h : History} {u : Nat} {Γ : List Expr}

/-! ## The setting -/

/-- `Nat` is the Prelude's inductive type, with `Nat.zero : Nat` and
`Nat.succ : Nat → Nat` (read from the environment's records). -/
def natSetting (known : Known h) (u : Nat) (Γ : List Expr) :
    Option (PLift ((specEnvOfProjHistory h).lookup natName = some natInductInfo ∧
      Equal h u Γ NatLitArith.zeroE NatLitArith.zeroE NatLitArith.natE ∧
      Equal h u Γ NatLitArith.succC NatLitArith.succC
        (.forallE NatLitArith.natE NatLitArith.natE))) := do
  let ⟨z⟩ ← (← constant known u Γ natZeroName).expect zeroE zeroE natE
  let ⟨s⟩ ← (← constant known u Γ natSuccName).expect succC succC (.forallE natE natE)
  match found : known.env.lookup natName with
  | none => none
  | some ci =>
    if same : Check.ConstInfo.eqB ci natInductInfo = true then
      return ⟨by rw [known.lookup found, Check.ConstInfo.eqB_iff.mp same], z, s⟩
    else none

/-! ## Roles -/

/-- Universe parameters, read at zero: a family does not depend on the declaration's. -/
private def zeros (u : Nat) : List VLevel := List.replicate u .zero

private theorem zeros_wf (u : Nat) : ∀ l ∈ zeros u, l.WF 0 := by
  intro l hl
  rw [zeros, List.mem_replicate] at hl
  rw [hl.2]
  trivial

private theorem cdecl_instL (us : List VLevel) (Δ : List Expr) :
    (Δ.map LocalDecl.cdecl).map (LocalDecl.instL us) =
      (Δ.map (Expr.instL us)).map LocalDecl.cdecl := by
  simp [List.map_map, Function.comp_def, LocalDecl.instL]

/-- The node a role names. -/
private def key (roles : List (String × Nat)) (k : String) : Read h u Nat :=
  match roles.lookup k with
  | some i => pure i
  | none => failure

/-- A role node read at `Δ`. Its judgment must not mention the declaration's universe
parameters; it is then a judgment at universe zero. -/
private def readRole (child : (Δ : List Expr) → Nat → Read h u (Entry h u Δ))
    (roles : List (String × Nat)) (k : String) (Δ : List Expr) :
    Read h u ((e : Entry h u Δ) ×' TDE0 (specEnvOfProjHistory h) (specEqsOfProjHistory h)
      (Δ.map LocalDecl.cdecl) e.left e.right e.type) := do
  let e ← child Δ (← key roles k)
  if ok : Δ.map (Expr.instL (zeros u)) = Δ ∧ e.left.instL (zeros u) = e.left ∧
      e.right.instL (zeros u) = e.right ∧ e.type.instL (zeros u) = e.type then
    return ⟨e, by
      have k := TypedDefEq.instL_strict (U' := 0) (zeros_wf u) e.valid
      rw [cdecl_instL, ok.1, ok.2.1, ok.2.2.1, ok.2.2.2] at k
      exact k⟩
  else failure

/-- A typing role at the empty context: the auxiliary term it names, typed at `T`, with the
role node's derivation. -/
private structure TypingRole (h : History) (T : Expr) where
  term : Expr
  deriv : Option ProjDeriv
  ok : TDE0 (specEnvOfProjHistory h) (specEqsOfProjHistory h) [] term term T

/-- An equation role, `Δ ⊢ a ≡ b : T`, with the role node's derivation. -/
private structure EquationRole (h : History) (Δ : List Expr) (a b T : Expr) where
  deriv : Option ProjDeriv
  ok : TDE0 (specEnvOfProjHistory h) (specEqsOfProjHistory h) (Δ.map LocalDecl.cdecl) a b T

private def readTyping (child : (Δ : List Expr) → Nat → Read h u (Entry h u Δ))
    (roles : List (String × Nat)) (k : String) (T : Expr) : Read h u (TypingRole h T) := do
  let ⟨e, d⟩ ← readRole child roles k []
  if ok : e.right = e.left ∧ e.type = T then
    return ⟨e.left, e.deriv, by rw [ok.1, ok.2] at d; exact d⟩
  else failure

private def readEquation (child : (Δ : List Expr) → Nat → Read h u (Entry h u Δ))
    (roles : List (String × Nat)) (k : String) (Δ : List Expr) (a b T : Expr) :
    Read h u (EquationRole h Δ a b T) := do
  let ⟨e, d⟩ ← readRole child roles k Δ
  if ok : e.left = a ∧ e.right = b ∧ e.type = T then
    return ⟨e.deriv, by rw [ok.1, ok.2.1, ok.2.2] at d; exact d⟩
  else failure

/-- A constant's declared type at universe zero. -/
private def constTyped (known : Known h) (c : Lean.Name) (T : Expr) :
    Option (PLift (TDE0 (specEnvOfProjHistory h) (specEqsOfProjHistory h) []
      (.const c []) (.const c []) T)) := do
  (← constant known 0 [] c).expect (.const c []) (.const c []) T

/-- The derivation a certificate records for a constant's typing. -/
private def constDeriv (c : Lean.Name) (T : Expr) : Option ProjDeriv := some (.constDF c 0 T [] [])

/-- A structural family a well-founded one depends on: the family node under its key when
present, otherwise the replay's own check of the Prelude operation. -/
private structure Dep (P : Lean.Name → Prop) where
  name : Lean.Name
  key : FamKey
  ok : P name

/-- The dependency under `key`. If the family names none, the Prelude's operation stands there, by its
defining equations. -/
private def addDep (known : Known h) (famChild : Nat → Read h u (Fam h)) (roles : List (String × Nat)) :
    Read h u (Dep (IsNatAddFamily (specEnvOfProjHistory h) (specEqsOfProjHistory h))) := do
  match roles.lookup "add" with
  | some i => let .add c _ ⟨ok⟩ ← famChild i | failure
              return ⟨c, .add c, ok⟩
  | none => let ⟨valid⟩ ← law .add
            let some ⟨ty⟩ := constTyped known `Nat.add (binTy natE) | failure
            return ⟨`Nat.add, .add `Nat.add, ty, fun U Γ => LiteralAdmission.reuse valid U .safe Γ⟩

private def subDep (known : Known h) (famChild : Nat → Read h u (Fam h)) (roles : List (String × Nat)) :
    Read h u (Dep (IsNatSubFamily (specEnvOfProjHistory h) (specEqsOfProjHistory h))) := do
  match roles.lookup "sub" with
  | some i => let .sub c _ ⟨ok⟩ ← famChild i | failure
              return ⟨c, .sub c, ok⟩
  | none => let ⟨valid⟩ ← law .sub
            let some ⟨ty⟩ := constTyped known `Nat.sub (binTy natE) | failure
            return ⟨`Nat.sub, .sub `Nat.sub, ty, fun U Γ => LiteralAdmission.reuse valid U .safe Γ⟩

private def mulDep (known : Known h) (famChild : Nat → Read h u (Fam h)) (roles : List (String × Nat)) :
    Read h u (Dep (IsNatMulFamily (specEnvOfProjHistory h) (specEqsOfProjHistory h))) := do
  match roles.lookup "mul" with
  | some i => let .mul c _ ⟨ok⟩ ← famChild i | failure
              return ⟨c, .mul c, ok⟩
  | none => let ⟨valid⟩ ← law .mul
            let some ⟨ty⟩ := constTyped known `Nat.mul (binTy natE) | failure
            return ⟨`Nat.mul, .mul `Nat.mul, ty, fun U Γ => LiteralAdmission.reuse valid U .safe Γ⟩

private def bleDep (known : Known h) (famChild : Nat → Read h u (Fam h)) (roles : List (String × Nat)) :
    Read h u (Dep fun c => IsNatBleFamily (specEnvOfProjHistory h) (specEqsOfProjHistory h)
      c `Bool `Bool.true `Bool.false) := do
  match roles.lookup "ble" with
  | some i => let .ble c _ ⟨ok⟩ ← famChild i | failure
              return ⟨c, .ble c, ok⟩
  | none => let ⟨valid⟩ ← law .ble
            let some ⟨ty⟩ := constTyped known `Nat.ble (binTy (.const `Bool [])) | failure
            return ⟨`Nat.ble, .ble `Nat.ble, ty, fun U Γ => LiteralAdmission.reuse valid U .safe Γ⟩

private def beqDep (known : Known h) (famChild : Nat → Read h u (Fam h)) (roles : List (String × Nat)) :
    Read h u (Dep fun c => IsNatBeqFamily (specEnvOfProjHistory h) (specEqsOfProjHistory h)
      c `Bool `Bool.true `Bool.false) := do
  match roles.lookup "beq" with
  | some i => let .beq c _ ⟨ok⟩ ← famChild i | failure
              return ⟨c, .beq c, ok⟩
  | none => let ⟨valid⟩ ← law .beq
            let some ⟨ty⟩ := constTyped known `Nat.beq (binTy (.const `Bool [])) | failure
            return ⟨`Nat.beq, .beq `Nat.beq, ty, fun U Γ => LiteralAdmission.reuse valid U .safe Γ⟩

/-- The typings of `Bool.true` and `Bool.false` a helper certificate records. -/
private def boolTypings : Option ProjDeriv × Option ProjDeriv :=
  (constDeriv `Bool.true (.const `Bool []), constDeriv `Bool.false (.const `Bool []))

/-- `branch`: `mkBoolBranch_family`. -/
private def readBranch (known : Known h)
    (child : (Δ : List Expr) → Nat → Read h u (Entry h u Δ))
    (_famChild : Nat → Read h u (Fam h)) (roles : List (String × Nat)) :
    Read h u (Fam h) := do
  let some ⟨hT⟩ := constTyped known `Bool.true (.const `Bool []) | failure
  let some ⟨hF⟩ := constTyped known `Bool.false (.const `Bool []) | failure
  let (dT, dF) := boolTypings
  let ⟨R, d_hRTy, hRTy⟩ ← readTyping child roles "R"
      ((.forallE (.const `Bool []) (.forallE (.sort .zero) (.sort .zero))))
  let ⟨br, d_hbrTy, hbrTy⟩ ← readTyping child roles "br"
      ((.forallE (.sort .zero) (.forallE (.const `Bool []) (.forallE (.app (.app R (.bvar 0)) (.bvar 1)) (.forallE (.forallE (.app (.app R (.const `Bool.true [])) (.bvar 2)) (.const natName [])) (.forallE (.forallE (.app (.app R (.const `Bool.false [])) (.bvar 3)) (.const natName [])) (.const natName [])))))))
  let ⟨d_hTrue, hTrue⟩ ← readEquation child roles "true"
      [(.forallE (.app (.app R (.const `Bool.false [])) (.bvar 2)) (.const natName [])), (.forallE (.app (.app R (.const `Bool.true [])) (.bvar 1)) (.const natName [])), (.app (.app R (.const `Bool.true [])) (.bvar 0)), (.sort .zero)]
      ((.app (.app (.app (.app (.app br (.bvar 3)) (.const `Bool.true [])) (.bvar 2)) (.bvar 1)) (.bvar 0)))
      ((.app (.bvar 1) (.bvar 2)))
      ((.const natName []))
  let ⟨d_hFalse, hFalse⟩ ← readEquation child roles "false"
      [(.forallE (.app (.app R (.const `Bool.false [])) (.bvar 2)) (.const natName [])), (.forallE (.app (.app R (.const `Bool.true [])) (.bvar 1)) (.const natName [])), (.app (.app R (.const `Bool.false [])) (.bvar 0)), (.sort .zero)]
      ((.app (.app (.app (.app (.app br (.bvar 3)) (.const `Bool.false [])) (.bvar 2)) (.bvar 1)) (.bvar 0)))
      ((.app (.bvar 0) (.bvar 2)))
      ((.const natName []))
  return .branch R br { key := .branch R br, extra := [R, br], opTy := d_hbrTy, roles := [dT, dF, d_hRTy, d_hTrue, d_hFalse] } ⟨mkBoolBranch_family known.closed hT hF hRTy hbrTy hTrue hFalse⟩

/-- `cond`: `mkBoolCond_family`. -/
private def readCond (known : Known h)
    (child : (Δ : List Expr) → Nat → Read h u (Entry h u Δ))
    (_famChild : Nat → Read h u (Fam h)) (roles : List (String × Nat)) :
    Read h u (Fam h) := do
  let some ⟨hT⟩ := constTyped known `Bool.true (.const `Bool []) | failure
  let some ⟨hF⟩ := constTyped known `Bool.false (.const `Bool []) | failure
  let (dT, dF) := boolTypings
  let ⟨condE, d_hc, hc⟩ ← readTyping child roles "cond"
      ((.forallE (.const `Bool []) (.forallE (.const natName []) (.forallE (.const natName []) (.const natName [])))))
  let ⟨d_hTrue, hTrue⟩ ← readEquation child roles "true"
      [(.const natName []), (.const natName [])]
      ((.app (.app (.app condE (.const `Bool.true [])) (.bvar 1)) (.bvar 0)))
      ((.bvar 1))
      ((.const natName []))
  let ⟨d_hFalse, hFalse⟩ ← readEquation child roles "false"
      [(.const natName []), (.const natName [])]
      ((.app (.app (.app condE (.const `Bool.false [])) (.bvar 1)) (.bvar 0)))
      ((.bvar 0))
      ((.const natName []))
  return .cond condE { key := .cond condE, extra := [condE], opTy := d_hc, roles := [dT, dF, d_hTrue, d_hFalse] } ⟨mkBoolCond_family known.closed hT hF hc hTrue hFalse⟩

/-- `eagerId`: `mkNatEagerId_family`. -/
private def readEagerId (known : Known h)
    (child : (Δ : List Expr) → Nat → Read h u (Entry h u Δ))
    (_famChild : Nat → Read h u (Fam h)) (roles : List (String × Nat)) :
    Read h u (Fam h) := do
  let ⟨eagerE, d_heTy, heTy⟩ ← readTyping child roles "eager"
      ((.forallE natE natE))
  let ⟨d_heEq, heEq⟩ ← readEquation child roles "eq"
      [natE]
      ((.app eagerE (.bvar 0)))
      ((.bvar 0))
      (natE)
  return .eager eagerE { key := .eager eagerE, extra := [eagerE], variant := 0, opTy := d_heTy, roles := [d_heEq] } ⟨mkNatEagerId_family known.closed heTy heEq⟩

/-- `eagerBeq`: `mkNatEagerBeq_family`. -/
private def readEagerBeq (known : Known h)
    (child : (Δ : List Expr) → Nat → Read h u (Entry h u Δ))
    (famChild : Nat → Read h u (Fam h)) (roles : List (String × Nat)) :
    Read h u (Fam h) := do
  let ⟨beqN, kBeq, hbeq⟩ ← beqDep known famChild roles
  let .cond condE _ ⟨hcond⟩ ← famChild (← key roles "cond") | failure
  let ⟨eagerE, d_heTy, heTy⟩ ← readTyping child roles "eager"
      ((.forallE natE natE))
  let ⟨d_heEq, heEq⟩ ← readEquation child roles "eq"
      [natE]
      ((.app eagerE (.bvar 0)))
      ((.app (.app (.app condE (app2 beqN (.bvar 0) (.bvar 0))) (.bvar 0)) (.bvar 0)))
      (natE)
  return .eager eagerE { key := .eager eagerE, deps := [kBeq, .cond condE], extra := [eagerE], variant := 1, opTy := d_heTy, roles := [d_heEq] } ⟨mkNatEagerBeq_family known.closed hbeq hcond heTy heEq⟩

/-- `div`: `mkNatDiv_family`. -/
private def readDiv (known : Known h)
    (child : (Δ : List Expr) → Nat → Read h u (Entry h u Δ))
    (famChild : Nat → Read h u (Fam h)) (roles : List (String × Nat)) (c : Lean.Name) :
    Read h u (Fam h) := do
  let some ⟨⟨hnat, hz, hs⟩⟩ := natSetting known 0 [] | failure
  let ⟨addN, kAdd, hadd⟩ ← addDep known famChild roles
  let ⟨subN, kSub, hsub⟩ ← subDep known famChild roles
  let ⟨bleN, kBle, hble⟩ ← bleDep known famChild roles
  let some ⟨hdiv⟩ := constTyped known c (binTy natE) | failure
  let dOp := constDeriv c (binTy natE)
  let .branch R br _ ⟨hbr⟩ ← famChild (← key roles "branch") | failure
  let ⟨ltP, d_hltP, hltP⟩ ← readTyping child roles "ltP"
      ((.forallE natE (.forallE natE (.sort .zero))))
  let ⟨leP, d_hleP, hleP⟩ ← readTyping child roles "leP"
      ((.forallE natE (.forallE natE (.sort .zero))))
  let ⟨decLtR, d_hdecLtR, hdecLtR⟩ ← readTyping child roles "decLtR"
      ((.forallE natE (.app (.app R (app2 bleN (succE zeroE) (.bvar 0))) (.app (.app ltP zeroE) (.bvar 0)))))
  let ⟨decLeR, d_hdecLeR, hdecLeR⟩ ← readTyping child roles "decLeR"
      ((.forallE natE (.forallE natE (.app (.app R (app2 bleN (.bvar 1) (.bvar 0))) (.app (.app leP (.bvar 1)) (.bvar 0))))))
  let ⟨ltSucc, d_hltSucc, hltSucc⟩ ← readTyping child roles "ltSucc"
      ((.forallE natE (.app (.app ltP (.bvar 0)) (succE (.bvar 0)))))
  let ⟨fuelStep, d_hfuelStep, hfuelStep⟩ ← readTyping child roles "fuelStep"
      ((.forallE natE (.forallE (.app (.app R (.const `Bool.true [])) (.app (.app ltP zeroE) (.bvar 0))) (.forallE natE (.forallE natE (.forallE (.app (.app ltP (.bvar 0)) (succE (.bvar 1))) (.forallE (.app (.app R (.const `Bool.true [])) (.app (.app leP (.bvar 4)) (.bvar 1))) (.app (.app ltP (app2 subN (.bvar 2) (.bvar 5))) (.bvar 3)))))))))
  let ⟨go, d_hgo, hgo⟩ ← readTyping child roles "go"
      ((.forallE natE (.forallE (.app (.app R (.const `Bool.true [])) (.app (.app ltP zeroE) (.bvar 0))) (.forallE natE (.forallE natE (.forallE (.app (.app ltP (.bvar 0)) (.bvar 1)) natE))))))
  let ⟨d_hTop, hTop⟩ ← readEquation child roles "top"
      [natE, natE]
      ((app2 c (.bvar 1) (.bvar 0)))
      ((.app (.app (.app (.app (.app br (.app (.app ltP zeroE) (.bvar 0))) (app2 bleN (succE zeroE) (.bvar 0))) (.app decLtR (.bvar 0))) (.lam (.app (.app R (.const `Bool.true [])) (.app (.app ltP zeroE) (.bvar 0))) (.app (.app (.app (.app (.app go (.bvar 1)) (.bvar 0)) (succE (.bvar 2))) (.bvar 2)) (.app ltSucc (.bvar 2))))) (.lam (.app (.app R (.const `Bool.false [])) (.app (.app ltP zeroE) (.bvar 0))) zeroE)))
      (natE)
  let ⟨d_hStep, hStep⟩ ← readEquation child roles "step"
      [(.app (.app ltP (.bvar 0)) (succE (.bvar 1))), natE, natE, (.app (.app R (.const `Bool.true [])) (.app (.app ltP zeroE) (.bvar 0))), natE]
      ((.app (.app (.app (.app (.app go (.bvar 4)) (.bvar 3)) (succE (.bvar 2))) (.bvar 1)) (.bvar 0)))
      ((.app (.app (.app (.app (.app br (.app (.app leP (.bvar 4)) (.bvar 1))) (app2 bleN (.bvar 4) (.bvar 1))) (.app (.app decLeR (.bvar 4)) (.bvar 1))) (.lam (.app (.app R (.const `Bool.true [])) (.app (.app leP (.bvar 4)) (.bvar 1))) (app2 addN (.app (.app (.app (.app (.app go (.bvar 5)) (.bvar 4)) (.bvar 3)) (app2 subN (.bvar 2) (.bvar 5))) (.app (.app (.app (.app (.app (.app fuelStep (.bvar 5)) (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0))) (succE zeroE)))) (.lam (.app (.app R (.const `Bool.false [])) (.app (.app leP (.bvar 4)) (.bvar 1))) zeroE)))
      (natE)
  return .div c { key := .div c, deps := [kAdd, kSub, kBle, .branch R br], extra := [R, br, ltP, leP, decLtR, decLeR, ltSucc, fuelStep, go], opTy := dOp, roles := [d_hltP, d_hleP, d_hdecLtR, d_hdecLeR, d_hltSucc, d_hfuelStep, d_hgo, d_hTop, d_hStep] } ⟨mkNatDiv_family hnat known.closed hz hs hadd hsub hble hbr hltP hleP hdecLtR hdecLeR hltSucc hfuelStep hgo hdiv hTop hStep⟩

/-- `modCore`: `mkNatModCore_family`. -/
private def readModCore (known : Known h)
    (child : (Δ : List Expr) → Nat → Read h u (Entry h u Δ))
    (famChild : Nat → Read h u (Fam h)) (roles : List (String × Nat)) (c : Lean.Name) :
    Read h u (Fam h) := do
  let some ⟨⟨hnat, hz, hs⟩⟩ := natSetting known 0 [] | failure
  let ⟨subN, kSub, hsub⟩ ← subDep known famChild roles
  let ⟨bleN, kBle, hble⟩ ← bleDep known famChild roles
  let some ⟨hmod⟩ := constTyped known c (binTy natE) | failure
  let dOp := constDeriv c (binTy natE)
  let .branch R br _ ⟨hbr⟩ ← famChild (← key roles "branch") | failure
  let ⟨ltP, d_hltP, hltP⟩ ← readTyping child roles "ltP"
      ((.forallE natE (.forallE natE (.sort .zero))))
  let ⟨leP, d_hleP, hleP⟩ ← readTyping child roles "leP"
      ((.forallE natE (.forallE natE (.sort .zero))))
  let ⟨decLtR, d_hdecLtR, hdecLtR⟩ ← readTyping child roles "decLtR"
      ((.forallE natE (.app (.app R (app2 bleN (succE zeroE) (.bvar 0))) (.app (.app ltP zeroE) (.bvar 0)))))
  let ⟨decLeR, d_hdecLeR, hdecLeR⟩ ← readTyping child roles "decLeR"
      ((.forallE natE (.forallE natE (.app (.app R (app2 bleN (.bvar 1) (.bvar 0))) (.app (.app leP (.bvar 1)) (.bvar 0))))))
  let ⟨ltSucc, d_hltSucc, hltSucc⟩ ← readTyping child roles "ltSucc"
      ((.forallE natE (.app (.app ltP (.bvar 0)) (succE (.bvar 0)))))
  let ⟨fuelStep, d_hfuelStep, hfuelStep⟩ ← readTyping child roles "fuelStep"
      ((.forallE natE (.forallE (.app (.app R (.const `Bool.true [])) (.app (.app ltP zeroE) (.bvar 0))) (.forallE natE (.forallE natE (.forallE (.app (.app ltP (.bvar 0)) (succE (.bvar 1))) (.forallE (.app (.app R (.const `Bool.true [])) (.app (.app leP (.bvar 4)) (.bvar 1))) (.app (.app ltP (app2 subN (.bvar 2) (.bvar 5))) (.bvar 3)))))))))
  let ⟨go, d_hgo, hgo⟩ ← readTyping child roles "go"
      ((.forallE natE (.forallE (.app (.app R (.const `Bool.true [])) (.app (.app ltP zeroE) (.bvar 0))) (.forallE natE (.forallE natE (.forallE (.app (.app ltP (.bvar 0)) (.bvar 1)) natE))))))
  let ⟨d_hTop, hTop⟩ ← readEquation child roles "top"
      [natE, natE]
      ((app2 c (.bvar 1) (.bvar 0)))
      ((.app (.app (.app (.app (.app br (.app (.app ltP zeroE) (.bvar 0))) (app2 bleN (succE zeroE) (.bvar 0))) (.app decLtR (.bvar 0))) (.lam (.app (.app R (.const `Bool.true [])) (.app (.app ltP zeroE) (.bvar 0))) (.app (.app (.app (.app (.app go (.bvar 1)) (.bvar 0)) (succE (.bvar 2))) (.bvar 2)) (.app ltSucc (.bvar 2))))) (.lam (.app (.app R (.const `Bool.false [])) (.app (.app ltP zeroE) (.bvar 0))) (.bvar 2))))
      (natE)
  let ⟨d_hStep, hStep⟩ ← readEquation child roles "step"
      [(.app (.app ltP (.bvar 0)) (succE (.bvar 1))), natE, natE, (.app (.app R (.const `Bool.true [])) (.app (.app ltP zeroE) (.bvar 0))), natE]
      ((.app (.app (.app (.app (.app go (.bvar 4)) (.bvar 3)) (succE (.bvar 2))) (.bvar 1)) (.bvar 0)))
      ((.app (.app (.app (.app (.app br (.app (.app leP (.bvar 4)) (.bvar 1))) (app2 bleN (.bvar 4) (.bvar 1))) (.app (.app decLeR (.bvar 4)) (.bvar 1))) (.lam (.app (.app R (.const `Bool.true [])) (.app (.app leP (.bvar 4)) (.bvar 1))) (.app (.app (.app (.app (.app go (.bvar 5)) (.bvar 4)) (.bvar 3)) (app2 subN (.bvar 2) (.bvar 5))) (.app (.app (.app (.app (.app (.app fuelStep (.bvar 5)) (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0))))) (.lam (.app (.app R (.const `Bool.false [])) (.app (.app leP (.bvar 4)) (.bvar 1))) (.bvar 2))))
      (natE)
  return .mod c { key := .mod c, deps := [kSub, kBle, .branch R br], extra := [R, br, ltP, leP, decLtR, decLeR, ltSucc, fuelStep, go], variant := 0, opTy := dOp, roles := [d_hltP, d_hleP, d_hdecLtR, d_hdecLeR, d_hltSucc, d_hfuelStep, d_hgo, d_hTop, d_hStep] } ⟨mkNatModCore_family hnat known.closed hz hs hsub hble hbr hltP hleP hdecLtR hdecLeR hltSucc hfuelStep hgo hmod hTop hStep⟩

/-- `modWrap`: `mkNatModWrap_family`. -/
private def readModWrap (known : Known h)
    (child : (Δ : List Expr) → Nat → Read h u (Entry h u Δ))
    (famChild : Nat → Read h u (Fam h)) (roles : List (String × Nat)) (c : Lean.Name) :
    Read h u (Fam h) := do
  let some ⟨⟨hnat, hz, hs⟩⟩ := natSetting known 0 [] | failure
  let ⟨bleN, kBle, hble⟩ ← bleDep known famChild roles
  let some ⟨hmod⟩ := constTyped known c (binTy natE) | failure
  let dOp := constDeriv c (binTy natE)
  let .branch R br _ ⟨hbr⟩ ← famChild (← key roles "branch") | failure
  let .mod coreC _ ⟨hcore⟩ ← famChild (← key roles "core") | failure
  let ⟨leP, d_hleP, hleP⟩ ← readTyping child roles "leP"
      ((.forallE natE (.forallE natE (.sort .zero))))
  let ⟨decLeR, d_hdecLeR, hdecLeR⟩ ← readTyping child roles "decLeR"
      ((.forallE natE (.forallE natE (.app (.app R (app2 bleN (.bvar 1) (.bvar 0))) (.app (.app leP (.bvar 1)) (.bvar 0))))))
  let ⟨d_h0, h0⟩ ← readEquation child roles "zero"
      [natE]
      ((app2 c zeroE (.bvar 0)))
      (zeroE)
      (natE)
  let ⟨d_hS, hS⟩ ← readEquation child roles "succ"
      [natE, natE]
      ((app2 c (succE (.bvar 1)) (.bvar 0)))
      ((.app (.app (.app (.app (.app br (.app (.app leP (.bvar 0)) (succE (.bvar 1)))) (app2 bleN (.bvar 0) (succE (.bvar 1)))) (.app (.app decLeR (.bvar 0)) (succE (.bvar 1)))) (.lam (.app (.app R (.const `Bool.true [])) (.app (.app leP (.bvar 0)) (succE (.bvar 1)))) (app2 coreC (succE (.bvar 2)) (.bvar 1)))) (.lam (.app (.app R (.const `Bool.false [])) (.app (.app leP (.bvar 0)) (succE (.bvar 1)))) (succE (.bvar 2)))))
      (natE)
  return .mod c { key := .mod c, deps := [kBle, .branch R br, .mod coreC], extra := [R, br, leP, decLeR], variant := 1, opTy := dOp, roles := [d_hleP, d_hdecLeR, d_h0, d_hS] } ⟨mkNatModWrap_family hnat known.closed hz hs hble hbr hcore hleP hdecLeR hmod h0 hS⟩

/-- `gcd`: `mkNatGcd_family`. -/
private def readGcd (known : Known h)
    (child : (Δ : List Expr) → Nat → Read h u (Entry h u Δ))
    (famChild : Nat → Read h u (Fam h)) (roles : List (String × Nat)) (c : Lean.Name) :
    Read h u (Fam h) := do
  let some ⟨⟨hnat, hz, hs⟩⟩ := natSetting known 0 [] | failure
  let ⟨addN, kAdd, hadd⟩ ← addDep known famChild roles
  let ⟨beqN, kBeq, hbeq⟩ ← beqDep known famChild roles
  let some ⟨hgcd⟩ := constTyped known c (binTy natE) | failure
  let dOp := constDeriv c (binTy natE)
  let .mod modC _ ⟨hmod⟩ ← famChild (← key roles "mod") | failure
  let .branch R br _ ⟨hbr⟩ ← famChild (← key roles "branch") | failure
  let .eager eagerE _ ⟨heager⟩ ← famChild (← key roles "eager") | failure
  let ⟨ltP, d_hltP, hltP⟩ ← readTyping child roles "ltP"
      ((.forallE natE (.forallE natE (.sort .zero))))
  let ⟨eqP, d_heqP, heqP⟩ ← readTyping child roles "eqP"
      ((.forallE natE (.forallE natE (.sort .zero))))
  let ⟨decEqR, d_hdecEqR, hdecEqR⟩ ← readTyping child roles "decEqR"
      ((.forallE natE (.app (.app R (app2 beqN (.bvar 0) zeroE)) (.app (.app eqP (.bvar 0)) zeroE))))
  let ⟨ltSucc, d_hltSucc, hltSucc⟩ ← readTyping child roles "ltSucc"
      ((.forallE natE (.forallE natE (.app (.app ltP (.bvar 1)) (.app eagerE (app2 addN (.bvar 1) (succE zeroE)))))))
  let ⟨fuelStep, d_hfuelStep, hfuelStep⟩ ← readTyping child roles "fuelStep"
      ((.forallE natE (.forallE natE (.forallE natE (.forallE (.app (.app ltP (.bvar 1)) (succE (.bvar 2))) (.forallE (.app (.app R (.const `Bool.false [])) (.app (.app eqP (.bvar 2)) zeroE)) (.app (.app ltP (app2 modC (.bvar 2) (.bvar 3))) (.bvar 4))))))))
  let ⟨go, d_hgo, hgo⟩ ← readTyping child roles "go"
      ((.forallE natE (.forallE natE (.forallE natE (.forallE (.app (.app ltP (.bvar 1)) (.bvar 2)) natE)))))
  let ⟨d_hTop, hTop⟩ ← readEquation child roles "top"
      [natE, natE]
      ((app2 c (.bvar 1) (.bvar 0)))
      ((.app (.app (.app (.app go (.app eagerE (app2 addN (.bvar 1) (succE zeroE)))) (.bvar 1)) (.bvar 0)) (.app (.app ltSucc (.bvar 1)) (.bvar 0))))
      (natE)
  let ⟨d_hStep, hStep⟩ ← readEquation child roles "step"
      [(.app (.app ltP (.bvar 1)) (succE (.bvar 2))), natE, natE, natE]
      ((.app (.app (.app (.app go (succE (.bvar 3))) (.bvar 2)) (.bvar 1)) (.bvar 0)))
      ((.app (.app (.app (.app (.app br (.app (.app eqP (.bvar 2)) zeroE)) (app2 beqN (.bvar 2) zeroE)) (.app decEqR (.bvar 2))) (.lam (.app (.app R (.const `Bool.true [])) (.app (.app eqP (.bvar 2)) zeroE)) (.bvar 2))) (.lam (.app (.app R (.const `Bool.false [])) (.app (.app eqP (.bvar 2)) zeroE)) (.app (.app (.app (.app go (.bvar 4)) (app2 modC (.bvar 2) (.bvar 3))) (.bvar 3)) (.app (.app (.app (.app (.app fuelStep (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0))))))
      (natE)
  return .gcd c { key := .gcd c, deps := [kAdd, .mod modC, kBeq, .branch R br, .eager eagerE], extra := [R, br, eagerE, ltP, eqP, decEqR, ltSucc, fuelStep, go], opTy := dOp, roles := [d_hltP, d_heqP, d_hdecEqR, d_hltSucc, d_hfuelStep, d_hgo, d_hTop, d_hStep] } ⟨mkNatGcd_family hnat known.closed hz hs hadd hmod hbeq hbr heager hltP heqP hdecEqR hltSucc hfuelStep hgo hgcd hTop hStep⟩

/-- `log2`: `mkNatLog2_family`. -/
private def readLog2 (known : Known h)
    (child : (Δ : List Expr) → Nat → Read h u (Entry h u Δ))
    (famChild : Nat → Read h u (Fam h)) (roles : List (String × Nat)) (c : Lean.Name) :
    Read h u (Fam h) := do
  let some ⟨⟨hnat, hz, hs⟩⟩ := natSetting known 0 [] | failure
  let ⟨bleN, kBle, hble⟩ ← bleDep known famChild roles
  let some ⟨hlog2⟩ := constTyped known c (.forallE natE natE) | failure
  let dOp := constDeriv c (.forallE natE natE)
  let .div divC _ ⟨hdiv⟩ ← famChild (← key roles "div") | failure
  let .cond condE _ ⟨hcond⟩ ← famChild (← key roles "cond") | failure
  let ⟨go, d_hgo, hgo⟩ ← readTyping child roles "go"
      ((binTy natE))
  let ⟨d_hTop, hTop⟩ ← readEquation child roles "top"
      [natE]
      ((.app (.const c []) (.bvar 0)))
      ((.app (.app go (.bvar 0)) (.bvar 0)))
      (natE)
  let ⟨d_hBase, hBase⟩ ← readEquation child roles "base"
      [natE]
      ((.app (.app go zeroE) (.bvar 0)))
      (zeroE)
      (natE)
  let ⟨d_hStep, hStep⟩ ← readEquation child roles "step"
      [natE, natE]
      ((.app (.app go (succE (.bvar 1))) (.bvar 0)))
      ((.app (.app (.app condE (app2 bleN (succE (succE zeroE)) (.bvar 0))) (succE (.app (.app go (.bvar 1)) (app2 divC (.bvar 0) (succE (succE zeroE)))))) zeroE))
      (natE)
  return .log2 c { key := .log2 c, deps := [.div divC, kBle, .cond condE], extra := [condE, go], opTy := dOp, roles := [d_hgo, d_hTop, d_hBase, d_hStep] } ⟨mkNatLog2_family hnat known.closed hz hs hdiv hble hcond hgo hlog2 hTop hBase hStep⟩

/-- `bitwise`: `mkNatBitwise_family`. -/
private def readBitwise (known : Known h)
    (child : (Δ : List Expr) → Nat → Read h u (Entry h u Δ))
    (famChild : Nat → Read h u (Fam h)) (roles : List (String × Nat)) (c : Lean.Name) :
    Read h u (Fam h) := do
  let some ⟨⟨hnat, hz, hs⟩⟩ := natSetting known 0 [] | failure
  let ⟨addN, kAdd, hadd⟩ ← addDep known famChild roles
  let ⟨beqN, kBeq, hbeq⟩ ← beqDep known famChild roles
  let some bw := constant known 0 [] c | failure
  let dOp := constDeriv c bw.type
  let .div divC _ ⟨hdiv⟩ ← famChild (← key roles "div") | failure
  let .mod modC _ ⟨hmod⟩ ← famChild (← key roles "mod") | failure
  let .cond condE _ ⟨hcond⟩ ← famChild (← key roles "cond") | failure
  let .branch R br _ ⟨hbr⟩ ← famChild (← key roles "branch") | failure
  let .eager eagerE _ ⟨heager⟩ ← famChild (← key roles "eager") | failure
  let ⟨ltP, d_hltP, hltP⟩ ← readTyping child roles "ltP"
      ((.forallE natE (.forallE natE (.sort .zero))))
  let ⟨eqP, d_heqP, heqP⟩ ← readTyping child roles "eqP"
      ((.forallE natE (.forallE natE (.sort .zero))))
  let ⟨decEqR, d_hdecEqR, hdecEqR⟩ ← readTyping child roles "decEqR"
      ((.forallE natE (.app (.app R (app2 beqN (.bvar 0) zeroE)) (.app (.app eqP (.bvar 0)) zeroE))))
  let ⟨ltSucc, d_hltSucc, hltSucc⟩ ← readTyping child roles "ltSucc"
      ((.forallE natE (.forallE natE (.app (.app ltP (.bvar 1)) (.app eagerE (app2 addN (.bvar 1) (succE zeroE)))))))
  let ⟨fuelStep, d_hfuelStep, hfuelStep⟩ ← readTyping child roles "fuelStep"
      ((.forallE natE (.forallE natE (.forallE natE (.forallE (.app (.app ltP (.bvar 1)) (succE (.bvar 2))) (.forallE (.app (.app R (.const `Bool.false [])) (.app (.app eqP (.bvar 2)) zeroE)) (.app (.app ltP (app2 divC (.bvar 3) (succE (succE zeroE)))) (.bvar 4))))))))
  let ⟨go, d_hgo, hgo⟩ ← readTyping child roles "go"
      ((.forallE (.forallE (.const `Bool []) (.forallE (.const `Bool []) (.const `Bool []))) (.forallE natE (.forallE natE (.forallE natE (.forallE (.app (.app ltP (.bvar 1)) (.bvar 2)) natE))))))
  let ⟨d_hTop, hTop⟩ ← readEquation child roles "top"
      [natE, natE, (.forallE (.const `Bool []) (.forallE (.const `Bool []) (.const `Bool [])))]
      ((.app (.app (.app (.const c []) (.bvar 2)) (.bvar 1)) (.bvar 0)))
      ((.app (.app (.app (.app (.app go (.bvar 2)) (.app eagerE (app2 addN (.bvar 1) (succE zeroE)))) (.bvar 1)) (.bvar 0)) (.app (.app ltSucc (.bvar 1)) (.bvar 0))))
      (natE)
  let ⟨d_hStep, hStep⟩ ← readEquation child roles "step"
      [(.app (.app ltP (.bvar 1)) (succE (.bvar 2))), natE, natE, natE, (.forallE (.const `Bool []) (.forallE (.const `Bool []) (.const `Bool [])))]
      ((.app (.app (.app (.app (.app go (.bvar 4)) (succE (.bvar 3))) (.bvar 2)) (.bvar 1)) (.bvar 0)))
      ((.app (.app (.app (.app (.app br (.app (.app eqP (.bvar 2)) zeroE)) (app2 beqN (.bvar 2) zeroE)) (.app decEqR (.bvar 2))) (.lam (.app (.app R (.const `Bool.true [])) (.app (.app eqP (.bvar 2)) zeroE)) (.app (.app (.app condE (.app (.app (.bvar 5) (.const `Bool.false [])) (.const `Bool.true []))) (.bvar 2)) zeroE))) (.lam (.app (.app R (.const `Bool.false [])) (.app (.app eqP (.bvar 2)) zeroE)) (.app (.app (.app (.app (.app br (.app (.app eqP (.bvar 2)) zeroE)) (app2 beqN (.bvar 2) zeroE)) (.app decEqR (.bvar 2))) (.lam (.app (.app R (.const `Bool.true [])) (.app (.app eqP (.bvar 2)) zeroE)) (.app (.app (.app condE (.app (.app (.bvar 6) (.const `Bool.true [])) (.const `Bool.false []))) (.bvar 4)) zeroE))) (.lam (.app (.app R (.const `Bool.false [])) (.app (.app eqP (.bvar 2)) zeroE)) (.app (.app (.app condE (.app (.app (.bvar 6) (app2 beqN (app2 modC (.bvar 4) (succE (succE zeroE))) (succE zeroE))) (app2 beqN (app2 modC (.bvar 3) (succE (succE zeroE))) (succE zeroE)))) (app2 addN (app2 addN (.app (.app (.app (.app (.app go (.bvar 6)) (.bvar 5)) (app2 divC (.bvar 4) (succE (succE zeroE)))) (app2 divC (.bvar 3) (succE (succE zeroE)))) (.app (.app (.app (.app (.app fuelStep (.bvar 5)) (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 1))) (.app (.app (.app (.app (.app go (.bvar 6)) (.bvar 5)) (app2 divC (.bvar 4) (succE (succE zeroE)))) (app2 divC (.bvar 3) (succE (succE zeroE)))) (.app (.app (.app (.app (.app fuelStep (.bvar 5)) (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 1)))) (succE zeroE))) (app2 addN (.app (.app (.app (.app (.app go (.bvar 6)) (.bvar 5)) (app2 divC (.bvar 4) (succE (succE zeroE)))) (app2 divC (.bvar 3) (succE (succE zeroE)))) (.app (.app (.app (.app (.app fuelStep (.bvar 5)) (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 1))) (.app (.app (.app (.app (.app go (.bvar 6)) (.bvar 5)) (app2 divC (.bvar 4) (succE (succE zeroE)))) (app2 divC (.bvar 3) (succE (succE zeroE)))) (.app (.app (.app (.app (.app fuelStep (.bvar 5)) (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 1))))))))))
      (natE)
  return .bitwise c { key := .bitwise c, deps := [kAdd, .div divC, .mod modC, kBeq, .cond condE, .branch R br, .eager eagerE], extra := [R, br, condE, eagerE, ltP, eqP, decEqR, ltSucc, fuelStep, go], opTy := dOp, roles := [d_hltP, d_heqP, d_hdecEqR, d_hltSucc, d_hfuelStep, d_hgo, d_hTop, d_hStep] } ⟨mkNatBitwise_family hnat known.closed hz hs hadd hdiv hmod hbeq hcond hbr heager hltP heqP hdecEqR hltSucc hfuelStep hgo hTop hStep⟩

/-- `bitop`: `mkNatBitwiseOp_family`. -/
private def readBitop (known : Known h)
    (child : (Δ : List Expr) → Nat → Read h u (Entry h u Δ))
    (famChild : Nat → Read h u (Fam h)) (roles : List (String × Nat)) (op : BitOp) (c : Lean.Name) :
    Read h u (Fam h) := do
  let some ⟨hopTy⟩ := constTyped known c (binTy natE) | failure
  let dOp := constDeriv c (binTy natE)
  let .bitwise bwC _ ⟨hbw⟩ ← famChild (← key roles "bitwise") | failure
  let ⟨g, d_hgTy, hgTy⟩ ← readTyping child roles "g"
      ((.forallE (.const `Bool []) (.forallE (.const `Bool []) (.const `Bool []))))
  let ⟨d_hff, hff⟩ ← readEquation child roles "ff"
      []
      ((.app (.app g (.const `Bool.false [])) (.const `Bool.false [])))
      ((boolConst `Bool.true `Bool.false (op.fn false false)))
      ((.const `Bool []))
  let ⟨d_hft, hft⟩ ← readEquation child roles "ft"
      []
      ((.app (.app g (.const `Bool.false [])) (.const `Bool.true [])))
      ((boolConst `Bool.true `Bool.false (op.fn false true)))
      ((.const `Bool []))
  let ⟨d_htf, htf⟩ ← readEquation child roles "tf"
      []
      ((.app (.app g (.const `Bool.true [])) (.const `Bool.false [])))
      ((boolConst `Bool.true `Bool.false (op.fn true false)))
      ((.const `Bool []))
  let ⟨d_htt, htt⟩ ← readEquation child roles "tt"
      []
      ((.app (.app g (.const `Bool.true [])) (.const `Bool.true [])))
      ((boolConst `Bool.true `Bool.false (op.fn true true)))
      ((.const `Bool []))
  let ⟨d_hopEq, hopEq⟩ ← readEquation child roles "op"
      [natE, natE]
      ((app2 c (.bvar 1) (.bvar 0)))
      ((.app (.app (.app (.const bwC []) g) (.bvar 1)) (.bvar 0)))
      (natE)
  return .bitop op c { key := op.key c, deps := [.bitwise bwC], extra := [g], opTy := dOp, roles := [d_hgTy, d_hff, d_hft, d_htf, d_htt, d_hopEq] } ⟨(mkNatBitwiseOp_family known.closed hbw (fn := op.fn) (h00 := by cases op <;> rfl) hgTy hff hft htf htt hopTy hopEq).2⟩

/-- `shiftRight`: `mkNatShr_family`. -/
private def readShr (known : Known h)
    (child : (Δ : List Expr) → Nat → Read h u (Entry h u Δ))
    (famChild : Nat → Read h u (Fam h)) (roles : List (String × Nat)) (c : Lean.Name) :
    Read h u (Fam h) := do
  let some ⟨⟨hnat, hz, hs⟩⟩ := natSetting known 0 [] | failure
  let some ⟨hc⟩ := constTyped known c (binTy natE) | failure
  let dOp := constDeriv c (binTy natE)
  let .div divC _ ⟨hdiv⟩ ← famChild (← key roles "div") | failure
  let ⟨d_h0, h0⟩ ← readEquation child roles "zero"
      [natE]
      ((app2 c (.bvar 0) zeroE))
      ((.bvar 0))
      (natE)
  let ⟨d_hS, hS⟩ ← readEquation child roles "succ"
      [natE, natE]
      ((app2 c (.bvar 1) (succE (.bvar 0))))
      ((app2 divC (app2 c (.bvar 1) (.bvar 0)) (succE (succE zeroE))))
      (natE)
  return .shr c { key := .shr c, deps := [.div divC], opTy := dOp, roles := [d_h0, d_hS] } ⟨mkNatShr_family hnat known.closed hz hs hdiv hc h0 hS⟩

/-- `add`: `mkNatAdd_family`. -/
private def readAdd (known : Known h)
    (child : (Δ : List Expr) → Nat → Read h u (Entry h u Δ))
    (_famChild : Nat → Read h u (Fam h)) (roles : List (String × Nat)) (c : Lean.Name) :
    Read h u (Fam h) := do
  let some ⟨⟨hnat, hz, hs⟩⟩ := natSetting known 0 [] | failure
  let some ⟨hc⟩ := constTyped known c (binTy natE) | failure
  let dOp := constDeriv c (binTy natE)
  let ⟨d_h0, h0⟩ ← readEquation child roles "zero"
      [natE]
      ((app2 c (.bvar 0) zeroE))
      ((.bvar 0))
      (natE)
  let ⟨d_hS, hS⟩ ← readEquation child roles "succ"
      [natE, natE]
      ((app2 c (.bvar 1) (succE (.bvar 0))))
      ((succE (app2 c (.bvar 1) (.bvar 0))))
      (natE)
  return .add c { key := .add c, opTy := dOp, roles := [d_h0, d_hS] } ⟨mkNatAdd_family hnat known.closed hz hs hc h0 hS⟩

/-- `pred`: `mkNatPred_family`. -/
private def readPred (known : Known h)
    (child : (Δ : List Expr) → Nat → Read h u (Entry h u Δ))
    (_famChild : Nat → Read h u (Fam h)) (roles : List (String × Nat)) (c : Lean.Name) :
    Read h u (Fam h) := do
  let some ⟨⟨hnat, hz, hs⟩⟩ := natSetting known 0 [] | failure
  let some ⟨hc⟩ := constTyped known c (.forallE natE natE) | failure
  let dOp := constDeriv c (.forallE natE natE)
  let ⟨d_h0, h0⟩ ← readEquation child roles "zero"
      []
      ((.app (.const c []) zeroE))
      ((litE 0))
      (natE)
  let ⟨d_h1, h1⟩ ← readEquation child roles "succ"
      [natE]
      ((.app (.const c []) (succE (.bvar 0))))
      ((.bvar 0))
      (natE)
  return .pred c { key := .pred c, opTy := dOp, roles := [d_h0, d_h1] } ⟨mkNatPred_family hnat known.closed hz hs hc h0 h1⟩

/-- `sub`: `mkNatSub_family`. -/
private def readSub (known : Known h)
    (child : (Δ : List Expr) → Nat → Read h u (Entry h u Δ))
    (famChild : Nat → Read h u (Fam h)) (roles : List (String × Nat)) (c : Lean.Name) :
    Read h u (Fam h) := do
  let some ⟨⟨hnat, hz, hs⟩⟩ := natSetting known 0 [] | failure
  let .pred predN _ ⟨hpred⟩ ← famChild (← key roles "pred") | failure
  let some ⟨hc⟩ := constTyped known c (binTy natE) | failure
  let dOp := constDeriv c (binTy natE)
  let ⟨d_h0, h0⟩ ← readEquation child roles "zero"
      [natE]
      ((app2 c (.bvar 0) zeroE))
      ((.bvar 0))
      (natE)
  let ⟨d_hS, hS⟩ ← readEquation child roles "succ"
      [natE, natE]
      ((app2 c (.bvar 1) (succE (.bvar 0))))
      ((.app (.const predN []) (app2 c (.bvar 1) (.bvar 0))))
      (natE)
  return .sub c { key := .sub c, deps := [.pred predN], opTy := dOp, roles := [d_h0, d_hS] } ⟨mkNatSub_family hnat known.closed hz hs hpred hc h0 hS⟩

/-- `mul`: `mkNatMul_family`. -/
private def readMul (known : Known h)
    (child : (Δ : List Expr) → Nat → Read h u (Entry h u Δ))
    (famChild : Nat → Read h u (Fam h)) (roles : List (String × Nat)) (c : Lean.Name) :
    Read h u (Fam h) := do
  let some ⟨⟨hnat, hz, hs⟩⟩ := natSetting known 0 [] | failure
  let ⟨addN, kAdd, hadd⟩ ← addDep known famChild roles
  let some ⟨hc⟩ := constTyped known c (binTy natE) | failure
  let dOp := constDeriv c (binTy natE)
  let ⟨d_h0, h0⟩ ← readEquation child roles "zero"
      [natE]
      ((app2 c (.bvar 0) zeroE))
      ((litE 0))
      (natE)
  let ⟨d_hS, hS⟩ ← readEquation child roles "succ"
      [natE, natE]
      ((app2 c (.bvar 1) (succE (.bvar 0))))
      ((app2 addN (app2 c (.bvar 1) (.bvar 0)) (.bvar 1)))
      (natE)
  return .mul c { key := .mul c, deps := [kAdd], opTy := dOp, roles := [d_h0, d_hS] } ⟨mkNatMul_family hnat known.closed hz hs hadd hc h0 hS⟩

/-- `pow`: `mkNatPow_family`. -/
private def readPow (known : Known h)
    (child : (Δ : List Expr) → Nat → Read h u (Entry h u Δ))
    (famChild : Nat → Read h u (Fam h)) (roles : List (String × Nat)) (c : Lean.Name) :
    Read h u (Fam h) := do
  let some ⟨⟨hnat, hz, hs⟩⟩ := natSetting known 0 [] | failure
  let ⟨mulN, kMul, hmul⟩ ← mulDep known famChild roles
  let some ⟨hc⟩ := constTyped known c (binTy natE) | failure
  let dOp := constDeriv c (binTy natE)
  let ⟨d_h0, h0⟩ ← readEquation child roles "zero"
      [natE]
      ((app2 c (.bvar 0) zeroE))
      ((litE 1))
      (natE)
  let ⟨d_hS, hS⟩ ← readEquation child roles "succ"
      [natE, natE]
      ((app2 c (.bvar 1) (succE (.bvar 0))))
      ((app2 mulN (app2 c (.bvar 1) (.bvar 0)) (.bvar 1)))
      (natE)
  return .pow c { key := .pow c, deps := [kMul], opTy := dOp, roles := [d_h0, d_hS] } ⟨mkNatPow_family hnat known.closed hz hs hmul hc h0 hS⟩

/-- `shiftLeft`: `mkNatShl_family`. -/
private def readShl (known : Known h)
    (child : (Δ : List Expr) → Nat → Read h u (Entry h u Δ))
    (famChild : Nat → Read h u (Fam h)) (roles : List (String × Nat)) (c : Lean.Name) :
    Read h u (Fam h) := do
  let some ⟨⟨hnat, hz, hs⟩⟩ := natSetting known 0 [] | failure
  let ⟨mulN, kMul, hmul⟩ ← mulDep known famChild roles
  let some ⟨hc⟩ := constTyped known c (binTy natE) | failure
  let dOp := constDeriv c (binTy natE)
  let ⟨d_h0, h0⟩ ← readEquation child roles "zero"
      [natE]
      ((app2 c (.bvar 0) zeroE))
      ((.bvar 0))
      (natE)
  let ⟨d_hS, hS⟩ ← readEquation child roles "succ"
      [natE, natE]
      ((app2 c (.bvar 1) (succE (.bvar 0))))
      ((app2 c (app2 mulN (litE 2) (.bvar 1)) (.bvar 0)))
      (natE)
  return .shl c { key := .shl c, deps := [kMul], opTy := dOp, roles := [d_h0, d_hS] } ⟨mkNatShl_family hnat known.closed hz hs hmul hc h0 hS⟩

/-- The keys a family of this kind names: required, then optional. -/
private def familyKeys : String → Option (List String × List String)
  | "branch" => some (["R", "br", "true", "false"], [])
  | "cond" => some (["cond", "true", "false"], [])
  | "eagerId" => some (["eager", "eq"], [])
  | "eagerBeq" => some (["cond", "eager", "eq"], ["beq"])
  | "div" => some (["branch", "ltP", "leP", "decLtR", "decLeR", "ltSucc", "fuelStep", "go", "top", "step"], ["add", "sub", "ble"])
  | "modCore" => some (["branch", "ltP", "leP", "decLtR", "decLeR", "ltSucc", "fuelStep", "go", "top", "step"], ["sub", "ble"])
  | "modWrap" => some (["branch", "core", "leP", "decLeR", "zero", "succ"], ["ble"])
  | "gcd" => some (["mod", "branch", "eager", "ltP", "eqP", "decEqR", "ltSucc", "fuelStep", "go", "top", "step"], ["add", "beq"])
  | "log2" => some (["div", "cond", "go", "top", "base", "step"], ["ble"])
  | "bitwise" => some (["div", "mod", "cond", "branch", "eager", "ltP", "eqP", "decEqR", "ltSucc", "fuelStep", "go", "top", "step"], ["add", "beq"])
  | "land" | "lor" | "xor" => some (["bitwise", "g", "ff", "ft", "tf", "tt", "op"], [])
  | "shiftRight" => some (["div", "zero", "succ"], [])
  | "add" => some (["zero", "succ"], [])
  | "pred" => some (["zero", "succ"], [])
  | "sub" => some (["pred", "zero", "succ"], [])
  | "mul" => some (["zero", "succ"], ["add"])
  | "pow" => some (["zero", "succ"], ["mul"])
  | "shiftLeft" => some (["zero", "succ"], ["mul"])
  | "beq" | "ble" => some (["zz", "zs", "sz", "ss"], [])
  | _ => none

/-- `beq`: `mkNatCmp_family` at `Nat.beq`. -/
private def readBeq (known : Known h)
    (child : (Δ : List Expr) → Nat → Read h u (Entry h u Δ))
    (_famChild : Nat → Read h u (Fam h)) (roles : List (String × Nat)) (c : Lean.Name) :
    Read h u (Fam h) := do
  let some ⟨⟨hnat, hz, hs⟩⟩ := natSetting known 0 [] | failure
  let some ⟨hc⟩ := constTyped known c (binTy (.const `Bool [])) | failure
  let dOp := constDeriv c (binTy (.const `Bool []))
  let ⟨d_h00, h00⟩ ← readEquation child roles "zz"
      []
      ((app2 c zeroE zeroE))
      ((.const (if true then `Bool.true else `Bool.false) []))
      ((.const `Bool []))
  let ⟨d_h01, h01⟩ ← readEquation child roles "zs"
      [natE]
      ((app2 c zeroE (succE (.bvar 0))))
      ((.const (if false then `Bool.true else `Bool.false) []))
      ((.const `Bool []))
  let ⟨d_h10, h10⟩ ← readEquation child roles "sz"
      [natE]
      ((app2 c (succE (.bvar 0)) zeroE))
      ((.const (if false then `Bool.true else `Bool.false) []))
      ((.const `Bool []))
  let ⟨d_h11, h11⟩ ← readEquation child roles "ss"
      [natE, natE]
      ((app2 c (succE (.bvar 1)) (succE (.bvar 0))))
      ((app2 c (.bvar 1) (.bvar 0)))
      ((.const `Bool []))
  let fam := mkNatCmp_family (p := Nat.beq) (b₀₀ := true) (b₀₁ := false) (b₁₀ := false)
    rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) hnat known.closed hz hs hc h00 h01 h10 h11
  return .beq c { key := .beq c, opTy := dOp, roles := [d_h00, d_h01, d_h10, d_h11] } ⟨⟨fam.1, fam.2⟩⟩

/-- `ble`: `mkNatCmp_family` at `Nat.ble`. -/
private def readBle (known : Known h)
    (child : (Δ : List Expr) → Nat → Read h u (Entry h u Δ))
    (_famChild : Nat → Read h u (Fam h)) (roles : List (String × Nat)) (c : Lean.Name) :
    Read h u (Fam h) := do
  let some ⟨⟨hnat, hz, hs⟩⟩ := natSetting known 0 [] | failure
  let some ⟨hc⟩ := constTyped known c (binTy (.const `Bool [])) | failure
  let dOp := constDeriv c (binTy (.const `Bool []))
  let ⟨d_h00, h00⟩ ← readEquation child roles "zz"
      []
      ((app2 c zeroE zeroE))
      ((.const (if true then `Bool.true else `Bool.false) []))
      ((.const `Bool []))
  let ⟨d_h01, h01⟩ ← readEquation child roles "zs"
      [natE]
      ((app2 c zeroE (succE (.bvar 0))))
      ((.const (if true then `Bool.true else `Bool.false) []))
      ((.const `Bool []))
  let ⟨d_h10, h10⟩ ← readEquation child roles "sz"
      [natE]
      ((app2 c (succE (.bvar 0)) zeroE))
      ((.const (if false then `Bool.true else `Bool.false) []))
      ((.const `Bool []))
  let ⟨d_h11, h11⟩ ← readEquation child roles "ss"
      [natE, natE]
      ((app2 c (succE (.bvar 1)) (succE (.bvar 0))))
      ((app2 c (.bvar 1) (.bvar 0)))
      ((.const `Bool []))
  let fam := mkNatCmp_family (p := Nat.ble) (b₀₀ := true) (b₀₁ := true) (b₁₀ := false)
    rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) hnat known.closed hz hs hc h00 h01 h10 h11
  return .ble c { key := .ble c, opTy := dOp, roles := [d_h00, d_h01, d_h10, d_h11] } ⟨⟨fam.1, fam.2⟩⟩


/-- Every required key exactly once, optional keys at most once, and no other key. -/
private def keysExactly (roles : List (String × Nat)) (req opt : List String) : Bool :=
  req.all (fun k => (roles.filter (·.1 == k)).length == 1) &&
  opt.all (fun k => (roles.filter (·.1 == k)).length ≤ 1) &&
  roles.all (fun (k, _) => req.contains k || opt.contains k)

def readFamily (known : Known h) (child : (Δ : List Expr) → Nat → Read h u (Entry h u Δ))
    (famChild : Nat → Read h u (Fam h))
    (kind : String) (name : Option Lean.Name) (roles : List (String × Nat)) :
    Read h u (Fam h) := do
  let some (req, opt) := familyKeys kind | failure
  unless keysExactly roles req opt do failure
  match kind, name with
  | "branch", none => readBranch known child famChild roles
  | "cond", none => readCond known child famChild roles
  | "eagerId", none => readEagerId known child famChild roles
  | "eagerBeq", none => readEagerBeq known child famChild roles
  | "div", some c => readDiv known child famChild roles c
  | "modCore", some c => readModCore known child famChild roles c
  | "modWrap", some c => readModWrap known child famChild roles c
  | "gcd", some c => readGcd known child famChild roles c
  | "log2", some c => readLog2 known child famChild roles c
  | "bitwise", some c => readBitwise known child famChild roles c
  | "land", some c => readBitop known child famChild roles .land c
  | "lor", some c => readBitop known child famChild roles .lor c
  | "xor", some c => readBitop known child famChild roles .xor c
  | "shiftRight", some c => readShr known child famChild roles c
  | "add", some c => readAdd known child famChild roles c
  | "pred", some c => readPred known child famChild roles c
  | "sub", some c => readSub known child famChild roles c
  | "mul", some c => readMul known child famChild roles c
  | "pow", some c => readPow known child famChild roles c
  | "shiftLeft", some c => readShl known child famChild roles c
  | "beq", some c => readBeq known child famChild roles c
  | "ble", some c => readBle known child famChild roles c
  | _, _ => failure

private theorem land_bitwise (m n : Nat) : Nat.land m n = Nat.bitwise BitOp.land.fn m n :=
  Nat.eq_of_testBit_eq fun i => by
    rw [Nat.testBit_bitwise (f := BitOp.land.fn) rfl, Nat.land_eq, Nat.testBit_and]
    rfl

private theorem lor_bitwise (m n : Nat) : Nat.lor m n = Nat.bitwise BitOp.lor.fn m n :=
  Nat.eq_of_testBit_eq fun i => by
    rw [Nat.testBit_bitwise (f := BitOp.lor.fn) rfl, Nat.lor_eq, Nat.testBit_or]
    rfl

private theorem xor_bitwise (m n : Nat) : Nat.xor m n = Nat.bitwise BitOp.xor.fn m n :=
  Nat.eq_of_testBit_eq fun i => by
    rw [Nat.testBit_bitwise (f := BitOp.xor.fn) rfl, Nat.xor_eq, Nat.testBit_xor]
    rfl

/-- A well-founded operation on literals, licensed by the family node it names. The value
is computed here; the family gives its typed equality at every universe count and context. -/
def familyStep (h : History) (u : Nat) (Γ : List Expr) :
    String → List Nat → Fam h → Option (Entry h u Γ)
  | "div", [m, n], .div c _ ⟨ok⟩ =>
    some ⟨app2 c (litE m) (litE n), litE (m / n), natE, some (.natDivEq c m n),
      ok.2 u (Γ.map LocalDecl.cdecl) m n⟩
  | "mod", [m, n], .mod c _ ⟨ok⟩ =>
    some ⟨app2 c (litE m) (litE n), litE (m % n), natE, some (.natModEq c m n),
      ok.2 u (Γ.map LocalDecl.cdecl) m n⟩
  | "gcd", [m, n], .gcd c _ ⟨ok⟩ =>
    some ⟨app2 c (litE m) (litE n), litE (Nat.gcd m n), natE, some (.natGcdEq c m n),
      ok.2 u (Γ.map LocalDecl.cdecl) m n⟩
  | "log2", [m], .log2 c _ ⟨ok⟩ =>
    some ⟨.app (.const c []) (litE m), litE (Nat.log2 m), natE, some (.natLog2Eq c m),
      ok.2 u (Γ.map LocalDecl.cdecl) m⟩
  | "land", [m, n], .bitop .land c _ ⟨ok⟩ =>
    some ⟨app2 c (litE m) (litE n), litE (Nat.land m n), natE, some (.natLandEq c m n),
      land_bitwise m n ▸ ok u (Γ.map LocalDecl.cdecl) m n⟩
  | "lor", [m, n], .bitop .lor c _ ⟨ok⟩ =>
    some ⟨app2 c (litE m) (litE n), litE (Nat.lor m n), natE, some (.natLorEq c m n),
      lor_bitwise m n ▸ ok u (Γ.map LocalDecl.cdecl) m n⟩
  | "xor", [m, n], .bitop .xor c _ ⟨ok⟩ =>
    some ⟨app2 c (litE m) (litE n), litE (Nat.xor m n), natE, some (.natXorEq c m n),
      xor_bitwise m n ▸ ok u (Γ.map LocalDecl.cdecl) m n⟩
  | "shiftRight", [m, n], .shr c _ ⟨ok⟩ =>
    some ⟨app2 c (litE m) (litE n), litE (Nat.shiftRight m n), natE, some (.natShrEq c m n),
      ok.2 u (Γ.map LocalDecl.cdecl) m n⟩
  | "add", [m, n], .add c _ ⟨ok⟩ =>
    some ⟨app2 c (litE m) (litE n), litE (m + n), natE, some (.natAddEq c m n),
      ok.2 u (Γ.map LocalDecl.cdecl) m n⟩
  | "sub", [m, n], .sub c _ ⟨ok⟩ =>
    some ⟨app2 c (litE m) (litE n), litE (m - n), natE, some (.natSubEq c m n),
      ok.2 u (Γ.map LocalDecl.cdecl) m n⟩
  | "mul", [m, n], .mul c _ ⟨ok⟩ =>
    some ⟨app2 c (litE m) (litE n), litE (m * n), natE, some (.natMulEq c m n),
      ok.2 u (Γ.map LocalDecl.cdecl) m n⟩
  | "pow", [m, n], .pow c _ ⟨ok⟩ =>
    some ⟨app2 c (litE m) (litE n), litE (Nat.pow m n), natE, some (.natPowEq c m n),
      ok.2 u (Γ.map LocalDecl.cdecl) m n⟩
  | "shiftLeft", [m, n], .shl c _ ⟨ok⟩ =>
    some ⟨app2 c (litE m) (litE n), litE (Nat.shiftLeft m n), natE, some (.natShlEq c m n),
      ok.2 u (Γ.map LocalDecl.cdecl) m n⟩
  | "beq", [m, n], .beq c _ ⟨ok⟩ =>
    some ⟨app2 c (litE m) (litE n), .const (if Nat.beq m n then `Bool.true else `Bool.false) [],
      .const `Bool [], some (.natBeqEq c `Bool `Bool.true `Bool.false m n),
      ok.2 u (Γ.map LocalDecl.cdecl) m n⟩
  | "ble", [m, n], .ble c _ ⟨ok⟩ =>
    some ⟨app2 c (litE m) (litE n), .const (if Nat.ble m n then `Bool.true else `Bool.false) [],
      .const `Bool [], some (.natBleEq c `Bool `Bool.true `Bool.false m n),
      ok.2 u (Γ.map LocalDecl.cdecl) m n⟩
  | _, _, _ => none

end Mettapedia.Validation.Lean.ProjectionReplay
