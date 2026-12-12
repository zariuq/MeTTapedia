module

public import Mettapedia.Languages.Lean.KernelModule.Term

/-!
# Constants, environments and policies

The kernel's heads on constants' records, environments and admission policies: a record's fields,
its kind by number, its unsafety and partiality, and whether a safety allows it; a constant's
record in an environment, through the host's environment and the records added to it; the names
the logic refers to by keys (`Nat`, `Bool`, the operations on literals, the quotient, strings and
their characters), which the host supplies, and whether a name is the quotient's; the operations on
literals, found by name and evaluated; string literals as constructor terms; whether a policy
allows a safety or an axiom; and lists of records and of equations.

The heads that build terms from the names of keys take those names as arguments, the keys' names
first; their callers supply the host's names of the keys.
-/

@[expose] public section

set_option autoImplicit false

open Lean (Name DefinitionSafety)

namespace Mettapedia.Languages.Lean.KernelModule

open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Check
open Mettapedia.Languages.Lean.Spec.NatLitArith

namespace Consts

/-- Records compare by `ConstInfo.eqB`. -/
instance : DecidableEq ConstInfo := fun _ _ => decidable_of_iff _ ConstInfo.eqB_iff

/-- The kind of a constant's record, by number. -/
def tag : ConstInfo → ℕ
  | .axiomInfo .. => 0
  | .defnInfo .. => 1
  | .thmInfo .. => 2
  | .opaqueInfo .. => 3
  | .quotInfo .. => 4
  | .inductInfo .. => 5
  | .ctorInfo .. => 6
  | .recInfo .. => 7

/-- Whether a policy's list of axioms has a name: every name, without a list. -/
def listed : Option (List Name) → Name → Bool
  | none, _ => true
  | some wl, n => wl.any (nameEqB n)

/-- A constructor of `Bool` at `Bool`, from the names of `Bool`, `Bool.true` and `Bool.false`. -/
def boolRes : Option (List Name) → Bool → Option (Expr × Expr)
  | some (nB :: nT :: nF :: _), b => some (.const (if b then nT else nF) [], .const nB [])
  | _, _ => none

/-- Characters by their codes as the list `List.cons.{0} Char (Char.ofNat c) … List.nil.{0} Char`,
from the names of `Char`, `Char.ofNat`, `List.nil` and `List.cons`. -/
def charsWith (nC nCO nLN nLC : Name) (cs : List ℕ) : Expr :=
  cs.foldr (fun c acc =>
    .app (.app (.app (.const nLC [.zero]) (.const nC [])) (.app (.const nCO []) (.lit (.natVal c))))
      acc)
    (.app (.const nLN [.zero]) (.const nC []))

/-- A constant's record in an environment. -/
def envLookup (h : Host) : HeadSpec
  | [e, n], w =>
    ∀ E N, Read.env h e = some E → Read.name h n = some N →
      Read.opt (Read.ci h) w = some (E.lookup N)
  | _, _ => False

/-- A lookup in an extended environment, given whether the name is the added record's. -/
def envLookupExt (h : Host) : HeadSpec
  | [b, ci, e, n], w =>
    ∀ B C E N, Read.bool b = some B → Read.ci h ci = some C → Read.env h e = some E →
      Read.name h n = some N → B = decide (N = C.name) →
      Read.opt (Read.ci h) w = some ((E.extend C).lookup N)
  | _, _ => False

def envQuotInit (h : Host) : HeadSpec
  | [e], w => ∀ E, Read.env h e = some E → Read.bool w = some (E.quotInit)
  | _, _ => False

/-- An environment extended by records, in order. -/
def envExtendAll (h : Host) : HeadSpec
  | [e, cs], w =>
    ∀ E Cs, Read.env h e = some E → Read.cis h cs = some Cs →
      Read.env h w = some (Cs.foldl Env.extend E)
  | _, _ => False

def ciName (h : Host) : HeadSpec
  | [ci], w => ∀ C, Read.ci h ci = some C → Read.name h w = some (C.name)
  | _, _ => False

def ciUvars (h : Host) : HeadSpec
  | [ci], w => ∀ C, Read.ci h ci = some C → Read.nat w = some (C.uvars)
  | _, _ => False

def ciType (h : Host) : HeadSpec
  | [ci], w => ∀ C, Read.ci h ci = some C → Read.expr h w = some (C.type)
  | _, _ => False

def ciDeltaValue (h : Host) : HeadSpec
  | [ci], w => ∀ C, Read.ci h ci = some C → Read.opt (Read.expr h) w = some (C.deltaValue?)
  | _, _ => False

def ciIsUnsafe (h : Host) : HeadSpec
  | [ci], w => ∀ C, Read.ci h ci = some C → Read.bool w = some (C.isUnsafe)
  | _, _ => False

def ciIsPartial (h : Host) : HeadSpec
  | [ci], w => ∀ C, Read.ci h ci = some C → Read.bool w = some (C.isPartial)
  | _, _ => False

/-- Whether a safety allows a constant (`constAllowed`). -/
def ciAllowed (h : Host) : HeadSpec
  | [s, ci], w =>
    ∀ Sf C, Read.safety s = some Sf → Read.ci h ci = some C →
      Read.bool w = some (decide (constAllowed Sf C))
  | _, _ => False

/-- Whether a safety allows a constant, from the constant's unsafety and partiality. -/
def safetyAllowed : HeadSpec
  | [s, u, p], w =>
    ∀ Sf U P, Read.safety s = some Sf → Read.bool u = some U → Read.bool p = some P →
      Read.bool w = some (decide ((U = true → Sf = .unsafe) ∧ (P = true → Sf ≠ .safe)))
  | _, _ => False

def ciTag (h : Host) : HeadSpec
  | [ci], w => ∀ C, Read.ci h ci = some C → Read.nat w = some (tag C)
  | _, _ => False

def ciIs (h : Host) : HeadSpec
  | [n, ci], w =>
    ∀ N C, Read.nat n = some N → Read.ci h ci = some C → Read.bool w = some (decide (tag C = N))
  | _, _ => False

/-- Whether a record is `Nat`'s as the kernel declares it, from the names of `Nat`, `Nat.zero` and
`Nat.succ` given first. -/
def ciIsNat (h : Host) : HeadSpec
  | [ci, ns], w => ∀ C, Read.ci h ci = some C → ∀ nN nZ nS Ns,
      Read.names h ns = some (nN :: nZ :: nS :: Ns) →
      Read.bool w = some (decide (C = .inductInfo nN 0 (.sort (.succ .zero)) 0 0 0 [nN] [nZ, nS]
        true false false))
  | _, _ => False

def safetyOfUnsafe : HeadSpec
  | [u], w => ∀ U, Read.bool u = some U → Read.safety w = some (if U then .unsafe else .safe)
  | _, _ => False

def safetyNotSafe : HeadSpec
  | [s], w => ∀ Sf, Read.safety s = some Sf → Read.bool w = some (decide (Sf ≠ .safe))
  | _, _ => False

/-- Whether a name is the one the logic refers to by a key. -/
def nameIsKnown (h : Host) : HeadSpec
  | [key, n], w =>
    ∀ K N, Read.leanKey key = some K → Read.name h n = some N → Read.bool w = some (decide (N = K))
  | _, _ => False

/-- Whether a name is the quotient's. -/
def nameQuot (h : Host) : HeadSpec
  | [n], w => ∀ N, Read.name h n = some N → Read.bool w = some (quotNameB N)
  | _, _ => False

/-- The names of keys. -/
def leanNames (h : Host) : HeadSpec
  | [ks], w => ∀ Ks, Read.leanKeys ks = some Ks → Read.opt (Read.names h) w = some (some Ks)
  | _, _ => False

def leanNames1 (h : Host) : HeadSpec
  | [o, ks], w =>
    ∀ O Ks, Read.opt (Read.name h) o = some O → Read.leanKeys ks = some Ks →
      Read.opt (Read.names h) w = some (O.map (· :: Ks))
  | _, _ => False

def leanNames2 (h : Host) : HeadSpec
  | [n, o], w =>
    ∀ N O, Read.name h n = some N → Read.opt (Read.names h) o = some O →
      Read.opt (Read.names h) w = some (O.map (N :: ·))
  | _, _ => False

/-- An operation's name, as a key. -/
def opKey : HeadSpec
  | [o], w => ∀ O, Read.op o = some O → Read.leanKey w = some (O.name)
  | _, _ => False

/-- The operation of a name among operations. -/
def opsFind (h : Host) : HeadSpec
  | [os, c], w =>
    ∀ Os C, Read.ops os = some Os → Read.name h c = some C →
      Read.opt Read.op w = some (Os.find? fun op => nameEqB op.name C)
  | _, _ => False

def opsFind1 (h : Host) : HeadSpec
  | [b, o, os, c], w =>
    ∀ B O Os C, Read.bool b = some B → Read.op o = some O → Read.ops os = some Os →
      Read.name h c = some C → B = decide (C = O.name) →
      Read.opt Read.op w = some ((O :: Os).find? fun op => nameEqB op.name C)
  | _, _ => False

/-- The value of an operation on two literals, at its type. -/
def opResult (h : Host) : HeadSpec
  | [o, m, n], w =>
    ∀ O M N, Read.op o = some O → Read.num m = some M → Read.num n = some N →
      Read.opt (Read.pair (Read.expr h) (Read.expr h)) w = some (some (O.eval M N, .const O.ty []))
  | _, _ => False

def litNatResult (h : Host) : HeadSpec
  | [v], w =>
    ∀ V, Read.num v = some V →
      Read.opt (Read.pair (Read.expr h) (Read.expr h)) w = some (some (litE V, natE))
  | _, _ => False

def litNatResult1 (h : Host) : HeadSpec
  | [o, v], w =>
    ∀ O V, Read.opt (Read.name h) o = some O → Read.num v = some V →
      Read.opt (Read.pair (Read.expr h) (Read.expr h)) w =
        some (O.map fun n => (litE V, .const n []))
  | _, _ => False

def litBoolResult (h : Host) : HeadSpec
  | [b], w =>
    ∀ B, Read.bool b = some B →
      Read.opt (Read.pair (Read.expr h) (Read.expr h)) w = some (some (boolLit B, boolE))
  | _, _ => False

def litBoolResult1 (h : Host) : HeadSpec
  | [o, b], w =>
    ∀ O B, Read.opt (Read.names h) o = some O → Read.bool b = some B →
      Read.opt (Read.pair (Read.expr h) (Read.expr h)) w = some (boolRes O B)
  | _, _ => False

/-- A string literal as its constructor term, from the names of `String`, `String.ofList`, `Char`,
`Char.ofNat`, `List`, `List.nil` and `List.cons` given first. -/
def strCtor (h : Host) : HeadSpec
  | [ns, t], w => ∀ _nS nOL nC nCO _nL nLN nLC _Ns,
      Read.names h ns = some (_nS :: nOL :: nC :: nCO :: _nL :: nLN :: nLC :: _Ns) →
      ∀ T, Read.text h t = some T →
      Read.expr h w =
        some (.app (.const nOL []) (charsWith nC nCO nLN nLC (T.toList.map Char.toNat)))
  | _, _ => False

/-- Characters by their codes as a list term, from the names of `String`, `String.ofList`, `Char`,
`Char.ofNat`, `List`, `List.nil` and `List.cons` given first. -/
def strChars (h : Host) : HeadSpec
  | [ns, cs], w => ∀ _nS _nOL nC nCO _nL nLN nLC _Ns,
      Read.names h ns = some (_nS :: _nOL :: nC :: nCO :: _nL :: nLN :: nLC :: _Ns) →
      ∀ Cs, Read.nums cs = some Cs → Read.expr h w = some (charsWith nC nCO nLN nLC Cs)
  | _, _ => False

def polSafetyAllowed (h : Host) : HeadSpec
  | [p, s], w =>
    ∀ P Sf, Read.policy h p = some P → Read.safety s = some Sf →
      Read.bool w = some (safetyAllowedB P Sf)
  | _, _ => False

def polAxiomAllowed (h : Host) : HeadSpec
  | [p, n, u], w =>
    ∀ P N U, Read.policy h p = some P → Read.name h n = some N → Read.bool u = some U →
      Read.bool w = some (axiomAllowedB P N U)
  | _, _ => False

def polAxiomListed (h : Host) : HeadSpec
  | [o, n], w =>
    ∀ O N, Read.opt (Read.names h) o = some O → Read.name h n = some N →
      Read.bool w = some (listed O N)
  | _, _ => False

/-- Whether an axiom has its canonical statement, when the policy lists axioms. -/
def polCanonical (h : Host) : HeadSpec
  | [o, e, n, u, t], w =>
    ∀ O E N U T, Read.opt (Read.names h) o = some O → Read.env h e = some E →
      Read.name h n = some N → Read.nat u = some U → Read.expr h t = some T →
      Read.bool w = some (O.isNone || stdCanonicalB E N U T)
  | _, _ => False

def declFresh (h : Host) : HeadSpec
  | [e, n], w =>
    ∀ E N, Read.env h e = some E → Read.name h n = some N → Read.bool w = some ((E.lookup N).isNone)
  | _, _ => False

def cisAppend (h : Host) : HeadSpec
  | [a, b], w => ∀ A B, Read.cis h a = some A → Read.cis h b = some B → Read.cis h w = some (A ++ B)
  | _, _ => False

/-- Whether records are fresh in an environment and none is the quotient's. -/
def cisAllFresh (h : Host) : HeadSpec
  | [e, cs], w =>
    ∀ E Cs, Read.env h e = some E → Read.cis h cs = some Cs →
      Read.bool w = some (Cs.all fun c => !quotNameB c.name && (E.lookup c.name).isNone)
  | _, _ => False

def cisNames (h : Host) : HeadSpec
  | [cs], w => ∀ Cs, Read.cis h cs = some Cs → Read.names h w = some (Cs.map ConstInfo.name)
  | _, _ => False

/-- Equations, each with the unsafety given. -/
def eqnsWithUnsafe (h : Host) : HeadSpec
  | [x, l], w =>
    ∀ X L, Read.bool x = some X → Read.eqns h l = some L →
      Read.eqns h w = some (L.map fun d => { d with isUnsafe := X })
  | _, _ => False

def eqnsAppend (h : Host) : HeadSpec
  | [a, b], w =>
    ∀ A B, Read.eqns h a = some A → Read.eqns h b = some B → Read.eqns h w = some (A ++ B)
  | _, _ => False

theorem nameEqB_eq_decide (a b : Name) : nameEqB a b = decide (a = b) :=
  Bool.eq_iff_iff.mpr (by simp [nameEqB_iff])

theorem eqB_eq_decide (a b : Expr) : a.eqB b = decide (a = b) :=
  Bool.eq_iff_iff.mpr (by simp [Expr.eqB_iff])

/-- Equality of names, oriented by `simp` as it orders terms. -/
theorem name_eq_comm (a b : Name) : (a = b) = (b = a) := propext eq_comm

theorem listed_none (n : Name) : listed none n = true := rfl

theorem listed_names (h : Host) (L : List (List Bool)) (c : List Bool) :
    listed (some (L.map h.name)) (h.name c) = decide (c ∈ L) := by
  simp only [listed, List.any_map, Function.comp_def, Read.name_eqB]
  rw [Bool.eq_iff_iff, List.any_eq_true]
  simp [eq_comm]

theorem axiomAllowedB_eq (P : AxiomPolicy) (n : Name) (u : Bool) :
    axiomAllowedB P n u = (!quotNameB n && (!u || P.allowUnsafe) && listed P.allowedAxioms n) := by
  rcases P with ⟨_, _, _ | _⟩ <;> rfl

theorem beq_eq_decide (m n : ℕ) : Nat.beq m n = decide (m = n) := by
  rw [Bool.eq_iff_iff]; simp

theorem ble_eq_decide (m n : ℕ) : Nat.ble m n = decide (m ≤ n) := by
  rw [Bool.eq_iff_iff]; simp [Nat.ble_eq]

theorem shiftLeft_eq_shl (m n : ℕ) : Nat.shiftLeft m n = m <<< n := rfl

theorem isNatInductB_eq (C : ConstInfo) : C.isNatInductB = decide (C = natInductInfo) :=
  Bool.eq_iff_iff.mpr (by simp [ConstInfo.isNatInductB_iff])

theorem charListToConstructor_eq (cs : List Char) :
    charListToConstructor cs =
      charsWith charName charOfNatName listNilName listConsName (cs.map Char.toNat) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [charListToConstructor, List.foldr_cons, List.map_cons, charsWith] at ih ⊢
    rw [ih]

theorem strLitToConstructor_eq (s : String) :
    strLitToConstructor s = .app (.const stringOfListName [])
      (charsWith charName charOfNatName listNilName listConsName (s.toList.map Char.toNat)) := by
  rw [strLitToConstructor, charListToConstructor_eq]

/-- The heads of `Consts` have their specifications. -/
class Heads (S : KernelModule.Heads) (h : Host) : Prop where
  envLookup : S "env.lookup" = Consts.envLookup h
  envLookupExt : S "env.lookup.ext" = Consts.envLookupExt h
  envQuotInit : S "env.quotInit" = Consts.envQuotInit h
  envExtendAll : S "env.extendAll" = Consts.envExtendAll h
  ciName : S "ci.name" = Consts.ciName h
  ciUvars : S "ci.uvars" = Consts.ciUvars h
  ciType : S "ci.type" = Consts.ciType h
  ciDeltaValue : S "ci.deltaValue" = Consts.ciDeltaValue h
  ciIsUnsafe : S "ci.isUnsafe" = Consts.ciIsUnsafe h
  ciIsPartial : S "ci.isPartial" = Consts.ciIsPartial h
  ciAllowed : S "ci.allowed" = Consts.ciAllowed h
  safetyAllowed : S "safety.allowed" = Consts.safetyAllowed
  ciTag : S "ci.tag" = Consts.ciTag h
  ciIs : S "ci.is" = Consts.ciIs h
  ciIsNat : S "ci.isNat" = Consts.ciIsNat h
  safetyOfUnsafe : S "safety.ofUnsafe" = Consts.safetyOfUnsafe
  safetyNotSafe : S "safety.notSafe" = Consts.safetyNotSafe
  nameIsKnown : S "name.isKnown" = Consts.nameIsKnown h
  nameQuot : S "name.quot" = Consts.nameQuot h
  leanNames : S "lean.names" = Consts.leanNames h
  leanNames1 : S "lean.names.1" = Consts.leanNames1 h
  leanNames2 : S "lean.names.2" = Consts.leanNames2 h
  opKey : S "op.key" = Consts.opKey
  opsFind : S "ops.find" = Consts.opsFind h
  opsFind1 : S "ops.find.1" = Consts.opsFind1 h
  opResult : S "op.result" = Consts.opResult h
  litNatResult : S "lit.natResult" = Consts.litNatResult h
  litNatResult1 : S "lit.natResult.1" = Consts.litNatResult1 h
  litBoolResult : S "lit.boolResult" = Consts.litBoolResult h
  litBoolResult1 : S "lit.boolResult.1" = Consts.litBoolResult1 h
  strCtor : S "str.ctor" = Consts.strCtor h
  strChars : S "str.chars" = Consts.strChars h
  polSafetyAllowed : S "pol.safetyAllowed" = Consts.polSafetyAllowed h
  polAxiomAllowed : S "pol.axiomAllowed" = Consts.polAxiomAllowed h
  polAxiomListed : S "pol.axiomListed" = Consts.polAxiomListed h
  polCanonical : S "pol.canonical" = Consts.polCanonical h
  declFresh : S "decl.fresh" = Consts.declFresh h
  cisAppend : S "cis.append" = Consts.cisAppend h
  cisAllFresh : S "cis.allFresh" = Consts.cisAllFresh h
  cisNames : S "cis.names" = Consts.cisNames h
  eqnsWithUnsafe : S "eqns.withUnsafe" = Consts.eqnsWithUnsafe h
  eqnsAppend : S "eqns.append" = Consts.eqnsAppend h

end Consts

set_option hygiene false in
/-- Rewrite the heads of `Consts` to their specifications, and unfold those. -/
macro "consts_heads" : tactic => `(tactic| try simp only [
  Consts.Heads.envLookup (S := S) (h := h), Consts.Heads.envLookupExt (S := S) (h := h),
  Consts.Heads.envQuotInit (S := S) (h := h), Consts.Heads.envExtendAll (S := S) (h := h),
  Consts.Heads.ciName (S := S) (h := h), Consts.Heads.ciUvars (S := S) (h := h),
  Consts.Heads.ciType (S := S) (h := h), Consts.Heads.ciDeltaValue (S := S) (h := h),
  Consts.Heads.ciIsUnsafe (S := S) (h := h), Consts.Heads.ciIsPartial (S := S) (h := h),
  Consts.Heads.ciAllowed (S := S) (h := h), Consts.Heads.safetyAllowed (S := S) (h := h),
  Consts.Heads.ciTag (S := S) (h := h), Consts.Heads.ciIs (S := S) (h := h),
  Consts.Heads.ciIsNat (S := S) (h := h), Consts.Heads.safetyOfUnsafe (S := S) (h := h),
  Consts.Heads.safetyNotSafe (S := S) (h := h), Consts.Heads.nameIsKnown (S := S) (h := h),
  Consts.Heads.nameQuot (S := S) (h := h), Consts.Heads.leanNames (S := S) (h := h),
  Consts.Heads.leanNames1 (S := S) (h := h), Consts.Heads.leanNames2 (S := S) (h := h),
  Consts.Heads.opKey (S := S) (h := h), Consts.Heads.opsFind (S := S) (h := h),
  Consts.Heads.opsFind1 (S := S) (h := h), Consts.Heads.opResult (S := S) (h := h),
  Consts.Heads.litNatResult (S := S) (h := h), Consts.Heads.litNatResult1 (S := S) (h := h),
  Consts.Heads.litBoolResult (S := S) (h := h), Consts.Heads.litBoolResult1 (S := S) (h := h),
  Consts.Heads.strCtor (S := S) (h := h), Consts.Heads.strChars (S := S) (h := h),
  Consts.Heads.polSafetyAllowed (S := S) (h := h),
  Consts.Heads.polAxiomAllowed (S := S) (h := h), Consts.Heads.polAxiomListed (S := S) (h := h),
  Consts.Heads.polCanonical (S := S) (h := h), Consts.Heads.declFresh (S := S) (h := h),
  Consts.Heads.cisAppend (S := S) (h := h), Consts.Heads.cisAllFresh (S := S) (h := h),
  Consts.Heads.cisNames (S := S) (h := h), Consts.Heads.eqnsWithUnsafe (S := S) (h := h),
  Consts.Heads.eqnsAppend (S := S) (h := h), Consts.envLookup, Consts.envLookupExt,
  Consts.envQuotInit, Consts.envExtendAll, Consts.ciName, Consts.ciUvars, Consts.ciType,
  Consts.ciDeltaValue, Consts.ciIsUnsafe, Consts.ciIsPartial, Consts.ciAllowed,
  Consts.safetyAllowed, Consts.ciTag, Consts.ciIs, Consts.ciIsNat, Consts.safetyOfUnsafe,
  Consts.safetyNotSafe, Consts.nameIsKnown, Consts.nameQuot, Consts.leanNames, Consts.leanNames1,
  Consts.leanNames2, Consts.opKey, Consts.opsFind, Consts.opsFind1, Consts.opResult,
  Consts.litNatResult, Consts.litNatResult1, Consts.litBoolResult, Consts.litBoolResult1,
  Consts.strCtor, Consts.strChars, Consts.polSafetyAllowed, Consts.polAxiomAllowed,
  Consts.polAxiomListed, Consts.polCanonical, Consts.declFresh, Consts.cisAppend,
  Consts.cisAllFresh, Consts.cisNames, Consts.eqnsWithUnsafe, Consts.eqnsAppend] at hp ⊢)

namespace Rows

variable {S : KernelModule.Heads} {H : HostRels} {h : Host}

theorem «ENV-LOOKUP-HOST» [Consts.Heads S h] [HostRel.Rels H h] :
    ValSoundW S H (kernel_row% "ENV-LOOKUP-HOST") := by
  row_intro; consts_heads; host_rels
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «ENV-LOOKUP-EXT» [Prim.Heads S] [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "ENV-LOOKUP-EXT") := by
  row_intro; prim_heads; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «ENV-LOOKUP-EXT-T» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "ENV-LOOKUP-EXT-T") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «ENV-QUOTINIT-HOST» [Consts.Heads S h] [HostRel.Rels H h] :
    ValSoundW S H (kernel_row% "ENV-QUOTINIT-HOST") := by
  row_intro; consts_heads; host_rels
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «ENV-QUOTINIT-EXT» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "ENV-QUOTINIT-EXT") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «ENV-LOOKUP-EXT-F» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "ENV-LOOKUP-EXT-F") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-NAME-AXIOM» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-NAME-AXIOM") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-NAME-DEFN» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-NAME-DEFN") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-NAME-THM» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-NAME-THM") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-NAME-OPAQUE» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-NAME-OPAQUE") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-NAME-QUOT» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-NAME-QUOT") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-NAME-INDUCT» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-NAME-INDUCT") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-NAME-CTOR» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-NAME-CTOR") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-NAME-REC» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-NAME-REC") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-UVARS-AXIOM» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-UVARS-AXIOM") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-UVARS-DEFN» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-UVARS-DEFN") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-UVARS-THM» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-UVARS-THM") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-UVARS-OPAQUE» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-UVARS-OPAQUE") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-UVARS-QUOT» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-UVARS-QUOT") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-UVARS-INDUCT» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-UVARS-INDUCT") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-UVARS-CTOR» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-UVARS-CTOR") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-UVARS-REC» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-UVARS-REC") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-TYPE-AXIOM» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-TYPE-AXIOM") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-TYPE-DEFN» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-TYPE-DEFN") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-TYPE-THM» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-TYPE-THM") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-TYPE-OPAQUE» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-TYPE-OPAQUE") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-TYPE-QUOT» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-TYPE-QUOT") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-TYPE-INDUCT» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-TYPE-INDUCT") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-TYPE-CTOR» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-TYPE-CTOR") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-TYPE-REC» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-TYPE-REC") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-DELTA-AXIOM» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-DELTA-AXIOM") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-DELTA-DEFN» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-DELTA-DEFN") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-DELTA-THM» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-DELTA-THM") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-DELTA-OPAQUE» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-DELTA-OPAQUE") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-DELTA-QUOT» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-DELTA-QUOT") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-DELTA-INDUCT» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-DELTA-INDUCT") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-DELTA-CTOR» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-DELTA-CTOR") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-DELTA-REC» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-DELTA-REC") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-UNSAFE-AXIOM» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-UNSAFE-AXIOM") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-UNSAFE-DEFN-U» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-UNSAFE-DEFN-U") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-UNSAFE-DEFN-S» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-UNSAFE-DEFN-S") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-UNSAFE-DEFN-P» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-UNSAFE-DEFN-P") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-UNSAFE-THM» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-UNSAFE-THM") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-UNSAFE-OPAQUE» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-UNSAFE-OPAQUE") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-UNSAFE-QUOT» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-UNSAFE-QUOT") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-UNSAFE-INDUCT» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-UNSAFE-INDUCT") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-UNSAFE-CTOR» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-UNSAFE-CTOR") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-UNSAFE-REC» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-UNSAFE-REC") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-PARTIAL-AXIOM» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-PARTIAL-AXIOM") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-PARTIAL-DEFN-U» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-PARTIAL-DEFN-U") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-PARTIAL-DEFN-S» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-PARTIAL-DEFN-S") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-PARTIAL-DEFN-P» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-PARTIAL-DEFN-P") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-PARTIAL-THM» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-PARTIAL-THM") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-PARTIAL-OPAQUE» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-PARTIAL-OPAQUE") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-PARTIAL-QUOT» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-PARTIAL-QUOT") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-PARTIAL-INDUCT» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-PARTIAL-INDUCT") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-PARTIAL-CTOR» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-PARTIAL-CTOR") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-PARTIAL-REC» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-PARTIAL-REC") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-ALLOWED» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-ALLOWED") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «SF-ALLOWED-UNSAFE» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "SF-ALLOWED-UNSAFE") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «SF-ALLOWED-SAFE» [Prim.Heads S] [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "SF-ALLOWED-SAFE") := by
  row_intro; prim_heads; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «SF-ALLOWED-PARTIAL» [Prim.Heads S] [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "SF-ALLOWED-PARTIAL") := by
  row_intro; prim_heads; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «NAME-ISKNOWN» [Data.Heads S] [Consts.Heads S h] [HostRel.Rels H h] :
    ValSoundW S H (kernel_row% "NAME-ISKNOWN") := by
  row_intro; data_heads; consts_heads; host_rels
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «NAME-QUOT» [Prim.Heads S] [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "NAME-QUOT") := by
  row_intro; prim_heads; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-TAG-AXIOM» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-TAG-AXIOM") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-TAG-DEFN» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-TAG-DEFN") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-TAG-THM» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-TAG-THM") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-TAG-OPAQUE» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-TAG-OPAQUE") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-TAG-QUOT» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-TAG-QUOT") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-TAG-INDUCT» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-TAG-INDUCT") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-TAG-CTOR» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-TAG-CTOR") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-TAG-REC» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-TAG-REC") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-IS» [Prim.Heads S] [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-IS") := by
  row_intro; prim_heads; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «LEAN-NAMES-NIL» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "LEAN-NAMES-NIL") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «LEAN-NAMES-CONS» [Consts.Heads S h] [HostRel.Rels H h] :
    ValSoundW S H (kernel_row% "LEAN-NAMES-CONS") := by
  row_intro; consts_heads; host_rels
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «LEAN-NAMES-1-NONE» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "LEAN-NAMES-1-NONE") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «LEAN-NAMES-1-SOME» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "LEAN-NAMES-1-SOME") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «LEAN-NAMES-2-NONE» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "LEAN-NAMES-2-NONE") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «LEAN-NAMES-2-SOME» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "LEAN-NAMES-2-SOME") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-ISNAT-AXIOM» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-ISNAT-AXIOM") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-ISNAT-DEFN» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-ISNAT-DEFN") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-ISNAT-THM» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-ISNAT-THM") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-ISNAT-OPAQUE» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-ISNAT-OPAQUE") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-ISNAT-QUOT» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-ISNAT-QUOT") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-ISNAT-CTOR» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-ISNAT-CTOR") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-ISNAT-REC» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-ISNAT-REC") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CI-ISNAT-INDUCT» [Prim.Heads S] [Data.Heads S] [Term.Heads S h] [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CI-ISNAT-INDUCT") := by
  row_intro; prim_heads; data_heads; term_heads; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «STR-CTOR» [Consts.Heads S h] [HostRel.Rels H h] :
    ValSoundW S H (kernel_row% "STR-CTOR") := by
  row_intro; consts_heads; host_rels
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «STR-CHARS-NIL» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "STR-CHARS-NIL") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «STR-CHARS-CONS» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "STR-CHARS-CONS") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «OPS-FIND-NIL» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "OPS-FIND-NIL") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «OPS-FIND-CONS» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "OPS-FIND-CONS") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «OPS-FIND-1-T» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "OPS-FIND-1-T") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «OPS-FIND-1-F» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "OPS-FIND-1-F") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «OP-KEY-ADD» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "OP-KEY-ADD") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «OP-KEY-SUB» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "OP-KEY-SUB") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «OP-KEY-MUL» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "OP-KEY-MUL") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «OP-KEY-POW» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "OP-KEY-POW") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «OP-KEY-SHIFTLEFT» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "OP-KEY-SHIFTLEFT") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «OP-KEY-BEQ» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "OP-KEY-BEQ") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «OP-KEY-BLE» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "OP-KEY-BLE") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «OP-RESULT-ADD» [Data.Heads S] [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "OP-RESULT-ADD") := by
  row_intro; data_heads; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «OP-RESULT-SUB» [Data.Heads S] [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "OP-RESULT-SUB") := by
  row_intro; data_heads; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «OP-RESULT-MUL» [Data.Heads S] [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "OP-RESULT-MUL") := by
  row_intro; data_heads; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «OP-RESULT-POW» [Data.Heads S] [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "OP-RESULT-POW") := by
  row_intro; data_heads; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «OP-RESULT-SHIFTLEFT» [Data.Heads S] [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "OP-RESULT-SHIFTLEFT") := by
  row_intro; data_heads; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «OP-RESULT-BEQ» [Data.Heads S] [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "OP-RESULT-BEQ") := by
  row_intro; data_heads; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «OP-RESULT-BLE» [Data.Heads S] [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "OP-RESULT-BLE") := by
  row_intro; data_heads; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «LIT-NATRESULT» [Consts.Heads S h] [HostRel.Rels H h] :
    ValSoundW S H (kernel_row% "LIT-NATRESULT") := by
  row_intro; consts_heads; host_rels
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «LIT-NATRESULT-1-NONE» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "LIT-NATRESULT-1-NONE") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «LIT-NATRESULT-1-SOME» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "LIT-NATRESULT-1-SOME") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «LIT-BOOLRESULT» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "LIT-BOOLRESULT") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «LIT-BOOLRESULT-1-NONE» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "LIT-BOOLRESULT-1-NONE") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «LIT-BOOLRESULT-1-T» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "LIT-BOOLRESULT-1-T") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «LIT-BOOLRESULT-1-F» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "LIT-BOOLRESULT-1-F") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «SF-OFUNSAFE-T» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "SF-OFUNSAFE-T") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «SF-OFUNSAFE-F» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "SF-OFUNSAFE-F") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «POL-SAFETY-UNSAFE» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "POL-SAFETY-UNSAFE") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «POL-SAFETY-PARTIAL» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "POL-SAFETY-PARTIAL") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «POL-SAFETY-SAFE» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "POL-SAFETY-SAFE") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «POL-AXIOM» [Prim.Heads S] [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "POL-AXIOM") := by
  row_intro; prim_heads; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «POL-AXIOM-LISTED-NONE» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "POL-AXIOM-LISTED-NONE") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «POL-AXIOM-LISTED-SOME» [Prim.Heads S] [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "POL-AXIOM-LISTED-SOME") := by
  row_intro; prim_heads; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «POL-CANONICAL-NONE» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "POL-CANONICAL-NONE") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «DECL-FRESH» [Term.Heads S h] [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "DECL-FRESH") := by
  row_intro; term_heads; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «SAFETY-NOTSAFE-SAFE» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "SAFETY-NOTSAFE-SAFE") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «SAFETY-NOTSAFE-UNSAFE» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "SAFETY-NOTSAFE-UNSAFE") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «SAFETY-NOTSAFE-PARTIAL» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "SAFETY-NOTSAFE-PARTIAL") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «EQNS-WITHUNSAFE-NIL» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "EQNS-WITHUNSAFE-NIL") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «EQNS-WITHUNSAFE-CONS» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "EQNS-WITHUNSAFE-CONS") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CIS-APPEND-NIL» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CIS-APPEND-NIL") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CIS-APPEND-CONS» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CIS-APPEND-CONS") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CIS-ALLFRESH-NIL» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CIS-ALLFRESH-NIL") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CIS-ALLFRESH-CONS» [Prim.Heads S] [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CIS-ALLFRESH-CONS") := by
  row_intro; prim_heads; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CIS-NAMES-NIL» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CIS-NAMES-NIL") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «CIS-NAMES-CONS» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "CIS-NAMES-CONS") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «ENV-EXTENDALL-NIL» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "ENV-EXTENDALL-NIL") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «ENV-EXTENDALL-CONS» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "ENV-EXTENDALL-CONS") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «EQNS-APPEND-NIL» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "EQNS-APPEND-NIL") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

theorem «EQNS-APPEND-CONS» [Consts.Heads S h] :
    ValSoundW S H (kernel_row% "EQNS-APPEND-CONS") := by
  row_intro; consts_heads
  kclose [Consts.tag, Consts.boolRes, Consts.charsWith, Consts.listed_none, Consts.listed_names,
    Consts.axiomAllowedB_eq, Consts.nameEqB_eq_decide, Consts.eqB_eq_decide, Consts.name_eq_comm,
    Consts.beq_eq_decide, Consts.ble_eq_decide, Consts.shiftLeft_eq_shl, Nat.pow_eq, Env.extend,
    ConstInfo.name, ConstInfo.uvars, ConstInfo.type, ConstInfo.deltaValue?, ConstInfo.isUnsafe,
    ConstInfo.isPartial, constAllowed, quotNameB, safetyAllowedB, NatOp.eval, NatOp.ty,
    NatOp.name, litE, boolLit, natE, boolE, List.find?_cons, List.map_eq_cons_iff,
    List.foldl_cons, List.all_cons, Read.opt_name, Bool.and_assoc]

end Rows

end Mettapedia.Languages.Lean.KernelModule
