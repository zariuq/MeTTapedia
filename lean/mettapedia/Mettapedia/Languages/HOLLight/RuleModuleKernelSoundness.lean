module

public import Mettapedia.Languages.HOLLight.RuleModuleKernelSyntax
public import Mettapedia.Languages.HOLLight.UniversalDefinitionModels

/-!
# Soundness and Consistency of `HOLLightKernel.module`

This file formalizes the theory state, the ten primitive inference rules, the axiom policy and
standard-theory certification, and the HOLR v1 replay engine of `HOLLightKernel.module` (lines
1060–1835), and proves:

1. **General Replay Soundness (`holModule_check_derives_rule`)**: For every `host : Policy` and
   every decoded HOLR stream accepted by `CheckRel host decoded (.accepted nr emitted)`, there is
   an explicit axiom policy `P : AxiomPolicy` (strictly containing only `NEW_DEFINITION`,
   `NEW_TYPEDEF`, and — when permitted by `host` — `NEW_AXIOM` sequents; under `host = .sealed`,
   zero `NEW_AXIOM`s via `AdmittedSource.sealed_is_def_only`) such that every emitted theorem
   derives in `Mettapedia.Languages.HOLLight.Rule P` and hence in `OpenTheory.PolicyPrimitiveRule P`
   via `HOLLight.derives_shared`.
2. **Unrestricted Sealed Soundness & Model Consistency (`holModule_sealed_sound_and_consistent`)**:
   For **every** accepted sealed HOLR v1 stream — with **no** phase restriction on interleaving
   `NEW_TYPE`/`NEW_CONSTANT` with `NEW_DEFINITION`/`NEW_TYPEDEF` (`ExtendedHistory`, extending
   `DefinitionModelFamily.Family` via the `UndefinedDefault` invariant) — every emitted theorem is
   syntactically provable in `UniversalDefinitionHistory.schemaBackground schemas`, every
   constructed `ExtendedHistory.model` is a full-domain Henkin model validating both the universal
   definition background and every hypothesis-free emitted theorem, and `.bot` is not provable.
3. **Plain Non-Emission of Falsity (`holModule_sealed_never_emits_false`)**: No accepted sealed
   HOLR v1 stream ever emits a hypothesis-free theorem equal to or α-equivalent to pure core
   HOL Light falsity `holFalse` (`(\p:bool. p) = (\x:bool. (\p:bool. p) = (\p:bool. p))`) or the
   unreduced `bool.ml` `F_DEF` encoding `holFalseRedex`.
4. **Non-Emission of Defined Falsity (`holModule_sealed_never_emits_defined_false`)**: If an
   accepted sealed HOLR v1 stream emits `|- f = holFalse` or `|- f = holFalseRedex`, it cannot
   also emit `|- f` (or any α-equivalent theorem) with empty hypotheses.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.HOLLight.RuleModuleKernelSoundness

open Mettapedia.Logic
open Mettapedia.Languages.OpenTheory
open Mettapedia.Languages.OpenTheory.SignatureFormation
open Mettapedia.Languages.HOLLight
open Mettapedia.Languages.HOLLight.SourceSubstitution
open Mettapedia.Languages.HOLLight.DefinitionAdapters
open Mettapedia.Languages.HOLLight.RuleModulePrimitives
open Mettapedia.Languages.HOLLight.RuleModuleComparisonLaws
open Mettapedia.Languages.HOLLight.RuleModuleInterning
open Mettapedia.Languages.HOLLight.RuleModuleAlphaOrder
open Mettapedia.Languages.HOLLight.RuleModuleKernelSyntax

/-! ## Section 1: Exact Model of `HOLLightKernel.module` (Lines 1060–1835) -/

/-- Remaining byte-string literals from `HOLLightKernel.module` lines 658–677. -/
def nmT : Str := .ncons (.byte .x5 .x4) .nnil
def nmAnd : Str := .ncons (.byte .x2 .xf) (.ncons (.byte .x5 .xc) .nnil)
def nmImp : Str := .ncons (.byte .x3 .xd) (.ncons (.byte .x3 .xd) (.ncons (.byte .x3 .xe) .nnil))
def nmAll : Str := .ncons (.byte .x2 .x1) .nnil
def nmEx : Str := .ncons (.byte .x3 .xf) .nnil
def nmF : Str := .ncons (.byte .x4 .x6) .nnil
def nmNeg : Str := .ncons (.byte .x7 .xe) .nnil
def nmOneOne : Str :=
  .ncons (.byte .x4 .xf) (.ncons (.byte .x4 .xe) (.ncons (.byte .x4 .x5)
  (.ncons (.byte .x5 .xf) (.ncons (.byte .x4 .xf) (.ncons (.byte .x4 .xe)
  (.ncons (.byte .x4 .x5) .nnil))))))
def nmOnto : Str :=
  .ncons (.byte .x4 .xf) (.ncons (.byte .x4 .xe) (.ncons (.byte .x5 .x4) (.ncons (.byte .x4 .xf) .nnil)))
def nmP : Str := .ncons (.byte .x7 .x0) .nnil
def nmQ : Str := .ncons (.byte .x7 .x1) .nnil
def nmFSmall : Str := .ncons (.byte .x6 .x6) .nnil
def nmBigP : Str := .ncons (.byte .x5 .x0) .nnil
def nmX : Str := .ncons (.byte .x7 .x8) .nnil
def nmTSmall : Str := .ncons (.byte .x7 .x4) .nnil
def nmX1 : Str := .ncons (.byte .x7 .x8) (.ncons (.byte .x3 .x1) .nnil)
def nmX2 : Str := .ncons (.byte .x7 .x8) (.ncons (.byte .x3 .x2) .nnil)
def nmY : Str := .ncons (.byte .x7 .x9) .nnil
def nmG2064 : Str :=
  .ncons (.byte .x5 .xf) (.ncons (.byte .x3 .x2) (.ncons (.byte .x3 .x0)
  (.ncons (.byte .x3 .x6) (.ncons (.byte .x3 .x4) .nnil))))
def nmG2069 : Str :=
  .ncons (.byte .x5 .xf) (.ncons (.byte .x3 .x2) (.ncons (.byte .x3 .x0)
  (.ncons (.byte .x3 .x6) (.ncons (.byte .x3 .x9) .nnil))))

/-- Flag combinators matching `HOLLightKernel.module` lines 1293–1296. -/
def flOr : Flag → Flag → Flag
  | .yes, _ => .yes
  | .no, b => b

def flAnd : Flag → Flag → Flag
  | .yes, b => b
  | .no, _ => .no

def ordIsEq : Ord → Flag
  | .eq => .yes
  | .lt => .no
  | .gt => .no

/-- Failure reasons matching `HOLLightKernel.module` lines 315–358. -/
inductive Reason where
  | mkTypeUndeclared | mkTypeArity | mkConstUndeclared | constNotInstance
  | mkAbsNotVar | mkCombTypes | vsubstBad | trans | mkCombNotEqs | mkCombRuleTypes
  | abs | beta | assume | eqMp | typeExists | constExists | axiomNotBool
  | defShape | defAlreadyConst | defNotClosed | defTyvars
  | tydefConsts | tydefHyps | tydefNotComb | tydefNotClosed | tydefTypeExists
  | axiomPolicy | futureRef | droppedRef | expect | badValue
  | badMagic | badVersion | badHeader | truncated | badInteger | badOpcode
  | trailingBytes | checksumMismatch | countMismatch | limitExceeded
  | missingEnd | decoderOutOfMemory | decoderOther
deriving DecidableEq, Repr

inductive Status where
  | refused
  | policy
deriving DecidableEq, Repr

inductive Policy where
  | openPol
  | standard
  | sealed
deriving DecidableEq, Repr

inductive Mode where
  | strict
  | probe
deriving DecidableEq, Repr

inductive Strs where
  | nil
  | cons (x : Str) (xs : Strs)
deriving DecidableEq, Repr

def ssMem (x : Str) : Strs → Flag
  | .nil => .no
  | .cons y ys =>
    match strEq x y with
    | .yes => .yes
    | .no => ssMem x ys

/-- Lists of declared type constants, term constants, theorems, and theories. -/
inductive TyCons where
  | nil
  | cons (n : Str) (k : BNat) (xs : TyCons)
deriving DecidableEq, Repr

inductive Cons where
  | nil
  | cons (n : Str) (ty : HTy) (xs : Cons)
deriving DecidableEq, Repr

structure HThm where
  asl : Tms
  concl : HTerm
deriving DecidableEq, Repr

inductive Thms where
  | nil
  | cons (x : HThm) (xs : Thms)
deriving DecidableEq, Repr

def thmsToList : Thms → List HThm
  | .nil => []
  | .cons x xs => x :: thmsToList xs

def thmsRev : Thms → Thms → Thms
  | .nil, acc => acc
  | .cons x xs, acc => thmsRev xs (.cons x acc)

theorem thmsToList_thmsRev (a acc : Thms) :
    thmsToList (thmsRev a acc) = (thmsToList a).reverse ++ thmsToList acc := by
  induction a generalizing acc with
  | nil => simp [thmsRev, thmsToList]
  | cons x xs ih => simp [thmsRev, thmsToList, ih]

structure Thy where
  tcs : TyCons
  ccs : Cons
  axioms : Thms
  defs : Thms
deriving DecidableEq, Repr

inductive YR where
  | ok (ty : HTy)
  | fail (r : Reason)
deriving DecidableEq, Repr

inductive TR where
  | ok (tm : HTerm)
  | fail (r : Reason)
deriving DecidableEq, Repr

inductive KR where
  | ok (th : HThm)
  | fail (r : Reason)
deriving DecidableEq, Repr

inductive ThyR where
  | ok (thy : Thy)
  | fail (r : Reason)
deriving DecidableEq, Repr

inductive ThyThmR where
  | ok (thy : Thy) (th : HThm)
  | fail (r : Reason)
deriving DecidableEq, Repr

inductive TydefR where
  | ok (thy : Thy) (th1 th2 : HThm)
  | fail (r : Reason)
  | failPartial (thy : Thy) (r : Reason)
deriving DecidableEq, Repr

/-- `hl:initial-theory`, `hl:get-type-arity`, `hl:get-const-type`, `hl:can-get-const`. -/
def initialTheory : Thy :=
  ⟨.cons nmBool .nz (.cons nmFun (.nb0 (.nb1 .nz)) .nil),
   .cons nmEq (mkFunTy aty (mkFunTy aty boolTy)) .nil,
   .nil, .nil⟩

def getTypeArity : TyCons → Str → Option BNat
  | .nil, _ => none
  | .cons m k xs, n =>
    match strEq m n with
    | .yes => some k
    | .no => getTypeArity xs n

def getConstType : Cons → Str → Option HTy
  | .nil, _ => none
  | .cons m ty xs, n =>
    match strEq m n with
    | .yes => some ty
    | .no => getConstType xs n

def canGetConst (xs : Cons) (n : Str) : Flag :=
  match getConstType xs n with
  | some _ => .yes
  | none => .no

/-- `hl:mk-type`, `hl:mk-const-at`, `hl:mk-comb`, `hl:mk-abs` (lines 1060–1110). -/
def mkType (thy : Thy) (n : Str) (args : Tys) : YR :=
  match getTypeArity thy.tcs n with
  | none => .fail .mkTypeUndeclared
  | some k =>
    match cmpNat k (tyLength args) with
    | .eq => .ok (.Tyapp n args)
    | .lt | .gt => .fail .mkTypeArity

def mkConstAt (thy : Thy) (n : Str) (ty : HTy) : TR :=
  match getConstType thy.ccs n with
  | none => .fail .mkConstUndeclared
  | some g =>
    match tyMatch g ty .nil with
    | .ok _ => .ok (.Const n ty)
    | .fail => .fail .constNotInstance

def mkComb? (f a : HTerm) : Option TR :=
  match typeOf? f with
  | none => none
  | some ft =>
    match destFunTy ft with
    | .notFun => some (.fail .mkCombTypes)
    | .funParts d _ =>
      match typeOf? a with
      | none => none
      | some aty' =>
        match tyEq d aty' with
        | .yes => some (.ok (.Comb f a))
        | .no => some (.fail .mkCombTypes)

def mkAbs : HTerm → HTerm → TR
  | .Var n ty, b => .ok (.Abs (.Var n ty) b)
  | _, _ => .fail .mkAbsNotVar

/-- `hl:new-type`, `hl:new-constant`, `hl:new-axiom`, `hl:new-basic-definition`,
`hl:new-basic-type-definition` (lines 1215–1292). -/
def newType (thy : Thy) (n : Str) (k : BNat) : ThyR :=
  match getTypeArity thy.tcs n with
  | some _ => .fail .typeExists
  | none => .ok ⟨.cons n k thy.tcs, thy.ccs, thy.axioms, thy.defs⟩

def newConstant (thy : Thy) (n : Str) (ty : HTy) : ThyR :=
  match getConstType thy.ccs n with
  | some _ => .fail .constExists
  | none => .ok ⟨thy.tcs, .cons n ty thy.ccs, thy.axioms, thy.defs⟩

def newAxiom? (thy : Thy) (tm : HTerm) : Option ThyThmR :=
  match typeOf? tm with
  | none => none
  | some ty =>
    match tyEq ty boolTy with
    | .no => some (.fail .axiomNotBool)
    | .yes =>
      let th : HThm := ⟨.tmnil, tm⟩
      some (.ok ⟨thy.tcs, thy.ccs, .cons th thy.axioms, thy.defs⟩ th)

def newBasicDefinition? (thy : Thy) (tm : HTerm) : Option ThyThmR :=
  match splitEq tm with
  | .noEqn => some (.fail .defShape)
  | .eqn _ (.Const _ _) _ => some (.fail .defAlreadyConst)
  | .eqn _ (.Comb _ _) _ => some (.fail .defShape)
  | .eqn _ (.Abs _ _) _ => some (.fail .defShape)
  | .eqn _ (.Var n ty) r =>
    match freesin .tmnil r with
    | .no => some (.fail .defNotClosed)
    | .yes =>
      match tySubset (typeVarsInTerm r) (tyvars ty) with
      | .no => some (.fail .defTyvars)
      | .yes =>
        match newConstant thy n ty with
        | .fail rs => some (.fail rs)
        | .ok thy1 =>
          match safeMkEq? (.Const n ty) r with
          | none => none
          | some e =>
            let th : HThm := ⟨.tmnil, e⟩
            some (.ok ⟨thy1.tcs, thy1.ccs, thy1.axioms, .cons th thy1.defs⟩ th)

def newBasicTypeDefinition? (thy : Thy) (tn an rn : Str) (th : HThm) : Option TydefR :=
  match flOr (canGetConst thy.ccs an) (canGetConst thy.ccs rn) with
  | .yes => some (.fail .tydefConsts)
  | .no =>
    match th.asl with
    | .tmcons _ _ => some (.fail .tydefHyps)
    | .tmnil =>
      match th.concl with
      | .Comb p x =>
        match freesin .tmnil p with
        | .no => some (.fail .tydefNotClosed)
        | .yes =>
          let stvs := tySort (typeVarsInTerm p)
          let k := tyLength stvs
          match newType thy tn k with
          | .fail _ => some (.fail .tydefTypeExists)
          | .ok thy1 =>
            match typeOf? x with
            | none => none
            | some rty =>
              let aty' : HTy := .Tyapp tn stvs
              let absty := mkFunTy rty aty'
              match newConstant thy1 an absty with
              | .fail rs => some (.failPartial thy1 rs)
              | .ok thy2 =>
                let repty := mkFunTy aty' rty
                match newConstant thy2 rn repty with
                | .fail rs => some (.failPartial thy2 rs)
                | .ok thy3 =>
                  let absTm : HTerm := .Const an absty
                  let repTm : HTerm := .Const rn repty
                  let va : HTerm := .Var nmSmallA aty'
                  let vr : HTerm := .Var nmSmallR rty
                  match safeMkEq? (.Comb absTm (.Comb repTm va)) va,
                        safeMkEq? (.Comb repTm (.Comb absTm vr)) vr with
                  | some e1, some inner =>
                    match safeMkEq? (.Comb p vr) inner with
                    | some e2 => some (.ok thy3 ⟨.tmnil, e1⟩ ⟨.tmnil, e2⟩)
                    | none => none
                  | _, _ => none
      | _ => some (.fail .tydefNotComb)

/-- The ten primitive inference rules of `HOLLightKernel.module` lines 1112–1192. -/
inductive ReflRule : HTerm → HThm → Prop where
  | mk {tm e : HTerm} : safeMkEq? tm tm = some e → ReflRule tm ⟨.tmnil, e⟩

inductive TransRule : HThm → HThm → KR → Prop where
  | noEq1 {a1 a2 : Tms} {c1 c2 : HTerm} :
      splitEq c1 = .noEqn → TransRule ⟨a1, c1⟩ ⟨a2, c2⟩ (.fail .trans)
  | noEq2 {a1 a2 : Tms} {c1 c2 op l m : HTerm} :
      splitEq c1 = .eqn op l m → splitEq c2 = .noEqn →
      TransRule ⟨a1, c1⟩ ⟨a2, c2⟩ (.fail .trans)
  | eqOk {a1 a2 hs : Tms} {c1 c2 op1 l m1 op2 m2 r : HTerm} :
      splitEq c1 = .eqn op1 l m1 → splitEq c2 = .eqn op2 m2 r →
      namedOrder [] m1 m2 = some .eq → TermUnion a1 a2 hs →
      TransRule ⟨a1, c1⟩ ⟨a2, c2⟩ (.ok ⟨hs, .Comb (.Comb op1 l) r⟩)
  | eqNe {a1 a2 : Tms} {c1 c2 op1 l m1 op2 m2 r : HTerm} {o : Ord} :
      splitEq c1 = .eqn op1 l m1 → splitEq c2 = .eqn op2 m2 r →
      namedOrder [] m1 m2 = some o → o ≠ .eq →
      TransRule ⟨a1, c1⟩ ⟨a2, c2⟩ (.fail .trans)

inductive MkCombRule : HThm → HThm → KR → Prop where
  | noEq1 {a1 a2 : Tms} {c1 c2 : HTerm} :
      splitEq c1 = .noEqn → MkCombRule ⟨a1, c1⟩ ⟨a2, c2⟩ (.fail .mkCombNotEqs)
  | noEq2 {a1 a2 : Tms} {c1 c2 op l m : HTerm} :
      splitEq c1 = .eqn op l m → splitEq c2 = .noEqn →
      MkCombRule ⟨a1, c1⟩ ⟨a2, c2⟩ (.fail .mkCombNotEqs)
  | notFun {a1 a2 : Tms} {c1 c2 op1 l1 r1 op2 l2 r2 : HTerm} {t1 : HTy} :
      splitEq c1 = .eqn op1 l1 r1 → splitEq c2 = .eqn op2 l2 r2 →
      typeOf? r1 = some t1 → destFunTy t1 = .notFun →
      MkCombRule ⟨a1, c1⟩ ⟨a2, c2⟩ (.fail .mkCombRuleTypes)
  | tyMismatch {a1 a2 : Tms} {c1 c2 op1 l1 r1 op2 l2 r2 : HTerm} {t1 ty rr t2 : HTy} :
      splitEq c1 = .eqn op1 l1 r1 → splitEq c2 = .eqn op2 l2 r2 →
      typeOf? r1 = some t1 → destFunTy t1 = .funParts ty rr →
      typeOf? r2 = some t2 → tyEq ty t2 = .no →
      MkCombRule ⟨a1, c1⟩ ⟨a2, c2⟩ (.fail .mkCombRuleTypes)
  | ok {a1 a2 hs : Tms} {c1 c2 op1 l1 r1 op2 l2 r2 e : HTerm} {t1 ty rr t2 : HTy} :
      splitEq c1 = .eqn op1 l1 r1 → splitEq c2 = .eqn op2 l2 r2 →
      typeOf? r1 = some t1 → destFunTy t1 = .funParts ty rr →
      typeOf? r2 = some t2 → tyEq ty t2 = .yes →
      TermUnion a1 a2 hs → safeMkEq? (.Comb l1 l2) (.Comb r1 r2) = some e →
      MkCombRule ⟨a1, c1⟩ ⟨a2, c2⟩ (.ok ⟨hs, e⟩)

inductive AbsRule : HTerm → HThm → KR → Prop where
  | notVar {v : HTerm} {th : HThm} :
      (∀ n ty, v ≠ .Var n ty) → AbsRule v th (.fail .abs)
  | noEq {n : Str} {ty : HTy} {asl : Tms} {c : HTerm} :
      splitEq c = .noEqn → AbsRule (.Var n ty) ⟨asl, c⟩ (.fail .abs)
  | freeInHyp {n : Str} {ty : HTy} {asl : Tms} {c op l r : HTerm} :
      splitEq c = .eqn op l r → existsVfreeIn (.Var n ty) asl = .yes →
      AbsRule (.Var n ty) ⟨asl, c⟩ (.fail .abs)
  | ok {n : Str} {ty : HTy} {asl : Tms} {c op l r e : HTerm} :
      splitEq c = .eqn op l r → existsVfreeIn (.Var n ty) asl = .no →
      safeMkEq? (.Abs (.Var n ty) l) (.Abs (.Var n ty) r) = some e →
      AbsRule (.Var n ty) ⟨asl, c⟩ (.ok ⟨asl, e⟩)

inductive BetaRule : HTerm → KR → Prop where
  | ok {v bod arg e : HTerm} :
      tmEq arg v = .yes → safeMkEq? (.Comb (.Abs v bod) arg) bod = some e →
      BetaRule (.Comb (.Abs v bod) arg) (.ok ⟨.tmnil, e⟩)
  | neArg {v bod arg : HTerm} :
      tmEq arg v = .no → BetaRule (.Comb (.Abs v bod) arg) (.fail .beta)
  | notRedex {tm : HTerm} :
      (∀ v bod arg, tm ≠ .Comb (.Abs v bod) arg) → BetaRule tm (.fail .beta)

inductive AssumeRule : HTerm → KR → Prop where
  | ok {tm : HTerm} {ty : HTy} :
      typeOf? tm = some ty → tyEq ty boolTy = .yes →
      AssumeRule tm (.ok ⟨.tmcons tm .tmnil, tm⟩)
  | notBool {tm : HTerm} {ty : HTy} :
      typeOf? tm = some ty → tyEq ty boolTy = .no →
      AssumeRule tm (.fail .assume)

inductive EqMpRule : HThm → HThm → KR → Prop where
  | noEq {a1 a2 : Tms} {eq c : HTerm} :
      splitEq eq = .noEqn → EqMpRule ⟨a1, eq⟩ ⟨a2, c⟩ (.fail .eqMp)
  | ok {a1 a2 hs : Tms} {eq op l r c : HTerm} :
      splitEq eq = .eqn op l r → namedOrder [] l c = some .eq →
      TermUnion a1 a2 hs → EqMpRule ⟨a1, eq⟩ ⟨a2, c⟩ (.ok ⟨hs, r⟩)
  | mismatch {a1 a2 : Tms} {eq op l r c : HTerm} {o : Ord} :
      splitEq eq = .eqn op l r → namedOrder [] l c = some o → o ≠ .eq →
      EqMpRule ⟨a1, eq⟩ ⟨a2, c⟩ (.fail .eqMp)

inductive DeductAntisymRule : HThm → HThm → HThm → Prop where
  | mk {a1 a2 b1 b2 hs : Tms} {c1 c2 e : HTerm} :
      TermRemove c2 a1 b1 → TermRemove c1 a2 b2 → TermUnion b1 b2 hs →
      safeMkEq? c1 c2 = some e →
      DeductAntisymRule ⟨a1, c1⟩ ⟨a2, c2⟩ ⟨hs, e⟩

inductive InstTypeRule : TyPairs → HThm → HThm → Prop where
  | mk {theta : TyPairs} {asl hs : Tms} {c c1 : HTerm} :
      TermImageInst theta asl hs → Inst theta c c1 →
      InstTypeRule theta ⟨asl, c⟩ ⟨hs, c1⟩

inductive InstRule : TmPairs → HThm → KR → Prop where
  | nil {th : HThm} : InstRule .nil th (.ok th)
  | bad {t x : HTerm} {rest : TmPairs} {th : HThm} :
      vsubstGood (.cons t x rest) = .no →
      InstRule (.cons t x rest) th (.fail .vsubstBad)
  | ok {t x : HTerm} {rest : TmPairs} {asl hs : Tms} {c c1 : HTerm} :
      vsubstGood (.cons t x rest) = .yes →
      TermImageVsubst (.cons t x rest) asl hs →
      VsubstRec (.cons t x rest) c c1 →
      InstRule (.cons t x rest) ⟨asl, c⟩ (.ok ⟨hs, c1⟩)

/-- Policy and standard-theory certification (lines 1303–1467). -/
def policyMax : Policy → Policy → Policy
  | .openPol, p => p
  | .standard, .openPol => .standard
  | .standard, .standard => .standard
  | .standard, .sealed => .sealed
  | .sealed, _ => .sealed

def policyRank : Policy → BNat
  | .openPol => .nz
  | .standard => .nb1 .nz
  | .sealed => .nb0 (.nb1 .nz)

def policyOfNat? : BNat → Option Policy
  | .nz => some .openPol
  | .nb1 .nz => some .standard
  | .nb0 (.nb1 .nz) => some .sealed
  | _ => none

def policyLe (a b : Policy) : Prop :=
  val (policyRank a) ≤ val (policyRank b)

theorem policyLe_policyMax_left (a b : Policy) : policyLe a (policyMax a b) := by
  unfold policyLe; cases a <;> cases b <;> decide

theorem policyLe_trans {a b c : Policy} (h1 : policyLe a b) (h2 : policyLe b c) :
    policyLe a c := Nat.le_trans h1 h2

structure Std where
  tys : Strs
  cons : Strs
deriving DecidableEq, Repr

structure StdDef where
  name : Str
  ty : HTy
  body : HTerm
deriving DecidableEq, Repr

def initialStd : Std :=
  ⟨.cons nmBool (.cons nmFun .nil), .cons nmEq .nil⟩

def stdChoiceType : HTy :=
  mkFunTy (mkFunTy aty boolTy) aty

def mkEqDirect (ty : HTy) (l r : HTerm) : HTerm :=
  .Comb (.Comb (.Const nmEq (mkFunTy ty (mkFunTy ty boolTy))) l) r

def stdDefs : List StdDef :=
  let b := boolTy
  let bb := mkFunTy b b
  let bbb := mkFunTy b bb
  let a := aty
  let ab := mkFunTy a b
  let tyAll := mkFunTy ab b
  let allb := mkFunTy bb b
  let tyB : HTy := .Tyvar nmB
  let fab := mkFunTy a tyB
  let tyPredFab := mkFunTy fab b
  let bb2 := mkFunTy tyB b
  let allb2 := mkFunTy bb2 b
  [ -- T
    ⟨nmT, b, mkEqDirect bb (.Abs (.Var nmP b) (.Var nmP b)) (.Abs (.Var nmP b) (.Var nmP b))⟩,
    -- /\
    ⟨nmAnd, bbb,
      .Abs (.Var nmP b) (.Abs (.Var nmQ b)
        (mkEqDirect (mkFunTy bbb b)
          (.Abs (.Var nmFSmall bbb) (.Comb (.Comb (.Var nmFSmall bbb) (.Var nmP b)) (.Var nmQ b)))
          (.Abs (.Var nmFSmall bbb) (.Comb (.Comb (.Var nmFSmall bbb) (.Const nmT b)) (.Const nmT b)))))⟩,
    -- ==>
    ⟨nmImp, bbb,
      .Abs (.Var nmP b) (.Abs (.Var nmQ b)
        (mkEqDirect b (.Comb (.Comb (.Const nmAnd bbb) (.Var nmP b)) (.Var nmQ b)) (.Var nmP b)))⟩,
    -- !
    ⟨nmAll, tyAll,
      .Abs (.Var nmBigP ab)
        (mkEqDirect ab (.Var nmBigP ab) (.Abs (.Var nmX a) (.Const nmT b)))⟩,
    -- ?
    ⟨nmEx, tyAll,
      .Abs (.Var nmBigP ab) (.Comb (.Const nmAll allb) (.Abs (.Var nmQ b)
        (.Comb (.Comb (.Const nmImp bbb)
          (.Comb (.Const nmAll tyAll) (.Abs (.Var nmX a)
            (.Comb (.Comb (.Const nmImp bbb) (.Comb (.Var nmBigP ab) (.Var nmX a))) (.Var nmQ b)))))
          (.Var nmQ b))))⟩,
    -- F
    ⟨nmF, b, .Comb (.Const nmAll allb) (.Abs (.Var nmP b) (.Var nmP b))⟩,
    -- ~
    ⟨nmNeg, bb, .Abs (.Var nmP b) (.Comb (.Comb (.Const nmImp bbb) (.Var nmP b)) (.Const nmF b))⟩,
    -- ONE_ONE
    ⟨nmOneOne, tyPredFab,
      .Abs (.Var nmG2064 fab) (.Comb (.Const nmAll tyAll) (.Abs (.Var nmX1 a)
        (.Comb (.Const nmAll tyAll) (.Abs (.Var nmX2 a)
          (.Comb (.Comb (.Const nmImp bbb)
            (mkEqDirect tyB (.Comb (.Var nmG2064 fab) (.Var nmX1 a)) (.Comb (.Var nmG2064 fab) (.Var nmX2 a))))
            (mkEqDirect a (.Var nmX1 a) (.Var nmX2 a)))))))⟩,
    -- ONTO
    ⟨nmOnto, tyPredFab,
      .Abs (.Var nmG2069 fab) (.Comb (.Const nmAll allb2) (.Abs (.Var nmY tyB)
        (.Comb (.Const nmEx tyAll) (.Abs (.Var nmX a)
          (mkEqDirect tyB (.Var nmY tyB) (.Comb (.Var nmG2069 fab) (.Var nmX a)))))))⟩ ]

def stdAxioms : Tms :=
  let b := boolTy
  let bb := mkFunTy b b
  let bbb := mkFunTy b bb
  let a := aty
  let tyB : HTy := .Tyvar nmB
  let fab := mkFunTy a tyB
  let p := mkFunTy fab b
  let tyEta := mkFunTy p b
  let ab := mkFunTy a b
  let alla := mkFunTy ab b
  let tySel := mkFunTy alla b
  let ct := mkFunTy ab a
  let ind : HTy := .Tyapp nmInd .tynil
  let ii := mkFunTy ind ind
  let iib := mkFunTy ii b
  let tyInf := mkFunTy iib b
  let etaAx := .Comb (.Const nmAll tyEta) (.Abs (.Var nmTSmall fab)
    (mkEqDirect fab (.Abs (.Var nmX a) (.Comb (.Var nmTSmall fab) (.Var nmX a))) (.Var nmTSmall fab)))
  let selAx := .Comb (.Const nmAll tySel) (.Abs (.Var nmBigP ab)
    (.Comb (.Const nmAll alla) (.Abs (.Var nmX a)
      (.Comb (.Comb (.Const nmImp bbb) (.Comb (.Var nmBigP ab) (.Var nmX a)))
        (.Comb (.Var nmBigP ab) (.Comb (.Const nmAt ct) (.Var nmBigP ab)))))))
  let infAx := .Comb (.Const nmEx tyInf) (.Abs (.Var nmFSmall ii)
    (.Comb (.Comb (.Const nmAnd bbb) (.Comb (.Const nmOneOne iib) (.Var nmFSmall ii)))
      (.Comb (.Const nmNeg bb) (.Comb (.Const nmOnto iib) (.Var nmFSmall ii)))))
  .tmcons etaAx (.tmcons selAx (.tmcons infAx .tmnil))

mutual
def typeStd (s : Std) : HTy → Flag
  | .Tyvar _ => .yes
  | .Tyapp n args =>
    match ssMem n s.tys with
    | .no => .no
    | .yes => typesStd s args

def typesStd (s : Std) : Tys → Flag
  | .tynil => .yes
  | .tycons x xs =>
    match typeStd s x with
    | .no => .no
    | .yes => typesStd s xs
end

def termStd (s : Std) : HTerm → Flag
  | .Var _ ty => typeStd s ty
  | .Const n ty =>
    match ssMem n s.cons with
    | .no => .no
    | .yes => typeStd s ty
  | .Comb f x =>
    match termStd s f with
    | .no => .no
    | .yes => termStd s x
  | .Abs v b =>
    match termStd s v with
    | .no => .no
    | .yes => termStd s b

def stdAfterNewType (s : Std) (n : Str) (k : BNat) : Std :=
  match flAnd (strEq n nmInd) (ordIsEq (cmpNat k .nz)) with
  | .yes => ⟨.cons n s.tys, s.cons⟩
  | .no => s

def stdAfterNewConstant (s : Std) (n : Str) (ty : HTy) : Std :=
  match flAnd (strEq n nmAt) (tyEq ty stdChoiceType) with
  | .yes => ⟨s.tys, .cons n s.cons⟩
  | .no => s

def stdDefLookup : List StdDef → Str → HTy → HTerm → Std → Std
  | [], _, _, _, s => s
  | d :: ds, n, ty, body, s =>
    match strEq d.name n with
    | .no => stdDefLookup ds n ty body s
    | .yes =>
      match tyEq ty d.ty, namedOrder [] d.body body with
      | .yes, some .eq =>
        match termStd s body with
        | .yes => ⟨s.tys, .cons n s.cons⟩
        | .no => s
      | _, _ => s

def stdAfterNewDefinition (s : Std) (tm : HTerm) : Std :=
  match splitEq tm with
  | .eqn _ (.Var n ty) body => stdDefLookup stdDefs n ty body s
  | _ => s

def stdAxiomAux : Tms → Std → HTerm → Flag
  | .tmnil, _, _ => .no
  | .tmcons a rest, s, tm =>
    match namedOrder [] a tm with
    | some .eq => termStd s tm
    | _ => stdAxiomAux rest s tm

def stdAxiom (s : Std) (tm : HTerm) : Flag :=
  stdAxiomAux stdAxioms s tm

/-- HOLR v1 id lists, tries, tables, records, and replay state (lines 1469–1835). -/
inductive Ids where
  | nil
  | cons (x : BNat) (xs : Ids)
deriving DecidableEq, Repr

inductive IdPairs where
  | nil
  | cons (a b : BNat) (xs : IdPairs)
deriving DecidableEq, Repr

def idsMerge : Ids → Ids → Ids
  | .nil, b => b
  | .cons x xs, .nil => .cons x xs
  | .cons x xs, .cons y ys =>
    match cmpNat x y with
    | .lt => .cons x (idsMerge xs (.cons y ys))
    | .eq => .cons x (idsMerge xs ys)
    | .gt => .cons y (idsMerge (.cons x xs) ys)

def idsSet : Ids → Ids
  | .nil => .nil
  | .cons x xs => idsMerge (.cons x .nil) (idsSet xs)

def idsCount : Ids → BNat
  | .nil => .nz
  | .cons _ xs => natInc (idsCount xs)

def idsEq : Ids → Ids → Flag
  | .nil, .nil => .yes
  | .nil, .cons _ _ => .no
  | .cons _ _, .nil => .no
  | .cons x xs, .cons y ys =>
    match cmpNat x y with
    | .eq => idsEq xs ys
    | .lt | .gt => .no

inductive Obj where
  | name (s : Str)
  | type (ty : HTy)
  | term (tm : HTerm)
  | thm (th : HThm) (deps : Ids)
deriving DecidableEq, Repr

inductive Cell where
  | none
  | ok (o : Obj)
  | failed
  | dropped
deriving DecidableEq, Repr

inductive Trie where
  | leaf
  | node (c : Cell) (t0 t1 : Trie)
deriving DecidableEq, Repr

def trieGet : Trie → BNat → Cell
  | .leaf, _ => .none
  | .node c _ _, .nz => c
  | .node _ t0 _, .nb0 n => trieGet t0 n
  | .node _ _ t1, .nb1 n => trieGet t1 n

def trieSet : Trie → BNat → Cell → Trie
  | .leaf, .nz, c => .node c .leaf .leaf
  | .leaf, .nb0 n, c => .node .none (trieSet .leaf n c) .leaf
  | .leaf, .nb1 n, c => .node .none .leaf (trieSet .leaf n c)
  | .node _ t0 t1, .nz, c => .node c t0 t1
  | .node c0 t0 t1, .nb0 n, c => .node c0 (trieSet t0 n c) t1
  | .node c0 t0 t1, .nb1 n, c => .node c0 t0 (trieSet t1 n c)

theorem trieGet_trieSet (t : Trie) (k m : BNat) (c : Cell) :
    trieGet (trieSet t k c) m = if k = m then c else trieGet t m := by
  induction t generalizing k m with
  | leaf =>
    cases k with
    | nz => cases m <;> simp [trieSet, trieGet]
    | nb0 kn =>
      cases m with
      | nz => simp [trieSet, trieGet]
      | nb0 mn =>
        simp only [trieSet, trieGet, BNat.nb0.injEq]
        exact (by induction kn generalizing mn with
          | nz => cases mn <;> simp [trieSet, trieGet]
          | nb0 _ ih => cases mn <;> simp [trieSet, trieGet, ih]
          | nb1 _ ih => cases mn <;> simp [trieSet, trieGet, ih])
      | nb1 mn => simp [trieSet, trieGet]
    | nb1 kn =>
      cases m with
      | nz => simp [trieSet, trieGet]
      | nb0 mn => simp [trieSet, trieGet]
      | nb1 mn =>
        simp only [trieSet, trieGet, BNat.nb1.injEq]
        exact (by induction kn generalizing mn with
          | nz => cases mn <;> simp [trieSet, trieGet]
          | nb0 _ ih => cases mn <;> simp [trieSet, trieGet, ih]
          | nb1 _ ih => cases mn <;> simp [trieSet, trieGet, ih])
  | node c0 t0 t1 ih0 ih1 =>
    cases k with
    | nz => cases m <;> simp [trieSet, trieGet]
    | nb0 kn =>
      cases m with
      | nz => simp [trieSet, trieGet]
      | nb0 mn => simp [trieSet, trieGet, ih0]
      | nb1 mn => simp [trieSet, trieGet]
    | nb1 kn =>
      cases m with
      | nz => simp [trieSet, trieGet]
      | nb0 mn => simp [trieSet, trieGet]
      | nb1 mn => simp [trieSet, trieGet, ih1]

structure Table where
  next : BNat
  trie : Trie
deriving DecidableEq, Repr

def tableGet (tb : Table) (n : BNat) : Cell := trieGet tb.trie n
def tablePut (tb : Table) (c : Cell) : Table := ⟨natInc tb.next, trieSet tb.trie tb.next c⟩
def tableSet (tb : Table) (n : BNat) (c : Cell) : Table := ⟨tb.next, trieSet tb.trie n c⟩
def emptyTable : Table := ⟨.nz, .leaf⟩

theorem tableGet_tablePut (tb : Table) (c : Cell) (m : BNat) :
    tableGet (tablePut tb c) m = if tb.next = m then c else tableGet tb m :=
  trieGet_trieSet tb.trie tb.next m c

theorem tableGet_tableSet (tb : Table) (k : BNat) (c : Cell) (m : BNat) :
    tableGet (tableSet tb k c) m = if k = m then c else tableGet tb m :=
  trieGet_trieSet tb.trie k m c

structure Tables where
  names : Table
  types : Table
  terms : Table
  thms : Table
deriving DecidableEq, Repr

inductive Labels where
  | nil
  | cons (h : BNat) (n : Str) (xs : Labels)
deriving DecidableEq, Repr

structure Book where
  mode : Mode
  lastref : Flag
  emitted : Thms
  labels : Labels
  nrec : BNat
  nfailed : BNat
deriving DecidableEq, Repr

structure Kern where
  thy : Thy
  pol : Policy
  std : Std
deriving DecidableEq, Repr

structure Replay where
  kern : Kern
  tables : Tables
  book : Book
deriving DecidableEq, Repr

def initialReplay (pol : Policy) (mode : Mode) : Replay :=
  ⟨⟨initialTheory, pol, initialStd⟩,
   ⟨emptyTable, emptyTable, emptyTable, emptyTable⟩,
   ⟨mode, .no, .nil, .nil, .nz, .nz⟩⟩

/-- All 32 HOLR v1 records (`HOLLightKernel.module` lines 435–466). -/
inductive Record where
  | name (s : Str)
  | tyvar (n : BNat)
  | tyapp (n : BNat) (args : Ids)
  | var (n y : BNat)
  | const (n y : BNat)
  | comb (a b : BNat)
  | abs (a b : BNat)
  | refl (t : BNat)
  | trans (a b : BNat)
  | mkComb (a b : BNat)
  | absRule (t h : BNat)
  | beta (t : BNat)
  | assume (t : BNat)
  | eqMp (a b : BNat)
  | deductAntisym (a b : BNat)
  | instType (ps : IdPairs) (h : BNat)
  | inst (ps : IdPairs) (h : BNat)
  | newType (n k : BNat)
  | newConstant (n y : BNat)
  | newAxiom (t : BNat)
  | newDefinition (t : BNat)
  | newTypedef (nt na nr h : BNat)
  | policy (u : BNat)
  | expect (h : BNat) (ts : Ids) (t : BNat)
  | expectAlpha (h : BNat) (ts : Ids) (t : BNat)
  | expectAxioms (h : BNat) (hs : Ids)
  | expectRefused
  | label (h n : BNat)
  | emit (h : BNat)
  | dropType (i : BNat)
  | dropTerm (i : BNat)
  | dropThm (i : BNat)
deriving DecidableEq, Repr

inductive Records where
  | nil
  | cons (r : Record) (rs : Records)
deriving DecidableEq, Repr

inductive Header where
  | ok (pol : Policy) (mode : Mode)
  | malformed
deriving DecidableEq, Repr

inductive Terminal where
  | ok
  | malformed (r : Reason)
deriving DecidableEq, Repr

structure Decoded where
  records : Records
  header : Header
  terminal : Terminal
deriving DecidableEq, Repr

inductive Verdict where
  | accepted (nrec : BNat) (emitted : Thms)
  | refused (st : Status) (r : Reason) (nrec : BNat)
  | malformed (r : Reason) (nrec : BNat)
  | probeRefused (nfailed : BNat)
deriving DecidableEq, Repr

inductive Step where
  | continue (rp : Replay)
  | stop (v : Verdict)
deriving DecidableEq, Repr

inductive Validity where
  | valid
  | depfail
  | invalid (r : Reason)
deriving DecidableEq, Repr

inductive Exec where
  | ok (rp : Replay)
  | refused (st : Status) (r : Reason)
  | checkFailed
  | malformed (r : Reason)
deriving DecidableEq, Repr

inductive Out where
  | none | type | term | thm | thm2
deriving DecidableEq, Repr

/-- Record validation (lines 1490–1570). -/
def vSeq : Validity → Validity → Validity
  | .valid, b => b
  | .invalid r, _ => .invalid r
  | .depfail, .valid => .depfail
  | .depfail, .depfail => .depfail
  | .depfail, .invalid r => .invalid r

def vName (tb : Table) (n : BNat) : Validity :=
  match tableGet tb n with
  | .none => .invalid .futureRef
  | .ok _ | .failed | .dropped => .valid

def vUse (tb : Table) (n : BNat) : Validity :=
  match tableGet tb n with
  | .none => .invalid .futureRef
  | .dropped => .invalid .droppedRef
  | .failed => .depfail
  | .ok _ => .valid

def vDrop (tb : Table) (n : BNat) : Validity :=
  match tableGet tb n with
  | .none => .invalid .futureRef
  | .dropped => .invalid .droppedRef
  | .failed | .ok _ => .valid

def vUses (tb : Table) : Ids → Validity
  | .nil => .valid
  | .cons n ns => vSeq (vUse tb n) (vUses tb ns)

def vPairs (tb : Table) : IdPairs → Validity
  | .nil => .valid
  | .cons a b ps => vSeq (vUse tb a) (vSeq (vUse tb b) (vPairs tb ps))

def validate (tb : Tables) : Record → Validity
  | .name _ => .valid
  | .tyvar n => vName tb.names n
  | .tyapp n ns => vSeq (vName tb.names n) (vUses tb.types ns)
  | .var n y => vSeq (vName tb.names n) (vUse tb.types y)
  | .const n y => vSeq (vName tb.names n) (vUse tb.types y)
  | .comb x y => vSeq (vUse tb.terms x) (vUse tb.terms y)
  | .abs x y => vSeq (vUse tb.terms x) (vUse tb.terms y)
  | .refl x => vUse tb.terms x
  | .beta x => vUse tb.terms x
  | .assume x => vUse tb.terms x
  | .newAxiom x => vUse tb.terms x
  | .newDefinition x => vUse tb.terms x
  | .trans x y => vSeq (vUse tb.thms x) (vUse tb.thms y)
  | .mkComb x y => vSeq (vUse tb.thms x) (vUse tb.thms y)
  | .eqMp x y => vSeq (vUse tb.thms x) (vUse tb.thms y)
  | .deductAntisym x y => vSeq (vUse tb.thms x) (vUse tb.thms y)
  | .absRule x y => vSeq (vUse tb.terms x) (vUse tb.thms y)
  | .instType ps h => vSeq (vPairs tb.types ps) (vUse tb.thms h)
  | .inst ps h => vSeq (vPairs tb.terms ps) (vUse tb.thms h)
  | .newType n _ => vName tb.names n
  | .newConstant n y => vSeq (vName tb.names n) (vUse tb.types y)
  | .newTypedef a b c h =>
      vSeq (vName tb.names a) (vSeq (vName tb.names b) (vSeq (vName tb.names c) (vUse tb.thms h)))
  | .policy _ => .valid
  | .expect h ts t => vSeq (vUse tb.thms h) (vSeq (vUses tb.terms ts) (vUse tb.terms t))
  | .expectAlpha h ts t => vSeq (vUse tb.thms h) (vSeq (vUses tb.terms ts) (vUse tb.terms t))
  | .expectAxioms h hs => vSeq (vUse tb.thms h) (vUses tb.thms hs)
  | .expectRefused => .valid
  | .label h n => vSeq (vUse tb.thms h) (vName tb.names n)
  | .emit h => vUse tb.thms h
  | .dropType i => vDrop tb.types i
  | .dropTerm i => vDrop tb.terms i
  | .dropThm i => vDrop tb.thms i

/-- Reading validated operands (lines 1573–1593). -/
def getName? (tb : Tables) (n : BNat) : Option Str :=
  match tableGet tb.names n with | .ok (.name s) => some s | _ => none

def getType? (tb : Tables) (n : BNat) : Option HTy :=
  match tableGet tb.types n with | .ok (.type ty) => some ty | _ => none

def getTerm? (tb : Tables) (n : BNat) : Option HTerm :=
  match tableGet tb.terms n with | .ok (.term tm) => some tm | _ => none

def getThm? (tb : Tables) (n : BNat) : Option (HThm × Ids) :=
  match tableGet tb.thms n with | .ok (.thm th d) => some (th, d) | _ => none

def getTypes? (tb : Tables) : Ids → Option Tys
  | .nil => some .tynil
  | .cons n ns => do
    let x ← getType? tb n
    let xs ← getTypes? tb ns
    pure (.tycons x xs)

def getTerms? (tb : Tables) : Ids → Option Tms
  | .nil => some .tmnil
  | .cons n ns => do
    let x ← getTerm? tb n
    let xs ← getTerms? tb ns
    pure (.tmcons x xs)

def getTyPairs? (tb : Tables) : IdPairs → Option TyPairs
  | .nil => some .nil
  | .cons a b ps => do
    let x ← getType? tb a
    let y ← getType? tb b
    let rest ← getTyPairs? tb ps
    pure (.cons x y rest)

def getTmPairs? (tb : Tables) : IdPairs → Option TmPairs
  | .nil => some .nil
  | .cons a b ps => do
    let x ← getTerm? tb a
    let y ← getTerm? tb b
    let rest ← getTmPairs? tb ps
    pure (.cons x y rest)

def putType (rp : Replay) (x : HTy) : Replay :=
  ⟨rp.kern, ⟨rp.tables.names, tablePut rp.tables.types (.ok (.type x)), rp.tables.terms, rp.tables.thms⟩, rp.book⟩

def putTerm (rp : Replay) (x : HTerm) : Replay :=
  ⟨rp.kern, ⟨rp.tables.names, rp.tables.types, tablePut rp.tables.terms (.ok (.term x)), rp.tables.thms⟩, rp.book⟩

def putThm (rp : Replay) (x : HThm) (d : Ids) : Replay :=
  ⟨rp.kern, ⟨rp.tables.names, rp.tables.types, rp.tables.terms, tablePut rp.tables.thms (.ok (.thm x d))⟩, rp.book⟩

def existsAconv (x : HTerm) : Tms → Flag
  | .tmnil => .no
  | .tmcons y ys =>
    match namedOrder [] x y with
    | some .eq => .yes
    | _ => existsAconv x ys

def forallExistsAconv : Tms → Tms → Flag
  | .tmnil, _ => .yes
  | .tmcons x xs, ys =>
    match existsAconv x ys with
    | .yes => forallExistsAconv xs ys
    | .no => .no

def expectAlpha (th : HThm) (hyps : Tms) (c2 : HTerm) : Flag :=
  match namedOrder [] th.concl c2 with
  | some .eq => flAnd (forallExistsAconv th.asl hyps) (forallExistsAconv hyps th.asl)
  | _ => .no

def expectAxioms (d hs : Ids) : Flag :=
  match cmpNat (idsCount d) (idsCount hs) with
  | .eq => idsEq (idsSet hs) d
  | .lt | .gt => .no

def execCheck (e : Flag) (rp : Replay) : Exec :=
  match e with
  | .yes => .ok rp
  | .no => .checkFailed

def execKr (kr : KR) (d : Ids) (rp : Replay) : Exec :=
  match kr with
  | .ok th => .ok (putThm rp th d)
  | .fail r => .refused .refused r

def execTm (tr : TR) (rp : Replay) : Exec :=
  match tr with
  | .ok tm => .ok (putTerm rp tm)
  | .fail r => .refused .refused r

def execTy (yr : YR) (rp : Replay) : Exec :=
  match yr with
  | .ok ty => .ok (putType rp ty)
  | .fail r => .refused .refused r

/-- Big-step execution of a validated record (`HOLLightKernel.module` lines 1596–1745). -/
inductive ExecRel : Replay → Record → Exec → Prop where
  | name {rp : Replay} {s : Str} :
      ExecRel rp (.name s)
        (.ok ⟨rp.kern, ⟨tablePut rp.tables.names (.ok (.name s)), rp.tables.types, rp.tables.terms, rp.tables.thms⟩, rp.book⟩)
  | tyvar {rp : Replay} {n : BNat} {s : Str} :
      getName? rp.tables n = some s →
      ExecRel rp (.tyvar n) (.ok (putType rp (.Tyvar s)))
  | tyapp {rp : Replay} {n : BNat} {ns : Ids} {s : Str} {args : Tys} :
      getName? rp.tables n = some s → getTypes? rp.tables ns = some args →
      ExecRel rp (.tyapp n ns) (execTy (mkType rp.kern.thy s args) rp)
  | var {rp : Replay} {n y : BNat} {s : Str} {ty : HTy} :
      getName? rp.tables n = some s → getType? rp.tables y = some ty →
      ExecRel rp (.var n y) (.ok (putTerm rp (.Var s ty)))
  | const {rp : Replay} {n y : BNat} {s : Str} {ty : HTy} :
      getName? rp.tables n = some s → getType? rp.tables y = some ty →
      ExecRel rp (.const n y) (execTm (mkConstAt rp.kern.thy s ty) rp)
  | comb {rp : Replay} {a b : BNat} {f x : HTerm} {tr : TR} :
      getTerm? rp.tables a = some f → getTerm? rp.tables b = some x →
      mkComb? f x = some tr →
      ExecRel rp (.comb a b) (execTm tr rp)
  | abs {rp : Replay} {a b : BNat} {v x : HTerm} :
      getTerm? rp.tables a = some v → getTerm? rp.tables b = some x →
      ExecRel rp (.abs a b) (execTm (mkAbs v x) rp)
  | refl {rp : Replay} {t : BNat} {x : HTerm} {th : HThm} :
      getTerm? rp.tables t = some x → ReflRule x th →
      ExecRel rp (.refl t) (.ok (putThm rp th .nil))
  | trans {rp : Replay} {a b : BNat} {t1 t2 : HThm} {d1 d2 : Ids} {kr : KR} :
      getThm? rp.tables a = some (t1, d1) → getThm? rp.tables b = some (t2, d2) →
      TransRule t1 t2 kr →
      ExecRel rp (.trans a b) (execKr kr (idsMerge d1 d2) rp)
  | mkComb {rp : Replay} {a b : BNat} {t1 t2 : HThm} {d1 d2 : Ids} {kr : KR} :
      getThm? rp.tables a = some (t1, d1) → getThm? rp.tables b = some (t2, d2) →
      MkCombRule t1 t2 kr →
      ExecRel rp (.mkComb a b) (execKr kr (idsMerge d1 d2) rp)
  | eqMp {rp : Replay} {a b : BNat} {t1 t2 : HThm} {d1 d2 : Ids} {kr : KR} :
      getThm? rp.tables a = some (t1, d1) → getThm? rp.tables b = some (t2, d2) →
      EqMpRule t1 t2 kr →
      ExecRel rp (.eqMp a b) (execKr kr (idsMerge d1 d2) rp)
  | deductAntisym {rp : Replay} {a b : BNat} {t1 t2 th : HThm} {d1 d2 : Ids} :
      getThm? rp.tables a = some (t1, d1) → getThm? rp.tables b = some (t2, d2) →
      DeductAntisymRule t1 t2 th →
      ExecRel rp (.deductAntisym a b) (.ok (putThm rp th (idsMerge d1 d2)))
  | absRule {rp : Replay} {t h : BNat} {v : HTerm} {th : HThm} {d : Ids} {kr : KR} :
      getTerm? rp.tables t = some v → getThm? rp.tables h = some (th, d) →
      AbsRule v th kr →
      ExecRel rp (.absRule t h) (execKr kr d rp)
  | beta {rp : Replay} {t : BNat} {x : HTerm} {kr : KR} :
      getTerm? rp.tables t = some x → BetaRule x kr →
      ExecRel rp (.beta t) (execKr kr .nil rp)
  | assume {rp : Replay} {t : BNat} {x : HTerm} {kr : KR} :
      getTerm? rp.tables t = some x → AssumeRule x kr →
      ExecRel rp (.assume t) (execKr kr .nil rp)
  | instType {rp : Replay} {ps : IdPairs} {h : BNat} {theta : TyPairs} {th th2 : HThm} {d : Ids} :
      getTyPairs? rp.tables ps = some theta → getThm? rp.tables h = some (th, d) →
      InstTypeRule theta th th2 →
      ExecRel rp (.instType ps h) (.ok (putThm rp th2 d))
  | inst {rp : Replay} {ps : IdPairs} {h : BNat} {theta : TmPairs} {th : HThm} {d : Ids} {kr : KR} :
      getTmPairs? rp.tables ps = some theta → getThm? rp.tables h = some (th, d) →
      InstRule theta th kr →
      ExecRel rp (.inst ps h) (execKr kr d rp)
  | newTypeOk {rp : Replay} {n k : BNat} {s : Str} {thy2 : Thy} :
      getName? rp.tables n = some s → newType rp.kern.thy s k = .ok thy2 →
      ExecRel rp (.newType n k)
        (.ok ⟨⟨thy2, rp.kern.pol, stdAfterNewType rp.kern.std s k⟩, rp.tables, rp.book⟩)
  | newTypeFail {rp : Replay} {n k : BNat} {s : Str} {r : Reason} :
      getName? rp.tables n = some s → newType rp.kern.thy s k = .fail r →
      ExecRel rp (.newType n k) (.refused .refused r)
  | newConstantOk {rp : Replay} {n y : BNat} {s : Str} {ty : HTy} {thy2 : Thy} :
      getName? rp.tables n = some s → getType? rp.tables y = some ty →
      newConstant rp.kern.thy s ty = .ok thy2 →
      ExecRel rp (.newConstant n y)
        (.ok ⟨⟨thy2, rp.kern.pol, stdAfterNewConstant rp.kern.std s ty⟩, rp.tables, rp.book⟩)
  | newConstantFail {rp : Replay} {n y : BNat} {s : Str} {ty : HTy} {r : Reason} :
      getName? rp.tables n = some s → getType? rp.tables y = some ty →
      newConstant rp.kern.thy s ty = .fail r →
      ExecRel rp (.newConstant n y) (.refused .refused r)
  | newAxiomFail {rp : Replay} {t : BNat} {x : HTerm} {r : Reason} :
      getTerm? rp.tables t = some x → newAxiom? rp.kern.thy x = some (.fail r) →
      ExecRel rp (.newAxiom t) (.refused .refused r)
  | newAxiomSealed {rp : Replay} {t : BNat} {x : HTerm} {thy2 : Thy} {th : HThm} :
      getTerm? rp.tables t = some x → newAxiom? rp.kern.thy x = some (.ok thy2 th) →
      rp.kern.pol = .sealed →
      ExecRel rp (.newAxiom t) (.refused .policy .axiomPolicy)
  | newAxiomOpen {rp : Replay} {t : BNat} {x : HTerm} {thy2 : Thy} {th : HThm} :
      getTerm? rp.tables t = some x → newAxiom? rp.kern.thy x = some (.ok thy2 th) →
      rp.kern.pol = .openPol →
      ExecRel rp (.newAxiom t)
        (.ok (putThm ⟨⟨thy2, rp.kern.pol, rp.kern.std⟩, rp.tables, rp.book⟩ th (.cons rp.tables.thms.next .nil)))
  | newAxiomStandardOk {rp : Replay} {t : BNat} {x : HTerm} {thy2 : Thy} {th : HThm} :
      getTerm? rp.tables t = some x → newAxiom? rp.kern.thy x = some (.ok thy2 th) →
      rp.kern.pol = .standard → stdAxiom rp.kern.std x = .yes →
      ExecRel rp (.newAxiom t)
        (.ok (putThm ⟨⟨thy2, rp.kern.pol, rp.kern.std⟩, rp.tables, rp.book⟩ th (.cons rp.tables.thms.next .nil)))
  | newAxiomStandardFail {rp : Replay} {t : BNat} {x : HTerm} {thy2 : Thy} {th : HThm} :
      getTerm? rp.tables t = some x → newAxiom? rp.kern.thy x = some (.ok thy2 th) →
      rp.kern.pol = .standard → stdAxiom rp.kern.std x = .no →
      ExecRel rp (.newAxiom t) (.refused .policy .axiomPolicy)
  | newDefinitionOk {rp : Replay} {t : BNat} {x : HTerm} {thy2 : Thy} {th : HThm} :
      getTerm? rp.tables t = some x → newBasicDefinition? rp.kern.thy x = some (.ok thy2 th) →
      ExecRel rp (.newDefinition t)
        (.ok (putThm ⟨⟨thy2, rp.kern.pol, stdAfterNewDefinition rp.kern.std x⟩, rp.tables, rp.book⟩ th .nil))
  | newDefinitionFail {rp : Replay} {t : BNat} {x : HTerm} {r : Reason} :
      getTerm? rp.tables t = some x → newBasicDefinition? rp.kern.thy x = some (.fail r) →
      ExecRel rp (.newDefinition t) (.refused .refused r)
  | newTypedefOk {rp : Replay} {a b c h : BNat} {sa sb sc : Str} {th t1 t2 : HThm} {d : Ids} {thy2 : Thy} :
      getName? rp.tables a = some sa → getName? rp.tables b = some sb →
      getName? rp.tables c = some sc → getThm? rp.tables h = some (th, d) →
      newBasicTypeDefinition? rp.kern.thy sa sb sc th = some (.ok thy2 t1 t2) →
      ExecRel rp (.newTypedef a b c h)
        (.ok (putThm (putThm ⟨⟨thy2, rp.kern.pol, rp.kern.std⟩, rp.tables, rp.book⟩ t1 d) t2 d))
  | newTypedefFail {rp : Replay} {a b c h : BNat} {sa sb sc : Str} {th : HThm} {d : Ids} {r : Reason} :
      getName? rp.tables a = some sa → getName? rp.tables b = some sb →
      getName? rp.tables c = some sc → getThm? rp.tables h = some (th, d) →
      newBasicTypeDefinition? rp.kern.thy sa sb sc th = some (.fail r) →
      ExecRel rp (.newTypedef a b c h) (.refused .refused r)
  | newTypedefPartial {rp : Replay} {a b c h : BNat} {sa sb sc : Str} {th : HThm} {d : Ids} {thy' : Thy} {r : Reason} :
      getName? rp.tables a = some sa → getName? rp.tables b = some sb →
      getName? rp.tables c = some sc → getThm? rp.tables h = some (th, d) →
      newBasicTypeDefinition? rp.kern.thy sa sb sc th = some (.failPartial thy' r) →
      ExecRel rp (.newTypedef a b c h) (.refused .refused r)
  | policyBad {rp : Replay} {u : BNat} :
      cmpNat u (.nb0 (.nb1 .nz)) = .gt →
      ExecRel rp (.policy u) (.malformed .badValue)
  | policyTighten {rp : Replay} {u : BNat} {p : Policy} :
      cmpNat u (.nb0 (.nb1 .nz)) ≠ .gt → policyOfNat? u = some p →
      cmpNat (policyRank p) (policyRank rp.kern.pol) = .gt →
      ExecRel rp (.policy u) (.ok ⟨⟨rp.kern.thy, p, rp.kern.std⟩, rp.tables, rp.book⟩)
  | policyKeep {rp : Replay} {u : BNat} {p : Policy} :
      cmpNat u (.nb0 (.nb1 .nz)) ≠ .gt → policyOfNat? u = some p →
      cmpNat (policyRank p) (policyRank rp.kern.pol) ≠ .gt →
      ExecRel rp (.policy u) (.ok rp)
  | expect {rp : Replay} {h t : BNat} {ts : Ids} {th : HThm} {d : Ids} {hyps : Tms} {c2 : HTerm} :
      getThm? rp.tables h = some (th, d) → getTerms? rp.tables ts = some hyps →
      getTerm? rp.tables t = some c2 →
      ExecRel rp (.expect h ts t) (execCheck (flAnd (tmsEq th.asl hyps) (tmEq th.concl c2)) rp)
  | expectAlpha {rp : Replay} {h t : BNat} {ts : Ids} {th : HThm} {d : Ids} {hyps : Tms} {c2 : HTerm} :
      getThm? rp.tables h = some (th, d) → getTerms? rp.tables ts = some hyps →
      getTerm? rp.tables t = some c2 →
      ExecRel rp (.expectAlpha h ts t) (execCheck (expectAlpha th hyps c2) rp)
  | expectAxioms {rp : Replay} {h : BNat} {hs : Ids} {th : HThm} {d : Ids} :
      getThm? rp.tables h = some (th, d) →
      ExecRel rp (.expectAxioms h hs) (execCheck (expectAxioms d hs) rp)
  | expectRefused {rp : Replay} :
      ExecRel rp .expectRefused (execCheck rp.book.lastref rp)
  | label {rp : Replay} {h n : BNat} {s : Str} :
      getName? rp.tables n = some s →
      ExecRel rp (.label h n)
        (.ok ⟨rp.kern, rp.tables, ⟨rp.book.mode, rp.book.lastref, rp.book.emitted, .cons h s rp.book.labels, rp.book.nrec, rp.book.nfailed⟩⟩)
  | emit {rp : Replay} {h : BNat} {th : HThm} {d : Ids} :
      getThm? rp.tables h = some (th, d) →
      ExecRel rp (.emit h)
        (.ok ⟨rp.kern, rp.tables, ⟨rp.book.mode, rp.book.lastref, .cons th rp.book.emitted, rp.book.labels, rp.book.nrec, rp.book.nfailed⟩⟩)
  | dropType {rp : Replay} {i : BNat} :
      ExecRel rp (.dropType i)
        (.ok ⟨rp.kern, ⟨rp.tables.names, tableSet rp.tables.types i .dropped, rp.tables.terms, rp.tables.thms⟩, rp.book⟩)
  | dropTerm {rp : Replay} {i : BNat} :
      ExecRel rp (.dropTerm i)
        (.ok ⟨rp.kern, ⟨rp.tables.names, rp.tables.types, tableSet rp.tables.terms i .dropped, rp.tables.thms⟩, rp.book⟩)
  | dropThm {rp : Replay} {i : BNat} :
      ExecRel rp (.dropThm i)
        (.ok ⟨rp.kern, ⟨rp.tables.names, rp.tables.types, rp.tables.terms, tableSet rp.tables.thms i .dropped⟩, rp.book⟩)

def recOut : Record → Out
  | .tyvar _ | .tyapp _ _ => .type
  | .var _ _ | .const _ _ | .comb _ _ | .abs _ _ => .term
  | .refl _ | .trans _ _ | .mkComb _ _ | .absRule _ _ | .beta _ | .assume _
  | .eqMp _ _ | .deductAntisym _ _ | .instType _ _ | .inst _ _
  | .newAxiom _ | .newDefinition _ => .thm
  | .newTypedef _ _ _ _ => .thm2
  | _ => .none

def putFailed (tb : Tables) : Out → Tables
  | .none => tb
  | .type => ⟨tb.names, tablePut tb.types .failed, tb.terms, tb.thms⟩
  | .term => ⟨tb.names, tb.types, tablePut tb.terms .failed, tb.thms⟩
  | .thm => ⟨tb.names, tb.types, tb.terms, tablePut tb.thms .failed⟩
  | .thm2 => ⟨tb.names, tb.types, tb.terms, tablePut (tablePut tb.thms .failed) .failed⟩

def commitOk (rp : Replay) : Replay :=
  ⟨rp.kern, rp.tables,
   ⟨rp.book.mode, .no, rp.book.emitted, rp.book.labels, natInc rp.book.nrec, rp.book.nfailed⟩⟩

def commitFailed (rp : Replay) (o : Out) (lr2 : Flag) : Replay :=
  ⟨rp.kern, putFailed rp.tables o,
   ⟨rp.book.mode, lr2, rp.book.emitted, rp.book.labels, natInc rp.book.nrec, natInc rp.book.nfailed⟩⟩

inductive StepRel : Replay → Record → Step → Prop where
  | invalid {rp : Replay} {r : Record} {why : Reason} :
      validate rp.tables r = .invalid why →
      StepRel rp r (.stop (.malformed why rp.book.nrec))
  | depfail {rp : Replay} {r : Record} :
      validate rp.tables r = .depfail →
      StepRel rp r (.continue (commitFailed rp (recOut r) .yes))
  | ok {rp rp2 : Replay} {r : Record} :
      validate rp.tables r = .valid → ExecRel rp r (.ok rp2) →
      StepRel rp r (.continue (commitOk rp2))
  | refusedStrict {rp : Replay} {r : Record} {st : Status} {why : Reason} :
      validate rp.tables r = .valid → ExecRel rp r (.refused st why) →
      rp.book.mode = .strict →
      StepRel rp r (.stop (.refused st why rp.book.nrec))
  | refusedProbe {rp : Replay} {r : Record} {st : Status} {why : Reason} :
      validate rp.tables r = .valid → ExecRel rp r (.refused st why) →
      rp.book.mode = .probe →
      StepRel rp r (.continue (commitFailed rp (recOut r) .yes))
  | checkFailedStrict {rp : Replay} {r : Record} :
      validate rp.tables r = .valid → ExecRel rp r .checkFailed →
      rp.book.mode = .strict →
      StepRel rp r (.stop (.refused .refused .expect rp.book.nrec))
  | checkFailedProbe {rp : Replay} {r : Record} :
      validate rp.tables r = .valid → ExecRel rp r .checkFailed →
      rp.book.mode = .probe →
      StepRel rp r (.continue (commitFailed rp .none .no))
  | malformed {rp : Replay} {r : Record} {why : Reason} :
      validate rp.tables r = .valid → ExecRel rp r (.malformed why) →
      StepRel rp r (.stop (.malformed why rp.book.nrec))

def finish (rp : Replay) : Verdict :=
  match ordIsEq (cmpNat rp.book.nfailed .nz) with
  | .yes => .accepted rp.book.nrec (thmsRev rp.book.emitted .nil)
  | .no => .probeRefused rp.book.nfailed

inductive RunRel : Replay → Records → Terminal → Verdict → Prop where
  | nilOk {rp : Replay} : RunRel rp .nil .ok (finish rp)
  | nilMalformed {rp : Replay} {why : Reason} :
      RunRel rp .nil (.malformed why) (.malformed why rp.book.nrec)
  | consContinue {rp rp2 : Replay} {r : Record} {rs : Records} {t : Terminal} {v : Verdict} :
      StepRel rp r (.continue rp2) → RunRel rp2 rs t v →
      RunRel rp (.cons r rs) t v
  | consStop {rp : Replay} {r : Record} {rs : Records} {t : Terminal} {v : Verdict} :
      StepRel rp r (.stop v) → RunRel rp (.cons r rs) t v

inductive CheckRel : Policy → Decoded → Verdict → Prop where
  | headerMalformed {host : Policy} {rs : Records} {why : Reason} :
      CheckRel host ⟨rs, .malformed, .malformed why⟩ (.malformed why .nz)
  | ok {host pol : Policy} {mode : Mode} {rs : Records} {t : Terminal} {v : Verdict} :
      RunRel (initialReplay (policyMax host pol) mode) rs t v →
      CheckRel host ⟨rs, .ok pol mode, t⟩ v

/-! ## Section 2: Theory Formation Invariant (`ThyWellFormed`, `FormedTyInThy`, `FormedTermInThy`) -/

mutual
def FormedTyInThy (thy : Thy) : HTy → Prop
  | .Tyvar _ => True
  | .Tyapp n args =>
      (∃ k, getTypeArity thy.tcs n = some k ∧ val k = (tysToList args).length) ∧
      FormedTysInThy thy args

def FormedTysInThy (thy : Thy) : Tys → Prop
  | .tynil => True
  | .tycons a rest => FormedTyInThy thy a ∧ FormedTysInThy thy rest
end

def FormedTermInThy (thy : Thy) : HTerm → Prop
  | .Var _ ty => FormedTyInThy thy ty
  | .Const n ty =>
      FormedTyInThy thy ty ∧ ∃ g b, getConstType thy.ccs n = some g ∧ typeSubst b g = ty
  | .Comb f x => FormedTermInThy thy f ∧ FormedTermInThy thy x
  | .Abs v b => FormedTermInThy thy v ∧ FormedTermInThy thy b

structure ThyWellFormed (thy : Thy) : Prop where
  boolDecl : getTypeArity thy.tcs nmBool = some .nz
  funDecl : getTypeArity thy.tcs nmFun = some (.nb0 (.nb1 .nz))
  eqDecl : getConstType thy.ccs nmEq = some (mkFunTy aty (mkFunTy aty boolTy))
  constsFormed : ∀ n g, getConstType thy.ccs n = some g → FormedTyInThy thy g

def ThyExtends (t1 t2 : Thy) : Prop :=
  (∀ n k, getTypeArity t1.tcs n = some k → getTypeArity t2.tcs n = some k) ∧
  (∀ n g, getConstType t1.ccs n = some g → getConstType t2.ccs n = some g)

theorem ThyExtends.refl (thy : Thy) : ThyExtends thy thy :=
  ⟨fun _ _ h => h, fun _ _ h => h⟩

theorem ThyExtends.trans {a b c : Thy} (h1 : ThyExtends a b) (h2 : ThyExtends b c) :
    ThyExtends a c :=
  ⟨fun n k h => h2.1 n k (h1.1 n k h), fun n g h => h2.2 n g (h1.2 n g h)⟩

private theorem strEq_refl (s : Str) : strEq s s = .yes :=
  (strEq_eq_yes_iff s s).mpr rfl

mutual
theorem FormedTyInThy.mono {t1 t2 : Thy} (he : ThyExtends t1 t2) :
    ∀ {ty : HTy}, FormedTyInThy t1 ty → FormedTyInThy t2 ty
  | .Tyvar _, _ => trivial
  | .Tyapp _ _, ⟨⟨k, hk, hlen⟩, hargs⟩ =>
    ⟨⟨k, he.1 _ _ hk, hlen⟩, FormedTysInThy.mono he hargs⟩

theorem FormedTysInThy.mono {t1 t2 : Thy} (he : ThyExtends t1 t2) :
    ∀ {ts : Tys}, FormedTysInThy t1 ts → FormedTysInThy t2 ts
  | .tynil, _ => trivial
  | .tycons _ _, ⟨ha, hr⟩ => ⟨FormedTyInThy.mono he ha, FormedTysInThy.mono he hr⟩
end

theorem FormedTermInThy.mono {t1 t2 : Thy} (he : ThyExtends t1 t2) :
    ∀ {tm : HTerm}, FormedTermInThy t1 tm → FormedTermInThy t2 tm
  | .Var _ _, h => FormedTyInThy.mono he h
  | .Const _ _, ⟨hty, g, b, hg, hsub⟩ => ⟨FormedTyInThy.mono he hty, g, b, he.2 _ _ hg, hsub⟩
  | .Comb _ _, ⟨hf, hx⟩ => ⟨FormedTermInThy.mono he hf, FormedTermInThy.mono he hx⟩
  | .Abs _ _, ⟨hv, hb⟩ => ⟨FormedTermInThy.mono he hv, FormedTermInThy.mono he hb⟩

theorem formedTy_boolTy {thy : Thy} (hw : ThyWellFormed thy) : FormedTyInThy thy boolTy :=
  ⟨⟨.nz, hw.boolDecl, rfl⟩, trivial⟩

theorem formedTy_mkFunTy {thy : Thy} (hw : ThyWellFormed thy) {d r : HTy}
    (hd : FormedTyInThy thy d) (hr : FormedTyInThy thy r) : FormedTyInThy thy (mkFunTy d r) :=
  ⟨⟨.nb0 (.nb1 .nz), hw.funDecl, rfl⟩, hd, hr, trivial⟩

theorem formedTy_destFunTy {thy : Thy} {ty d r : HTy} (hf : FormedTyInThy thy ty)
    (hd : destFunTy ty = .funParts d r) : FormedTyInThy thy d ∧ FormedTyInThy thy r := by
  have hty := destFunTy_eq_funParts_iff.mp hd
  subst hty
  exact ⟨hf.2.1, hf.2.2.1⟩

theorem formedTy_typeOf? {thy : Thy} (hw : ThyWellFormed thy) :
    ∀ {tm : HTerm} {ty : HTy}, FormedTermInThy thy tm → typeOf? tm = some ty → FormedTyInThy thy ty
  | .Var _ _, _, hf, h => by cases h; exact hf
  | .Const _ _, _, hf, h => by cases h; exact hf.1
  | .Comb f _, _, hf, h => by
    simp only [typeOf?] at h
    cases htf : typeOf? f with
    | none => simp [htf] at h
    | some ft =>
      rw [htf] at h
      cases hdf : destFunTy ft with
      | notFun => simp [hdf] at h
      | funParts d r =>
        simp only [hdf, Option.some.injEq] at h; subst h
        exact (formedTy_destFunTy (formedTy_typeOf? hw hf.1 htf) hdf).2
  | .Abs (.Var _ d) b, _, hf, h => by
    simp only [typeOf?] at h
    cases hrb : typeOf? b with
    | none => simp [hrb] at h
    | some r =>
      simp only [hrb, Option.some.injEq] at h; subst h
      exact formedTy_mkFunTy hw hf.1 (formedTy_typeOf? hw hf.2 hrb)
  | .Abs (.Const _ _) _, _, _, h => by simp [typeOf?] at h
  | .Abs (.Comb _ _) _, _, _, h => by simp [typeOf?] at h
  | .Abs (.Abs _ _) _, _, _, h => by simp [typeOf?] at h

theorem initialTheory_wellFormed : ThyWellFormed initialTheory where
  boolDecl := by simp [initialTheory, getTypeArity, strEq_refl]
  funDecl := by
    have hne : strEq nmBool nmFun = .no := by decide
    simp [initialTheory, getTypeArity, hne, strEq_refl]
  eqDecl := by simp [initialTheory, getConstType, strEq_refl]
  constsFormed := by
    intro n g hg
    simp only [initialTheory, getConstType] at hg
    cases h : strEq nmEq n with
    | yes =>
      rw [h] at hg; cases hg
      refine ⟨⟨.nb0 (.nb1 .nz), ?_, rfl⟩, trivial, ⟨⟨.nb0 (.nb1 .nz), ?_, rfl⟩, trivial, ⟨⟨.nz, ?_, rfl⟩, trivial⟩, trivial⟩, trivial⟩
      · have hne : strEq nmBool nmFun = .no := by decide
        simp [initialTheory, getTypeArity, hne, strEq_refl]
      · have hne : strEq nmBool nmFun = .no := by decide
        simp [initialTheory, getTypeArity, hne, strEq_refl]
      · simp [initialTheory, getTypeArity, strEq_refl]
    | no => rw [h] at hg; cases hg

theorem newType_sound {thy thy' : Thy} {n : Str} {k : BNat}
    (hw : ThyWellFormed thy) (h : newType thy n k = .ok thy') :
    ThyExtends thy thy' ∧ ThyWellFormed thy' ∧
    getTypeArity thy.tcs n = none ∧ getTypeArity thy'.tcs n = some k := by
  unfold newType at h
  cases hget : getTypeArity thy.tcs n with
  | some _ => rw [hget] at h; cases h
  | none =>
    rw [hget] at h; cases h
    have hext : ThyExtends thy ⟨.cons n k thy.tcs, thy.ccs, thy.axioms, thy.defs⟩ := by
      refine ⟨?_, fun _ _ h => h⟩
      intro m km hm
      simp only [getTypeArity]
      cases heq : strEq n m with
      | yes =>
        have hnm := (strEq_eq_yes_iff n m).mp heq; subst hnm
        rw [hget] at hm; cases hm
      | no => exact hm
    refine ⟨hext, ?_, rfl, by simp [getTypeArity, strEq_refl]⟩
    exact
      { boolDecl := hext.1 _ _ hw.boolDecl
        funDecl := hext.1 _ _ hw.funDecl
        eqDecl := hw.eqDecl
        constsFormed := fun m g hg => (hw.constsFormed m g hg).mono hext }

theorem newConstant_sound {thy thy' : Thy} {n : Str} {ty : HTy}
    (hw : ThyWellFormed thy) (hty : FormedTyInThy thy ty) (h : newConstant thy n ty = .ok thy') :
    ThyExtends thy thy' ∧ ThyWellFormed thy' ∧
    getConstType thy.ccs n = none ∧ getConstType thy'.ccs n = some ty := by
  unfold newConstant at h
  cases hget : getConstType thy.ccs n with
  | some _ => rw [hget] at h; cases h
  | none =>
    rw [hget] at h; cases h
    have hext : ThyExtends thy ⟨thy.tcs, .cons n ty thy.ccs, thy.axioms, thy.defs⟩ := by
      refine ⟨fun _ _ h => h, ?_⟩
      intro m gm hm
      simp only [getConstType]
      cases heq : strEq n m with
      | yes =>
        have hnm := (strEq_eq_yes_iff n m).mp heq; subst hnm
        rw [hget] at hm; cases hm
      | no => exact hm
    refine ⟨hext, ?_, rfl, by simp [getConstType, strEq_refl]⟩
    refine
      { boolDecl := hw.boolDecl
        funDecl := hw.funDecl
        eqDecl := hext.2 _ _ hw.eqDecl
        constsFormed := ?_ }
    intro m g hg
    simp only [getConstType] at hg
    cases heq : strEq n m with
    | yes => rw [heq] at hg; cases hg; exact hty.mono hext
    | no => rw [heq] at hg; exact (hw.constsFormed m g hg).mono hext

theorem mkType_formed {thy : Thy} {n : Str} {args : Tys} {ty : HTy}
    (hargs : FormedTysInThy thy args) (h : mkType thy n args = .ok ty) :
    FormedTyInThy thy ty := by
  unfold mkType at h
  cases hg : getTypeArity thy.tcs n with
  | none => simp [hg] at h
  | some k =>
    simp only [hg] at h
    cases hc : cmpNat k (tyLength args) with
    | lt | gt => simp [hc] at h
    | eq =>
      simp only [hc, YR.ok.injEq] at h; subst h
      have hk := (cmpNat_eq_iff k (tyLength args)).mp hc
      subst hk
      exact ⟨⟨tyLength args, hg, tyLength_val args⟩, hargs⟩

theorem mkConstAt_formed {thy : Thy} {n : Str} {ty : HTy} {tm : HTerm}
    (hty : FormedTyInThy thy ty) (h : mkConstAt thy n ty = .ok tm) :
    FormedTermInThy thy tm := by
  unfold mkConstAt at h
  cases hg : getConstType thy.ccs n with
  | none => simp [hg] at h
  | some g =>
    simp only [hg] at h
    cases hm : tyMatch g ty .nil with
    | fail => simp [hm] at h
    | ok b =>
      simp only [hm, TR.ok.injEq] at h; subst h
      exact ⟨hty, g, b, hg, tyMatch_nil_sound hm⟩

/-- Composition of `TyPairs` for `typeSubst` closure of `FormedTermInThy`. -/
def tyPairsAppend : TyPairs → TyPairs → TyPairs
  | .nil, b => b
  | .cons v k rest, b => .cons v k (tyPairsAppend rest b)

def tyPairsMapVal (b : TyPairs) : TyPairs → TyPairs
  | .nil => .nil
  | .cons v k rest => .cons (typeSubst b v) k (tyPairsMapVal b rest)

def tyPairsComp (b b0 : TyPairs) : TyPairs :=
  tyPairsAppend (tyPairsMapVal b b0) b

theorem typRevAssocD_comp (b b0 : TyPairs) (n : Str) :
    typRevAssocD (.Tyvar n) (tyPairsComp b b0) (.Tyvar n) =
      typeSubst b (typRevAssocD (.Tyvar n) b0 (.Tyvar n)) := by
  unfold tyPairsComp
  induction b0 with
  | nil => simp [tyPairsMapVal, tyPairsAppend, typRevAssocD, typeSubst]
  | cons v k rest ih =>
    simp only [tyPairsMapVal, tyPairsAppend, typRevAssocD]
    cases tyEq k (.Tyvar n) with
    | yes => rfl
    | no => exact ih

mutual
theorem typeSubst_comp (b b0 : TyPairs) :
    ∀ ty : HTy, typeSubst (tyPairsComp b b0) ty = typeSubst b (typeSubst b0 ty)
  | .Tyvar n => typRevAssocD_comp b b0 n
  | .Tyapp n args => congrArg (RuleModuleComparisonLaws.Ty.Tyapp n) (typeSubstList_comp b b0 args)

theorem typeSubstList_comp (b b0 : TyPairs) :
    ∀ ts : Tys, typeSubstList (tyPairsComp b b0) ts = typeSubstList b (typeSubstList b0 ts)
  | .tynil => rfl
  | .tycons a rest => congrArg₂ Tys.tycons (typeSubst_comp b b0 a) (typeSubstList_comp b b0 rest)
end

/-- `FormedTyPairsInThy`: every replacement type in `b` is well-formed in `thy`. -/
def FormedTyPairsInThy (thy : Thy) : TyPairs → Prop
  | .nil => True
  | .cons val _ rest => FormedTyInThy thy val ∧ FormedTyPairsInThy thy rest

theorem formedTy_typRevAssocD {thy : Thy} {b : TyPairs} (hb : FormedTyPairsInThy thy b)
    (key d : HTy) (hd : FormedTyInThy thy d) :
    FormedTyInThy thy (typRevAssocD key b d) := by
  induction b with
  | nil => exact hd
  | cons v k rest ih =>
    simp only [typRevAssocD]
    cases tyEq k key with
    | yes => exact hb.1
    | no => exact ih hb.2

theorem tysToList_typeSubstList_length (b : TyPairs) :
    ∀ ts : Tys, (tysToList (typeSubstList b ts)).length = (tysToList ts).length
  | .tynil => rfl
  | .tycons _ rest => congrArg Nat.succ (tysToList_typeSubstList_length b rest)

mutual
theorem formedTy_typeSubst {thy : Thy} {b : TyPairs} (hb : FormedTyPairsInThy thy b) :
    ∀ {ty : HTy}, FormedTyInThy thy ty → FormedTyInThy thy (typeSubst b ty)
  | .Tyvar n, _ => formedTy_typRevAssocD hb (.Tyvar n) (.Tyvar n) trivial
  | .Tyapp _ args, ⟨⟨k, hk, hlen⟩, hargs⟩ =>
    ⟨⟨k, hk, hlen.trans (tysToList_typeSubstList_length b args).symm⟩,
     formedTys_typeSubstList hb hargs⟩

theorem formedTys_typeSubstList {thy : Thy} {b : TyPairs} (hb : FormedTyPairsInThy thy b) :
    ∀ {ts : Tys}, FormedTysInThy thy ts → FormedTysInThy thy (typeSubstList b ts)
  | .tynil, _ => trivial
  | .tycons _ _, ⟨ha, hr⟩ => ⟨formedTy_typeSubst hb ha, formedTys_typeSubstList hb hr⟩
end

/-- `FormedTmPairsInThy`: every replacement term in `il` is well-formed in `thy`. -/
def FormedTmPairsInThy (thy : Thy) : TmPairs → Prop
  | .nil => True
  | .cons val _ rest => FormedTermInThy thy val ∧ FormedTmPairsInThy thy rest

theorem formedTmPairs_vsFilter {thy : Thy} {il : TmPairs} (h : FormedTmPairsInThy thy il) (v : HTerm) :
    FormedTmPairsInThy thy (vsFilter il v) := by
  induction il with
  | nil => trivial
  | cons val key rest ih =>
    simp only [vsFilter]
    cases tmEq key v with
    | yes => exact ih h.2
    | no => exact ⟨h.1, ih h.2⟩

theorem formedTerm_tmpRevAssocD {thy : Thy} {il : TmPairs} (hil : FormedTmPairsInThy thy il)
    (key d : HTerm) (hd : FormedTermInThy thy d) :
    FormedTermInThy thy (tmpRevAssocD key il d) := by
  induction il with
  | nil => exact hd
  | cons val k rest ih =>
    simp only [tmpRevAssocD]
    cases tmEq k key with
    | yes => exact hil.1
    | no => exact ih hil.2

theorem formedTerm_vsubstRec {thy : Thy} {il : TmPairs} {t r : HTerm} (hv : VsubstRec il t r)
    (hil : FormedTmPairsInThy thy il) (ht : FormedTermInThy thy t) :
    FormedTermInThy thy r := by
  induction hv with
  | var => exact formedTerm_tmpRevAssocD hil _ _ ht
  | const => exact ht
  | comb _ _ ihs ihu => exact ⟨ihs hil ht.1, ihu hil ht.2⟩
  | absNil _ => exact ht
  | absSame _ _ _ _ => exact ht
  | absNoCap hfilt _ _ _ ihs =>
    exact ⟨ht.1, ihs (hfilt ▸ formedTmPairs_vsFilter hil _) ht.2⟩
  | absCap hfilt _ _ _ hvar _ _ ihs2 =>
    obtain ⟨n, n1, ty, hveq, hv1eq, _⟩ := variant_spec hvar
    subst hveq; subst hv1eq
    have hv1f : FormedTermInThy thy (.Var n1 ty) := ht.1
    have hil2 : FormedTmPairsInThy thy (.cons (.Var n1 ty) (.Var n ty) _) :=
      ⟨hv1f, hfilt ▸ formedTmPairs_vsFilter hil (.Var n ty)⟩
    exact ⟨hv1f, ihs2 hil2 ht.2⟩

theorem formedTerm_instRec {thy : Thy} {env : TmPairs} {tyin : TyPairs} {tm r : HTerm}
    (hi : InstRec env tyin tm (.ok r)) (hty : FormedTyPairsInThy thy tyin) (htm : FormedTermInThy thy tm) :
    FormedTermInThy thy r := by
  generalize hout : InstR.ok r = out at hi
  induction hi generalizing r with
  | varOk _ =>
    cases hout
    exact formedTy_typeSubst hty htm
  | varClash _ => cases hout
  | @const _ tyin' _ _ =>
    cases hout
    obtain ⟨htyf, g, b0, hg, hsub⟩ := htm
    refine ⟨formedTy_typeSubst hty htyf, g, tyPairsComp tyin' b0, hg, ?_⟩
    rw [typeSubst_comp, hsub]
  | combClashL _ => cases hout
  | combClashR _ _ => cases hout
  | combOk _ _ ihf ihx =>
    cases hout
    exact ⟨ihf hty htm.1 rfl, ihx hty htm.2 rfl⟩
  | absOk _ iht =>
    cases hout
    exact ⟨formedTy_typeSubst hty htm.1, iht hty htm.2 rfl⟩
  | absClashOther _ _ => cases hout
  | @absClashRename env' tyin' n n2 ty ty2 t w t2 ifr res _ _ _ hvar hvs _ _ ihr =>
    subst hout
    obtain ⟨_, _, _, hveq, hv2eq, _⟩ := variant_spec hvar
    cases hveq; cases hv2eq
    have ht2f : FormedTermInThy thy t2 :=
      formedTerm_vsubstRec hvs ⟨htm.1, trivial⟩ htm.2
    exact ihr hty ⟨htm.1, ht2f⟩ rfl

theorem formedTerm_inst {thy : Thy} {tyin : TyPairs} {tm r : HTerm}
    (hi : Inst tyin tm r) (hty : FormedTyPairsInThy thy tyin) (htm : FormedTermInThy thy tm) :
    FormedTermInThy thy r := by
  cases hi with
  | nil => exact htm
  | cons hirec => exact formedTerm_instRec hirec hty htm

theorem formedTerm_safeMkEq {thy : Thy} (hw : ThyWellFormed thy) {l r e : HTerm}
    (hl : FormedTermInThy thy l) (hr : FormedTermInThy thy r) (h : safeMkEq? l r = some e) :
    FormedTermInThy thy e := by
  simp only [safeMkEq?] at h
  cases hty : typeOf? l with
  | none => simp [hty] at h
  | some ty =>
    simp only [hty, Option.some.injEq] at h; subst h
    have htyf : FormedTyInThy thy ty := formedTy_typeOf? hw hl hty
    have heqtyf : FormedTyInThy thy (mkFunTy ty (mkFunTy ty boolTy)) :=
      formedTy_mkFunTy hw htyf (formedTy_mkFunTy hw htyf (formedTy_boolTy hw))
    have hsub : typeSubst (.cons ty aty .nil) (mkFunTy aty (mkFunTy aty boolTy)) =
        mkFunTy ty (mkFunTy ty boolTy) := by
      simp [mkFunTy, typeSubst, typeSubstList, typRevAssocD, aty, boolTy, tyEq_refl]
    exact ⟨⟨⟨heqtyf, mkFunTy aty (mkFunTy aty boolTy), .cons ty aty .nil, hw.eqDecl, hsub⟩, hl⟩, hr⟩

/-- **Golden Corollary for `splitEq`:** Under `ThyWellFormed thy`, every formed equality constant
`Const nmEq eqTy` has `eqTy = mkFunTy α (mkFunTy α boolTy)` for some `α`, discharging `WTerm.destEq`! -/
theorem formedTerm_eqConst_shape {thy : Thy} (hw : ThyWellFormed thy) {eqTy : HTy}
    (h : FormedTermInThy thy (.Const nmEq eqTy)) :
    ∃ α, eqTy = mkFunTy α (mkFunTy α boolTy) := by
  obtain ⟨_, g, b, hg, hsub⟩ := h
  have hgeq : g = mkFunTy aty (mkFunTy aty boolTy) := Option.some.inj (hg.symm.trans hw.eqDecl)
  subst hgeq
  refine ⟨typeSubst b aty, ?_⟩
  rw [← hsub]
  simp [mkFunTy, typeSubst, typeSubstList, boolTy]

theorem formedTerms_termUnion {thy : Thy} {a b r : Tms} (hu : TermUnion a b r)
    (ha : ∀ x ∈ tmsToList a, FormedTermInThy thy x)
    (hb : ∀ x ∈ tmsToList b, FormedTermInThy thy x) :
    ∀ x ∈ tmsToList r, FormedTermInThy thy x := by
  induction hu with
  | nilL => exact hb
  | nilR => exact ha
  | consEq _ _ ih =>
    intro x hx; simp only [tmsToList, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ha _ (by simp [tmsToList])
    · exact ih (fun y hy => ha y (by simp [tmsToList, hy])) (fun y hy => hb y (by simp [tmsToList, hy])) x hx
  | consLt _ _ ih =>
    intro x hx; simp only [tmsToList, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ha _ (by simp [tmsToList])
    · exact ih (fun y hy => ha y (by simp [tmsToList, hy])) hb x hx
  | consGt _ _ ih =>
    intro x hx; simp only [tmsToList, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hb _ (by simp [tmsToList])
    · exact ih ha (fun y hy => hb y (by simp [tmsToList, hy])) x hx

theorem formedTerms_termRemove {thy : Thy} {t : HTerm} {l r : Tms} (hr : TermRemove t l r)
    (hl : ∀ x ∈ tmsToList l, FormedTermInThy thy x) :
    ∀ x ∈ tmsToList r, FormedTermInThy thy x := by
  induction hr with
  | nil => exact hl
  | consEq _ => exact fun y hy => hl y (by simp [tmsToList, hy])
  | consLt _ => exact hl
  | consGt _ _ ih =>
    intro x hx; simp only [tmsToList, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hl _ (by simp [tmsToList])
    · exact ih (fun y hy => hl y (by simp [tmsToList, hy])) x hx

theorem formedTerms_termImageInst {thy : Thy} {tyin : TyPairs} {l r : Tms}
    (hi : TermImageInst tyin l r) (hty : FormedTyPairsInThy thy tyin)
    (hl : ∀ x ∈ tmsToList l, FormedTermInThy thy x) :
    ∀ x ∈ tmsToList r, FormedTermInThy thy x := by
  induction hi with
  | nil => exact hl
  | consSame _ _ _ _ => exact hl
  | consDiff hih _ _ hu ih =>
    apply formedTerms_termUnion hu
    · intro x hx; simp only [tmsToList, List.mem_singleton] at hx; subst hx
      exact formedTerm_inst hih hty (hl _ (by simp [tmsToList]))
    · exact ih (fun y hy => hl y (by simp [tmsToList, hy]))

theorem formedTerms_termImageVsubst {thy : Thy} {il : TmPairs} {l r : Tms}
    (hi : TermImageVsubst il l r) (hil : FormedTmPairsInThy thy il)
    (hl : ∀ x ∈ tmsToList l, FormedTermInThy thy x) :
    ∀ x ∈ tmsToList r, FormedTermInThy thy x := by
  induction hi with
  | nil => exact hl
  | consSame _ _ _ _ => exact hl
  | consDiff hvh _ _ hu ih =>
    apply formedTerms_termUnion hu
    · intro x hx; simp only [tmsToList, List.mem_singleton] at hx; subst hx
      exact formedTerm_vsubstRec hvh hil (hl _ (by simp [tmsToList]))
    · exact ih (fun y hy => hl y (by simp [tmsToList, hy]))

/-! ## Section 3: Soundness of All Ten Primitive Inference Rules (`HOLLight.Rule P`) -/

/-- Well-typed, alpha-sorted, theory-formed sequent invariant. -/
structure WThm (ρ : SymEnv) (thy : Thy) (th : HThm) : Prop where
  asl_wt : WTms ρ th.asl
  asl_sorted : SortedAlpha th.asl
  asl_formed : ∀ h ∈ tmsToList th.asl, FormedTermInThy thy h
  concl_wt : Nonempty (WTerm ρ th.concl)
  concl_bool : ∀ w : WTerm ρ th.concl, w.htype = boolTy
  concl_formed : FormedTermInThy thy th.concl

theorem WThm.mono {ρ : SymEnv} {t1 t2 : Thy} (he : ThyExtends t1 t2) {th : HThm}
    (hw : WThm ρ t1 th) : WThm ρ t2 th where
  asl_wt := hw.asl_wt
  asl_sorted := hw.asl_sorted
  asl_formed := fun h hm => (hw.asl_formed h hm).mono he
  concl_wt := hw.concl_wt
  concl_bool := hw.concl_bool
  concl_formed := hw.concl_formed.mono he

/-- Computable translation from a module theorem to an `OpenTheory.Sequent`. -/
def toOTSequent? (ρ : SymEnv) (th : HThm) : Option OpenTheory.Sequent :=
  (canonOf? ρ th.concl).map (fun c => ⟨toHypFinset ρ th.asl, c⟩)

theorem toOTSequent?_eq_some {ρ : SymEnv} {th : HThm} (w : WTerm ρ th.concl) :
    toOTSequent? ρ th = some ⟨toHypFinset ρ th.asl, w.canon⟩ := by
  simp [toOTSequent?, w.canonOf?_eq]

/-- A module theorem `th` derives in `HOLLight.Rule P` under symbol environment `ρ`. -/
def DerivesThm (P : AxiomPolicy) (ρ : SymEnv) (th : HThm) : Prop :=
  ∃ T : OpenTheory.Theorem, toOTSequent? ρ th = some T.sequent ∧
    Mettapedia.Logic.Derives (HOLLight.Rule P) T

/-- Monotonicity of `Mettapedia.Logic.Derives (HOLLight.Rule P)` under enlarging `P`. -/
theorem derives_rule_mono {P1 P2 : AxiomPolicy} (hsub : ∀ s, P1 s → P2 s)
    {T : OpenTheory.Theorem} (hd : Mettapedia.Logic.Derives (HOLLight.Rule P1) T) :
    Mettapedia.Logic.Derives (HOLLight.Rule P2) T := by
  apply Mettapedia.Logic.Derives.least (Mettapedia.Logic.Derives (HOLLight.Rule P2)) _ hd
  intro prems out step ih
  rcases step with ⟨req, rfl, hsem⟩ | ⟨seq, rfl, hemp, hp, hax⟩
  · exact Mettapedia.Logic.Derives.node req.premises out (Or.inl ⟨req, rfl, hsem⟩) ih
  · exact Mettapedia.Logic.Derives.node [] out (Or.inr ⟨seq, rfl, hemp, hsub seq hp, hax⟩) ih

theorem DerivesThm.mono {P1 P2 : AxiomPolicy} (hsub : ∀ s, P1 s → P2 s)
    {ρ : SymEnv} {th : HThm} (hd : DerivesThm P1 ρ th) : DerivesThm P2 ρ th := by
  obtain ⟨T, hseq, hder⟩ := hd
  exact ⟨T, hseq, derives_rule_mono hsub hder⟩

theorem derivesThm_of_axiom {P : AxiomPolicy} {ρ : SymEnv} {c : HTerm}
    (wc : WTerm ρ c) (hbool : wc.htype = boolTy)
    (hp : P ⟨∅, wc.canon⟩) :
    DerivesThm P ρ ⟨.tmnil, c⟩ := by
  let seq : OpenTheory.Sequent := ⟨∅, wc.canon⟩
  have hseq_bool : seq.IsBool := by
    refine ⟨?_, ?_⟩
    · show wc.canon.ty = OpenTheory.Ty.bool
      rw [wc.ty_eq, hbool, toOTTy_boolTy]
    · intro h hm; exact absurd hm (Finset.notMem_empty h)
  let T : OpenTheory.Theorem := ⟨{seq}, fun s hs => by simpa [Finset.mem_singleton.mp hs] using hseq_bool, seq⟩
  have hax : AxiomSemantics seq T := ⟨hseq_bool, rfl, rfl, rfl⟩
  refine ⟨T, ?_, Mettapedia.Logic.Derives.node [] T (Or.inr ⟨seq, rfl, rfl, hp, hax⟩) (by simp)⟩
  simp [toOTSequent?, wc.canonOf?_eq, toHypFinset, T, seq]

theorem wthm_mk {ρ : SymEnv} {thy : Thy} {asl : Tms} {c : HTerm}
    (ha : WTms ρ asl) (hs : SortedAlpha asl) (haf : ∀ h ∈ tmsToList asl, FormedTermInThy thy h)
    (wc : WTerm ρ c) (hcb : wc.htype = boolTy) (hcf : FormedTermInThy thy c) :
    WThm ρ thy ⟨asl, c⟩ where
  asl_wt := ha
  asl_sorted := hs
  asl_formed := haf
  concl_wt := ⟨wc⟩
  concl_bool := fun w => by
    have h1 := w.canon_unique wc
    have h2 : toOTTy ρ w.htype = toOTTy ρ wc.htype :=
      w.ty_eq.symm.trans ((congrArg CanonicalTerm.ty h1).trans wc.ty_eq)
    exact (toOTTy_injective ρ _ _ h2).trans hcb
  concl_formed := hcf

theorem wterm_typeOf_eq {ρ : SymEnv} {t : HTerm} {ty : HTy} (w : WTerm ρ t) (h : typeOf? t = some ty) :
    w.htype = ty := Option.some.inj (w.typeOf_eq.symm.trans h)

theorem safeMkEq_eq_mkSafeEq {ρ : SymEnv} {l r e : HTerm} (wl : WTerm ρ l) (_ : WTerm ρ r)
    (h : safeMkEq? l r = some e) :
    e = .Comb (.Comb (.Const nmEq (mkFunTy wl.htype (mkFunTy wl.htype boolTy))) l) r := by
  simp only [safeMkEq?, wl.typeOf_eq, Option.some.injEq] at h
  exact h.symm

/-- Rule 1: `REFL`. -/
theorem reflRule_sound {P : AxiomPolicy} {ρ : SymEnv} {thy : Thy} (hw : ThyWellFormed thy)
    {tm : HTerm} {th : HThm} (hr : ReflRule tm th)
    (wt : WTerm ρ tm) (hf : FormedTermInThy thy tm) :
    WThm ρ thy th ∧ DerivesThm P ρ th := by
  cases hr with
  | mk hsafe =>
    have he := safeMkEq_eq_mkSafeEq wt wt hsafe
    subst he
    let we := WTerm.mkSafeEq wt wt rfl
    have hwf : WThm ρ thy ⟨.tmnil, _⟩ :=
      wthm_mk (fun _ h => by simp [tmsToList] at h) (by simp [SortedAlpha, tmsToList])
        (fun _ h => by simp [tmsToList] at h) we rfl (formedTerm_safeMkEq hw hf hf hsafe)
    let T := OpenTheory.Theorem.emptyResult ∅ we.canon
    have hsem : (InferenceRequest.refl wt.canon).Semantics T :=
      ⟨we.canon, WTerm.mkSafeEq_semantics wt wt rfl, rfl, rfl, rfl⟩
    refine ⟨hwf, T, ?_, Mettapedia.Logic.Derives.node [] T (Or.inl ⟨.refl wt.canon, rfl, hsem⟩) (by simp)⟩
    simp [toOTSequent?, we.canonOf?_eq, toHypFinset, T, OpenTheory.Theorem.emptyResult]

/-- Rule 2: `TRANS`. -/
theorem transRule_sound {P : AxiomPolicy} {ρ : SymEnv} {thy : Thy} (hw : ThyWellFormed thy)
    {th1 th2 th : HThm} (hr : TransRule th1 th2 (.ok th))
    (hw1 : WThm ρ thy th1) (hw2 : WThm ρ thy th2)
    (hd1 : DerivesThm P ρ th1) (hd2 : DerivesThm P ρ th2) :
    WThm ρ thy th ∧ DerivesThm P ρ th := by
  cases hr with
  | @eqOk a1 a2 hs c1 c2 op1 l m1 op2 m2 r hsp1 hsp2 hord hu =>
    obtain ⟨eqTy1, rfl, rfl⟩ := splitEq_eq_eqn_iff.mp hsp1
    obtain ⟨eqTy2, rfl, rfl⟩ := splitEq_eq_eqn_iff.mp hsp2
    obtain ⟨w1⟩ := hw1.concl_wt
    obtain ⟨w2⟩ := hw2.concl_wt
    obtain ⟨T1, hseq1, hder1⟩ := hd1
    obtain ⟨T2, hseq2, hder2⟩ := hd2
    have hT1 : T1.sequent = ⟨toHypFinset ρ a1, w1.canon⟩ :=
      Option.some.inj (hseq1.symm.trans (toOTSequent?_eq_some w1))
    have hT2 : T2.sequent = ⟨toHypFinset ρ a2, w2.canon⟩ :=
      Option.some.inj (hseq2.symm.trans (toOTSequent?_eq_some w2))
    have hinst1 := formedTerm_eqConst_shape hw hw1.concl_formed.1.1
    have hinst2 := formedTerm_eqConst_shape hw hw2.concl_formed.1.1
    obtain ⟨wl, wm1, hlm1, _, hview1⟩ := w1.destEq hinst1
    obtain ⟨wm2, wr, hm2r, _, hview2⟩ := w2.destEq hinst2
    have hm_eq : wm1.canon = wm2.canon := (namedOrder_eq_iff_canon_eq wm1 wm2).mp hord
    have hm_ty : wm1.htype = wm2.htype :=
      toOTTy_injective ρ _ _ (wm1.ty_eq.symm.trans ((congrArg CanonicalTerm.ty hm_eq).trans wm2.ty_eq))
    have hlr_ty : wl.htype = wr.htype := hlm1.trans (hm_ty.trans hm2r)
    have heqTy1 : eqTy1 = mkFunTy wl.htype (mkFunTy wl.htype boolTy) := by
      obtain ⟨α, rfl⟩ := hinst1
      obtain ⟨w1', _, _, _, hfun2, _, _, _⟩ := w1.destComb
      obtain ⟨wop1, wl', d1, _, hfun1, hd1', _, _⟩ := w1'.destComb
      have hop1 : wop1.htype = mkFunTy α (mkFunTy α boolTy) := Option.some.inj wop1.typeOf_eq.symm
      rw [hop1, destFunTy_eq_funParts_iff] at hfun1
      simp only [mkFunTy, RuleModuleComparisonLaws.Ty.Tyapp.injEq, Tys.tycons.injEq] at hfun1
      have hwl_eq : wl'.htype = wl.htype :=
        toOTTy_injective ρ _ _ (wl'.ty_eq.symm.trans ((congrArg CanonicalTerm.ty (wl'.canon_unique wl)).trans wl.ty_eq))
      have hα : α = wl.htype := hfun1.2.1.trans (hd1'.trans hwl_eq)
      rw [hα]
    subst heqTy1
    let we := WTerm.mkSafeEq wl wr hlr_ty
    obtain ⟨hwasl, hsasl, hfin, _⟩ := termUnion_sound hu hw1.asl_wt hw2.asl_wt hw1.asl_sorted hw2.asl_sorted
    have hfasl := formedTerms_termUnion hu hw1.asl_formed hw2.asl_formed
    have hfe : FormedTermInThy thy (.Comb (.Comb (.Const nmEq (mkFunTy wl.htype (mkFunTy wl.htype boolTy))) l) r) :=
      ⟨⟨hw1.concl_formed.1.1, hw1.concl_formed.1.2⟩, hw2.concl_formed.2⟩
    have hwf : WThm ρ thy ⟨hs, _⟩ := wthm_mk hwasl hsasl hfasl we rfl hfe
    let T := OpenTheory.Theorem.unionResult T1 T2 (T1.sequent.hyp ∪ T2.sequent.hyp) we.canon
    have hsem : (InferenceRequest.trans T1 T2).Semantics T :=
      ⟨wl.canon, wm1.canon, wm2.canon, wr.canon, we.canon,
       hT1 ▸ hview1, hT2 ▸ hview2, hm_eq, WTerm.mkSafeEq_semantics wl wr hlr_ty, rfl, rfl, rfl⟩
    refine ⟨hwf, T, ?_, Mettapedia.Logic.Derives.node [T1, T2] T (Or.inl ⟨.trans T1 T2, rfl, hsem⟩) ?_⟩
    · rw [toOTSequent?_eq_some we]
      congr 1
      show OpenTheory.Sequent.mk (toHypFinset ρ hs) we.canon = ⟨T1.sequent.hyp ∪ T2.sequent.hyp, we.canon⟩
      rw [hfin, hT1, hT2]
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> assumption

/-- Rule 3: `MK_COMB`. -/
theorem mkCombRule_sound {P : AxiomPolicy} {ρ : SymEnv} {thy : Thy} (hw : ThyWellFormed thy)
    {th1 th2 th : HThm} (hr : MkCombRule th1 th2 (.ok th))
    (hw1 : WThm ρ thy th1) (hw2 : WThm ρ thy th2)
    (hd1 : DerivesThm P ρ th1) (hd2 : DerivesThm P ρ th2) :
    WThm ρ thy th ∧ DerivesThm P ρ th := by
  cases hr with
  | @ok a1 a2 hs c1 c2 op1 l1 r1 op2 l2 r2 e t1 ty rr t2 hsp1 hsp2 hty1 hfun hty2 hdom hu hsafe =>
    obtain ⟨eqTy1, rfl, rfl⟩ := splitEq_eq_eqn_iff.mp hsp1
    obtain ⟨eqTy2, rfl, rfl⟩ := splitEq_eq_eqn_iff.mp hsp2
    obtain ⟨w1⟩ := hw1.concl_wt
    obtain ⟨w2⟩ := hw2.concl_wt
    obtain ⟨T1, hseq1, hder1⟩ := hd1
    obtain ⟨T2, hseq2, hder2⟩ := hd2
    have hT1 : T1.sequent = ⟨toHypFinset ρ a1, w1.canon⟩ :=
      Option.some.inj (hseq1.symm.trans (toOTSequent?_eq_some w1))
    have hT2 : T2.sequent = ⟨toHypFinset ρ a2, w2.canon⟩ :=
      Option.some.inj (hseq2.symm.trans (toOTSequent?_eq_some w2))
    obtain ⟨wl1, wr1, hlr1, _, hview1⟩ := w1.destEq (formedTerm_eqConst_shape hw hw1.concl_formed.1.1)
    obtain ⟨wl2, wr2, hlr2, _, hview2⟩ := w2.destEq (formedTerm_eqConst_shape hw hw2.concl_formed.1.1)
    have hr1t : wr1.htype = t1 := wterm_typeOf_eq wr1 hty1
    have hr2t : wr2.htype = t2 := wterm_typeOf_eq wr2 hty2
    have hfun_r1 : destFunTy wr1.htype = .funParts ty rr := hr1t.symm ▸ hfun
    have hfun_l1 : destFunTy wl1.htype = .funParts ty rr := hlr1.symm ▸ hfun_r1
    have hdom_r2 : tyEq ty wr2.htype = .yes := hr2t.symm ▸ hdom
    have hdom_l2 : tyEq ty wl2.htype = .yes := hlr2.symm ▸ hdom_r2
    let wcl := WTerm.mkComb wl1 wl2 hfun_l1 hdom_l2
    let wcr := WTerm.mkComb wr1 wr2 hfun_r1 hdom_r2
    have he := safeMkEq_eq_mkSafeEq wcl wcr hsafe
    subst he
    let we := WTerm.mkSafeEq wcl wcr rfl
    obtain ⟨hwasl, hsasl, hfin, _⟩ := termUnion_sound hu hw1.asl_wt hw2.asl_wt hw1.asl_sorted hw2.asl_sorted
    have hfasl := formedTerms_termUnion hu hw1.asl_formed hw2.asl_formed
    have hfe := formedTerm_safeMkEq hw (l := .Comb l1 l2) (r := .Comb r1 r2)
      ⟨hw1.concl_formed.1.2, hw2.concl_formed.1.2⟩
      ⟨hw1.concl_formed.2, hw2.concl_formed.2⟩ hsafe
    have hwf : WThm ρ thy ⟨hs, _⟩ := wthm_mk hwasl hsasl hfasl we rfl hfe
    let T := OpenTheory.Theorem.unionResult T1 T2 (T1.sequent.hyp ∪ T2.sequent.hyp) we.canon
    have happl : CanonicalTerm.ApplicationSemantics wl1.canon wl2.canon wcl.canon := by
      refine ⟨toOTTy ρ ty, toOTTy ρ rr, ?_, ?_, rfl⟩
      · rw [wl1.ty_eq, destFunTy_eq_funParts_iff.mp hfun_l1, toOTTy_mkFunTy]
        exact OpenTheory.Ty.destFunction?_function _ _
      · rw [wl2.ty_eq, (tyEq_eq_yes_iff _ _).mp hdom_l2]
    have happr : CanonicalTerm.ApplicationSemantics wr1.canon wr2.canon wcr.canon := by
      refine ⟨toOTTy ρ ty, toOTTy ρ rr, ?_, ?_, rfl⟩
      · rw [wr1.ty_eq, destFunTy_eq_funParts_iff.mp hfun_r1, toOTTy_mkFunTy]
        exact OpenTheory.Ty.destFunction?_function _ _
      · rw [wr2.ty_eq, (tyEq_eq_yes_iff _ _).mp hdom_r2]
    have hsem : (InferenceRequest.mkComb T1 T2).Semantics T :=
      ⟨wl1.canon, wr1.canon, wl2.canon, wr2.canon, wcl.canon, wcr.canon, we.canon,
       hT1 ▸ hview1, hT2 ▸ hview2, happl, happr, WTerm.mkSafeEq_semantics wcl wcr rfl, rfl, rfl, rfl⟩
    refine ⟨hwf, T, ?_, Mettapedia.Logic.Derives.node [T1, T2] T (Or.inl ⟨.mkComb T1 T2, rfl, hsem⟩) ?_⟩
    · rw [toOTSequent?_eq_some we]
      congr 1
      show OpenTheory.Sequent.mk (toHypFinset ρ hs) we.canon = ⟨T1.sequent.hyp ∪ T2.sequent.hyp, we.canon⟩
      rw [hfin, hT1, hT2]
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> assumption

/-- Rule 4: `ABS`. -/
theorem absRule_sound {P : AxiomPolicy} {ρ : SymEnv} {thy : Thy} (hw : ThyWellFormed thy)
    {v : HTerm} {th1 th : HThm} (hr : AbsRule v th1 (.ok th))
    (hvf : FormedTermInThy thy v) (hw1 : WThm ρ thy th1) (hd1 : DerivesThm P ρ th1) :
    WThm ρ thy th ∧ DerivesThm P ρ th := by
  cases hr with
  | @ok n ty asl c op l r e hsp hnf hsafe =>
    obtain ⟨eqTy, rfl, rfl⟩ := splitEq_eq_eqn_iff.mp hsp
    obtain ⟨w1⟩ := hw1.concl_wt
    obtain ⟨T1, hseq1, hder1⟩ := hd1
    have hT1 : T1.sequent = ⟨toHypFinset ρ asl, w1.canon⟩ :=
      Option.some.inj (hseq1.symm.trans (toOTSequent?_eq_some w1))
    obtain ⟨wl, wr, hlr, _, hview⟩ := w1.destEq (formedTerm_eqConst_shape hw hw1.concl_formed.1.1)
    let wal := WTerm.mkAbs n ty wl
    let war := WTerm.mkAbs n ty wr
    have hty_abs : wal.htype = war.htype := congrArg (mkFunTy ty) hlr
    have he := safeMkEq_eq_mkSafeEq wal war hsafe
    subst he
    let we := WTerm.mkSafeEq wal war hty_abs
    have hfe := formedTerm_safeMkEq hw (l := .Abs (.Var n ty) l) (r := .Abs (.Var n ty) r)
      ⟨hvf, hw1.concl_formed.1.2⟩ ⟨hvf, hw1.concl_formed.2⟩ hsafe
    have hwf : WThm ρ thy ⟨asl, _⟩ := wthm_mk hw1.asl_wt hw1.asl_sorted hw1.asl_formed we rfl hfe
    have hnotfree : ¬ FreeInHypotheses (toOTKey ρ (n, ty)) T1.sequent.hyp := by
      rintro ⟨hc, hmem, hocc⟩
      rw [hT1] at hmem
      obtain ⟨ht, htm, hcan⟩ := (mem_toHypFinset_iff hw1.asl_wt hc).mp hmem
      obtain ⟨wht, _⟩ := hw1.asl_wt ht htm
      have hc_eq : wht.canon = hc := Option.some.inj (wht.canonOf?_eq.symm.trans hcan)
      rw [← hc_eq, ← wht.toDB_eq] at hocc
      have hno := (existsVfreeIn_eq_no_iff (.Var n ty) asl).mp hnf ht htm
      exact (vfreeIn_eq_no_iff_not_freeOccurrence ρ n ty wht.toSrc).mp hno hocc
    let T : OpenTheory.Theorem := ⟨T1.axioms, T1.axiomsBoolean, ⟨T1.sequent.hyp, we.canon⟩⟩
    have hsem : (InferenceRequest.abs (toOTKey ρ (n, ty)) T1).Semantics T :=
      ⟨hnotfree, wl.canon, wr.canon, wal.canon, war.canon, we.canon,
       hT1 ▸ hview, rfl, rfl, WTerm.mkSafeEq_semantics wal war hty_abs, rfl, rfl, rfl⟩
    refine ⟨hwf, T, ?_, Mettapedia.Logic.Derives.node [T1] T (Or.inl ⟨.abs (toOTKey ρ (n, ty)) T1, rfl, hsem⟩) ?_⟩
    · rw [toOTSequent?_eq_some we]
      congr 1
      show OpenTheory.Sequent.mk (toHypFinset ρ asl) we.canon = ⟨T1.sequent.hyp, we.canon⟩
      rw [hT1]
    · intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact hder1

/-- Rule 5: `BETA`. -/
theorem betaRule_sound {P : AxiomPolicy} {ρ : SymEnv} {thy : Thy} (hw : ThyWellFormed thy)
    {tm : HTerm} {th : HThm} (hr : BetaRule tm (.ok th))
    (wt : WTerm ρ tm) (hf : FormedTermInThy thy tm) :
    WThm ρ thy th ∧ DerivesThm P ρ th := by
  cases hr with
  | @ok v bod arg e harg hsafe =>
    have hargeq : arg = v := (tmEq_eq_yes_iff arg v).mp harg
    subst hargeq
    obtain ⟨wabs, _, _, _, _, _, _, _⟩ := wt.destComb
    obtain ⟨n, ty, _, rfl, _, _⟩ := wabs.destAbs
    obtain ⟨wbod, hty_eq, htriv, hbeta⟩ := wt.beta_semantics
    have he := safeMkEq_eq_mkSafeEq wt wbod hsafe
    subst he
    let we := WTerm.mkSafeEq wt wbod hty_eq
    have hfe := formedTerm_safeMkEq hw hf hf.1.2 hsafe
    have hwf : WThm ρ thy ⟨.tmnil, _⟩ :=
      wthm_mk (fun _ h => by simp [tmsToList] at h) (by simp [SortedAlpha, tmsToList])
        (fun _ h => by simp [tmsToList] at h) we rfl hfe
    let T := OpenTheory.Theorem.emptyResult ∅ we.canon
    have hsem : (InferenceRequest.beta wt.checkedSource).Semantics T :=
      ⟨htriv, wbod.canon, we.canon,
       by simpa [wt.checkedSource_canonical] using hbeta,
       by simpa [wt.checkedSource_canonical] using WTerm.mkSafeEq_semantics wt wbod hty_eq,
       rfl, rfl, rfl⟩
    refine ⟨hwf, T, ?_, Mettapedia.Logic.Derives.node [] T (Or.inl ⟨.beta wt.checkedSource, rfl, hsem⟩) (by simp)⟩
    simp [toOTSequent?, we.canonOf?_eq, toHypFinset, T, OpenTheory.Theorem.emptyResult]

/-- Rule 6: `ASSUME`. -/
theorem assumeRule_sound {P : AxiomPolicy} {ρ : SymEnv} {thy : Thy}
    {tm : HTerm} {th : HThm} (hr : AssumeRule tm (.ok th))
    (wt : WTerm ρ tm) (hf : FormedTermInThy thy tm) :
    WThm ρ thy th ∧ DerivesThm P ρ th := by
  cases hr with
  | ok hty hbool =>
    have hwb : wt.htype = boolTy := (wterm_typeOf_eq wt hty).trans ((tyEq_eq_yes_iff _ boolTy).mp hbool)
    have hwasl : WTms ρ (.tmcons tm .tmnil) := by
      intro x hx; simp only [tmsToList, List.mem_singleton] at hx; subst hx
      exact ⟨wt, hwb⟩
    have hfasl : ∀ x ∈ tmsToList (.tmcons tm .tmnil), FormedTermInThy thy x := by
      intro x hx; simp only [tmsToList, List.mem_singleton] at hx; subst hx; exact hf
    have hwf : WThm ρ thy ⟨.tmcons tm .tmnil, tm⟩ :=
      wthm_mk hwasl (by simp [SortedAlpha, tmsToList]) hfasl wt hwb hf
    let T := OpenTheory.Theorem.emptyResult {wt.canon} wt.canon
    have hcb : wt.canon.IsBool := by
      show wt.canon.ty = OpenTheory.Ty.bool
      rw [wt.ty_eq, hwb, toOTTy_boolTy]
    have hsem : (InferenceRequest.assume wt.canon).Semantics T := ⟨hcb, rfl, rfl, rfl⟩
    refine ⟨hwf, T, ?_, Mettapedia.Logic.Derives.node [] T (Or.inl ⟨.assume wt.canon, rfl, hsem⟩) (by simp)⟩
    simp [toOTSequent?, wt.canonOf?_eq, toHypFinset, T, OpenTheory.Theorem.emptyResult]

/-- Rule 7: `EQ_MP`. -/
theorem eqMpRule_sound {P : AxiomPolicy} {ρ : SymEnv} {thy : Thy} (hw : ThyWellFormed thy)
    {th1 th2 th : HThm} (hr : EqMpRule th1 th2 (.ok th))
    (hw1 : WThm ρ thy th1) (hw2 : WThm ρ thy th2)
    (hd1 : DerivesThm P ρ th1) (hd2 : DerivesThm P ρ th2) :
    WThm ρ thy th ∧ DerivesThm P ρ th := by
  cases hr with
  | @ok a1 a2 hs eq op l r c hsp hord hu =>
    obtain ⟨eqTy, rfl, rfl⟩ := splitEq_eq_eqn_iff.mp hsp
    obtain ⟨w1⟩ := hw1.concl_wt
    obtain ⟨w2⟩ := hw2.concl_wt
    obtain ⟨T1, hseq1, hder1⟩ := hd1
    obtain ⟨T2, hseq2, hder2⟩ := hd2
    have hT1 : T1.sequent = ⟨toHypFinset ρ a1, w1.canon⟩ :=
      Option.some.inj (hseq1.symm.trans (toOTSequent?_eq_some w1))
    have hT2 : T2.sequent = ⟨toHypFinset ρ a2, w2.canon⟩ :=
      Option.some.inj (hseq2.symm.trans (toOTSequent?_eq_some w2))
    obtain ⟨wl, wr, hlr, _, hview⟩ := w1.destEq (formedTerm_eqConst_shape hw hw1.concl_formed.1.1)
    have hlc : wl.canon = w2.canon := (namedOrder_eq_iff_canon_eq wl w2).mp hord
    have hl_bool : wl.htype = boolTy :=
      (toOTTy_injective ρ _ _ (wl.ty_eq.symm.trans ((congrArg CanonicalTerm.ty hlc).trans w2.ty_eq))).trans (hw2.concl_bool w2)
    have hr_bool : wr.htype = boolTy := hlr.symm.trans hl_bool
    obtain ⟨hwasl, hsasl, hfin, _⟩ := termUnion_sound hu hw1.asl_wt hw2.asl_wt hw1.asl_sorted hw2.asl_sorted
    have hfasl := formedTerms_termUnion hu hw1.asl_formed hw2.asl_formed
    have hwf : WThm ρ thy ⟨hs, r⟩ := wthm_mk hwasl hsasl hfasl wr hr_bool hw1.concl_formed.2
    let T := OpenTheory.Theorem.unionResult T1 T2 (T1.sequent.hyp ∪ T2.sequent.hyp) wr.canon
    have hsem : (InferenceRequest.eqMp T1 T2).Semantics T :=
      ⟨wl.canon, wr.canon, hT1 ▸ hview, hlc.trans (congrArg OpenTheory.Sequent.concl hT2).symm, rfl, rfl, rfl⟩
    refine ⟨hwf, T, ?_, Mettapedia.Logic.Derives.node [T1, T2] T (Or.inl ⟨.eqMp T1 T2, rfl, hsem⟩) ?_⟩
    · rw [toOTSequent?_eq_some wr]
      congr 1
      show OpenTheory.Sequent.mk (toHypFinset ρ hs) wr.canon = ⟨T1.sequent.hyp ∪ T2.sequent.hyp, wr.canon⟩
      rw [hfin, hT1, hT2]
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> assumption

/-- Rule 8: `DEDUCT_ANTISYM_RULE`. -/
theorem deductAntisymRule_sound {P : AxiomPolicy} {ρ : SymEnv} {thy : Thy} (hw : ThyWellFormed thy)
    {th1 th2 th : HThm} (hr : DeductAntisymRule th1 th2 th)
    (hw1 : WThm ρ thy th1) (hw2 : WThm ρ thy th2)
    (hd1 : DerivesThm P ρ th1) (hd2 : DerivesThm P ρ th2) :
    WThm ρ thy th ∧ DerivesThm P ρ th := by
  cases hr with
  | @mk a1 a2 b1 b2 hs c1 c2 e hrm1 hrm2 hu hsafe =>
    obtain ⟨w1⟩ := hw1.concl_wt
    obtain ⟨w2⟩ := hw2.concl_wt
    obtain ⟨T1, hseq1, hder1⟩ := hd1
    obtain ⟨T2, hseq2, hder2⟩ := hd2
    have hT1 : T1.sequent = ⟨toHypFinset ρ a1, w1.canon⟩ :=
      Option.some.inj (hseq1.symm.trans (toOTSequent?_eq_some w1))
    have hT2 : T2.sequent = ⟨toHypFinset ρ a2, w2.canon⟩ :=
      Option.some.inj (hseq2.symm.trans (toOTSequent?_eq_some w2))
    have hty_eq : w1.htype = w2.htype := (hw1.concl_bool w1).trans (hw2.concl_bool w2).symm
    have he := safeMkEq_eq_mkSafeEq w1 w2 hsafe
    subst he
    let we := WTerm.mkSafeEq w1 w2 hty_eq
    obtain ⟨hwb1, hsb1, hfin1⟩ := termRemove_sound hrm1 w2 hw1.asl_wt hw1.asl_sorted
    obtain ⟨hwb2, hsb2, hfin2⟩ := termRemove_sound hrm2 w1 hw2.asl_wt hw2.asl_sorted
    obtain ⟨hwasl, hsasl, hfin, _⟩ := termUnion_sound hu hwb1 hwb2 hsb1 hsb2
    have hfasl := formedTerms_termUnion hu (formedTerms_termRemove hrm1 hw1.asl_formed)
      (formedTerms_termRemove hrm2 hw2.asl_formed)
    have hfe := formedTerm_safeMkEq hw hw1.concl_formed hw2.concl_formed hsafe
    have hwf : WThm ρ thy ⟨hs, _⟩ := wthm_mk hwasl hsasl hfasl we rfl hfe
    let hyps := (T1.sequent.hyp.erase T2.sequent.concl) ∪ (T2.sequent.hyp.erase T1.sequent.concl)
    let T := OpenTheory.Theorem.unionResult T1 T2 hyps we.canon
    have hsem : (InferenceRequest.deductAntisym T1 T2).Semantics T :=
      ⟨we.canon,
       by rw [hT1, hT2]; exact WTerm.mkSafeEq_semantics w1 w2 hty_eq,
       rfl, rfl, rfl⟩
    refine ⟨hwf, T, ?_, Mettapedia.Logic.Derives.node [T1, T2] T (Or.inl ⟨.deductAntisym T1 T2, rfl, hsem⟩) ?_⟩
    · rw [toOTSequent?_eq_some we]
      congr 1
      show OpenTheory.Sequent.mk (toHypFinset ρ hs) we.canon = ⟨hyps, we.canon⟩
      simp only [hyps, hfin, hfin1, hfin2, hT1, hT2]
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> assumption

/-- Rule 9: `INST_TYPE`. -/
theorem instTypeRule_sound {P : AxiomPolicy} {ρ : SymEnv} {thy : Thy}
    {theta : TyPairs} {th1 th : HThm} (hr : InstTypeRule theta th1 th)
    (htheta : FormedTyPairsInThy thy theta)
    (hw1 : WThm ρ thy th1) (hd1 : DerivesThm P ρ th1) :
    WThm ρ thy th ∧ DerivesThm P ρ th := by
  cases hr with
  | @mk asl hs c c1 himg hinst =>
    obtain ⟨w1⟩ := hw1.concl_wt
    obtain ⟨T1, hseq1, hder1⟩ := hd1
    have hT1 : T1.sequent = ⟨toHypFinset ρ asl, w1.canon⟩ :=
      Option.some.inj (hseq1.symm.trans (toOTSequent?_eq_some w1))
    obtain ⟨wc1, hty1, hcanon1⟩ := inst_wterm hinst w1
    have hbool1 : wc1.htype = boolTy := by
      rw [hty1, hw1.concl_bool w1]; rfl
    obtain ⟨hwasl, hsasl, hfin⟩ := termImageInst_sound himg hw1.asl_wt hw1.asl_sorted
    have hfasl := formedTerms_termImageInst himg htheta hw1.asl_formed
    have hfc1 := formedTerm_inst hinst htheta hw1.concl_formed
    have hwf : WThm ρ thy ⟨hs, c1⟩ := wthm_mk hwasl hsasl hfasl wc1 hbool1 hfc1
    let sub := typeOnlySubstitution (toOTTyPairs ρ theta)
    let T : OpenTheory.Theorem := ⟨T1.axioms, T1.axiomsBoolean, ⟨T1.sequent.hyp.image sub.apply, sub.apply T1.sequent.concl⟩⟩
    have hsem : (InferenceRequest.instType (toOTTyPairs ρ theta) T1).Semantics T :=
      ⟨rfl, fun term => by simp only [T, sub, Finset.mem_image, apply_eq_iff_termSubstitutionSemantics],
       (apply_eq_iff_termSubstitutionSemantics sub T1.sequent.concl (sub.apply T1.sequent.concl)).mp rfl⟩
    refine ⟨hwf, T, ?_, Mettapedia.Logic.Derives.node [T1] T (Or.inl ⟨.instType (toOTTyPairs ρ theta) T1, rfl, hsem⟩) ?_⟩
    · rw [toOTSequent?_eq_some wc1]
      congr 1
      show OpenTheory.Sequent.mk (toHypFinset ρ hs) wc1.canon = ⟨T1.sequent.hyp.image sub.apply, sub.apply T1.sequent.concl⟩
      rw [hfin, hcanon1, hT1]
    · intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact hder1

/-- Rule 10: `INST`. -/
theorem instRule_sound {P : AxiomPolicy} {ρ : SymEnv} {thy : Thy}
    {theta : TmPairs} {th1 th : HThm} (hr : InstRule theta th1 (.ok th))
    (hwt : WTmPairs ρ theta) (hft : FormedTmPairsInThy thy theta)
    (hw1 : WThm ρ thy th1) (hd1 : DerivesThm P ρ th1) :
    WThm ρ thy th ∧ DerivesThm P ρ th := by
  cases hr with
  | nil => exact ⟨hw1, hd1⟩
  | @ok t x rest asl hs c c1 hgood himg hv =>
    obtain ⟨ms, hms⟩ := toOTMaplets?_isSome_of_WTmPairs hwt
    obtain ⟨sub, hadm⟩ := Option.isSome_iff_exists.mp ((admitTermSubstitution_isSome_iff ms).mpr (vsubstGood_admissible hms hgood))
    obtain ⟨w1⟩ := hw1.concl_wt
    obtain ⟨T1, hseq1, hder1⟩ := hd1
    have hT1 : T1.sequent = ⟨toHypFinset ρ asl, w1.canon⟩ :=
      Option.some.inj (hseq1.symm.trans (toOTSequent?_eq_some w1))
    obtain ⟨wc1, hty1, hcanon1⟩ := vsubstRec_wterm hv hms hadm w1
    have hbool1 : wc1.htype = boolTy := hty1.trans (hw1.concl_bool w1)
    obtain ⟨hwasl, hsasl, hfin⟩ := termImageVsubst_sound himg hms hadm hw1.asl_wt hw1.asl_sorted
    have hfasl := formedTerms_termImageVsubst himg hft hw1.asl_formed
    have hfc1 := formedTerm_vsubstRec hv hft hw1.concl_formed
    have hwf : WThm ρ thy ⟨hs, c1⟩ := wthm_mk hwasl hsasl hfasl wc1 hbool1 hfc1
    let T : OpenTheory.Theorem := ⟨T1.axioms, T1.axiomsBoolean, ⟨T1.sequent.hyp.image sub.apply, sub.apply T1.sequent.concl⟩⟩
    have hsem : (InferenceRequest.inst ms T1).Semantics T :=
      ⟨sub, hadm, rfl, fun term => by simp only [T, Finset.mem_image, apply_eq_iff_termSubstitutionSemantics],
       (apply_eq_iff_termSubstitutionSemantics sub T1.sequent.concl (sub.apply T1.sequent.concl)).mp rfl⟩
    refine ⟨hwf, T, ?_, Mettapedia.Logic.Derives.node [T1] T (Or.inl ⟨.inst ms T1, rfl, hsem⟩) ?_⟩
    · rw [toOTSequent?_eq_some wc1]
      congr 1
      show OpenTheory.Sequent.mk (toHypFinset ρ hs) wc1.canon = ⟨T1.sequent.hyp.image sub.apply, sub.apply T1.sequent.concl⟩
      rw [hfin, hcanon1, hT1]
    · intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact hder1

/-! ## Section 4: Full Replay Soundness (`holModule_check_derives_rule`) -/

/-- Exact provenance of every non-inference sequent that `HOLLightKernel.module` may introduce under
host policy `host`. Under `host = .sealed`, no `NEW_AXIOM` constructor is possible. -/
inductive AdmittedSource (ρ : SymEnv) : Policy → OpenTheory.Sequent → Prop where
  | axiomOpen (tm : HTerm) (s : OpenTheory.Sequent) :
      s.hyp = ∅ → toOTSequent? ρ ⟨.tmnil, tm⟩ = some s →
      AdmittedSource ρ .openPol s
  | axiomStandard (st : Std) (tm : HTerm) (s : OpenTheory.Sequent) :
      stdAxiom st tm = .yes → s.hyp = ∅ → toOTSequent? ρ ⟨.tmnil, tm⟩ = some s →
      AdmittedSource ρ .standard s
  | axiomStandardUnderOpen (st : Std) (tm : HTerm) (s : OpenTheory.Sequent) :
      stdAxiom st tm = .yes → s.hyp = ∅ → toOTSequent? ρ ⟨.tmnil, tm⟩ = some s →
      AdmittedSource ρ .openPol s
  | constantDef (host : Policy) (n : Str) (ty : HTy) (r e : HTerm) (s : OpenTheory.Sequent) :
      freesin .tmnil r = .yes →
      tySubset (typeVarsInTerm r) (tyvars ty) = .yes →
      safeMkEq? (.Const n ty) r = some e →
      s.hyp = ∅ → toOTSequent? ρ ⟨.tmnil, e⟩ = some s →
      AdmittedSource ρ host s
  | typeDefAbsRep (host : Policy) (tn an rn : Str) (p x e1 : HTerm) (rty : HTy) (s : OpenTheory.Sequent) :
      freesin .tmnil p = .yes →
      typeOf? x = some rty →
      safeMkEq?
        (.Comb (.Const an (mkFunTy rty (.Tyapp tn (tySort (typeVarsInTerm p)))))
          (.Comb (.Const rn (mkFunTy (.Tyapp tn (tySort (typeVarsInTerm p))) rty))
            (.Var nmSmallA (.Tyapp tn (tySort (typeVarsInTerm p))))))
        (.Var nmSmallA (.Tyapp tn (tySort (typeVarsInTerm p)))) = some e1 →
      s.hyp = ∅ → toOTSequent? ρ ⟨.tmnil, e1⟩ = some s →
      AdmittedSource ρ host s
  | typeDefRepAbs (host : Policy) (tn an rn : Str) (p x inner e2 : HTerm) (rty : HTy) (s : OpenTheory.Sequent) :
      freesin .tmnil p = .yes →
      typeOf? x = some rty →
      safeMkEq?
        (.Comb (.Const rn (mkFunTy (.Tyapp tn (tySort (typeVarsInTerm p))) rty))
          (.Comb (.Const an (mkFunTy rty (.Tyapp tn (tySort (typeVarsInTerm p))))) (.Var nmSmallR rty)))
        (.Var nmSmallR rty) = some inner →
      safeMkEq? (.Comb p (.Var nmSmallR rty)) inner = some e2 →
      s.hyp = ∅ → toOTSequent? ρ ⟨.tmnil, e2⟩ = some s →
      AdmittedSource ρ host s

theorem AdmittedSource.hyp_empty {ρ : SymEnv} {host : Policy} {s : OpenTheory.Sequent}
    (h : AdmittedSource ρ host s) : s.hyp = ∅ := by
  cases h <;> assumption

/-- Under `host = .sealed`, `AdmittedSource` strictly admits only constant and type definitions
(zero `NEW_AXIOM`s). -/
theorem AdmittedSource.sealed_is_def_only {ρ : SymEnv} {s : OpenTheory.Sequent}
    (h : AdmittedSource ρ .sealed s) :
    (∃ n ty r e, freesin .tmnil r = .yes ∧ tySubset (typeVarsInTerm r) (tyvars ty) = .yes ∧
      safeMkEq? (.Const n ty) r = some e ∧ toOTSequent? ρ ⟨.tmnil, e⟩ = some s) ∨
    (∃ tn an rn p x e1 rty, freesin .tmnil p = .yes ∧ typeOf? x = some rty ∧
      safeMkEq? (.Comb (.Const an (mkFunTy rty (.Tyapp tn (tySort (typeVarsInTerm p)))))
        (.Comb (.Const rn (mkFunTy (.Tyapp tn (tySort (typeVarsInTerm p))) rty))
          (.Var nmSmallA (.Tyapp tn (tySort (typeVarsInTerm p))))))
        (.Var nmSmallA (.Tyapp tn (tySort (typeVarsInTerm p)))) = some e1 ∧
      toOTSequent? ρ ⟨.tmnil, e1⟩ = some s) ∨
    (∃ tn an rn p x inner e2 rty, freesin .tmnil p = .yes ∧ typeOf? x = some rty ∧
      safeMkEq? (.Comb (.Const rn (mkFunTy (.Tyapp tn (tySort (typeVarsInTerm p))) rty))
        (.Comb (.Const an (mkFunTy rty (.Tyapp tn (tySort (typeVarsInTerm p))))) (.Var nmSmallR rty)))
        (.Var nmSmallR rty) = some inner ∧
      safeMkEq? (.Comb p (.Var nmSmallR rty)) inner = some e2 ∧
      toOTSequent? ρ ⟨.tmnil, e2⟩ = some s) := by
  cases h with
  | constantDef _ n ty r e _ hfr hsub hsafe _ hseq =>
    exact Or.inl ⟨n, ty, r, e, hfr, hsub, hsafe, hseq⟩
  | typeDefAbsRep _ tn an rn p x e1 rty _ hfr hty hsafe _ hseq =>
    exact Or.inr (Or.inl ⟨tn, an, rn, p, x, e1, rty, hfr, hty, hsafe, hseq⟩)
  | typeDefRepAbs _ tn an rn p x inner e2 rty _ hfr hty hinner hsafe _ hseq =>
    exact Or.inr (Or.inr ⟨tn, an, rn, p, x, inner, e2, rty, hfr, hty, hinner, hsafe, hseq⟩)

/-- Replay state invariant under fixed `ρ : SymEnv`, `host : Policy`, and `P : AxiomPolicy`. -/
structure ReplayInv (ρ : SymEnv) (host : Policy) (P : AxiomPolicy) (rp : Replay) : Prop where
  thy_wf : ThyWellFormed rp.kern.thy
  pol_ge : policyLe host rp.kern.pol
  policy_sound : ∀ s, P s → AdmittedSource ρ host s
  types_ok : ∀ i ty, tableGet rp.tables.types i = .ok (.type ty) → FormedTyInThy rp.kern.thy ty
  terms_ok : ∀ i tm, tableGet rp.tables.terms i = .ok (.term tm) →
    Nonempty (WTerm ρ tm) ∧ FormedTermInThy rp.kern.thy tm
  thms_ok : ∀ i th d, tableGet rp.tables.thms i = .ok (.thm th d) →
    WThm ρ rp.kern.thy th ∧ DerivesThm P ρ th
  emitted_ok : ∀ th ∈ thmsToList rp.book.emitted,
    WThm ρ rp.kern.thy th ∧ DerivesThm P ρ th

private theorem replayInv_getTypes {ρ : SymEnv} {host : Policy} {P : AxiomPolicy} {rp : Replay}
    (hinv : ReplayInv ρ host P rp) :
    ∀ {ns : Ids} {args : Tys}, getTypes? rp.tables ns = some args → FormedTysInThy rp.kern.thy args
  | .nil, _, h => by cases h; trivial
  | .cons n ns, _, h => by
    simp only [getTypes?, bind, Option.bind] at h
    cases hg : getType? rp.tables n with
    | none => simp [hg] at h
    | some ty =>
      rw [hg] at h
      cases hgs : getTypes? rp.tables ns with
      | none => simp [hgs] at h
      | some rest =>
        simp only [hgs, pure, Option.some.injEq] at h; subst h
        have htb : tableGet rp.tables.types n = .ok (.type ty) := by
          unfold getType? at hg
          cases hc : tableGet rp.tables.types n with
          | none | failed | dropped => simp [hc] at hg
          | ok o => cases o <;> simp [hc] at hg; subst hg; rfl
        exact ⟨hinv.types_ok n ty htb, replayInv_getTypes hinv hgs⟩

private theorem replayInv_getType {ρ : SymEnv} {host : Policy} {P : AxiomPolicy} {rp : Replay}
    (hinv : ReplayInv ρ host P rp) {y : BNat} {ty : HTy} (hg : getType? rp.tables y = some ty) :
    FormedTyInThy rp.kern.thy ty := by
  unfold getType? at hg
  cases hc : tableGet rp.tables.types y with
  | none | failed | dropped => simp [hc] at hg
  | ok o =>
    cases o with
    | type ty' => simp [hc] at hg; subst hg; exact hinv.types_ok y ty' hc
    | _ => simp [hc] at hg

private theorem replayInv_getTerm {ρ : SymEnv} {host : Policy} {P : AxiomPolicy} {rp : Replay}
    (hinv : ReplayInv ρ host P rp) {t : BNat} {tm : HTerm} (hg : getTerm? rp.tables t = some tm) :
    Nonempty (WTerm ρ tm) ∧ FormedTermInThy rp.kern.thy tm := by
  unfold getTerm? at hg
  cases hc : tableGet rp.tables.terms t with
  | none | failed | dropped => simp [hc] at hg
  | ok o =>
    cases o with
    | term tm' => simp [hc] at hg; subst hg; exact hinv.terms_ok t tm' hc
    | _ => simp [hc] at hg

private theorem replayInv_getThm {ρ : SymEnv} {host : Policy} {P : AxiomPolicy} {rp : Replay}
    (hinv : ReplayInv ρ host P rp) {h : BNat} {th : HThm} {d : Ids} (hg : getThm? rp.tables h = some (th, d)) :
    WThm ρ rp.kern.thy th ∧ DerivesThm P ρ th := by
  unfold getThm? at hg
  cases hc : tableGet rp.tables.thms h with
  | none | failed | dropped => simp [hc] at hg
  | ok o =>
    cases o with
    | thm th' d' => simp [hc] at hg; obtain ⟨rfl, rfl⟩ := hg; exact hinv.thms_ok h th' d' hc
    | _ => simp [hc] at hg

private theorem replayInv_getTyPairs {ρ : SymEnv} {host : Policy} {P : AxiomPolicy} {rp : Replay}
    (hinv : ReplayInv ρ host P rp) :
    ∀ {ps : IdPairs} {theta : TyPairs}, getTyPairs? rp.tables ps = some theta → FormedTyPairsInThy rp.kern.thy theta
  | .nil, _, h => by cases h; trivial
  | .cons a b ps, _, h => by
    simp only [getTyPairs?, bind, Option.bind] at h
    cases ha : getType? rp.tables a with
    | none => simp [ha] at h
    | some ta =>
      rw [ha] at h
      cases hb : getType? rp.tables b with
      | none => simp [hb] at h
      | some tb =>
        rw [hb] at h
        cases hps : getTyPairs? rp.tables ps with
        | none => simp [hps] at h
        | some rest =>
          simp only [hps, pure, Option.some.injEq] at h; subst h
          exact ⟨replayInv_getType hinv ha, replayInv_getTyPairs hinv hps⟩

private theorem replayInv_getTmPairs {ρ : SymEnv} {host : Policy} {P : AxiomPolicy} {rp : Replay}
    (hinv : ReplayInv ρ host P rp) :
    ∀ {ps : IdPairs} {theta : TmPairs}, getTmPairs? rp.tables ps = some theta →
      WTmPairs ρ theta ∧ FormedTmPairsInThy rp.kern.thy theta
  | .nil, _, h => by cases h; exact ⟨trivial, trivial⟩
  | .cons a b ps, _, h => by
    simp only [getTmPairs?, bind, Option.bind] at h
    cases ha : getTerm? rp.tables a with
    | none => simp [ha] at h
    | some ta =>
      rw [ha] at h
      cases hb : getTerm? rp.tables b with
      | none => simp [hb] at h
      | some tb =>
        rw [hb] at h
        cases hps : getTmPairs? rp.tables ps with
        | none => simp [hps] at h
        | some rest =>
          simp only [hps, pure, Option.some.injEq] at h; subst h
          have hta := replayInv_getTerm hinv ha
          have htb := replayInv_getTerm hinv hb
          have hrest := replayInv_getTmPairs hinv hps
          exact ⟨⟨hta.1, htb.1, hrest.1⟩, ⟨hta.2, hrest.2⟩⟩

private theorem replayInv_putType {ρ : SymEnv} {host : Policy} {P : AxiomPolicy} {rp : Replay}
    (hinv : ReplayInv ρ host P rp) {ty : HTy} (hty : FormedTyInThy rp.kern.thy ty) :
    ReplayInv ρ host P (putType rp ty) where
  thy_wf := hinv.thy_wf
  pol_ge := hinv.pol_ge
  policy_sound := hinv.policy_sound
  types_ok := by
    intro i t ht
    simp only [putType, tableGet_tablePut] at ht
    split at ht
    · cases ht; exact hty
    · exact hinv.types_ok i t ht
  terms_ok := hinv.terms_ok
  thms_ok := hinv.thms_ok
  emitted_ok := hinv.emitted_ok

private theorem replayInv_putTerm {ρ : SymEnv} {host : Policy} {P : AxiomPolicy} {rp : Replay}
    (hinv : ReplayInv ρ host P rp) {tm : HTerm} (wt : WTerm ρ tm) (hf : FormedTermInThy rp.kern.thy tm) :
    ReplayInv ρ host P (putTerm rp tm) where
  thy_wf := hinv.thy_wf
  pol_ge := hinv.pol_ge
  policy_sound := hinv.policy_sound
  types_ok := hinv.types_ok
  terms_ok := by
    intro i t ht
    simp only [putTerm, tableGet_tablePut] at ht
    split at ht
    · cases ht; exact ⟨⟨wt⟩, hf⟩
    · exact hinv.terms_ok i t ht
  thms_ok := hinv.thms_ok
  emitted_ok := hinv.emitted_ok

private theorem replayInv_putThm {ρ : SymEnv} {host : Policy} {P : AxiomPolicy} {rp : Replay}
    (hinv : ReplayInv ρ host P rp) {th : HThm} {d : Ids}
    (hw : WThm ρ rp.kern.thy th) (hd : DerivesThm P ρ th) :
    ReplayInv ρ host P (putThm rp th d) where
  thy_wf := hinv.thy_wf
  pol_ge := hinv.pol_ge
  policy_sound := hinv.policy_sound
  types_ok := hinv.types_ok
  terms_ok := hinv.terms_ok
  thms_ok := by
    intro i t d' ht
    simp only [putThm, tableGet_tablePut] at ht
    split at ht
    · cases ht; exact ⟨hw, hd⟩
    · exact hinv.thms_ok i t d' ht
  emitted_ok := hinv.emitted_ok

private theorem replayInv_extendThy {ρ : SymEnv} {host : Policy} {P P' : AxiomPolicy} {rp : Replay}
    (hinv : ReplayInv ρ host P rp)
    {thy2 : Thy} {st2 : Std}
    (hext : ThyExtends rp.kern.thy thy2) (hw2 : ThyWellFormed thy2)
    (hsub : ∀ s, P s → P' s) (hps : ∀ s, P' s → AdmittedSource ρ host s) :
    ReplayInv ρ host P' ⟨⟨thy2, rp.kern.pol, st2⟩, rp.tables, rp.book⟩ where
  thy_wf := hw2
  pol_ge := hinv.pol_ge
  policy_sound := hps
  types_ok := fun i ty ht => (hinv.types_ok i ty ht).mono hext
  terms_ok := fun i tm ht => ⟨(hinv.terms_ok i tm ht).1, (hinv.terms_ok i tm ht).2.mono hext⟩
  thms_ok := fun i th d ht => ⟨(hinv.thms_ok i th d ht).1.mono hext, (hinv.thms_ok i th d ht).2.mono hsub⟩
  emitted_ok := fun th hm => ⟨(hinv.emitted_ok th hm).1.mono hext, (hinv.emitted_ok th hm).2.mono hsub⟩

private theorem formedTys_of_only_tyvar {thy : Thy} :
    ∀ ts : Tys, (∀ t ∈ tysToList ts, ∃ m, t = .Tyvar m) → FormedTysInThy thy ts
  | .tynil, _ => trivial
  | .tycons a rest, hall => by
    obtain ⟨m, rfl⟩ := hall a (by simp [tysToList])
    exact ⟨trivial, formedTys_of_only_tyvar rest (fun t ht => hall t (by simp [tysToList, ht]))⟩

private theorem execRel_ok_preserves {ρ : SymEnv} {host : Policy} {P : AxiomPolicy}
    {rp rp2 : Replay} {r : Record}
    (hinv : ReplayInv ρ host P rp) (hex : ExecRel rp r (.ok rp2)) :
    ∃ P' : AxiomPolicy, (∀ s, P s → P' s) ∧ ReplayInv ρ host P' rp2 := by
  generalize hx_eq : Exec.ok rp2 = x at hex
  cases hex with
  | name =>
    cases hx_eq
    exact ⟨P, fun _ h => h, ⟨hinv.thy_wf, hinv.pol_ge, hinv.policy_sound, hinv.types_ok, hinv.terms_ok, hinv.thms_ok, hinv.emitted_ok⟩⟩
  | tyvar _ =>
    cases hx_eq
    exact ⟨P, fun _ h => h, replayInv_putType hinv trivial⟩
  | @tyapp _ _ s args _ hargs =>
    cases hmk : mkType rp.kern.thy s args with
    | fail _ => simp [execTy, hmk] at hx_eq
    | ok ty =>
      simp only [execTy, hmk, Exec.ok.injEq] at hx_eq
      subst hx_eq
      exact ⟨P, fun _ h => h, replayInv_putType hinv (mkType_formed (replayInv_getTypes hinv hargs) hmk)⟩
  | @var _ _ s ty _ hty =>
    cases hx_eq
    exact ⟨P, fun _ h => h, replayInv_putTerm hinv (WTerm.mkVar ρ s ty) (replayInv_getType hinv hty)⟩
  | @const _ _ s ty _ hty =>
    cases hmk : mkConstAt rp.kern.thy s ty with
    | fail _ => simp [execTm, hmk] at hx_eq
    | ok tm =>
      simp only [execTm, hmk, Exec.ok.injEq] at hx_eq
      subst hx_eq
      have htf := replayInv_getType hinv hty
      have hcf := mkConstAt_formed htf hmk
      unfold mkConstAt at hmk
      cases hg : getConstType rp.kern.thy.ccs s with
      | none => simp [hg] at hmk
      | some g =>
        simp only [hg] at hmk
        cases hm : tyMatch g ty .nil with
        | fail => simp [hm] at hmk
        | ok _ =>
          simp only [hm, TR.ok.injEq] at hmk; subst hmk
          exact ⟨P, fun _ h => h, replayInv_putTerm hinv (WTerm.mkConst ρ s ty) hcf⟩
  | @comb _ _ f x tr hf hx hmk =>
    cases tr with
    | fail _ => simp [execTm] at hx_eq
    | ok tm =>
      simp only [execTm, Exec.ok.injEq] at hx_eq; subst hx_eq
      obtain ⟨⟨wf⟩, hff⟩ := replayInv_getTerm hinv hf
      obtain ⟨⟨wx⟩, hxf⟩ := replayInv_getTerm hinv hx
      unfold mkComb? at hmk
      simp only [wf.typeOf_eq] at hmk
      cases hdf : destFunTy wf.htype with
      | notFun => simp [hdf] at hmk
      | funParts d rr =>
        simp only [hdf, wx.typeOf_eq] at hmk
        cases hdom : tyEq d wx.htype with
        | no => simp [hdom] at hmk
        | yes =>
          simp only [hdom, Option.some.injEq, TR.ok.injEq] at hmk; subst hmk
          exact ⟨P, fun _ h => h, replayInv_putTerm hinv (WTerm.mkComb wf wx hdf hdom) ⟨hff, hxf⟩⟩
  | @abs _ _ v x hv hx =>
    cases v with
    | Const _ _ | Comb _ _ | Abs _ _ => simp [mkAbs, execTm] at hx_eq
    | Var n ty =>
      simp only [mkAbs, execTm, Exec.ok.injEq] at hx_eq; subst hx_eq
      obtain ⟨_, hvf⟩ := replayInv_getTerm hinv hv
      obtain ⟨⟨wx⟩, hxf⟩ := replayInv_getTerm hinv hx
      exact ⟨P, fun _ h => h, replayInv_putTerm hinv (WTerm.mkAbs n ty wx) ⟨hvf, hxf⟩⟩
  | @refl _ x th hx hr =>
    cases hx_eq
    obtain ⟨⟨wx⟩, hxf⟩ := replayInv_getTerm hinv hx
    obtain ⟨hwth, hdth⟩ := reflRule_sound (P := P) hinv.thy_wf hr wx hxf
    exact ⟨P, fun _ h => h, replayInv_putThm hinv hwth hdth⟩
  | @trans _ _ t1 t2 d1 d2 kr h1 h2 hr =>
    cases kr with
    | fail _ => simp [execKr] at hx_eq
    | ok th =>
      simp only [execKr, Exec.ok.injEq] at hx_eq; subst hx_eq
      obtain ⟨hw1, hd1⟩ := replayInv_getThm hinv h1
      obtain ⟨hw2, hd2⟩ := replayInv_getThm hinv h2
      obtain ⟨hwth, hdth⟩ := transRule_sound hinv.thy_wf hr hw1 hw2 hd1 hd2
      exact ⟨P, fun _ h => h, replayInv_putThm hinv hwth hdth⟩
  | @mkComb _ _ t1 t2 d1 d2 kr h1 h2 hr =>
    cases kr with
    | fail _ => simp [execKr] at hx_eq
    | ok th =>
      simp only [execKr, Exec.ok.injEq] at hx_eq; subst hx_eq
      obtain ⟨hw1, hd1⟩ := replayInv_getThm hinv h1
      obtain ⟨hw2, hd2⟩ := replayInv_getThm hinv h2
      obtain ⟨hwth, hdth⟩ := mkCombRule_sound hinv.thy_wf hr hw1 hw2 hd1 hd2
      exact ⟨P, fun _ h => h, replayInv_putThm hinv hwth hdth⟩
  | @eqMp _ _ t1 t2 d1 d2 kr h1 h2 hr =>
    cases kr with
    | fail _ => simp [execKr] at hx_eq
    | ok th =>
      simp only [execKr, Exec.ok.injEq] at hx_eq; subst hx_eq
      obtain ⟨hw1, hd1⟩ := replayInv_getThm hinv h1
      obtain ⟨hw2, hd2⟩ := replayInv_getThm hinv h2
      obtain ⟨hwth, hdth⟩ := eqMpRule_sound hinv.thy_wf hr hw1 hw2 hd1 hd2
      exact ⟨P, fun _ h => h, replayInv_putThm hinv hwth hdth⟩
  | @deductAntisym _ _ t1 t2 th d1 d2 h1 h2 hr =>
    cases hx_eq
    obtain ⟨hw1, hd1⟩ := replayInv_getThm hinv h1
    obtain ⟨hw2, hd2⟩ := replayInv_getThm hinv h2
    obtain ⟨hwth, hdth⟩ := deductAntisymRule_sound hinv.thy_wf hr hw1 hw2 hd1 hd2
    exact ⟨P, fun _ h => h, replayInv_putThm hinv hwth hdth⟩
  | @absRule _ _ v th d kr hv hth hr =>
    cases kr with
    | fail _ => simp [execKr] at hx_eq
    | ok th' =>
      simp only [execKr, Exec.ok.injEq] at hx_eq; subst hx_eq
      obtain ⟨_, hvf⟩ := replayInv_getTerm hinv hv
      obtain ⟨hw1, hd1⟩ := replayInv_getThm hinv hth
      obtain ⟨hwth, hdth⟩ := absRule_sound hinv.thy_wf hr hvf hw1 hd1
      exact ⟨P, fun _ h => h, replayInv_putThm hinv hwth hdth⟩
  | @beta _ x kr hx hr =>
    cases kr with
    | fail _ => simp [execKr] at hx_eq
    | ok th' =>
      simp only [execKr, Exec.ok.injEq] at hx_eq; subst hx_eq
      obtain ⟨⟨wx⟩, hxf⟩ := replayInv_getTerm hinv hx
      obtain ⟨hwth, hdth⟩ := betaRule_sound (P := P) hinv.thy_wf hr wx hxf
      exact ⟨P, fun _ h => h, replayInv_putThm hinv hwth hdth⟩
  | @assume _ x kr hx hr =>
    cases kr with
    | fail _ => simp [execKr] at hx_eq
    | ok th' =>
      simp only [execKr, Exec.ok.injEq] at hx_eq; subst hx_eq
      obtain ⟨⟨wx⟩, hxf⟩ := replayInv_getTerm hinv hx
      obtain ⟨hwth, hdth⟩ := assumeRule_sound (P := P) hr wx hxf
      exact ⟨P, fun _ h => h, replayInv_putThm hinv hwth hdth⟩
  | @instType _ _ theta th th2 d hps hth hr =>
    cases hx_eq
    obtain ⟨hw1, hd1⟩ := replayInv_getThm hinv hth
    obtain ⟨hwth, hdth⟩ := instTypeRule_sound hr (replayInv_getTyPairs hinv hps) hw1 hd1
    exact ⟨P, fun _ h => h, replayInv_putThm hinv hwth hdth⟩
  | @inst _ _ theta th d kr hps hth hr =>
    cases kr with
    | fail _ => simp [execKr] at hx_eq
    | ok th' =>
      simp only [execKr, Exec.ok.injEq] at hx_eq; subst hx_eq
      obtain ⟨hwt, hft⟩ := replayInv_getTmPairs hinv hps
      obtain ⟨hw1, hd1⟩ := replayInv_getThm hinv hth
      obtain ⟨hwth, hdth⟩ := instRule_sound hr hwt hft hw1 hd1
      exact ⟨P, fun _ h => h, replayInv_putThm hinv hwth hdth⟩
  | @newTypeOk _ _ s thy2 _ hnt =>
    cases hx_eq
    obtain ⟨hext, hw2, _, _⟩ := newType_sound hinv.thy_wf hnt
    exact ⟨P, fun _ h => h, replayInv_extendThy hinv hext hw2 (fun _ h => h) hinv.policy_sound⟩
  | newTypeFail _ _ => cases hx_eq
  | @newConstantOk _ _ s ty thy2 _ hty hnc =>
    cases hx_eq
    obtain ⟨hext, hw2, _, _⟩ := newConstant_sound hinv.thy_wf (replayInv_getType hinv hty) hnc
    exact ⟨P, fun _ h => h, replayInv_extendThy hinv hext hw2 (fun _ h => h) hinv.policy_sound⟩
  | newConstantFail _ _ _ => cases hx_eq
  | newAxiomFail _ _ => cases hx_eq
  | newAxiomSealed _ _ _ => cases hx_eq
  | @newAxiomOpen _ x thy2 th hx hna hpol =>
    cases hx_eq
    have hhost : host = .openPol := by
      have hle := hinv.pol_ge; rw [hpol] at hle
      cases host with
      | openPol => rfl
      | standard | sealed => simp [policyLe, policyRank, val] at hle
    subst hhost
    obtain ⟨⟨wx⟩, hxf⟩ := replayInv_getTerm hinv hx
    unfold newAxiom? at hna
    simp only [wx.typeOf_eq] at hna
    cases hb : tyEq wx.htype boolTy with
    | no => simp [hb] at hna
    | yes =>
      simp only [hb, Option.some.injEq, ThyThmR.ok.injEq] at hna
      obtain ⟨rfl, rfl⟩ := hna
      have hwb : wx.htype = boolTy := (tyEq_eq_yes_iff _ _).mp hb
      let seq : OpenTheory.Sequent := ⟨∅, wx.canon⟩
      let P' : AxiomPolicy := fun s => P s ∨ s = seq
      have hps : ∀ s, P' s → AdmittedSource ρ .openPol s := by
        rintro s (hp | rfl)
        · exact hinv.policy_sound s hp
        · exact .axiomOpen x seq rfl (by simp [toOTSequent?, wx.canonOf?_eq, toHypFinset, seq])
      let thy_new : Thy := ⟨rp.kern.thy.tcs, rp.kern.thy.ccs, .cons ⟨.tmnil, x⟩ rp.kern.thy.axioms, rp.kern.thy.defs⟩
      have hext : ThyExtends rp.kern.thy thy_new := ⟨fun _ _ h => h, fun _ _ h => h⟩
      have hwf_thy : ThyWellFormed thy_new :=
        ⟨hinv.thy_wf.boolDecl, hinv.thy_wf.funDecl, hinv.thy_wf.eqDecl,
         fun m g hg => (hinv.thy_wf.constsFormed m g hg).mono hext⟩
      have hinv1 := replayInv_extendThy (st2 := rp.kern.std) hinv hext hwf_thy (fun _ h => Or.inl h) hps
      have hwth : WThm ρ thy_new ⟨.tmnil, x⟩ :=
        wthm_mk (fun _ h => by simp [tmsToList] at h) (by simp [SortedAlpha, tmsToList])
          (fun _ h => by simp [tmsToList] at h) wx hwb (hxf.mono hext)
      have hdth := derivesThm_of_axiom (P := P') wx hwb (Or.inr rfl)
      exact ⟨P', fun _ h => Or.inl h, replayInv_putThm hinv1 hwth hdth⟩
  | @newAxiomStandardOk _ x thy2 th hx hna hpol hstd =>
    cases hx_eq
    have hhost : host = .openPol ∨ host = .standard := by
      have hle := hinv.pol_ge; rw [hpol] at hle
      cases host with
      | openPol => exact Or.inl rfl
      | standard => exact Or.inr rfl
      | sealed => simp [policyLe, policyRank, val] at hle
    obtain ⟨⟨wx⟩, hxf⟩ := replayInv_getTerm hinv hx
    unfold newAxiom? at hna
    simp only [wx.typeOf_eq] at hna
    cases hb : tyEq wx.htype boolTy with
    | no => simp [hb] at hna
    | yes =>
      simp only [hb, Option.some.injEq, ThyThmR.ok.injEq] at hna
      obtain ⟨rfl, rfl⟩ := hna
      have hwb : wx.htype = boolTy := (tyEq_eq_yes_iff _ _).mp hb
      let seq : OpenTheory.Sequent := ⟨∅, wx.canon⟩
      let P' : AxiomPolicy := fun s => P s ∨ s = seq
      have hseq_eq : toOTSequent? ρ ⟨.tmnil, x⟩ = some seq := by
        simp [toOTSequent?, wx.canonOf?_eq, toHypFinset, seq]
      have hps : ∀ s, P' s → AdmittedSource ρ host s := by
        rintro s (hp | rfl)
        · exact hinv.policy_sound s hp
        · rcases hhost with rfl | rfl
          · exact .axiomStandardUnderOpen rp.kern.std x seq hstd rfl hseq_eq
          · exact .axiomStandard rp.kern.std x seq hstd rfl hseq_eq
      let thy_new : Thy := ⟨rp.kern.thy.tcs, rp.kern.thy.ccs, .cons ⟨.tmnil, x⟩ rp.kern.thy.axioms, rp.kern.thy.defs⟩
      have hext : ThyExtends rp.kern.thy thy_new := ⟨fun _ _ h => h, fun _ _ h => h⟩
      have hwf_thy : ThyWellFormed thy_new :=
        ⟨hinv.thy_wf.boolDecl, hinv.thy_wf.funDecl, hinv.thy_wf.eqDecl,
         fun m g hg => (hinv.thy_wf.constsFormed m g hg).mono hext⟩
      have hinv1 := replayInv_extendThy (st2 := rp.kern.std) hinv hext hwf_thy (fun _ h => Or.inl h) hps
      have hwth : WThm ρ thy_new ⟨.tmnil, x⟩ :=
        wthm_mk (fun _ h => by simp [tmsToList] at h) (by simp [SortedAlpha, tmsToList])
          (fun _ h => by simp [tmsToList] at h) wx hwb (hxf.mono hext)
      have hdth := derivesThm_of_axiom (P := P') wx hwb (Or.inr rfl)
      exact ⟨P', fun _ h => Or.inl h, replayInv_putThm hinv1 hwth hdth⟩
  | newAxiomStandardFail _ _ _ _ => cases hx_eq
  | @newDefinitionOk _ x thy2 th hx hnd =>
    cases hx_eq
    obtain ⟨⟨wx⟩, hxf⟩ := replayInv_getTerm hinv hx
    unfold newBasicDefinition? at hnd
    cases hsp : splitEq x with
    | noEqn => simp [hsp] at hnd
    | eqn op l r =>
      simp only [hsp] at hnd
      cases l with
      | Const _ _ | Comb _ _ | Abs _ _ => simp at hnd
      | Var n ty =>
        cases hfr : freesin .tmnil r with
        | no => simp [hfr] at hnd
        | yes =>
          simp only [hfr] at hnd
          cases hsub : tySubset (typeVarsInTerm r) (tyvars ty) with
          | no => simp [hsub] at hnd
          | yes =>
            simp only [hsub] at hnd
            cases hnc : newConstant rp.kern.thy n ty with
            | fail _ => simp [hnc] at hnd
            | ok thy1 =>
              simp only [hnc] at hnd
              cases hsafe : safeMkEq? (.Const n ty) r with
              | none => simp [hsafe] at hnd
              | some e =>
                simp only [hsafe, Option.some.injEq, ThyThmR.ok.injEq] at hnd
                obtain ⟨rfl, rfl⟩ := hnd
                obtain ⟨eqTy, rfl, rfl⟩ := splitEq_eq_eqn_iff.mp hsp
                obtain ⟨wl, wr, hlr, _, _⟩ := wx.destEq (formedTerm_eqConst_shape hinv.thy_wf hxf.1.1)
                have hwl_ty : wl.htype = ty := Option.some.inj wl.typeOf_eq.symm
                have hty_r : ty = wr.htype := hwl_ty.symm.trans hlr
                obtain ⟨hext1, hw1, _, hget1⟩ := newConstant_sound hinv.thy_wf hxf.1.2 hnc
                let thy_new : Thy := ⟨thy1.tcs, thy1.ccs, thy1.axioms, .cons ⟨.tmnil, e⟩ thy1.defs⟩
                have hext12 : ThyExtends thy1 thy_new := ⟨fun _ _ h => h, fun _ _ h => h⟩
                have hext2 : ThyExtends rp.kern.thy thy_new := hext1.trans hext12
                have hw2 : ThyWellFormed thy_new :=
                  ⟨hw1.boolDecl, hw1.funDecl, hw1.eqDecl, fun m g hg => (hw1.constsFormed m g hg).mono hext12⟩
                let hwc : WTerm ρ (.Const n ty) := WTerm.mkConst ρ n ty
                have he_eq := safeMkEq_eq_mkSafeEq hwc wr hsafe
                let we : WTerm ρ e := he_eq ▸ WTerm.mkSafeEq hwc wr hty_r
                have hwe_bool : we.htype = boolTy := by subst he_eq; rfl
                have hcf_n : FormedTermInThy thy_new (.Const n ty) := by
                  refine ⟨(hxf.1.2 : FormedTyInThy rp.kern.thy ty).mono hext2, ty, .nil, hget1, ?_⟩
                  have hts : ∀ t : HTy, typeSubst .nil t = t := fun t =>
                    toOTTy_injective ρ _ _ (by rw [toOTTy_typeSubst]; simp [toOTTyPairs, SourceSubstitution.apply_type, typeAction_nil])
                  exact hts ty
                have hfe : FormedTermInThy thy_new e :=
                  formedTerm_safeMkEq hw2 hcf_n (hxf.2.mono hext2) hsafe
                let seq : OpenTheory.Sequent := ⟨∅, we.canon⟩
                let P' : AxiomPolicy := fun s => P s ∨ s = seq
                have hseq_eq : toOTSequent? ρ ⟨.tmnil, e⟩ = some seq := by
                  simp [toOTSequent?, we.canonOf?_eq, toHypFinset, seq]
                have hps : ∀ s, P' s → AdmittedSource ρ host s := by
                  rintro s (hp | rfl)
                  · exact hinv.policy_sound s hp
                  · exact .constantDef host n ty r e seq hfr hsub hsafe rfl hseq_eq
                have hinv1 := replayInv_extendThy
                  (st2 := stdAfterNewDefinition rp.kern.std (.Comb (.Comb (.Const nmEq eqTy) (.Var n ty)) r))
                  hinv hext2 hw2 (fun _ h => Or.inl h) hps
                have hwth : WThm ρ thy_new ⟨.tmnil, e⟩ :=
                  wthm_mk (fun _ h => by simp [tmsToList] at h) (by simp [SortedAlpha, tmsToList])
                    (fun _ h => by simp [tmsToList] at h) we hwe_bool hfe
                have hdth := derivesThm_of_axiom (P := P') we hwe_bool (Or.inr rfl)
                exact ⟨P', fun _ h => Or.inl h, replayInv_putThm hinv1 hwth hdth⟩
  | newDefinitionFail _ _ => cases hx_eq
  | @newTypedefOk _ _ _ _ tn an rn th t1 t2 d thy2 _ _ _ hth hntd =>
    cases hx_eq
    obtain ⟨hwth, _⟩ := replayInv_getThm hinv hth
    unfold newBasicTypeDefinition? at hntd
    cases hcan : flOr (canGetConst rp.kern.thy.ccs an) (canGetConst rp.kern.thy.ccs rn) with
    | yes => simp [hcan] at hntd
    | no =>
      simp only [hcan] at hntd
      cases hasl : th.asl with
      | tmcons _ _ => simp [hasl] at hntd
      | tmnil =>
        simp only [hasl] at hntd
        cases hc : th.concl with
        | Var _ _ | Const _ _ | Abs _ _ => simp [hc] at hntd
        | Comb p x =>
          simp only [hc] at hntd
          cases hfr : freesin .tmnil p with
          | no => simp [hfr] at hntd
          | yes =>
            simp only [hfr] at hntd
            set stvs := tySort (typeVarsInTerm p)
            set k := tyLength stvs
            cases hnt : newType rp.kern.thy tn k with
            | fail _ => simp [hnt] at hntd
            | ok thy1 =>
              simp only [hnt] at hntd
              cases htx : typeOf? x with
              | none => simp [htx] at hntd
              | some rty =>
                simp only [htx] at hntd
                set aty' : HTy := .Tyapp tn stvs
                set absty := mkFunTy rty aty'
                cases hnc1 : newConstant thy1 an absty with
                | fail _ => simp [hnc1] at hntd
                | ok thy2' =>
                  simp only [hnc1] at hntd
                  set repty := mkFunTy aty' rty
                  cases hnc2 : newConstant thy2' rn repty with
                  | fail _ => simp [hnc2] at hntd
                  | ok thy3 =>
                    simp only [hnc2] at hntd
                    set absTm : HTerm := .Const an absty
                    set repTm : HTerm := .Const rn repty
                    set va : HTerm := .Var nmSmallA aty'
                    set vr : HTerm := .Var nmSmallR rty
                    cases he1 : safeMkEq? (.Comb absTm (.Comb repTm va)) va with
                    | none => simp [he1] at hntd
                    | some e1 =>
                      simp only [he1] at hntd
                      cases hinner : safeMkEq? (.Comb repTm (.Comb absTm vr)) vr with
                      | none => simp [hinner] at hntd
                      | some inner =>
                        simp only [hinner] at hntd
                        cases he2 : safeMkEq? (.Comb p vr) inner with
                        | none => simp [he2] at hntd
                        | some e2 =>
                          simp only [he2, Option.some.injEq, TydefR.ok.injEq] at hntd
                          obtain ⟨rfl, rfl, rfl⟩ := hntd
                          rcases th with ⟨asl', concl'⟩
                          dsimp only at hasl hc
                          subst hasl; subst hc
                          have hpxf : FormedTermInThy rp.kern.thy (.Comb p x) := hwth.concl_formed
                          obtain ⟨wpx⟩ := hwth.concl_wt
                          have hpx_bool : wpx.htype = boolTy := hwth.concl_bool wpx
                          obtain ⟨wp, wx, dp, rp_ty, hpfun, hdp, hrp, _⟩ := wpx.destComb
                          have hrty_eq : wx.htype = rty := wterm_typeOf_eq wx htx
                          have hwp_ty : wp.htype = mkFunTy rty boolTy := by
                            rw [destFunTy_eq_funParts_iff.mp hpfun, hdp, hrty_eq, hrp, hpx_bool]
                          obtain ⟨hext1, hw1, _, hget_tn⟩ := newType_sound hinv.thy_wf hnt
                          have hstvs_f : FormedTysInThy thy1 stvs :=
                            formedTys_of_only_tyvar stvs (fun t ht => typeVarsInTerm_only_var p t ((mem_tysToList_tySort t _).mp ht))
                          have haty_f : FormedTyInThy thy1 aty' := ⟨⟨k, hget_tn, tyLength_val stvs⟩, hstvs_f⟩
                          have hrty_f : FormedTyInThy thy1 rty := (formedTy_typeOf? hinv.thy_wf hpxf.2 htx).mono hext1
                          have habsty_f : FormedTyInThy thy1 absty := formedTy_mkFunTy hw1 hrty_f haty_f
                          obtain ⟨hext2, hw2, _, hget_an⟩ := newConstant_sound hw1 habsty_f hnc1
                          have hrepty_f : FormedTyInThy thy2' repty :=
                            formedTy_mkFunTy hw2 (haty_f.mono hext2) (hrty_f.mono hext2)
                          obtain ⟨hext3, hw3, _, hget_rn⟩ := newConstant_sound hw2 hrepty_f hnc2
                          have hext13 : ThyExtends rp.kern.thy thy3 := hext1.trans (hext2.trans hext3)
                          have hts_nil : ∀ t : HTy, typeSubst .nil t = t := fun t =>
                            toOTTy_injective ρ _ _ (by rw [toOTTy_typeSubst]; simp [toOTTyPairs, SourceSubstitution.apply_type, typeAction_nil])
                          have habs_f : FormedTermInThy thy3 absTm :=
                            ⟨habsty_f.mono (hext2.trans hext3), absty, .nil, hext3.2 _ _ hget_an, hts_nil absty⟩
                          have hrep_f : FormedTermInThy thy3 repTm :=
                            ⟨hrepty_f.mono hext3, repty, .nil, hget_rn, hts_nil repty⟩
                          have hva_f : FormedTermInThy thy3 va := haty_f.mono (hext2.trans hext3)
                          have hvr_f : FormedTermInThy thy3 vr := hrty_f.mono (hext2.trans hext3)
                          have hfe1 : FormedTermInThy thy3 e1 :=
                            formedTerm_safeMkEq hw3 (l := .Comb absTm (.Comb repTm va)) (r := va)
                              ⟨habs_f, ⟨hrep_f, hva_f⟩⟩ hva_f he1
                          have hfinner : FormedTermInThy thy3 inner :=
                            formedTerm_safeMkEq hw3 (l := .Comb repTm (.Comb absTm vr)) (r := vr)
                              ⟨hrep_f, ⟨habs_f, hvr_f⟩⟩ hvr_f hinner
                          have hfe2 : FormedTermInThy thy3 e2 :=
                            formedTerm_safeMkEq hw3 (l := .Comb p vr) (r := inner)
                              ⟨hpxf.1.mono hext13, hvr_f⟩ hfinner he2
                          let wabs := WTerm.mkConst ρ an absty
                          let wrep := WTerm.mkConst ρ rn repty
                          let wva := WTerm.mkVar ρ nmSmallA aty'
                          let wvr := WTerm.mkVar ρ nmSmallR rty
                          let wrepa := WTerm.mkComb wrep wva (destFunTy_eq_funParts_iff.mpr rfl) (tyEq_refl _)
                          let wabsrepa := WTerm.mkComb wabs wrepa (destFunTy_eq_funParts_iff.mpr rfl) (tyEq_refl _)
                          have he1_eq := safeMkEq_eq_mkSafeEq wabsrepa wva he1
                          let we1 : WTerm ρ e1 := he1_eq ▸ WTerm.mkSafeEq wabsrepa wva rfl
                          have hwe1_bool : we1.htype = boolTy := by subst he1_eq; rfl
                          let wabsr := WTerm.mkComb wabs wvr (destFunTy_eq_funParts_iff.mpr rfl) (tyEq_refl _)
                          let wrepabsr := WTerm.mkComb wrep wabsr (destFunTy_eq_funParts_iff.mpr rfl) (tyEq_refl _)
                          have hinner_eq := safeMkEq_eq_mkSafeEq wrepabsr wvr hinner
                          let winner : WTerm ρ inner := hinner_eq ▸ WTerm.mkSafeEq wrepabsr wvr rfl
                          have hwinner_bool : winner.htype = boolTy := by subst hinner_eq; rfl
                          let wpr := WTerm.mkComb wp wvr (destFunTy_eq_funParts_iff.mpr hwp_ty) (tyEq_refl _)
                          have he2_eq := safeMkEq_eq_mkSafeEq wpr winner he2
                          let we2 : WTerm ρ e2 := he2_eq ▸ WTerm.mkSafeEq wpr winner hwinner_bool.symm
                          have hwe2_bool : we2.htype = boolTy := by subst he2_eq; rfl
                          let seq1 : OpenTheory.Sequent := ⟨∅, we1.canon⟩
                          let seq2 : OpenTheory.Sequent := ⟨∅, we2.canon⟩
                          let P' : AxiomPolicy := fun s => P s ∨ s = seq1 ∨ s = seq2
                          have hseq1_eq : toOTSequent? ρ ⟨.tmnil, e1⟩ = some seq1 := by
                            simp [toOTSequent?, we1.canonOf?_eq, toHypFinset, seq1]
                          have hseq2_eq : toOTSequent? ρ ⟨.tmnil, e2⟩ = some seq2 := by
                            simp [toOTSequent?, we2.canonOf?_eq, toHypFinset, seq2]
                          have hps : ∀ s, P' s → AdmittedSource ρ host s := by
                            rintro s (hp | rfl | rfl)
                            · exact hinv.policy_sound s hp
                            · exact .typeDefAbsRep host tn an rn p x e1 rty seq1 hfr htx he1 rfl hseq1_eq
                            · exact .typeDefRepAbs host tn an rn p x inner e2 rty seq2 hfr htx hinner he2 rfl hseq2_eq
                          have hinv1 := replayInv_extendThy (st2 := rp.kern.std) hinv hext13 hw3 (fun _ h => Or.inl h) hps
                          have hwt1 : WThm ρ thy3 ⟨.tmnil, e1⟩ :=
                            wthm_mk (fun _ h => by simp [tmsToList] at h) (by simp [SortedAlpha, tmsToList])
                              (fun _ h => by simp [tmsToList] at h) we1 hwe1_bool hfe1
                          have hwt2 : WThm ρ thy3 ⟨.tmnil, e2⟩ :=
                            wthm_mk (fun _ h => by simp [tmsToList] at h) (by simp [SortedAlpha, tmsToList])
                              (fun _ h => by simp [tmsToList] at h) we2 hwe2_bool hfe2
                          have hdt1 := derivesThm_of_axiom (P := P') we1 hwe1_bool (Or.inr (Or.inl rfl))
                          have hdt2 := derivesThm_of_axiom (P := P') we2 hwe2_bool (Or.inr (Or.inr rfl))
                          exact ⟨P', fun _ h => Or.inl h, replayInv_putThm (replayInv_putThm hinv1 hwt1 hdt1) hwt2 hdt2⟩
  | newTypedefFail _ _ _ _ _ => cases hx_eq
  | newTypedefPartial _ _ _ _ _ => cases hx_eq
  | policyBad _ => cases hx_eq
  | @policyTighten u p _ _ hgt =>
    cases hx_eq
    have hle_p : policyLe rp.kern.pol p := by
      cases hp0 : rp.kern.pol <;> cases p <;> rw [hp0] at hgt
      all_goals first
        | exact absurd hgt (by decide)
        | exact (by unfold policyLe; decide)
    exact ⟨P, fun _ h => h, ⟨hinv.thy_wf, policyLe_trans hinv.pol_ge hle_p, hinv.policy_sound, hinv.types_ok, hinv.terms_ok, hinv.thms_ok, hinv.emitted_ok⟩⟩
  | policyKeep _ _ _ =>
    cases hx_eq
    exact ⟨P, fun _ h => h, hinv⟩
  | expect _ _ _ =>
    unfold execCheck at hx_eq; split at hx_eq <;> cases hx_eq
    exact ⟨P, fun _ h => h, hinv⟩
  | expectAlpha _ _ _ =>
    unfold execCheck at hx_eq; split at hx_eq <;> cases hx_eq
    exact ⟨P, fun _ h => h, hinv⟩
  | expectAxioms _ =>
    unfold execCheck at hx_eq; split at hx_eq <;> cases hx_eq
    exact ⟨P, fun _ h => h, hinv⟩
  | expectRefused =>
    unfold execCheck at hx_eq; split at hx_eq <;> cases hx_eq
    exact ⟨P, fun _ h => h, hinv⟩
  | label _ =>
    cases hx_eq
    exact ⟨P, fun _ h => h, ⟨hinv.thy_wf, hinv.pol_ge, hinv.policy_sound, hinv.types_ok, hinv.terms_ok, hinv.thms_ok, hinv.emitted_ok⟩⟩
  | @emit h th d hth =>
    cases hx_eq
    obtain ⟨hwth, hdth⟩ := replayInv_getThm hinv hth
    refine ⟨P, fun _ h => h, ⟨hinv.thy_wf, hinv.pol_ge, hinv.policy_sound, hinv.types_ok, hinv.terms_ok, hinv.thms_ok, ?_⟩⟩
    intro t hm
    simp only [thmsToList, List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact ⟨hwth, hdth⟩
    · exact hinv.emitted_ok t hm
  | @dropType i =>
    cases hx_eq
    refine ⟨P, fun _ h => h, ⟨hinv.thy_wf, hinv.pol_ge, hinv.policy_sound, ?_, hinv.terms_ok, hinv.thms_ok, hinv.emitted_ok⟩⟩
    intro j ty hj
    simp only [tableGet_tableSet] at hj
    split at hj
    · cases hj
    · exact hinv.types_ok j ty hj
  | @dropTerm i =>
    cases hx_eq
    refine ⟨P, fun _ h => h, ⟨hinv.thy_wf, hinv.pol_ge, hinv.policy_sound, hinv.types_ok, ?_, hinv.thms_ok, hinv.emitted_ok⟩⟩
    intro j tm hj
    simp only [tableGet_tableSet] at hj
    split at hj
    · cases hj
    · exact hinv.terms_ok j tm hj
  | @dropThm i =>
    cases hx_eq
    refine ⟨P, fun _ h => h, ⟨hinv.thy_wf, hinv.pol_ge, hinv.policy_sound, hinv.types_ok, hinv.terms_ok, ?_, hinv.emitted_ok⟩⟩
    intro j th d hj
    simp only [tableGet_tableSet] at hj
    split at hj
    · cases hj
    · exact hinv.thms_ok j th d hj

private theorem replayInv_commitOk {ρ : SymEnv} {host : Policy} {P : AxiomPolicy} {rp : Replay}
    (hinv : ReplayInv ρ host P rp) : ReplayInv ρ host P (commitOk rp) :=
  ⟨hinv.thy_wf, hinv.pol_ge, hinv.policy_sound, hinv.types_ok, hinv.terms_ok, hinv.thms_ok, hinv.emitted_ok⟩

private theorem replayInv_commitFailed {ρ : SymEnv} {host : Policy} {P : AxiomPolicy} {rp : Replay}
    (hinv : ReplayInv ρ host P rp) (o : Out) (lr2 : Flag) :
    ReplayInv ρ host P (commitFailed rp o lr2) := by
  cases o with
  | none =>
    exact ⟨hinv.thy_wf, hinv.pol_ge, hinv.policy_sound, hinv.types_ok, hinv.terms_ok, hinv.thms_ok, hinv.emitted_ok⟩
  | type =>
    refine ⟨hinv.thy_wf, hinv.pol_ge, hinv.policy_sound, ?_, hinv.terms_ok, hinv.thms_ok, hinv.emitted_ok⟩
    intro i ty h; simp only [commitFailed, putFailed, tableGet_tablePut] at h
    split at h
    · cases h
    · exact hinv.types_ok i ty h
  | term =>
    refine ⟨hinv.thy_wf, hinv.pol_ge, hinv.policy_sound, hinv.types_ok, ?_, hinv.thms_ok, hinv.emitted_ok⟩
    intro i tm h; simp only [commitFailed, putFailed, tableGet_tablePut] at h
    split at h
    · cases h
    · exact hinv.terms_ok i tm h
  | thm =>
    refine ⟨hinv.thy_wf, hinv.pol_ge, hinv.policy_sound, hinv.types_ok, hinv.terms_ok, ?_, hinv.emitted_ok⟩
    intro i th d h; simp only [commitFailed, putFailed, tableGet_tablePut] at h
    split at h
    · cases h
    · exact hinv.thms_ok i th d h
  | thm2 =>
    refine ⟨hinv.thy_wf, hinv.pol_ge, hinv.policy_sound, hinv.types_ok, hinv.terms_ok, ?_, hinv.emitted_ok⟩
    intro i th d h; simp only [commitFailed, putFailed, tableGet_tablePut] at h
    split at h
    · cases h
    · split at h
      · cases h
      · exact hinv.thms_ok i th d h

private theorem stepRel_continue_preserves {ρ : SymEnv} {host : Policy} {P : AxiomPolicy}
    {rp rp2 : Replay} {r : Record}
    (hinv : ReplayInv ρ host P rp) (hs : StepRel rp r (.continue rp2)) :
    ∃ P' : AxiomPolicy, (∀ s, P s → P' s) ∧ ReplayInv ρ host P' rp2 := by
  cases hs with
  | depfail _ => exact ⟨P, fun _ h => h, replayInv_commitFailed hinv _ _⟩
  | ok _ hex =>
    obtain ⟨P', hsub, hinv'⟩ := execRel_ok_preserves hinv hex
    exact ⟨P', hsub, replayInv_commitOk hinv'⟩
  | refusedProbe _ _ _ => exact ⟨P, fun _ h => h, replayInv_commitFailed hinv _ _⟩
  | checkFailedProbe _ _ _ => exact ⟨P, fun _ h => h, replayInv_commitFailed hinv _ _⟩

private theorem runRel_accepted_preserves {ρ : SymEnv} {host : Policy} {P : AxiomPolicy}
    {rp : Replay} {rs : Records} {t : Terminal} {nr : BNat} {emitted : Thms}
    (hinv : ReplayInv ρ host P rp) (hrun : RunRel rp rs t (.accepted nr emitted)) :
    ∃ (P' : AxiomPolicy) (finalThy : Thy),
      (∀ s, P' s → AdmittedSource ρ host s) ∧
      ∀ th ∈ thmsToList emitted, WThm ρ finalThy th ∧ DerivesThm P' ρ th := by
  generalize hv : Verdict.accepted nr emitted = v at hrun
  induction hrun generalizing P with
  | @nilOk rp' =>
    unfold finish at hv
    cases hord : ordIsEq (cmpNat rp'.book.nfailed .nz) with
    | no => rw [hord] at hv; cases hv
    | yes =>
      rw [hord] at hv; cases hv
      refine ⟨P, rp'.kern.thy, hinv.policy_sound, ?_⟩
      intro th hm
      rw [thmsToList_thmsRev, thmsToList, List.append_nil, List.mem_reverse] at hm
      exact hinv.emitted_ok th hm
  | nilMalformed => cases hv
  | consContinue hstep _ ih =>
    obtain ⟨P1, _, hinv1⟩ := stepRel_continue_preserves hinv hstep
    exact ih hinv1 hv
  | consStop hstep =>
    cases hstep <;> cases hv

/-- **Headline Theorem 1 (`holModule_check_derives_rule`):**
For every symbol environment `ρ`, every host policy `host`, and every HOLR v1 stream accepted by
`HOLLightKernel.module`'s `hl:check`, there exists an explicit `AxiomPolicy` `P` strictly bounded by
`AdmittedSource ρ host` (under `host = .sealed`, zero `NEW_AXIOM`s — strictly constant and type
definitions only) such that every emitted theorem derives in `Mettapedia.Languages.HOLLight.Rule P`
and therefore in the shared OpenTheory kernel `PolicyPrimitiveRule P` via `HOLLight.derives_shared`. -/
theorem holModule_check_derives_rule (ρ : SymEnv) (host : Policy) (decoded : Decoded)
    {nr : BNat} {emitted : Thms}
    (hchk : CheckRel host decoded (.accepted nr emitted)) :
    ∃ (P : AxiomPolicy) (finalThy : Thy),
      (∀ s, P s → AdmittedSource ρ host s) ∧
      ∀ th ∈ thmsToList emitted,
        WThm ρ finalThy th ∧
        ∃ T : OpenTheory.Theorem,
          toOTSequent? ρ th = some T.sequent ∧
          Mettapedia.Logic.Derives (HOLLight.Rule P) T ∧
          Mettapedia.Logic.Derives (PolicyPrimitiveRule P) T := by
  cases hchk with
  | ok hrun =>
    rename_i pol mode rs t
    have hinit : ReplayInv ρ host emptyAxiomPolicy (initialReplay (policyMax host pol) mode) :=
      { thy_wf := initialTheory_wellFormed
        pol_ge := policyLe_policyMax_left host pol
        policy_sound := fun _ h => False.elim h
        types_ok := fun _ _ h => by simp [initialReplay, emptyTable, tableGet, trieGet] at h
        terms_ok := fun _ _ h => by simp [initialReplay, emptyTable, tableGet, trieGet] at h
        thms_ok := fun _ _ _ h => by simp [initialReplay, emptyTable, tableGet, trieGet] at h
        emitted_ok := fun _ h => by simp [initialReplay, thmsToList] at h }
    obtain ⟨P, finalThy, hps, hem⟩ := runRel_accepted_preserves hinit hrun
    refine ⟨P, finalThy, hps, fun th hm => ?_⟩
    obtain ⟨hwth, T, hseq, hder⟩ := hem th hm
    exact ⟨hwth, T, hseq, hder, HOLLight.derives_shared P hder⟩

/-! ## Section 5: Unrestricted Sealed Soundness, Constructed Full-Domain Models, and Non-Emission of Falsity -/

open Mettapedia.Languages.HOLLight.UniversalDefinitionHistory
open Mettapedia.Languages.HOLLight.UniversalDefinitionModels
open Mettapedia.Languages.HOLLight.DefinitionModelFamily
open Mettapedia.Languages.HOLLight.ModelInterpretation
open Mettapedia.Languages.HOLLight.DefinitionSchemaClosure
open Mettapedia.Languages.HOLLight.DefinitionSchemaInstances
open Mettapedia.Languages.HOLLight.DefinitionSchemaSubstitution

/-- Canonical OpenTheory printed name assigned to every module type operator and constant. -/
def expectedTypeOpName (n : Str) : OpenTheory.Name :=
  if n = nmBool then .global "bool"
  else if n = nmFun then .global "->"
  else holUserName n

def expectedConstName (n : Str) : OpenTheory.Name :=
  if n = nmEq then .global "=" else holUserName n

private theorem nmFun_ne_nmBool : nmFun ≠ nmBool := by decide

theorem expectedTypeOpName_injective : Function.Injective expectedTypeOpName := by
  intro a b h
  unfold expectedTypeOpName at h
  by_cases ha1 : a = nmBool
  · by_cases hb1 : b = nmBool
    · exact ha1.trans hb1.symm
    · by_cases hb2 : b = nmFun
      · simp only [ha1, hb2, nmFun_ne_nmBool, ↓reduceIte] at h
        exact absurd h (by decide)
      · simp only [ha1, hb1, hb2, ↓reduceIte] at h
        exact False.elim (holUserName_ne_global b "bool" h.symm)
  · by_cases ha2 : a = nmFun
    · by_cases hb1 : b = nmBool
      · simp only [ha2, hb1, nmFun_ne_nmBool, ↓reduceIte] at h
        exact absurd h (by decide)
      · by_cases hb2 : b = nmFun
        · exact ha2.trans hb2.symm
        · simp only [ha2, hb1, hb2, nmFun_ne_nmBool, ↓reduceIte] at h
          exact False.elim (holUserName_ne_global b "->" h.symm)
    · by_cases hb1 : b = nmBool
      · simp only [ha1, ha2, hb1, ↓reduceIte] at h
        exact False.elim (holUserName_ne_global a "bool" h)
      · by_cases hb2 : b = nmFun
        · simp only [ha1, ha2, hb2, nmFun_ne_nmBool, ↓reduceIte] at h
          exact False.elim (holUserName_ne_global a "->" h)
        · simp only [ha1, ha2, hb1, hb2, ↓reduceIte] at h
          exact holUserName_injective h

theorem expectedConstName_injective : Function.Injective expectedConstName := by
  intro a b h
  unfold expectedConstName at h
  by_cases ha : a = nmEq
  · by_cases hb : b = nmEq
    · exact ha.trans hb.symm
    · simp only [ha, hb, ↓reduceIte] at h
      exact False.elim (holUserName_ne_global b "=" h.symm)
  · by_cases hb : b = nmEq
    · simp only [ha, hb, ↓reduceIte] at h
      exact False.elim (holUserName_ne_global a "=" h)
    · simp only [ha, hb, ↓reduceIte] at h
      exact holUserName_injective h

/-- A `SymEnv` is name-aligned when its printed names match `expectedTypeOpName`/`expectedConstName`,
regardless of definition provenance. -/
structure SymEnvNameAligned (ρ : SymEnv) : Prop where
  typeOp_name : ∀ n, operatorName (ρ.typeOp n) = expectedTypeOpName n
  const_name : ∀ n, constantName (ρ.constSym n) = expectedConstName n

theorem symEnv_base_nameAligned : SymEnvNameAligned SymEnv.base where
  typeOp_name n := by
    unfold SymEnv.base expectedTypeOpName
    by_cases h1 : n = nmBool
    · simp [h1, operatorName, OpenTheory.TypeOp.bool]
    · by_cases h2 : n = nmFun
      · simp [h2, nmFun_ne_nmBool, operatorName, OpenTheory.TypeOp.function]
      · simp [h1, h2, operatorName]
  const_name n := by
    unfold SymEnv.base expectedConstName
    by_cases h : n = nmEq
    · simp [h, constantName, OpenTheory.Const.equality]
    · simp [h, constantName]

/-- Update `ρ` at a non-equality constant name `n` with provenance-bearing `c`. -/
def symEnvUpdateConst (ρ : SymEnv) (hal : SymEnvNameAligned ρ) (n : Str) (hne : n ≠ nmEq)
    (c : OpenTheory.Const) (hcn : constantName c = holUserName n) : SymEnv where
  typeOp := ρ.typeOp
  constSym m := if m = n then c else ρ.constSym m
  bool_eq := ρ.bool_eq
  fun_eq := ρ.fun_eq
  eq_eq := by simp [Ne.symm hne, ρ.eq_eq]
  typeOp_inj := ρ.typeOp_inj
  constSym_inj := by
    intro a b h
    have hname : expectedConstName a = expectedConstName b := by
      have hn : constantName (if a = n then c else ρ.constSym a) =
          constantName (if b = n then c else ρ.constSym b) := congrArg constantName h
      have hside : ∀ m, constantName (if m = n then c else ρ.constSym m) = expectedConstName m := by
        intro m
        by_cases hm : m = n
        · subst hm; simp [hcn, expectedConstName, hne]
        · simp [hm, hal.const_name m]
      rw [hside a, hside b] at hn
      exact hn
    exact expectedConstName_injective hname

theorem symEnvUpdateConst_nameAligned (ρ : SymEnv) (hal : SymEnvNameAligned ρ) (n : Str) (hne : n ≠ nmEq)
    (c : OpenTheory.Const) (hcn : constantName c = holUserName n) :
    SymEnvNameAligned (symEnvUpdateConst ρ hal n hne c hcn) where
  typeOp_name := hal.typeOp_name
  const_name m := by
    unfold symEnvUpdateConst
    by_cases hm : m = n
    · subst hm; simp [hcn, expectedConstName, hne]
    · simp [hm, hal.const_name m]

/-- Update `ρ` at a non-primitive type operator name `n` with provenance-bearing `op`. -/
def symEnvUpdateTypeOp (ρ : SymEnv) (hal : SymEnvNameAligned ρ) (n : Str)
    (hb : n ≠ nmBool) (hf : n ≠ nmFun)
    (op : OpenTheory.TypeOp) (hopn : operatorName op = holUserName n) : SymEnv where
  typeOp m := if m = n then op else ρ.typeOp m
  constSym := ρ.constSym
  bool_eq := by simp [Ne.symm hb, ρ.bool_eq]
  fun_eq := by simp [Ne.symm hf, ρ.fun_eq]
  eq_eq := ρ.eq_eq
  typeOp_inj := by
    intro a b h
    have hname : expectedTypeOpName a = expectedTypeOpName b := by
      have hn : operatorName (if a = n then op else ρ.typeOp a) =
          operatorName (if b = n then op else ρ.typeOp b) := congrArg operatorName h
      have hside : ∀ m, operatorName (if m = n then op else ρ.typeOp m) = expectedTypeOpName m := by
        intro m
        by_cases hm : m = n
        · subst hm; simp [hopn, expectedTypeOpName, hb, hf]
        · simp [hm, hal.typeOp_name m]
      rw [hside a, hside b] at hn
      exact hn
    exact expectedTypeOpName_injective hname
  constSym_inj := ρ.constSym_inj

theorem symEnvUpdateTypeOp_nameAligned (ρ : SymEnv) (hal : SymEnvNameAligned ρ) (n : Str)
    (hb : n ≠ nmBool) (hf : n ≠ nmFun)
    (op : OpenTheory.TypeOp) (hopn : operatorName op = holUserName n) :
    SymEnvNameAligned (symEnvUpdateTypeOp ρ hal n hb hf op hopn) where
  typeOp_name m := by
    unfold symEnvUpdateTypeOp
    by_cases hm : m = n
    · subst hm; simp [hopn, expectedTypeOpName, hb, hf]
    · simp [hm, hal.typeOp_name m]
  const_name := hal.const_name

/-- Agreement of two `SymEnv`s on every symbol declared in `thy`. Updating `ρ` on fresh names
leaves ALL previously formed types, terms, and theorems bit-for-bit identical! -/
def SymEnvAgreeOnThy (thy : Thy) (ρ ρ' : SymEnv) : Prop :=
  (∀ n k, getTypeArity thy.tcs n = some k → ρ'.typeOp n = ρ.typeOp n) ∧
  (∀ n g, getConstType thy.ccs n = some g → ρ'.constSym n = ρ.constSym n)

mutual
theorem toOTTy_eq_of_agree {thy : Thy} {ρ ρ' : SymEnv} (hag : SymEnvAgreeOnThy thy ρ ρ') :
    ∀ {ty : HTy}, FormedTyInThy thy ty → toOTTy ρ' ty = toOTTy ρ ty
  | .Tyvar _, _ => rfl
  | .Tyapp n _, ⟨⟨k, hk, _⟩, hargs⟩ =>
    congrArg₂ OpenTheory.Ty.op (hag.1 n k hk) (toOTTyList_eq_of_agree hag hargs)

theorem toOTTyList_eq_of_agree {thy : Thy} {ρ ρ' : SymEnv} (hag : SymEnvAgreeOnThy thy ρ ρ') :
    ∀ {ts : Tys}, FormedTysInThy thy ts → toOTTyList ρ' ts = toOTTyList ρ ts
  | .tynil, _ => rfl
  | .tycons _ _, ⟨ha, hr⟩ =>
    congrArg₂ List.cons (toOTTy_eq_of_agree hag ha) (toOTTyList_eq_of_agree hag hr)
end

theorem toOTSource?_eq_of_agree {thy : Thy} {ρ ρ' : SymEnv} (hag : SymEnvAgreeOnThy thy ρ ρ') :
    ∀ {tm : HTerm}, FormedTermInThy thy tm → toOTSource? ρ' tm = toOTSource? ρ tm
  | .Var n ty, h => by simp [toOTSource?, toOTTy_eq_of_agree hag h]
  | .Const n ty, ⟨hty, g, _, hg, _⟩ => by
    simp [toOTSource?, hag.2 n g hg, toOTTy_eq_of_agree hag hty]
  | .Comb f x, ⟨hf, hx⟩ => by
    simp [toOTSource?, toOTSource?_eq_of_agree hag hf, toOTSource?_eq_of_agree hag hx]
  | .Abs (.Var n ty) b, ⟨hv, hb⟩ => by
    simp [toOTSource?, toOTTy_eq_of_agree hag hv, toOTSource?_eq_of_agree hag hb]
  | .Abs (.Const _ _) _, _ => rfl
  | .Abs (.Comb _ _) _, _ => rfl
  | .Abs (.Abs _ _) _, _ => rfl

theorem canonOf?_eq_of_agree {thy : Thy} {ρ ρ' : SymEnv} (hag : SymEnvAgreeOnThy thy ρ ρ')
    {tm : HTerm} (hf : FormedTermInThy thy tm) : canonOf? ρ' tm = canonOf? ρ tm := by
  simp [canonOf?, toOTSource?_eq_of_agree hag hf]

theorem toHypFinset_eq_of_agree {thy : Thy} {ρ ρ' : SymEnv} (hag : SymEnvAgreeOnThy thy ρ ρ') :
    ∀ {l : Tms}, (∀ h ∈ tmsToList l, FormedTermInThy thy h) →
      toHypFinset ρ' l = toHypFinset ρ l
  | .tmnil, _ => rfl
  | .tmcons h t, hf => by
    have hh := canonOf?_eq_of_agree hag (hf h (by simp [tmsToList]))
    have ht := toHypFinset_eq_of_agree hag (l := t) (fun x hx => hf x (by simp [tmsToList, hx]))
    simp only [toHypFinset, hh, ht]

theorem toOTSequent?_eq_of_agree {thy : Thy} {ρ ρ' : SymEnv} (hag : SymEnvAgreeOnThy thy ρ ρ')
    {th : HThm} (hasl : ∀ h ∈ tmsToList th.asl, FormedTermInThy thy h)
    (hconcl : FormedTermInThy thy th.concl) :
    toOTSequent? ρ' th = toOTSequent? ρ th := by
  simp [toOTSequent?, canonOf?_eq_of_agree hag hconcl, toHypFinset_eq_of_agree hag hasl]

def wtermOfAgree {thy : Thy} {ρ ρ' : SymEnv} (hag : SymEnvAgreeOnThy thy ρ ρ')
    {tm : HTerm} (hf : FormedTermInThy thy tm) (w : WTerm ρ tm) : WTerm ρ' tm :=
  WTerm.of_check ((toOTSource?_eq_of_agree hag hf).trans w.toSrc) w.checked

theorem wtermOfAgree_htype {thy : Thy} {ρ ρ' : SymEnv} (hag : SymEnvAgreeOnThy thy ρ ρ')
    {tm : HTerm} (hf : FormedTermInThy thy tm) (w : WTerm ρ tm) :
    (wtermOfAgree hag hf w).htype = w.htype :=
  wterm_typeOf_eq (wtermOfAgree hag hf w) w.typeOf_eq

theorem WThm.of_agree {thy : Thy} {ρ ρ' : SymEnv} (hag : SymEnvAgreeOnThy thy ρ ρ')
    {th : HThm} (hw : WThm ρ thy th) : WThm ρ' thy th where
  asl_wt := fun h hm => by
    obtain ⟨wh, hb⟩ := hw.asl_wt h hm
    exact ⟨wtermOfAgree hag (hw.asl_formed h hm) wh, (wtermOfAgree_htype hag (hw.asl_formed h hm) wh).trans hb⟩
  asl_sorted := hw.asl_sorted
  asl_formed := hw.asl_formed
  concl_wt := let ⟨wc⟩ := hw.concl_wt; ⟨wtermOfAgree hag hw.concl_formed wc⟩
  concl_bool := fun w => by
    obtain ⟨wc⟩ := hw.concl_wt
    let wc' := wtermOfAgree hag hw.concl_formed wc
    have h1 := w.canon_unique wc'
    have h2 : toOTTy ρ' w.htype = toOTTy ρ' wc'.htype :=
      w.ty_eq.symm.trans ((congrArg CanonicalTerm.ty h1).trans wc'.ty_eq)
    exact (toOTTy_injective ρ' _ _ h2).trans ((wtermOfAgree_htype hag hw.concl_formed wc).trans (hw.concl_bool wc))
  concl_formed := hw.concl_formed

theorem DerivesThm.of_agree {thy : Thy} {P : AxiomPolicy} {ρ ρ' : SymEnv}
    (hag : SymEnvAgreeOnThy thy ρ ρ') {th : HThm}
    (hasl : ∀ h ∈ tmsToList th.asl, FormedTermInThy thy h)
    (hconcl : FormedTermInThy thy th.concl)
    (hd : DerivesThm P ρ th) : DerivesThm P ρ' th := by
  obtain ⟨T, hseq, hder⟩ := hd
  exact ⟨T, (toOTSequent?_eq_of_agree hag hasl hconcl).trans hseq, hder⟩

/-- Alignment between `HOLLightKernel.module`'s `Thy`, `DefinitionAdapters.TheoryContext`, and `SymEnv`. -/
structure ThyCtxAligned (thy : Thy) (ctx : TheoryContext) (ρ : SymEnv) : Prop where
  nameAligned : SymEnvNameAligned ρ
  typeOp_reg : ∀ n k, getTypeArity thy.tcs n = some k →
    ctx.signature.typeOperators (ρ.typeOp n) = some (val k)
  const_reg : ∀ n g, getConstType thy.ccs n = some g →
    ctx.signature.constants (ρ.constSym n) = some (toOTTy ρ g)
  typeOp_fresh : ∀ n, getTypeArity thy.tcs n = none →
    .typeOperator (holUserName n) ∉ ctx.names ∧ ρ.typeOp n = .mk (holUserName n) .undefined
  const_fresh : ∀ n, getConstType thy.ccs n = none →
    .constant (holUserName n) ∉ ctx.names ∧ ρ.constSym n = .mk (holUserName n) .undefined

theorem initialTheory_aligned_coreContext :
    ThyCtxAligned initialTheory ContextControls.coreContext SymEnv.base where
  nameAligned := symEnv_base_nameAligned
  typeOp_reg n k hk := by
    simp only [initialTheory, getTypeArity] at hk
    cases h1 : strEq nmBool n with
    | yes =>
      have hnb := (strEq_eq_yes_iff nmBool n).mp h1; subst hnb
      simp only [h1, Option.some.injEq] at hk; subst hk
      rw [SymEnv.base.bool_eq]
      exact ContextControls.core_includes.1 _ _ ContextControls.boolean_registered
    | no =>
      simp only [h1] at hk
      cases h2 : strEq nmFun n with
      | yes =>
        have hnf := (strEq_eq_yes_iff nmFun n).mp h2; subst hnf
        simp only [h2, Option.some.injEq] at hk; subst hk
        rw [SymEnv.base.fun_eq]
        exact ContextControls.core_includes.1 _ _ ContextControls.function_registered
      | no => simp [h2] at hk
  const_reg n g hg := by
    simp only [initialTheory, getConstType] at hg
    cases h1 : strEq nmEq n with
    | no => simp [h1] at hg
    | yes =>
      have hne := (strEq_eq_yes_iff nmEq n).mp h1; subst hne
      simp only [h1, Option.some.injEq] at hg; subst hg
      rw [SymEnv.base.eq_eq]
      have hty : toOTTy SymEnv.base (mkFunTy aty (mkFunTy aty boolTy)) =
          OpenTheory.Ty.equality (.var ContextControls.equalityParameter) := by
        simp only [toOTTy_mkFunTy, toOTTy_boolTy, toOTTy, aty, OpenTheory.Ty.equality]
        have hA : toOTVarName nmA = ContextControls.equalityParameter := by decide
        rw [hA]
      rw [hty]
      exact ContextControls.baseContext.addConstant_registered _ _ _ _
  typeOp_fresh n hn := by
    have hnb : n ≠ nmBool := by
      intro h; subst h; simp [initialTheory, getTypeArity, strEq_refl] at hn
    have hnf : n ≠ nmFun := by
      intro h; subst h
      have hne : strEq nmBool nmFun = .no := by decide
      simp [initialTheory, getTypeArity, hne, strEq_refl] at hn
    refine ⟨?_, ?_⟩
    · simp only [ContextControls.coreContext, ContextControls.baseContext, ContextControls.booleanContext,
        TheoryContext.addConstant, TheoryContext.addTypeOperator, TheoryContext.empty,
        Finset.mem_insert, Finset.notMem_empty, or_false, not_or]
      refine ⟨(by intro h; cases h), ?_, ?_⟩
      · intro h; injection h with h2
        exact holUserName_ne_global n "->" h2
      · intro h; injection h with h2
        exact holUserName_ne_global n "bool" h2
    · simp [SymEnv.base, hnb, hnf]
  const_fresh n hn := by
    have hne : n ≠ nmEq := by
      intro h; subst h; simp [initialTheory, getConstType, strEq_refl] at hn
    refine ⟨?_, ?_⟩
    · simp only [ContextControls.coreContext, ContextControls.baseContext, ContextControls.booleanContext,
        TheoryContext.addConstant, TheoryContext.addTypeOperator, TheoryContext.empty,
        Finset.mem_insert, Finset.notMem_empty, or_false, not_or]
      refine ⟨?_, (by intro h; cases h), (by intro h; cases h)⟩
      intro h; injection h with h2
      exact holUserName_ne_global n "=" h2
    · simp [SymEnv.base, hne]

theorem toOTTyList_length (ρ : SymEnv) :
    ∀ ts : Tys, (toOTTyList ρ ts).length = (tysToList ts).length
  | .tynil => rfl
  | .tycons _ rest => congrArg Nat.succ (toOTTyList_length ρ rest)

mutual
theorem formedTy_to_TypeFormed {thy : Thy} {ctx : TheoryContext} {ρ : SymEnv}
    (hal : ThyCtxAligned thy ctx ρ) :
    ∀ {ty : HTy}, FormedTyInThy thy ty → TypeFormed ctx.signature (toOTTy ρ ty)
  | .Tyvar _, _ => by simp [toOTTy, TypeFormed]
  | .Tyapp n args, ⟨⟨k, hk, hlen⟩, hargs⟩ => by
    simp only [toOTTy, TypeFormed]
    refine ⟨?_, formedTys_to_TypeFormed hal hargs⟩
    rw [toOTTyList_length, ← hlen]
    exact hal.typeOp_reg n k hk

theorem formedTys_to_TypeFormed {thy : Thy} {ctx : TheoryContext} {ρ : SymEnv}
    (hal : ThyCtxAligned thy ctx ρ) :
    ∀ {ts : Tys}, FormedTysInThy thy ts →
      ∀ arg ∈ toOTTyList ρ ts, TypeFormed ctx.signature arg
  | .tynil, _, _, hm => by simp [toOTTyList] at hm
  | .tycons a rest, ⟨ha, hr⟩, arg, hm => by
    simp only [toOTTyList, List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact formedTy_to_TypeFormed hal ha
    · exact formedTys_to_TypeFormed hal hr arg hm
end

theorem formedTerm_to_AnnotationsFormed_aux {thy : Thy} {ctx : TheoryContext} {ρ : SymEnv}
    (hal : ThyCtxAligned thy ctx ρ) :
    ∀ {tm : HTerm} (bs : List Key) {src : SourceTerm},
      FormedTermInThy thy tm → toOTSource? ρ tm = some src →
      AnnotationsFormed ctx.signature (src.toDB (bs.map (toOTKey ρ)))
  | .Var n ty, bs, src, htf, hsrc => by
    simp only [toOTSource?, Option.some.injEq] at hsrc; subst hsrc
    simp only [SourceTerm.toDB]
    cases boundIndex ⟨toOTVarName n, toOTTy ρ ty⟩ (bs.map (toOTKey ρ)) with
    | some i => exact .bound i
    | none => exact .free (formedTy_to_TypeFormed hal htf)
  | .Const n ty, bs, src, ⟨htyf, g, b, hg, hsub⟩, hsrc => by
    simp only [toOTSource?, Option.some.injEq] at hsrc; subst hsrc
    simp only [SourceTerm.toDB]
    refine .constant (formedTy_to_TypeFormed hal htyf) ?_
    refine ⟨toOTTy ρ g, typeSubstitution (toOTTyPairs ρ b), hal.const_reg n g hg, ?_⟩
    rw [← toOTTy_typeSubst, hsub]
  | .Comb f x, bs, src, ⟨hff, hxf⟩, hsrc => by
    simp only [toOTSource?, bind, Option.bind] at hsrc
    cases hsf : toOTSource? ρ f with
    | none => simp [hsf] at hsrc
    | some sf =>
      rw [hsf] at hsrc
      cases hsx : toOTSource? ρ x with
      | none => simp [hsx] at hsrc
      | some sx =>
        simp only [hsx, pure, Option.some.injEq] at hsrc; subst hsrc
        simp only [SourceTerm.toDB]
        exact .app (formedTerm_to_AnnotationsFormed_aux hal bs hff hsf)
          (formedTerm_to_AnnotationsFormed_aux hal bs hxf hsx)
  | .Abs (.Var n ty) b, bs, src, ⟨hvf, hbf⟩, hsrc => by
    simp only [toOTSource?, bind, Option.bind] at hsrc
    cases hsb : toOTSource? ρ b with
    | none => simp [hsb] at hsrc
    | some sb =>
      simp only [hsb, pure, Option.some.injEq] at hsrc; subst hsrc
      have hmap : (⟨toOTVarName n, toOTTy ρ ty⟩ :: bs.map (toOTKey ρ)) = ((n, ty) :: bs).map (toOTKey ρ) := rfl
      simp only [SourceTerm.toDB, hmap]
      exact .abs (formedTy_to_TypeFormed hal hvf) (formedTerm_to_AnnotationsFormed_aux hal ((n, ty) :: bs) hbf hsb)
  | .Abs (.Const _ _) _, _, _, _, hsrc => by simp [toOTSource?] at hsrc
  | .Abs (.Comb _ _) _, _, _, _, hsrc => by simp [toOTSource?] at hsrc
  | .Abs (.Abs _ _) _, _, _, _, hsrc => by simp [toOTSource?] at hsrc

theorem formedTerm_to_AnnotationsFormed {thy : Thy} {ctx : TheoryContext} {ρ : SymEnv}
    (hal : ThyCtxAligned thy ctx ρ) {tm : HTerm} (hf : FormedTermInThy thy tm) (w : WTerm ρ tm) :
    AnnotationsFormed ctx.signature w.canon.term := by
  rw [← w.toDB_eq]
  simpa using formedTerm_to_AnnotationsFormed_aux hal [] hf w.toSrc

-- Type-variable range and canonical sorting bridge for `NEW_DEFINITION` and `NEW_TYPEDEF`.
mutual
theorem typeVariables_toOTTy_mem_range (ρ : SymEnv) :
    ∀ (ty : HTy) (v : OpenTheory.Name),
      v ∈ (toOTTy ρ ty).typeVariables → ∃ n : Str, toOTVarName n = v
  | .Tyvar n, v, hv => by
    simp only [toOTTy, OpenTheory.Ty.typeVariables, Finset.mem_singleton] at hv
    exact ⟨n, hv.symm⟩
  | .Tyapp _ args, v, hv => typeVariables_toOTTyList_mem_range ρ args v hv

theorem typeVariables_toOTTyList_mem_range (ρ : SymEnv) :
    ∀ (ts : Tys) (v : OpenTheory.Name),
      v ∈ OpenTheory.Ty.typeVariablesList (toOTTyList ρ ts) → ∃ n : Str, toOTVarName n = v
  | .tynil, _, hv => by simp [toOTTyList, OpenTheory.Ty.typeVariablesList] at hv
  | .tycons a rest, v, hv => by
    simp only [toOTTyList, OpenTheory.Ty.typeVariablesList, Finset.mem_union] at hv
    exact hv.elim (typeVariables_toOTTy_mem_range ρ a v) (typeVariables_toOTTyList_mem_range ρ rest v)
end

theorem typeVariables_toDB_mem_range (ρ : SymEnv) :
    ∀ {tm : HTerm} (bs : List Key) {src : SourceTerm} (v : OpenTheory.Name),
      toOTSource? ρ tm = some src →
      v ∈ (src.toDB (bs.map (toOTKey ρ))).typeVariables → ∃ n : Str, toOTVarName n = v
  | .Var m ty, bs, src, v, hsrc, hv => by
    simp only [toOTSource?, Option.some.injEq] at hsrc; subst hsrc
    simp only [SourceTerm.toDB] at hv
    cases hb : boundIndex ⟨toOTVarName m, toOTTy ρ ty⟩ (bs.map (toOTKey ρ)) with
    | some _ => simp [hb, DBTerm.typeVariables] at hv
    | none => simp only [hb, DBTerm.typeVariables] at hv; exact typeVariables_toOTTy_mem_range ρ ty v hv
  | .Const _ ty, _, src, v, hsrc, hv => by
    simp only [toOTSource?, Option.some.injEq] at hsrc; subst hsrc
    simp only [SourceTerm.toDB, DBTerm.typeVariables] at hv
    exact typeVariables_toOTTy_mem_range ρ ty v hv
  | .Comb f x, bs, src, v, hsrc, hv => by
    simp only [toOTSource?, bind, Option.bind] at hsrc
    cases hsf : toOTSource? ρ f with
    | none => simp [hsf] at hsrc
    | some sf =>
      rw [hsf] at hsrc
      cases hsx : toOTSource? ρ x with
      | none => simp [hsx] at hsrc
      | some sx =>
        simp only [hsx, pure, Option.some.injEq] at hsrc; subst hsrc
        simp only [SourceTerm.toDB, DBTerm.typeVariables, Finset.mem_union] at hv
        exact hv.elim (typeVariables_toDB_mem_range ρ bs v hsf) (typeVariables_toDB_mem_range ρ bs v hsx)
  | .Abs (.Var m ty) b, bs, src, v, hsrc, hv => by
    simp only [toOTSource?, bind, Option.bind] at hsrc
    cases hsb : toOTSource? ρ b with
    | none => simp [hsb] at hsrc
    | some sb =>
      simp only [hsb, pure, Option.some.injEq] at hsrc; subst hsrc
      have hmap : (⟨toOTVarName m, toOTTy ρ ty⟩ :: bs.map (toOTKey ρ)) = ((m, ty) :: bs).map (toOTKey ρ) := rfl
      simp only [SourceTerm.toDB, hmap, DBTerm.typeVariables, Finset.mem_union] at hv
      exact hv.elim (typeVariables_toOTTy_mem_range ρ ty v)
        (typeVariables_toDB_mem_range ρ ((m, ty) :: bs) v hsb)
  | .Abs (.Const _ _) _, _, _, _, hsrc, _ => by simp [toOTSource?] at hsrc
  | .Abs (.Comb _ _) _, _, _, _, hsrc, _ => by simp [toOTSource?] at hsrc
  | .Abs (.Abs _ _) _, _, _, _, hsrc, _ => by simp [toOTSource?] at hsrc

theorem typeVariables_subset_of_tySubset (ρ : SymEnv) {r : HTerm} {rsrc : SourceTerm} {ty : HTy}
    (hr : toOTSource? ρ r = some rsrc)
    (hsub : tySubset (typeVarsInTerm r) (tyvars ty) = .yes) :
    (rsrc.toDB []).typeVariables ⊆ (toOTTy ρ ty).typeVariables := by
  intro v hv
  obtain ⟨n, rfl⟩ := typeVariables_toDB_mem_range ρ [] v hr hv
  have hmem1 : (.Tyvar n) ∈ tysToList (typeVarsInTerm r) := (mem_typeVarsInTerm_iff ρ hr n).mpr hv
  have hmem2 : (.Tyvar n) ∈ tysToList (tyvars ty) := (tySubset_eq_yes_iff _ _).mp hsub _ hmem1
  exact (mem_tyvars_iff_typeVariables ρ ty n).mp hmem2

/-- Extract the encoded strings from a `Tys` list of type variables. -/
def tyVarStrs : Tys → List String
  | .tynil => []
  | .tycons (.Tyvar n) rest => SourceOctets.encode (decodeStr n) :: tyVarStrs rest
  | .tycons (.Tyapp _ _) rest => tyVarStrs rest

private theorem tyVarStrs_spec (ρ : SymEnv) :
    ∀ (ts : Tys), (∀ t ∈ tysToList ts, ∃ n, t = .Tyvar n) →
      (tyVarStrs ts).length = (tysToList ts).length ∧
      toOTTyList ρ ts = ((tyVarStrs ts).map OpenTheory.Name.global).map OpenTheory.Ty.var ∧
      (∀ s, s ∈ tyVarStrs ts ↔ ∃ n, (.Tyvar n) ∈ tysToList ts ∧ SourceOctets.encode (decodeStr n) = s)
  | .tynil, _ => ⟨rfl, rfl, by simp [tyVarStrs, tysToList]⟩
  | .tycons a rest, hall => by
    obtain ⟨m, rfl⟩ := hall a (by simp [tysToList])
    obtain ⟨hlen, hmap, hmem⟩ := tyVarStrs_spec ρ rest (fun t ht => hall t (by simp [tysToList, ht]))
    refine ⟨by simp [tyVarStrs, tysToList, hlen], ?_, ?_⟩
    · simp only [toOTTyList, tyVarStrs, List.map_cons, hmap, toOTTy, toOTVarName, SourceOctets.globalName]
    · intro s
      simp only [tyVarStrs, tysToList, List.mem_cons, hmem]
      constructor
      · rintro (rfl | ⟨n, hn, rfl⟩)
        · exact ⟨m, Or.inl rfl, rfl⟩
        · exact ⟨n, Or.inr hn, rfl⟩
      · rintro ⟨n, hnm | hn, rfl⟩
        · cases hnm; exact Or.inl rfl
        · exact Or.inr ⟨n, hn, rfl⟩

private theorem tyVarStrs_nodup :
    ∀ (ts : Tys), (∀ t ∈ tysToList ts, ∃ n, t = .Tyvar n) →
      (tysToList ts).Nodup → (tyVarStrs ts).Nodup
  | .tynil, _, _ => List.nodup_nil
  | .tycons a rest, hall, hnd => by
    obtain ⟨m, rfl⟩ := hall a (by simp [tysToList])
    simp only [tysToList, List.nodup_cons] at hnd
    have hrest : ∀ t ∈ tysToList rest, ∃ n, t = .Tyvar n := fun t ht => hall t (by simp [tysToList, ht])
    refine List.nodup_cons.mpr ⟨?_, tyVarStrs_nodup rest hrest hnd.2⟩
    intro hm
    obtain ⟨n, hn, heq⟩ := (tyVarStrs_spec SymEnv.base rest hrest).2.2 _ |>.mp hm
    have hmn : n = m := decodeStr_injective (SourceOctets.encode_injective heq)
    subst hmn
    exact hnd.1 hn

private theorem tyVarStrs_pairwise :
    ∀ (ts : Tys), (∀ t ∈ tysToList ts, ∃ n, t = .Tyvar n) →
      (tysToList ts).Pairwise (fun a b => cmpType a b ≠ .gt) →
      (tyVarStrs ts).Pairwise (· ≤ ·)
  | .tynil, _, _ => List.Pairwise.nil
  | .tycons a rest, hall, hpw => by
    obtain ⟨m, rfl⟩ := hall a (by simp [tysToList])
    simp only [tysToList, List.pairwise_cons] at hpw
    have hrest : ∀ t ∈ tysToList rest, ∃ n, t = .Tyvar n := fun t ht => hall t (by simp [tysToList, ht])
    refine List.pairwise_cons.mpr ⟨?_, tyVarStrs_pairwise rest hrest hpw.2⟩
    intro s hs
    obtain ⟨n, hn, rfl⟩ := (tyVarStrs_spec SymEnv.base rest hrest).2.2 s |>.mp hs
    have hne : cmpStr m n ≠ .gt := hpw.1 (.Tyvar n) hn
    exact (cmpStr_ne_gt_iff_encode_le m n).mp hne

/-- `HOLLightKernel.module`'s `ty-sort (type-vars-in-term p)` produces the exact canonical parameter
list `DefinitionAdapters.sortedParameters psrc`! -/
theorem tySort_eq_sortedParameters (ρ : SymEnv) {p : HTerm} {psrc : SourceTerm}
    (hp : toOTSource? ρ p = some psrc) :
    let stvs := tySort (typeVarsInTerm p)
    (tyVarStrs stvs).map OpenTheory.Name.global = DefinitionAdapters.sortedParameters psrc ∧
    toOTTyList ρ stvs = ((tyVarStrs stvs).map OpenTheory.Name.global).map OpenTheory.Ty.var ∧
    (tyVarStrs stvs).length = (tysToList stvs).length ∧
    (tyVarStrs stvs).Nodup := by
  intro stvs
  have hall : ∀ t ∈ tysToList stvs, ∃ n, t = .Tyvar n :=
    fun t ht => typeVarsInTerm_only_var p t ((mem_tysToList_tySort t _).mp ht)
  obtain ⟨hlen, hmap, hmem⟩ := tyVarStrs_spec ρ stvs hall
  have hnd : (tyVarStrs stvs).Nodup := tyVarStrs_nodup stvs hall (nodup_tySort (typeVarsInTerm_nodup p))
  have hpw : (tyVarStrs stvs).Pairwise (· ≤ ·) := tyVarStrs_pairwise stvs hall (pairwise_tySort _)
  have hsup : ((tyVarStrs stvs).map OpenTheory.Name.global).toFinset = (psrc.toDB []).typeVariables := by
    ext v
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨n, hn, rfl⟩ := (hmem s).mp hs
      exact (mem_typeVarsInTerm_iff ρ hp n).mp ((mem_tysToList_tySort _ _).mp hn)
    · intro hv
      obtain ⟨n, rfl⟩ := typeVariables_toDB_mem_range ρ [] v hp hv
      refine ⟨SourceOctets.encode (decodeStr n), (hmem _).mpr ⟨n, (mem_tysToList_tySort _ _).mpr ((mem_typeVarsInTerm_iff ρ hp n).mpr hv), rfl⟩, rfl⟩
  have hms_eq : (tyVarStrs stvs).mergeSort (· ≤ ·) = tyVarStrs stvs :=
    List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
      (List.pairwise_mergeSort' (· ≤ ·) (tyVarStrs stvs)) hpw
      (List.mergeSort_perm (tyVarStrs stvs) (· ≤ ·))
  have hsort := DefinitionAdapters.sortedParameters_of_global_strings psrc (tyVarStrs stvs) hnd hsup
  rw [hms_eq] at hsort
  exact ⟨hsort, hmap, hlen, hnd⟩

/-- Unrestricted chronological declaration history extending `UniversalDefinitionHistory.History`
with interleaved primitive `NEW_TYPE` and `NEW_CONSTANT` declarations at any point in a replay. -/
inductive ExtendedHistory (initial : TheoryContext) :
    TheoryContext → List OpenTheory.Theorem → List (HOL.ClosedFormula OpenTheory.Symbol) → Type where
  | nil : ExtendedHistory initial initial [] []
  | primitiveType {before : TheoryContext} {records : List OpenTheory.Theorem}
      {schemas : List (HOL.ClosedFormula OpenTheory.Symbol)}
      (prior : ExtendedHistory initial before records schemas)
      (op : OpenTheory.TypeOp) (arity : Nat)
      (notBool : op ≠ OpenTheory.TypeOp.bool) (notFunction : op ≠ OpenTheory.TypeOp.function)
      (fresh : .typeOperator (operatorName op) ∉ before.names) :
      ExtendedHistory initial (before.addTypeOperator op arity fresh) records schemas
  | primitiveConstant {before : TheoryContext} {records : List OpenTheory.Theorem}
      {schemas : List (HOL.ClosedFormula OpenTheory.Symbol)}
      (prior : ExtendedHistory initial before records schemas)
      (c : OpenTheory.Const) (schema : OpenTheory.Ty)
      (formed : TypeFormed before.signature schema)
      (notSel : c ≠ selectionConstant)
      (fresh : .constant (constantName c) ∉ before.names) :
      ExtendedHistory initial (before.addConstant c schema formed fresh) records schemas
  | constant {before : TheoryContext} {records : List OpenTheory.Theorem}
      {schemas : List (HOL.ClosedFormula OpenTheory.Symbol)}
      (prior : ExtendedHistory initial before records schemas)
      (instances : SignatureFormation.InstanceWitnesses) (name : OpenTheory.Name)
      (source : OpenTheory.SourceTerm) (result : DefinitionAdapters.ContextConstantDefinitionResult)
      (accepted : admitConstantInTheory before instances name source = some result) :
      ExtendedHistory initial result.context
        (records ++ [result.output.definitionTheorem])
        (schemas ++ [DefinitionHistorySchemas.constantSchema result])
  | typeDefinition {before : TheoryContext} {records : List OpenTheory.Theorem}
      {schemas : List (HOL.ClosedFormula OpenTheory.Symbol)}
      (prior : ExtendedHistory initial before records schemas)
      (instances : SignatureFormation.InstanceWitnesses)
      (request : OpenTheory.TypeOperatorDefinitionRequest)
      (result : DefinitionAdapters.SourceTypeDefinitionResult)
      (accepted : admitSourceTypeInTheory before instances request = some result)
      (existence : HOL.ClosedTheorySet.Provable (schemaBackground schemas)
        (ModelInterpretation.TypeAdmission.admittedImage accepted).formula) :
      ExtendedHistory initial result.context
        (records ++ [result.output.abstractionRepresentationTheorem,
                     result.output.representationAbstractionTheorem])
        (schemas ++ [abstractionRepresentationSchema (request := request) (result := result) TypeSubst.empty,
                     representationAbstractionSchema accepted TypeSubst.empty])

namespace ExtendedHistory

universe w

/-- Every `UniversalDefinitionHistory.History` embeds directly into `ExtendedHistory`. -/
def ofUniversal {initial final : TheoryContext} {records : List OpenTheory.Theorem}
    {schemas : List (HOL.ClosedFormula OpenTheory.Symbol)} :
    UniversalDefinitionHistory.History initial final records schemas →
      ExtendedHistory initial final records schemas
  | .nil => .nil
  | .constant prior inst nm src res acc => .constant (ofUniversal prior) inst nm src res acc
  | .typeDefinition prior inst req res acc ex => .typeDefinition (ofUniversal prior) inst req res acc ex

variable {initial final : TheoryContext} {records : List OpenTheory.Theorem}
  {schemas : List (HOL.ClosedFormula OpenTheory.Symbol)}

theorem includes (h : ExtendedHistory initial final records schemas) :
    initial.signature.Includes final.signature := by
  induction h with
  | nil => exact Signature.Includes.refl _
  | primitiveType _ op arity _ _ fresh ih =>
      exact ih.trans (TheoryContext.addTypeOperator_includes _ op arity fresh)
  | primitiveConstant _ c sch formed _ fresh ih =>
      exact ih.trans (TheoryContext.addConstant_includes _ c sch formed fresh)
  | constant _ _ _ _ _ acc ih =>
      exact ih.trans (admitConstantInTheory_result acc).2.2.1
  | typeDefinition _ _ _ _ acc _ ih =>
      exact ih.trans (admitSourceTypeInTheory_result acc).1

theorem schemas_ordinary (h : ExtendedHistory initial final records schemas)
    (primitives : Primitives initial) {formula : HOL.ClosedFormula OpenTheory.Symbol}
    (member : formula ∈ schemas) : OrdinarySymbols formula := by
  induction h with
  | nil => simp at member
  | primitiveType _ _ _ _ _ _ ih => exact ih member
  | primitiveConstant _ _ _ _ _ _ ih => exact ih member
  | constant prior _ _ _ _ acc ih =>
      rcases List.mem_append.mp member with earlier | added
      · exact ih earlier
      · obtain rfl := List.mem_singleton.mp added
        exact DefinitionHistorySchemas.constantSchema_ordinary acc primitives.equalityParameter
          (prior.includes.2 _ _ primitives.equalityRegistered)
  | typeDefinition prior _ _ _ acc _ ih =>
      rcases List.mem_append.mp member with earlier | added
      · exact ih earlier
      · rcases List.mem_cons.mp added with rfl | added
        · exact ordinary_abstractionSchema acc
        · obtain rfl := List.mem_singleton.mp added
          exact ordinary_representationSchema acc primitives.equalityParameter
            (prior.includes.2 _ _ primitives.equalityRegistered)

theorem schemas_licensed (h : ExtendedHistory initial final records schemas)
    (primitives : Primitives initial) {formula : HOL.ClosedFormula OpenTheory.Symbol}
    (member : formula ∈ schemas) : DefinitionHistorySchemas.LicensedSchema final.signature formula := by
  induction h with
  | nil => simp at member
  | primitiveType _ op arity _ _ fresh ih =>
      exact (ih member).mono (TheoryContext.addTypeOperator_includes _ op arity fresh)
  | primitiveConstant _ c sch formed _ fresh ih =>
      exact (ih member).mono (TheoryContext.addConstant_includes _ c sch formed fresh)
  | constant prior _ _ _ _ acc ih =>
      rcases List.mem_append.mp member with earlier | added
      · exact (ih earlier).mono (admitConstantInTheory_result acc).2.2.1
      · obtain rfl := List.mem_singleton.mp added
        exact DefinitionHistorySchemas.constantSchema_licensed acc
          (prior.includes.1 _ _ primitives.functionArity)
          primitives.equalityParameter (prior.includes.2 _ _ primitives.equalityRegistered)
  | typeDefinition prior _ _ _ acc _ ih =>
      rcases List.mem_append.mp member with earlier | added
      · exact (ih earlier).mono (admitSourceTypeInTheory_result acc).1
      · rcases List.mem_cons.mp added with rfl | added
        · exact DefinitionHistorySchemas.abstractionSchema_licensed acc
            (prior.includes.1 _ _ primitives.functionArity)
            primitives.equalityParameter (prior.includes.2 _ _ primitives.equalityRegistered)
        · obtain rfl := List.mem_singleton.mp added
          exact DefinitionHistorySchemas.representationSchema_licensed acc
            (prior.includes.1 _ _ primitives.functionArity)
            primitives.equalityParameter (prior.includes.2 _ _ primitives.equalityRegistered)

theorem background_closed (h : ExtendedHistory initial final records schemas)
    (primitives : Primitives initial) :
    VariableFreeSubstitutionClosed (schemaBackground schemas) where
  variableFree := by
    rintro formula ⟨schema, member, image⟩ sourceVar
    exact (image.ordinary (h.schemas_ordinary primitives member)).variableFree sourceVar
  substitutionClosed := by
    rintro substitution formula ⟨schema, member, image⟩
    rw [targetMap_eq_typeMap (image.ordinary (h.schemas_ordinary primitives member))]
    exact ⟨schema, member, TypeImageOrbit.image substitution.raw.types image⟩

private theorem background_prefix (first second : List (HOL.ClosedFormula OpenTheory.Symbol)) :
    schemaBackground first ⊆ schemaBackground (first ++ second) := by
  rintro formula ⟨schema, member, image⟩
  exact ⟨schema, List.mem_append_left _ member, image⟩

private theorem translated_mono {first second : HOL.ClosedTheorySet OpenTheory.Symbol}
    (included : first ⊆ second) {sequent : OpenTheory.Sequent}
    (proof : TranslatedProvable first sequent) : TranslatedProvable second sequent := by
  obtain ⟨formula, translated, derivation⟩ := proof
  exact ⟨formula, translated, HOL.ClosedTheorySet.provable_mono
    (fun {_} member => Set.union_subset_union_left (translatedHypotheses sequent.hyp) included member) derivation⟩

theorem record_translated_provable (h : ExtendedHistory initial final records schemas)
    {recorded : OpenTheory.Theorem} (member : recorded ∈ records) :
    TranslatedProvable (schemaBackground schemas) recorded.sequent := by
  induction h with
  | nil => simp at member
  | primitiveType _ _ _ _ _ _ ih => exact ih member
  | primitiveConstant _ _ _ _ _ _ ih => exact ih member
  | constant _ _ _ _ result acc ih =>
      rcases List.mem_append.mp member with earlier | added
      · exact translated_mono (background_prefix _ _) (ih earlier)
      · obtain rfl := List.mem_singleton.mp added
        apply (translatedProvable_iff_compositionallyProvable _ _).mpr
        refine ⟨DefinitionHistorySchemas.constantSchema result,
          DefinitionHistorySchemas.constantSchema_translated acc, ?_⟩
        apply HOL.ClosedTheorySet.provable_of_mem
        exact Or.inl ⟨_, List.mem_append_right _ List.mem_cons_self, TypeImageOrbit.original⟩
  | @typeDefinition _ _ priorSchemas _ _ request result acc _ ih =>
      rcases List.mem_append.mp member with earlier | added
      · exact translated_mono (background_prefix _ _) (ih earlier)
      · have localSubset : typeDefinitionTheory acc ⊆ schemaBackground
          (priorSchemas ++ [abstractionRepresentationSchema (request := request) (result := result) TypeSubst.empty,
            representationAbstractionSchema acc TypeSubst.empty]) := by
          rintro formula (first | second)
          · exact ⟨_, List.mem_append_right _ List.mem_cons_self, first⟩
          · exact ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self), second⟩
        rcases List.mem_cons.mp added with rfl | added
        · exact translated_mono localSubset (definition_rows_translated_provable acc _ List.mem_cons_self)
        · obtain rfl := List.mem_singleton.mp added
          exact translated_mono localSubset (definition_rows_translated_provable acc _
            (List.mem_cons_of_mem _ List.mem_cons_self))

theorem configured_kernel_provable (h : ExtendedHistory initial final records schemas)
    (primitives : Primitives initial) (policy : AxiomPolicy)
    (authorizedRows : ∀ sequent, policy sequent → ∃ recorded ∈ records, recorded.sequent = sequent)
    {out : OpenTheory.Theorem} (derived : Mettapedia.Logic.Derives (HOLLight.Rule policy) out) :
    TranslatedProvable (schemaBackground schemas) out.sequent := by
  apply derives_translatedProvable_of_policy (h.background_closed primitives) _ (derives_shared policy derived)
  intro sequent authorized
  obtain ⟨recorded, member, rfl⟩ := authorizedRows sequent authorized
  exact h.record_translated_provable member

noncomputable def typeOfConfigured (h : ExtendedHistory initial final records schemas)
    (primitives : Primitives initial) (policy : AxiomPolicy)
    (authorizedRows : ∀ sequent, policy sequent → ∃ recorded ∈ records, recorded.sequent = sequent)
    (instances : SignatureFormation.InstanceWitnesses)
    (request : OpenTheory.TypeOperatorDefinitionRequest)
    (result : DefinitionAdapters.SourceTypeDefinitionResult)
    (accepted : admitSourceTypeInTheory final instances request = some result)
    (derived : Mettapedia.Logic.Derives (HOLLight.Rule policy) request.existence) :
    ExtendedHistory initial result.context
      (records ++ [result.output.abstractionRepresentationTheorem,
                   result.output.representationAbstractionTheorem])
      (schemas ++ [abstractionRepresentationSchema (request := request) (result := result) TypeSubst.empty,
                   representationAbstractionSchema accepted TypeSubst.empty]) := by
  apply ExtendedHistory.typeDefinition h instances request result accepted
  have proof := (translatedProvable_iff_compositionallyProvable _ _).mp
    (h.configured_kernel_provable primitives policy authorizedRows derived)
  obtain ⟨formula, translated, proven⟩ := proof
  have same := eq_of_heq (translated.unique (ModelInterpretation.TypeAdmission.admittedImage accepted).conclusionTranslated).2
  subst formula
  apply HOL.ClosedTheorySet.provable_mono _ proven
  rintro sentence (backgroundMember | hypotheses)
  · exact backgroundMember
  · obtain ⟨term, member, _⟩ := hypotheses
    rw [(UniformTypeDefinitionFamily.admitted_parameter_guards accepted).2.2] at member
    exact absurd member (Finset.notMem_empty _)

/-- Invariant carried alongside `DefinitionModelFamily.Family`: every unregistered constant
`c ≠ selectionConstant` retains its coherent evaluated-domain default value `sourceDefault`. -/
def UndefinedDefault {theory : HOL.ClosedTheorySet OpenTheory.Symbol}
    (F : Family.{w} initial final theory) : Prop :=
  ∀ (other : TypeFamilySemantics.OperatorFamilies.{w})
    (assignment : TypeFamilySemantics.Assignment.{w})
    (c : OpenTheory.Const) (ann : OpenTheory.Ty) {type : HOL.Ty OpenTheory.AtomicTy}
    (typed : ann.toHOL = type),
    final.signature.constants c = none → c ≠ selectionConstant →
    HEq ((F.model other assignment).constDen (.constant c ann typed))
      (ModelInstanceCoherence.sourceDefault (F.operators other) assignment type)

theorem initialModel_undef_default (primitives : Primitives initial) :
    UndefinedDefault (Family.nil.{w} primitives) := by
  intro other assignment c ann type typed _ hne
  change HEq (ModelInterpretation.interpretation other assignment
    (ModelInstanceCoherence.domainMeanings other assignment) (.constant c ann typed)) _
  simp only [ModelInterpretation.interpretation]
  split
  · rfl
  · rename_i operand hrec
    exact False.elim (hne ((selectionOperand?_eq_some_iff _ _ _).mp hrec).1)

/-- Construct a complete `DefinitionModelFamily.Family` together with `UndefinedDefault` for any
`ExtendedHistory` — supporting arbitrarily interleaved `NEW_TYPE`, `NEW_CONSTANT`, `NEW_DEFINITION`,
and `NEW_TYPEDEF` steps with zero phase restrictions. -/
noncomputable def buildWithDefault (primitives : Primitives initial)
    (h : ExtendedHistory initial final records schemas) :
    Σ' (F : Family.{w} initial final (schemaBackground schemas)), UndefinedDefault F := by
  induction h with
  | nil =>
      refine ⟨(Family.nil primitives).retheorize (schemaBackground []) ?_, initialModel_undef_default primitives⟩
      rintro other assignment formula ⟨schema, member, _⟩
      simp at member
  | @primitiveType before oldRows oldSchemas prior op arity notBool notFun fresh ih =>
      let F := ih.1
      have hinc := before.addTypeOperator_includes op arity fresh
      let F' : Family.{w} initial (before.addTypeOperator op arity fresh) (schemaBackground oldSchemas) :=
        { includes := F.includes.trans hinc
          operators := F.operators
          model := F.model
          carrier := F.carrier
          fullDomains := F.fullDomains
          localSymbols := F.localSymbols
          equations := F.equations
          freshOperators := fun other op' fam nb nf hfr' =>
            F.freshOperators other op' fam nb nf (by
              cases h0 : before.signature.typeOperators op' with
              | none => rfl
              | some k => exact absurd (hinc.1 _ _ h0) (by rw [hfr']; intro hc; cases hc))
          freshModels := fun other op' fam nb nf hfr' assignment =>
            F.freshModels_withTypes other (before.addTypeOperator op arity fresh).signature
              hinc.1 op' fam nb nf hfr' assignment
          instances := fun other later htypes assignment sub =>
            F.instances other later (fun op' k hk => htypes op' k (hinc.1 _ _ hk)) assignment sub }
      exact ⟨F', ih.2⟩
  | @primitiveConstant before oldRows oldSchemas prior c sch formed notSel fresh ih =>
      let F := ih.1
      have hinc := before.addConstant_includes c sch formed fresh
      have hnone_c : before.signature.constants c = none := before.constant_unregistered c fresh
      let F' : Family.{w} initial (before.addConstant c sch formed fresh) (schemaBackground oldSchemas) :=
        { includes := F.includes.trans hinc
          operators := F.operators
          model := F.model
          carrier := F.carrier
          fullDomains := F.fullDomains
          localSymbols := F.localSymbols
          equations := F.equations
          freshOperators := F.freshOperators
          freshModels := fun other op' fam nb nf hfr assignment =>
            have priorAg := F.freshModels other op' fam nb nf hfr assignment
            { carriers := fun type htf =>
                priorAg.carriers type
                  ((ModelInstanceCoherence.typeFormed_eq_of_operators
                    (before.addConstant c sch formed fresh).signature before.signature rfl _).mp htf)
              constants := fun c' ann type typed htf hdec => by
                have htf_old : TypeFormed before.signature ann :=
                  (ModelInstanceCoherence.typeFormed_eq_of_operators
                    (before.addConstant c sch formed fresh).signature before.signature rfl ann).mp htf
                by_cases hcc : c' = c
                · subst c'
                  have h1 := ih.2 (TypeFamilySemantics.extend other op' fam) assignment c ann typed hnone_c notSel
                  have h2 := ih.2 other assignment c ann typed hnone_c notSel
                  rw [F.freshOperators other op' fam nb nf hfr] at h1
                  have htf' : TypeFormed before.signature (OpenTheory.Ty.fromHOL type) := by
                    rw [← typed, OpenTheory.Ty.fromHOL_toHOL]; exact htf_old
                  exact h1.trans ((ModelInstanceCoherence.domainMeanings_extend_formed before.signature
                    (F.operators other) op' fam nb nf hfr assignment (.constant c ann typed) htf').trans h2.symm)
                · obtain ⟨s, sub, hreg, heq⟩ := hdec
                  have hreg' : before.signature.constants c' = some s := by
                    simpa [TheoryContext.addConstant, Signature.addConstant, OpenTheory.Const.same_eq_true_iff, hcc] using hreg
                  exact priorAg.constants c' ann typed htf_old ⟨s, sub, hreg', heq⟩
              variableValues := fun sv _ typed htf =>
                priorAg.variableValues sv typed
                  ((ModelInstanceCoherence.typeFormed_eq_of_operators
                    (before.addConstant c sch formed fresh).signature before.signature rfl _).mp htf) }
          instances := fun other later htypes assignment sub =>
            have priorAg := F.instances other later htypes assignment sub
            { carriers := fun type htf =>
                priorAg.carriers type
                  ((ModelInstanceCoherence.typeFormed_eq_of_operators
                    (ConstantHistoryExpandedTypes.withTypes (before.addConstant c sch formed fresh).signature later)
                    (ConstantHistoryExpandedTypes.withTypes before.signature later) rfl _).mp htf)
              constants := fun c' ann type typed htf hdec => by
                have htf_old : TypeFormed (ConstantHistoryExpandedTypes.withTypes before.signature later) ann :=
                  (ModelInstanceCoherence.typeFormed_eq_of_operators
                    (ConstantHistoryExpandedTypes.withTypes (before.addConstant c sch formed fresh).signature later)
                    (ConstantHistoryExpandedTypes.withTypes before.signature later) rfl ann).mp htf
                by_cases hcc : c' = c
                · subst c'
                  have h1 := ih.2 other
                    (TypeFamilySemantics.reindex (TypeFamilySemantics.primitiveFamilies (F.operators other)) sub assignment)
                    c ann typed hnone_c notSel
                  have h2 := ModelInstanceCoherence.domainMeanings_instance (F.operators other) assignment sub
                    (.constant c ann typed)
                  have h3 := ih.2 other assignment c (sub.apply ann)
                    (type := HOL.Ty.substitute sub.baseInstance type)
                    (by rw [← TypeSubst.substitute_toHOL, typed]) hnone_c notSel
                  have h4 := HOL.Ty.denoteSubstituteEquiv_symm_apply_heq sub.baseInstance
                    (F.model other assignment).Carrier type
                    ((F.model other assignment).constDen (sub.symbolInstance (.constant c ann typed)))
                  exact h1.trans (h2.trans (h3.symm.trans h4.symm))
                · obtain ⟨s, s2, hreg, heq⟩ := hdec
                  have hreg' : (ConstantHistoryExpandedTypes.withTypes before.signature later).constants c' = some s := by
                    simpa [ConstantHistoryExpandedTypes.withTypes, TheoryContext.addConstant, Signature.addConstant,
                      OpenTheory.Const.same_eq_true_iff, hcc] using hreg
                  exact priorAg.constants c' ann typed htf_old ⟨s, s2, hreg', heq⟩
              variableValues := fun sv _ typed htf =>
                priorAg.variableValues sv typed
                  ((ModelInstanceCoherence.typeFormed_eq_of_operators
                    (ConstantHistoryExpandedTypes.withTypes (before.addConstant c sch formed fresh).signature later)
                    (ConstantHistoryExpandedTypes.withTypes before.signature later) rfl _).mp htf) } }
      refine ⟨F', fun other assignment c' ann type typed hnone' hns => ?_⟩
      have hnone : before.signature.constants c' = none := by
        cases h0 : before.signature.constants c' with
        | none => rfl
        | some s => exact absurd (hinc.2 _ _ h0) (by rw [hnone']; intro hc; cases hc)
      exact ih.2 other assignment c' ann typed hnone hns
  | @constant before oldRows oldSchemas prior instances name source result accepted ih =>
      let core := Family.constantCore primitives ih.1 instances name source result accepted
      refine ⟨core.retheorize (schemaBackground (oldSchemas ++ [DefinitionHistorySchemas.constantSchema result])) ?_, ?_⟩
      · intro outputOther outputAssignment
        apply background_models_of_schemas core primitives _ _ _ outputOther outputAssignment
        · intro formula member
          exact schemas_licensed (ExtendedHistory.constant prior instances name source result accepted) primitives member
        · intro other assignment formula member
          rcases List.mem_append.mp member with earlier | added
          · apply (DefinitionHistorySchemas.LicensedSchema.models_agreement
              (DefinitionHistorySchemas.constant_old_agreement accepted (ih.1.model other assignment))
              (prior.includes.1 _ _ primitives.functionArity)
              (core.fullDomains other assignment) (ih.1.fullDomains other assignment)
              (schemas_licensed prior primitives earlier)).mpr
            exact ih.1.equations other assignment formula ⟨formula, earlier, DefinitionSchemaSubstitution.TypeImageOrbit.original⟩
          · obtain rfl := List.mem_singleton.mp added
            exact ConstantAdmission.sourceExtension_models_source_equation accepted _ TypeSubst.empty
              ((DefinitionHistorySchemas.constantSchema_translated accepted).of_term_eq
                (TermSubst.typeInstance_identity _).symm)
      · intro other assignment c ann type typed hnone' hns
        have hres := admitConstantInTheory_result accepted
        have hne : c ≠ result.output.constant := by
          intro h; subst h; rw [hres.2.2.2.2.2.1] at hnone'; cases hnone'
        have hnone : before.signature.constants c = none := by
          cases h0 : before.signature.constants c with
          | none => rfl
          | some s => exact absurd (hres.2.2.1.2 _ _ h0) (by rw [hnone']; intro hc; cases hc)
        change HEq ((ConstantAdmission.sourceExtension result (ih.1.model other assignment)).constDen
          (.constant c ann typed)) _
        rw [ConstantAdmission.sourceExtension_constant_other result _ c ann typed hne]
        exact ih.2 other assignment c ann typed hnone hns
  | @typeDefinition before oldRows oldSchemas prior instances request result accepted existence ih =>
      let core := Family.typeDefinitionCore primitives ih.1 instances request result accepted existence
      refine ⟨core.retheorize (schemaBackground (oldSchemas ++
        [abstractionRepresentationSchema (request := request) (result := result) TypeSubst.empty,
         representationAbstractionSchema accepted TypeSubst.empty])) ?_, ?_⟩
      · intro outputOther outputAssignment
        apply background_models_of_schemas core primitives _ _ _ outputOther outputAssignment
        · intro formula member
          exact schemas_licensed (ExtendedHistory.typeDefinition prior instances request result accepted existence) primitives member
        · intro other assignment formula member
          rcases List.mem_append.mp member with earlier | added
          · apply (DefinitionHistorySchemas.LicensedSchema.models_agreement
              (TypeDefinitionModels.model_old_agreement ih.1 accepted existence other assignment)
              (prior.includes.1 _ _ primitives.functionArity)
              (core.fullDomains other assignment) (ih.1.fullDomains other assignment)
              (schemas_licensed prior primitives earlier)).mpr
            exact ih.1.equations other assignment formula ⟨formula, earlier, TypeImageOrbit.original⟩
          · rcases List.mem_cons.mp added with rfl | added
            · exact family_models_abstractionRepresentation ih.1 accepted existence other assignment TypeSubst.empty
            · obtain rfl := List.mem_singleton.mp added
              apply family_models_representationAbstraction ih.1 accepted existence other assignment primitives TypeSubst.empty
              have annotation := result.context.constantTypes _ _ (UniformTypeDefinitionInstances.new_constants_registered accepted).1
              simpa only [UniformTypeDefinitionModels.abstractionAnnotation, TypeSubst.apply_empty] using (annotation.function_components _).2
      · intro other assignment c ann type typed hnone' hns
        have hreg := UniformTypeDefinitionInstances.new_constants_registered accepted
        have hne_abs : c ≠ result.output.abstractionConstant := by
          intro h; subst h; rw [hreg.1] at hnone'; cases hnone'
        have hne_rep : c ≠ result.output.representationConstant := by
          intro h; subst h; rw [hreg.2] at hnone'; cases hnone'
        have hnone : before.signature.constants c = none := by
          cases h0 : before.signature.constants c with
          | none => rfl
          | some s => exact absurd ((admitSourceTypeInTheory_result accepted).1.2 _ _ h0) (by rw [hnone']; intro hc; cases hc)
        change HEq ((TypeDefinitionModels.model ih.1 accepted existence other assignment).constDen
          (.constant c ann typed)) _
        rw [TypeDefinitionModels.meanings_other ih.1 accepted existence other assignment typed hne_abs hne_rep]
        have hprior := ih.2 (TypeFamilySemantics.extend other (SourceTypeDefinitionTransport.operator request)
          (Witnessed.family ih.1 accepted existence other)) assignment c ann typed hnone hns
        rw [ih.1.freshOperators other (SourceTypeDefinitionTransport.operator request)
          (Witnessed.family ih.1 accepted existence other)
          (ModelInstanceCoherence.sourceOperator_nonprimitive request).1
          (ModelInstanceCoherence.sourceOperator_nonprimitive request).2
          (SourceTypeDefinitionTransport.admitted_operator_fresh accepted)] at hprior
        exact hprior

noncomputable def build (primitives : Primitives initial)
    (h : ExtendedHistory initial final records schemas) :
    Family.{w} initial final (schemaBackground schemas) :=
  (buildWithDefault primitives h).1

noncomputable def model (primitives : Primitives initial)
    (h : ExtendedHistory initial final records schemas)
    (other : TypeFamilySemantics.OperatorFamilies.{w})
    (assignment : TypeFamilySemantics.Assignment.{w}) :
    HOL.HenkinModel.{0, 0, w + 1} OpenTheory.AtomicTy OpenTheory.Symbol :=
  (build primitives h).model other assignment

theorem fullDomains (primitives : Primitives initial)
    (h : ExtendedHistory initial final records schemas)
    (other : TypeFamilySemantics.OperatorFamilies.{w})
    (assignment : TypeFamilySemantics.Assignment.{w}) :
    (model primitives h other assignment).FullDomains :=
  (build primitives h).fullDomains other assignment

theorem models_background (primitives : Primitives initial)
    (h : ExtendedHistory initial final records schemas)
    (other : TypeFamilySemantics.OperatorFamilies.{w})
    (assignment : TypeFamilySemantics.Assignment.{w}) :
    ∀ formula ∈ schemaBackground schemas,
      (model primitives h other assignment).models formula :=
  (build primitives h).equations other assignment

theorem models_provable (primitives : Primitives initial)
    (h : ExtendedHistory initial final records schemas)
    (other : TypeFamilySemantics.OperatorFamilies.{w})
    (assignment : TypeFamilySemantics.Assignment.{w})
    {formula : HOL.ClosedFormula OpenTheory.Symbol}
    (proof : HOL.ClosedTheorySet.Provable (schemaBackground schemas) formula) :
    (model primitives h other assignment).models formula :=
  provable_models proof _
    (HOL.HenkinModel.functionsRespectEqv_of_fullDomains _ (fullDomains primitives h other assignment))
    (models_background primitives h other assignment)

theorem not_provable_falsity (primitives : Primitives initial)
    (h : ExtendedHistory initial final records schemas)
    (other : TypeFamilySemantics.OperatorFamilies.{w})
    (assignment : TypeFamilySemantics.Assignment.{w}) :
    ¬ HOL.ClosedTheorySet.Provable (schemaBackground schemas)
        (.bot : HOL.ClosedFormula OpenTheory.Symbol) := by
  intro contradiction
  exact models_provable primitives h other assignment contradiction

end ExtendedHistory

/-- Core table/theorem invariant for a replay state, parametric in `ρ` and `P` (without needing
`AdmittedSource`, since `SealedHistoryInv` tracks exact `UniversalDefinitionHistory` records). -/
structure SealedReplayInv (ρ : SymEnv) (P : AxiomPolicy) (rp : Replay) : Prop where
  thy_wf : ThyWellFormed rp.kern.thy
  types_ok : ∀ i ty, tableGet rp.tables.types i = .ok (.type ty) → FormedTyInThy rp.kern.thy ty
  terms_ok : ∀ i tm, tableGet rp.tables.terms i = .ok (.term tm) →
    Nonempty (WTerm ρ tm) ∧ FormedTermInThy rp.kern.thy tm
  thms_ok : ∀ i th d, tableGet rp.tables.thms i = .ok (.thm th d) →
    WThm ρ rp.kern.thy th ∧ DerivesThm P ρ th
  emitted_ok : ∀ th ∈ thmsToList rp.book.emitted,
    WThm ρ rp.kern.thy th ∧ DerivesThm P ρ th

private theorem sealedReplayInv_to_replayInv {ρ : SymEnv} {P : AxiomPolicy} {rp : Replay}
    (h : SealedReplayInv ρ P rp) (hpol : rp.kern.pol = .sealed)
    (hps : ∀ s, P s → AdmittedSource ρ .sealed s) : ReplayInv ρ .sealed P rp where
  thy_wf := h.thy_wf
  pol_ge := by rw [hpol]; unfold policyLe; decide
  policy_sound := hps
  types_ok := h.types_ok
  terms_ok := h.terms_ok
  thms_ok := h.thms_ok
  emitted_ok := h.emitted_ok

private theorem replayInv_to_sealed {ρ : SymEnv} {P : AxiomPolicy} {rp : Replay}
    (h : ReplayInv ρ .sealed P rp) : SealedReplayInv ρ P rp where
  thy_wf := h.thy_wf
  types_ok := h.types_ok
  terms_ok := h.terms_ok
  thms_ok := h.thms_ok
  emitted_ok := h.emitted_ok

private theorem sealedReplayInv_getType {ρ : SymEnv} {P : AxiomPolicy} {rp : Replay}
    (h : SealedReplayInv ρ P rp) {y : BNat} {ty : HTy} (hg : getType? rp.tables y = some ty) :
    FormedTyInThy rp.kern.thy ty := by
  unfold getType? at hg
  cases hc : tableGet rp.tables.types y with
  | none | failed | dropped => simp [hc] at hg
  | ok o =>
    cases o with
    | type ty' => simp [hc] at hg; subst hg; exact h.types_ok y ty' hc
    | _ => simp [hc] at hg

private theorem sealedReplayInv_getTerm {ρ : SymEnv} {P : AxiomPolicy} {rp : Replay}
    (h : SealedReplayInv ρ P rp) {t : BNat} {tm : HTerm} (hg : getTerm? rp.tables t = some tm) :
    Nonempty (WTerm ρ tm) ∧ FormedTermInThy rp.kern.thy tm := by
  unfold getTerm? at hg
  cases hc : tableGet rp.tables.terms t with
  | none | failed | dropped => simp [hc] at hg
  | ok o =>
    cases o with
    | term tm' => simp [hc] at hg; subst hg; exact h.terms_ok t tm' hc
    | _ => simp [hc] at hg

private theorem sealedReplayInv_getThm {ρ : SymEnv} {P : AxiomPolicy} {rp : Replay}
    (h : SealedReplayInv ρ P rp) {idx : BNat} {th : HThm} {d : Ids}
    (hg : getThm? rp.tables idx = some (th, d)) :
    WThm ρ rp.kern.thy th ∧ DerivesThm P ρ th := by
  unfold getThm? at hg
  cases hc : tableGet rp.tables.thms idx with
  | none | failed | dropped => simp [hc] at hg
  | ok o =>
    cases o with
    | thm th' d' => simp [hc] at hg; obtain ⟨rfl, rfl⟩ := hg; exact h.thms_ok idx th' d' hc
    | _ => simp [hc] at hg

private theorem sealedReplayInv_putThm {ρ : SymEnv} {P : AxiomPolicy} {rp : Replay}
    (h : SealedReplayInv ρ P rp) {th : HThm} {d : Ids}
    (hw : WThm ρ rp.kern.thy th) (hd : DerivesThm P ρ th) :
    SealedReplayInv ρ P (putThm rp th d) where
  thy_wf := h.thy_wf
  types_ok := h.types_ok
  terms_ok := h.terms_ok
  thms_ok := by
    intro i t d' ht
    simp only [putThm, tableGet_tablePut] at ht
    split at ht
    · cases ht; exact ⟨hw, hd⟩
    · exact h.thms_ok i t d' ht
  emitted_ok := h.emitted_ok

private theorem sealedReplayInv_of_agree {ρ ρ' : SymEnv} {P P' : AxiomPolicy} {rp : Replay}
    {thy2 : Thy} {st2 : Std}
    (hinv : SealedReplayInv ρ P rp)
    (hext : ThyExtends rp.kern.thy thy2) (hw2 : ThyWellFormed thy2)
    (hag : SymEnvAgreeOnThy rp.kern.thy ρ ρ')
    (hsub : ∀ s, P s → P' s) :
    SealedReplayInv ρ' P' ⟨⟨thy2, rp.kern.pol, st2⟩, rp.tables, rp.book⟩ where
  thy_wf := hw2
  types_ok := fun i ty ht => (hinv.types_ok i ty ht).mono hext
  terms_ok := fun i tm ht =>
    let ⟨⟨wt⟩, hf⟩ := hinv.terms_ok i tm ht
    ⟨⟨wtermOfAgree hag hf wt⟩, hf.mono hext⟩
  thms_ok := fun i th d ht =>
    let ⟨hw, hd⟩ := hinv.thms_ok i th d ht
    ⟨(hw.of_agree hag).mono hext, (hd.of_agree hag hw.asl_formed hw.concl_formed).mono hsub⟩
  emitted_ok := fun th hm =>
    let ⟨hw, hd⟩ := hinv.emitted_ok th hm
    ⟨(hw.of_agree hag).mono hext, (hd.of_agree hag hw.asl_formed hw.concl_formed).mono hsub⟩

theorem coreContext_selection_none :
    ContextControls.coreContext.signature.constants selectionConstant = none := by
  have hne : selectionConstant ≠ OpenTheory.Const.equality := by
    intro h
    have hn : OpenTheory.Name.global "@" = OpenTheory.Name.global "=" := congrArg constantName h
    simp [OpenTheory.Name.global] at hn
  simp [ContextControls.coreContext, ContextControls.baseContext, ContextControls.booleanContext,
    TheoryContext.addConstant, TheoryContext.addTypeOperator, TheoryContext.empty,
    Signature.addConstant, Signature.addTypeOperator, OpenTheory.Const.same_eq_true_iff, hne]

/-- Primitive declaration licences for `ContextControls.coreContext` (the exact initial theory
of `HOLLightKernel.module`: `bool/0`, `fun/2`, `= : 'a -> 'a -> bool`, no selection constant). -/
def corePrimitives : Primitives ContextControls.coreContext where
  functionArity := ContextControls.core_includes.1 _ _ ContextControls.function_registered
  equalityParameter := ContextControls.equalityParameter
  equalityRegistered := ContextControls.baseContext.addConstant_registered _ _ _ _
  selectionParameter := ContextControls.equalityParameter
  selectionDeclaration := Or.inl coreContext_selection_none

/-- Unrestricted chronological invariant for every sealed HOLR v1 replay state (arbitrary
interleaving of `NEW_TYPE`, `NEW_CONSTANT`, `NEW_DEFINITION`, `NEW_TYPEDEF`, and inference). -/
structure SealedHistoryInv (rp : Replay) : Prop where
  pol_sealed : rp.kern.pol = .sealed
  state_exists : ∃ (final : TheoryContext)
      (ρ : SymEnv)
      (records : List OpenTheory.Theorem)
      (schemas : List (HOL.ClosedFormula OpenTheory.Symbol)),
      Nonempty (ExtendedHistory ContextControls.coreContext final records schemas) ∧
      ThyCtxAligned rp.kern.thy final ρ ∧
      SealedReplayInv ρ (fun s => ∃ rec ∈ records, rec.sequent = s) rp

private theorem sealed_execRel_ok_same_policy {ρ : SymEnv} {P : AxiomPolicy} {rp rp2 : Replay} {r : Record}
    (hinv : SealedReplayInv ρ P rp) (hpol : rp.kern.pol = .sealed)
    (hnot_thy : ¬ (∃ n k, r = .newType n k) ∧ ¬ (∃ n y, r = .newConstant n y) ∧
      ¬ (∃ t, r = .newDefinition t) ∧ ¬ (∃ a b c h, r = .newTypedef a b c h))
    (hex : ExecRel rp r (.ok rp2)) :
    rp2.kern.thy = rp.kern.thy ∧ rp2.kern.pol = .sealed ∧ SealedReplayInv ρ P rp2 := by
  generalize hx_eq : Exec.ok rp2 = x at hex
  have getTy : ∀ {y ty}, getType? rp.tables y = some ty → FormedTyInThy rp.kern.thy ty :=
    fun hg => sealedReplayInv_getType hinv hg
  have getTys : ∀ {ns args}, getTypes? rp.tables ns = some args → FormedTysInThy rp.kern.thy args := by
    intro ns; induction ns with
    | nil => intro args h; cases h; trivial
    | cons n rest ih =>
      intro args h; simp only [getTypes?, bind, Option.bind] at h
      cases h1 : getType? rp.tables n with
      | none => simp [h1] at h
      | some ty =>
        rw [h1] at h
        cases h2 : getTypes? rp.tables rest with
        | none => simp [h2] at h
        | some rs => simp only [h2, pure, Option.some.injEq] at h; subst h; exact ⟨getTy h1, ih h2⟩
  have getTm : ∀ {t tm}, getTerm? rp.tables t = some tm → Nonempty (WTerm ρ tm) ∧ FormedTermInThy rp.kern.thy tm :=
    fun hg => sealedReplayInv_getTerm hinv hg
  have getTh : ∀ {i th d}, getThm? rp.tables i = some (th, d) → WThm ρ rp.kern.thy th ∧ DerivesThm P ρ th :=
    fun hg => sealedReplayInv_getThm hinv hg
  have getTyPs : ∀ {ps theta}, getTyPairs? rp.tables ps = some theta → FormedTyPairsInThy rp.kern.thy theta := by
    intro ps; induction ps with
    | nil => intro _ h; cases h; trivial
    | cons a b rest ih =>
      intro _ h; simp only [getTyPairs?, bind, Option.bind] at h
      cases h1 : getType? rp.tables a with
      | none => simp [h1] at h
      | some ta =>
        rw [h1] at h
        cases h2 : getType? rp.tables b with
        | none => simp [h2] at h
        | some tb =>
          rw [h2] at h
          cases h3 : getTyPairs? rp.tables rest with
          | none => simp [h3] at h
          | some rs => simp only [h3, pure, Option.some.injEq] at h; subst h; exact ⟨getTy h1, ih h3⟩
  have getTmPs : ∀ {ps theta}, getTmPairs? rp.tables ps = some theta → WTmPairs ρ theta ∧ FormedTmPairsInThy rp.kern.thy theta := by
    intro ps; induction ps with
    | nil => intro _ h; cases h; exact ⟨trivial, trivial⟩
    | cons a b rest ih =>
      intro _ h; simp only [getTmPairs?, bind, Option.bind] at h
      cases h1 : getTerm? rp.tables a with
      | none => simp [h1] at h
      | some ta =>
        rw [h1] at h
        cases h2 : getTerm? rp.tables b with
        | none => simp [h2] at h
        | some tb =>
          rw [h2] at h
          cases h3 : getTmPairs? rp.tables rest with
          | none => simp [h3] at h
          | some rs =>
            simp only [h3, pure, Option.some.injEq] at h; subst h
            have hta := getTm h1; have htb := getTm h2; have hrs := ih h3
            exact ⟨⟨hta.1, htb.1, hrs.1⟩, ⟨hta.2, hrs.2⟩⟩
  have putTy : ∀ {ty}, FormedTyInThy rp.kern.thy ty → SealedReplayInv ρ P (putType rp ty) := fun hty =>
    ⟨hinv.thy_wf, fun i t ht => by
      simp only [putType, tableGet_tablePut] at ht
      split at ht
      · cases ht; exact hty
      · exact hinv.types_ok i t ht,
     hinv.terms_ok, hinv.thms_ok, hinv.emitted_ok⟩
  have putTm : ∀ {tm}, WTerm ρ tm → FormedTermInThy rp.kern.thy tm → SealedReplayInv ρ P (putTerm rp tm) := fun wt hf =>
    ⟨hinv.thy_wf, hinv.types_ok,
     fun i t ht => by
      simp only [putTerm, tableGet_tablePut] at ht
      split at ht
      · cases ht; exact ⟨⟨wt⟩, hf⟩
      · exact hinv.terms_ok i t ht,
     hinv.thms_ok, hinv.emitted_ok⟩
  cases hex with
  | name => cases hx_eq; exact ⟨rfl, hpol, ⟨hinv.thy_wf, hinv.types_ok, hinv.terms_ok, hinv.thms_ok, hinv.emitted_ok⟩⟩
  | tyvar _ => cases hx_eq; exact ⟨rfl, hpol, putTy trivial⟩
  | @tyapp _ _ s args _ hargs =>
    cases hmk : mkType rp.kern.thy s args with
    | fail _ => simp [execTy, hmk] at hx_eq
    | ok ty =>
      simp only [execTy, hmk, Exec.ok.injEq] at hx_eq; subst hx_eq
      exact ⟨rfl, hpol, putTy (mkType_formed (getTys hargs) hmk)⟩
  | @var _ _ s ty _ hty => cases hx_eq; exact ⟨rfl, hpol, putTm (WTerm.mkVar ρ s ty) (getTy hty)⟩
  | @const _ _ s ty _ hty =>
    cases hmk : mkConstAt rp.kern.thy s ty with
    | fail _ => simp [execTm, hmk] at hx_eq
    | ok tm =>
      simp only [execTm, hmk, Exec.ok.injEq] at hx_eq; subst hx_eq
      have hcf := mkConstAt_formed (getTy hty) hmk
      unfold mkConstAt at hmk
      cases hg : getConstType rp.kern.thy.ccs s with
      | none => simp [hg] at hmk
      | some g =>
        simp only [hg] at hmk
        cases hm : tyMatch g ty .nil with
        | fail => simp [hm] at hmk
        | ok _ => simp only [hm, TR.ok.injEq] at hmk; subst hmk; exact ⟨rfl, hpol, putTm (WTerm.mkConst ρ s ty) hcf⟩
  | @comb _ _ f x tr hf hx hmk =>
    cases tr with
    | fail _ => simp [execTm] at hx_eq
    | ok tm =>
      simp only [execTm, Exec.ok.injEq] at hx_eq; subst hx_eq
      obtain ⟨⟨wf⟩, hff⟩ := getTm hf; obtain ⟨⟨wx⟩, hxf⟩ := getTm hx
      unfold mkComb? at hmk; simp only [wf.typeOf_eq] at hmk
      cases hdf : destFunTy wf.htype with
      | notFun => simp [hdf] at hmk
      | funParts d rr =>
        simp only [hdf, wx.typeOf_eq] at hmk
        cases hdom : tyEq d wx.htype with
        | no => simp [hdom] at hmk
        | yes =>
          simp only [hdom, Option.some.injEq, TR.ok.injEq] at hmk; subst hmk
          exact ⟨rfl, hpol, putTm (WTerm.mkComb wf wx hdf hdom) ⟨hff, hxf⟩⟩
  | @abs _ _ v x hv hx =>
    cases v with
    | Const _ _ | Comb _ _ | Abs _ _ => simp [mkAbs, execTm] at hx_eq
    | Var n ty =>
      simp only [mkAbs, execTm, Exec.ok.injEq] at hx_eq; subst hx_eq
      obtain ⟨_, hvf⟩ := getTm hv; obtain ⟨⟨wx⟩, hxf⟩ := getTm hx
      exact ⟨rfl, hpol, putTm (WTerm.mkAbs n ty wx) ⟨hvf, hxf⟩⟩
  | @refl _ x th hx hr =>
    cases hx_eq; obtain ⟨⟨wx⟩, hxf⟩ := getTm hx
    obtain ⟨hwth, hdth⟩ := reflRule_sound (P := P) hinv.thy_wf hr wx hxf
    exact ⟨rfl, hpol, sealedReplayInv_putThm hinv hwth hdth⟩
  | @trans _ _ t1 t2 d1 d2 kr h1 h2 hr =>
    cases kr with
    | fail _ => simp [execKr] at hx_eq
    | ok th =>
      simp only [execKr, Exec.ok.injEq] at hx_eq; subst hx_eq
      obtain ⟨hw1, hd1⟩ := getTh h1; obtain ⟨hw2, hd2⟩ := getTh h2
      obtain ⟨hwth, hdth⟩ := transRule_sound hinv.thy_wf hr hw1 hw2 hd1 hd2
      exact ⟨rfl, hpol, sealedReplayInv_putThm hinv hwth hdth⟩
  | @mkComb _ _ t1 t2 d1 d2 kr h1 h2 hr =>
    cases kr with
    | fail _ => simp [execKr] at hx_eq
    | ok th =>
      simp only [execKr, Exec.ok.injEq] at hx_eq; subst hx_eq
      obtain ⟨hw1, hd1⟩ := getTh h1; obtain ⟨hw2, hd2⟩ := getTh h2
      obtain ⟨hwth, hdth⟩ := mkCombRule_sound hinv.thy_wf hr hw1 hw2 hd1 hd2
      exact ⟨rfl, hpol, sealedReplayInv_putThm hinv hwth hdth⟩
  | @eqMp _ _ t1 t2 d1 d2 kr h1 h2 hr =>
    cases kr with
    | fail _ => simp [execKr] at hx_eq
    | ok th =>
      simp only [execKr, Exec.ok.injEq] at hx_eq; subst hx_eq
      obtain ⟨hw1, hd1⟩ := getTh h1; obtain ⟨hw2, hd2⟩ := getTh h2
      obtain ⟨hwth, hdth⟩ := eqMpRule_sound hinv.thy_wf hr hw1 hw2 hd1 hd2
      exact ⟨rfl, hpol, sealedReplayInv_putThm hinv hwth hdth⟩
  | @deductAntisym _ _ t1 t2 th d1 d2 h1 h2 hr =>
    cases hx_eq
    obtain ⟨hw1, hd1⟩ := getTh h1; obtain ⟨hw2, hd2⟩ := getTh h2
    obtain ⟨hwth, hdth⟩ := deductAntisymRule_sound hinv.thy_wf hr hw1 hw2 hd1 hd2
    exact ⟨rfl, hpol, sealedReplayInv_putThm hinv hwth hdth⟩
  | @absRule _ _ v th d kr hv hth hr =>
    cases kr with
    | fail _ => simp [execKr] at hx_eq
    | ok th' =>
      simp only [execKr, Exec.ok.injEq] at hx_eq; subst hx_eq
      obtain ⟨_, hvf⟩ := getTm hv; obtain ⟨hw1, hd1⟩ := getTh hth
      obtain ⟨hwth, hdth⟩ := absRule_sound hinv.thy_wf hr hvf hw1 hd1
      exact ⟨rfl, hpol, sealedReplayInv_putThm hinv hwth hdth⟩
  | @beta _ x kr hx hr =>
    cases kr with
    | fail _ => simp [execKr] at hx_eq
    | ok th' =>
      simp only [execKr, Exec.ok.injEq] at hx_eq; subst hx_eq
      obtain ⟨⟨wx⟩, hxf⟩ := getTm hx
      obtain ⟨hwth, hdth⟩ := betaRule_sound (P := P) hinv.thy_wf hr wx hxf
      exact ⟨rfl, hpol, sealedReplayInv_putThm hinv hwth hdth⟩
  | @assume _ x kr hx hr =>
    cases kr with
    | fail _ => simp [execKr] at hx_eq
    | ok th' =>
      simp only [execKr, Exec.ok.injEq] at hx_eq; subst hx_eq
      obtain ⟨⟨wx⟩, hxf⟩ := getTm hx
      obtain ⟨hwth, hdth⟩ := assumeRule_sound (P := P) hr wx hxf
      exact ⟨rfl, hpol, sealedReplayInv_putThm hinv hwth hdth⟩
  | @instType _ _ theta th th2 d hps hth hr =>
    cases hx_eq
    obtain ⟨hw1, hd1⟩ := getTh hth
    obtain ⟨hwth, hdth⟩ := instTypeRule_sound hr (getTyPs hps) hw1 hd1
    exact ⟨rfl, hpol, sealedReplayInv_putThm hinv hwth hdth⟩
  | @inst _ _ theta th d kr hps hth hr =>
    cases kr with
    | fail _ => simp [execKr] at hx_eq
    | ok th' =>
      simp only [execKr, Exec.ok.injEq] at hx_eq; subst hx_eq
      obtain ⟨hwt, hft⟩ := getTmPs hps; obtain ⟨hw1, hd1⟩ := getTh hth
      obtain ⟨hwth, hdth⟩ := instRule_sound hr hwt hft hw1 hd1
      exact ⟨rfl, hpol, sealedReplayInv_putThm hinv hwth hdth⟩
  | newTypeOk _ _ => exact absurd ⟨_, _, rfl⟩ hnot_thy.1
  | newTypeFail _ _ => cases hx_eq
  | newConstantOk _ _ _ => exact absurd ⟨_, _, rfl⟩ hnot_thy.2.1
  | newConstantFail _ _ _ => cases hx_eq
  | newAxiomFail _ _ => cases hx_eq
  | newAxiomSealed _ _ _ => cases hx_eq
  | newAxiomOpen _ _ hp => rw [hpol] at hp; cases hp
  | newAxiomStandardOk _ _ hp _ => rw [hpol] at hp; cases hp
  | newAxiomStandardFail _ _ _ _ => cases hx_eq
  | newDefinitionOk _ _ => exact absurd ⟨_, rfl⟩ hnot_thy.2.2.1
  | newDefinitionFail _ _ => cases hx_eq
  | newTypedefOk _ _ _ _ _ => exact absurd ⟨_, _, _, _, rfl⟩ hnot_thy.2.2.2
  | newTypedefFail _ _ _ _ _ => cases hx_eq
  | newTypedefPartial _ _ _ _ _ => cases hx_eq
  | policyBad _ => cases hx_eq
  | @policyTighten _ p _ _ hgt =>
    rw [hpol] at hgt; cases p <;> exact absurd hgt (by decide)
  | policyKeep _ _ _ => cases hx_eq; exact ⟨rfl, hpol, hinv⟩
  | expect _ _ _ => unfold execCheck at hx_eq; split at hx_eq <;> cases hx_eq; exact ⟨rfl, hpol, hinv⟩
  | expectAlpha _ _ _ => unfold execCheck at hx_eq; split at hx_eq <;> cases hx_eq; exact ⟨rfl, hpol, hinv⟩
  | expectAxioms _ => unfold execCheck at hx_eq; split at hx_eq <;> cases hx_eq; exact ⟨rfl, hpol, hinv⟩
  | expectRefused => unfold execCheck at hx_eq; split at hx_eq <;> cases hx_eq; exact ⟨rfl, hpol, hinv⟩
  | label _ => cases hx_eq; exact ⟨rfl, hpol, ⟨hinv.thy_wf, hinv.types_ok, hinv.terms_ok, hinv.thms_ok, hinv.emitted_ok⟩⟩
  | @emit h th d hth =>
    cases hx_eq
    obtain ⟨hwth, hdth⟩ := getTh hth
    refine ⟨rfl, hpol, ⟨hinv.thy_wf, hinv.types_ok, hinv.terms_ok, hinv.thms_ok, ?_⟩⟩
    intro t hm; simp only [thmsToList, List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact ⟨hwth, hdth⟩
    · exact hinv.emitted_ok t hm
  | @dropType i =>
    cases hx_eq
    refine ⟨rfl, hpol, ⟨hinv.thy_wf, ?_, hinv.terms_ok, hinv.thms_ok, hinv.emitted_ok⟩⟩
    intro j ty hj
    simp only [tableGet_tableSet] at hj
    split at hj
    · cases hj
    · exact hinv.types_ok j ty hj
  | @dropTerm i =>
    cases hx_eq
    refine ⟨rfl, hpol, ⟨hinv.thy_wf, hinv.types_ok, ?_, hinv.thms_ok, hinv.emitted_ok⟩⟩
    intro j tm hj
    simp only [tableGet_tableSet] at hj
    split at hj
    · cases hj
    · exact hinv.terms_ok j tm hj
  | @dropThm i =>
    cases hx_eq
    refine ⟨rfl, hpol, ⟨hinv.thy_wf, hinv.types_ok, hinv.terms_ok, ?_, hinv.emitted_ok⟩⟩
    intro j th d hj
    simp only [tableGet_tableSet] at hj
    split at hj
    · cases hj
    · exact hinv.thms_ok j th d hj

private theorem sealedHistoryInv_step_ok {rp rp2 : Replay} {r : Record}
    (hinv : SealedHistoryInv rp)
    (hex : ExecRel rp r (.ok rp2)) :
    SealedHistoryInv rp2 := by
  obtain ⟨final, ρ, records, schemas, ⟨hist⟩, halign, hrep⟩ := hinv.state_exists
  by_cases hthy : (∃ n k, r = .newType n k) ∨ (∃ n y, r = .newConstant n y) ∨
      (∃ t, r = .newDefinition t) ∨ (∃ a b c h, r = .newTypedef a b c h)
  · rcases hthy with ⟨nId, kVal, rfl⟩ | ⟨nId, yId, rfl⟩ | ⟨tId, rfl⟩ | ⟨aId, bId, cId, hId, rfl⟩
    · -- `NEW_TYPE` (allowed at ANY point in the stream!)
      cases hex with
      | @newTypeOk _ _ s thy2 _ hnt =>
        obtain ⟨hext, hw2, hnone, _⟩ := newType_sound hrep.thy_wf hnt
        obtain ⟨hfresh, hop_eq⟩ := halign.typeOp_fresh s hnone
        let op : OpenTheory.TypeOp := .mk (holUserName s) .undefined
        have hnb : op ≠ OpenTheory.TypeOp.bool := fun h =>
          holUserName_ne_global s "bool" (congrArg operatorName h)
        have hnf : op ≠ OpenTheory.TypeOp.function := fun h =>
          holUserName_ne_global s "->" (congrArg operatorName h)
        let final' := final.addTypeOperator op (val kVal) hfresh
        have hinc' : final.signature.Includes final'.signature := final.addTypeOperator_includes op (val kVal) hfresh
        have halign' : ThyCtxAligned thy2 final' ρ := by
          unfold newType at hnt; rw [hnone] at hnt; cases hnt
          refine ⟨halign.nameAligned, ?_, ?_, ?_, ?_⟩
          · intro m km hm
            simp only [getTypeArity] at hm
            cases heq : strEq s m with
            | yes =>
              have hsm := (strEq_eq_yes_iff s m).mp heq; subst hsm
              simp only [heq, Option.some.injEq] at hm; subst hm
              rw [hop_eq]; exact final.addTypeOperator_registered op (val kVal) hfresh
            | no => simp only [heq] at hm; exact hinc'.1 _ _ (halign.typeOp_reg m km hm)
          · intro m g hg; exact hinc'.2 _ _ (halign.const_reg m g hg)
          · intro m hm
            simp only [getTypeArity] at hm
            cases heq : strEq s m with
            | yes => simp [heq] at hm
            | no =>
              simp only [heq] at hm
              have hne : s ≠ m := fun h => by subst h; rw [strEq_refl] at heq; cases heq
              obtain ⟨hfm, hopm⟩ := halign.typeOp_fresh m hm
              refine ⟨?_, hopm⟩
              simp only [final', TheoryContext.addTypeOperator, operatorName, op, Finset.mem_insert, not_or]
              exact ⟨fun h => hne (holUserName_injective (by injection h)).symm, hfm⟩
          · intro m hm
            obtain ⟨hfm, hcm⟩ := halign.const_fresh m hm
            refine ⟨?_, hcm⟩
            simp only [final', TheoryContext.addTypeOperator, Finset.mem_insert, not_or]
            exact ⟨(by intro h; cases h), hfm⟩
        have hrep' := sealedReplayInv_of_agree (st2 := stdAfterNewType rp.kern.std s kVal) hrep hext hw2
          ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩ (fun _ h => h)
        exact ⟨hinv.pol_sealed, final', ρ, records, schemas,
          ⟨ExtendedHistory.primitiveType hist op (val kVal) hnb hnf hfresh⟩, halign', hrep'⟩
    · -- `NEW_CONSTANT` (allowed at ANY point in the stream!)
      cases hex with
      | @newConstantOk _ _ s ty thy2 _ hty hnc =>
        have htyf := sealedReplayInv_getType hrep hty
        obtain ⟨hext, hw2, hnone, _⟩ := newConstant_sound hrep.thy_wf htyf hnc
        obtain ⟨hfresh, hcs_eq⟩ := halign.const_fresh s hnone
        let c : OpenTheory.Const := .mk (holUserName s) .undefined
        have htf_ot : TypeFormed final.signature (toOTTy ρ ty) := formedTy_to_TypeFormed halign htyf
        have hne_sel : c ≠ selectionConstant := fun h =>
          holUserName_ne_global s "@" (congrArg constantName h)
        let final' := final.addConstant c (toOTTy ρ ty) htf_ot hfresh
        have hinc' : final.signature.Includes final'.signature := final.addConstant_includes c (toOTTy ρ ty) htf_ot hfresh
        have halign' : ThyCtxAligned thy2 final' ρ := by
          unfold newConstant at hnc; rw [hnone] at hnc; cases hnc
          refine ⟨halign.nameAligned, ?_, ?_, ?_, ?_⟩
          · intro m km hm; exact hinc'.1 _ _ (halign.typeOp_reg m km hm)
          · intro m g hg
            simp only [getConstType] at hg
            cases heq : strEq s m with
            | yes =>
              have hsm := (strEq_eq_yes_iff s m).mp heq; subst hsm
              simp only [heq, Option.some.injEq] at hg; subst hg
              rw [hcs_eq]; exact final.addConstant_registered c (toOTTy ρ ty) htf_ot hfresh
            | no => simp only [heq] at hg; exact hinc'.2 _ _ (halign.const_reg m g hg)
          · intro m hm
            obtain ⟨hfm, hopm⟩ := halign.typeOp_fresh m hm
            refine ⟨?_, hopm⟩
            simp only [final', TheoryContext.addConstant, Finset.mem_insert, not_or]
            exact ⟨(by intro h; cases h), hfm⟩
          · intro m hm
            simp only [getConstType] at hm
            cases heq : strEq s m with
            | yes => simp [heq] at hm
            | no =>
              simp only [heq] at hm
              have hne : s ≠ m := fun h => by subst h; rw [strEq_refl] at heq; cases heq
              obtain ⟨hfm, hcm⟩ := halign.const_fresh m hm
              refine ⟨?_, hcm⟩
              simp only [final', TheoryContext.addConstant, constantName, c, Finset.mem_insert, not_or]
              exact ⟨fun h => hne (holUserName_injective (by injection h)).symm, hfm⟩
        have hrep' := sealedReplayInv_of_agree (st2 := stdAfterNewConstant rp.kern.std s ty) hrep hext hw2
          ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩ (fun _ h => h)
        exact ⟨hinv.pol_sealed, final', ρ, records, schemas,
          ⟨ExtendedHistory.primitiveConstant hist c (toOTTy ρ ty) htf_ot hne_sel hfresh⟩, halign', hrep'⟩
    · -- `NEW_DEFINITION`
      cases hex with
      | @newDefinitionOk _ x thy2 th hx hnd =>
        obtain ⟨⟨wx⟩, hxf⟩ := sealedReplayInv_getTerm hrep hx
        unfold newBasicDefinition? at hnd
        cases hsp : splitEq x with
        | noEqn => simp [hsp] at hnd
        | eqn op l r =>
          simp only [hsp] at hnd
          cases l with
          | Const _ _ | Comb _ _ | Abs _ _ => simp at hnd
          | Var n ty =>
            cases hfr : freesin .tmnil r with
            | no => simp [hfr] at hnd
            | yes =>
              simp only [hfr] at hnd
              cases hsub : tySubset (typeVarsInTerm r) (tyvars ty) with
              | no => simp [hsub] at hnd
              | yes =>
                simp only [hsub] at hnd
                cases hnc : newConstant rp.kern.thy n ty with
                | fail _ => simp [hnc] at hnd
                | ok thy1 =>
                  simp only [hnc] at hnd
                  cases hsafe : safeMkEq? (.Const n ty) r with
                  | none => simp [hsafe] at hnd
                  | some e =>
                    simp only [hsafe, Option.some.injEq, ThyThmR.ok.injEq] at hnd
                    obtain ⟨rfl, rfl⟩ := hnd
                    obtain ⟨eqTy, rfl, rfl⟩ := splitEq_eq_eqn_iff.mp hsp
                    obtain ⟨wl, wr, hlr, _, _⟩ := wx.destEq (formedTerm_eqConst_shape hrep.thy_wf hxf.1.1)
                    have hwl_ty : wl.htype = ty := Option.some.inj wl.typeOf_eq.symm
                    have hty_r : ty = wr.htype := hwl_ty.symm.trans hlr
                    obtain ⟨hext1, hw1, hnone_n, hget1⟩ := newConstant_sound hrep.thy_wf hxf.1.2 hnc
                    obtain ⟨hfresh_n, _⟩ := halign.const_fresh n hnone_n
                    have hn_ne_eq : n ≠ nmEq := by
                      intro h; subst h; rw [hrep.thy_wf.eqDecl] at hnone_n; cases hnone_n
                    have hrf_ann : AnnotationsFormed final.signature wr.canon.term :=
                      formedTerm_to_AnnotationsFormed halign hxf.2 wr
                    obtain ⟨witnesses, hchk_src⟩ := checkSource_complete final.signature wr.checked hrf_ann
                    have hclosed : wr.canon.term.HasNoFreeVariables := by
                      rw [← wr.toDB_eq]; exact hasNoFreeVariables_of_freesin_nil ρ wr.toSrc hfr
                    have htv_sub : wr.canon.term.typeVariables ⊆ wr.canon.ty.typeVariables := by
                      rw [← wr.toDB_eq, wr.ty_eq, ← hty_r]
                      exact typeVariables_subset_of_tySubset ρ wr.toSrc hsub
                    have hadm_some : (admitConstantInTheory final witnesses (holUserName n) wr.src).isSome = true := by
                      rw [admitConstantInTheory_isSome_iff]
                      refine ⟨wr.canon, hchk_src, ?_, hfresh_n, wr.canon, wr.checked, hclosed, htv_sub⟩
                      rw [wr.ty_eq, ← hty_r]; exact formedTy_to_TypeFormed halign hxf.1.2
                    obtain ⟨res, hacc⟩ := Option.isSome_iff_exists.mp hadm_some
                    have hres := admitConstantInTheory_result hacc
                    obtain ⟨def_c, eq_c, hdef_chk, _, _, hconst_eq, heq_sem, hparts⟩ :=
                      checkConstantDefinition_result hres.2.2.2.2.1
                    have hdef_eq : def_c = wr.canon := Option.some.inj (hdef_chk.symm.trans wr.checked)
                    subst hdef_eq
                    have hres_def : res.definition = wr.canon :=
                      Option.some.inj ((checkSource_sound _ _ hres.1).1.symm.trans wr.checked)
                    have hcn : constantName res.output.constant = holUserName n := by rw [hconst_eq]; rfl
                    let ρ' := symEnvUpdateConst ρ halign.nameAligned n hn_ne_eq res.output.constant hcn
                    have hag : SymEnvAgreeOnThy rp.kern.thy ρ ρ' := by
                      refine ⟨fun _ _ _ => rfl, fun m g hg => ?_⟩
                      have hne : m ≠ n := fun h => by subst h; rw [hnone_n] at hg; cases hg
                      simp [ρ', symEnvUpdateConst, hne]
                    let thy_new : Thy := ⟨thy1.tcs, thy1.ccs, thy1.axioms, .cons ⟨.tmnil, e⟩ thy1.defs⟩
                    have hext12 : ThyExtends thy1 thy_new := ⟨fun _ _ h => h, fun _ _ h => h⟩
                    have hext2 : ThyExtends rp.kern.thy thy_new := hext1.trans hext12
                    have hw2 : ThyWellFormed thy_new :=
                      ⟨hw1.boolDecl, hw1.funDecl, hw1.eqDecl, fun m g hg => (hw1.constsFormed m g hg).mono hext12⟩
                    have halign' : ThyCtxAligned thy_new res.context ρ' := by
                      have hthy1_eq : thy1 = ⟨rp.kern.thy.tcs, .cons n ty rp.kern.thy.ccs, rp.kern.thy.axioms, rp.kern.thy.defs⟩ := by
                        unfold newConstant at hnc; rw [hnone_n] at hnc; cases hnc; rfl
                      refine ⟨symEnvUpdateConst_nameAligned ρ halign.nameAligned n hn_ne_eq res.output.constant hcn, ?_, ?_, ?_, ?_⟩
                      · intro m km hm
                        have hm0 : getTypeArity rp.kern.thy.tcs m = some km := by simpa [thy_new, hthy1_eq] using hm
                        exact hres.2.2.1.1 _ _ (halign.typeOp_reg m km hm0)
                      · intro m g hg
                        simp only [thy_new, hthy1_eq, getConstType] at hg
                        cases heq : strEq n m with
                        | yes =>
                          have hnm := (strEq_eq_yes_iff n m).mp heq; subst hnm
                          simp only [heq, Option.some.injEq] at hg; subst hg
                          have hty_ag : toOTTy ρ' ty = res.definition.ty := by
                            rw [toOTTy_eq_of_agree hag hxf.1.2, hres_def, wr.ty_eq, ← hty_r]
                          rw [hty_ag]; simpa [ρ', symEnvUpdateConst] using hres.2.2.2.2.2.1
                        | no =>
                          simp only [heq] at hg
                          have hne : m ≠ n := fun h => by subst h; rw [strEq_refl] at heq; cases heq
                          rw [toOTTy_eq_of_agree hag (hrep.thy_wf.constsFormed m g hg)]
                          simpa [ρ', symEnvUpdateConst, hne] using hres.2.2.1.2 _ _ (halign.const_reg m g hg)
                      · intro m hm
                        have hm0 : getTypeArity rp.kern.thy.tcs m = none := by simpa [thy_new, hthy1_eq] using hm
                        obtain ⟨hfm, hopm⟩ := halign.typeOp_fresh m hm0
                        refine ⟨?_, hopm⟩
                        rw [hres.2.2.2.1]; simp only [Finset.mem_insert, not_or]; exact ⟨(by intro h; cases h), hfm⟩
                      · intro m hm
                        simp only [thy_new, hthy1_eq, getConstType] at hm
                        cases heq : strEq n m with
                        | yes => simp [heq] at hm
                        | no =>
                          simp only [heq] at hm
                          have hne : m ≠ n := fun h => by subst h; rw [strEq_refl] at heq; cases heq
                          obtain ⟨hfm, hcm⟩ := halign.const_fresh m hm
                          refine ⟨?_, by simp [ρ', symEnvUpdateConst, hne, hcm]⟩
                          rw [hres.2.2.2.1]; simp only [Finset.mem_insert, not_or]
                          exact ⟨fun h => hne (holUserName_injective (by injection h)), hfm⟩
                    let hwc' : WTerm ρ' (.Const n ty) := WTerm.mkConst ρ' n ty
                    let wr' : WTerm ρ' r := wtermOfAgree hag hxf.2 wr
                    have hwr'_ty : wr'.htype = wr.htype := wtermOfAgree_htype hag hxf.2 wr
                    have he_eq' := safeMkEq_eq_mkSafeEq hwc' wr' hsafe
                    let we' : WTerm ρ' e := he_eq' ▸ WTerm.mkSafeEq hwc' wr' (hty_r.trans hwr'_ty.symm)
                    have hwe'_bool : we'.htype = boolTy := by subst he_eq'; rfl
                    have hwe'_canon : we'.canon = res.output.definitionTheorem.sequent.concl := by
                      apply CanonicalTerm.ext_term
                      have hsem_e := WTerm.mkSafeEq_semantics hwc' wr' (hty_r.trans hwr'_ty.symm)
                      have hterm_we : we'.canon.term =
                          CanonicalTerm.equalityDB hwc'.canon.ty hwc'.canon.term wr'.canon.term := by
                        subst he_eq'; exact hsem_e.2
                      rw [hterm_we, hparts.2.2, heq_sem.2]
                      have hty_c : hwc'.canon.ty = wr.canon.ty := by
                        simp only [hwc', WTerm.mkConst]
                        rw [toOTTy_eq_of_agree hag hxf.1.2, wr.ty_eq, ← hty_r]
                      have htm_c : hwc'.canon.term = .const res.output.constant wr.canon.ty := by
                        have hty1 : toOTTy ρ' ty = wr.canon.ty := by
                          rw [toOTTy_eq_of_agree hag hxf.1.2, wr.ty_eq, ← hty_r]
                        simp only [hwc', WTerm.mkConst, hty1]
                        simp only [ρ', symEnvUpdateConst, ↓reduceIte]
                      have hwr'_c : wr'.canon.term = wr.canon.term := rfl
                      rw [hty_c, htm_c, hwr'_c]; rfl
                    have hseq_def : OpenTheory.Sequent.mk ∅ we'.canon = res.output.definitionTheorem.sequent := by
                      cases hsq : res.output.definitionTheorem.sequent with
                      | mk hyp concl =>
                        have hhyp : hyp = ∅ := by simpa [hsq] using hres.2.2.2.2.2.2.2
                        have hconcl : we'.canon = concl := by simpa [hsq] using hwe'_canon
                        simp [hhyp, hconcl]
                    have hcf_n : FormedTermInThy thy_new (.Const n ty) := by
                      refine ⟨(hxf.1.2 : FormedTyInThy rp.kern.thy ty).mono hext2, ty, .nil, hget1, ?_⟩
                      exact toOTTy_injective ρ' _ _ (by rw [toOTTy_typeSubst]; simp [toOTTyPairs, SourceSubstitution.apply_type, typeAction_nil])
                    have hfe : FormedTermInThy thy_new e := formedTerm_safeMkEq hw2 hcf_n (hxf.2.mono hext2) hsafe
                    let records' := records ++ [res.output.definitionTheorem]
                    let schemas' := schemas ++ [DefinitionHistorySchemas.constantSchema res]
                    let P' : AxiomPolicy := fun s => ∃ rec ∈ records', rec.sequent = s
                    have hsubP : ∀ s, (∃ rec ∈ records, rec.sequent = s) → P' s :=
                      fun s ⟨rec, hm, hs⟩ => ⟨rec, List.mem_append_left _ hm, hs⟩
                    have hrep1 := sealedReplayInv_of_agree
                      (st2 := stdAfterNewDefinition rp.kern.std (.Comb (.Comb (.Const nmEq eqTy) (.Var n ty)) r))
                      hrep hext2 hw2 hag hsubP
                    have hwth : WThm ρ' thy_new ⟨.tmnil, e⟩ :=
                      wthm_mk (fun _ h => by simp [tmsToList] at h) (by simp [SortedAlpha, tmsToList])
                        (fun _ h => by simp [tmsToList] at h) we' hwe'_bool hfe
                    have hdth : DerivesThm P' ρ' ⟨.tmnil, e⟩ :=
                      derivesThm_of_axiom (P := P') we' hwe'_bool
                        ⟨res.output.definitionTheorem, List.mem_append_right _ List.mem_cons_self, hseq_def.symm⟩
                    have hist' : ExtendedHistory ContextControls.coreContext res.context records' schemas' :=
                      ExtendedHistory.constant hist witnesses (holUserName n) wr.src res hacc
                    exact ⟨hinv.pol_sealed, res.context, ρ', records', schemas', ⟨hist'⟩,
                      halign', sealedReplayInv_putThm hrep1 hwth hdth⟩
    · -- `NEW_TYPEDEF`
      cases hex with
      | @newTypedefOk _ _ _ _ tn an rn th t1 t2 d thy2 _ _ _ hth hntd =>
        obtain ⟨hwth, hdth⟩ := sealedReplayInv_getThm hrep hth
        unfold newBasicTypeDefinition? at hntd
        cases hcan : flOr (canGetConst rp.kern.thy.ccs an) (canGetConst rp.kern.thy.ccs rn) with
        | yes => simp [hcan] at hntd
        | no =>
          simp only [hcan] at hntd
          cases hasl : th.asl with
          | tmcons _ _ => simp [hasl] at hntd
          | tmnil =>
            simp only [hasl] at hntd
            cases hc : th.concl with
            | Var _ _ | Const _ _ | Abs _ _ => simp [hc] at hntd
            | Comb p x =>
              simp only [hc] at hntd
              cases hfr : freesin .tmnil p with
              | no => simp [hfr] at hntd
              | yes =>
                simp only [hfr] at hntd
                set stvs := tySort (typeVarsInTerm p)
                set k := tyLength stvs
                cases hnt : newType rp.kern.thy tn k with
                | fail _ => simp [hnt] at hntd
                | ok thy1 =>
                  simp only [hnt] at hntd
                  cases htx : typeOf? x with
                  | none => simp [htx] at hntd
                  | some rty =>
                    simp only [htx] at hntd
                    set aty' : HTy := .Tyapp tn stvs
                    set absty := mkFunTy rty aty'
                    cases hnc1 : newConstant thy1 an absty with
                    | fail _ => simp [hnc1] at hntd
                    | ok thy2' =>
                      simp only [hnc1] at hntd
                      set repty := mkFunTy aty' rty
                      cases hnc2 : newConstant thy2' rn repty with
                      | fail _ => simp [hnc2] at hntd
                      | ok thy3 =>
                        simp only [hnc2] at hntd
                        set absTm : HTerm := .Const an absty
                        set repTm : HTerm := .Const rn repty
                        set va : HTerm := .Var nmSmallA aty'
                        set vr : HTerm := .Var nmSmallR rty
                        cases he1 : safeMkEq? (.Comb absTm (.Comb repTm va)) va with
                        | none => simp [he1] at hntd
                        | some e1 =>
                          simp only [he1] at hntd
                          cases hinner : safeMkEq? (.Comb repTm (.Comb absTm vr)) vr with
                          | none => simp [hinner] at hntd
                          | some inner =>
                            simp only [hinner] at hntd
                            cases he2 : safeMkEq? (.Comb p vr) inner with
                            | none => simp [he2] at hntd
                            | some e2 =>
                              simp only [he2, Option.some.injEq, TydefR.ok.injEq] at hntd
                              obtain ⟨rfl, rfl, rfl⟩ := hntd
                              rcases th with ⟨asl', concl'⟩; dsimp only at hasl hc; subst hasl; subst hc
                              have hpxf : FormedTermInThy rp.kern.thy (.Comb p x) := hwth.concl_formed
                              obtain ⟨wpx⟩ := hwth.concl_wt
                              have hpx_bool : wpx.htype = boolTy := hwth.concl_bool wpx
                              obtain ⟨wp, wx, dp, rp_ty, hpfun, hdp, hrp, happ⟩ := wpx.destComb
                              have hrty_eq : wx.htype = rty := wterm_typeOf_eq wx htx
                              have hwp_ty : wp.htype = mkFunTy rty boolTy := by
                                rw [destFunTy_eq_funParts_iff.mp hpfun, hdp, hrty_eq, hrp, hpx_bool]
                              obtain ⟨Texist, hTexist_seq, hTexist_der⟩ := hdth
                              have hTexist_eq : Texist.sequent = ⟨∅, wpx.canon⟩ := by
                                have h1 := toOTSequent?_eq_some wpx
                                simp only [toHypFinset] at h1
                                exact Option.some.inj (hTexist_seq.symm.trans h1)
                              obtain ⟨hext1, hw1, hnone_tn, hget_tn⟩ := newType_sound hrep.thy_wf hnt
                              have hstvs_f : FormedTysInThy thy1 stvs :=
                                formedTys_of_only_tyvar stvs (fun t ht => typeVarsInTerm_only_var p t ((mem_tysToList_tySort t _).mp ht))
                              have haty_f : FormedTyInThy thy1 aty' := ⟨⟨k, hget_tn, tyLength_val stvs⟩, hstvs_f⟩
                              have hrty_f : FormedTyInThy thy1 rty := (formedTy_typeOf? hrep.thy_wf hpxf.2 htx).mono hext1
                              have habsty_f : FormedTyInThy thy1 absty := formedTy_mkFunTy hw1 hrty_f haty_f
                              obtain ⟨hext2, hw2, hnone_an1, hget_an⟩ := newConstant_sound hw1 habsty_f hnc1
                              have hrepty_f : FormedTyInThy thy2' repty :=
                                formedTy_mkFunTy hw2 (haty_f.mono hext2) (hrty_f.mono hext2)
                              obtain ⟨hext3, hw3, hnone_rn2, hget_rn⟩ := newConstant_sound hw2 hrepty_f hnc2
                              have hext13 : ThyExtends rp.kern.thy thy3 := hext1.trans (hext2.trans hext3)
                              have hnone_an : getConstType rp.kern.thy.ccs an = none := by
                                unfold newType at hnt; rw [hnone_tn] at hnt; cases hnt; exact hnone_an1
                              have hnone_rn : getConstType rp.kern.thy.ccs rn = none := by
                                cases hget : getConstType rp.kern.thy.ccs rn with
                                | none => rfl
                                | some g =>
                                  have h1 := (hext1.trans hext2).2 rn g hget
                                  rw [hnone_rn2] at h1; cases h1
                              have han_ne_rn : an ≠ rn := by
                                intro h; subst h; rw [hget_an] at hnone_rn2; cases hnone_rn2
                              have htn_nb : tn ≠ nmBool := by
                                intro h; subst h; rw [hrep.thy_wf.boolDecl] at hnone_tn; cases hnone_tn
                              have htn_nf : tn ≠ nmFun := by
                                intro h; subst h; rw [hrep.thy_wf.funDecl] at hnone_tn; cases hnone_tn
                              have han_ne : an ≠ nmEq := by
                                intro h; subst h; rw [hrep.thy_wf.eqDecl] at hnone_an; cases hnone_an
                              have hrn_ne : rn ≠ nmEq := by
                                intro h; subst h; rw [hrep.thy_wf.eqDecl] at hnone_rn; cases hnone_rn
                              obtain ⟨hfresh_tn, _⟩ := halign.typeOp_fresh tn hnone_tn
                              obtain ⟨hfresh_an, _⟩ := halign.const_fresh an hnone_an
                              obtain ⟨hfresh_rn, _⟩ := halign.const_fresh rn hnone_rn
                              obtain ⟨hsort, htymap, htvlen, htvnd⟩ := tySort_eq_sortedParameters ρ wp.toSrc
                              let tvNames := (tyVarStrs stvs).map OpenTheory.Name.global
                              let request : TypeOperatorDefinitionRequest :=
                                { typeName := holUserName tn
                                  abstractionName := holUserName an
                                  representationName := holUserName rn
                                  typeVariables := tvNames
                                  predicateSource := wp.src
                                  existence := Texist }
                              have happ_req : CanonicalTerm.ApplicationSemantics wp.canon wx.canon request.existence.sequent.concl := by
                                simpa [request, hTexist_eq] using happ
                              obtain ⟨witnesses, hreal⟩ := exists_instanceWitnesses final.signature
                              have hadm_some : (admitSourceTypeInTheory final witnesses request).isSome = true := by
                                rw [admitSourceTypeInTheory_isSome_eq,
                                  admitTypeInTheory_eq_fromApplication final witnesses request wp.canon wx.canon happ_req,
                                  admitTypeInTheoryFromApplication_isSome_iff]
                                refine ⟨annotationsFormedB_complete final.signature witnesses hreal (formedTerm_to_AnnotationsFormed halign hpxf.1 wp),
                                  annotationsFormedB_complete final.signature witnesses hreal (formedTerm_to_AnnotationsFormed halign hpxf.2 wx),
                                  ?_, ?_, ?_, ?_, hsort⟩
                                · rw [wx.ty_eq, hrty_eq]
                                  exact formedTy_to_TypeFormed halign (formedTy_typeOf? hrep.thy_wf hpxf.2 htx)
                                · have hfun := halign.typeOp_reg nmFun (.nb0 (.nb1 .nz)) hrep.thy_wf.funDecl
                                  simpa [ρ.fun_eq, val] using hfun
                                · exact ⟨hfresh_tn, hfresh_an, hfresh_rn, fun h => han_ne_rn (holUserName_injective h)⟩
                                · refine ⟨wp.canon, wx.canon, happ_req, wp.checked, by simp [request, hTexist_eq], ?_, ?_, ?_, ?_⟩
                                  · show request.existence.sequent.concl.ty = OpenTheory.Ty.bool
                                    rw [show request.existence.sequent.concl = wpx.canon by simp [request, hTexist_eq],
                                      wpx.ty_eq, hpx_bool, toOTTy_boolTy]
                                  · rw [← wp.toDB_eq]; exact hasNoFreeVariables_of_freesin_nil ρ wp.toSrc hfr
                                  · exact htvnd.map (fun a b h => congrArg OpenTheory.Name.component h)
                                  · rw [← wp.toDB_eq]
                                    show tvNames.toFinset = (wp.src.toDB []).typeVariables
                                    rw [show tvNames = DefinitionAdapters.sortedParameters wp.src from hsort]
                                    exact DefinitionAdapters.sortedParameters_support wp.src
                              obtain ⟨res, hacc⟩ := Option.isSome_iff_exists.mp hadm_some
                              have hres := admitSourceTypeInTheory_result hacc
                              have hpt := admitSourceTypeInTheory_pointwise hacc
                              have hcore_eq : admitTypeInTheoryFromApplication final witnesses request wp.canon wx.canon happ_req = some res.core := by
                                rw [← admitTypeInTheory_eq_fromApplication]; exact hres.2.1
                              have hcore_res := admitTypeInTheoryFromApplication_result hcore_eq
                              have hreg := admitTypeInTheoryFromApplication_registered hcore_eq
                              have hopn : operatorName res.output.typeOperator = holUserName tn := by rw [hpt.1]; rfl
                              have habsn : constantName res.output.abstractionConstant = holUserName an := by rw [hpt.2.1]; rfl
                              have hrepn : constantName res.output.representationConstant = holUserName rn := by rw [hpt.2.2.1]; rfl
                              let ρ1 := symEnvUpdateTypeOp ρ halign.nameAligned tn htn_nb htn_nf res.output.typeOperator hopn
                              have hal1 := symEnvUpdateTypeOp_nameAligned ρ halign.nameAligned tn htn_nb htn_nf res.output.typeOperator hopn
                              let ρ2 := symEnvUpdateConst ρ1 hal1 an han_ne res.output.abstractionConstant habsn
                              have hal2 := symEnvUpdateConst_nameAligned ρ1 hal1 an han_ne res.output.abstractionConstant habsn
                              let ρ' := symEnvUpdateConst ρ2 hal2 rn hrn_ne res.output.representationConstant hrepn
                              have hal' := symEnvUpdateConst_nameAligned ρ2 hal2 rn hrn_ne res.output.representationConstant hrepn
                              have hag : SymEnvAgreeOnThy rp.kern.thy ρ ρ' := by
                                refine ⟨fun m km hm => ?_, fun m g hg => ?_⟩
                                · have hne : m ≠ tn := fun h => by subst h; rw [hnone_tn] at hm; cases hm
                                  simp [ρ', ρ2, ρ1, symEnvUpdateConst, symEnvUpdateTypeOp, hne]
                                · have hne1 : m ≠ an := fun h => by subst h; rw [hnone_an] at hg; cases hg
                                  have hne2 : m ≠ rn := fun h => by subst h; rw [hnone_rn] at hg; cases hg
                                  simp [ρ', ρ2, ρ1, symEnvUpdateConst, symEnvUpdateTypeOp, hne1, hne2]
                              have hstvs_ag : toOTTyList ρ' stvs = tvNames.map OpenTheory.Ty.var := by
                                have aux : ∀ l : Tys, (∀ t ∈ tysToList l, ∃ m, t = .Tyvar m) → toOTTyList ρ' l = toOTTyList ρ l :=
                                  fun l hl => toOTTyList_eq_of_agree hag (formedTys_of_only_tyvar l hl)
                                rw [aux stvs (fun t ht => typeVarsInTerm_only_var p t ((mem_tysToList_tySort t _).mp ht)), htymap]
                              have hcarrier : toOTTy ρ' aty' = OpenTheory.Ty.op res.output.typeOperator (tvNames.map OpenTheory.Ty.var) := by
                                rw [show aty' = .Tyapp tn stvs from rfl, toOTTy, hstvs_ag]
                                simp only [ρ', ρ2, ρ1, symEnvUpdateConst, symEnvUpdateTypeOp, ↓reduceIte]
                              have hrty_ag : toOTTy ρ' rty = wx.canon.ty := by
                                rw [toOTTy_eq_of_agree hag (formedTy_typeOf? hrep.thy_wf hpxf.2 htx), ← hrty_eq, wx.ty_eq]
                              have halign' : ThyCtxAligned thy3 res.context ρ' := by
                                have hthy1_eq : thy1 = ⟨.cons tn k rp.kern.thy.tcs, rp.kern.thy.ccs, rp.kern.thy.axioms, rp.kern.thy.defs⟩ := by
                                  unfold newType at hnt; rw [hnone_tn] at hnt; cases hnt; rfl
                                have hthy2_eq : thy2' = ⟨thy1.tcs, .cons an absty thy1.ccs, thy1.axioms, thy1.defs⟩ := by
                                  unfold newConstant at hnc1; rw [hnone_an1] at hnc1; cases hnc1; rfl
                                have hthy3_eq : thy3 = ⟨thy2'.tcs, .cons rn repty thy2'.ccs, thy2'.axioms, thy2'.defs⟩ := by
                                  unfold newConstant at hnc2; rw [hnone_rn2] at hnc2; cases hnc2; rfl
                                have hres_out_op : res.core.output.typeOperator = res.output.typeOperator := by
                                  have h1 := checkTypeOperatorDefinition_result hcore_res.2.2.2.2.2.2.1
                                  obtain ⟨sp, sw, sapp, sbool, _, _, _, _, _, heqo⟩ := h1
                                  have hpv := makeTypeOperatorDefinition_provenance request sp sw sapp sbool
                                  rw [← heqo] at hpv; rw [hpv.1, hpt.1]
                                have hres_out_abs : res.core.output.abstractionConstant = res.output.abstractionConstant := by
                                  obtain ⟨sp, sw, sapp, sbool, _, _, _, _, _, heqo⟩ := checkTypeOperatorDefinition_result hcore_res.2.2.2.2.2.2.1
                                  have hpv := makeTypeOperatorDefinition_provenance request sp sw sapp sbool
                                  rw [← heqo] at hpv; rw [hpv.2.1, hpt.2.1, hres_out_op, hpt.1]
                                have hres_out_rep : res.core.output.representationConstant = res.output.representationConstant := by
                                  obtain ⟨sp, sw, sapp, sbool, _, _, _, _, _, heqo⟩ := checkTypeOperatorDefinition_result hcore_res.2.2.2.2.2.2.1
                                  have hpv := makeTypeOperatorDefinition_provenance request sp sw sapp sbool
                                  rw [← heqo] at hpv; rw [hpv.2.2.1, hpt.2.2.1, hres_out_op, hpt.1]
                                refine ⟨hal', ?_, ?_, ?_, ?_⟩
                                · intro m km hm
                                  simp only [hthy3_eq, hthy2_eq, hthy1_eq, getTypeArity] at hm
                                  cases heq : strEq tn m with
                                  | yes =>
                                    have htm := (strEq_eq_yes_iff tn m).mp heq; subst htm
                                    simp only [heq, Option.some.injEq] at hm; subst hm
                                    have hkval : val k = tvNames.length := by
                                      simp only [k, tyLength_val, tvNames, List.length_map]; exact htvlen.symm
                                    rw [hkval]
                                    simpa [ρ', ρ2, ρ1, symEnvUpdateConst, symEnvUpdateTypeOp, hres_out_op, request] using hreg.1
                                  | no =>
                                    simp only [heq] at hm
                                    have hne : m ≠ tn := fun h => by subst h; rw [strEq_refl] at heq; cases heq
                                    simpa [ρ', ρ2, ρ1, symEnvUpdateConst, symEnvUpdateTypeOp, hne] using
                                      hres.1.1 _ _ (halign.typeOp_reg m km hm)
                                · intro m g hg
                                  simp only [hthy3_eq, hthy2_eq, hthy1_eq, getConstType] at hg
                                  cases heq1 : strEq rn m with
                                  | yes =>
                                    have hrm := (strEq_eq_yes_iff rn m).mp heq1; subst hrm
                                    simp only [heq1, Option.some.injEq] at hg; subst hg
                                    have hrepty_ot : toOTTy ρ' repty = .function (OpenTheory.Ty.op res.output.typeOperator (tvNames.map OpenTheory.Ty.var)) wx.canon.ty := by
                                      simp only [repty, toOTTy_mkFunTy, hcarrier, hrty_ag]
                                    rw [hrepty_ot]
                                    simpa [ρ', ρ2, ρ1, symEnvUpdateConst, symEnvUpdateTypeOp, hres_out_rep, hres_out_op, hcore_res.2.1, request] using hreg.2.2
                                  | no =>
                                    simp only [heq1] at hg
                                    have hne_rn : m ≠ rn := fun h => by subst h; rw [strEq_refl] at heq1; cases heq1
                                    cases heq2 : strEq an m with
                                    | yes =>
                                      have ham := (strEq_eq_yes_iff an m).mp heq2; subst ham
                                      simp only [heq2, Option.some.injEq] at hg; subst hg
                                      have habsty_ot : toOTTy ρ' absty = .function wx.canon.ty (OpenTheory.Ty.op res.output.typeOperator (tvNames.map OpenTheory.Ty.var)) := by
                                        simp only [absty, toOTTy_mkFunTy, hcarrier, hrty_ag]
                                      rw [habsty_ot]
                                      simpa [ρ', ρ2, ρ1, symEnvUpdateConst, symEnvUpdateTypeOp, hne_rn, hres_out_abs, hres_out_op, hcore_res.2.1, request] using hreg.2.1
                                    | no =>
                                      simp only [heq2] at hg
                                      have hne_an : m ≠ an := fun h => by subst h; rw [strEq_refl] at heq2; cases heq2
                                      rw [toOTTy_eq_of_agree hag (hrep.thy_wf.constsFormed m g hg)]
                                      simpa [ρ', ρ2, ρ1, symEnvUpdateConst, symEnvUpdateTypeOp, hne_rn, hne_an] using
                                        hres.1.2 _ _ (halign.const_reg m g hg)
                                · intro m hm
                                  simp only [hthy3_eq, hthy2_eq, hthy1_eq, getTypeArity] at hm
                                  cases heq : strEq tn m with
                                  | yes => simp [heq] at hm
                                  | no =>
                                    simp only [heq] at hm
                                    have hne : m ≠ tn := fun h => by subst h; rw [strEq_refl] at heq; cases heq
                                    obtain ⟨hfm, hopm⟩ := halign.typeOp_fresh m hm
                                    refine ⟨?_, by simp [ρ', ρ2, ρ1, symEnvUpdateConst, symEnvUpdateTypeOp, hne, hopm]⟩
                                    rw [hcore_res.2.2.2.2.2.1]
                                    simp only [extendTypeNames, request, Finset.mem_insert, not_or]
                                    exact ⟨fun h => hne (holUserName_injective (by injection h)),
                                      (by intro h; cases h), (by intro h; cases h), hfm⟩
                                · intro m hm
                                  simp only [hthy3_eq, hthy2_eq, hthy1_eq, getConstType] at hm
                                  cases heq1 : strEq rn m with
                                  | yes => simp [heq1] at hm
                                  | no =>
                                    simp only [heq1] at hm
                                    have hne_rn : m ≠ rn := fun h => by subst h; rw [strEq_refl] at heq1; cases heq1
                                    cases heq2 : strEq an m with
                                    | yes => simp [heq2] at hm
                                    | no =>
                                      simp only [heq2] at hm
                                      have hne_an : m ≠ an := fun h => by subst h; rw [strEq_refl] at heq2; cases heq2
                                      obtain ⟨hfm, hcm⟩ := halign.const_fresh m hm
                                      refine ⟨?_, by simp [ρ', ρ2, ρ1, symEnvUpdateConst, symEnvUpdateTypeOp, hne_rn, hne_an, hcm]⟩
                                      rw [hcore_res.2.2.2.2.2.1]
                                      simp only [extendTypeNames, request, Finset.mem_insert, not_or]
                                      exact ⟨(by intro h; cases h),
                                        fun h => hne_an (holUserName_injective (by injection h)),
                                        fun h => hne_rn (holUserName_injective (by injection h)), hfm⟩
                              have hts_nil : ∀ t : HTy, typeSubst .nil t = t := fun t =>
                                toOTTy_injective ρ' _ _ (by rw [toOTTy_typeSubst]; simp [toOTTyPairs, SourceSubstitution.apply_type, typeAction_nil])
                              have habs_f : FormedTermInThy thy3 absTm :=
                                ⟨habsty_f.mono (hext2.trans hext3), absty, .nil, hext3.2 _ _ hget_an, hts_nil absty⟩
                              have hrep_f : FormedTermInThy thy3 repTm :=
                                ⟨hrepty_f.mono hext3, repty, .nil, hget_rn, hts_nil repty⟩
                              have hva_f : FormedTermInThy thy3 va := haty_f.mono (hext2.trans hext3)
                              have hvr_f : FormedTermInThy thy3 vr := hrty_f.mono (hext2.trans hext3)
                              have hfe1 : FormedTermInThy thy3 e1 :=
                                formedTerm_safeMkEq hw3 (l := .Comb absTm (.Comb repTm va)) (r := va)
                                  ⟨habs_f, ⟨hrep_f, hva_f⟩⟩ hva_f he1
                              have hfinner : FormedTermInThy thy3 inner :=
                                formedTerm_safeMkEq hw3 (l := .Comb repTm (.Comb absTm vr)) (r := vr)
                                  ⟨hrep_f, ⟨habs_f, hvr_f⟩⟩ hvr_f hinner
                              have hfe2 : FormedTermInThy thy3 e2 :=
                                formedTerm_safeMkEq hw3 (l := .Comb p vr) (r := inner)
                                  ⟨hpxf.1.mono hext13, hvr_f⟩ hfinner he2
                              let wp' : WTerm ρ' p := wtermOfAgree hag hpxf.1 wp
                              have hwp'_ty : wp'.htype = mkFunTy rty boolTy := (wtermOfAgree_htype hag hpxf.1 wp).trans hwp_ty
                              let wabs := WTerm.mkConst ρ' an absty
                              let wrep := WTerm.mkConst ρ' rn repty
                              let wva := WTerm.mkVar ρ' nmSmallA aty'
                              let wvr := WTerm.mkVar ρ' nmSmallR rty
                              let wrepa := WTerm.mkComb wrep wva (destFunTy_eq_funParts_iff.mpr rfl) (tyEq_refl _)
                              let wabsrepa := WTerm.mkComb wabs wrepa (destFunTy_eq_funParts_iff.mpr rfl) (tyEq_refl _)
                              have he1_eq := safeMkEq_eq_mkSafeEq wabsrepa wva he1
                              let we1 : WTerm ρ' e1 := he1_eq ▸ WTerm.mkSafeEq wabsrepa wva rfl
                              have hwe1_bool : we1.htype = boolTy := by subst he1_eq; rfl
                              let wabsr := WTerm.mkComb wabs wvr (destFunTy_eq_funParts_iff.mpr rfl) (tyEq_refl _)
                              let wrepabsr := WTerm.mkComb wrep wabsr (destFunTy_eq_funParts_iff.mpr rfl) (tyEq_refl _)
                              have hinner_eq := safeMkEq_eq_mkSafeEq wrepabsr wvr hinner
                              let winner : WTerm ρ' inner := hinner_eq ▸ WTerm.mkSafeEq wrepabsr wvr rfl
                              have hwinner_bool : winner.htype = boolTy := by subst hinner_eq; rfl
                              let wpr := WTerm.mkComb wp' wvr (destFunTy_eq_funParts_iff.mpr hwp'_ty) (tyEq_refl _)
                              have he2_eq := safeMkEq_eq_mkSafeEq wpr winner he2
                              let we2 : WTerm ρ' e2 := he2_eq ▸ WTerm.mkSafeEq wpr winner hwinner_bool.symm
                              have hwe2_bool : we2.htype = boolTy := by subst he2_eq; rfl
                              have hnm_a : toOTVarName nmSmallA = OpenTheory.Name.global "a" := by decide
                              have hnm_r : toOTVarName nmSmallR = OpenTheory.Name.global "r" := by decide
                              have habs_sym : ρ'.constSym an = res.output.abstractionConstant := by
                                simp [ρ', ρ2, ρ1, symEnvUpdateConst, han_ne_rn]
                              have hrep_sym : ρ'.constSym rn = res.output.representationConstant := by
                                simp [ρ', ρ2, ρ1, symEnvUpdateConst]
                              have hwe1_canon : we1.canon = res.output.abstractionRepresentationTheorem.sequent.concl := by
                                apply CanonicalTerm.ext_term
                                have h1 : we1.canon.term =
                                    CanonicalTerm.equalityDB wabsrepa.canon.ty wabsrepa.canon.term wva.canon.term := by
                                  subst he1_eq; exact (WTerm.mkSafeEq_semantics wabsrepa wva rfl).2
                                rw [h1, hpt.2.2.2.1]
                                simp only [wabsrepa, wrepa, wabs, wrep, wva, WTerm.mkComb, WTerm.mkConst, WTerm.mkVar,
                                  absty, repty, toOTTy_mkFunTy, hcarrier, hrty_ag, hnm_a, habs_sym, hrep_sym,
                                  hpt.1, hpt.2.1, hpt.2.2.1, hcore_res.2.1, request]
                              have hwe2_canon : we2.canon = res.output.representationAbstractionTheorem.sequent.concl := by
                                apply CanonicalTerm.ext_term
                                have h2 : we2.canon.term =
                                    CanonicalTerm.equalityDB wpr.canon.ty wpr.canon.term winner.canon.term := by
                                  subst he2_eq; exact (WTerm.mkSafeEq_semantics wpr winner hwinner_bool.symm).2
                                have hi : winner.canon.term =
                                    CanonicalTerm.equalityDB wrepabsr.canon.ty wrepabsr.canon.term wvr.canon.term := by
                                  subst hinner_eq; exact (WTerm.mkSafeEq_semantics wrepabsr wvr rfl).2
                                rw [h2, hi, hpt.2.2.2.2]
                                have hwp'_term : wp'.canon.term = res.core.predicate.term := by
                                  rw [hcore_res.1]; rfl
                                simp only [wpr, wrepabsr, wabsr, wabs, wrep, wvr, WTerm.mkComb, WTerm.mkConst, WTerm.mkVar,
                                  absty, repty, toOTTy_mkFunTy, toOTTy_boolTy, hcarrier, hrty_ag, hnm_r,
                                  habs_sym, hrep_sym, hpt.1, hpt.2.1, hpt.2.2.1, hcore_res.2.1, hwp'_term, request]
                              have hseq1 : OpenTheory.Sequent.mk ∅ we1.canon = res.output.abstractionRepresentationTheorem.sequent := by
                                cases hsq : res.output.abstractionRepresentationTheorem.sequent with
                                | mk hyp concl =>
                                  have hhyp : hyp = ∅ := by
                                    have h1 := hres.2.2.2.2.1; rw [hsq] at h1
                                    simpa [request, hTexist_eq] using h1
                                  have hconcl : we1.canon = concl := by simpa [hsq] using hwe1_canon
                                  simp [hhyp, hconcl]
                              have hseq2 : OpenTheory.Sequent.mk ∅ we2.canon = res.output.representationAbstractionTheorem.sequent := by
                                cases hsq : res.output.representationAbstractionTheorem.sequent with
                                | mk hyp concl =>
                                  have hhyp : hyp = ∅ := by
                                    have h1 := hres.2.2.2.2.2; rw [hsq] at h1
                                    simpa [request, hTexist_eq] using h1
                                  have hconcl : we2.canon = concl := by simpa [hsq] using hwe2_canon
                                  simp [hhyp, hconcl]
                              let records' := records ++
                                [res.output.abstractionRepresentationTheorem, res.output.representationAbstractionTheorem]
                              let schemas' := schemas ++
                                [abstractionRepresentationSchema (request := request) (result := res) TypeSubst.empty,
                                 representationAbstractionSchema hacc TypeSubst.empty]
                              let P' : AxiomPolicy := fun s => ∃ rec ∈ records', rec.sequent = s
                              have hsubP : ∀ s, (∃ rec ∈ records, rec.sequent = s) → P' s :=
                                fun s ⟨rec, hm, hs⟩ => ⟨rec, List.mem_append_left _ hm, hs⟩
                              have hrep1 := sealedReplayInv_of_agree (st2 := rp.kern.std) hrep hext13 hw3 hag hsubP
                              have hwt1 : WThm ρ' thy3 ⟨.tmnil, e1⟩ :=
                                wthm_mk (fun _ h => by simp [tmsToList] at h) (by simp [SortedAlpha, tmsToList])
                                  (fun _ h => by simp [tmsToList] at h) we1 hwe1_bool hfe1
                              have hwt2 : WThm ρ' thy3 ⟨.tmnil, e2⟩ :=
                                wthm_mk (fun _ h => by simp [tmsToList] at h) (by simp [SortedAlpha, tmsToList])
                                  (fun _ h => by simp [tmsToList] at h) we2 hwe2_bool hfe2
                              have hdt1 : DerivesThm P' ρ' ⟨.tmnil, e1⟩ :=
                                derivesThm_of_axiom (P := P') we1 hwe1_bool
                                  ⟨res.output.abstractionRepresentationTheorem,
                                   List.mem_append_right _ List.mem_cons_self, hseq1.symm⟩
                              have hdt2 : DerivesThm P' ρ' ⟨.tmnil, e2⟩ :=
                                derivesThm_of_axiom (P := P') we2 hwe2_bool
                                  ⟨res.output.representationAbstractionTheorem,
                                   List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self), hseq2.symm⟩
                              have hist' : ExtendedHistory ContextControls.coreContext res.context records' schemas' :=
                                ExtendedHistory.typeOfConfigured hist corePrimitives
                                  (fun s => ∃ rec ∈ records, rec.sequent = s) (fun _ h => h)
                                  witnesses request res hacc hTexist_der
                              exact ⟨hinv.pol_sealed, res.context, ρ', records', schemas', ⟨hist'⟩,
                                halign', sealedReplayInv_putThm (sealedReplayInv_putThm hrep1 hwt1 hdt1) hwt2 hdt2⟩
  · -- All other records preserve `thy`, `pol`, `final`, `ρ`, `hist`, `records`, `schemas` identically!
    have hnot : ¬ (∃ n k, r = .newType n k) ∧ ¬ (∃ n y, r = .newConstant n y) ∧
        ¬ (∃ t, r = .newDefinition t) ∧ ¬ (∃ a b c h, r = .newTypedef a b c h) := by
      refine ⟨fun h => hthy (Or.inl h), fun h => hthy (Or.inr (Or.inl h)),
              fun h => hthy (Or.inr (Or.inr (Or.inl h))), fun h => hthy (Or.inr (Or.inr (Or.inr h)))⟩
    obtain ⟨hthy_eq, hpol_eq, hrep'⟩ := sealed_execRel_ok_same_policy hrep hinv.pol_sealed hnot hex
    exact ⟨hpol_eq, final, ρ, records, schemas, ⟨hist⟩, hthy_eq.symm ▸ halign, hrep'⟩

private theorem sealedReplayInv_commitOk {ρ : SymEnv} {P : AxiomPolicy} {rp : Replay}
    (h : SealedReplayInv ρ P rp) : SealedReplayInv ρ P (commitOk rp) :=
  ⟨h.thy_wf, h.types_ok, h.terms_ok, h.thms_ok, h.emitted_ok⟩

private theorem sealedReplayInv_commitFailed {ρ : SymEnv} {P : AxiomPolicy} {rp : Replay}
    (h : SealedReplayInv ρ P rp) (o : Out) (lr2 : Flag) :
    SealedReplayInv ρ P (commitFailed rp o lr2) := by
  cases o with
  | none => exact ⟨h.thy_wf, h.types_ok, h.terms_ok, h.thms_ok, h.emitted_ok⟩
  | type =>
    refine ⟨h.thy_wf, ?_, h.terms_ok, h.thms_ok, h.emitted_ok⟩
    intro i ty ht
    simp only [commitFailed, putFailed, tableGet_tablePut] at ht
    split at ht
    · cases ht
    · exact h.types_ok i ty ht
  | term =>
    refine ⟨h.thy_wf, h.types_ok, ?_, h.thms_ok, h.emitted_ok⟩
    intro i tm ht
    simp only [commitFailed, putFailed, tableGet_tablePut] at ht
    split at ht
    · cases ht
    · exact h.terms_ok i tm ht
  | thm =>
    refine ⟨h.thy_wf, h.types_ok, h.terms_ok, ?_, h.emitted_ok⟩
    intro i th d ht
    simp only [commitFailed, putFailed, tableGet_tablePut] at ht
    split at ht
    · cases ht
    · exact h.thms_ok i th d ht
  | thm2 =>
    refine ⟨h.thy_wf, h.types_ok, h.terms_ok, ?_, h.emitted_ok⟩
    intro i th d ht
    simp only [commitFailed, putFailed, tableGet_tablePut] at ht
    split at ht
    · cases ht
    · split at ht
      · cases ht
      · exact h.thms_ok i th d ht

private theorem sealedHistoryInv_step_continue {rp rp2 : Replay} {r : Record}
    (hinv : SealedHistoryInv rp)
    (hstep : StepRel rp r (.continue rp2)) :
    SealedHistoryInv rp2 := by
  cases hstep with
  | depfail _ | refusedProbe _ _ _ | checkFailedProbe _ _ _ =>
    obtain ⟨final, ρ, records, schemas, ⟨hist⟩, halign, hrep⟩ := hinv.state_exists
    exact ⟨hinv.pol_sealed, final, ρ, records, schemas, ⟨hist⟩, halign,
      sealedReplayInv_commitFailed hrep _ _⟩
  | ok _ hex =>
    have h1 := sealedHistoryInv_step_ok hinv hex
    obtain ⟨final, ρ, records, schemas, ⟨hist⟩, halign, hrep⟩ := h1.state_exists
    exact ⟨h1.pol_sealed, final, ρ, records, schemas, ⟨hist⟩, halign,
      sealedReplayInv_commitOk hrep⟩

private theorem sealed_runRel_accepted {rp : Replay} {rs : Records} {t : Terminal}
    {nr : BNat} {emitted : Thms}
    (hinv : SealedHistoryInv rp)
    (hrun : RunRel rp rs t (.accepted nr emitted)) :
    ∃ (final : TheoryContext)
      (ρ : SymEnv)
      (records : List OpenTheory.Theorem)
      (schemas : List (HOL.ClosedFormula OpenTheory.Symbol)),
      Nonempty (ExtendedHistory ContextControls.coreContext final records schemas) ∧
      SymEnvNameAligned ρ ∧
      ∀ th ∈ thmsToList emitted,
        Nonempty (WTerm ρ th.concl) ∧
        ∃ seq : OpenTheory.Sequent,
          toOTSequent? ρ th = some seq ∧
          TranslatedProvable (UniversalDefinitionHistory.schemaBackground schemas) seq := by
  generalize hv : Verdict.accepted nr emitted = v at hrun
  induction hrun with
  | @nilOk rp' =>
    unfold finish at hv
    cases hord : ordIsEq (cmpNat rp'.book.nfailed .nz) with
    | no => rw [hord] at hv; cases hv
    | yes =>
      rw [hord] at hv; cases hv
      obtain ⟨final, ρ, records, schemas, ⟨hist⟩, halign, hrep⟩ := hinv.state_exists
      refine ⟨final, ρ, records, schemas, ⟨hist⟩, halign.nameAligned, ?_⟩
      intro th hm
      rw [thmsToList_thmsRev, thmsToList, List.append_nil, List.mem_reverse] at hm
      obtain ⟨hwth, T, hseq, hder⟩ := hrep.emitted_ok th hm
      exact ⟨hwth.concl_wt, T.sequent, hseq,
        hist.configured_kernel_provable corePrimitives (fun s => ∃ rec ∈ records, rec.sequent = s) (fun _ h => h) hder⟩
  | nilMalformed => cases hv
  | @consContinue rp1 rp2 r rest t' v' hstep _ ih =>
    exact ih (sealedHistoryInv_step_continue hinv hstep) hv
  | consStop hstep =>
    cases hstep <;> cases hv

/-- **Headline Theorem 2 (`holModule_sealed_sound_and_consistent`):**
For **every** decoded HOLR v1 stream accepted by `HOLLightKernel.module` under `host = .sealed`
(with **no** phase restrictions on `NEW_TYPE`/`NEW_CONSTANT` vs `NEW_DEFINITION`/`NEW_TYPEDEF`),
there exist an `ExtendedHistory` from `coreContext`, a name-aligned symbol environment `ρ`, and
constructed full-domain Henkin models `M` such that:
1. Every emitted theorem is syntactically provable in `schemaBackground schemas`;
2. Every constructed model `M` has `FullDomains`, validates `schemaBackground schemas`, and
   satisfies the translation of every emitted hypothesis-free theorem;
3. Falsity `.bot` is NOT provable in `schemaBackground schemas`. -/
theorem holModule_sealed_sound_and_consistent (decoded : Decoded)
    {nr : BNat} {emitted : Thms}
    (hchk : CheckRel .sealed decoded (.accepted nr emitted)) :
    ∃ (final : TheoryContext)
      (ρ : SymEnv)
      (records : List OpenTheory.Theorem)
      (schemas : List (HOL.ClosedFormula OpenTheory.Symbol))
      (hist : ExtendedHistory ContextControls.coreContext final records schemas),
      SymEnvNameAligned ρ ∧
      (∀ th ∈ thmsToList emitted,
        Nonempty (WTerm ρ th.concl) ∧
        ∃ seq : OpenTheory.Sequent,
          toOTSequent? ρ th = some seq ∧
          TranslatedProvable (UniversalDefinitionHistory.schemaBackground schemas) seq) ∧
      (∀ (other : TypeFamilySemantics.OperatorFamilies.{0}) (assignment : TypeFamilySemantics.Assignment.{0}),
        let M := ExtendedHistory.model corePrimitives hist other assignment
        M.FullDomains ∧
        (∀ formula ∈ UniversalDefinitionHistory.schemaBackground schemas, M.models formula) ∧
        (∀ th ∈ thmsToList emitted, th.asl = .tmnil →
          ∀ seq formula, toOTSequent? ρ th = some seq →
            TranslatesCompositionally [] seq.concl.term .prop formula →
            M.models formula)) ∧
      ¬ HOL.ClosedTheorySet.Provable (UniversalDefinitionHistory.schemaBackground schemas)
          (.bot : HOL.ClosedFormula OpenTheory.Symbol) := by
  cases hchk with
  | ok hrun =>
    rename_i pol mode rs t
    have hpol_eq : policyMax .sealed pol = .sealed := rfl
    have hinit_rep : SealedReplayInv SymEnv.base (fun s => ∃ rec ∈ ([] : List OpenTheory.Theorem), rec.sequent = s)
        (initialReplay (policyMax .sealed pol) mode) :=
      { thy_wf := initialTheory_wellFormed
        types_ok := fun _ _ h => by simp [initialReplay, emptyTable, tableGet, trieGet] at h
        terms_ok := fun _ _ h => by simp [initialReplay, emptyTable, tableGet, trieGet] at h
        thms_ok := fun _ _ _ h => by simp [initialReplay, emptyTable, tableGet, trieGet] at h
        emitted_ok := fun _ h => by simp [initialReplay, thmsToList] at h }
    have hinit : SealedHistoryInv (initialReplay (policyMax .sealed pol) mode) :=
      ⟨hpol_eq, ContextControls.coreContext, SymEnv.base, [], [], ⟨.nil⟩,
       initialTheory_aligned_coreContext, hinit_rep⟩
    obtain ⟨final, ρ, records, schemas, ⟨hist⟩, hname, hem⟩ := sealed_runRel_accepted hinit hrun
    have hcons : ¬ HOL.ClosedTheorySet.Provable (UniversalDefinitionHistory.schemaBackground schemas)
        (.bot : HOL.ClosedFormula OpenTheory.Symbol) :=
      ExtendedHistory.not_provable_falsity corePrimitives hist
        TypeFamilySemantics.Controls.initialOther.{0} (fun _ => TypeFamilySemantics.Controls.natural.{0})
    refine ⟨final, ρ, records, schemas, hist, hname, hem, ?_, hcons⟩
    intro other assignment
    refine ⟨ExtendedHistory.fullDomains corePrimitives hist other assignment,
      ExtendedHistory.models_background corePrimitives hist other assignment, ?_⟩
    intro th hm hasl seq formula hseq htr
    obtain ⟨_, seq', hseq', hprov⟩ := hem th hm
    have hsq : seq' = seq := Option.some.inj (hseq'.symm.trans hseq)
    subst seq'
    obtain ⟨f', htr', hder⟩ := (translatedProvable_iff_compositionallyProvable _ _).mp hprov
    have hfeq : f' = formula := eq_of_heq (htr'.unique htr).2
    subst f'
    have hhyp_emp : seq.hyp = ∅ := by
      simp only [toOTSequent?, hasl, toHypFinset] at hseq
      cases hc : canonOf? ρ th.concl with
      | none => simp [hc] at hseq
      | some c => simp only [hc, Option.map_some, Option.some.injEq] at hseq; rw [← hseq]
    apply ExtendedHistory.models_provable corePrimitives hist other assignment
    apply HOL.ClosedTheorySet.provable_mono _ hder
    rintro f (hbg | ⟨h, hmem, _⟩)
    · exact hbg
    · rw [hhyp_emp] at hmem; exact absurd hmem (Finset.notMem_empty h)

/-- Pure core-HOL-Light falsity `(\p:bool. p) = (\x:bool. (\p:bool. p) = (\p:bool. p))`
(the 1-step β-reduct of HOL Light's `F_DEF`, using only `bool`, `fun`, `=`, `Var`, `Abs`). -/
def holFalse : HTerm :=
  mkEqDirect (mkFunTy boolTy boolTy)
    (.Abs (.Var nmP boolTy) (.Var nmP boolTy))
    (.Abs (.Var nmX boolTy)
      (mkEqDirect (mkFunTy boolTy boolTy)
        (.Abs (.Var nmP boolTy) (.Var nmP boolTy))
        (.Abs (.Var nmP boolTy) (.Var nmP boolTy))))

/-- Unreduced HOL Light `bool.ml` `F_DEF` falsity
`(\P:bool->bool. P = (\x:bool. (\p:bool. p) = (\p:bool. p))) (\p:bool. p)`. -/
def holFalseRedex : HTerm :=
  .Comb
    (.Abs (.Var nmP (mkFunTy boolTy boolTy))
      (mkEqDirect (mkFunTy boolTy boolTy)
        (.Var nmP (mkFunTy boolTy boolTy))
        (.Abs (.Var nmX boolTy)
          (mkEqDirect (mkFunTy boolTy boolTy)
            (.Abs (.Var nmP boolTy) (.Var nmP boolTy))
            (.Abs (.Var nmP boolTy) (.Var nmP boolTy))))))
    (.Abs (.Var nmP boolTy) (.Var nmP boolTy))

private def holFalseFormula : HOL.ClosedFormula OpenTheory.Symbol :=
  .app (.app (equalityLambda (.arr .prop .prop))
    (.lam (.var (.vz : HOL.Var [.prop] .prop))))
    (.lam (.app (.app (equalityLambda (.arr .prop .prop))
      (.lam (.var (.vz : HOL.Var [.prop, .prop] .prop))))
      (.lam (.var .vz))))

private def holFalseRedexFormula : HOL.ClosedFormula OpenTheory.Symbol :=
  .app (.lam (.app (.app (equalityLambda (.arr .prop .prop))
    (.var (.vz : HOL.Var [.arr .prop .prop] (.arr .prop .prop))))
    (.lam (.app (.app (equalityLambda (.arr .prop .prop))
      (.lam (.var (.vz : HOL.Var [.prop, .prop, .arr .prop .prop] .prop))))
      (.lam (.var .vz))))))
    (.lam (.var (.vz : HOL.Var [.prop] .prop)))

private theorem hol_toHOL_boolFunBool :
    (OpenTheory.Ty.function OpenTheory.Ty.bool OpenTheory.Ty.bool).toHOL = .arr .prop .prop := by
  simp [OpenTheory.Ty.toHOL_function, OpenTheory.Ty.toHOL_bool]

private theorem wterm_holFalse (ρ : SymEnv) :
    ∃ (w : WTerm ρ holFalse),
      TranslatesCompositionally [] w.canon.term .prop holFalseFormula := by
  let wId : WTerm ρ (.Abs (.Var nmP boolTy) (.Var nmP boolTy)) :=
    WTerm.mkAbs nmP boolTy (WTerm.mkVar ρ nmP boolTy)
  let wT : WTerm ρ (mkEqDirect (mkFunTy boolTy boolTy)
      (.Abs (.Var nmP boolTy) (.Var nmP boolTy))
      (.Abs (.Var nmP boolTy) (.Var nmP boolTy))) :=
    WTerm.mkSafeEq wId wId rfl
  let wConstT : WTerm ρ (.Abs (.Var nmX boolTy)
      (mkEqDirect (mkFunTy boolTy boolTy)
        (.Abs (.Var nmP boolTy) (.Var nmP boolTy))
        (.Abs (.Var nmP boolTy) (.Var nmP boolTy)))) :=
    WTerm.mkAbs nmX boolTy wT
  let wF : WTerm ρ holFalse := WTerm.mkSafeEq wId wConstT rfl
  refine ⟨wF, ?_⟩
  rw [← wF.toDB_eq]
  have hsrc := wF.toSrc
  simp only [holFalse, mkEqDirect, toOTSource?, toOTTy_mkFunTy, toOTTy_boolTy, ρ.eq_eq,
    bind, Option.bind, pure, Option.some.injEq] at hsrc
  rw [← hsrc]
  have hdb : (SourceTerm.app
      (SourceTerm.app
        (SourceTerm.const OpenTheory.Const.equality (OpenTheory.Ty.function (OpenTheory.Ty.function OpenTheory.Ty.bool OpenTheory.Ty.bool)
          (OpenTheory.Ty.function (OpenTheory.Ty.function OpenTheory.Ty.bool OpenTheory.Ty.bool) OpenTheory.Ty.bool)))
        (SourceTerm.abs (toOTVarName nmP) OpenTheory.Ty.bool (SourceTerm.var (toOTVarName nmP) OpenTheory.Ty.bool)))
      (SourceTerm.abs (toOTVarName nmX) OpenTheory.Ty.bool
        (SourceTerm.app
          (SourceTerm.app
            (SourceTerm.const OpenTheory.Const.equality (OpenTheory.Ty.function (OpenTheory.Ty.function OpenTheory.Ty.bool OpenTheory.Ty.bool)
              (OpenTheory.Ty.function (OpenTheory.Ty.function OpenTheory.Ty.bool OpenTheory.Ty.bool) OpenTheory.Ty.bool)))
            (SourceTerm.abs (toOTVarName nmP) OpenTheory.Ty.bool (SourceTerm.var (toOTVarName nmP) OpenTheory.Ty.bool)))
          (SourceTerm.abs (toOTVarName nmP) OpenTheory.Ty.bool (SourceTerm.var (toOTVarName nmP) OpenTheory.Ty.bool))))).toDB [] =
      CanonicalTerm.equalityDB (.function .bool .bool) (.abs .bool (.bound 0))
        (.abs .bool (CanonicalTerm.equalityDB (.function .bool .bool) (.abs .bool (.bound 0)) (.abs .bool (.bound 0)))) := by
    simp [SourceTerm.toDB, boundIndex, CanonicalTerm.equalityDB, OpenTheory.Ty.equality]
  rw [hdb]
  exact .equalityDB hol_toHOL_boolFunBool (.abs OpenTheory.Ty.toHOL_bool (.bound .vz))
    (.abs OpenTheory.Ty.toHOL_bool
      (.equalityDB hol_toHOL_boolFunBool (.abs OpenTheory.Ty.toHOL_bool (.bound .vz))
        (.abs OpenTheory.Ty.toHOL_bool (.bound .vz))))

private theorem wterm_holFalseRedex (ρ : SymEnv) :
    ∃ (w : WTerm ρ holFalseRedex),
      TranslatesCompositionally [] w.canon.term .prop holFalseRedexFormula := by
  let wId : WTerm ρ (.Abs (.Var nmP boolTy) (.Var nmP boolTy)) :=
    WTerm.mkAbs nmP boolTy (WTerm.mkVar ρ nmP boolTy)
  let wT := WTerm.mkSafeEq wId wId rfl
  let wConstT := WTerm.mkAbs nmX boolTy wT
  let wVarP : WTerm ρ (.Var nmP (mkFunTy boolTy boolTy)) :=
    WTerm.mkVar ρ nmP (mkFunTy boolTy boolTy)
  let wBody := WTerm.mkSafeEq wVarP wConstT rfl
  let wAll := WTerm.mkAbs nmP (mkFunTy boolTy boolTy) wBody
  let wRed : WTerm ρ holFalseRedex :=
    WTerm.mkComb wAll wId (destFunTy_eq_funParts_iff.mpr rfl) (tyEq_refl _)
  refine ⟨wRed, ?_⟩
  rw [← wRed.toDB_eq]
  have hsrc := wRed.toSrc
  simp only [holFalseRedex, mkEqDirect, toOTSource?, toOTTy_mkFunTy, toOTTy_boolTy, ρ.eq_eq,
    bind, Option.bind, pure, Option.some.injEq] at hsrc
  rw [← hsrc]
  have hdb : (SourceTerm.app
      (SourceTerm.abs (toOTVarName nmP) (OpenTheory.Ty.function OpenTheory.Ty.bool OpenTheory.Ty.bool)
        (SourceTerm.app
          (SourceTerm.app
            (SourceTerm.const OpenTheory.Const.equality (OpenTheory.Ty.function (OpenTheory.Ty.function OpenTheory.Ty.bool OpenTheory.Ty.bool)
              (OpenTheory.Ty.function (OpenTheory.Ty.function OpenTheory.Ty.bool OpenTheory.Ty.bool) OpenTheory.Ty.bool)))
            (SourceTerm.var (toOTVarName nmP) (OpenTheory.Ty.function OpenTheory.Ty.bool OpenTheory.Ty.bool)))
          (SourceTerm.abs (toOTVarName nmX) OpenTheory.Ty.bool
            (SourceTerm.app
              (SourceTerm.app
                (SourceTerm.const OpenTheory.Const.equality (OpenTheory.Ty.function (OpenTheory.Ty.function OpenTheory.Ty.bool OpenTheory.Ty.bool)
                  (OpenTheory.Ty.function (OpenTheory.Ty.function OpenTheory.Ty.bool OpenTheory.Ty.bool) OpenTheory.Ty.bool)))
                (SourceTerm.abs (toOTVarName nmP) OpenTheory.Ty.bool (SourceTerm.var (toOTVarName nmP) OpenTheory.Ty.bool)))
              (SourceTerm.abs (toOTVarName nmP) OpenTheory.Ty.bool (SourceTerm.var (toOTVarName nmP) OpenTheory.Ty.bool))))))
      (SourceTerm.abs (toOTVarName nmP) OpenTheory.Ty.bool (SourceTerm.var (toOTVarName nmP) OpenTheory.Ty.bool))).toDB [] =
      .app (.abs (.function .bool .bool)
        (CanonicalTerm.equalityDB (.function .bool .bool) (.bound 0)
          (.abs .bool (CanonicalTerm.equalityDB (.function .bool .bool) (.abs .bool (.bound 0)) (.abs .bool (.bound 0))))))
        (.abs .bool (.bound 0)) := by
    simp [SourceTerm.toDB, boundIndex, CanonicalTerm.equalityDB, OpenTheory.Ty.equality]
  rw [hdb]
  exact .app
    (.abs hol_toHOL_boolFunBool (.equalityDB hol_toHOL_boolFunBool (.bound .vz)
      (.abs OpenTheory.Ty.toHOL_bool
        (.equalityDB hol_toHOL_boolFunBool (.abs OpenTheory.Ty.toHOL_bool (.bound .vz))
          (.abs OpenTheory.Ty.toHOL_bool (.bound .vz))))))
    (.abs OpenTheory.Ty.toHOL_bool (.bound .vz))

private theorem not_models_holFalseFormula
    (M : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol) :
    ¬ M.models holFalseFormula := by
  intro hm
  simp only [holFalseFormula, equalityLambda, HOL.HenkinModel.models, HOL.PreModel.models,
    HOL.PreModel.denote, HOL.PreModel.extend, HOL.PreModel.Eqv] at hm
  have h0 := hm (ULift.up False) (M.prop_mem _)
  exact h0.mpr (fun _ _ => trivial)

private theorem not_models_holFalseRedexFormula
    (M : HOL.HenkinModel.{0, 0, 1} OpenTheory.AtomicTy OpenTheory.Symbol) :
    ¬ M.models holFalseRedexFormula := by
  intro hm
  simp only [holFalseRedexFormula, equalityLambda, HOL.HenkinModel.models, HOL.PreModel.models,
    HOL.PreModel.denote, HOL.PreModel.extend, HOL.PreModel.Eqv] at hm
  have h0 := hm (ULift.up False) (M.prop_mem _)
  exact h0.mpr (fun _ _ => trivial)

/-- **Headline Theorem 3 (`holModule_sealed_never_emits_false`):**
A sealed HOLR v1 replay accepted by `HOLLightKernel.module` **never** emits a hypothesis-free
theorem saying `False` — neither pure core HOL Light falsity `holFalse`
(`(\p:bool. p) = (\x:bool. (\p:bool. p) = (\p:bool. p))`) nor any α-equivalent term, nor
the unreduced `bool.ml` `F_DEF` encoding `holFalseRedex` nor any α-equivalent term.
Holds unconditionally for every accepted sealed stream (zero phase restrictions). -/
theorem holModule_sealed_never_emits_false (decoded : Decoded)
    {nr : BNat} {emitted : Thms}
    (hchk : CheckRel .sealed decoded (.accepted nr emitted)) :
    ∀ th ∈ thmsToList emitted, th.asl = .tmnil →
      th.concl ≠ holFalse ∧
      namedOrder [] th.concl holFalse ≠ some .eq ∧
      th.concl ≠ holFalseRedex ∧
      namedOrder [] th.concl holFalseRedex ≠ some .eq := by
  obtain ⟨final, ρ, records, schemas, hist, _, hem, hmod, _⟩ :=
    holModule_sealed_sound_and_consistent decoded hchk
  have hM := hmod TypeFamilySemantics.Controls.initialOther.{0} (fun _ => TypeFamilySemantics.Controls.natural.{0})
  intro th hm hasl
  obtain ⟨⟨wc⟩, seq, hseq, _⟩ := hem th hm
  have hconcl_canon : seq.concl = wc.canon := by
    have h1 := toOTSequent?_eq_some (th := th) wc
    exact congrArg OpenTheory.Sequent.concl (Option.some.inj (hseq.symm.trans h1))
  have hno_alpha : ∀ {bad : HTerm} {F : HOL.ClosedFormula OpenTheory.Symbol}
      (wb : WTerm ρ bad),
      TranslatesCompositionally [] wb.canon.term .prop F →
      ¬ (ExtendedHistory.model corePrimitives hist
          TypeFamilySemantics.Controls.initialOther.{0}
          (fun _ => TypeFamilySemantics.Controls.natural.{0})).models F →
      namedOrder [] th.concl bad ≠ some .eq := by
    intro bad F wb htr hnot hord
    have hceq : wc.canon = wb.canon := (namedOrder_eq_iff_canon_eq wc wb).mp hord
    have htr_seq : TranslatesCompositionally [] seq.concl.term .prop F := by
      rw [hconcl_canon, hceq]; exact htr
    exact hnot (hM.2.2 th hm hasl seq F hseq htr_seq)
  obtain ⟨wF, htrF⟩ := wterm_holFalse ρ
  obtain ⟨wR, htrR⟩ := wterm_holFalseRedex ρ
  have hnaF := hno_alpha wF htrF (not_models_holFalseFormula _)
  have hnaR := hno_alpha wR htrR (not_models_holFalseRedexFormula _)
  refine ⟨?_, hnaF, ?_, hnaR⟩
  · intro heq
    have wcF : WTerm ρ holFalse := heq ▸ wc
    have hord := (namedOrder_eq_iff_canon_eq wcF wF).mpr (wcF.canon_unique wF)
    rw [heq] at hnaF; exact hnaF hord
  · intro heq
    have wcR : WTerm ρ holFalseRedex := heq ▸ wc
    have hord := (namedOrder_eq_iff_canon_eq wcR wR).mpr (wcR.canon_unique wR)
    rw [heq] at hnaR; exact hnaR hord

/-- **Headline Theorem 4 (`holModule_sealed_never_emits_defined_false`):**
If an accepted sealed HOLR v1 stream emits `|- f = holFalse` (or `|- f = holFalseRedex`, e.g.,
via `NEW_DEFINITION` or derived from HOL Light's `T_DEF`/`FORALL_DEF`/`F_DEF`), then it cannot
also emit `|- f` (or any α-equivalent theorem) with empty hypotheses. -/
theorem holModule_sealed_never_emits_defined_false (decoded : Decoded)
    {nr : BNat} {emitted : Thms}
    (hchk : CheckRel .sealed decoded (.accepted nr emitted))
    {f : HTerm} {thEq thF : HThm}
    (hmemEq : thEq ∈ thmsToList emitted) (haslEq : thEq.asl = .tmnil)
    (hconclEq : thEq.concl = mkEqDirect boolTy f holFalse ∨
                thEq.concl = mkEqDirect boolTy f holFalseRedex)
    (hmemF : thF ∈ thmsToList emitted) (haslF : thF.asl = .tmnil)
    (hconclF : namedOrder [] thF.concl f = some .eq) :
    False := by
  obtain ⟨final, ρ, records, schemas, hist, _, hem, hmod, _⟩ :=
    holModule_sealed_sound_and_consistent decoded hchk
  have hM := hmod TypeFamilySemantics.Controls.initialOther.{0} (fun _ => TypeFamilySemantics.Controls.natural.{0})
  let M := ExtendedHistory.model corePrimitives hist
    TypeFamilySemantics.Controls.initialOther.{0} (fun _ => TypeFamilySemantics.Controls.natural.{0})
  obtain ⟨⟨wcEq⟩, seqEq, hseqEq, _⟩ := hem thEq hmemEq
  obtain ⟨⟨wcF⟩, seqF, hseqF, hprovF⟩ := hem thF hmemF
  obtain ⟨fF, htrF, _⟩ := (translatedProvable_iff_compositionallyProvable _ _).mp hprovF
  have hM_F : M.models fF := hM.2.2 thF hmemF haslF seqF fF hseqF htrF
  have hconclEq_canon : seqEq.concl = wcEq.canon := by
    have h1 := toOTSequent?_eq_some (th := thEq) wcEq
    exact congrArg OpenTheory.Sequent.concl (Option.some.inj (hseqEq.symm.trans h1))
  have hconclF_canon : seqF.concl = wcF.canon := by
    have h1 := toOTSequent?_eq_some (th := thF) wcF
    exact congrArg OpenTheory.Sequent.concl (Option.some.inj (hseqF.symm.trans h1))
  have handle : ∀ {bad : HTerm} {badF : HOL.ClosedFormula OpenTheory.Symbol}
      (wbad : WTerm ρ bad), wbad.htype = boolTy →
      thEq.concl = mkEqDirect boolTy f bad →
      TranslatesCompositionally [] wbad.canon.term .prop badF →
      ¬ M.models badF → False := by
    intro bad badF wbad hwbad_bool hceq htrBad hnotBad
    let heq_w : WTerm ρ (mkEqDirect boolTy f bad) := hceq ▸ wcEq
    obtain ⟨wf, wbad', hfb, _, _⟩ := heq_w.destEq ⟨boolTy, rfl⟩
    have hcanon_f : wcF.canon = wf.canon := (namedOrder_eq_iff_canon_eq wcF wf).mp hconclF
    have htr_f : TranslatesCompositionally [] wf.canon.term .prop fF := by
      rw [← hcanon_f, ← hconclF_canon]; exact htrF
    have hwf_bool : wf.htype = boolTy :=
      hfb.trans ((toOTTy_injective ρ wbad'.htype wbad.htype
        (wbad'.ty_eq.symm.trans ((congrArg CanonicalTerm.ty (wbad'.canon_unique wbad)).trans wbad.ty_eq))).trans hwbad_bool)
    let hweq_mk : WTerm ρ (mkEqDirect boolTy f bad) := hwf_bool ▸ WTerm.mkSafeEq wf wbad' hfb
    have heq_canon : seqEq.concl.term = CanonicalTerm.equalityDB .bool wf.canon.term wbad.canon.term := by
      have hcast_eq : ∀ {a b : HTerm} (h : a = b) (w : WTerm ρ a), (h ▸ w : WTerm ρ b).canon = w.canon := by
        intro a b h w; subst h; rfl
      have h0 : wcEq.canon = heq_w.canon := (hcast_eq hceq wcEq).symm
      have h1 : heq_w.canon = hweq_mk.canon := heq_w.canon_unique hweq_mk
      have h2 : hweq_mk.canon.term = CanonicalTerm.equalityDB wf.canon.ty wf.canon.term wbad'.canon.term := by
        have hcast_ty : ∀ {t1 t2 : HTy} (ht : t1 = t2) (w : WTerm ρ (mkEqDirect t1 f bad)),
            (ht ▸ w : WTerm ρ (mkEqDirect t2 f bad)).canon = w.canon := by
          intro t1 t2 ht w; subst ht; rfl
        have hc := hcast_ty hwf_bool (WTerm.mkSafeEq wf wbad' hfb)
        rw [show hweq_mk.canon = (WTerm.mkSafeEq wf wbad' hfb).canon from hc]
        exact (WTerm.mkSafeEq_semantics wf wbad' hfb).2
      have h3 : wbad'.canon = wbad.canon := wbad'.canon_unique wbad
      rw [hconclEq_canon, h0, h1, h2, h3, wf.ty_eq, hwf_bool, toOTTy_boolTy]
    have htrEq : TranslatesCompositionally [] seqEq.concl.term .prop
        (.app (.app (equalityLambda .prop) fF) badF) := by
      rw [heq_canon]; exact .equalityDB OpenTheory.Ty.toHOL_bool htr_f htrBad
    have hM_Eq : M.models (.app (.app (equalityLambda .prop) fF) badF) :=
      hM.2.2 thEq hmemEq haslEq seqEq _ hseqEq htrEq
    have hiff : M.models fF ↔ M.models badF := by
      simpa [equalityLambda, HOL.HenkinModel.models, HOL.PreModel.models,
        HOL.PreModel.denote, HOL.PreModel.extend, HOL.PreModel.Eqv] using hM_Eq
    exact hnotBad (hiff.mp hM_F)
  rcases hconclEq with h1 | h2
  · obtain ⟨wF, htr⟩ := wterm_holFalse ρ
    have hwF_bool : wF.htype = boolTy := wterm_typeOf_eq wF (by decide)
    exact handle wF hwF_bool h1 htr (not_models_holFalseFormula M)
  · obtain ⟨wR, htr⟩ := wterm_holFalseRedex ρ
    have hwR_bool : wR.htype = boolTy := wterm_typeOf_eq wR (by decide)
    exact handle wR hwR_bool h2 htr (not_models_holFalseRedexFormula M)

/-! ## Section 6: Positive & Negative Controls and Axiom Audit -/

namespace Controls

private def putName (rp : Replay) (s : Str) : Replay :=
  ⟨rp.kern, ⟨tablePut rp.tables.names (.ok (.name s)), rp.tables.types, rp.tables.terms, rp.tables.thms⟩, rp.book⟩

private def withKernel (rp : Replay) (k : Kern) : Replay :=
  ⟨k, rp.tables, rp.book⟩

/-- Concrete sealed HOLR v1 stream exercising `NAME`, `TYAPP` (`bool`, `fun`), `VAR`, `ABS`,
`CONST` (`=`), `COMB`, `REFL`, `NEW_DEFINITION` (`p = \x:bool. x`), **post-definition**
`NEW_TYPE` (`"q"`, arity 0), **post-definition** `NEW_CONSTANT` (`"y" : q`), and `EMIT`
(emitting both `|- (\x:bool. x) = (\x:bool. x)` and `|- p = \x:bool. x`). -/
def positiveRecords : Records :=
  -- Names: 0="bool", 1="fun", 2="=", 3="x", 4="p", 5="q", 6="y"
  .cons (.name nmBool) (
  .cons (.name nmFun) (
  .cons (.name nmEq) (
  .cons (.name nmX) (
  .cons (.name nmP) (
  .cons (.name nmQ) (
  .cons (.name nmY) (
  -- Types: 0=bool, 1=bool->bool, 2=(bool->bool)->bool, 3=(bool->bool)->(bool->bool)->bool
  .cons (.tyapp .nz .nil) (
  .cons (.tyapp (.nb1 .nz) (.cons .nz (.cons .nz .nil))) (
  .cons (.tyapp (.nb1 .nz) (.cons (.nb1 .nz) (.cons .nz .nil))) (
  .cons (.tyapp (.nb1 .nz) (.cons (.nb1 .nz) (.cons (.nb0 (.nb1 .nz)) .nil))) (
  -- Terms: 0=Var "x" bool, 1=Abs x x, 2=Var "p" (bool->bool), 3=Const "=" eqTy,
  --        4=Comb (=) (Var "p"), 5=Comb (Comb (=) (Var "p")) (Abs x x)
  .cons (.var (.nb1 (.nb1 .nz)) .nz) (
  .cons (.abs .nz .nz) (
  .cons (.var (.nb0 (.nb0 (.nb1 .nz))) (.nb1 .nz)) (
  .cons (.const (.nb0 (.nb1 .nz)) (.nb1 (.nb1 .nz))) (
  .cons (.comb (.nb1 (.nb1 .nz)) (.nb0 (.nb1 .nz))) (
  .cons (.comb (.nb0 (.nb0 (.nb1 .nz))) (.nb1 .nz)) (
  -- Thms: 0 = REFL (\x. x), 1 = NEW_DEFINITION (p = \x. x)
  .cons (.refl (.nb1 .nz)) (
  .cons (.newDefinition (.nb1 (.nb0 (.nb1 .nz)))) (
  -- Post-definition primitives (exercising unrestricted interleaving!):
  -- NEW_TYPE "q" 0, TYAPP "q" [] (type 4), NEW_CONSTANT "y" (type 4)
  .cons (.newType (.nb1 (.nb0 (.nb1 .nz))) .nz) (
  .cons (.tyapp (.nb1 (.nb0 (.nb1 .nz))) .nil) (
  .cons (.newConstant (.nb0 (.nb1 (.nb1 .nz))) (.nb0 (.nb0 (.nb1 .nz)))) (
  -- Emit both theorems!
  .cons (.emit .nz) (
  .cons (.emit (.nb1 .nz)) .nil)))))))))))))))))))))))

def positiveDecoded : Decoded :=
  ⟨positiveRecords, .ok .sealed .strict, .ok⟩

/-- Positive control: `positiveDecoded` (with post-definition `NEW_TYPE` and `NEW_CONSTANT`)
is accepted under `CheckRel .sealed`. -/
theorem positive_sealed_replay_accepted :
    ∃ nr emitted, CheckRel .sealed positiveDecoded (.accepted nr emitted) ∧
      (thmsToList emitted).length = 2 := by
  let r0 := initialReplay .sealed .strict
  let r1 := commitOk (putName r0 nmBool)
  let r2 := commitOk (putName r1 nmFun)
  let r3 := commitOk (putName r2 nmEq)
  let r4 := commitOk (putName r3 nmX)
  let r5 := commitOk (putName r4 nmP)
  let r6 := commitOk (putName r5 nmQ)
  let r7 := commitOk (putName r6 nmY)
  let t0 := boolTy
  let t1 := mkFunTy boolTy boolTy
  let t2 := mkFunTy t1 boolTy
  let t3 := mkFunTy t1 t2
  let r8 := commitOk (putType r7 t0)
  let r9 := commitOk (putType r8 t1)
  let r10 := commitOk (putType r9 t2)
  let r11 := commitOk (putType r10 t3)
  let tm0 : HTerm := .Var nmX t0
  let tm1 : HTerm := .Abs tm0 tm0
  let tm2 : HTerm := .Var nmP t1
  let tm3 : HTerm := .Const nmEq t3
  let tm4 : HTerm := .Comb tm3 tm2
  let tm5 : HTerm := .Comb tm4 tm1
  let r12 := commitOk (putTerm r11 tm0)
  let r13 := commitOk (putTerm r12 tm1)
  let r14 := commitOk (putTerm r13 tm2)
  let r15 := commitOk (putTerm r14 tm3)
  let r16 := commitOk (putTerm r15 tm4)
  let r17 := commitOk (putTerm r16 tm5)
  let th0 : HThm := ⟨.tmnil, mkEqDirect t1 tm1 tm1⟩
  let r18 := commitOk (putThm r17 th0 .nil)
  let eDef := mkEqDirect t1 (.Const nmP t1) tm1
  let th1 : HThm := ⟨.tmnil, eDef⟩
  let thyDef : Thy := ⟨r18.kern.thy.tcs, .cons nmP t1 r18.kern.thy.ccs, r18.kern.thy.axioms, .cons th1 r18.kern.thy.defs⟩
  let r19 := commitOk (putThm (withKernel r18 ⟨thyDef, r18.kern.pol, stdAfterNewDefinition r18.kern.std tm5⟩) th1 .nil)
  let thyQ : Thy := ⟨.cons nmQ .nz thyDef.tcs, thyDef.ccs, thyDef.axioms, thyDef.defs⟩
  let r20 := commitOk (withKernel r19 ⟨thyQ, r19.kern.pol, stdAfterNewType r19.kern.std nmQ .nz⟩)
  let tQ : HTy := .Tyapp nmQ .tynil
  let r21 := commitOk (putType r20 tQ)
  let thyY : Thy := ⟨thyQ.tcs, .cons nmY tQ thyQ.ccs, thyQ.axioms, thyQ.defs⟩
  let r22 := commitOk (withKernel r21 ⟨thyY, r21.kern.pol, stdAfterNewConstant r21.kern.std nmY tQ⟩)
  let r23 := commitOk { r22 with book := { r22.book with emitted := .cons th0 r22.book.emitted } }
  let r24 := commitOk { r23 with book := { r23.book with emitted := .cons th1 r23.book.emitted } }
  refine ⟨r24.book.nrec, thmsRev r24.book.emitted .nil, .ok ?_, by decide⟩
  refine RunRel.consContinue (rp2 := r1) (.ok (by decide) .name) ?_
  refine RunRel.consContinue (rp2 := r2) (.ok (by decide) .name) ?_
  refine RunRel.consContinue (rp2 := r3) (.ok (by decide) .name) ?_
  refine RunRel.consContinue (rp2 := r4) (.ok (by decide) .name) ?_
  refine RunRel.consContinue (rp2 := r5) (.ok (by decide) .name) ?_
  refine RunRel.consContinue (rp2 := r6) (.ok (by decide) .name) ?_
  refine RunRel.consContinue (rp2 := r7) (.ok (by decide) .name) ?_
  refine RunRel.consContinue (rp2 := r8) (.ok (by decide) (.tyapp (s := nmBool) (args := .tynil) (by decide) (by decide))) ?_
  refine RunRel.consContinue (rp2 := r9) (.ok (by decide) (.tyapp (s := nmFun) (args := .tycons t0 (.tycons t0 .tynil)) (by decide) (by decide))) ?_
  refine RunRel.consContinue (rp2 := r10) (.ok (by decide) (.tyapp (s := nmFun) (args := .tycons t1 (.tycons t0 .tynil)) (by decide) (by decide))) ?_
  refine RunRel.consContinue (rp2 := r11) (.ok (by decide) (.tyapp (s := nmFun) (args := .tycons t1 (.tycons t2 .tynil)) (by decide) (by decide))) ?_
  refine RunRel.consContinue (rp2 := r12) (.ok (by decide) (.var (s := nmX) (ty := t0) (by decide) (by decide))) ?_
  refine RunRel.consContinue (rp2 := r13) (.ok (by decide) (.abs (v := tm0) (x := tm0) (by decide) (by decide))) ?_
  refine RunRel.consContinue (rp2 := r14) (.ok (by decide) (.var (s := nmP) (ty := t1) (by decide) (by decide))) ?_
  refine RunRel.consContinue (rp2 := r15) (.ok (by decide) (.const (s := nmEq) (ty := t3) (by decide) (by decide))) ?_
  refine RunRel.consContinue (rp2 := r16) (.ok (by decide) (.comb (f := tm3) (x := tm2) (tr := .ok tm4) (by decide) (by decide) (by decide))) ?_
  refine RunRel.consContinue (rp2 := r17) (.ok (by decide) (.comb (f := tm4) (x := tm1) (tr := .ok tm5) (by decide) (by decide) (by decide))) ?_
  refine RunRel.consContinue (rp2 := r18) (.ok (by decide) (.refl (x := tm1) (th := th0) (by decide) (.mk (by decide)))) ?_
  refine RunRel.consContinue (rp2 := r19) (.ok (by decide) (.newDefinitionOk (x := tm5) (thy2 := thyDef) (th := th1) (by decide) (by decide))) ?_
  refine RunRel.consContinue (rp2 := r20) (.ok (by decide) (.newTypeOk (s := nmQ) (thy2 := thyQ) (by decide) (by decide))) ?_
  refine RunRel.consContinue (rp2 := r21) (.ok (by decide) (.tyapp (s := nmQ) (args := .tynil) (by decide) (by decide))) ?_
  refine RunRel.consContinue (rp2 := r22) (.ok (by decide) (.newConstantOk (s := nmY) (ty := tQ) (thy2 := thyY) (by decide) (by decide) (by decide))) ?_
  refine RunRel.consContinue (rp2 := r23) (.ok (by decide) (.emit (th := th0) (d := .nil) (by decide))) ?_
  refine RunRel.consContinue (rp2 := r24) (.ok (by decide) (.emit (th := th1) (d := .nil) (by decide))) ?_
  exact .nilOk

/-- Positive control: instantiating `holModule_sealed_sound_and_consistent` and
`holModule_sealed_never_emits_false` on `positiveDecoded` (with post-definition primitives!). -/
theorem positive_sealed_replay_sound :
    ∃ (final : TheoryContext)
      (_ρ : SymEnv)
      (records : List OpenTheory.Theorem)
      (schemas : List (HOL.ClosedFormula OpenTheory.Symbol))
      (_hist : ExtendedHistory ContextControls.coreContext final records schemas),
      ¬ HOL.ClosedTheorySet.Provable (UniversalDefinitionHistory.schemaBackground schemas)
          (.bot : HOL.ClosedFormula OpenTheory.Symbol) := by
  obtain ⟨nr, emitted, hchk, _⟩ := positive_sealed_replay_accepted
  obtain ⟨final, ρ, records, schemas, hist, _, _, _, hcons⟩ :=
    holModule_sealed_sound_and_consistent positiveDecoded hchk
  exact ⟨final, ρ, records, schemas, hist, hcons⟩

/-- Negative control 1: `NEW_AXIOM` is refused with `.policy`/`.axiomPolicy` under `host = .sealed`,
even if the stream header requests `.openPol`. -/
theorem sealed_refuses_newAxiom :
    let rs : Records :=
      .cons (.name nmBool) (
      .cons (.name nmX) (
      .cons (.tyapp .nz .nil) (
      .cons (.var (.nb1 .nz) .nz) (
      .cons (.newAxiom .nz) .nil))))
    CheckRel .sealed ⟨rs, .ok .openPol .strict, .ok⟩
      (.refused .policy .axiomPolicy (.nb0 (.nb0 (.nb1 .nz)))) := by
  let r0 := initialReplay .sealed .strict
  let r1 := commitOk (putName r0 nmBool)
  let r2 := commitOk (putName r1 nmX)
  let r3 := commitOk (putType r2 boolTy)
  let r4 := commitOk (putTerm r3 (.Var nmX boolTy))
  let thAx : HThm := ⟨.tmnil, .Var nmX boolTy⟩
  let thyAx : Thy := ⟨r4.kern.thy.tcs, r4.kern.thy.ccs, .cons thAx r4.kern.thy.axioms, r4.kern.thy.defs⟩
  refine .ok ?_
  refine RunRel.consContinue (rp2 := r1) (.ok (by decide) .name) ?_
  refine RunRel.consContinue (rp2 := r2) (.ok (by decide) .name) ?_
  refine RunRel.consContinue (rp2 := r3) (.ok (by decide) (.tyapp (s := nmBool) (args := .tynil) (by decide) (by decide))) ?_
  refine RunRel.consContinue (rp2 := r4) (.ok (by decide) (.var (s := nmX) (ty := boolTy) (by decide) (by decide))) ?_
  exact .consStop (.refusedStrict (by decide) (.newAxiomSealed (x := .Var nmX boolTy) (thy2 := thyAx) (th := thAx) (by decide) (by decide) rfl) rfl)

/-- Negative control 2: `ASSUME` rejects a non-boolean term `Var "A" (Tyvar "A")`. -/
theorem assume_refuses_nonBool : ¬ ∃ th, AssumeRule (.Var nmA aty) (.ok th) := by
  rintro ⟨th, hr⟩
  cases hr with
  | ok hty hbool =>
    have h1 : aty = _ := Option.some.inj hty
    rw [← h1] at hbool
    exact absurd hbool (by decide)

/-- Negative control 3: `BETA` rejects a non-trivial redex `(\x:bool. x) y`. -/
theorem beta_refuses_nontrivial :
    ¬ ∃ th, BetaRule (.Comb (.Abs (.Var nmX boolTy) (.Var nmX boolTy)) (.Var nmY boolTy)) (.ok th) := by
  rintro ⟨th, hr⟩
  cases hr with
  | ok harg _ => exact absurd harg (by decide)

/-- Negative control 4: `ABS` rejects abstracting a variable free in the theorem's hypotheses. -/
theorem abs_refuses_free_in_hyp :
    ¬ ∃ th, AbsRule (.Var nmX boolTy)
      ⟨.tmcons (.Var nmX boolTy) .tmnil, mkEqDirect boolTy (.Var nmX boolTy) (.Var nmX boolTy)⟩
      (.ok th) := by
  rintro ⟨th, hr⟩
  cases hr with
  | ok _ hnf _ => exact absurd hnf (by decide)

/-- Negative control 5: `newBasicDefinition?` rejects an open RHS (`p = q`). -/
theorem newDef_refuses_open_rhs :
    newBasicDefinition? initialTheory
      (mkEqDirect boolTy (.Var nmP boolTy) (.Var nmQ boolTy)) = some (.fail .defNotClosed) := by
  decide

end Controls

#print axioms Mettapedia.Languages.HOLLight.RuleModuleKernelSoundness.holModule_check_derives_rule
#print axioms Mettapedia.Languages.HOLLight.RuleModuleKernelSoundness.AdmittedSource.sealed_is_def_only
#print axioms Mettapedia.Languages.HOLLight.RuleModuleKernelSoundness.holModule_sealed_sound_and_consistent
#print axioms Mettapedia.Languages.HOLLight.RuleModuleKernelSoundness.holModule_sealed_never_emits_false
#print axioms Mettapedia.Languages.HOLLight.RuleModuleKernelSoundness.holModule_sealed_never_emits_defined_false
#print axioms Mettapedia.Languages.HOLLight.RuleModuleKernelSoundness.Controls.positive_sealed_replay_accepted
#print axioms Mettapedia.Languages.HOLLight.RuleModuleKernelSoundness.Controls.positive_sealed_replay_sound
#print axioms Mettapedia.Languages.HOLLight.RuleModuleKernelSoundness.Controls.sealed_refuses_newAxiom
#print axioms Mettapedia.Languages.HOLLight.RuleModuleKernelSoundness.Controls.assume_refuses_nonBool
#print axioms Mettapedia.Languages.HOLLight.RuleModuleKernelSoundness.Controls.beta_refuses_nontrivial
#print axioms Mettapedia.Languages.HOLLight.RuleModuleKernelSoundness.Controls.abs_refuses_free_in_hyp
#print axioms Mettapedia.Languages.HOLLight.RuleModuleKernelSoundness.Controls.newDef_refuses_open_rhs

end Mettapedia.Languages.HOLLight.RuleModuleKernelSoundness




