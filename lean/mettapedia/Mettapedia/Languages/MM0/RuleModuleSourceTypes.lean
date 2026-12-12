module

public import Mettapedia.Languages.MM0.MM0KernelSource
public import Mettapedia.Languages.MM0.RuleModuleBindings
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge

/-!
# Source-Bound Types and Constructor Decoder for `MM0Kernel.module`

Imports the `#module_file`-loaded `MM0Kernel.module` from `MM0KernelSource` (zero hand-copied
rules), certifies all 1,129 rewrite rules in a single fused `O(N)` kernel pass
(`allModuleWellFormed_of_bool`), defines the faithful algebraic data types for all 89 sorts
(reusing `MM0Nat`, `MBool`, `MCmp`, `DBit`, `DepSet`, `IdSet`, and `Deps` directly from
`RuleModuleBindings`), defines the 89-sort value universe (`MM0Val`) with O(1) projections,
and defines the flat 263-constructor decoder (`mm0EvalCon`).
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Mettapedia.Languages.MM0.RuleModuleSourceTypes

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.MeTTaIL.Syntax (GrammarRule RewriteRule)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge
open Mettapedia.Languages.MM0.MM0KernelSource
open Mettapedia.Languages.MM0.RuleModuleBindings

/-! ## Section 1: Extracted Rules and Single-Pass Structural Certification -/

/-- Extracted `(constructors, rewriteRows)` from the literal `MM0Kernel.module` file. -/
def mm0Table? : Option (List GrammarRule × List RewriteRule) :=
  extractSingleTheory? MM0Kernel.module "MM0Kernel" "Kernel"

theorem mm0Table_isSome : mm0Table?.isSome = true := by decide +kernel

/-- All 1,129 rewrite rules of `MM0Kernel.module`, straight from `#module_file`. -/
def mm0Rows : List RewriteRule := (mm0Table?.map Prod.snd).getD []

theorem mm0Rows_length : mm0Rows.length = 1129 := by decide +kernel

/-- On-demand `ModuleReading` rule table indexed directly by `Fin mm0Rows.length`. -/
abbrev mm0Rule : Fin mm0Rows.length → FModuleRule (Fin mm0Rows.length) :=
  rowRule mm0Rows

/-- Helper converting a raw `Nat` index `< 1129` into `Fin mm0Rows.length`. -/
def mm0Idx (n : Nat) (h : n < mm0Rows.length := by rw [mm0Rows_length]; omega) : Fin mm0Rows.length :=
  ⟨n, h⟩

/-- Single fused kernel pass certifying all 4 structural invariants across all 1,129 rows. -/
theorem mm0_allWellFormed :
    (∀ i : Fin mm0Rows.length,
      (rewriteRuleToModuleRule? (L := Fin mm0Rows.length) (mm0Rows.get i)).isSome = true) ∧
    (∀ i : Fin mm0Rows.length, termHead? (mm0Rule i).lhs ≠ none) ∧
    (∀ i : Fin mm0Rows.length, RangeRestricted (mm0Rule i)) ∧
    (∀ i : Fin mm0Rows.length, QueriesBound (mm0Rule i)) :=
  allModuleWellFormed_of_bool (by decide +kernel)

theorem mm0_allAppLhs : ∀ i : Fin mm0Rows.length, termHead? (mm0Rule i).lhs ≠ none :=
  mm0_allWellFormed.2.1

theorem mm0_allRangeRestricted : ∀ i : Fin mm0Rows.length, RangeRestricted (mm0Rule i) :=
  mm0_allWellFormed.2.2.1

theorem mm0_allQueriesBound : ∀ i : Fin mm0Rows.length, QueriesBound (mm0Rule i) :=
  mm0_allWellFormed.2.2.2

/-! ## Section 2: Faithful Algebraic Data Sorts (Remaining 82 Sorts) -/

inductive M0KnownAuth where
  | axiomK
  | hole
  | thmK

inductive M0Policy where
  | strict
  | holes

inductive M0Mode where
  | defK
  | thmK

inductive M0UMode where
  | defK
  | thmK
  | thmEnd

inductive M0ErrKind where
  | refused
  | malformed
  | nextStmt
  | sortOvf
  | termOvf
  | thmOvf
  | localTerm
  | badOpcode
  | truncStream
  | missingSorts
  | missingTerms
  | missingThms
  | badRetSort
  | termPure
  | badBinderSort
  | boundStrict
  | badBinderDeps
  | badRetType
  | stackNotOne
  | badStackSlot
  | typeMismatch
  | unaccountedDeps
  | notProvable
  | badRef
  | convRef
  | refl
  | cong
  | notDef
  | saveOblig
  | badDummySort
  | dummyStrict
  | dummyFree
  | dummyLimit
  | defOpcode
  | sorryK
  | termOob
  | thmOob
  | dv
  | uUnfinished
  | uHypsLeft
  | uRef
  | uTerm
  | uDummyThm
  | uDummy
  | uDummyDv
  | uHypDef
  | uHypUnderflow
  | holeCycle
  | holeNotOpen
  | semUnknownVar
  | semUnknownTerm
  | semUnknownThm
  | semArity
  | semBoundDeps
  | semStmtDummy
  | semTrans
  | semUnfoldDummies
  | semUnfoldSort
  | semUnfoldFresh
  | semBadHyp
  | semParentMismatch
  | semClaimMismatch
  | semConvParent
  | semRootMismatch

inductive M0SortMods where
  | sm (p : MBool) (s : MBool) (pr : MBool) (fr : MBool)

inductive M0MbTy where
  | mt (bound : MBool) (sort_ : MM0Nat) (deps : DepSet)

inductive M0MbTyList where
  | nil
  | cons (h : M0MbTy) (rest : M0MbTyList)

inductive M0UCmd where
  | term (t : MM0Nat)
  | termSave (t : MM0Nat)
  | ref (i : MM0Nat)
  | dummy (s : MM0Nat)
  | hyp
  | bad
  | err

inductive M0UCmdList where
  | nil
  | cons (c : M0UCmd) (rest : M0UCmdList)

inductive M0PCmd where
  | term (t : MM0Nat)
  | termSave (t : MM0Nat)
  | ref (i : MM0Nat)
  | dummy (s : MM0Nat)
  | thmK (t : MM0Nat)
  | thmSave (t : MM0Nat)
  | hyp
  | conv
  | refl
  | symm
  | cong
  | unfold
  | convCut
  | convSave
  | save
  | sorryK
  | bad
  | err

inductive M0PCmdList where
  | nil
  | cons (c : M0PCmd) (rest : M0PCmdList)

mutual
inductive M0Expr where
  | var (idx : MM0Nat)
  | app (tid : MM0Nat) (args : M0ExprList)

inductive M0ExprList where
  | nil
  | cons (h : M0Expr) (rest : M0ExprList)

end

inductive M0NatList where
  | nil
  | cons (n : MM0Nat) (rest : M0NatList)

inductive M0DefBody where
  | none
  | some (dummies : M0NatList) (body : M0Expr)

inductive M0SemBinder where
  | bound (s : MM0Nat)
  | reg (s : MM0Nat) (deps : DepSet)

inductive M0SemBinderList where
  | nil
  | cons (h : M0SemBinder) (rest : M0SemBinderList)

inductive M0TermEntry where
  | absent
  | entry (nargs : MM0Nat) (isDef : MBool) (retTy : M0MbTy) (argTys : M0MbTyList) (ucmds : M0UCmdList) (isLocal : MBool)
  | sem (args : M0SemBinderList) (retSort : MM0Nat) (retDeps : DepSet) (body : M0DefBody) (isLocal : MBool)

inductive M0ThmEntry where
  | absent
  | entry (nargs : MM0Nat) (argTys : M0MbTyList) (ucmds : M0UCmdList) (auth : M0KnownAuth) (d : Deps) (isLocal : MBool)
  | sem (args : M0SemBinderList) (hyps : M0ExprList) (concl : M0Expr) (auth : M0KnownAuth) (d : Deps) (isLocal : MBool)

inductive M0HoleTrie where
  | nil
  | node (e : M0ThmEntry) (l : M0HoleTrie) (r : M0HoleTrie)

mutual
inductive M0MbExpr where
  | var (alloc : MM0Nat) (idx : MM0Nat) (bound : MBool) (sort_ : MM0Nat) (deps : DepSet)
  | app (alloc : MM0Nat) (term : MM0Nat) (sort_ : MM0Nat) (deps : DepSet) (args : M0MbExprList)

inductive M0MbExprList where
  | nil
  | cons (e : M0MbExpr) (rest : M0MbExprList)

end

inductive M0MbSlot where
  | expr (e : M0MbExpr)
  | proof (e : M0MbExpr) (d : Deps)
  | conv (l : M0MbExpr) (r : M0MbExpr)
  | coconv (l : M0MbExpr) (r : M0MbExpr)

inductive M0UHeapEntry where
  | arg (e : M0MbExpr)
  | saved (e : M0MbExpr)

inductive M0Cell where
  | none
  | slot (s : M0MbSlot)
  | uheap (u : M0UHeapEntry)
  | sortK (m : M0SortMods)
  | term (e : M0TermEntry)
  | thmK (e : M0ThmEntry)

inductive M0Trie where
  | tleaf
  | tnode (c : M0Cell) (t0 : M0Trie) (t1 : M0Trie)

inductive M0Table where
  | tbl (next : MM0Nat) (tr : M0Trie)

inductive M0Thy where
  | thy (st : M0Table) (tt : M0Table) (kt : M0Table) (ht : M0HoleTrie)

inductive M0ThmMeta where
  | absent
  | metaK (auth : M0KnownAuth) (d : Deps)

inductive M0SlotList where
  | nil
  | cons (s : M0MbSlot) (rest : M0SlotList)

inductive M0BoundDep where
  | bd (bitMask : DepSet) (deps : DepSet)

inductive M0BoundDepList where
  | nil
  | cons (h : M0BoundDep) (rest : M0BoundDepList)

inductive M0HoleRec where
  | hrec (hid : MM0Nat) (goal : M0MbExpr) (hyps : M0MbExprList)

inductive M0HoleRecList where
  | nil
  | cons (h : M0HoleRec) (rest : M0HoleRecList)

inductive M0MbEnv where
  | mbenv (t : M0Thy) (m : M0Mode) (p : M0Policy)

inductive M0MbHoles where
  | mbh (nh : MM0Nat) (hrs : M0HoleRecList)

inductive M0MbCtx where
  | mbctx (env : M0MbEnv) (nb : MM0Nat) (hyps : M0MbExprList) (hl : M0MbHoles)

inductive M0MbState where
  | mbs (ctx : M0MbCtx) (na : MM0Nat) (stk : M0SlotList) (hp : M0Table) (uh : M0Table)

inductive M0UEnv where
  | uenv (um : M0UMode) (stk : M0SlotList) (hyps : M0MbExprList) (d : Deps)

inductive M0PEnv where
  | penv (na : MM0Nat) (uh : M0Table) (ctx : M0MbCtx)

inductive M0ThyRes where
  | ok (t : M0Thy)
  | okHoles (t : M0Thy) (hrs : M0HoleRecList)
  | err (e : M0ErrKind)

inductive M0StateRes where
  | ok (st : M0MbState)
  | err (e : M0ErrKind)

inductive M0StepOut where
  | ok (stk : M0SlotList) (hp : M0Table) (env : M0PEnv)
  | err (e : M0ErrKind)

inductive M0UnifyRes where
  | ok (uh : M0Table) (ue : M0UEnv)
  | err (e : M0ErrKind)

inductive M0PopRes where
  | ok (args : M0MbExprList) (stk : M0SlotList)
  | err (e : M0ErrKind)

inductive M0DepRes where
  | ok (d : DepSet)
  | err (e : M0ErrKind)

inductive M0ThmArgsRes where
  | ok (uh : M0Table) (uhp : MM0Nat)
  | err (e : M0ErrKind)

inductive M0BoolRes where
  | ok
  | err (e : M0ErrKind)

inductive M0URefRes where
  | ok
  | badRef
  | mismatch

inductive M0RefRes where
  | ok (stk : M0SlotList)
  | err (e : M0ErrKind)

inductive M0BuildRes where
  | ok (e : M0MbExpr) (stk : M0SlotList) (na : MM0Nat)
  | err (e : M0ErrKind)

inductive M0ThmRunRes where
  | ok (goal : M0MbExpr) (uh : M0Table) (ue : M0UEnv)
  | err (e : M0ErrKind)

inductive M0OptNat where
  | none
  | ok (n : MM0Nat)

inductive M0OptArgs where
  | err
  | ok (args : M0MbExprList)

inductive M0UAppSave where
  | err
  | ok (args : M0MbExprList) (uh : M0Table) (uhp : MM0Nat)

inductive M0UDummyRes where
  | ok (uh : M0Table) (uhp : MM0Nat)
  | err (e : M0ErrKind)

inductive M0CtaBndRes where
  | ok (ad : DepSet) (uh : M0Table) (uhp : MM0Nat)
  | err (e : M0ErrKind)

inductive M0OptBinder where
  | none
  | some (b : M0SemBinder)

inductive M0OptExpr where
  | none
  | some (e : M0Expr)

inductive M0SemTermTrie where
  | nil
  | node (e : M0TermEntry) (l : M0SemTermTrie) (r : M0SemTermTrie)

mutual
inductive M0Conv where
  | refl (e : M0Expr)
  | symm (c : M0Conv)
  | trans (a : M0Conv) (b : M0Conv)
  | cong (tid : MM0Nat) (cs : M0ConvList)
  | unfold (tid : MM0Nat) (args : M0ExprList) (imgs : M0NatList)

inductive M0ConvList where
  | nil
  | cons (h : M0Conv) (rest : M0ConvList)

end

mutual
inductive M0ProofW where
  | hyp (idx : MM0Nat)
  | thmK (tid : MM0Nat) (args : M0ExprList) (kids : M0ProofWList)
  | conv (c : M0Conv) (kid : M0ProofW)

inductive M0ProofWList where
  | nil
  | cons (h : M0ProofW) (rest : M0ProofWList)

end

inductive M0SemArgInfo where
  | sai (e : M0Expr) (sort_ : MM0Nat) (bound : MBool) (vars : DepSet)

inductive M0SemArgInfoList where
  | nil
  | cons (h : M0SemArgInfo) (rest : M0SemArgInfoList)

inductive M0SemEntry where
  | sae (b : M0SemBinder) (info : M0SemArgInfo) (pos : MM0Nat)

inductive M0SemEntryList where
  | nil
  | cons (h : M0SemEntry) (rest : M0SemEntryList)

inductive M0SemBImg where
  | sbi (pos : MM0Nat) (img : MM0Nat)

inductive M0SemBImgList where
  | nil
  | cons (h : M0SemBImg) (rest : M0SemBImgList)

inductive M0SemTyped where
  | ok (sort_ : MM0Nat) (bound : MBool) (vars : DepSet)
  | err (e : M0ErrKind)

inductive M0SemDepRes where
  | ok (d : DepSet)
  | err (e : M0ErrKind)

inductive M0SemExprRes where
  | ok (e : M0Expr)
  | err (e : M0ErrKind)

inductive M0SemExprsRes where
  | ok (es : M0ExprList)
  | err (e : M0ErrKind)

inductive M0SemConvRes where
  | ok (l : M0Expr) (r : M0Expr) (s : MM0Nat)
  | err (e : M0ErrKind)

inductive M0SemCongRes where
  | ok (ls : M0ExprList) (rs : M0ExprList)
  | err (e : M0ErrKind)

inductive M0SemRowRes where
  | ok (concl : M0Expr) (d : Deps)
  | err (e : M0ErrKind)

inductive M0SemInfosRes where
  | ok (infos : M0SemArgInfoList)
  | err (e : M0ErrKind)

inductive M0SemArgsDepRes where
  | ok (vars : DepSet) (es : M0ExprList)
  | err (e : M0ErrKind)

inductive M0SemBImgsRes where
  | ok (imgs : M0SemBImgList) (bmask : DepSet)
  | err (e : M0ErrKind)

inductive M0SemPwsRes where
  | ok (es : M0ExprList) (d : Deps)
  | err (e : M0ErrKind)

/-! ## Section 3: Complete 89-Sort Value Universe (`MM0Val`) and O(1) Projections -/

inductive MM0Val where
  | nat (v : MM0Nat)
  | bool (v : MBool)
  | cmp (v : MCmp)
  | bit (v : DBit)
  | depSet (v : DepSet)
  | idSet (v : IdSet)
  | deps (v : Deps)
  | knownAuth (v : M0KnownAuth)
  | policy (v : M0Policy)
  | mode (v : M0Mode)
  | uMode (v : M0UMode)
  | errKind (v : M0ErrKind)
  | sortMods (v : M0SortMods)
  | mbTy (v : M0MbTy)
  | mbTyList (v : M0MbTyList)
  | uCmd (v : M0UCmd)
  | uCmdList (v : M0UCmdList)
  | pCmd (v : M0PCmd)
  | pCmdList (v : M0PCmdList)
  | termEntry (v : M0TermEntry)
  | thmEntry (v : M0ThmEntry)
  | holeTrie (v : M0HoleTrie)
  | thy (v : M0Thy)
  | thmMeta (v : M0ThmMeta)
  | mbExpr (v : M0MbExpr)
  | mbExprList (v : M0MbExprList)
  | mbSlot (v : M0MbSlot)
  | slotList (v : M0SlotList)
  | uHeapEntry (v : M0UHeapEntry)
  | cell (v : M0Cell)
  | trie (v : M0Trie)
  | table (v : M0Table)
  | boundDep (v : M0BoundDep)
  | boundDepList (v : M0BoundDepList)
  | holeRec (v : M0HoleRec)
  | holeRecList (v : M0HoleRecList)
  | mbEnv (v : M0MbEnv)
  | mbHoles (v : M0MbHoles)
  | mbCtx (v : M0MbCtx)
  | mbState (v : M0MbState)
  | uEnv (v : M0UEnv)
  | pEnv (v : M0PEnv)
  | thyRes (v : M0ThyRes)
  | stateRes (v : M0StateRes)
  | stepOut (v : M0StepOut)
  | unifyRes (v : M0UnifyRes)
  | popRes (v : M0PopRes)
  | depRes (v : M0DepRes)
  | thmArgsRes (v : M0ThmArgsRes)
  | boolRes (v : M0BoolRes)
  | uRefRes (v : M0URefRes)
  | refRes (v : M0RefRes)
  | buildRes (v : M0BuildRes)
  | thmRunRes (v : M0ThmRunRes)
  | optNat (v : M0OptNat)
  | optArgs (v : M0OptArgs)
  | uAppSave (v : M0UAppSave)
  | uDummyRes (v : M0UDummyRes)
  | ctaBndRes (v : M0CtaBndRes)
  | semBinder (v : M0SemBinder)
  | semBinderList (v : M0SemBinderList)
  | optBinder (v : M0OptBinder)
  | natList (v : M0NatList)
  | expr (v : M0Expr)
  | exprList (v : M0ExprList)
  | optExpr (v : M0OptExpr)
  | defBody (v : M0DefBody)
  | semTermTrie (v : M0SemTermTrie)
  | conv (v : M0Conv)
  | convList (v : M0ConvList)
  | proofW (v : M0ProofW)
  | proofWList (v : M0ProofWList)
  | semArgInfo (v : M0SemArgInfo)
  | semArgInfoList (v : M0SemArgInfoList)
  | semEntry (v : M0SemEntry)
  | semEntryList (v : M0SemEntryList)
  | semBImg (v : M0SemBImg)
  | semBImgList (v : M0SemBImgList)
  | semTyped (v : M0SemTyped)
  | semDepRes (v : M0SemDepRes)
  | semExprRes (v : M0SemExprRes)
  | semExprsRes (v : M0SemExprsRes)
  | semConvRes (v : M0SemConvRes)
  | semCongRes (v : M0SemCongRes)
  | semRowRes (v : M0SemRowRes)
  | semInfosRes (v : M0SemInfosRes)
  | semArgsDepRes (v : M0SemArgsDepRes)
  | semBImgsRes (v : M0SemBImgsRes)
  | semPwsRes (v : M0SemPwsRes)

namespace MM0Val

def asNat? : MM0Val → Option MM0Nat | .nat v => some v | _ => none
theorem asNat?_eq_some {v : MM0Val} {x : MM0Nat} : v.asNat? = some x ↔ v = .nat x := by
  constructor
  · cases v <;> intro h <;> simp only [asNat?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.nat h
  · rintro rfl; rfl
theorem asNat?_nat (x : MM0Nat) : (MM0Val.nat x).asNat? = some x := rfl

def asBool? : MM0Val → Option MBool | .bool v => some v | _ => none
theorem asBool?_eq_some {v : MM0Val} {x : MBool} : v.asBool? = some x ↔ v = .bool x := by
  constructor
  · cases v <;> intro h <;> simp only [asBool?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.bool h
  · rintro rfl; rfl
theorem asBool?_bool (x : MBool) : (MM0Val.bool x).asBool? = some x := rfl

def asCmp? : MM0Val → Option MCmp | .cmp v => some v | _ => none
theorem asCmp?_eq_some {v : MM0Val} {x : MCmp} : v.asCmp? = some x ↔ v = .cmp x := by
  constructor
  · cases v <;> intro h <;> simp only [asCmp?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.cmp h
  · rintro rfl; rfl
theorem asCmp?_cmp (x : MCmp) : (MM0Val.cmp x).asCmp? = some x := rfl

def asBit? : MM0Val → Option DBit | .bit v => some v | _ => none
theorem asBit?_eq_some {v : MM0Val} {x : DBit} : v.asBit? = some x ↔ v = .bit x := by
  constructor
  · cases v <;> intro h <;> simp only [asBit?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.bit h
  · rintro rfl; rfl
theorem asBit?_bit (x : DBit) : (MM0Val.bit x).asBit? = some x := rfl

def asDepSet? : MM0Val → Option DepSet | .depSet v => some v | _ => none
theorem asDepSet?_eq_some {v : MM0Val} {x : DepSet} : v.asDepSet? = some x ↔ v = .depSet x := by
  constructor
  · cases v <;> intro h <;> simp only [asDepSet?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.depSet h
  · rintro rfl; rfl
theorem asDepSet?_depSet (x : DepSet) : (MM0Val.depSet x).asDepSet? = some x := rfl

def asIdSet? : MM0Val → Option IdSet | .idSet v => some v | _ => none
theorem asIdSet?_eq_some {v : MM0Val} {x : IdSet} : v.asIdSet? = some x ↔ v = .idSet x := by
  constructor
  · cases v <;> intro h <;> simp only [asIdSet?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.idSet h
  · rintro rfl; rfl
theorem asIdSet?_idSet (x : IdSet) : (MM0Val.idSet x).asIdSet? = some x := rfl

def asDeps? : MM0Val → Option Deps | .deps v => some v | _ => none
theorem asDeps?_eq_some {v : MM0Val} {x : Deps} : v.asDeps? = some x ↔ v = .deps x := by
  constructor
  · cases v <;> intro h <;> simp only [asDeps?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.deps h
  · rintro rfl; rfl
theorem asDeps?_deps (x : Deps) : (MM0Val.deps x).asDeps? = some x := rfl

def asKnownAuth? : MM0Val → Option M0KnownAuth | .knownAuth v => some v | _ => none
theorem asKnownAuth?_eq_some {v : MM0Val} {x : M0KnownAuth} : v.asKnownAuth? = some x ↔ v = .knownAuth x := by
  constructor
  · cases v <;> intro h <;> simp only [asKnownAuth?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.knownAuth h
  · rintro rfl; rfl
theorem asKnownAuth?_knownAuth (x : M0KnownAuth) : (MM0Val.knownAuth x).asKnownAuth? = some x := rfl

def asPolicy? : MM0Val → Option M0Policy | .policy v => some v | _ => none
theorem asPolicy?_eq_some {v : MM0Val} {x : M0Policy} : v.asPolicy? = some x ↔ v = .policy x := by
  constructor
  · cases v <;> intro h <;> simp only [asPolicy?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.policy h
  · rintro rfl; rfl
theorem asPolicy?_policy (x : M0Policy) : (MM0Val.policy x).asPolicy? = some x := rfl

def asMode? : MM0Val → Option M0Mode | .mode v => some v | _ => none
theorem asMode?_eq_some {v : MM0Val} {x : M0Mode} : v.asMode? = some x ↔ v = .mode x := by
  constructor
  · cases v <;> intro h <;> simp only [asMode?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.mode h
  · rintro rfl; rfl
theorem asMode?_mode (x : M0Mode) : (MM0Val.mode x).asMode? = some x := rfl

def asUMode? : MM0Val → Option M0UMode | .uMode v => some v | _ => none
theorem asUMode?_eq_some {v : MM0Val} {x : M0UMode} : v.asUMode? = some x ↔ v = .uMode x := by
  constructor
  · cases v <;> intro h <;> simp only [asUMode?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.uMode h
  · rintro rfl; rfl
theorem asUMode?_uMode (x : M0UMode) : (MM0Val.uMode x).asUMode? = some x := rfl

def asErrKind? : MM0Val → Option M0ErrKind | .errKind v => some v | _ => none
theorem asErrKind?_eq_some {v : MM0Val} {x : M0ErrKind} : v.asErrKind? = some x ↔ v = .errKind x := by
  constructor
  · cases v <;> intro h <;> simp only [asErrKind?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.errKind h
  · rintro rfl; rfl
theorem asErrKind?_errKind (x : M0ErrKind) : (MM0Val.errKind x).asErrKind? = some x := rfl

def asSortMods? : MM0Val → Option M0SortMods | .sortMods v => some v | _ => none
theorem asSortMods?_eq_some {v : MM0Val} {x : M0SortMods} : v.asSortMods? = some x ↔ v = .sortMods x := by
  constructor
  · cases v <;> intro h <;> simp only [asSortMods?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.sortMods h
  · rintro rfl; rfl
theorem asSortMods?_sortMods (x : M0SortMods) : (MM0Val.sortMods x).asSortMods? = some x := rfl

def asMbTy? : MM0Val → Option M0MbTy | .mbTy v => some v | _ => none
theorem asMbTy?_eq_some {v : MM0Val} {x : M0MbTy} : v.asMbTy? = some x ↔ v = .mbTy x := by
  constructor
  · cases v <;> intro h <;> simp only [asMbTy?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.mbTy h
  · rintro rfl; rfl
theorem asMbTy?_mbTy (x : M0MbTy) : (MM0Val.mbTy x).asMbTy? = some x := rfl

def asMbTyList? : MM0Val → Option M0MbTyList | .mbTyList v => some v | _ => none
theorem asMbTyList?_eq_some {v : MM0Val} {x : M0MbTyList} : v.asMbTyList? = some x ↔ v = .mbTyList x := by
  constructor
  · cases v <;> intro h <;> simp only [asMbTyList?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.mbTyList h
  · rintro rfl; rfl
theorem asMbTyList?_mbTyList (x : M0MbTyList) : (MM0Val.mbTyList x).asMbTyList? = some x := rfl

def asUCmd? : MM0Val → Option M0UCmd | .uCmd v => some v | _ => none
theorem asUCmd?_eq_some {v : MM0Val} {x : M0UCmd} : v.asUCmd? = some x ↔ v = .uCmd x := by
  constructor
  · cases v <;> intro h <;> simp only [asUCmd?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.uCmd h
  · rintro rfl; rfl
theorem asUCmd?_uCmd (x : M0UCmd) : (MM0Val.uCmd x).asUCmd? = some x := rfl

def asUCmdList? : MM0Val → Option M0UCmdList | .uCmdList v => some v | _ => none
theorem asUCmdList?_eq_some {v : MM0Val} {x : M0UCmdList} : v.asUCmdList? = some x ↔ v = .uCmdList x := by
  constructor
  · cases v <;> intro h <;> simp only [asUCmdList?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.uCmdList h
  · rintro rfl; rfl
theorem asUCmdList?_uCmdList (x : M0UCmdList) : (MM0Val.uCmdList x).asUCmdList? = some x := rfl

def asPCmd? : MM0Val → Option M0PCmd | .pCmd v => some v | _ => none
theorem asPCmd?_eq_some {v : MM0Val} {x : M0PCmd} : v.asPCmd? = some x ↔ v = .pCmd x := by
  constructor
  · cases v <;> intro h <;> simp only [asPCmd?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.pCmd h
  · rintro rfl; rfl
theorem asPCmd?_pCmd (x : M0PCmd) : (MM0Val.pCmd x).asPCmd? = some x := rfl

def asPCmdList? : MM0Val → Option M0PCmdList | .pCmdList v => some v | _ => none
theorem asPCmdList?_eq_some {v : MM0Val} {x : M0PCmdList} : v.asPCmdList? = some x ↔ v = .pCmdList x := by
  constructor
  · cases v <;> intro h <;> simp only [asPCmdList?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.pCmdList h
  · rintro rfl; rfl
theorem asPCmdList?_pCmdList (x : M0PCmdList) : (MM0Val.pCmdList x).asPCmdList? = some x := rfl

def asTermEntry? : MM0Val → Option M0TermEntry | .termEntry v => some v | _ => none
theorem asTermEntry?_eq_some {v : MM0Val} {x : M0TermEntry} : v.asTermEntry? = some x ↔ v = .termEntry x := by
  constructor
  · cases v <;> intro h <;> simp only [asTermEntry?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.termEntry h
  · rintro rfl; rfl
theorem asTermEntry?_termEntry (x : M0TermEntry) : (MM0Val.termEntry x).asTermEntry? = some x := rfl

def asThmEntry? : MM0Val → Option M0ThmEntry | .thmEntry v => some v | _ => none
theorem asThmEntry?_eq_some {v : MM0Val} {x : M0ThmEntry} : v.asThmEntry? = some x ↔ v = .thmEntry x := by
  constructor
  · cases v <;> intro h <;> simp only [asThmEntry?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.thmEntry h
  · rintro rfl; rfl
theorem asThmEntry?_thmEntry (x : M0ThmEntry) : (MM0Val.thmEntry x).asThmEntry? = some x := rfl

def asHoleTrie? : MM0Val → Option M0HoleTrie | .holeTrie v => some v | _ => none
theorem asHoleTrie?_eq_some {v : MM0Val} {x : M0HoleTrie} : v.asHoleTrie? = some x ↔ v = .holeTrie x := by
  constructor
  · cases v <;> intro h <;> simp only [asHoleTrie?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.holeTrie h
  · rintro rfl; rfl
theorem asHoleTrie?_holeTrie (x : M0HoleTrie) : (MM0Val.holeTrie x).asHoleTrie? = some x := rfl

def asThy? : MM0Val → Option M0Thy | .thy v => some v | _ => none
theorem asThy?_eq_some {v : MM0Val} {x : M0Thy} : v.asThy? = some x ↔ v = .thy x := by
  constructor
  · cases v <;> intro h <;> simp only [asThy?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.thy h
  · rintro rfl; rfl
theorem asThy?_thy (x : M0Thy) : (MM0Val.thy x).asThy? = some x := rfl

def asThmMeta? : MM0Val → Option M0ThmMeta | .thmMeta v => some v | _ => none
theorem asThmMeta?_eq_some {v : MM0Val} {x : M0ThmMeta} : v.asThmMeta? = some x ↔ v = .thmMeta x := by
  constructor
  · cases v <;> intro h <;> simp only [asThmMeta?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.thmMeta h
  · rintro rfl; rfl
theorem asThmMeta?_thmMeta (x : M0ThmMeta) : (MM0Val.thmMeta x).asThmMeta? = some x := rfl

def asMbExpr? : MM0Val → Option M0MbExpr | .mbExpr v => some v | _ => none
theorem asMbExpr?_eq_some {v : MM0Val} {x : M0MbExpr} : v.asMbExpr? = some x ↔ v = .mbExpr x := by
  constructor
  · cases v <;> intro h <;> simp only [asMbExpr?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.mbExpr h
  · rintro rfl; rfl
theorem asMbExpr?_mbExpr (x : M0MbExpr) : (MM0Val.mbExpr x).asMbExpr? = some x := rfl

def asMbExprList? : MM0Val → Option M0MbExprList | .mbExprList v => some v | _ => none
theorem asMbExprList?_eq_some {v : MM0Val} {x : M0MbExprList} : v.asMbExprList? = some x ↔ v = .mbExprList x := by
  constructor
  · cases v <;> intro h <;> simp only [asMbExprList?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.mbExprList h
  · rintro rfl; rfl
theorem asMbExprList?_mbExprList (x : M0MbExprList) : (MM0Val.mbExprList x).asMbExprList? = some x := rfl

def asMbSlot? : MM0Val → Option M0MbSlot | .mbSlot v => some v | _ => none
theorem asMbSlot?_eq_some {v : MM0Val} {x : M0MbSlot} : v.asMbSlot? = some x ↔ v = .mbSlot x := by
  constructor
  · cases v <;> intro h <;> simp only [asMbSlot?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.mbSlot h
  · rintro rfl; rfl
theorem asMbSlot?_mbSlot (x : M0MbSlot) : (MM0Val.mbSlot x).asMbSlot? = some x := rfl

def asSlotList? : MM0Val → Option M0SlotList | .slotList v => some v | _ => none
theorem asSlotList?_eq_some {v : MM0Val} {x : M0SlotList} : v.asSlotList? = some x ↔ v = .slotList x := by
  constructor
  · cases v <;> intro h <;> simp only [asSlotList?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.slotList h
  · rintro rfl; rfl
theorem asSlotList?_slotList (x : M0SlotList) : (MM0Val.slotList x).asSlotList? = some x := rfl

def asUHeapEntry? : MM0Val → Option M0UHeapEntry | .uHeapEntry v => some v | _ => none
theorem asUHeapEntry?_eq_some {v : MM0Val} {x : M0UHeapEntry} : v.asUHeapEntry? = some x ↔ v = .uHeapEntry x := by
  constructor
  · cases v <;> intro h <;> simp only [asUHeapEntry?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.uHeapEntry h
  · rintro rfl; rfl
theorem asUHeapEntry?_uHeapEntry (x : M0UHeapEntry) : (MM0Val.uHeapEntry x).asUHeapEntry? = some x := rfl

def asCell? : MM0Val → Option M0Cell | .cell v => some v | _ => none
theorem asCell?_eq_some {v : MM0Val} {x : M0Cell} : v.asCell? = some x ↔ v = .cell x := by
  constructor
  · cases v <;> intro h <;> simp only [asCell?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.cell h
  · rintro rfl; rfl
theorem asCell?_cell (x : M0Cell) : (MM0Val.cell x).asCell? = some x := rfl

def asTrie? : MM0Val → Option M0Trie | .trie v => some v | _ => none
theorem asTrie?_eq_some {v : MM0Val} {x : M0Trie} : v.asTrie? = some x ↔ v = .trie x := by
  constructor
  · cases v <;> intro h <;> simp only [asTrie?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.trie h
  · rintro rfl; rfl
theorem asTrie?_trie (x : M0Trie) : (MM0Val.trie x).asTrie? = some x := rfl

def asTable? : MM0Val → Option M0Table | .table v => some v | _ => none
theorem asTable?_eq_some {v : MM0Val} {x : M0Table} : v.asTable? = some x ↔ v = .table x := by
  constructor
  · cases v <;> intro h <;> simp only [asTable?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.table h
  · rintro rfl; rfl
theorem asTable?_table (x : M0Table) : (MM0Val.table x).asTable? = some x := rfl

def asBoundDep? : MM0Val → Option M0BoundDep | .boundDep v => some v | _ => none
theorem asBoundDep?_eq_some {v : MM0Val} {x : M0BoundDep} : v.asBoundDep? = some x ↔ v = .boundDep x := by
  constructor
  · cases v <;> intro h <;> simp only [asBoundDep?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.boundDep h
  · rintro rfl; rfl
theorem asBoundDep?_boundDep (x : M0BoundDep) : (MM0Val.boundDep x).asBoundDep? = some x := rfl

def asBoundDepList? : MM0Val → Option M0BoundDepList | .boundDepList v => some v | _ => none
theorem asBoundDepList?_eq_some {v : MM0Val} {x : M0BoundDepList} : v.asBoundDepList? = some x ↔ v = .boundDepList x := by
  constructor
  · cases v <;> intro h <;> simp only [asBoundDepList?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.boundDepList h
  · rintro rfl; rfl
theorem asBoundDepList?_boundDepList (x : M0BoundDepList) : (MM0Val.boundDepList x).asBoundDepList? = some x := rfl

def asHoleRec? : MM0Val → Option M0HoleRec | .holeRec v => some v | _ => none
theorem asHoleRec?_eq_some {v : MM0Val} {x : M0HoleRec} : v.asHoleRec? = some x ↔ v = .holeRec x := by
  constructor
  · cases v <;> intro h <;> simp only [asHoleRec?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.holeRec h
  · rintro rfl; rfl
theorem asHoleRec?_holeRec (x : M0HoleRec) : (MM0Val.holeRec x).asHoleRec? = some x := rfl

def asHoleRecList? : MM0Val → Option M0HoleRecList | .holeRecList v => some v | _ => none
theorem asHoleRecList?_eq_some {v : MM0Val} {x : M0HoleRecList} : v.asHoleRecList? = some x ↔ v = .holeRecList x := by
  constructor
  · cases v <;> intro h <;> simp only [asHoleRecList?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.holeRecList h
  · rintro rfl; rfl
theorem asHoleRecList?_holeRecList (x : M0HoleRecList) : (MM0Val.holeRecList x).asHoleRecList? = some x := rfl

def asMbEnv? : MM0Val → Option M0MbEnv | .mbEnv v => some v | _ => none
theorem asMbEnv?_eq_some {v : MM0Val} {x : M0MbEnv} : v.asMbEnv? = some x ↔ v = .mbEnv x := by
  constructor
  · cases v <;> intro h <;> simp only [asMbEnv?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.mbEnv h
  · rintro rfl; rfl
theorem asMbEnv?_mbEnv (x : M0MbEnv) : (MM0Val.mbEnv x).asMbEnv? = some x := rfl

def asMbHoles? : MM0Val → Option M0MbHoles | .mbHoles v => some v | _ => none
theorem asMbHoles?_eq_some {v : MM0Val} {x : M0MbHoles} : v.asMbHoles? = some x ↔ v = .mbHoles x := by
  constructor
  · cases v <;> intro h <;> simp only [asMbHoles?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.mbHoles h
  · rintro rfl; rfl
theorem asMbHoles?_mbHoles (x : M0MbHoles) : (MM0Val.mbHoles x).asMbHoles? = some x := rfl

def asMbCtx? : MM0Val → Option M0MbCtx | .mbCtx v => some v | _ => none
theorem asMbCtx?_eq_some {v : MM0Val} {x : M0MbCtx} : v.asMbCtx? = some x ↔ v = .mbCtx x := by
  constructor
  · cases v <;> intro h <;> simp only [asMbCtx?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.mbCtx h
  · rintro rfl; rfl
theorem asMbCtx?_mbCtx (x : M0MbCtx) : (MM0Val.mbCtx x).asMbCtx? = some x := rfl

def asMbState? : MM0Val → Option M0MbState | .mbState v => some v | _ => none
theorem asMbState?_eq_some {v : MM0Val} {x : M0MbState} : v.asMbState? = some x ↔ v = .mbState x := by
  constructor
  · cases v <;> intro h <;> simp only [asMbState?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.mbState h
  · rintro rfl; rfl
theorem asMbState?_mbState (x : M0MbState) : (MM0Val.mbState x).asMbState? = some x := rfl

def asUEnv? : MM0Val → Option M0UEnv | .uEnv v => some v | _ => none
theorem asUEnv?_eq_some {v : MM0Val} {x : M0UEnv} : v.asUEnv? = some x ↔ v = .uEnv x := by
  constructor
  · cases v <;> intro h <;> simp only [asUEnv?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.uEnv h
  · rintro rfl; rfl
theorem asUEnv?_uEnv (x : M0UEnv) : (MM0Val.uEnv x).asUEnv? = some x := rfl

def asPEnv? : MM0Val → Option M0PEnv | .pEnv v => some v | _ => none
theorem asPEnv?_eq_some {v : MM0Val} {x : M0PEnv} : v.asPEnv? = some x ↔ v = .pEnv x := by
  constructor
  · cases v <;> intro h <;> simp only [asPEnv?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.pEnv h
  · rintro rfl; rfl
theorem asPEnv?_pEnv (x : M0PEnv) : (MM0Val.pEnv x).asPEnv? = some x := rfl

def asThyRes? : MM0Val → Option M0ThyRes | .thyRes v => some v | _ => none
theorem asThyRes?_eq_some {v : MM0Val} {x : M0ThyRes} : v.asThyRes? = some x ↔ v = .thyRes x := by
  constructor
  · cases v <;> intro h <;> simp only [asThyRes?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.thyRes h
  · rintro rfl; rfl
theorem asThyRes?_thyRes (x : M0ThyRes) : (MM0Val.thyRes x).asThyRes? = some x := rfl

def asStateRes? : MM0Val → Option M0StateRes | .stateRes v => some v | _ => none
theorem asStateRes?_eq_some {v : MM0Val} {x : M0StateRes} : v.asStateRes? = some x ↔ v = .stateRes x := by
  constructor
  · cases v <;> intro h <;> simp only [asStateRes?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.stateRes h
  · rintro rfl; rfl
theorem asStateRes?_stateRes (x : M0StateRes) : (MM0Val.stateRes x).asStateRes? = some x := rfl

def asStepOut? : MM0Val → Option M0StepOut | .stepOut v => some v | _ => none
theorem asStepOut?_eq_some {v : MM0Val} {x : M0StepOut} : v.asStepOut? = some x ↔ v = .stepOut x := by
  constructor
  · cases v <;> intro h <;> simp only [asStepOut?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.stepOut h
  · rintro rfl; rfl
theorem asStepOut?_stepOut (x : M0StepOut) : (MM0Val.stepOut x).asStepOut? = some x := rfl

def asUnifyRes? : MM0Val → Option M0UnifyRes | .unifyRes v => some v | _ => none
theorem asUnifyRes?_eq_some {v : MM0Val} {x : M0UnifyRes} : v.asUnifyRes? = some x ↔ v = .unifyRes x := by
  constructor
  · cases v <;> intro h <;> simp only [asUnifyRes?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.unifyRes h
  · rintro rfl; rfl
theorem asUnifyRes?_unifyRes (x : M0UnifyRes) : (MM0Val.unifyRes x).asUnifyRes? = some x := rfl

def asPopRes? : MM0Val → Option M0PopRes | .popRes v => some v | _ => none
theorem asPopRes?_eq_some {v : MM0Val} {x : M0PopRes} : v.asPopRes? = some x ↔ v = .popRes x := by
  constructor
  · cases v <;> intro h <;> simp only [asPopRes?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.popRes h
  · rintro rfl; rfl
theorem asPopRes?_popRes (x : M0PopRes) : (MM0Val.popRes x).asPopRes? = some x := rfl

def asDepRes? : MM0Val → Option M0DepRes | .depRes v => some v | _ => none
theorem asDepRes?_eq_some {v : MM0Val} {x : M0DepRes} : v.asDepRes? = some x ↔ v = .depRes x := by
  constructor
  · cases v <;> intro h <;> simp only [asDepRes?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.depRes h
  · rintro rfl; rfl
theorem asDepRes?_depRes (x : M0DepRes) : (MM0Val.depRes x).asDepRes? = some x := rfl

def asThmArgsRes? : MM0Val → Option M0ThmArgsRes | .thmArgsRes v => some v | _ => none
theorem asThmArgsRes?_eq_some {v : MM0Val} {x : M0ThmArgsRes} : v.asThmArgsRes? = some x ↔ v = .thmArgsRes x := by
  constructor
  · cases v <;> intro h <;> simp only [asThmArgsRes?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.thmArgsRes h
  · rintro rfl; rfl
theorem asThmArgsRes?_thmArgsRes (x : M0ThmArgsRes) : (MM0Val.thmArgsRes x).asThmArgsRes? = some x := rfl

def asBoolRes? : MM0Val → Option M0BoolRes | .boolRes v => some v | _ => none
theorem asBoolRes?_eq_some {v : MM0Val} {x : M0BoolRes} : v.asBoolRes? = some x ↔ v = .boolRes x := by
  constructor
  · cases v <;> intro h <;> simp only [asBoolRes?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.boolRes h
  · rintro rfl; rfl
theorem asBoolRes?_boolRes (x : M0BoolRes) : (MM0Val.boolRes x).asBoolRes? = some x := rfl

def asURefRes? : MM0Val → Option M0URefRes | .uRefRes v => some v | _ => none
theorem asURefRes?_eq_some {v : MM0Val} {x : M0URefRes} : v.asURefRes? = some x ↔ v = .uRefRes x := by
  constructor
  · cases v <;> intro h <;> simp only [asURefRes?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.uRefRes h
  · rintro rfl; rfl
theorem asURefRes?_uRefRes (x : M0URefRes) : (MM0Val.uRefRes x).asURefRes? = some x := rfl

def asRefRes? : MM0Val → Option M0RefRes | .refRes v => some v | _ => none
theorem asRefRes?_eq_some {v : MM0Val} {x : M0RefRes} : v.asRefRes? = some x ↔ v = .refRes x := by
  constructor
  · cases v <;> intro h <;> simp only [asRefRes?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.refRes h
  · rintro rfl; rfl
theorem asRefRes?_refRes (x : M0RefRes) : (MM0Val.refRes x).asRefRes? = some x := rfl

def asBuildRes? : MM0Val → Option M0BuildRes | .buildRes v => some v | _ => none
theorem asBuildRes?_eq_some {v : MM0Val} {x : M0BuildRes} : v.asBuildRes? = some x ↔ v = .buildRes x := by
  constructor
  · cases v <;> intro h <;> simp only [asBuildRes?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.buildRes h
  · rintro rfl; rfl
theorem asBuildRes?_buildRes (x : M0BuildRes) : (MM0Val.buildRes x).asBuildRes? = some x := rfl

def asThmRunRes? : MM0Val → Option M0ThmRunRes | .thmRunRes v => some v | _ => none
theorem asThmRunRes?_eq_some {v : MM0Val} {x : M0ThmRunRes} : v.asThmRunRes? = some x ↔ v = .thmRunRes x := by
  constructor
  · cases v <;> intro h <;> simp only [asThmRunRes?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.thmRunRes h
  · rintro rfl; rfl
theorem asThmRunRes?_thmRunRes (x : M0ThmRunRes) : (MM0Val.thmRunRes x).asThmRunRes? = some x := rfl

def asOptNat? : MM0Val → Option M0OptNat | .optNat v => some v | _ => none
theorem asOptNat?_eq_some {v : MM0Val} {x : M0OptNat} : v.asOptNat? = some x ↔ v = .optNat x := by
  constructor
  · cases v <;> intro h <;> simp only [asOptNat?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.optNat h
  · rintro rfl; rfl
theorem asOptNat?_optNat (x : M0OptNat) : (MM0Val.optNat x).asOptNat? = some x := rfl

def asOptArgs? : MM0Val → Option M0OptArgs | .optArgs v => some v | _ => none
theorem asOptArgs?_eq_some {v : MM0Val} {x : M0OptArgs} : v.asOptArgs? = some x ↔ v = .optArgs x := by
  constructor
  · cases v <;> intro h <;> simp only [asOptArgs?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.optArgs h
  · rintro rfl; rfl
theorem asOptArgs?_optArgs (x : M0OptArgs) : (MM0Val.optArgs x).asOptArgs? = some x := rfl

def asUAppSave? : MM0Val → Option M0UAppSave | .uAppSave v => some v | _ => none
theorem asUAppSave?_eq_some {v : MM0Val} {x : M0UAppSave} : v.asUAppSave? = some x ↔ v = .uAppSave x := by
  constructor
  · cases v <;> intro h <;> simp only [asUAppSave?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.uAppSave h
  · rintro rfl; rfl
theorem asUAppSave?_uAppSave (x : M0UAppSave) : (MM0Val.uAppSave x).asUAppSave? = some x := rfl

def asUDummyRes? : MM0Val → Option M0UDummyRes | .uDummyRes v => some v | _ => none
theorem asUDummyRes?_eq_some {v : MM0Val} {x : M0UDummyRes} : v.asUDummyRes? = some x ↔ v = .uDummyRes x := by
  constructor
  · cases v <;> intro h <;> simp only [asUDummyRes?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.uDummyRes h
  · rintro rfl; rfl
theorem asUDummyRes?_uDummyRes (x : M0UDummyRes) : (MM0Val.uDummyRes x).asUDummyRes? = some x := rfl

def asCtaBndRes? : MM0Val → Option M0CtaBndRes | .ctaBndRes v => some v | _ => none
theorem asCtaBndRes?_eq_some {v : MM0Val} {x : M0CtaBndRes} : v.asCtaBndRes? = some x ↔ v = .ctaBndRes x := by
  constructor
  · cases v <;> intro h <;> simp only [asCtaBndRes?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.ctaBndRes h
  · rintro rfl; rfl
theorem asCtaBndRes?_ctaBndRes (x : M0CtaBndRes) : (MM0Val.ctaBndRes x).asCtaBndRes? = some x := rfl

def asSemBinder? : MM0Val → Option M0SemBinder | .semBinder v => some v | _ => none
theorem asSemBinder?_eq_some {v : MM0Val} {x : M0SemBinder} : v.asSemBinder? = some x ↔ v = .semBinder x := by
  constructor
  · cases v <;> intro h <;> simp only [asSemBinder?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.semBinder h
  · rintro rfl; rfl
theorem asSemBinder?_semBinder (x : M0SemBinder) : (MM0Val.semBinder x).asSemBinder? = some x := rfl

def asSemBinderList? : MM0Val → Option M0SemBinderList | .semBinderList v => some v | _ => none
theorem asSemBinderList?_eq_some {v : MM0Val} {x : M0SemBinderList} : v.asSemBinderList? = some x ↔ v = .semBinderList x := by
  constructor
  · cases v <;> intro h <;> simp only [asSemBinderList?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.semBinderList h
  · rintro rfl; rfl
theorem asSemBinderList?_semBinderList (x : M0SemBinderList) : (MM0Val.semBinderList x).asSemBinderList? = some x := rfl

def asOptBinder? : MM0Val → Option M0OptBinder | .optBinder v => some v | _ => none
theorem asOptBinder?_eq_some {v : MM0Val} {x : M0OptBinder} : v.asOptBinder? = some x ↔ v = .optBinder x := by
  constructor
  · cases v <;> intro h <;> simp only [asOptBinder?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.optBinder h
  · rintro rfl; rfl
theorem asOptBinder?_optBinder (x : M0OptBinder) : (MM0Val.optBinder x).asOptBinder? = some x := rfl

def asNatList? : MM0Val → Option M0NatList | .natList v => some v | _ => none
theorem asNatList?_eq_some {v : MM0Val} {x : M0NatList} : v.asNatList? = some x ↔ v = .natList x := by
  constructor
  · cases v <;> intro h <;> simp only [asNatList?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.natList h
  · rintro rfl; rfl
theorem asNatList?_natList (x : M0NatList) : (MM0Val.natList x).asNatList? = some x := rfl

def asExpr? : MM0Val → Option M0Expr | .expr v => some v | _ => none
theorem asExpr?_eq_some {v : MM0Val} {x : M0Expr} : v.asExpr? = some x ↔ v = .expr x := by
  constructor
  · cases v <;> intro h <;> simp only [asExpr?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.expr h
  · rintro rfl; rfl
theorem asExpr?_expr (x : M0Expr) : (MM0Val.expr x).asExpr? = some x := rfl

def asExprList? : MM0Val → Option M0ExprList | .exprList v => some v | _ => none
theorem asExprList?_eq_some {v : MM0Val} {x : M0ExprList} : v.asExprList? = some x ↔ v = .exprList x := by
  constructor
  · cases v <;> intro h <;> simp only [asExprList?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.exprList h
  · rintro rfl; rfl
theorem asExprList?_exprList (x : M0ExprList) : (MM0Val.exprList x).asExprList? = some x := rfl

def asOptExpr? : MM0Val → Option M0OptExpr | .optExpr v => some v | _ => none
theorem asOptExpr?_eq_some {v : MM0Val} {x : M0OptExpr} : v.asOptExpr? = some x ↔ v = .optExpr x := by
  constructor
  · cases v <;> intro h <;> simp only [asOptExpr?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.optExpr h
  · rintro rfl; rfl
theorem asOptExpr?_optExpr (x : M0OptExpr) : (MM0Val.optExpr x).asOptExpr? = some x := rfl

def asDefBody? : MM0Val → Option M0DefBody | .defBody v => some v | _ => none
theorem asDefBody?_eq_some {v : MM0Val} {x : M0DefBody} : v.asDefBody? = some x ↔ v = .defBody x := by
  constructor
  · cases v <;> intro h <;> simp only [asDefBody?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.defBody h
  · rintro rfl; rfl
theorem asDefBody?_defBody (x : M0DefBody) : (MM0Val.defBody x).asDefBody? = some x := rfl

def asSemTermTrie? : MM0Val → Option M0SemTermTrie | .semTermTrie v => some v | _ => none
theorem asSemTermTrie?_eq_some {v : MM0Val} {x : M0SemTermTrie} : v.asSemTermTrie? = some x ↔ v = .semTermTrie x := by
  constructor
  · cases v <;> intro h <;> simp only [asSemTermTrie?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.semTermTrie h
  · rintro rfl; rfl
theorem asSemTermTrie?_semTermTrie (x : M0SemTermTrie) : (MM0Val.semTermTrie x).asSemTermTrie? = some x := rfl

def asConv? : MM0Val → Option M0Conv | .conv v => some v | _ => none
theorem asConv?_eq_some {v : MM0Val} {x : M0Conv} : v.asConv? = some x ↔ v = .conv x := by
  constructor
  · cases v <;> intro h <;> simp only [asConv?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.conv h
  · rintro rfl; rfl
theorem asConv?_conv (x : M0Conv) : (MM0Val.conv x).asConv? = some x := rfl

def asConvList? : MM0Val → Option M0ConvList | .convList v => some v | _ => none
theorem asConvList?_eq_some {v : MM0Val} {x : M0ConvList} : v.asConvList? = some x ↔ v = .convList x := by
  constructor
  · cases v <;> intro h <;> simp only [asConvList?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.convList h
  · rintro rfl; rfl
theorem asConvList?_convList (x : M0ConvList) : (MM0Val.convList x).asConvList? = some x := rfl

def asProofW? : MM0Val → Option M0ProofW | .proofW v => some v | _ => none
theorem asProofW?_eq_some {v : MM0Val} {x : M0ProofW} : v.asProofW? = some x ↔ v = .proofW x := by
  constructor
  · cases v <;> intro h <;> simp only [asProofW?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.proofW h
  · rintro rfl; rfl
theorem asProofW?_proofW (x : M0ProofW) : (MM0Val.proofW x).asProofW? = some x := rfl

def asProofWList? : MM0Val → Option M0ProofWList | .proofWList v => some v | _ => none
theorem asProofWList?_eq_some {v : MM0Val} {x : M0ProofWList} : v.asProofWList? = some x ↔ v = .proofWList x := by
  constructor
  · cases v <;> intro h <;> simp only [asProofWList?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.proofWList h
  · rintro rfl; rfl
theorem asProofWList?_proofWList (x : M0ProofWList) : (MM0Val.proofWList x).asProofWList? = some x := rfl

def asSemArgInfo? : MM0Val → Option M0SemArgInfo | .semArgInfo v => some v | _ => none
theorem asSemArgInfo?_eq_some {v : MM0Val} {x : M0SemArgInfo} : v.asSemArgInfo? = some x ↔ v = .semArgInfo x := by
  constructor
  · cases v <;> intro h <;> simp only [asSemArgInfo?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.semArgInfo h
  · rintro rfl; rfl
theorem asSemArgInfo?_semArgInfo (x : M0SemArgInfo) : (MM0Val.semArgInfo x).asSemArgInfo? = some x := rfl

def asSemArgInfoList? : MM0Val → Option M0SemArgInfoList | .semArgInfoList v => some v | _ => none
theorem asSemArgInfoList?_eq_some {v : MM0Val} {x : M0SemArgInfoList} : v.asSemArgInfoList? = some x ↔ v = .semArgInfoList x := by
  constructor
  · cases v <;> intro h <;> simp only [asSemArgInfoList?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.semArgInfoList h
  · rintro rfl; rfl
theorem asSemArgInfoList?_semArgInfoList (x : M0SemArgInfoList) : (MM0Val.semArgInfoList x).asSemArgInfoList? = some x := rfl

def asSemEntry? : MM0Val → Option M0SemEntry | .semEntry v => some v | _ => none
theorem asSemEntry?_eq_some {v : MM0Val} {x : M0SemEntry} : v.asSemEntry? = some x ↔ v = .semEntry x := by
  constructor
  · cases v <;> intro h <;> simp only [asSemEntry?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.semEntry h
  · rintro rfl; rfl
theorem asSemEntry?_semEntry (x : M0SemEntry) : (MM0Val.semEntry x).asSemEntry? = some x := rfl

def asSemEntryList? : MM0Val → Option M0SemEntryList | .semEntryList v => some v | _ => none
theorem asSemEntryList?_eq_some {v : MM0Val} {x : M0SemEntryList} : v.asSemEntryList? = some x ↔ v = .semEntryList x := by
  constructor
  · cases v <;> intro h <;> simp only [asSemEntryList?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.semEntryList h
  · rintro rfl; rfl
theorem asSemEntryList?_semEntryList (x : M0SemEntryList) : (MM0Val.semEntryList x).asSemEntryList? = some x := rfl

def asSemBImg? : MM0Val → Option M0SemBImg | .semBImg v => some v | _ => none
theorem asSemBImg?_eq_some {v : MM0Val} {x : M0SemBImg} : v.asSemBImg? = some x ↔ v = .semBImg x := by
  constructor
  · cases v <;> intro h <;> simp only [asSemBImg?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.semBImg h
  · rintro rfl; rfl
theorem asSemBImg?_semBImg (x : M0SemBImg) : (MM0Val.semBImg x).asSemBImg? = some x := rfl

def asSemBImgList? : MM0Val → Option M0SemBImgList | .semBImgList v => some v | _ => none
theorem asSemBImgList?_eq_some {v : MM0Val} {x : M0SemBImgList} : v.asSemBImgList? = some x ↔ v = .semBImgList x := by
  constructor
  · cases v <;> intro h <;> simp only [asSemBImgList?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.semBImgList h
  · rintro rfl; rfl
theorem asSemBImgList?_semBImgList (x : M0SemBImgList) : (MM0Val.semBImgList x).asSemBImgList? = some x := rfl

def asSemTyped? : MM0Val → Option M0SemTyped | .semTyped v => some v | _ => none
theorem asSemTyped?_eq_some {v : MM0Val} {x : M0SemTyped} : v.asSemTyped? = some x ↔ v = .semTyped x := by
  constructor
  · cases v <;> intro h <;> simp only [asSemTyped?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.semTyped h
  · rintro rfl; rfl
theorem asSemTyped?_semTyped (x : M0SemTyped) : (MM0Val.semTyped x).asSemTyped? = some x := rfl

def asSemDepRes? : MM0Val → Option M0SemDepRes | .semDepRes v => some v | _ => none
theorem asSemDepRes?_eq_some {v : MM0Val} {x : M0SemDepRes} : v.asSemDepRes? = some x ↔ v = .semDepRes x := by
  constructor
  · cases v <;> intro h <;> simp only [asSemDepRes?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.semDepRes h
  · rintro rfl; rfl
theorem asSemDepRes?_semDepRes (x : M0SemDepRes) : (MM0Val.semDepRes x).asSemDepRes? = some x := rfl

def asSemExprRes? : MM0Val → Option M0SemExprRes | .semExprRes v => some v | _ => none
theorem asSemExprRes?_eq_some {v : MM0Val} {x : M0SemExprRes} : v.asSemExprRes? = some x ↔ v = .semExprRes x := by
  constructor
  · cases v <;> intro h <;> simp only [asSemExprRes?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.semExprRes h
  · rintro rfl; rfl
theorem asSemExprRes?_semExprRes (x : M0SemExprRes) : (MM0Val.semExprRes x).asSemExprRes? = some x := rfl

def asSemExprsRes? : MM0Val → Option M0SemExprsRes | .semExprsRes v => some v | _ => none
theorem asSemExprsRes?_eq_some {v : MM0Val} {x : M0SemExprsRes} : v.asSemExprsRes? = some x ↔ v = .semExprsRes x := by
  constructor
  · cases v <;> intro h <;> simp only [asSemExprsRes?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.semExprsRes h
  · rintro rfl; rfl
theorem asSemExprsRes?_semExprsRes (x : M0SemExprsRes) : (MM0Val.semExprsRes x).asSemExprsRes? = some x := rfl

def asSemConvRes? : MM0Val → Option M0SemConvRes | .semConvRes v => some v | _ => none
theorem asSemConvRes?_eq_some {v : MM0Val} {x : M0SemConvRes} : v.asSemConvRes? = some x ↔ v = .semConvRes x := by
  constructor
  · cases v <;> intro h <;> simp only [asSemConvRes?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.semConvRes h
  · rintro rfl; rfl
theorem asSemConvRes?_semConvRes (x : M0SemConvRes) : (MM0Val.semConvRes x).asSemConvRes? = some x := rfl

def asSemCongRes? : MM0Val → Option M0SemCongRes | .semCongRes v => some v | _ => none
theorem asSemCongRes?_eq_some {v : MM0Val} {x : M0SemCongRes} : v.asSemCongRes? = some x ↔ v = .semCongRes x := by
  constructor
  · cases v <;> intro h <;> simp only [asSemCongRes?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.semCongRes h
  · rintro rfl; rfl
theorem asSemCongRes?_semCongRes (x : M0SemCongRes) : (MM0Val.semCongRes x).asSemCongRes? = some x := rfl

def asSemRowRes? : MM0Val → Option M0SemRowRes | .semRowRes v => some v | _ => none
theorem asSemRowRes?_eq_some {v : MM0Val} {x : M0SemRowRes} : v.asSemRowRes? = some x ↔ v = .semRowRes x := by
  constructor
  · cases v <;> intro h <;> simp only [asSemRowRes?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.semRowRes h
  · rintro rfl; rfl
theorem asSemRowRes?_semRowRes (x : M0SemRowRes) : (MM0Val.semRowRes x).asSemRowRes? = some x := rfl

def asSemInfosRes? : MM0Val → Option M0SemInfosRes | .semInfosRes v => some v | _ => none
theorem asSemInfosRes?_eq_some {v : MM0Val} {x : M0SemInfosRes} : v.asSemInfosRes? = some x ↔ v = .semInfosRes x := by
  constructor
  · cases v <;> intro h <;> simp only [asSemInfosRes?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.semInfosRes h
  · rintro rfl; rfl
theorem asSemInfosRes?_semInfosRes (x : M0SemInfosRes) : (MM0Val.semInfosRes x).asSemInfosRes? = some x := rfl

def asSemArgsDepRes? : MM0Val → Option M0SemArgsDepRes | .semArgsDepRes v => some v | _ => none
theorem asSemArgsDepRes?_eq_some {v : MM0Val} {x : M0SemArgsDepRes} : v.asSemArgsDepRes? = some x ↔ v = .semArgsDepRes x := by
  constructor
  · cases v <;> intro h <;> simp only [asSemArgsDepRes?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.semArgsDepRes h
  · rintro rfl; rfl
theorem asSemArgsDepRes?_semArgsDepRes (x : M0SemArgsDepRes) : (MM0Val.semArgsDepRes x).asSemArgsDepRes? = some x := rfl

def asSemBImgsRes? : MM0Val → Option M0SemBImgsRes | .semBImgsRes v => some v | _ => none
theorem asSemBImgsRes?_eq_some {v : MM0Val} {x : M0SemBImgsRes} : v.asSemBImgsRes? = some x ↔ v = .semBImgsRes x := by
  constructor
  · cases v <;> intro h <;> simp only [asSemBImgsRes?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.semBImgsRes h
  · rintro rfl; rfl
theorem asSemBImgsRes?_semBImgsRes (x : M0SemBImgsRes) : (MM0Val.semBImgsRes x).asSemBImgsRes? = some x := rfl

def asSemPwsRes? : MM0Val → Option M0SemPwsRes | .semPwsRes v => some v | _ => none
theorem asSemPwsRes?_eq_some {v : MM0Val} {x : M0SemPwsRes} : v.asSemPwsRes? = some x ↔ v = .semPwsRes x := by
  constructor
  · cases v <;> intro h <;> simp only [asSemPwsRes?, Option.some.injEq, reduceCtorEq] at h; exact congrArg MM0Val.semPwsRes h
  · rintro rfl; rfl
theorem asSemPwsRes?_semPwsRes (x : M0SemPwsRes) : (MM0Val.semPwsRes x).asSemPwsRes? = some x := rfl

end MM0Val

/-! ## Section 4: Flat 263-Constructor Decoder (`mm0EvalCon`) -/

def mm0EvalCon : String → List MM0Val → Option MM0Val
  -- Nat (3)
  | "nat.z", [] => some (.nat .z)
  | "nat.b0", [v1] => do let x1 ← v1.asNat?; some (.nat (MM0Nat.b0 x1))
  | "nat.b1", [v1] => do let x1 ← v1.asNat?; some (.nat (MM0Nat.b1 x1))
  -- Bool (2)
  | "bool.t", [] => some (.bool .t)
  | "bool.f", [] => some (.bool .f)
  -- Cmp (3)
  | "cmp.lt", [] => some (.cmp .lt)
  | "cmp.eq", [] => some (.cmp .eq)
  | "cmp.gt", [] => some (.cmp .gt)
  -- Bit (2)
  | "b0", [] => some (.bit .b0)
  | "b1", [] => some (.bit .b1)
  -- DepSet (2)
  | "ds.z", [] => some (.depSet .z)
  | "ds.bit", [v1, v2] => do let x1 ← v1.asBit?; let x2 ← v2.asDepSet?; some (.depSet (DepSet.bit x1 x2))
  -- IdSet (2)
  | "ns.nil", [] => some (.idSet .nil)
  | "ns.node", [v1, v2, v3] => do let x1 ← v1.asBool?; let x2 ← v2.asIdSet?; let x3 ← v3.asIdSet?; some (.idSet (IdSet.node x1 x2 x3))
  -- Deps (1)
  | "deps", [v1, v2] => do let x1 ← v1.asIdSet?; let x2 ← v2.asIdSet?; some (.deps (Deps.mk x1 x2))
  -- KnownAuth (3)
  | "ka.axiom", [] => some (.knownAuth .axiomK)
  | "ka.hole", [] => some (.knownAuth .hole)
  | "ka.thm", [] => some (.knownAuth .thmK)
  -- Policy (2)
  | "pol.strict", [] => some (.policy .strict)
  | "pol.holes", [] => some (.policy .holes)
  -- Mode (2)
  | "mode.def", [] => some (.mode .defK)
  | "mode.thm", [] => some (.mode .thmK)
  -- UMode (3)
  | "umode.def", [] => some (.uMode .defK)
  | "umode.thm", [] => some (.uMode .thmK)
  | "umode.thm-end", [] => some (.uMode .thmEnd)
  -- ErrKind (64)
  | "err.refused", [] => some (.errKind .refused)
  | "err.malformed", [] => some (.errKind .malformed)
  | "err.next-stmt", [] => some (.errKind .nextStmt)
  | "err.sort-ovf", [] => some (.errKind .sortOvf)
  | "err.term-ovf", [] => some (.errKind .termOvf)
  | "err.thm-ovf", [] => some (.errKind .thmOvf)
  | "err.local-term", [] => some (.errKind .localTerm)
  | "err.bad-opcode", [] => some (.errKind .badOpcode)
  | "err.trunc-stream", [] => some (.errKind .truncStream)
  | "err.missing-sorts", [] => some (.errKind .missingSorts)
  | "err.missing-terms", [] => some (.errKind .missingTerms)
  | "err.missing-thms", [] => some (.errKind .missingThms)
  | "err.bad-ret-sort", [] => some (.errKind .badRetSort)
  | "err.term-pure", [] => some (.errKind .termPure)
  | "err.bad-binder-sort", [] => some (.errKind .badBinderSort)
  | "err.bound-strict", [] => some (.errKind .boundStrict)
  | "err.bad-binder-deps", [] => some (.errKind .badBinderDeps)
  | "err.bad-ret-type", [] => some (.errKind .badRetType)
  | "err.stack-not-one", [] => some (.errKind .stackNotOne)
  | "err.bad-stack-slot", [] => some (.errKind .badStackSlot)
  | "err.type-mismatch", [] => some (.errKind .typeMismatch)
  | "err.unaccounted-deps", [] => some (.errKind .unaccountedDeps)
  | "err.not-provable", [] => some (.errKind .notProvable)
  | "err.bad-ref", [] => some (.errKind .badRef)
  | "err.conv-ref", [] => some (.errKind .convRef)
  | "err.refl", [] => some (.errKind .refl)
  | "err.cong", [] => some (.errKind .cong)
  | "err.not-def", [] => some (.errKind .notDef)
  | "err.save-oblig", [] => some (.errKind .saveOblig)
  | "err.bad-dummy-sort", [] => some (.errKind .badDummySort)
  | "err.dummy-strict", [] => some (.errKind .dummyStrict)
  | "err.dummy-free", [] => some (.errKind .dummyFree)
  | "err.dummy-limit", [] => some (.errKind .dummyLimit)
  | "err.def-opcode", [] => some (.errKind .defOpcode)
  | "err.sorry", [] => some (.errKind .sorryK)
  | "err.term-oob", [] => some (.errKind .termOob)
  | "err.thm-oob", [] => some (.errKind .thmOob)
  | "err.dv", [] => some (.errKind .dv)
  | "err.u-unfinished", [] => some (.errKind .uUnfinished)
  | "err.u-hyps-left", [] => some (.errKind .uHypsLeft)
  | "err.u-ref", [] => some (.errKind .uRef)
  | "err.u-term", [] => some (.errKind .uTerm)
  | "err.u-dummy-thm", [] => some (.errKind .uDummyThm)
  | "err.u-dummy", [] => some (.errKind .uDummy)
  | "err.u-dummy-dv", [] => some (.errKind .uDummyDv)
  | "err.u-hyp-def", [] => some (.errKind .uHypDef)
  | "err.u-hyp-underflow", [] => some (.errKind .uHypUnderflow)
  | "err.hole-cycle", [] => some (.errKind .holeCycle)
  | "err.hole-not-open", [] => some (.errKind .holeNotOpen)
  | "err.sem-unknown-var", [] => some (.errKind .semUnknownVar)
  | "err.sem-unknown-term", [] => some (.errKind .semUnknownTerm)
  | "err.sem-unknown-thm", [] => some (.errKind .semUnknownThm)
  | "err.sem-arity", [] => some (.errKind .semArity)
  | "err.sem-bound-deps", [] => some (.errKind .semBoundDeps)
  | "err.sem-stmt-dummy", [] => some (.errKind .semStmtDummy)
  | "err.sem-trans", [] => some (.errKind .semTrans)
  | "err.sem-unfold-dummies", [] => some (.errKind .semUnfoldDummies)
  | "err.sem-unfold-sort", [] => some (.errKind .semUnfoldSort)
  | "err.sem-unfold-fresh", [] => some (.errKind .semUnfoldFresh)
  | "err.sem-bad-hyp", [] => some (.errKind .semBadHyp)
  | "err.sem-parent-mismatch", [] => some (.errKind .semParentMismatch)
  | "err.sem-claim-mismatch", [] => some (.errKind .semClaimMismatch)
  | "err.sem-conv-parent", [] => some (.errKind .semConvParent)
  | "err.sem-root-mismatch", [] => some (.errKind .semRootMismatch)
  -- SortMods (1)
  | "sm", [v1, v2, v3, v4] => do let x1 ← v1.asBool?; let x2 ← v2.asBool?; let x3 ← v3.asBool?; let x4 ← v4.asBool?; some (.sortMods (M0SortMods.sm x1 x2 x3 x4))
  -- MbTy (1)
  | "mt", [v1, v2, v3] => do let x1 ← v1.asBool?; let x2 ← v2.asNat?; let x3 ← v3.asDepSet?; some (.mbTy (M0MbTy.mt x1 x2 x3))
  -- MbTyList (2)
  | "mts.nil", [] => some (.mbTyList .nil)
  | "mts.cons", [v1, v2] => do let x1 ← v1.asMbTy?; let x2 ← v2.asMbTyList?; some (.mbTyList (M0MbTyList.cons x1 x2))
  -- UCmd (7)
  | "uc.term", [v1] => do let x1 ← v1.asNat?; some (.uCmd (M0UCmd.term x1))
  | "uc.term-save", [v1] => do let x1 ← v1.asNat?; some (.uCmd (M0UCmd.termSave x1))
  | "uc.ref", [v1] => do let x1 ← v1.asNat?; some (.uCmd (M0UCmd.ref x1))
  | "uc.dummy", [v1] => do let x1 ← v1.asNat?; some (.uCmd (M0UCmd.dummy x1))
  | "uc.hyp", [] => some (.uCmd .hyp)
  | "uc.bad", [] => some (.uCmd .bad)
  | "uc.err", [] => some (.uCmd .err)
  -- UCmdList (2)
  | "ucs.nil", [] => some (.uCmdList .nil)
  | "ucs.cons", [v1, v2] => do let x1 ← v1.asUCmd?; let x2 ← v2.asUCmdList?; some (.uCmdList (M0UCmdList.cons x1 x2))
  -- PCmd (18)
  | "pc.term", [v1] => do let x1 ← v1.asNat?; some (.pCmd (M0PCmd.term x1))
  | "pc.term-save", [v1] => do let x1 ← v1.asNat?; some (.pCmd (M0PCmd.termSave x1))
  | "pc.ref", [v1] => do let x1 ← v1.asNat?; some (.pCmd (M0PCmd.ref x1))
  | "pc.dummy", [v1] => do let x1 ← v1.asNat?; some (.pCmd (M0PCmd.dummy x1))
  | "pc.thm", [v1] => do let x1 ← v1.asNat?; some (.pCmd (M0PCmd.thmK x1))
  | "pc.thm-save", [v1] => do let x1 ← v1.asNat?; some (.pCmd (M0PCmd.thmSave x1))
  | "pc.hyp", [] => some (.pCmd .hyp)
  | "pc.conv", [] => some (.pCmd .conv)
  | "pc.refl", [] => some (.pCmd .refl)
  | "pc.symm", [] => some (.pCmd .symm)
  | "pc.cong", [] => some (.pCmd .cong)
  | "pc.unfold", [] => some (.pCmd .unfold)
  | "pc.conv-cut", [] => some (.pCmd .convCut)
  | "pc.conv-save", [] => some (.pCmd .convSave)
  | "pc.save", [] => some (.pCmd .save)
  | "pc.sorry", [] => some (.pCmd .sorryK)
  | "pc.bad", [] => some (.pCmd .bad)
  | "pc.err", [] => some (.pCmd .err)
  -- PCmdList (2)
  | "pcs.nil", [] => some (.pCmdList .nil)
  | "pcs.cons", [v1, v2] => do let x1 ← v1.asPCmd?; let x2 ← v2.asPCmdList?; some (.pCmdList (M0PCmdList.cons x1 x2))
  -- TermEntry (3)
  | "te.absent", [] => some (.termEntry .absent)
  | "te.entry", [v1, v2, v3, v4, v5, v6] => do let x1 ← v1.asNat?; let x2 ← v2.asBool?; let x3 ← v3.asMbTy?; let x4 ← v4.asMbTyList?; let x5 ← v5.asUCmdList?; let x6 ← v6.asBool?; some (.termEntry (M0TermEntry.entry x1 x2 x3 x4 x5 x6))
  | "te.sem", [v1, v2, v3, v4, v5] => do let x1 ← v1.asSemBinderList?; let x2 ← v2.asNat?; let x3 ← v3.asDepSet?; let x4 ← v4.asDefBody?; let x5 ← v5.asBool?; some (.termEntry (M0TermEntry.sem x1 x2 x3 x4 x5))
  -- ThmEntry (3)
  | "ke.absent", [] => some (.thmEntry .absent)
  | "ke.entry", [v1, v2, v3, v4, v5, v6] => do let x1 ← v1.asNat?; let x2 ← v2.asMbTyList?; let x3 ← v3.asUCmdList?; let x4 ← v4.asKnownAuth?; let x5 ← v5.asDeps?; let x6 ← v6.asBool?; some (.thmEntry (M0ThmEntry.entry x1 x2 x3 x4 x5 x6))
  | "ke.sem", [v1, v2, v3, v4, v5, v6] => do let x1 ← v1.asSemBinderList?; let x2 ← v2.asExprList?; let x3 ← v3.asExpr?; let x4 ← v4.asKnownAuth?; let x5 ← v5.asDeps?; let x6 ← v6.asBool?; some (.thmEntry (M0ThmEntry.sem x1 x2 x3 x4 x5 x6))
  -- HoleTrie (2)
  | "ht.nil", [] => some (.holeTrie .nil)
  | "ht.node", [v1, v2, v3] => do let x1 ← v1.asThmEntry?; let x2 ← v2.asHoleTrie?; let x3 ← v3.asHoleTrie?; some (.holeTrie (M0HoleTrie.node x1 x2 x3))
  -- Thy (1)
  | "thy", [v1, v2, v3, v4] => do let x1 ← v1.asTable?; let x2 ← v2.asTable?; let x3 ← v3.asTable?; let x4 ← v4.asHoleTrie?; some (.thy (M0Thy.thy x1 x2 x3 x4))
  -- ThmMeta (2)
  | "tm.absent", [] => some (.thmMeta .absent)
  | "tm.meta", [v1, v2] => do let x1 ← v1.asKnownAuth?; let x2 ← v2.asDeps?; some (.thmMeta (M0ThmMeta.metaK x1 x2))
  -- MbExpr (2)
  | "mb.var", [v1, v2, v3, v4, v5] => do let x1 ← v1.asNat?; let x2 ← v2.asNat?; let x3 ← v3.asBool?; let x4 ← v4.asNat?; let x5 ← v5.asDepSet?; some (.mbExpr (M0MbExpr.var x1 x2 x3 x4 x5))
  | "mb.app", [v1, v2, v3, v4, v5] => do let x1 ← v1.asNat?; let x2 ← v2.asNat?; let x3 ← v3.asNat?; let x4 ← v4.asDepSet?; let x5 ← v5.asMbExprList?; some (.mbExpr (M0MbExpr.app x1 x2 x3 x4 x5))
  -- MbExprList (2)
  | "mbe.nil", [] => some (.mbExprList .nil)
  | "mbe.cons", [v1, v2] => do let x1 ← v1.asMbExpr?; let x2 ← v2.asMbExprList?; some (.mbExprList (M0MbExprList.cons x1 x2))
  -- MbSlot (4)
  | "sl.expr", [v1] => do let x1 ← v1.asMbExpr?; some (.mbSlot (M0MbSlot.expr x1))
  | "sl.proof", [v1, v2] => do let x1 ← v1.asMbExpr?; let x2 ← v2.asDeps?; some (.mbSlot (M0MbSlot.proof x1 x2))
  | "sl.conv", [v1, v2] => do let x1 ← v1.asMbExpr?; let x2 ← v2.asMbExpr?; some (.mbSlot (M0MbSlot.conv x1 x2))
  | "sl.coconv", [v1, v2] => do let x1 ← v1.asMbExpr?; let x2 ← v2.asMbExpr?; some (.mbSlot (M0MbSlot.coconv x1 x2))
  -- SlotList (2)
  | "sls.nil", [] => some (.slotList .nil)
  | "sls.cons", [v1, v2] => do let x1 ← v1.asMbSlot?; let x2 ← v2.asSlotList?; some (.slotList (M0SlotList.cons x1 x2))
  -- UHeapEntry (2)
  | "uh.arg", [v1] => do let x1 ← v1.asMbExpr?; some (.uHeapEntry (M0UHeapEntry.arg x1))
  | "uh.saved", [v1] => do let x1 ← v1.asMbExpr?; some (.uHeapEntry (M0UHeapEntry.saved x1))
  -- Cell (6)
  | "c.none", [] => some (.cell .none)
  | "c.slot", [v1] => do let x1 ← v1.asMbSlot?; some (.cell (M0Cell.slot x1))
  | "c.uheap", [v1] => do let x1 ← v1.asUHeapEntry?; some (.cell (M0Cell.uheap x1))
  | "c.sort", [v1] => do let x1 ← v1.asSortMods?; some (.cell (M0Cell.sortK x1))
  | "c.term", [v1] => do let x1 ← v1.asTermEntry?; some (.cell (M0Cell.term x1))
  | "c.thm", [v1] => do let x1 ← v1.asThmEntry?; some (.cell (M0Cell.thmK x1))
  -- Trie (2)
  | "tleaf", [] => some (.trie .tleaf)
  | "tnode", [v1, v2, v3] => do let x1 ← v1.asCell?; let x2 ← v2.asTrie?; let x3 ← v3.asTrie?; some (.trie (M0Trie.tnode x1 x2 x3))
  -- Table (1)
  | "tbl", [v1, v2] => do let x1 ← v1.asNat?; let x2 ← v2.asTrie?; some (.table (M0Table.tbl x1 x2))
  -- BoundDep (1)
  | "bd", [v1, v2] => do let x1 ← v1.asDepSet?; let x2 ← v2.asDepSet?; some (.boundDep (M0BoundDep.bd x1 x2))
  -- BoundDepList (2)
  | "bdl.nil", [] => some (.boundDepList .nil)
  | "bdl.cons", [v1, v2] => do let x1 ← v1.asBoundDep?; let x2 ← v2.asBoundDepList?; some (.boundDepList (M0BoundDepList.cons x1 x2))
  -- HoleRec (1)
  | "hrec", [v1, v2, v3] => do let x1 ← v1.asNat?; let x2 ← v2.asMbExpr?; let x3 ← v3.asMbExprList?; some (.holeRec (M0HoleRec.hrec x1 x2 x3))
  -- HoleRecList (2)
  | "hrs.nil", [] => some (.holeRecList .nil)
  | "hrs.cons", [v1, v2] => do let x1 ← v1.asHoleRec?; let x2 ← v2.asHoleRecList?; some (.holeRecList (M0HoleRecList.cons x1 x2))
  -- MbEnv (1)
  | "mbenv", [v1, v2, v3] => do let x1 ← v1.asThy?; let x2 ← v2.asMode?; let x3 ← v3.asPolicy?; some (.mbEnv (M0MbEnv.mbenv x1 x2 x3))
  -- MbHoles (1)
  | "mbh", [v1, v2] => do let x1 ← v1.asNat?; let x2 ← v2.asHoleRecList?; some (.mbHoles (M0MbHoles.mbh x1 x2))
  -- MbCtx (1)
  | "mbctx", [v1, v2, v3, v4] => do let x1 ← v1.asMbEnv?; let x2 ← v2.asNat?; let x3 ← v3.asMbExprList?; let x4 ← v4.asMbHoles?; some (.mbCtx (M0MbCtx.mbctx x1 x2 x3 x4))
  -- MbState (1)
  | "mbs", [v1, v2, v3, v4, v5] => do let x1 ← v1.asMbCtx?; let x2 ← v2.asNat?; let x3 ← v3.asSlotList?; let x4 ← v4.asTable?; let x5 ← v5.asTable?; some (.mbState (M0MbState.mbs x1 x2 x3 x4 x5))
  -- UEnv (1)
  | "uenv", [v1, v2, v3, v4] => do let x1 ← v1.asUMode?; let x2 ← v2.asSlotList?; let x3 ← v3.asMbExprList?; let x4 ← v4.asDeps?; some (.uEnv (M0UEnv.uenv x1 x2 x3 x4))
  -- PEnv (1)
  | "penv", [v1, v2, v3] => do let x1 ← v1.asNat?; let x2 ← v2.asTable?; let x3 ← v3.asMbCtx?; some (.pEnv (M0PEnv.penv x1 x2 x3))
  -- ThyRes (3)
  | "tres.ok", [v1] => do let x1 ← v1.asThy?; some (.thyRes (M0ThyRes.ok x1))
  | "tres.ok-holes", [v1, v2] => do let x1 ← v1.asThy?; let x2 ← v2.asHoleRecList?; some (.thyRes (M0ThyRes.okHoles x1 x2))
  | "tres.err", [v1] => do let x1 ← v1.asErrKind?; some (.thyRes (M0ThyRes.err x1))
  -- StateRes (2)
  | "sres.ok", [v1] => do let x1 ← v1.asMbState?; some (.stateRes (M0StateRes.ok x1))
  | "sres.err", [v1] => do let x1 ← v1.asErrKind?; some (.stateRes (M0StateRes.err x1))
  -- StepOut (2)
  | "so.ok", [v1, v2, v3] => do let x1 ← v1.asSlotList?; let x2 ← v2.asTable?; let x3 ← v3.asPEnv?; some (.stepOut (M0StepOut.ok x1 x2 x3))
  | "so.err", [v1] => do let x1 ← v1.asErrKind?; some (.stepOut (M0StepOut.err x1))
  -- UnifyRes (2)
  | "ures.ok", [v1, v2] => do let x1 ← v1.asTable?; let x2 ← v2.asUEnv?; some (.unifyRes (M0UnifyRes.ok x1 x2))
  | "ures.err", [v1] => do let x1 ← v1.asErrKind?; some (.unifyRes (M0UnifyRes.err x1))
  -- PopRes (2)
  | "pres.ok", [v1, v2] => do let x1 ← v1.asMbExprList?; let x2 ← v2.asSlotList?; some (.popRes (M0PopRes.ok x1 x2))
  | "pres.err", [v1] => do let x1 ← v1.asErrKind?; some (.popRes (M0PopRes.err x1))
  -- DepRes (2)
  | "dres.ok", [v1] => do let x1 ← v1.asDepSet?; some (.depRes (M0DepRes.ok x1))
  | "dres.err", [v1] => do let x1 ← v1.asErrKind?; some (.depRes (M0DepRes.err x1))
  -- ThmArgsRes (2)
  | "tares.ok", [v1, v2] => do let x1 ← v1.asTable?; let x2 ← v2.asNat?; some (.thmArgsRes (M0ThmArgsRes.ok x1 x2))
  | "tares.err", [v1] => do let x1 ← v1.asErrKind?; some (.thmArgsRes (M0ThmArgsRes.err x1))
  -- BoolRes (2)
  | "bres.ok", [] => some (.boolRes .ok)
  | "bres.err", [v1] => do let x1 ← v1.asErrKind?; some (.boolRes (M0BoolRes.err x1))
  -- URefRes (3)
  | "ur.ok", [] => some (.uRefRes .ok)
  | "ur.bad-ref", [] => some (.uRefRes .badRef)
  | "ur.mismatch", [] => some (.uRefRes .mismatch)
  -- RefRes (2)
  | "rres.ok", [v1] => do let x1 ← v1.asSlotList?; some (.refRes (M0RefRes.ok x1))
  | "rres.err", [v1] => do let x1 ← v1.asErrKind?; some (.refRes (M0RefRes.err x1))
  -- BuildRes (2)
  | "bld.ok", [v1, v2, v3] => do let x1 ← v1.asMbExpr?; let x2 ← v2.asSlotList?; let x3 ← v3.asNat?; some (.buildRes (M0BuildRes.ok x1 x2 x3))
  | "bld.err", [v1] => do let x1 ← v1.asErrKind?; some (.buildRes (M0BuildRes.err x1))
  -- ThmRunRes (2)
  | "trr.ok", [v1, v2, v3] => do let x1 ← v1.asMbExpr?; let x2 ← v2.asTable?; let x3 ← v3.asUEnv?; some (.thmRunRes (M0ThmRunRes.ok x1 x2 x3))
  | "trr.err", [v1] => do let x1 ← v1.asErrKind?; some (.thmRunRes (M0ThmRunRes.err x1))
  -- OptNat (2)
  | "on.none", [] => some (.optNat .none)
  | "on.ok", [v1] => do let x1 ← v1.asNat?; some (.optNat (M0OptNat.ok x1))
  -- OptArgs (2)
  | "oa.err", [] => some (.optArgs .err)
  | "oa.ok", [v1] => do let x1 ← v1.asMbExprList?; some (.optArgs (M0OptArgs.ok x1))
  -- UAppSave (2)
  | "uas.err", [] => some (.uAppSave .err)
  | "uas.ok", [v1, v2, v3] => do let x1 ← v1.asMbExprList?; let x2 ← v2.asTable?; let x3 ← v3.asNat?; some (.uAppSave (M0UAppSave.ok x1 x2 x3))
  -- UDummyRes (2)
  | "udr.ok", [v1, v2] => do let x1 ← v1.asTable?; let x2 ← v2.asNat?; some (.uDummyRes (M0UDummyRes.ok x1 x2))
  | "udr.err", [v1] => do let x1 ← v1.asErrKind?; some (.uDummyRes (M0UDummyRes.err x1))
  -- CtaBndRes (2)
  | "cbr.ok", [v1, v2, v3] => do let x1 ← v1.asDepSet?; let x2 ← v2.asTable?; let x3 ← v3.asNat?; some (.ctaBndRes (M0CtaBndRes.ok x1 x2 x3))
  | "cbr.err", [v1] => do let x1 ← v1.asErrKind?; some (.ctaBndRes (M0CtaBndRes.err x1))
  -- SemBinder (2)
  | "sb.bound", [v1] => do let x1 ← v1.asNat?; some (.semBinder (M0SemBinder.bound x1))
  | "sb.reg", [v1, v2] => do let x1 ← v1.asNat?; let x2 ← v2.asDepSet?; some (.semBinder (M0SemBinder.reg x1 x2))
  -- SemBinderList (2)
  | "sbs.nil", [] => some (.semBinderList .nil)
  | "sbs.cons", [v1, v2] => do let x1 ← v1.asSemBinder?; let x2 ← v2.asSemBinderList?; some (.semBinderList (M0SemBinderList.cons x1 x2))
  -- OptBinder (2)
  | "ob.none", [] => some (.optBinder .none)
  | "ob.some", [v1] => do let x1 ← v1.asSemBinder?; some (.optBinder (M0OptBinder.some x1))
  -- NatList (2)
  | "nl.nil", [] => some (.natList .nil)
  | "nl.cons", [v1, v2] => do let x1 ← v1.asNat?; let x2 ← v2.asNatList?; some (.natList (M0NatList.cons x1 x2))
  -- Expr (2)
  | "e.var", [v1] => do let x1 ← v1.asNat?; some (.expr (M0Expr.var x1))
  | "e.app", [v1, v2] => do let x1 ← v1.asNat?; let x2 ← v2.asExprList?; some (.expr (M0Expr.app x1 x2))
  -- ExprList (2)
  | "es.nil", [] => some (.exprList .nil)
  | "es.cons", [v1, v2] => do let x1 ← v1.asExpr?; let x2 ← v2.asExprList?; some (.exprList (M0ExprList.cons x1 x2))
  -- OptExpr (2)
  | "oe.none", [] => some (.optExpr .none)
  | "oe.some", [v1] => do let x1 ← v1.asExpr?; some (.optExpr (M0OptExpr.some x1))
  -- DefBody (2)
  | "db.none", [] => some (.defBody .none)
  | "db.some", [v1, v2] => do let x1 ← v1.asNatList?; let x2 ← v2.asExpr?; some (.defBody (M0DefBody.some x1 x2))
  -- SemTermTrie (2)
  | "stt.nil", [] => some (.semTermTrie .nil)
  | "stt.node", [v1, v2, v3] => do let x1 ← v1.asTermEntry?; let x2 ← v2.asSemTermTrie?; let x3 ← v3.asSemTermTrie?; some (.semTermTrie (M0SemTermTrie.node x1 x2 x3))
  -- Conv (5)
  | "cv.refl", [v1] => do let x1 ← v1.asExpr?; some (.conv (M0Conv.refl x1))
  | "cv.symm", [v1] => do let x1 ← v1.asConv?; some (.conv (M0Conv.symm x1))
  | "cv.trans", [v1, v2] => do let x1 ← v1.asConv?; let x2 ← v2.asConv?; some (.conv (M0Conv.trans x1 x2))
  | "cv.cong", [v1, v2] => do let x1 ← v1.asNat?; let x2 ← v2.asConvList?; some (.conv (M0Conv.cong x1 x2))
  | "cv.unfold", [v1, v2, v3] => do let x1 ← v1.asNat?; let x2 ← v2.asExprList?; let x3 ← v3.asNatList?; some (.conv (M0Conv.unfold x1 x2 x3))
  -- ConvList (2)
  | "cvs.nil", [] => some (.convList .nil)
  | "cvs.cons", [v1, v2] => do let x1 ← v1.asConv?; let x2 ← v2.asConvList?; some (.convList (M0ConvList.cons x1 x2))
  -- ProofW (3)
  | "pw.hyp", [v1] => do let x1 ← v1.asNat?; some (.proofW (M0ProofW.hyp x1))
  | "pw.thm", [v1, v2, v3] => do let x1 ← v1.asNat?; let x2 ← v2.asExprList?; let x3 ← v3.asProofWList?; some (.proofW (M0ProofW.thmK x1 x2 x3))
  | "pw.conv", [v1, v2] => do let x1 ← v1.asConv?; let x2 ← v2.asProofW?; some (.proofW (M0ProofW.conv x1 x2))
  -- ProofWList (2)
  | "pws.nil", [] => some (.proofWList .nil)
  | "pws.cons", [v1, v2] => do let x1 ← v1.asProofW?; let x2 ← v2.asProofWList?; some (.proofWList (M0ProofWList.cons x1 x2))
  -- SemArgInfo (1)
  | "sai", [v1, v2, v3, v4] => do let x1 ← v1.asExpr?; let x2 ← v2.asNat?; let x3 ← v3.asBool?; let x4 ← v4.asDepSet?; some (.semArgInfo (M0SemArgInfo.sai x1 x2 x3 x4))
  -- SemArgInfoList (2)
  | "sais.nil", [] => some (.semArgInfoList .nil)
  | "sais.cons", [v1, v2] => do let x1 ← v1.asSemArgInfo?; let x2 ← v2.asSemArgInfoList?; some (.semArgInfoList (M0SemArgInfoList.cons x1 x2))
  -- SemEntry (1)
  | "sae", [v1, v2, v3] => do let x1 ← v1.asSemBinder?; let x2 ← v2.asSemArgInfo?; let x3 ← v3.asNat?; some (.semEntry (M0SemEntry.sae x1 x2 x3))
  -- SemEntryList (2)
  | "saes.nil", [] => some (.semEntryList .nil)
  | "saes.cons", [v1, v2] => do let x1 ← v1.asSemEntry?; let x2 ← v2.asSemEntryList?; some (.semEntryList (M0SemEntryList.cons x1 x2))
  -- SemBImg (1)
  | "sbi", [v1, v2] => do let x1 ← v1.asNat?; let x2 ← v2.asNat?; some (.semBImg (M0SemBImg.sbi x1 x2))
  -- SemBImgList (2)
  | "sbis.nil", [] => some (.semBImgList .nil)
  | "sbis.cons", [v1, v2] => do let x1 ← v1.asSemBImg?; let x2 ← v2.asSemBImgList?; some (.semBImgList (M0SemBImgList.cons x1 x2))
  -- SemTyped (2)
  | "st.ok", [v1, v2, v3] => do let x1 ← v1.asNat?; let x2 ← v2.asBool?; let x3 ← v3.asDepSet?; some (.semTyped (M0SemTyped.ok x1 x2 x3))
  | "st.err", [v1] => do let x1 ← v1.asErrKind?; some (.semTyped (M0SemTyped.err x1))
  -- SemDepRes (2)
  | "sdr.ok", [v1] => do let x1 ← v1.asDepSet?; some (.semDepRes (M0SemDepRes.ok x1))
  | "sdr.err", [v1] => do let x1 ← v1.asErrKind?; some (.semDepRes (M0SemDepRes.err x1))
  -- SemExprRes (2)
  | "ser.ok", [v1] => do let x1 ← v1.asExpr?; some (.semExprRes (M0SemExprRes.ok x1))
  | "ser.err", [v1] => do let x1 ← v1.asErrKind?; some (.semExprRes (M0SemExprRes.err x1))
  -- SemExprsRes (2)
  | "sesr.ok", [v1] => do let x1 ← v1.asExprList?; some (.semExprsRes (M0SemExprsRes.ok x1))
  | "sesr.err", [v1] => do let x1 ← v1.asErrKind?; some (.semExprsRes (M0SemExprsRes.err x1))
  -- SemConvRes (2)
  | "scr.ok", [v1, v2, v3] => do let x1 ← v1.asExpr?; let x2 ← v2.asExpr?; let x3 ← v3.asNat?; some (.semConvRes (M0SemConvRes.ok x1 x2 x3))
  | "scr.err", [v1] => do let x1 ← v1.asErrKind?; some (.semConvRes (M0SemConvRes.err x1))
  -- SemCongRes (2)
  | "scgr.ok", [v1, v2] => do let x1 ← v1.asExprList?; let x2 ← v2.asExprList?; some (.semCongRes (M0SemCongRes.ok x1 x2))
  | "scgr.err", [v1] => do let x1 ← v1.asErrKind?; some (.semCongRes (M0SemCongRes.err x1))
  -- SemRowRes (2)
  | "srr.ok", [v1, v2] => do let x1 ← v1.asExpr?; let x2 ← v2.asDeps?; some (.semRowRes (M0SemRowRes.ok x1 x2))
  | "srr.err", [v1] => do let x1 ← v1.asErrKind?; some (.semRowRes (M0SemRowRes.err x1))
  -- SemInfosRes (2)
  | "sir.ok", [v1] => do let x1 ← v1.asSemArgInfoList?; some (.semInfosRes (M0SemInfosRes.ok x1))
  | "sir.err", [v1] => do let x1 ← v1.asErrKind?; some (.semInfosRes (M0SemInfosRes.err x1))
  -- SemArgsDepRes (2)
  | "sadr.ok", [v1, v2] => do let x1 ← v1.asDepSet?; let x2 ← v2.asExprList?; some (.semArgsDepRes (M0SemArgsDepRes.ok x1 x2))
  | "sadr.err", [v1] => do let x1 ← v1.asErrKind?; some (.semArgsDepRes (M0SemArgsDepRes.err x1))
  -- SemBImgsRes (2)
  | "sbir.ok", [v1, v2] => do let x1 ← v1.asSemBImgList?; let x2 ← v2.asDepSet?; some (.semBImgsRes (M0SemBImgsRes.ok x1 x2))
  | "sbir.err", [v1] => do let x1 ← v1.asErrKind?; some (.semBImgsRes (M0SemBImgsRes.err x1))
  -- SemPwsRes (2)
  | "spwr.ok", [v1, v2] => do let x1 ← v1.asExprList?; let x2 ← v2.asDeps?; some (.semPwsRes (M0SemPwsRes.ok x1 x2))
  | "spwr.err", [v1] => do let x1 ← v1.asErrKind?; some (.semPwsRes (M0SemPwsRes.err x1))
  | _, _ => none

#print axioms mm0Table_isSome
#print axioms mm0Rows_length
#print axioms mm0_allWellFormed

end Mettapedia.Languages.MM0.RuleModuleSourceTypes
