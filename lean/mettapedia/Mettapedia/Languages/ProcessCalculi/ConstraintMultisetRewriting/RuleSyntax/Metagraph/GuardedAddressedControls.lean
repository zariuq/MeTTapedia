module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GuardedAddressedEdits
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GuardedAddressedEdits
import all Init.Data.List.Sort.Basic
import all Init.Data.List.Sort.Impl
import all Mathlib.Data.Multiset.Defs
/-! # Positive and negative controls for overlapping addressed edits with live permissions, tells, and guards
Separates all eight interactions:
1. Overlapping outer/inner edits with compatible tells and a surviving guard close up to
   `ConfigEquiv` even though their ordered equation logs differ;
2. A live write permission can break a globally confluent critical-pair system;
3. A live write permission can rescue an unguarded fork into unique confluence;
4. Conflicting tells block closing an overlapping peak whose pure data rules are confluent;
5. Data-only confluence (`diagnoseData = .unique`) can fail knowledge confluence (`diagnose = .disagree`);
6. A sibling-sensitive exposed-part guard breaks an overlapping peak when the sibling moves first;
7. State-dependent live permission revocation on one root stalls a sibling root's edit;
8. Non-decreasing rules return `.unranked` honestly rather than claiming a conflict. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GuardedAddressedControls
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open KolmogorovComplexity (BinString)
open Mettapedia.Logic.LP
open RulePositions Publication AddressedCriticalPairs AddressedConfluenceCheck StableCountGuards
open GuardedAddressedEdits
local instance : DecidableEq Tree := RuleDomains.Interchange.Ground.structuralEq

/-! ## Compact test signature and tree vocabulary -/

abbrev Sig : LPSignature.{0, 0, 0, 0} where
  constants := Nat
  vars := Nat
  relationSymbols := PEmpty
  relationArity := PEmpty.elim
  functionSymbols := Nat
  functionArity := fun _ => 2

def sym (n : Nat) : BinString := List.replicate n true
def atom (n : Nat) : Tree := .leaf (sym n)
def unary (tag : Nat) (x : Tree) : Tree := .node (sym tag) [x]
def binary (tag : Nat) (x y : Tree) : Tree := .node (sym tag) [x, y]

def tA : Tree := atom 1
def tB : Tree := atom 2
def tC : Tree := atom 3
def tD : Tree := atom 4
def tAlarm : Tree := atom 5
def tUnlocked : Tree := atom 6
def tLocked : Tree := atom 7

def tagF : Nat := 10
def tagG : Nat := 11
def tagPair : Nat := 12

def muAll : Map := fun _ _ => true
def permAll : LivePerm := fun _ _ => true

def weights : Weights where
  atom b :=
    if b = sym 1 then 4        -- a: 4
    else if b = sym 2 then 2   -- b: 2
    else if b = sym 3 then 1   -- c: 1
    else if b = sym 4 then 0   -- d: 0
    else if b = sym 6 then 2   -- unlocked: 2
    else if b = sym 7 then 1   -- locked: 1
    else 1
  link b :=
    if b = sym 10 then 3       -- f: 3
    else if b = sym 11 then 1  -- g: 1
    else 1

def mkRule (l r : Tree) (g : Guard Tree := .yes) (t : EquationStore (Term Sig) := []) : TellRule Sig :=
  ⟨l, r, g, t⟩

def eqVC (v c : Nat) : Equation (Term Sig) := (.var v, .const c)

/-! ## Control 1 (Positive): overlapping outer + inner edits with compatible tells and surviving guard -/

def overlapGuard : Guard Tree := .exactly tAlarm 0
def overlapRules : List (TellRule Sig) :=
  [ mkRule (unary tagF tA) (unary tagG tA) overlapGuard [eqVC 0 100],
    mkRule (unary tagF tB) (unary tagG tB) overlapGuard [eqVC 0 100],
    mkRule tA tB overlapGuard [eqVC 1 200] ]

def overlapStart : Config Sig := ⟨[unary tagF tA], []⟩

theorem overlapping_outer_inner_with_tells_and_guard_closes :
    ∃ target : Config Sig,
      diagnose weights muAll permAll overlapRules overlapStart = .unique target ∧
      target.roots = [unary tagG tB] ∧
      JoinsUpTo muAll permAll overlapRules ConfigEquiv overlapStart ∧
      -- Both ordered equation logs are reached as normal forms, unequal as lists yet `ConfigEquiv`!
      ⟨[unary tagG tB], [eqVC 0 100, eqVC 1 200]⟩ ∈ finals weights muAll permAll overlapRules overlapStart ∧
      ⟨[unary tagG tB], [eqVC 1 200, eqVC 0 100]⟩ ∈ finals weights muAll permAll overlapRules overlapStart ∧
      ([eqVC 0 100, eqVC 1 200] : EquationStore (Term Sig)) ≠ [eqVC 1 200, eqVC 0 100] := by
  have hDiag : diagnose weights muAll permAll overlapRules overlapStart =
      .unique ⟨[unary tagG tB], [eqVC 0 100, eqVC 1 200]⟩ := by decide_cbv
  have hUniq := diagnose_unique hDiag
  refine ⟨_, hDiag, rfl, hUniq.2.2.2.2, by decide_cbv, by decide_cbv, by decide_cbv⟩

/-! ## Control 2 (Negative): live write permission breaks globally confluent critical pairs -/

def triRules : List (TellRule Sig) :=
  [ mkRule tA tB, mkRule tA tC, mkRule tB tC ]

/-- Live permission forbidding rewriting `b → c` at root 0 while allowing `a → b` and `a → c`. -/
def permDenyBtoC : LivePerm := fun xs w =>
  match xs[0]?, w with
  | some t, .put (0, []) rhs => !(decide (t = tB ∧ rhs = tC))
  | _, _ => true

theorem live_permission_breaks_critical_pair_confluence :
    -- Unrestricted writes: globally confluent AND unique normal `[c]`.
    AddressedConfluenceCheck.diagnose muAll weights (rawRules triRules) = .confluent ∧
    JoinsUpTo muAll permAll triRules ConfigEquiv ⟨[tA], []⟩ ∧
    -- Restricted live permission: nonjoinable normal states `[b]` and `[c]`.
    ¬ JoinsUpTo muAll permDenyBtoC triRules ConfigEquiv ⟨[tA], []⟩ ∧
    ¬ JoinsUpTo muAll permDenyBtoC triRules (fun a b => a.roots = b.roots) ⟨[tA], []⟩ := by
  have hGlobal : AddressedConfluenceCheck.diagnose muAll weights (rawRules triRules) = .confluent := by
    decide_cbv
  have hAll : diagnose weights muAll permAll triRules ⟨[tA], []⟩ = .unique ⟨[tC], []⟩ := by decide_cbv
  have hDenied : diagnose weights muAll permDenyBtoC triRules ⟨[tA], []⟩ =
      .disagree ⟨[tB], []⟩ ⟨[tC], []⟩ := by decide_cbv
  have hDeniedData : diagnoseData weights muAll permDenyBtoC triRules ⟨[tA], []⟩ =
      .disagree ⟨[tB], []⟩ ⟨[tC], []⟩ := by decide_cbv
  exact ⟨hGlobal, (diagnose_unique hAll).2.2.2.2,
    (diagnose_disagree hDenied).2.2.2.2.2.2, (diagnoseData_disagree hDeniedData).2.2.2.2.2.2⟩

/-! ## Control 3 (Positive): live write permission rescues an unguarded fork -/

def forkRules : List (TellRule Sig) := [ mkRule tA tB, mkRule tA tC ]

def permForbidC : LivePerm := fun _ w =>
  match w with
  | .put (0, []) rhs => !(decide (rhs = tC))
  | _ => true

theorem live_permission_rescues_unguarded_conflict :
    ¬ JoinsUpTo muAll permAll forkRules ConfigEquiv ⟨[tA], []⟩ ∧
    JoinsUpTo muAll permForbidC forkRules ConfigEquiv ⟨[tA], []⟩ := by
  have hAll : diagnose weights muAll permAll forkRules ⟨[tA], []⟩ =
      .disagree ⟨[tB], []⟩ ⟨[tC], []⟩ := by decide_cbv
  have hRescued : diagnose weights muAll permForbidC forkRules ⟨[tA], []⟩ =
      .unique ⟨[tB], []⟩ := by decide_cbv
  exact ⟨(diagnose_disagree hAll).2.2.2.2.2.2, (diagnose_unique hRescued).2.2.2.2⟩

/-! ## Control 4 (Negative): conflicting tells block overlapping closure even though pure data joins -/

def clashTellRules : List (TellRule Sig) :=
  [ mkRule (unary tagF tA) (unary tagG tA) .yes [eqVC 0 100],
    mkRule (unary tagF tB) (unary tagG tB) .yes [eqVC 0 100],
    mkRule tA tB .yes [eqVC 0 200] ]

theorem conflicting_tells_block_overlapping_closure :
    -- Pure data rules are globally confluent (unique normal `g(b)`).
    AddressedConfluenceCheck.diagnose muAll weights (rawRules clashTellRules) = .confluent ∧
    -- With conflicting tells (`x = 100` vs `x = 200`), neither branch can close the overlap!
    ¬ JoinsUpTo muAll permAll clashTellRules (fun a b => a.roots = b.roots) ⟨[unary tagF tA], []⟩ ∧
    ¬ JoinsUpTo muAll permAll clashTellRules ConfigEquiv ⟨[unary tagF tA], []⟩ := by
  have hRaw : AddressedConfluenceCheck.diagnose muAll weights (rawRules clashTellRules) = .confluent := by
    decide_cbv
  have hData : diagnoseData weights muAll permAll clashTellRules ⟨[unary tagF tA], []⟩ =
      .disagree ⟨[unary tagG tA], [eqVC 0 100]⟩ ⟨[unary tagF tB], [eqVC 0 200]⟩ := by decide_cbv
  have hFull : diagnose weights muAll permAll clashTellRules ⟨[unary tagF tA], []⟩ =
      .disagree ⟨[unary tagG tA], [eqVC 0 100]⟩ ⟨[unary tagF tB], [eqVC 0 200]⟩ := by decide_cbv
  exact ⟨hRaw, (diagnoseData_disagree hData).2.2.2.2.2.2, (diagnose_disagree hFull).2.2.2.2.2.2⟩

/-! ## Control 5 (Negative): data joins while constraint knowledge diverges -/

def divTellRules : List (TellRule Sig) :=
  [ mkRule tA tB .yes [eqVC 0 100],
    mkRule tA tB .yes [eqVC 0 200] ]

theorem data_joins_but_knowledge_diverges :
    JoinsUpTo muAll permAll divTellRules (fun a b => a.roots = b.roots) ⟨[tA], []⟩ ∧
    ¬ JoinsUpTo muAll permAll divTellRules ConfigEquiv ⟨[tA], []⟩ := by
  have hData : diagnoseData weights muAll permAll divTellRules ⟨[tA], []⟩ =
      .unique ⟨[tB], [eqVC 0 100]⟩ := by decide_cbv
  have hFull : diagnose weights muAll permAll divTellRules ⟨[tA], []⟩ =
      .disagree ⟨[tB], [eqVC 0 100]⟩ ⟨[tB], [eqVC 0 200]⟩ := by decide_cbv
  exact ⟨(diagnoseData_unique hData).2.2.2, (diagnose_disagree hFull).2.2.2.2.2.2⟩

/-! ## Control 6 (Negative): sibling-sensitive guard breaks overlapping peak -/

def siblingRules : List (TellRule Sig) :=
  [ mkRule tA tB (.exactly tD 0),
    mkRule tC tD ]

theorem sibling_guard_breaks_overlapping_peak :
    ¬ JoinsUpTo muAll permAll siblingRules (fun a b => a.roots = b.roots) ⟨[binary tagPair tA tC], []⟩ ∧
    ¬ JoinsUpTo muAll permAll siblingRules ConfigEquiv ⟨[binary tagPair tA tC], []⟩ := by
  have hData : diagnoseData weights muAll permAll siblingRules ⟨[binary tagPair tA tC], []⟩ =
      .disagree ⟨[binary tagPair tB tD], []⟩ ⟨[binary tagPair tA tD], []⟩ := by decide_cbv
  have hFull : diagnose weights muAll permAll siblingRules ⟨[binary tagPair tA tC], []⟩ =
      .disagree ⟨[binary tagPair tB tD], []⟩ ⟨[binary tagPair tA tD], []⟩ := by decide_cbv
  exact ⟨(diagnoseData_disagree hData).2.2.2.2.2.2, (diagnose_disagree hFull).2.2.2.2.2.2⟩

/-! ## Control 7 (Negative): dynamic state-dependent permission revocation stalls sibling edit -/

def lockRules : List (TellRule Sig) :=
  [ mkRule tUnlocked tLocked,
    mkRule tA tB ]

/-- Root 1 is writable only while root 0 still holds `tUnlocked`. -/
def permLock : LivePerm := fun xs w =>
  match w with
  | .put (1, _) _ => decide (xs[0]? = some tUnlocked)
  | _ => true

theorem dynamic_permission_revocation_breaks_order_independence :
    -- With static `permAll`, the two roots are independent and join at `[locked, b]`.
    JoinsUpTo muAll permAll lockRules ConfigEquiv ⟨[tUnlocked, tA], []⟩ ∧
    -- With live lock permission `permLock`, taking the lock first stalls root 1 at `[locked, a]`.
    ¬ JoinsUpTo muAll permLock lockRules (fun a b => a.roots = b.roots) ⟨[tUnlocked, tA], []⟩ ∧
    ¬ JoinsUpTo muAll permLock lockRules ConfigEquiv ⟨[tUnlocked, tA], []⟩ := by
  have hStatic : diagnose weights muAll permAll lockRules ⟨[tUnlocked, tA], []⟩ =
      .unique ⟨[tLocked, tB], []⟩ := by decide_cbv
  have hDynData : diagnoseData weights muAll permLock lockRules ⟨[tUnlocked, tA], []⟩ =
      .disagree ⟨[tLocked, tA], []⟩ ⟨[tLocked, tB], []⟩ := by decide_cbv
  have hDynFull : diagnose weights muAll permLock lockRules ⟨[tUnlocked, tA], []⟩ =
      .disagree ⟨[tLocked, tA], []⟩ ⟨[tLocked, tB], []⟩ := by decide_cbv
  exact ⟨(diagnose_unique hStatic).2.2.2.2,
    (diagnoseData_disagree hDynData).2.2.2.2.2.2, (diagnose_disagree hDynFull).2.2.2.2.2.2⟩

/-! ## Control 8 (Negative): non-decreasing rule declines honestly as `.unranked` -/

theorem unranked_declines_honestly :
    diagnose weights muAll permAll [mkRule tA tA] ⟨[tA], []⟩ = .unranked ∧
    diagnoseData weights muAll permAll [mkRule tA tA] ⟨[tA], []⟩ = .unranked := by
  exact ⟨by decide_cbv, by decide_cbv⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GuardedAddressedControls
