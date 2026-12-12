module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.FreshExchangeAdmission
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RestrictionLedgerExchange

/-! # Positive and negative controls for fresh-name interchange and restriction transport
Exercises every module in the fresh-name interchange tranche:
* First-order guarded exchange under swapped fresh allocators (`FreshExchangeAdmission`,
  `FiniteOpeningObservation`, `GuardedNameExchange`);
* Refusal of compound openings, aliased/captured openings, caller-protected moves,
  and syntactically distinct guards that unify under joint solutions;
* Restriction-ledger fresh-name interchange under a deterministic counter allocator,
  including concrete state separation and transport of subsequent `split` + `communicate`
  continuations (`RestrictionLedgerExchange`);
* Residue invariance with reflexive historical equations vs. garbage names, and
  negative controls showing both public-name fixing and capture-freedom are necessary. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.FreshExchangeControls
open Mettapedia.Logic.LP
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.OneFrame (Terms frames ext)
open Mettapedia.Languages.ProcessCalculi.PiCalculus
open Mettapedia.GSLT.Compilation.Hosting
open Mettapedia.GSLT.Compilation.Hosting.Restriction
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.GSLT.Compilation.Hosting.Ledger (Occ Fir rule stateOf enumerates_stateOf)
open FiniteOpeningObservation (FO)
open RestrictionNameAction (act)
open RestrictionLedgerAction (moved)
open RestrictionLedgerExchange (issuance moveFiring CaptureFree CaptureFreeRun)
abbrev RWorld := RestrictionLedgerAction.World

/-! ## First-order test signature and terms -/

abbrev sig : LPSignature.{0, 0, 0, 0} where
  constants := Nat
  vars := Nat
  relationSymbols := PEmpty
  relationArity := PEmpty.elim
  functionSymbols := Nat
  functionArity := fun _ => 2

instance : Nontrivial (Term sig) :=
  ⟨⟨.const 0, .const 1, fun h => by cases h⟩⟩

def mkPair (tag : Nat) (a b : Term sig) : Term sig :=
  .app tag (fun i => if i.1 = 0 then a else b)

private theorem apply_mkPair (sub : Subst sig) (tag : Nat) (a b : Term sig) :
    sub.applyTerm (mkPair tag a b) = mkPair tag (sub.applyTerm a) (sub.applyTerm b) := by
  simp only [mkPair, Subst.applyTerm, Term.app.injEq, true_and, heq_eq_eq]
  funext i; fin_cases i <;> rfl

def mkSub (a b : Term sig) : Subst sig
  | 0 => a
  | 1 => b
  | n => .var n

/-! ## Positive control 1: guarded first-order exchange under swapped allocators -/

def ruleU : Rule (Terms (Term sig)) where
  locals := PUnit.unit
  body := ⟨[mkPair 0 (.var 0) (.const 0)], [], [],
    [.predicate .none (mkPair 9 (.var 0) (.const 0))],
    [mkPair 1 (.var 0) (.var 1)]⟩
  collect := []

def ruleV : Rule (Terms (Term sig)) where
  locals := PUnit.unit
  body := ⟨[mkPair 3 (.var 0) (.const 0)], [], [],
    [.predicate .none (mkPair 8 (.var 0) (.const 0))],
    [mkPair 5 (.var 0) (.var 1)]⟩
  collect := []

def progUV : Program (Terms (Term sig)) := {ruleU, ruleV}

def labelUV : Nat → Term sig
  | 0 => mkPair 0 (.var 10) (.const 0)
  | 1 => mkPair 3 (.var 11) (.const 0)
  | _ => .const 99

def stateUV : FiniteOpeningObservation.World sig Nat where
  frame := PUnit.unit
  knowledge := []
  present := {0, 1}
  label := labelUV

def evU : FiniteOpeningObservation.Event sig Nat progUV where
  rule := ruleU
  occurrence := ⟨none, rfl⟩
  opening := mkSub (.var 20) (.var 21)
  selection := ⟨[0], [], [2]⟩
  seen := []

def evV : FiniteOpeningObservation.Event sig Nat progUV where
  rule := ruleV
  occurrence := ⟨some PUnit.unit, rfl⟩
  opening := mkSub (.var 22) (.var 23)
  selection := ⟨[1], [], [3]⟩
  seen := []

/-- Deterministic allocator in the opposite order (`v' ; u'`) swaps the fresh slots. -/
def altTheta : Subst sig := mkSub (.var 22) (.var 23)
def altEta : Subst sig := mkSub (.var 20) (.var 21)
def callerUV : Finset Nat := {10, 11}

theorem guarded_fresh_exchange_checked :
    FreshExchangeAdmission.check stateUV evU evV = true ∧
      (FiniteOpeningObservation.compare stateUV callerUV evU evV altTheta altEta).isSome = true := by
  decide_cbv

theorem guarded_fresh_exchange_swaps_allocators :
    ∃ moves : NameAlignment.Word Nat,
      FiniteOpeningObservation.compare stateUV callerUV evU evV altTheta altEta = some moves ∧
      NameAlignment.perm moves 21 = 23 ∧
      NameAlignment.perm moves 23 = 21 ∧
      NameAlignment.perm moves 10 = 10 ∧
      let π := Scope.permutation (sig := sig) (NameAlignment.perm moves)
      let u' := FiniteOpeningObservation.opening evU altTheta
      let v' := FiniteOpeningObservation.opening evV altEta
      NominalFiringRuns.EnabledRun stateUV [evU.firing, evV.firing] ∧
      NominalFiringRuns.EnabledRun stateUV [v'.firing, u'.firing] ∧
      NominalFiringRuns.Relative π
        (GuardedNameExchange.after_ (GuardedNameExchange.after_ stateUV evU) evV)
        (GuardedNameExchange.after_ (GuardedNameExchange.after_ stateUV v') u') := by
  have hCheck : FreshExchangeAdmission.check stateUV evU evV = true := guarded_fresh_exchange_checked.1
  have hIndep : GuardedNameExchange.Independent stateUV evU evV :=
    (FreshExchangeAdmission.check_exact stateUV evU evV).mp hCheck
  obtain ⟨moves, hCmp⟩ := Option.isSome_iff_exists.mp guarded_fresh_exchange_checked.2
  have hEx := GuardedNameExchange.exchange stateUV callerUV evU evV altTheta altEta hIndep hCmp
  obtain ⟨huImg, hvImg, hFix⟩ :=
    FiniteOpeningObservation.observes stateUV callerUV evU evV altTheta altEta hCmp
  have h21 : NameAlignment.perm moves 21 = 23 := by
    have hLast := congrArg (fun l => l.getLast?) huImg
    simp only [FiniteOpeningObservation.image, FiniteOpeningObservation.renamed,
      FiniteOpeningObservation.opening, evU, ruleU, Rule.terms, checkTerms, altTheta, mkPair,
      List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.append_nil,
      List.map_cons, List.map_nil, List.getLast?_cons_cons, List.getLast?_singleton,
      Option.some.injEq, Subst.applyTerm, Term.app.injEq, heq_eq_eq] at hLast
    have hArg1 := congrFun hLast.2 ⟨1, by decide⟩
    simpa [mkSub, Scope.permSubst, Subst.applyTerm] using hArg1
  have h23 : NameAlignment.perm moves 23 = 21 := by
    have hLast := congrArg (fun l => l.getLast?) hvImg
    simp only [FiniteOpeningObservation.image, FiniteOpeningObservation.renamed,
      FiniteOpeningObservation.opening, evV, ruleV, Rule.terms, checkTerms, altEta, mkPair,
      List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.append_nil,
      List.map_cons, List.map_nil, List.getLast?_cons_cons, List.getLast?_singleton,
      Option.some.injEq, Subst.applyTerm, Term.app.injEq, heq_eq_eq] at hLast
    have hArg1 := congrFun hLast.2 ⟨1, by decide⟩
    simpa [mkSub, Scope.permSubst, Subst.applyTerm] using hArg1
  have h10 : NameAlignment.perm moves 10 = 10 :=
    hFix 10 (Finset.mem_union_right _ (by simp [callerUV]))
  exact ⟨moves, hCmp, h21, h23, h10, hEx.1, hEx.2.1, hEx.2.2.1⟩

/-! ## Negative controls 1–4: first-order freshness, protection, and joint-solution guards -/

/-- Negative control 1: a compound opening aligns structurally as a term variant,
yet is NOT a fresh opening (`accepts = false` and `¬ Fresh`). -/
def compoundFiring : FreshOpeningAdmission.Event sig Nat progUV :=
  (FiniteOpeningObservation.opening evU (mkSub (mkPair 7 (.var 30) (.const 0)) (.var 31))).firing

theorem compound_opening_not_fresh :
    (ProtectedTermVariants.align callerUV [mkPair 7 (.var 30) (.const 0)] [mkPair 7 (.var 31) (.const 0)]).isSome = true ∧
    FreshExchangeAdmission.fresh stateUV compoundFiring = false ∧
    ¬ compoundFiring.Fresh (frames (FO sig)) stateUV := by
  have hNot : ¬ compoundFiring.Fresh (frames (FO sig)) stateUV := by
    intro hFresh
    obtain ⟨combined, _, hRule⟩ := (FreshOpeningAdmission.coordinates stateUV compoundFiring).mp hFresh
      (Subst.id sig) (Subst.id sig)
    have h0In : (0 : Nat) ∈ FreshOpeningAdmission.locals compoundFiring := by decide_cbv
    have hEq := hRule 0 h0In
    change combined.applyTerm (mkPair 7 (.var 30) (.const 0)) = .var 0 at hEq
    simp [mkPair] at hEq
  refine ⟨by decide_cbv, Bool.eq_false_iff.mpr fun h => hNot ((FreshExchangeAdmission.fresh_exact stateUV compoundFiring).mp h), hNot⟩

/-- Negative control 2: reusing a state unknown (`10`) or aliasing two used locals
(`0, 1 ↦ 30, 30`) is refused by `fresh` and semantically not `Fresh`. -/
def capturedFiring : FreshOpeningAdmission.Event sig Nat progUV :=
  (FiniteOpeningObservation.opening evU (mkSub (.var 10) (.var 31))).firing

def aliasedFiring : FreshOpeningAdmission.Event sig Nat progUV :=
  (FiniteOpeningObservation.opening evU (mkSub (.var 30) (.var 30))).firing

theorem captured_and_aliased_openings_refused :
    FreshExchangeAdmission.fresh stateUV capturedFiring = false ∧
    ¬ capturedFiring.Fresh (frames (FO sig)) stateUV ∧
    FreshExchangeAdmission.fresh stateUV aliasedFiring = false ∧
    ¬ aliasedFiring.Fresh (frames (FO sig)) stateUV := by
  have hNotCap : ¬ capturedFiring.Fresh (frames (FO sig)) stateUV := by
    intro hFresh
    obtain ⟨combined, hState, hRule⟩ :=
      (FreshOpeningAdmission.coordinates stateUV capturedFiring).mp hFresh
        (fun _ => .const 0) (fun _ => .const 1)
    have h10In : (10 : Nat) ∈ Scope.stateUnknowns stateUV := by decide_cbv
    have h0In : (0 : Nat) ∈ FreshOpeningAdmission.locals capturedFiring := by decide_cbv
    have hL := hState 10 h10In
    have hR := hRule 0 h0In
    change combined 10 = .const 1 at hR
    rw [hL] at hR; cases hR
  have hNotAlias : ¬ aliasedFiring.Fresh (frames (FO sig)) stateUV := by
    intro hFresh
    obtain ⟨combined, _, hRule⟩ :=
      (FreshOpeningAdmission.coordinates stateUV aliasedFiring).mp hFresh
        (Subst.id sig) (fun v => if v = 0 then .const 0 else .const 1)
    have h0In : (0 : Nat) ∈ FreshOpeningAdmission.locals aliasedFiring := by decide_cbv
    have h1In : (1 : Nat) ∈ FreshOpeningAdmission.locals aliasedFiring := by decide_cbv
    have h0 := hRule 0 h0In
    have h1 := hRule 1 h1In
    change combined 30 = .const 0 at h0
    change combined 30 = .const 1 at h1
    rw [h0] at h1; cases h1
  exact ⟨Bool.eq_false_iff.mpr fun h => hNotCap ((FreshExchangeAdmission.fresh_exact stateUV capturedFiring).mp h),
    hNotCap,
    Bool.eq_false_iff.mpr fun h => hNotAlias ((FreshExchangeAdmission.fresh_exact stateUV aliasedFiring).mp h),
    hNotAlias⟩

/-- Negative control 3: moving a caller-protected variable in `F` is refused
by `NameAlignment.align` and has no witness permutation fixing `F`. -/
theorem caller_protected_alignment_refused :
    NameAlignment.align ({10} : Finset Nat) [10, 20] [20, 10] = none ∧
    ¬ ∃ e : Equiv.Perm Nat, [10, 20].map e = [20, 10] ∧ NameAlignment.Fixes e ({10} : Finset Nat) := by
  have hNone : NameAlignment.align ({10} : Finset Nat) [10, 20] [20, 10] = none := by decide_cbv
  refine ⟨hNone, fun h => ?_⟩
  have hSome := (NameAlignment.exact_alignment ({10} : Finset Nat) [10, 20] [20, 10]).mpr h
  rw [hNone] at hSome; cases hSome

/-- Negative control 4: two firings whose written terms are syntactically unequal
(`pair 7 (const 0) (var 21)` vs `pair 7 (var 22) (const 1)`), yet unify under a
joint solution (`var 22 = const 0, var 21 = const 1`), fail `apart` and are not
`Independent`. -/
def ruleClashU : Rule (Terms (Term sig)) where
  locals := PUnit.unit
  body := ⟨[mkPair 0 (.var 0) (.const 0)], [], [], [],
    [mkPair 7 (.const 0) (.var 1)]⟩
  collect := []

def ruleClashV : Rule (Terms (Term sig)) where
  locals := PUnit.unit
  body := ⟨[mkPair 3 (.var 0) (.const 0)], [], [],
    [.predicate .none (mkPair 7 (.var 1) (.const 1))],
    [mkPair 5 (.var 0) (.const 0)]⟩
  collect := []

def progClash : Program (Terms (Term sig)) := {ruleClashU, ruleClashV}

def evClashU : FiniteOpeningObservation.Event sig Nat progClash where
  rule := ruleClashU
  occurrence := ⟨none, rfl⟩
  opening := mkSub (.var 20) (.var 21)
  selection := ⟨[0], [], [2]⟩
  seen := []

def evClashV : FiniteOpeningObservation.Event sig Nat progClash where
  rule := ruleClashV
  occurrence := ⟨some PUnit.unit, rfl⟩
  opening := mkSub (.var 22) (.var 23)
  selection := ⟨[1], [], [3]⟩
  seen := []

theorem joint_solution_guard_interference_refused :
    mkPair 7 (.const 0) (.var 21) ≠ mkPair 7 (.var 23) (.const 1) ∧
    FreshExchangeAdmission.apart stateUV evClashU evClashV = false ∧
    FreshExchangeAdmission.check stateUV evClashU evClashV = false ∧
    ¬ GuardedNameExchange.Independent stateUV evClashU evClashV := by
  have hSynNe : mkPair 7 (.const 0) (.var 21) ≠ mkPair 7 (.var 23) (.const 1) := by
    intro h
    have hArgs := (Term.app.inj h).2
    have h0 := congrFun (eq_of_heq hArgs) ⟨0, by decide⟩
    simp at h0
  have hNotApart : ¬ RegionalReplay.Apart (FO sig) stateUV evClashU.firing evClashV := by
    intro hApart
    let θ : Subst sig := fun v =>
      if v = 20 then .var 10
      else if v = 22 then .var 11
      else if v = 21 then .const 1
      else if v = 23 then .const 0
      else .var v
    have hEnv : (frames (FO sig)).Models (a := PUnit.unit) (b := PUnit.unit) θ
        (evClashU.firing.information (frames (FO sig)) stateUV ++ evClashV.own (frames (FO sig)) stateUV) := by
      intro pair hp
      have hp' : pair = (mkPair 0 (.var 20) (.const 0), mkPair 0 (.var 10) (.const 0)) ∨
          pair = (mkPair 3 (.var 22) (.const 0), mkPair 3 (.var 11) (.const 0)) := by
        simpa [Firing.information, Member.own, Firing.matching, Firing.opened, Firing.row,
          RuleInstance.map, Interface.Frames.ofSubstitution, Interface.Frames.applyStore,
          Extensions.identity, evClashU, evClashV, ruleClashU, ruleClashV, stateUV, labelUV, mkSub,
          frames, OneFrame.frames, OneFrame.ext, FirstOrder.action, apply_mkPair,
          Subst.applyTerm, Subst.applyTerm_id] using hp
      rcases hp' with rfl | rfl
      · change θ.applyTerm (mkPair 0 (.var 20) (.const 0)) = θ.applyTerm (mkPair 0 (.var 10) (.const 0))
        rw [apply_mkPair, apply_mkPair]; rfl
      · change θ.applyTerm (mkPair 3 (.var 22) (.const 0)) = θ.applyTerm (mkPair 3 (.var 11) (.const 0))
        rw [apply_mkPair, apply_mkPair]; rfl
    have hGuardIn : mkPair 7 (.var 23) (.const 1) ∈ evClashV.firing.queryPatterns (frames (FO sig)) := by
      simp [Firing.queryPatterns, Firing.opened, RuleInstance.map, Check.map, checkRegion,
        evClashV, ruleClashV, mkSub, frames, OneFrame.frames, Interface.Frames.ofSubstitution,
        FirstOrder.action, apply_mkPair, Subst.applyTerm]
    have hNe := hApart.produced PUnit.unit θ hEnv (mkPair 7 (.var 23) (.const 1)) hGuardIn 2 (by simp [evClashU])
    apply hNe
    have hLab : (GuardedNameExchange.after_ stateUV evClashU).label 2 = mkPair 7 (.const 0) (.var 21) := by
      simp [GuardedNameExchange.after_, Firing.result, Firing.opened, RuleInstance.map, relabel,
        evClashU, ruleClashU, mkSub, frames, OneFrame.frames,
        Interface.Frames.ofSubstitution, FirstOrder.action, apply_mkPair, Subst.applyTerm]
    rw [hLab]
    change θ.applyTerm (mkPair 7 (.var 23) (.const 1)) = θ.applyTerm (mkPair 7 (.const 0) (.var 21))
    rw [apply_mkPair, apply_mkPair]; rfl
  have hApartFalse : FreshExchangeAdmission.apart stateUV evClashU evClashV = false :=
    Bool.eq_false_iff.mpr fun h => hNotApart ((FreshExchangeAdmission.apart_exact stateUV evClashU evClashV).mp h)
  have hNotIndep : ¬ GuardedNameExchange.Independent stateUV evClashU evClashV :=
    fun hIndep => hNotApart hIndep.uv
  have hCheckFalse : FreshExchangeAdmission.check stateUV evClashU evClashV = false :=
    Bool.eq_false_iff.mpr fun h => hNotIndep ((FreshExchangeAdmission.check_exact stateUV evClashU evClashV).mp h)
  exact ⟨hSynNe, hApartFalse, hCheckFalse, hNotIndep⟩

/-! ## Positive control 2: restriction-ledger interchange under deterministic allocator -/

def pubA : Finset Name := {"a"}

def procBody1 : Process := .par (.input "x" "z" .nil) (.output "x" "a")
def procBody2 : Process := .output "y" "a"
def occNu1 : Occ Process := (.nu "x" procBody1, 0)
def occNu2 : Occ Process := (.nu "y" procBody2, 1)

def startWorld : RWorld := stateOf [] [occNu1, occNu2]

theorem startWorld_sound : Sound pubA startWorld := by
  refine sound_stateOf ?_ ?_ ?_
  · intro o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl <;> rfl
  · intro o ho n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · left
      simp only [occNu1, procBody1, Process.freeNames, Finset.mem_sdiff, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton] at hn
      rcases hn with ⟨(rfl | ⟨h, _⟩) | (rfl | rfl), hne⟩
      · exact absurd rfl hne
      · cases h
      · exact absurd rfl hne
      · simp [pubA]
    · left
      simp only [occNu2, procBody2, Process.freeNames, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton] at hn
      rcases hn with ⟨rfl | rfl, hne⟩
      · exact absurd rfl hne
      · simp [pubA]
  · intro n hn; cases hn

/-- Two independent restrictions opened under a deterministic fresh allocator
(`"f0"`, `"f1"` in order `1;2` vs `"f0"`, `"f1"` in order `2;1`, so `n₁ = "f0", n₂ = "f1"`
vs `n₂' = "f0", n₁' = "f1"`). The concrete resulting worlds have distinct occurrence sets,
yet `issue_exchange` builds the swap `"f0" ↔ "f1"` fixing `"a"` and `startWorld`, proves
`storeTransport.Iso`, `Related` and `HoldsResidue` invariance, and transports a subsequent
`split` + `communicate` continuation from channel `"f0"` to channel `"f1"`. -/
theorem deterministic_allocator_restriction_exchange :
    ∃ (moves : NameAlignment.Word Name)
      (a₁ : (store pubA).Admits (s := startWorld) (issuance occNu1 "x" procBody1 "f0" 2))
      (a₂ : (store pubA).Admits (s := (store pubA).result (s := startWorld) _ a₁)
        (issuance occNu2 "y" procBody2 "f1" 3))
      (b₂ : (store pubA).Admits (s := startWorld) (issuance occNu2 "y" procBody2 "f0" 3))
      (b₁ : (store pubA).Admits (s := (store pubA).result (s := startWorld) _ b₂)
        (issuance occNu1 "x" procBody1 "f1" 2)),
      let e := NameAlignment.perm moves
      let t₁ := (store pubA).result (s := (store pubA).result (s := startWorld) _ a₁) _ a₂
      let t₂ := (store pubA).result (s := (store pubA).result (s := startWorld) _ b₂) _ b₁
      t₁.1.present ≠ t₂.1.present ∧
      e "f0" = "f1" ∧ e "f1" = "f0" ∧ e "a" = "a" ∧
      Nonempty ((storeTransport pubA).Iso (moved e t₁) t₂) ∧
      (∀ a : Pattern, Related pubA a t₁ ↔ Related pubA a t₂) ∧
      (∀ a : Pattern, Related pubA a t₁ →
        (HoldsResidue (Related pubA) LedgerPart a t₁ ↔ HoldsResidue (Related pubA) LedgerPart a t₂)) ∧
      ∃ (splitF commF : Fir Process × List Name) (end₁ end₂ : RWorld),
        CaptureFreeRun pubA t₁ [splitF, commF] end₁ ∧
        CaptureFreeRun pubA t₂ [moveFiring e splitF, moveFiring e commF] end₂ ∧
        Nonempty ((storeTransport pubA).Iso (moved e end₁) end₂) := by
  have hFreshWorld : ∀ s ∈ (["f0", "f1"] : List Name),
      s ∉ pubA ∪ RestrictionLedgerExchange.worldNames startWorld ∧ s ∉ startWorld.2 := by
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    refine ⟨?_, by simp [startWorld, stateOf]⟩
    rcases hs with rfl | rfl <;> decide
  obtain ⟨moves, a₁, a₂, b₂, b₁, hAlign, hFix, _, hIso, hRel, hRes, hCont⟩ :=
    RestrictionLedgerExchange.issue_exchange startWorld_sound
      (o₁ := occNu1) (o₂ := occNu2) (x₁ := "x") (x₂ := "y")
      (P₁ := procBody1) (P₂ := procBody2)
      (n₁ := "f0") (n₂ := "f1") (n₁' := "f1") (n₂' := "f0") (k₁ := 2) (k₂ := 3)
      rfl rfl (by simp [startWorld, stateOf]) (by simp [startWorld, stateOf])
      (by decide)
      (by intro P; simp [startWorld, stateOf, occNu1, occNu2])
      (by intro P; simp [startWorld, stateOf, occNu1, occNu2])
      (by decide) (by decide) (by decide)
      (hFreshWorld "f0" (by simp)) (hFreshWorld "f1" (by simp))
      (hFreshWorld "f1" (by simp)) (hFreshWorld "f0" (by simp))
  let e := NameAlignment.perm moves
  let t₁ := (store pubA).result (s := (store pubA).result (s := startWorld) _ a₁) _ a₂
  let t₂ := (store pubA).result (s := (store pubA).result (s := startWorld) _ b₂) _ b₁
  obtain ⟨hMap, _⟩ := NameAlignment.sound _ ["f0", "f1"] ["f1", "f0"] hAlign
  have he0 : e "f0" = "f1" := by simpa [e] using (List.cons.inj hMap).1
  have he1 : e "f1" = "f0" := by simpa [e] using (List.cons.inj (List.cons.inj hMap).2).1
  have heA : e "a" = "a" := hFix "a" (by simp [pubA])
  have hSub1 : procBody1.substitute "x" "f0" = .par (.input "f0" "z" .nil) (.output "f0" "a") := by
    simp only [procBody1, Process.substitute_par, Process.substitute_output]
    rw [Process.substitute_input_of_disjoint "x" "z" .nil "x" "f0" (by decide) (by decide)]
    simp [Process.replaceName]
  have hSub1' : procBody1.substitute "x" "f1" = .par (.input "f1" "z" .nil) (.output "f1" "a") := by
    simp only [procBody1, Process.substitute_par, Process.substitute_output]
    rw [Process.substitute_input_of_disjoint "x" "z" .nil "x" "f1" (by decide) (by decide)]
    simp [Process.replaceName]
  have hDiffPres : t₁.1.present ≠ t₂.1.present := by
    intro heq
    have hIn1 : (procBody1.substitute "x" "f0", 2) ∈ t₁.1.present := by
      rw [RestrictionLedgerExchange.mem_present_issuance a₂,
        RestrictionLedgerExchange.mem_present_issuance a₁]
      left; refine ⟨Or.inr rfl, fun h => (by decide : (2 : ℕ) ≠ 1) (congrArg Prod.snd h)⟩
    rw [heq, RestrictionLedgerExchange.mem_present_issuance b₁,
      RestrictionLedgerExchange.mem_present_issuance b₂] at hIn1
    rcases hIn1 with (⟨⟨hInS, _⟩ | hEq3, _⟩ | hEq2)
    · simp [startWorld, stateOf, occNu1, occNu2] at hInS
    · have : (2 : ℕ) = 3 := congrArg Prod.snd hEq3; cases this
    · have hProc : procBody1.substitute "x" "f0" = procBody1.substitute "x" "f1" :=
        congrArg Prod.fst hEq2
      rw [hSub1, hSub1'] at hProc
      exact (by decide : Process.par (.input "f0" "z" .nil) (.output "f0" "a") ≠
        Process.par (.input "f1" "z" .nil) (.output "f1" "a")) hProc
  -- Build a subsequent 2-step `split` + `communicate` continuation on `"f0"` from `t₁`!
  let oPar : Occ Process := (.par (.input "f0" "z" .nil) (.output "f0" "a"), 2)
  let oIn : Occ Process := (.input "f0" "z" .nil, 4)
  let oOut : Occ Process := (.output "f0" "a", 5)
  let splitF : Fir Process × List Name :=
    (⟨rule [.par (.input "f0" "z" .nil) (.output "f0" "a")] [] [.input "f0" "z" .nil, .output "f0" "a"],
      [], ⟨[oPar], [], [oIn, oOut]⟩⟩, [])
  let commF : Fir Process × List Name := communication oIn oOut "f0" "z" "a" .nil 6
  have ht1Sound : Sound pubA t₁ := sound_after (sound_after startWorld_sound a₁) a₂
  have hParIn : oPar ∈ t₁.1.present := by
    rw [RestrictionLedgerExchange.mem_present_issuance a₂,
      RestrictionLedgerExchange.mem_present_issuance a₁]
    left; refine ⟨Or.inr (Prod.ext hSub1.symm rfl), fun h => (by decide : (2 : ℕ) ≠ 1) (congrArg Prod.snd h)⟩
  have hCopyOut : ∀ {c : ℕ}, c ≠ 0 → c ≠ 1 → c ≠ 2 → c ≠ 3 → ∀ P : Process, (P, c) ∉ t₁.1.present := by
    intro c hc0 hc1 hc2 hc3 P hmem
    rw [RestrictionLedgerExchange.mem_present_issuance a₂,
      RestrictionLedgerExchange.mem_present_issuance a₁] at hmem
    rcases hmem with (⟨⟨hInS, _⟩ | h2, _⟩ | h3)
    · simp only [startWorld, stateOf, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
        or_false, occNu1, occNu2] at hInS
      rcases hInS with h0 | h1
      · exact hc0 (congrArg Prod.snd h0)
      · exact hc1 (congrArg Prod.snd h1)
    · exact hc2 (congrArg Prod.snd h2)
    · exact hc3 (congrArg Prod.snd h3)
  have hSplitAdm : (store pubA).Admits (s := t₁) splitF := by
    refine admits_firing ht1Sound (List.nodup_singleton _)
      (by decide) rfl rfl (by simp [hParIn]) ?_ List.nodup_nil (by simp) ?_
      (Or.inr (Or.inl ⟨.input "f0" "z" .nil, .output "f0" "a", rfl, rfl⟩))
    · intro o ho
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · exact hCopyOut (by decide) (by decide) (by decide) (by decide) _
      · exact hCopyOut (by decide) (by decide) (by decide) (by decide) _
    · intro S hS n hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl
      · exact Or.inr ⟨_, List.mem_singleton_self _, Finset.mem_union_left _ hn⟩
      · exact Or.inr ⟨_, List.mem_singleton_self _, Finset.mem_union_right _ hn⟩
  have hSplitCF : CaptureFree pubA splitF := Or.inr (Or.inl ⟨_, _, rfl, rfl⟩)
  let mid₁ := (store pubA).result (s := t₁) splitF hSplitAdm
  have hMidSound : Sound pubA mid₁ := sound_after ht1Sound hSplitAdm
  have hInMid : oIn ∈ mid₁.1.present :=
    (Ledger.mem_present_after hSplitAdm).mpr (Or.inr (by simp [splitF]))
  have hOutMid : oOut ∈ mid₁.1.present :=
    (Ledger.mem_present_after hSplitAdm).mpr (Or.inr (by simp [splitF]))
  have hMade6Out : (Process.nil.substitute "z" "a", 6) ∉ mid₁.1.present := by
    intro hmem
    rcases (Ledger.mem_present_after hSplitAdm).mp hmem with ⟨hInT1, _⟩ | hMade
    · exact hCopyOut (by decide) (by decide) (by decide) (by decide) _ hInT1
    · simp only [splitF, List.mem_cons, List.not_mem_nil, or_false, oIn, oOut] at hMade
      rcases hMade with h4 | h5
      · exact (by decide : (6 : ℕ) ≠ 4) (congrArg Prod.snd h4)
      · exact (by decide : (6 : ℕ) ≠ 5) (congrArg Prod.snd h5)
  have hCommAdm : (store pubA).Admits (s := mid₁) commF :=
    communication_admits hMidSound rfl rfl hInMid hOutMid hMade6Out
  have hCommCF : CaptureFree pubA commF :=
    Or.inl ⟨"f0", "z", "a", .nil, by simp [Process.boundNames], rfl, rfl⟩
  let end₁ := (store pubA).result (s := mid₁) commF hCommAdm
  have hRun₁ : CaptureFreeRun pubA t₁ [splitF, commF] end₁ :=
    .cons splitF hSplitAdm hSplitCF rfl (.cons commF hCommAdm hCommCF rfl (.nil end₁))
  obtain ⟨end₂, hRun₂, hEndIso⟩ := hCont [splitF, commF] end₁ hRun₁
  exact ⟨moves, a₁, a₂, b₂, b₁, hDiffPres, he0, he1, heA, hIso, hRel, hRes,
    splitF, commF, end₁, end₂, hRun₁, hRun₂, hEndIso⟩

/-! ## Positive control 3: reflexive historical equations vs. garbage residue under `moved` -/

def histAtom : Process := .output "h" "a"
def histWorld : RWorld := (⟨[(histAtom, histAtom)], ∅⟩, {"h"})
def garbWorld : RWorld := (⟨[(histAtom, histAtom)], ∅⟩, {"h", "g"})

theorem histWorld_related : Related pubA (key (readback ["h"] [])) histWorld := by
  have hSound : Sound pubA histWorld := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp; simp only [histWorld, List.mem_singleton] at hp; subst hp; rfl
    · intro o ho; simp [histWorld] at ho
    · intro n hn
      rcases hn with ⟨p, hp, h | h⟩ | ⟨o, ho, _⟩
      · simp only [histWorld, List.mem_singleton] at hp; subst hp
        obtain ⟨hfree, hna⟩ := h
        simp only [histAtom, Process.freeNames, Finset.mem_insert, Finset.mem_singleton] at hfree
        rcases hfree with rfl | rfl
        · exact Set.mem_singleton _
        · exact absurd (by simp [pubA]) hna
      · simp only [histWorld, List.mem_singleton] at hp; subst hp
        obtain ⟨hfree, hna⟩ := h
        simp only [histAtom, Process.freeNames, Finset.mem_insert, Finset.mem_singleton] at hfree
        rcases hfree with rfl | rfl
        · exact Set.mem_singleton _
        · exact absurd (by simp [pubA]) hna
      · simp [histWorld] at ho
    · intro n hn; simp only [histWorld, Set.mem_singleton_iff] at hn; subst hn; decide
  exact ⟨hSound, ["h"], [], ⟨List.nodup_singleton _, fun _ => by simp [histWorld],
    List.nodup_nil, fun _ => by simp [histWorld]⟩, rfl⟩

theorem garbWorld_related : Related pubA (key (readback ["h", "g"] [])) garbWorld := by
  have hSound : Sound pubA garbWorld := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp; simp only [garbWorld, List.mem_singleton] at hp; subst hp; rfl
    · intro o ho; simp [garbWorld] at ho
    · intro n hn
      rcases hn with ⟨p, hp, h | h⟩ | ⟨o, ho, _⟩
      · simp only [garbWorld, List.mem_singleton] at hp; subst hp
        obtain ⟨hfree, hna⟩ := h
        simp only [histAtom, Process.freeNames, Finset.mem_insert, Finset.mem_singleton] at hfree
        rcases hfree with rfl | rfl
        · exact Set.mem_insert _ _
        · exact absurd (by simp [pubA]) hna
      · simp only [garbWorld, List.mem_singleton] at hp; subst hp
        obtain ⟨hfree, hna⟩ := h
        simp only [histAtom, Process.freeNames, Finset.mem_insert, Finset.mem_singleton] at hfree
        rcases hfree with rfl | rfl
        · exact Set.mem_insert _ _
        · exact absurd (by simp [pubA]) hna
      · simp [garbWorld] at ho
    · intro n hn
      simp only [garbWorld, Set.mem_insert_iff, Set.mem_singleton_iff] at hn
      rcases hn with rfl | rfl <;> decide
  exact ⟨hSound, ["h", "g"], [], ⟨by decide, fun _ => by simp [garbWorld],
    List.nodup_nil, fun _ => by simp [garbWorld]⟩, rfl⟩

theorem historical_equation_and_garbage_residue_invariant :
    let eH := Equiv.swap ("h" : Name) "h'"
    let eG := Equiv.swap ("g" : Name) "g'"
    ¬ HoldsResidue (Related pubA) LedgerPart (key (readback ["h"] [])) (moved eH histWorld) ∧
    HoldsResidue (Related pubA) LedgerPart (key (readback ["h", "g"] [])) (moved eG garbWorld) := by
  intro eH eG
  have hFixH : NameAlignment.Fixes eH pubA := by
    intro n hn; simp only [pubA, Finset.mem_singleton] at hn; subst hn; decide
  have hFixG : NameAlignment.Fixes eG pubA := by
    intro n hn; simp only [pubA, Finset.mem_singleton] at hn; subst hn; decide
  constructor
  · rw [RestrictionLedgerAction.residue eH pubA hFixH histWorld_related,
      ledger_residue_iff histWorld_related]
    rintro ⟨n, hmem, hnot⟩
    simp only [histWorld, Set.mem_singleton_iff] at hmem; subst hmem
    exact hnot (Or.inl ⟨(histAtom, histAtom), List.mem_singleton_self _, Or.inl ⟨by simp [histAtom, Process.freeNames], by decide⟩⟩)
  · rw [RestrictionLedgerAction.residue eG pubA hFixG garbWorld_related,
      ledger_residue_iff garbWorld_related]
    refine ⟨"g", Set.mem_insert_of_mem _ (Set.mem_singleton _), ?_⟩
    rintro (⟨p, hp, h | h⟩ | ⟨o, ho, _⟩)
    · simp only [garbWorld, List.mem_singleton] at hp; subst hp
      obtain ⟨hfree, _⟩ := h
      simp [histAtom, Process.freeNames] at hfree
    · simp only [garbWorld, List.mem_singleton] at hp; subst hp
      obtain ⟨hfree, _⟩ := h
      simp [histAtom, Process.freeNames] at hfree
    · simp [garbWorld] at ho

/-! ## Negative controls 5–6: public-name fixing and capture-freedom are necessary -/

/-- Negative control 5: renaming a public name breaks `key` (violating `Fixes e F`). -/
theorem moving_public_name_breaks_key :
    key (act (Equiv.swap ("a" : Name) "b") (.output "a" "a")) ≠ key (.output "a" "a") := by
  intro heq
  have hAct : act (Equiv.swap ("a" : Name) "b") (.output "a" "a") = .output "b" "b" := by decide
  rw [hAct] at heq
  have hPar : key (Process.par (.output "b" "b") (.input "a" "z" .nil)) =
      key (Process.par (.output "a" "a") (.input "a" "z" .nil)) := key_par heq rfl
  let F : Finset Name := {"a", "b"}
  let sA : RWorld := stateOf [] [(.input "a" "z" .nil, 0), (.output "a" "a", 1)]
  let sB : RWorld := stateOf [] [(.input "a" "z" .nil, 0), (.output "b" "b", 1)]
  have soundA : Sound F sA := sound_stateOf (by simp [replicationFree])
    (by intro o ho n hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl <;> left <;> simp [Process.freeNames, F] at hn ⊢ <;> tauto)
    (by simp)
  have soundB : Sound F sB := sound_stateOf (by simp [replicationFree])
    (by intro o ho n hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl <;> left <;> simp [Process.freeNames, F] at hn ⊢ <;> tauto)
    (by simp)
  have relA : Related F (key (Process.par (.output "a" "a") (.input "a" "z" .nil))) sA := by
    refine ⟨soundA, [], [(.input "a" "z" .nil, 0), (.output "a" "a", 1)],
      enumerates_stateOf List.nodup_nil (by decide), ?_⟩
    exact key_eq_of_congruent (by
      simp only [readback, nuList, parList, List.map_cons, List.map_nil]
      exact (Congruent.par (Congruent.refl _) (Congruent.nilRight _)).trans (Congruent.comm _ _))
  have relB : Related F (key (Process.par (.output "b" "b") (.input "a" "z" .nil))) sB := by
    refine ⟨soundB, [], [(.input "a" "z" .nil, 0), (.output "b" "b", 1)],
      enumerates_stateOf List.nodup_nil (by decide), ?_⟩
    exact key_eq_of_congruent (by
      simp only [readback, nuList, parList, List.map_cons, List.map_nil]
      exact (Congruent.par (Congruent.refl _) (Congruent.nilRight _)).trans (Congruent.comm _ _))
  have commA := communication_admits soundA (input := (.input "a" "z" .nil, 0))
    (output := (.output "a" "a", 1)) (x := "a") (y := "z") (z := "a") (R := .nil) (k := 2)
    rfl rfl (by simp [sA, stateOf]) (by simp [sA, stateOf]) (by simp [sA, stateOf])
  obtain ⟨b, stepped, -⟩ :=
    communicate_observed relA.shows commA (x := "a") (y := "z") (z := "a") (R := .nil) rfl rfl
  rw [← hPar] at stepped
  refine stuck_of_apart relB ?_ ?_ b stepped
  · intro o ho; simp only [sB, stateOf, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl <;> rfl
  · intro o₁ ho₁ o₂ ho₂ x y R z hi ho
    simp only [sB, stateOf, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at ho₁ ho₂
    rcases ho₁ with rfl | rfl <;> rcases ho₂ with rfl | rfl
    · cases ho
    · have hx1 : ("a" : Name) = x := (Process.input.inj hi).1
      have hx2 : ("b" : Name) = x := (Process.output.inj ho).1
      exact (by decide : ("a" : Name) ≠ "b") (hx1.trans hx2.symm)
    · cases hi
    · cases hi

/-- Negative control 6: when `z ∈ P.boundNames`, capture-avoiding substitution calls
`freshFor`, breaking literal equivariance `act e (P.substitute y z) = (act e P).substitute (e y) (e z)`
for any fresh-name picker. -/
theorem capture_breaks_literal_substitute_commutation :
    let P : Process := .nu "b" (.output "x" "b")
    let f : Name := (Process.output "x" "b").freshFor "x" "b"
    let q : Name := Mettapedia.FreshString.fresh ({"x", "b", f} : Finset Name)
    let e : Equiv.Perm Name := Equiv.swap f q
    act e (P.substitute "x" "b") ≠ (act e P).substitute (e "x") (e "b") := by
  intro P f q e
  have hfNot : f ∉ (Process.output "x" "b").names ∪ ({"x", "b"} : Finset Name) :=
    Mettapedia.FreshString.fresh_not_mem _
  have hfX : f ≠ "x" := fun h => hfNot (Finset.mem_union_right _ (by simp [h]))
  have hfB : f ≠ "b" := fun h => hfNot (Finset.mem_union_right _ (by simp [h]))
  have hqNot : q ∉ ({"x", "b", f} : Finset Name) := Mettapedia.FreshString.fresh_not_mem _
  have hqX : q ≠ "x" := fun h => hqNot (by simp [h])
  have hqB : q ≠ "b" := fun h => hqNot (by simp [h])
  have hqf : q ≠ f := fun h => hqNot (by simp [h])
  have heX : e "x" = "x" := Equiv.swap_apply_of_ne_of_ne hfX.symm hqX.symm
  have heB : e "b" = "b" := Equiv.swap_apply_of_ne_of_ne hfB.symm hqB.symm
  have heF : e f = q := Equiv.swap_apply_left f q
  have hActP : act e P = P := by simp [P, act, heX, heB]
  have hSubP : P.substitute "x" "b" = .nu f (.output "b" f) := by
    rw [Process.substitute]
    have h1 : ¬(("b" : Name) = "x") := by decide
    have hxIn : ("x" : Name) ∈ (Process.output "x" "b").freeNames := by simp [Process.freeNames]
    simp only [ite_eq_right h1, hxIn, and_self, ↓reduceIte, Process.renameFree,
      Process.substitute_output]
    simp [f, hfX]
  rw [hActP, heX, heB, hSubP]
  simp only [act, heF, heB, ne_eq, Process.nu.injEq, not_and]
  intro hqEq
  exact absurd hqEq hqf

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.FreshExchangeControls
