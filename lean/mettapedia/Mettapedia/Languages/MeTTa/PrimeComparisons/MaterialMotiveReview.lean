module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.ReviewPolicyCheck
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Models.ZFSetOpenMotiveReplay
import all Init.Prelude

/-!
# Material reading of live review answers

The articles and the path eliminations serve different functions.
Read their actual paired answers at the open parameter telescope,
with a local interpretation of the constants used in these terms.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.MaterialMotiveReview

open _root_.CategoryTheory
open Mettapedia.TypeTheory.Calculi
open ParameterizedPiSigmaId CumulativePiSigmaId Presentation
open Mettapedia.Languages.MeTTa.PrimeCandidates
open SharedJudgmentFragment DeclarationBased
open NativeJudgmentReplay (Code)
open ZFSetOpenMotiveReplay
open ScopedMotiveReview
open DependentMotiveDemand (openMotive)

scoped instance : ∀ x y, Decidable (common.rules.headTyping x y) :=
  inferInstanceAs (∀ x y, Decidable (NativeIndexedFamilies.IntrinsicRelator.rules.headTyping x y))

scoped instance : ∀ x, Decidable (common.rules.isUniverse x) :=
  inferInstanceAs (∀ x, Decidable (NativeIndexedFamilies.IntrinsicRelator.rules.isUniverse x))

scoped instance : ∀ x y z, Decidable (common.rules.join x y z) :=
  inferInstanceAs (∀ x y z, Decidable (NativeIndexedFamilies.IntrinsicRelator.rules.join x y z))

scoped instance : ∀ x y, Decidable (common.rules.cumulative x y) :=
  inferInstanceAs (∀ x y, Decidable (NativeIndexedFamilies.IntrinsicRelator.rules.cumulative x y))

def checks (t A : Tower.Tm 6) (tree : Code 6) :=
  StructuralTypingReplay.checkJudgment common.rules NativeRelatorConversionChecking.check ctx
    t A contextCode tree

theorem sound {x A : Tower.Tm 6} {tree : Code 6} (ok : checks x A tree = true) :
    FormationSensitive.Judgment common.rules ctx x A :=
  StructuralTypingReplay.checkJudgment_sound common.rules NativeRelatorConversionChecking.check
    (fun {_ _ _ _} h => HOLNativeRelatorCompatibility.checked_conversion_iff.mpr ⟨_,h⟩) ok

def expr (flag : Bool) := if flag then expanded else source
def article (flag : Bool) := if flag then expansionTree else sourceTree
def item (flag answer : Bool) : Tower.Tm 6 := bundle (expr flag) (decision answer)

theorem terms :
    DependentMotiveDemand.original openMotive = source ∧
    DependentMotiveDemand.expanded openMotive = expanded ∧
    DependentMotiveDemand.kind openMotive = displayed :=
  ⟨rfl,rfl,rfl⟩

theorem read_arms (flag : Bool) : checks (expr flag) displayed (article flag) = true := by
  cases flag <;> decide +kernel

open NativeIndexedFamilies.Intrinsic (motiveLevel)

def liftTree {n} (t : Code n) : Code (n+1) := NativeJudgmentReplay.rename wk t

def displayTree : Code 6 :=
  ((NativeJudgmentReplay.CertificateProposal.term 64 ctx displayed).get (by decide +kernel)).2

def dataTree {n} : Code n := .const (.sort (.succ Tower.zero)) .headType

def summaryType : Code 6 :=
  .sigmaForm (.sort motiveLevel) (.sort witnessLevel) displayTree
    (.sigmaForm (.sort Tower.zero) (.sort motiveLevel) dataTree
      (.idForm (.sort motiveLevel) (liftTree (liftTree displayTree)) .var .var))

def itemTree (flag : Bool) : Code 6 :=
  let shadow := liftTree (article flag)
  let dependent : Code 6 := .sigmaForm (.sort Tower.zero) (.sort motiveLevel) dataTree
    (.idForm (.sort motiveLevel) (liftTree displayTree) shadow shadow)
  .pairIntro (.sort packetLevel) summaryType (article flag)
    (.pairIntro (.sort witnessLevel) dependent (.const (.sort Tower.zero) dataTree)
      (.reflIntro displayed (article flag)))

theorem item_checked (flag answer : Bool) :
    checks (item flag answer) (packet displayed) (itemTree flag) = true := by
  cases flag <;> cases answer <;> decide +kernel

def pairTree (i j : Bool) : Code 6 :=
  .pairIntro (.sort (.max packetLevel packetLevel))
    (.sigmaForm (.sort packetLevel) (.sort packetLevel) summaryType (liftTree summaryType))
    (itemTree i) (itemTree j)

def output (i u j v : Bool) := Tm.pair (item i u) (item j v)

theorem replay (i u j v : Bool) :
    checks (output i u j v) (paired displayed) (pairTree i j) = true := by
  have fst := item_checked i u
  have snd := item_checked j v
  unfold checks StructuralTypingReplay.checkJudgment at *
  have l := (Bool.and_eq_true_iff.mp fst).2
  have r := (Bool.and_eq_true_iff.mp snd).2
  refine Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp fst).1,?_⟩
  rw [pairTree,output,paired,StructuralTypingReplay.check,inst0_rename_wk,l,r]
  decide +kernel

open Mettapedia.Logic.HOL.Embedding
open ZFSetDependentProducts (sigmaSet mem_sigmaSet)
open ZFSetTraceProofDecoding (truthCode mem_truthCode)
open ZFSetTypeExpressionInterpretation (Environment)
open ZFSetReplayInterpretation (assemble)
open NativeIndexedFamilies.Intrinsic (identityEliminateName)

universe u

def symbol (b : Bool) : DeclName :=
  .str NativeWireData.symbolPrefix (if b then "TowerInferenceAdmitted" else "TowerInferenceNotAdmitted")

theorem decision_syntax {n : ℕ} (b : Bool) : decision (m := n) b = .const (symbol b) := by
  cases b <;> simp [decision,PolarizedNeedInferenceService.admissionVerdict,NativeWireData.encode,symbol]

structure Host where
  heads : Tower.Head → ZFSet.{u}
  constants : DeclName → ZFSet.{u}
  typed : constants identityEliminateName ∈ ZFSetLocalIdentity.signature (U heads) (V heads)
  computes : ZFSetLocalIdentity.Computes (U heads) (V heads) (constants identityEliminateName)
  dataCode : constants NativeWireData.dataName ∈ heads (.sort Tower.zero)
  data : ∀ b, constants (symbol b) ∈ constants NativeWireData.dataName

namespace Host

variable (h : Host.{u}) (e : Environment.{u} 6)

noncomputable def den (t B : Tower.Tm 6) (tree : Code 6) :=
  (assemble h.heads h.constants tree t B).map (fun r => r.value e)

noncomputable def entry (b : Bool) :=
  ZFSet.pair (e 2) (ZFSet.pair (h.constants (symbol b)) ∅)

noncomputable def report (u v : Bool) := ZFSet.pair (h.entry e u) (h.entry e v)

theorem at_item (ok : valid h.heads h.constants e) (i u : Bool) :
    h.den e (item i u) (packet displayed) (itemTree i) = some (h.entry e u) := by
  obtain ⟨l,r,_⟩ := interpreted _ _ h.typed h.computes e ok
  have yes : read h.heads h.constants (expr i) (article i) e = some (e 2) := by
    cases i
    · exact l
    · exact r
  obtain ⟨m,atM,me⟩ := Option.map_eq_some_iff.mp yes
  rw [den,item,itemTree,packet,decision_syntax]
  simp only [bundle, assemble, atM, Option.bind_eq_bind,Option.bind_some,Option.pure_def,
    ScopedMotiveReview.instantiate,Option.map_some,ZFSetReplayInterpretation.Meaning.plain,entry,me]

theorem at_output (ok : valid h.heads h.constants e) (i u j v : Bool) :
    h.den e (output i u j v) (paired displayed) (pairTree i j) = some (h.report e u v) := by
  obtain ⟨l,hl,el⟩ := Option.map_eq_some_iff.mp (h.at_item e ok i u)
  obtain ⟨r,hr,er⟩ := Option.map_eq_some_iff.mp (h.at_item e ok j v)
  rw [den,pairTree,paired,output]
  simp only [assemble,inst0_rename_wk,hl,hr, Option.bind_eq_bind,Option.bind_some,Option.pure_def,
    Option.map_some,ZFSetReplayInterpretation.Meaning.plain,report,el,er]

noncomputable def componentType :=
  sigmaSet (atType h.heads h.constants e) fun x =>
    sigmaSet (h.constants NativeWireData.dataName) fun _ => truthCode (x = x)

noncomputable def interpretedType :=
  ZFSetTypeExpressionInterpretation.interpret h.heads h.constants
    (paired displayed) (by decide) e

theorem computed_type :
    h.interpretedType e = sigmaSet (h.componentType e) (fun _ => h.componentType e) := by rfl

theorem entry_mem (ok : valid h.heads h.constants e) (b : Bool) :
    h.entry e b ∈ h.componentType e := by
  have term := (interpreted _ _ h.typed h.computes e ok).2.2.1
  apply mem_sigmaSet.mpr
  refine ⟨_,term,_,mem_sigmaSet.mpr ?_,rfl⟩
  exact ⟨_,h.data b,_,(mem_truthCode ..).mpr ⟨rfl,rfl⟩,rfl⟩

theorem report_mem (ok : valid h.heads h.constants e) (u v : Bool) :
    h.report e u v ∈ h.interpretedType e := by
  rw [computed_type]
  exact mem_sigmaSet.mpr ⟨_,h.entry_mem e ok u,_,h.entry_mem e ok v,rfl⟩

def Separates := Function.Injective fun b => h.constants (symbol b)

theorem report_iff (different : h.Separates) (x y u v : Bool) :
    h.report e x y = h.report e u v ↔ x = u ∧ y = v := by
  simp only [report,entry,ZFSet.pair_inj,different.eq_iff,true_and,and_true]

end Host

namespace Examples

open ZFSetDependentProducts.Controls
open Mettapedia.TypeTheory.Models.MaterialPathInduction.Controls (different)

def palette : ZFSet.{u} := {{∅},two}

noncomputable def heads (h : Tower.Head) : ZFSet.{u} :=
  if h = .sort Tower.zero then {two}
  else if h = .sort motiveLevel then palette else ZFSetOpenMotiveReplay.Controls.localHeads h

noncomputable def constants (distinguish : Bool) (n : DeclName) : ZFSet.{u} :=
  if n = identityEliminateName then ZFSetLocalIdentity.operator {two} palette
  else if n = NativeWireData.dataName then two
  else if distinguish ∧ n = symbol true then ZFSet.powerset ∅
  else ∅

theorem data_value (b : Bool) : constants.{u} b NativeWireData.dataName = two := by
  unfold constants
  rw [ite_eq_right (by decide),ite_eq_left rfl]

theorem verdict_value (b v : Bool) :
    constants.{u} b (symbol v) = if b && v then ZFSet.powerset ∅ else ∅ := by
  cases b <;> cases v <;> rfl

theorem j_value (b : Bool) : constants.{u} b identityEliminateName =
    ZFSetLocalIdentity.operator (U heads) (V heads) := by
  rw [constants,ite_eq_left rfl]
  rfl

noncomputable def host (b : Bool) : Host.{u} where
  heads := heads
  constants := constants b
  typed := by rw [j_value]; exact ZFSetLocalIdentity.member ..
  computes := by rw [j_value]; exact ZFSetLocalIdentity.operator_computes _ _
  dataCode := by rw [data_value]; exact ZFSet.mem_singleton.mpr rfl
  data := by
    intro v
    rw [data_value,verdict_value]
    split
    · exact power_empty_mem_two
    · exact empty_mem_two

theorem faithful : (host.{u} true).Separates := by
  intro i j eq
  change constants.{u} true (symbol i) = constants true (symbol j) at eq
  rw [verdict_value,verdict_value] at eq
  cases i <;> cases j
  · rfl
  · exact absurd eq different
  · exact absurd eq.symm different
  · rfl

theorem merged : ¬ (host.{u} false).Separates := by
  intro h
  exact Bool.false_ne_true (h (a₁ := false) (a₂ := true) rfl)

noncomputable def environment (C d : ZFSet.{u}) :=
  ZFSetOpenMotiveReplay.env two ∅ (ZFSetLocalIdentity.constantMotive two ∅ C) d ∅ ∅

theorem at_environment (b : Bool) (C d : ZFSet.{u}) :
    atType (host b).heads (host b).constants (environment C d) = C :=
  ZFSetLocalIdentity.constant_method empty_mem_two C

theorem inhabited (b : Bool) {C d : ZFSet.{u}} (hc : C ∈ palette) (hd : d ∈ C) :
    valid (host b).heads (host b).constants (environment C d) := by
  rw [inputs]
  refine ⟨ZFSet.mem_singleton.mpr rfl,empty_mem_two,
    ZFSetLocalIdentity.constant_mem hc,?_,empty_mem_two,(mem_truthCode ..).mpr ⟨rfl,rfl⟩⟩
  change d ∈ Mettapedia.TypeTheory.Models.MaterialPathInduction.fibre
    (ZFSetLocalIdentity.constantMotive two ∅ C) ∅ ∅
  rwa [ZFSetLocalIdentity.constant_method empty_mem_two]

end Examples

end Mettapedia.Languages.MeTTa.PrimeComparisons.MaterialMotiveReview
