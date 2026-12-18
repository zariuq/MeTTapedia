module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.MaterialReviewDefinability
import all Init.Prelude

/-!
# Substitution of checked review results

The late machine runs again at the supplied typed environment.
Reindex the replay trees rather than guessing lambda domains
from the displayed result. Compare both values and result sets.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.MaterialReviewSubstitution

open _root_.CategoryTheory
open Mettapedia.TypeTheory.Calculi
open ParameterizedPiSigmaId CumulativePiSigmaId Presentation
open Mettapedia.Languages.MeTTa.PrimeCandidates
open SharedJudgmentFragment DeclarationBased
open NativeJudgmentReplay (Code ContextCode)
open ZFSetOpenMotiveReplay (ctx displayed contextCode valid)
open ZFSetTypeExpressionInterpretation (Environment)
open PolarizedNeedInferenceService (Reply Operation)
open ReviewImplementation (World authority)
open ScopedMotiveReview
open DependentMotiveDemand (Context Input openMotive kind first second)
open MaterialMotiveReview
open ZFSetReplayInterpretation (assemble assemble_substitute Meaning imageEnvironment)

universe u

variable {m : ℕ}

def checked (Γ : Tower.Ctx m) (t A : Tower.Tm m) (e : Code m) : Bool :=
  StructuralTypingReplay.check common.rules NativeRelatorConversionChecking.check Γ t A e

variable {Δ : Context} (ρ : Δ ⟶ openMotive.basedContext)

abbrev Trees (m : ℕ) := Fin 6 → Code m

def admit (trees : Trees Δ.arity) :=
  TelescopeArgumentChecking.checkArguments (checked Δ.raw) ctx ρ.substitution trees

theorem covered : ∃ trees, admit ρ trees = true := by
  have one (i : Fin 6) : ∃ t,
      checked Δ.raw (ρ.substitution i) (subst ρ.substitution (ctx.lookup i)) t = true :=
    StructuralTypingReplay.check_complete common.rules NativeRelatorConversionChecking.check
      (fun h => HOLNativeRelatorCompatibility.checked_conversion_iff.mp h) (ρ.typed i)
  choose t h using one
  exact ⟨t,(TelescopeArgumentChecking.checkArguments_eq_true_iff ..).mpr h⟩

variable {ρ} {trees : Trees Δ.arity}

theorem rechecked (ok : admit ρ trees = true) {t A : Tower.Tm 6} {code : Code 6}
    (ht : checked ctx t A code = true) :
    checked Δ.raw (subst ρ.substitution t) (subst ρ.substitution A)
      (NativeJudgmentReplay.substitute ρ.substitution trees t A code) = true :=
  StructuralTypingReplay.check_substitute_of_checked_arguments
    NativeRelatorConversionChecking.rename NativeRelatorConversionChecking.substitute
    common.rules NativeRelatorConversionChecking.check
    NativeRelatorConversionChecking.check_rename NativeRelatorConversionChecking.check_substitute
    (source := ctx) ht _ _ ok

variable (h : Host.{u})

theorem assemble_ok {Γ : Tower.Ctx m} {t A : Tower.Tm m} {code : Code m}
    (ok : checked Γ t A code = true) :
    (assemble h.heads h.constants code t A).isSome = true := by
  obtain ⟨_,eq,_⟩ := ZFSetReplayInterpretation.accepted_assembles h.heads h.constants common.rules
    NativeRelatorConversionChecking.check code (context := Γ) ok
  rw [eq]; rfl

noncomputable def images (ok : admit ρ trees = true) (i : Fin 6) : Meaning.{u} Δ.arity :=
  (assemble h.heads h.constants (trees i) (ρ.substitution i)
    (subst ρ.substitution (ctx.lookup i))).get
      (assemble_ok h ((TelescopeArgumentChecking.checkArguments_eq_true_iff ..).mp ok i))

theorem images_at (ok : admit ρ trees = true) (i : Fin 6) :
    assemble h.heads h.constants (trees i) (ρ.substitution i)
      (subst ρ.substitution (ctx.lookup i)) = some (images h ok i) :=
  (Option.some_get _).symm

noncomputable def pull (ok : admit ρ trees = true) (e : Environment.{u} Δ.arity) :=
  imageEnvironment (images h ok) e

noncomputable def evaluate (e : Environment.{u} m) (t A : Tower.Tm m) (code : Code m) :=
  (assemble h.heads h.constants code t A).map (fun r => r.value e)

theorem transport (ok : admit ρ trees = true) {t A : Tower.Tm 6} {code : Code 6}
    (ht : checked ctx t A code = true) (e : Environment.{u} Δ.arity) :
    evaluate h e (subst ρ.substitution t) (subst ρ.substitution A)
      (NativeJudgmentReplay.substitute ρ.substitution trees t A code) =
    evaluate h (pull h ok e) t A code := by
  obtain ⟨z,eq,_⟩ := ZFSetReplayInterpretation.accepted_assembles h.heads h.constants common.rules
    NativeRelatorConversionChecking.check code (context := ctx) ht
  obtain ⟨w,after,commutes,_⟩ := assemble_substitute
    NativeRelatorConversionChecking.rename NativeRelatorConversionChecking.substitute
    h.heads h.constants common.rules NativeRelatorConversionChecking.check
    code (context := ctx) z ht eq _ _ _ (images_at h ok)
  unfold evaluate NativeJudgmentReplay.substitute
  erw [after,eq,Option.map_some,Option.map_some]
  exact congrArg some (commutes e)

def level : Tower.Head := .sort (.max packetLevel packetLevel)

def resultTree : Code 6 :=
  .sigmaForm (.sort packetLevel) (.sort packetLevel) summaryType (liftTree summaryType)

theorem formation : checked ctx (paired displayed) (.head level) resultTree = true := by
  decide +kernel

theorem formation_value (e : Environment.{u} 6) :
    evaluate h e (paired displayed) (.head level) resultTree = some (h.interpretedType e) := by
  obtain ⟨v,atV,_⟩ := ZFSetReplayInterpretation.accepted_assembles h.heads h.constants common.rules
    NativeRelatorConversionChecking.check resultTree (context := ctx) formation
  rw [evaluate,atV,Option.map_some]
  exact congrArg some (ZFSetReplayInterpretation.agrees_with_type_expressions h.heads h.constants
    _ _ _ _ (by decide) atV e)

theorem output_checked (i x j y : Bool) :
    checked ctx (output i x j y) (paired displayed) (pairTree i j) = true := by
  have h := replay i x j y
  unfold checks StructuralTypingReplay.checkJudgment at h
  unfold checked
  exact (Bool.and_eq_true_iff.mp h).2

theorem output_value (e : Environment.{u} 6) (i x j y : Bool)
    (admitted : valid h.heads h.constants e) :
    evaluate h e (output i x j y) (paired displayed) (pairTree i j) = some (h.report e x y) :=
  h.at_output e admitted i x j y

theorem typed_meaning (ok : admit ρ trees = true)
    (e : Environment.{u} Δ.arity) (i x j y : Bool) (admitted : valid h.heads h.constants (pull h ok e)) :
    let A := paired displayed
    let B := subst ρ.substitution A
    let t := output i x j y
    let u := subst ρ.substitution t
    let formation' := NativeJudgmentReplay.substitute ρ.substitution trees A (.head level) resultTree
    let replay' := NativeJudgmentReplay.substitute ρ.substitution trees t A (pairTree i j)
    checked Δ.raw B (.head level) formation' = true ∧ checked Δ.raw u B replay' = true ∧
    ∃ Z z, evaluate h e B (.head level) formation' = some Z ∧ evaluate h e u B replay' = some z ∧
      z ∈ Z ∧ Z = h.interpretedType (pull h ok e) ∧ z = h.report (pull h ok e) x y := by
  have code : checked ctx (output i x j y) (paired displayed) (pairTree i j) = true :=
    output_checked i x j y
  have base : evaluate h (pull h ok e) (output i x j y) (paired displayed) (pairTree i j) =
      some (h.report (pull h ok e) x y) := output_value h _ i x j y admitted
  have ty := (transport h ok formation e).trans (formation_value h _)
  have val := (transport h ok code e).trans base
  exact ⟨rechecked ok formation,rechecked ok code,h.interpretedType (pull h ok e),
    h.report (pull h ok e) x y,ty,val,h.report_mem _ admitted x y,rfl,rfl⟩

open ScopedActionTrace (Reading)
open LateMotiveStrategy (move checkpoint late)

def runAt (ρ : Δ ⟶ openMotive.basedContext)
    (c d : Reply) (p : Policy) (old now : World) :=
  move p openMotive c d now (checkpoint openMotive c d ρ old)

def translate (σ : Sub Tower.Head 6 m) (r : Reading Tower.Head Operation 6) :
    Reading Tower.Head Operation m := ⟨subst σ r.answer,r.history⟩

theorem square (σ : Sub Tower.Head 6 m) (l r : Tower.Tm 6) (a b c d : Bool) (p : Policy) :
    predict (bundle (subst σ l) (decision a)) (bundle (subst σ r) (decision b))
      (bundle (subst σ l) (decision c)) (bundle (subst σ r) (decision d)) p =
    (predict (bundle l (decision a)) (bundle r (decision b))
      (bundle l (decision c)) (bundle r (decision d)) p).map (translate σ) := by
  cases p <;> simp only [predict,List.map_cons,List.map_nil,translate,outcome,bundle,
    decision,subst,NativeWireData.subst_encode]

theorem read_after (ρ : Δ ⟶ openMotive.basedContext)
    (c d : Reply) (p : Policy) (old now : World) :
    ∃ ys, runAt ρ c d p old now = some ys ∧
      ys.map view = ((rows openMotive c d p (𝟙 _) old now).map (translate ρ.substitution)).map
        (fun r => (true,some r)) := by
  obtain ⟨ys,ready,eq,_⟩ := late p openMotive c d ρ old now
  refine ⟨ys,ready,eq.trans ((exact_replay ..).trans ?_)⟩
  apply congrArg (List.map (fun r => (true,some r)))
  have l : first openMotive (𝟙 _) = ZFSetOpenMotiveReplay.source :=
    (subst_ids (DependentMotiveDemand.original openMotive)).trans terms.1
  have r : second openMotive (𝟙 _) = ZFSetOpenMotiveReplay.expanded :=
    (subst_ids (DependentMotiveDemand.expanded openMotive)).trans terms.2.1
  unfold rows
  erw [l,r]
  exact square ρ.substitution ZFSetOpenMotiveReplay.source ZFSetOpenMotiveReplay.expanded _ _ _ _ p

theorem split_output {c d : Reply} {p : Policy} {old now : World}
    {r : Reading Tower.Head Operation 6} (mem : r ∈ rows openMotive c d p (𝟙 _) old now) :
    ∃ i x j y, r.answer = output i x j y := by
  let a := ScopedMotiveReview.valid old c
  let b := ScopedMotiveReview.valid old d
  let u := ScopedMotiveReview.valid now c
  let v := ScopedMotiveReview.valid now d
  have l : first openMotive (𝟙 _) = ZFSetOpenMotiveReplay.source :=
    (subst_ids (DependentMotiveDemand.original openMotive)).trans terms.1
  have t : second openMotive (𝟙 _) = ZFSetOpenMotiveReplay.expanded :=
    (subst_ids (DependentMotiveDemand.expanded openMotive)).trans terms.2.1
  unfold rows at mem
  erw [l,t] at mem
  change r ∈ predict (item false a) (item true b) (item false u) (item true v) p at mem
  cases p <;> simp only [predict,List.mem_cons,List.not_mem_nil,or_false] at mem
  · rcases mem with rfl|rfl
    · exact ⟨false,a,false,a,rfl⟩
    · exact ⟨true,b,true,b,rfl⟩
  · rcases mem with rfl|rfl
    · exact ⟨false,a,false,u,rfl⟩
    · exact ⟨true,b,true,v,rfl⟩
  · rcases mem with rfl|rfl|rfl|rfl
    · exact ⟨false,a,false,u,rfl⟩
    · exact ⟨false,a,true,v,rfl⟩
    · exact ⟨true,b,false,u,rfl⟩
    · exact ⟨true,b,true,v,rfl⟩

theorem reached (ok : admit ρ trees = true)
    (e : Environment.{u} Δ.arity) (admitted : valid h.heads h.constants (pull h ok e))
    (c d : Reply) (p : Policy) (old now : World) :
    ∃ ss, runAt ρ c d p old now = some ss ∧ ∀ s ∈ ss,
      ∃ (r : Reading Tower.Head Operation 6) (tree : Code 6) (Z z : ZFSet.{u}),
        let A := paired displayed
        let B := subst ρ.substitution A
        let t := subst ρ.substitution r.answer
        let proof := NativeJudgmentReplay.substitute ρ.substitution trees r.answer A tree
        r ∈ rows openMotive c d p (𝟙 _) old now ∧
        view s = (true,some (translate ρ.substitution r)) ∧
        MaterialReviewReplay.recover r.answer = some tree ∧
        checked Δ.raw t B proof = true ∧
        evaluate h e B (.head level)
          (NativeJudgmentReplay.substitute ρ.substitution trees A (.head level) resultTree) =
          some Z ∧ evaluate h e t B proof = some z ∧ z ∈ Z ∧
        MaterialReviewReplay.material h (pull h ok e) r.answer = some z ∧
        h.interpretedType (pull h ok e) = Z := by
  obtain ⟨ss,done,eq⟩ := read_after ρ c d p old now
  refine ⟨ss,done,fun s mem => ?_⟩
  have found := List.mem_map_of_mem (f := view) mem
  rw [eq] at found
  obtain ⟨_,inside,hview⟩ := List.mem_map.mp found
  obtain ⟨r,row,rfl⟩ := List.mem_map.mp inside
  obtain ⟨i,x,j,y,form⟩ := split_output row
  obtain ⟨_,proof,Z,z,atZ,atz,member,typeEq,valueEq⟩ :=
    typed_meaning h ok e i x j y admitted
  refine ⟨r,pairTree i j,Z,z,?_⟩
  dsimp only
  rw [form]
  exact ⟨row,hview.symm,MaterialReviewReplay.recovered ..,proof,atZ,atz,member,
    (MaterialReviewReplay.entry h _ admitted i x j y).trans (congrArg some valueEq.symm),
    typeEq.symm⟩

namespace Controls

open ZFSetTypeExpressionInterpretation (extend)
open Mettapedia.Logic.HOL.Embedding.ZFSetDependentProducts.Controls
open MaterialMotiveReview.Examples

def reflTrees : Trees 4 := fun i =>
  if i = 0 then .reflIntro (.var 3) .var else .var

theorem at_refl : admit openMotive.reflSection reflTrees = true := by
  decide +kernel

theorem missing_refl :
    admit openMotive.reflSection (fun _ => .var) = false := by decide +kernel

noncomputable def reflexive (e : Environment.{u} 4) :=
  extend (extend e (e 2)) ∅

theorem pull_refl (e : Environment.{u} 4) :
    pull h at_refl e = reflexive e := by
  funext i
  fin_cases i <;> rfl

theorem refl_admitted (C d : ZFSet.{u}) (hc : C ∈ palette) (hd : d ∈ C) :
    let e := extend (extend (extend (extend Fin.elim0 two) ∅)
      (ZFSetLocalIdentity.constantMotive two ∅ C)) d
    valid (host true).heads (host true).constants (pull (host true) at_refl e) := by
  intro e
  rw [pull_refl]
  exact inhabited true hc hd

open ZFSetOpenMotiveReplay (imageTrees)

theorem at_images :
    TelescopeArgumentChecking.checkArguments (checked ctx)
      ctx ZFSetOpenMotiveReplay.images imageTrees = true := by
  decide +kernel

/-- This substitution supplies an actual lambda for a motive variable. -/
def expansion : openMotive.basedContext ⟶ openMotive.basedContext where
  substitution := ZFSetOpenMotiveReplay.images
  typed := by
    intro i
    exact StructuralTypingReplay.check_sound common.rules NativeRelatorConversionChecking.check
      (fun a => HOLNativeRelatorCompatibility.checked_conversion_iff.mpr ⟨_,a⟩) (imageTrees i)
      ((TelescopeArgumentChecking.checkArguments_eq_true_iff ..).mp at_images i)

theorem at_expansion : admit expansion imageTrees = true := at_images

theorem not_supported :
    ZFSetTypeExpressionInterpretation.supported (expansion.substitution (3 : Fin 6)) = false := by
  decide +kernel

theorem pull_expansion (e : Environment.{u} 6) (admitted : valid h.heads h.constants e) :
    pull h at_expansion e = e := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · change ZFSetLocalIdentity.expand (e 5) (e 4) (e 3) = e 3
    exact ZFSetLocalIdentity.eta_motive ((ZFSetOpenMotiveReplay.inputs _ _ _).mp admitted).2.2.1
  · rfl
  · rfl

abbrev base := openMotive.basedContext
abbrev Endo := base ⟶ base

def Permits (s : Endo) :=
  ∃ e, ReviewPolicyCheck.verify openMotive good bad s authority revised .renew e = true

theorem permits_iff (s : Endo) :
    Permits s ↔ DependentMotiveDemand.Indistinguishable openMotive
      DependentMotiveDemand.support s := by
  refine (ReviewPolicyCheck.exact_iff openMotive good bad s authority revised .renew).trans ?_
  have one := ReviewPolicyCheck.read openMotive good bad s authority revised .renew
  have two := ReviewPolicyCheck.read openMotive good bad s authority revised .revisit
  rw [one,two,Option.some.injEq,eq_comm]
  exact MotiveReviewObservers.may_renew_after openMotive s

theorem changes_policy : ¬ Permits (𝟙 _) ∧ Permits expansion := by
  refine ⟨fun h => DependentMotiveDemand.open_separates ((permits_iff _).mp h),
    (permits_iff _).mpr ?_⟩
  apply (DependentMotiveDemand.the_two_cases ..).mpr
  exact .inl ⟨_,.refl _⟩

end Controls

end Mettapedia.Languages.MeTTa.PrimeComparisons.MaterialReviewSubstitution
