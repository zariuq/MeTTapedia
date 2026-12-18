module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.LiveMotiveComparison

/-!
# What can the material observer learn about the stored program?

Read the physical outputs with the independent material interpreter
and forget order. The effect of losing the distinction between two
verdicts is computable exactly. Counting service receipts supplies
a second equation when the material data coincide.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.LiveMotiveObservers

open _root_.CategoryTheory
open Mettapedia.TypeTheory.Calculi
open ParameterizedPiSigmaId CumulativePiSigmaId Presentation
open Mettapedia.Machines.BranchLocalNeed
open Mettapedia.Languages.MeTTa.PrimeCandidates
open SharedJudgmentFragment DeclarationBased
open PolarizedNeedInferenceService (Reply)
open ScopedMotiveReview (State good bad revised)
open ReviewImplementation (World authority)
open DependentMotiveDemand (openMotive)
open MaterialMotiveReview (Host)
open ZFSetTypeExpressionInterpretation (Environment)
open Mettapedia.GSLT.Dynamics
open MenuIdentification (counts)
open LiveMotiveComparison (Observation records outcome)
open LiveMotiveHandoff

theorem two_colors (ps : Menu) :
    (pairs ps : Multiset (Bool × Bool)) =
      PolicyMixture.pairs (counts ps).1 (counts ps).2 {false,true} := by
  induction ps with
  | nil => simp [pairs,counts,PolicyMixture.pairs]
  | cons p ps ih =>
    rw [pairs,List.flatMap_cons,← Multiset.coe_add]
    change (choices p : Multiset (Bool × Bool)) + (pairs ps : Multiset (Bool × Bool)) = _
    rw [ih]
    cases p <;> simp only [counts,PolicyMixture.pairs,succ_nsmul]
    · change DemandAgreement.sharedPair {false,true} + _ = _
      rw [← add_assoc,add_comm (DemandAgreement.sharedPair _)]
    change DemandAgreement.resampledPair {false,true} + _ = _
    ac_rfl

theorem pairs_iff (ps qs : Menu) :
    (pairs ps : Multiset (Bool × Bool)) = (pairs qs : Multiset (Bool × Bool)) ↔ ps.Perm qs := by
  have two : PolicyMixture.Diverse ({false,true} : Multiset Bool) :=
    ⟨false,by simp,true,by simp,by decide⟩
  rw [two_colors,two_colors,PolicyMixture.fixed_operand two,← MenuIdentification.menu_eq,
    Prod.ext_iff]

universe u

variable (h : Host.{u}) (e : Environment.{u} 6)

noncomputable def evaluate : Observation 6 → Option ZFSet.{u}
  | some (.value (.returned (.native x))) => MaterialReviewReplay.material h e x
  | _ => none

noncomputable def reports (ss : List (State 6)) : Multiset (Option ZFSet.{u}) :=
  (ss.map NeedReference.haltedOutcome).map (evaluate h e)

variable (c d : Reply) (now : World)

noncomputable def field (flag : Bool) := h.entry e (decisionAt c d now flag)

noncomputable def row (lr : Bool × Bool) : Option ZFSet.{u} :=
  some (ZFSet.pair (field h e c d now lr.1) (field h e c d now lr.2))

variable {ps qs : Menu} {ss ts : List (State 6)}
  (ok : ZFSetOpenMotiveReplay.valid h.heads h.constants e)

include ok

theorem computed (seen : records openMotive (𝟙 _) c d now ps ss) :
    reports h e ss = (pairs ps : Multiset (Bool × Bool)).map (row h e c d now) := by
  erw [reports,seen,List.map_map,Multiset.map_coe]
  apply congrArg (fun f : Bool × Bool → Option ZFSet.{u} =>
    ((pairs ps).map f : Multiset (Option ZFSet.{u})))
  funext lr
  change MaterialReviewReplay.material h e
    (response openMotive c d (𝟙 _) now lr) = _
  rw [LiveMotiveComparison.substituted]
  change MaterialReviewReplay.material h e
    (subst ids (LiveMotiveComparison.submitted c d now lr)) = _
  rw [subst_ids]
  exact MaterialReviewReplay.entry h e ok _ _ _ _

/-- If the two reviewed entries differ, just the multiset of
material outputs already identifies the multiset of strategies. -/
theorem separates (different : field h e c d now false ≠ field h e c d now true)
    (left : records openMotive (𝟙 _) c d now ps ss)
    (right : records openMotive (𝟙 _) c d now qs ts) :
    reports h e ss = reports h e ts ↔ ps.Perm qs := by
  have inj : Function.Injective (field h e c d now) := by
    rintro (_|_) (_|_) eq
    · rfl
    · exact (different eq).elim
    · exact (different eq.symm).elim
    rfl
  have faithful : Function.Injective (row h e c d now) := by
    intro x y eq
    obtain ⟨fst,snd⟩ := ZFSet.pair_inj.mp (Option.some.inj eq)
    exact Prod.ext (inj fst) (inj snd)
  rw [computed h e c d now ok left,computed h e c d now ok right,
    (Multiset.map_injective faithful).eq_iff,pairs_iff]

theorem merged (same : field h e c d now false = field h e c d now true)
    (left : records openMotive (𝟙 _) c d now ps ss)
    (right : records openMotive (𝟙 _) c d now qs ts) :
    reports h e ss = reports h e ts ↔ (pairs ps).length = (pairs qs).length := by
  have constant : row h e c d now = (fun _ => row h e c d now (true,true)) := by
    funext p
    rcases p with ⟨a,b⟩
    cases a <;> cases b <;> simp [row,same]
  rw [computed h e c d now ok left,computed h e c d now ok right,constant,
    Multiset.map_const',Multiset.map_const',Multiset.coe_card,Multiset.coe_card]
  exact ⟨fun eq => by simpa using congrArg Multiset.card eq,fun eq => by rw [eq]⟩

/-- The answer count and number of review requests together identify
the menu, whether or not its two material entries are distinct. -/
theorem accounts (left : records openMotive (𝟙 _) c d now ps ss)
    (right : records openMotive (𝟙 _) c d now qs ts)
    (x : ScopedActionTrace.Handoff.charges ss = calls ps)
    (y : ScopedActionTrace.Handoff.charges ts = calls qs) :
    (reports h e ss).card = (reports h e ts).card ∧
        ScopedActionTrace.Handoff.charges ss = ScopedActionTrace.Handoff.charges ts ↔
      ps.Perm qs := by
  rw [computed h e c d now ok left,computed h e c d now ok right,
    Multiset.card_map,Multiset.card_map,Multiset.coe_card,Multiset.coe_card,x,y,
    LiveMotiveHandoff.size,LiveMotiveHandoff.size,charges_eq,charges_eq,
    ← MenuIdentification.menu_eq,Prod.ext_iff]
  omega

omit ok in
theorem visible (different : h.Separates) :
    field h e good bad authority false ≠ field h e good bad authority true := by
  change h.entry e (ScopedMotiveReview.valid authority good) ≠
    h.entry e (ScopedMotiveReview.valid authority bad)
  rw [ScopedMotiveReview.accepts,ScopedMotiveReview.refuses]
  simp [Host.entry,ZFSet.pair_inj,different.eq_iff]

omit ok in
theorem revoked :
    field h e c d revised false = field h e c d revised true := by
  simp [field,decisionAt,ScopedMotiveReview.revoked]

theorem before (different : h.Separates)
    (left : records openMotive (𝟙 _) good bad authority [.share,.share] ss)
    (right : records openMotive (𝟙 _) good bad authority [.fresh] ts) :
    reports h e ss ≠ reports h e ts := by
  rw [Ne,separates h e good bad authority ok (visible h e different) left right]
  intro eq
  have wrong := eq.length_eq
  simp at wrong

theorem after
    (left : records openMotive (𝟙 _) c d revised [.share,.share] ss)
    (right : records openMotive (𝟙 _) c d revised [.fresh] ts) :
    reports h e ss = reports h e ts :=
  (merged h e c d revised ok (revoked h e c d) left right).mpr rfl

omit ok in
theorem reconstruct (ps : Menu) :
    let a := (pairs ps).length
    let r := calls ps
    (r-a)/2 = (counts ps).2 ∧ (a - 4*((r-a)/2))/2 = (counts ps).1 := by
  rw [LiveMotiveHandoff.size,charges_eq]
  omega

def twice (old : World) (ps : Menu) (ss ts : List (State 6)) :=
  ∃ cut f g,
    let held := startMenu (a := 6) (b := 6) ids old ps cut
    runLater openMotive good bad (𝟙 _) authority held f = some ss ∧
    runLater openMotive good bad (𝟙 _) revised held g = some ts

/-- Two stopped frontiers. Supplying the old or the revised authority
to each separates the power of the material observer from accounting. -/
theorem witness (different : h.Separates) (old : World) :
    ∃ a b a' b' : List (State 6),
      twice old [.share,.share] a a' ∧ twice old [.fresh] b b' ∧
      reports h e a ≠ reports h e b ∧ reports h e a' = reports h e b' ∧
      ScopedActionTrace.Handoff.charges a' = 4 ∧ ScopedActionTrace.Handoff.charges b' = 6 ∧
      records openMotive (𝟙 _) good bad revised [.share,.share] a' ∧
      records openMotive (𝟙 _) good bad revised [.fresh] b' := by
  have runs (ps : Menu) :
      ∃ ss ts : List (State 6), twice old ps ss ts ∧
        records openMotive (𝟙 _) good bad authority ps ss ∧
        records openMotive (𝟙 _) good bad revised ps ts ∧
        ScopedActionTrace.Handoff.charges ts = calls ps := by
    obtain ⟨cut,enough⟩ := reached openMotive (𝟙 _) old ps
    obtain ⟨f,first⟩ := enough cut le_rfl good bad authority
    obtain ⟨g,second⟩ := enough cut le_rfl good bad revised
    obtain ⟨ss,ran,_,record,_⟩ := first f le_rfl
    obtain ⟨ts,ran',_,record',paid⟩ := second g le_rfl
    exact ⟨ss,ts,⟨cut,f,g,ran,ran'⟩,record,record',paid⟩
  obtain ⟨a,a',aa',ma,ma',ca⟩ := runs [.share,.share]
  obtain ⟨b,b',bb',mb,mb',cb⟩ := runs [.fresh]
  exact ⟨a,b,a',b',aa',bb',before h e ok different ma mb,after h e good bad ok ma' mb',ca,cb,ma',mb'⟩

end Mettapedia.Languages.MeTTa.PrimeComparisons.LiveMotiveObservers
