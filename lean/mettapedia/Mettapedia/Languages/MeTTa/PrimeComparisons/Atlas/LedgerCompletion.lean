module

public import Mettapedia.Logic.WorldModel.LedgerLimit
public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.LedgerGrowth
public import Mathlib.CategoryTheory.Limits.Types.Limits

/-!
# The limit of the actual three ledger records

Each finite budget sees all names. Computing the limit as sections
therefore gives finitely supported extended multiplicities. There is a
section with no single realizing finite stock; this does not contradict
the realized-record comparison at any particular budget.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.LedgerCompletion

open _root_.CategoryTheory Opposite
open Mettapedia.CategoryTheory.ObservationPresheaf
open Mettapedia.Logic.WorldModel LedgerLimit QuestionLedger
open Mettapedia.Languages.MeTTa.PrimeCandidates SharedJudgmentFragment
open TwoLedgerReadings LedgerTrinity

abbrev Space := (records space).toFunctor
abbrev Point := {z : ℕ → ℕ∞ // (Function.support z).Finite}

def atStage (s : Space.sections) (n : ℕ) := present space n (s.val (op n))

theorem realizes (s : Space.sections) : atEachBudget (atStage s) := by
  intro b
  obtain ⟨x,h⟩ := onto space (op b) (s.val (op b))
  exact ⟨x,by rw [atStage,← h,present_mk]; rfl⟩

theorem coherent (s : Space.sections) : compatible (atStage s) := by
  intro i b c le
  let f : op c ⟶ op b := (homOfLE le).op
  obtain ⟨x,h⟩ := onto space (op c) (s.val (op c))
  have before : (represent space).app (op b) x = s.val (op b) := by
    have e := s.property f
    rw [← h,← NatTrans.naturality_apply] at e
    exact e
  change present space b (s.val (op b)) i = min (present space c (s.val (op c)) i) (b+1)
  rw [← before,← h,present_mk,present_mk]
  change min (x.count i) (b+1) = min (min (x.count i) (c+1)) (b+1)
  omega

theorem determined {s t : Space.sections} (eq : atStage s = atStage t) : s = t := by
  apply Functor.sections_ext_iff.mpr
  rintro ⟨b⟩
  obtain ⟨x,hx⟩ := onto space (op b) (s.val (op b))
  obtain ⟨y,hy⟩ := onto space (op b) (t.val (op b))
  have same := congrFun eq b
  rw [atStage,atStage,← hx,← hy,present_mk,present_mk] at same
  exact hx.symm.trans (((represented_space b x y).mpr same).trans hy)

theorem read_unique (s : Space.sections) :
    ∃! z : Point, projects z.val (atStage s) := by
  obtain ⟨z,h,unique⟩ := reconstruction.mp (coherent s)
  have e : sequenceOf z = atStage s := funext fun b => funext (h b)
  refine ⟨⟨z,(all_labels _).mp (e.symm ▸ realizes s)⟩,h,?_⟩
  intro y same
  exact Subtype.ext (unique y.val same)

theorem synthesize (z : Point) :
    ∃! s : Space.sections, projects z.val (atStage s) := by
  choose L fresh using (all_labels z.val).mpr z.property
  let code := fun c : ℕᵒᵖ => (represent space).app c (L c.unop)
  have legal : code ∈ Space.sections := by
    rintro ⟨c⟩ ⟨b⟩ f
    change Space.map f ((represent space).app (op c) (L c)) =
      (represent space).app (op b) (L b)
    rw [← NatTrans.naturality_apply]
    apply (represented_space b (L c) (L b)).mpr
    have order : b ≤ c := leOfHom f.unop
    funext i
    have hi := congrFun (fresh c) i
    have lo := congrFun (fresh b) i
    exact (show capped b (L c) i = min (capped c (L c) i) (b+1) by
      simp only [capped]; omega).trans
      ((congrArg (fun n => min n (b+1)) hi).trans ((smaller order _).symm.trans lo.symm))
  let s : Space.sections := ⟨code,legal⟩
  have good : projects z.val (atStage s) := by
    intro b i
    change shadow b (z.val i) = present space b ((represent space).app (op b) (L b)) i
    rw [present_mk]
    exact (congrFun (fresh b) i).symm
  exact ⟨s,good,fun t ok => determined (funext fun b => funext fun i =>
    (ok b i).symm.trans (good b i))⟩

noncomputable def points : Space.sections ≃ Point where
  toFun s := (read_unique s).exists.choose
  invFun z := (synthesize z).exists.choose
  left_inv s :=
    (synthesize _).unique (synthesize _).exists.choose_spec (read_unique s).exists.choose_spec
  right_inv z :=
    (read_unique _).unique (read_unique _).exists.choose_spec (synthesize z).exists.choose_spec

theorem displays (s : Space.sections) :
    projects (points s).val (atStage s) :=
  (read_unique s).exists.choose_spec

theorem realized_iff (s : Space.sections) :
    (∃ x : Stock, ∀ b : ℕ, (represent space).app (op b) x = s.val (op b)) ↔
      ∀ i, (points s).val i ≠ ⊤ := by
  have eq : sequenceOf (points s).val = atStage s := funext fun b => funext (displays s b)
  have both := finite_exact (points s).val
  rw [eq,and_iff_right (points s).property] at both
  rw [← both]
  apply exists_congr
  intro L
  apply forall_congr'
  intro b
  obtain ⟨x,h⟩ := onto space (op b) (s.val (op b))
  rw [atStage,← h,present_mk,represented_space]
  rfl

noncomputable def spatialLimit : Limits.limit Space ≃ Point :=
  (Limits.Types.limitEquivSections Space).trans points

variable {m : ℕ} {Δ : SharedJudgmentInterpretation.Context common m}
    (a : Alphabet Δ)

noncomputable def logicalLimit : Limits.limit (records logic).toFunctor ≃ Point :=
  (Limits.Types.limitEquivSections _).trans
    (((Functor.sectionsFunctor ℕᵒᵖ).mapIso (presentationIso reads declares)).toEquiv.trans points)

noncomputable def programLimit :
    Limits.limit (records (program a)).toFunctor ≃ Point :=
  (Limits.Types.limitEquivSections _).trans
    (((Functor.sectionsFunctor ℕᵒᵖ).mapIso (exactModel a).programSpace).toEquiv.trans points)

theorem at_logic (z : Limits.limit (records logic).toFunctor) (b i : ℕ) :
    shadow b ((logicalLimit z).val i) =
      logicalCount b (present logic b (Limits.limit.π (records logic).toFunctor (op b) z)) i := by
  let c := Limits.Types.limitEquivSections (records logic).toFunctor z
  let s := ((Functor.sectionsFunctor ℕᵒᵖ).map (translate reads)) c
  have observed : projects (logicalLimit z).val (atStage s) := displays s
  rw [← Limits.Types.limitEquivSections_apply]
  exact (observed b i).trans (logical_readback b (c.val (op b)) i)

theorem at_program (z : Limits.limit (records (program a)).toFunctor) (b i : ℕ) :
    shadow b ((programLimit a z).val i) =
      executableCount a b (present (program a) b (Limits.limit.π (records (program a)).toFunctor (op b) z)) i := by
  let c := Limits.Types.limitEquivSections (records (program a)).toFunctor z
  let s := ((Functor.sectionsFunctor ℕᵒᵖ).map (exactModel a).programSpace.hom) c
  have observed : projects (programLimit a z).val (atStage s) := displays s
  have fact := observed b i
  unfold atStage s at fact
  rw [exact_agrees] at fact
  rw [← Limits.Types.limitEquivSections_apply]
  exact fact.trans (direct_readback a b (c.val (op b)) i)

/-- A compatible family of actual typed records with no single
    realizing finite stock. The witness of each stage is independent. -/
theorem always_present :
    ∃ z : Limits.limit (records (program a)).toFunctor,
      (∀ b, executableCount a b
        (present (program a) b (Limits.limit.π (records (program a)).toFunctor (op b) z)) 0 = b+1) ∧
      ¬ ∃ x : Stock, ∀ b,
        (represent (program a)).app (op b) x =
          Limits.limit.π (records (program a)).toFunctor (op b) z := by
  let value : ℕ → ℕ∞ := fun i => if i = 0 then ⊤ else 0
  have bounded : (Function.support value).Finite := by
    refine (Set.finite_singleton 0).subset ?_
    intro i nz
    by_contra absent
    have ne : i ≠ 0 := absent
    exact nz (by simp [value,ne])
  obtain ⟨z,realizes⟩ := (programLimit a).surjective ⟨value,bounded⟩
  have all (b : ℕ) : executableCount a b (present (program a) b
      (Limits.limit.π (records (program a)).toFunctor (op b) z)) 0 = b+1 := by
    rw [← at_program,realizes]
    exact shadow_inf _
  refine ⟨z,all,?_⟩
  rintro ⟨x,ok⟩
  have impossible := all (x.count 0)
  rw [← ok,present_mk,computed] at impossible
  change min (x.count 0) (x.count 0 + 1) = x.count 0 + 1 at impossible
  omega

def finite (x : Stock) : Space.sections :=
  ⟨fun c => (represent space).app c x,fun _ => rfl⟩

theorem finite_coordinates (x : Stock) (i : ℕ) :
    (points (finite x)).val i = x.count i := by
  apply LedgerLimit.ext
  intro b
  rw [displays]
  change present space b ((represent space).app (op b) x) i = _
  rw [present_mk]
  rfl

theorem separates_stocks : Function.Injective finite := by
  intro x y e
  apply LedgerLimit.separate
  intro b
  exact (represented_space b x y).mp
    (congrArg (fun z : Space.sections => z.val (op b)) e)

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.LedgerCompletion
