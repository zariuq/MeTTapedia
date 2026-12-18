module

public import Mettapedia.Computability.ObservableFiltration
public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.LedgerTrinity

/-!
# Growth of permitted stocks versus an increase in observation budget

Any set of permitted stocks supplies an exact fragment on the
three record faces. Inclusion always embeds their records, but a
new stock need not add a new observation. In contrast, lifting
the old records to a larger budget can be impossible.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.LedgerGrowth

open _root_.CategoryTheory Opposite
open Mettapedia.CategoryTheory.ObservationPresheaf
open Mettapedia.Computability
open ComputationalTrinity FragmentwiseComputationalTrinity
open FragmentwiseComputationalTrinityExactness OpenComputationalTrinity ObservableFiltration
open Mettapedia.Languages.MeTTa.PrimeCandidates SharedJudgmentFragment
open Mettapedia.Logic.WorldModel
open TwoLedgerReadings LedgerTrinity

variable {m : ℕ} {Δ : SharedJudgmentInterpretation.Context common m}
    (a : Alphabet Δ) (family : Set Stock)

def stocks : Constraint histories where
  holds _ x := x ∈ family
  map_closed _ _ h := h

noncomputable def slice : ExactFragmentwiseComparison (comparison a) where
  programFragment := (stocks family).pushforward (represent (program a))
  logicFragment := (stocks family).pushforward (represent logic)
  spaceFragment := (stocks family).pushforward (represent space)
  programLogic := exact_image (submits a) (reconstructs a) (stocks family)
  logicSpace := exact_image reads declares (stocks family)

variable {family} {larger : Set Stock} (more : family ⊆ larger) (b : ℕ)

include more in
theorem monotone : (stocks family).Entails (stocks larger) :=
  fun _ _ h => more h

noncomputable def enlarge :
    Extension (restrict (slice a family)) (restrict (slice a larger)) :=
  grow (image_mono (represent (program a)) (monotone more))
    (image_mono (represent logic) (monotone more))
    (image_mono (represent space) (monotone more))

theorem observable_growth :
    (enlarge a more).AddsProgramAt (op b) ↔
      ∃ x ∈ larger, ∀ y ∈ family, QuestionLedger.capped b y ≠ QuestionLedger.capped b x := by
  unfold enlarge
  erw [adds_iff]
  constructor
  · rintro ⟨_,⟨x,yes,rfl⟩,absent⟩
    exact ⟨x,yes,fun y old eq => absent ⟨y,old,(represented_program a b y x).mpr eq⟩⟩
  rintro ⟨x,yes,absent⟩
  refine ⟨_,⟨x,yes,rfl⟩,?_⟩
  rintro ⟨y,old,eq⟩
  exact absent y old ((represented_program a b y x).mp eq)

def vocabulary (S : Set ℕ) : Set Stock := {x | ∀ i ∈ x, i ∈ S}

theorem vocabulary_mono {S T : Set ℕ} (h : S ⊆ T) : vocabulary S ⊆ vocabulary T :=
  fun _ ok i mem => h (ok i mem)

theorem new_names {S T : Set ℕ} (h : S ⊆ T) :
    (enlarge a (vocabulary_mono h)).AddsProgramAt (op b) ↔ ∃ i ∈ T, i ∉ S := by
  rw [observable_growth]
  constructor
  · rintro ⟨x,yes,absent⟩
    by_contra! no
    exact absent x (fun i mem => no i (yes i mem)) rfl
  rintro ⟨i,yes,fresh⟩
  refine ⟨{i},?_,?_⟩
  · intro j mem
    rwa [Multiset.mem_singleton.mp mem]
  intro y old eq
  have missing : i ∉ y := fun used => fresh (old i used)
  have diff := congrFun eq i
  simp only [QuestionLedger.capped,Multiset.count_eq_zero.mpr missing,
    Multiset.count_singleton_self] at diff
  omega

theorem addOne (x y : Stock) : ({x} : Set Stock) ⊆ {x,y} := fun z h =>
  Or.inl (show z = x from h)

theorem late_only (i : ℕ) :
    let l := Multiset.replicate (b+1) i
    let r := Multiset.replicate (b+2) i
    ¬ (enlarge a (addOne l r)).AddsProgramAt (op b) ∧
      (enlarge a (addOne l r)).AddsProgramAt (op (b+1)) := by
  dsimp only
  rw [observable_growth,observable_growth]
  obtain ⟨same,diff⟩ := next_stage a b i
  constructor
  · rintro ⟨x,yes,no⟩
    rcases yes with rfl|e
    · exact no _ rfl rfl
    rw [Set.mem_singleton_iff] at e
    subst x
    exact no _ rfl ((represented_program ..).mp same)
  refine ⟨_,Set.mem_insert_of_mem _ (Set.mem_singleton _),?_⟩
  rintro _ rfl eq
  exact diff ((represented_program ..).mpr eq)

/-- Can the existing record be promoted to the richer interface
    without consulting the stock? Equality is required on the same
    stock, not just on a chosen default elaboration of each class. -/
def promotable (domain : Set Stock) (d : ℕ) :=
  ∃ upgrade : (comparison a).program.obj (op b) → (comparison a).program.obj (op d),
    ∀ x ∈ domain,
      upgrade ((represent (program a)).app (op b) x) = (represent (program a)).app (op d) x

theorem promote_iff (domain : Set Stock) (d : ℕ) :
    promotable a b domain d ↔
      ∀ x ∈ domain, ∀ y ∈ domain, QuestionLedger.capped b x = QuestionLedger.capped b y →
        QuestionLedger.capped d x = QuestionLedger.capped d y := by
  classical
  constructor
  · rintro ⟨upgrade,ok⟩ x hx y hy same
    apply (represented_program a d x y).mp
    rw [← ok x hx,← ok y hy,(represented_program a b x y).mpr same]
  intro test
  let old := (represent (program a)).app (op b)
  let new := (represent (program a)).app (op d)
  let upgrade (r : (comparison a).program.obj (op b)) :=
    if h : ∃ x ∈ domain, old x = r then new h.choose else new (0 : Stock)
  refine ⟨upgrade,?_⟩
  intro x hx
  have found : ∃ y ∈ domain, old y = old x := ⟨x,hx,rfl⟩
  unfold upgrade
  erw [dite_eq_left found]
  exact (represented_program a d _ x).mpr
    (test _ found.choose_spec.1 x hx ((represented_program ..).mp found.choose_spec.2))

theorem unrestricted (d : ℕ) :
    promotable a b Set.univ d ↔ d ≤ b := by
  rw [promote_iff]
  constructor
  · intro test
    by_contra later
    obtain ⟨eq,notEq⟩ := next_stage a b 0
    have same := (represented_program ..).mp eq
    have high := test _ (Set.mem_univ _) _ (Set.mem_univ _) same
    exact notEq ((represented_program ..).mpr (restriction d _ _ (by omega) high))
  exact fun le x _ y _ h => restriction b x y le h

/-- At fixed multiplicity bounds, promotion to any larger horizon
    is possible. At a permitted ceiling one higher it can already fail. -/
theorem limited (limit d : ℕ) :
    promotable a b {x | SaturatedLedger.Fits limit x} d ↔ d ≤ b ∨ limit ≤ b := by
  rw [promote_iff]
  constructor
  · intro test
    by_contra wrong
    have fits (k : ℕ) (u : k ≤ limit+1) : SaturatedLedger.Fits limit (Multiset.replicate k 0) := by
      intro i
      rw [Multiset.count_replicate]
      split <;> omega
    obtain ⟨eq,no⟩ := next_stage a b 0
    have higher := test _ (fits (b+1) (by omega)) _ (fits (b+2) (by omega))
      ((represented_program ..).mp eq)
    exact no ((represented_program ..).mpr (restriction d _ _ (by omega) higher))
  rintro (small|bounded) x hx y hy same
  · exact restriction b x y small same
  change SaturatedLedger.Fits limit x at hx
  change SaturatedLedger.Fits limit y at hy
  funext i
  have u := hx i
  have v := hy i
  have eq := congrFun same i
  simp only [QuestionLedger.capped] at eq ⊢
  omega

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.LedgerGrowth
