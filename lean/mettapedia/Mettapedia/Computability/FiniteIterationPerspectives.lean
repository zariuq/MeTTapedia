module

public import Mettapedia.Computability.FiniteIterationCompletion
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# What finite-state probes retain of an ultrafilter on counts

Every coherent response occurs. A finite-valued report is independent
of which ultrafilter realizes it exactly when the report already factors
through a single finite resolution.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Computability.FiniteIteration.Perspectives

open Filter

noncomputable section

variable {A B : Type*} [Finite A] [Finite B]

theorem selected (U : Ultrafilter ℕ) (f : ℕ → A) :
    ∃ a : A, ∀ᶠ n in (U : Filter ℕ), f n = a :=
  (Ultrafilter.eventually_exists_iff (f := U)).mp
    (Eventually.of_forall fun n => ⟨f n,rfl⟩)

def pick (U : Ultrafilter ℕ) (f : ℕ → A) := (selected U f).choose

theorem picked (U : Ultrafilter ℕ) (f : ℕ → A) :
    ∀ᶠ n in (U : Filter ℕ), f n = pick U f :=
  (selected U f).choose_spec

theorem pick_eq {U : Ultrafilter ℕ} {f : ℕ → A} {a : A} :
    pick U f = a ↔ ∀ᶠ n in (U : Filter ℕ), f n = a := by
  constructor
  · rintro rfl
    exact picked U f
  · intro h
    obtain ⟨_,l,r⟩ := ((picked U f).and h).exists
    exact l.symm.trans r

theorem map_pick (U : Ultrafilter ℕ) (g : ℕ → ℕ) (f : ℕ → A) :
    pick (U.map g) f = pick U (f ∘ g) := by
  apply pick_eq.mpr
  exact Ultrafilter.mem_map.mpr (picked U (f ∘ g))

theorem same_pick {U : Ultrafilter ℕ} {f g : ℕ → A} (h : ∀ᶠ n in (U : Filter ℕ), f n = g n) :
    pick U f = pick U g := by
  apply pick_eq.mpr
  exact (h.and (picked U g)).mono (fun _ e => e.1.trans e.2)

theorem natural (U : Ultrafilter ℕ) (f : ℕ → A) (g : A → B) :
    pick U (g ∘ f) = g (pick U f) := by
  apply pick_eq.mpr
  exact (picked U f).mono (fun _ e => congrArg g e)

def response (U : Ultrafilter ℕ) : Response := fun p => pick U (run p)

theorem uniform (U : Ultrafilter ℕ) : Uniform (response U) := by
  intro p q f start move
  have eq : f ∘ run p = run q := by
    funext n
    exact numeral_uniform n p q f start move
  exact (natural U (run p) f).symm.trans (congrArg (pick U) eq)

theorem ordinary (n : ℕ) : response (pure n) = numeral n := by
  funext p
  apply pick_eq.mpr
  exact show run p n = run p n from rfl

/-- A single unsaturated counter isolates each ordinary count. -/
theorem ordinary_iff (U : Ultrafilter ℕ) (n : ℕ) :
    response U = numeral n ↔ U = pure n := by
  constructor
  · intro test
    have same := pick_eq.mp (congrFun test (counter (n+1)))
    apply Ultrafilter.eq_of_le
    apply Filter.le_pure_iff.mpr
    change ∀ᶠ i in (U : Filter ℕ), i = n
    apply same.mono
    intro i h
    have eq := congrArg Fin.val h
    change (run (counter (n+1)) i : Fin (n+2)).val =
      (run (counter (n+1)) n : Fin (n+2)).val at eq
    rw [counter_value,counter_value] at eq
    omega
  · rintro rfl
    exact ordinary n

theorem beyond (d : ℕ) : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), d ≤ n := by
  apply Eventually.filter_mono hyperfilter_le_cofinite
  rw [eventually_cofinite]
  exact (Finset.range d).finite_toSet.subset (fun _ h => Finset.mem_range.mpr (lt_of_not_ge h))

def approximants (x : Response) (d : ℕ) := (atBound x d).val

theorem realizes {x : Response} (hx : Uniform x) :
    response ((hyperfilter ℕ).map (approximants x)) = x := by
  funext p
  unfold response
  rw [map_pick]
  exact pick_eq.mpr ((beyond (size p)).mono (fun d le => (hx.predict p le).symm))

theorem image (x : Response) :
    (∃ U : Ultrafilter ℕ, response U = x) ↔ Uniform x :=
  ⟨fun ⟨u,h⟩ => h ▸ uniform u,fun h => ⟨_,realizes h⟩⟩

def Descends (f : ℕ → A) : Prop :=
  ∀ U V : Ultrafilter ℕ, response U = response V → pick U f = pick V f

def Bounded (f : ℕ → A) : Prop :=
  ∃ d : ℕ, ∀ n k, Same d n k → f n = f k

theorem at_resolution (U : Ultrafilter ℕ) (d : ℕ) :
    ∀ᶠ n in (U : Filter ℕ), key d n = atBound (response U) d := by
  exact (picked U (run (resolution d))).mono (fun n h => (simulated d n).symm.trans h)

theorem read_key {f : ℕ → A} {d : ℕ} (ok : ∀ n k, Same d n k → f n = f k)
    (U : Ultrafilter ℕ) : pick U f = f (atBound (response U) d).val := by
  apply pick_eq.mpr
  apply (at_resolution U d).mono
  intro n eq
  exact ok _ _ (by rw [← eq]; exact fun p hp => (compress_sound d n p hp).symm)

theorem descends_iff (f : ℕ → A) : Descends f ↔ Bounded f := by
  constructor
  · intro test
    by_contra no
    unfold Bounded at no
    push Not at no
    choose left right same apart using no
    let U := hyperfilter ℕ
    have line : response (U.map left) = response (U.map right) := by
      funext p
      simp only [response,map_pick]
      exact same_pick ((beyond (size p)).mono (fun n ge => same n p ge))
    have equal := test _ _ line
    rw [map_pick,map_pick] at equal
    obtain ⟨i,l,r⟩ := ((picked U (f ∘ left)).and (picked U (f ∘ right))).exists
    exact apart i (l.trans (equal.trans r.symm))
  · rintro ⟨d,h⟩ U V same
    rw [read_key h U,read_key h V,same]

theorem finite_machine_iff (f : ℕ → A) :
    Descends f ↔ ∃ (p : Probe) (read : p.State → A), f = read ∘ run p := by
  rw [descends_iff]
  constructor
  · rintro ⟨d,h⟩
    refine ⟨resolution d,fun i => f i.val,?_⟩
    funext n
    rw [Function.comp_apply,simulated]
    exact (h _ _ (compress_sound d n)).symm
  · rintro ⟨p,read,rfl⟩
    exact ⟨size p,fun n k h => congrArg read (h p le_rfl)⟩

/-- A perspective can be pushed along an arbitrary recoding of
counts. Exactly the uniformly finite-resolution recodings induce an
operation on the completed responses. -/
theorem recode_iff (f : ℕ → ℕ) :
    (∀ U V, response U = response V → response (U.map f) = response (V.map f)) ↔
      ∀ d, ∃ e, ∀ n k, Same e n k → Same d (f n) (f k) := by
  constructor
  · intro projected d
    have respect : Descends (key d ∘ f) := by
      intro U V same
      have eq := congrFun (projected U V same) (resolution d)
      unfold response at eq
      rw [map_pick,map_pick] at eq
      simp only [Function.comp_def,simulated] at eq
      exact eq
    obtain ⟨e,ok⟩ := (descends_iff _).mp respect
    exact ⟨e,fun n k h => (tight ..).mp (ok n k h)⟩
  · intro test U V same
    funext p
    obtain ⟨d,h⟩ := test (size p)
    have ok : Descends (run p ∘ f) :=
      (descends_iff _).mpr ⟨d,fun n k agree => h n k agree p le_rfl⟩
    rw [response,response,map_pick,map_pick]
    exact ok U V same

theorem key_ok (d : ℕ) : Descends (key d) :=
  (descends_iff _).mpr ⟨d,fun _ _ h => (tight ..).mpr h⟩

theorem square_ok (U V : Ultrafilter ℕ) (h : response U = response V) :
    response (U.map (fun x => x*x)) = response (V.map (fun x => x*x)) :=
  (recode_iff (fun x => x*x)).mpr (fun d => ⟨d,fun _ _ h => h.mul h⟩) U V h

/-- Deleting one tick cannot in general be evaluated at the same
resolution. A single additional state in the test budget suffices. -/
theorem predecessor {d n k : ℕ} (same : Same (d+1) n k) :
    Same d (n-1) (k-1) := by
  obtain ⟨early,late⟩ := (same_iff ..).mp same
  apply (same_iff ..).mpr
  refine ⟨by omega,?_⟩
  intro p pos fits
  by_cases a : n = 0
  · have eq : k = n := by omega
    rw [eq]
  have nk : Nat.ModEq p n k := late p pos (by omega)
  exact Nat.ModEq.sub (by omega) (by omega) nk (Nat.ModEq.refl 1)

theorem pred_ok (U V : Ultrafilter ℕ) (h : response U = response V) :
    response (U.map Nat.pred) = response (V.map Nat.pred) :=
  (recode_iff Nat.pred).mpr (fun d => ⟨d+1,fun _ _ h => predecessor h⟩) U V h

theorem pred_needs_more :
    Same 4 3 15 ∧ ¬ Same 4 (3-1) (15-1) :=
  ⟨four_states.2.2.1,four_states.2.2.2.1⟩

theorem pred_sharp (d : ℕ) (large : 2 ≤ d) :
    ∃ n k, Same d n k ∧ ¬ Same d (n-1) (k-1) := by
  refine ⟨d-1,width d,(split_at_next d (by omega)).1,?_⟩
  intro same
  have wrong := ((same_iff ..).mp same).1
  unfold width at wrong
  have := period_pos d
  omega

theorem finite_only (U : Ultrafilter ℕ) :
    (∃ n, response U = numeral n) ↔ ∃ n, U = pure n :=
  exists_congr fun n => ordinary_iff U n

end

end Mettapedia.Computability.FiniteIteration.Perspectives
