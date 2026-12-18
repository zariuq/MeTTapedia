module

public import Mettapedia.Logic.Metaphysics.ObserverEvents

/-!
# Boolean representation of the static observer fragment

Read a finite dialogue as a Boolean expression by Shannon expansion.
The concrete free algebra is the events of the unrestricted report
stream. A countable Boolean algebra can itself be presented exactly as
events, on its own Stone space. This is an existence result about an
enumeration, not an algorithm for constructing one.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.Metaphysics.Ultrainfinite.ReportAlgebra

open Mettapedia.Foundations.Gunk TopologicalSpace DecisionTree Reports

abbrev Stream := ℕ → Bool
abbrev Free := events (id : Stream → Stream)

variable {B D : Type*} [BooleanAlgebra B] [BooleanAlgebra D]

def interpret (g : ℕ → B) : DecisionTree Bool → B
  | answer false => ⊥
  | answer true => ⊤
  | query i l r => ((g i)ᶜ ⊓ interpret g l) ⊔ (g i ⊓ interpret g r)

noncomputable def points (B : Type*) [BooleanAlgebra B] :
    BoundedLatticeHom B (Set (StoneSpace B)) where
  toFun b := (stoneRepr B b : Set (StoneSpace B))
  map_inf' x y := by rw [OrderIso.map_inf]; rfl
  map_sup' x y := by rw [OrderIso.map_sup]; rfl
  map_bot' := by rw [OrderIso.map_bot]; rfl
  map_top' := by rw [OrderIso.map_top]; rfl

theorem points_injective : Function.Injective (points B) :=
  fun _ _ h => (stoneRepr B).injective (SetLike.coe_injective h)

theorem natural (g : ℕ → B) (h : BoundedLatticeHom B D) (t : DecisionTree Bool) :
    h (interpret g t) = interpret (h ∘ g) t := by
  induction t with
  | answer b => cases b <;> simp [interpret]
  | query _ _ _ l r => simp only [interpret, map_sup, map_inf, map_compl', l, r, Function.comp_apply]

noncomputable def messages (g : ℕ → B) (p : StoneSpace B) (i : ℕ) :=
  (points B (g i)).boolIndicator p

theorem continuous_messages (g : ℕ → B) : Continuous (messages g) :=
  continuous_pi fun i =>
    (continuous_boolIndicator_iff_isClopen _).mpr (stoneRepr B (g i)).isClopen

theorem point_iff (g : ℕ → B) (t : DecisionTree Bool) (p : StoneSpace B) :
    p ∈ points B (interpret g t) ↔ t.run (messages g p) = true := by
  induction t with
  | answer b => cases b <;> simp [interpret, run]
  | query i l r hl hr =>
    have bit : p ∈ points B (g i) ↔ messages g p i = true := Set.mem_iff_boolIndicator ..
    rw [interpret, map_sup, map_inf, map_inf, map_compl', run]
    change (p ∉ points B (g i) ∧ _ ∨ p ∈ points B (g i) ∧ _) ↔ _
    rw [hl, hr, bit]
    cases messages g p i <;> simp

/-- On fixed worlds, the Cantor interpretation detects every equation
that can be refuted by any Boolean interpretation. -/
theorem valid_iff (t u : DecisionTree Bool) :
    t.run = u.run ↔ ∀ (D : Type) [BooleanAlgebra D] (g : ℕ → D),
      interpret g t = interpret g u := by
  constructor
  · intro h D _ g
    apply points_injective
    ext p
    rw [point_iff, point_iff, h]
  · intro all
    funext x
    have result (d : DecisionTree Bool) : interpret x d = d.run x := by
      induction d with
      | answer b => cases b <;> rfl
      | query i l r hl hr =>
        cases h : x i <;> simp [interpret, run, h, hl, hr]
    exact (result t).symm.trans ((all Bool x).trans (result u))

def coord (i : ℕ) : Free := ⟨{x | x i = true}, bit_mem id i⟩

theorem coord_iff (d : DecisionTree Bool) (x : Stream) :
    x ∈ (interpret coord d).val ↔ d.run x = true := by
  induction d with
  | answer b => cases b <;> simp [interpret, run]
  | query i l r hl hr =>
    rw [interpret, run]
    change (¬ x i = true) ∧ x ∈ (interpret coord l).val ∨
      x i = true ∧ x ∈ (interpret coord r).val ↔ _
    rw [hl, hr]
    cases x i <;> simp

theorem presents (a : Free) : ∃ t, interpret coord t = a := by
  obtain ⟨t, h⟩ := Reports.mem_events_iff.mp a.2
  exact ⟨t, Subtype.ext (Set.ext fun x => (coord_iff t x).trans (h x).symm)⟩

noncomputable def evaluate (g : ℕ → B) (a : Free) : B :=
  interpret g (presents a).choose

theorem evaluates (g : ℕ → B) (a : Free) (p : StoneSpace B) :
    p ∈ points B (evaluate g a) ↔ messages g p ∈ a.val := by
  rw [evaluate, point_iff, ← coord_iff, (presents a).choose_spec]

noncomputable def extend (g : ℕ → B) : BoundedLatticeHom Free B where
  toFun := evaluate g
  map_bot' := by
    apply points_injective
    ext p
    rw [evaluates, map_bot]
    rfl
  map_top' := by
    apply points_injective
    ext p
    rw [evaluates, map_top]
    rfl
  map_inf' x y := by
    apply points_injective
    ext p
    rw [evaluates, map_inf]
    exact and_congr (evaluates g x p).symm (evaluates g y p).symm
  map_sup' x y := by
    apply points_injective
    ext p
    rw [evaluates, map_sup]
    exact or_congr (evaluates g x p).symm (evaluates g y p).symm

theorem extend_coord (g : ℕ → B) (i : ℕ) : extend g (coord i) = g i := by
  apply points_injective
  ext p
  exact (evaluates g (coord i) p).trans (Set.mem_iff_boolIndicator ..).symm

/-- Universal property. The concrete event interpretation is a free
Boolean algebra; maps out do not depend on a choice of decision tree. -/
theorem free (g : ℕ → B) :
    ∃! h : BoundedLatticeHom Free B, ∀ i, h (coord i) = g i := by
  refine ⟨extend g, extend_coord g, ?_⟩
  intro h agrees
  apply DFunLike.ext
  intro a
  obtain ⟨d,rfl⟩ := presents a
  rw [natural, natural, show h ∘ coord = g from funext agrees,
    show extend g ∘ coord = g from funext (extend_coord g)]

/-- Renaming a report by a *program* is substitution in this algebra. -/
theorem substitution (m : ℕ → DecisionTree Bool) (d : DecisionTree Bool) :
    extend (fun i => interpret coord (m i)) (interpret coord d) =
      interpret coord (relay m d) := by
  rw [natural, show extend (fun i => interpret coord (m i)) ∘ coord =
    (fun i => interpret coord (m i)) from funext (extend_coord _)]
  induction d with
  | answer b => cases b <;> rfl
  | query i l r hl hr =>
    apply Subtype.ext
    ext x
    rw [coord_iff, run_relay, run, interpret, hl, hr]
    change (x ∉ (interpret coord (m i)).val ∧ x ∈ (interpret coord (relay m l)).val ∨
      x ∈ (interpret coord (m i)).val ∧ x ∈ (interpret coord (relay m r)).val) ↔ _
    rw [coord_iff, coord_iff, coord_iff, run_relay, run_relay]
    unfold reports
    cases (m i).run x <;> simp

theorem countable_events {X : Type*} (m : X → Stream) : Countable (events m) := by
  let code := Σ k : ℕ, Set (Fin k → Bool)
  let meaning (c : code) := {x : X | depth c.1 (m x) ∈ c.2}
  have sub : (events m : Set (Set X)) ⊆ Set.range meaning := by
    intro A h
    obtain ⟨k, same⟩ := finite_event.mp h
    refine ⟨⟨k, (fun x => depth k (m x)) '' A⟩, ?_⟩
    ext x
    exact ⟨fun ⟨y,hy,e⟩ => (same y x e).mp hy, fun hx => ⟨x,hx,rfl⟩⟩
  have count : (events m : Set (Set X)).Countable :=
    (Set.countable_range meaning).mono sub
  exact count

theorem point_mem {g : ℕ → B} (onto : Function.Surjective g) (a : B) :
    points B a ∈ events (messages g) := by
  obtain ⟨i,rfl⟩ := onto a
  rw [show points B (g i) = {p | messages g p i = true} from
    Set.ext fun p => Set.mem_iff_boolIndicator ..]
  exact bit_mem _ _

noncomputable def representation {g : ℕ → B} (onto : Function.Surjective g) :
    B ≃o events (messages g) :=
  OrderIso.ofSurjective
    (show B ↪o events (messages g) from
      { toFun := fun a => ⟨points B a, point_mem onto a⟩
        inj' := fun _ _ h => points_injective (congrArg Subtype.val h)
        map_rel_iff' := OrderIso.le_iff_le (stoneRepr B) })
    (by
      intro A
      obtain ⟨t, h⟩ := mem_events_iff.mp A.2
      exact ⟨interpret g t, Subtype.ext (Set.ext fun p =>
        (point_iff g t p).trans (h p).symm)⟩)

/-- A countable alphabet of binary questions with finite interactions
realizes exactly the countable Boolean algebras. The worlds themselves
need not be countable. -/
theorem representation_iff (B : Type*) [BooleanAlgebra B] :
    Countable B ↔ ∃ m : StoneSpace B → Stream,
      Continuous m ∧ Nonempty (B ≃o events m) := by
  constructor
  · intro count
    obtain ⟨g,onto⟩ := exists_surjective_nat B
    exact ⟨messages g, continuous_messages g, ⟨representation onto⟩⟩
  · rintro ⟨m, _, ⟨iso⟩⟩
    let _ := countable_events m
    exact iso.injective.countable

theorem no_powerset {X : Type*} (m : X → Stream) :
    ¬ Nonempty (Set ℕ ≃o events m) := by
  rintro ⟨iso⟩
  let _ := countable_events m
  have count := iso.injective.countable
  obtain ⟨f,onto⟩ := exists_surjective_nat (Set ℕ)
  exact Function.cantor_surjective f onto

theorem refines_iff {g : ℕ → B} (onto : Function.Surjective g) :
    Refinable (messages g) ↔ IsGunky B :=
  (refinable_iff_gunky _).trans (isGunky_congr (representation onto)).symm

variable {X : Type*}

/-- Restrict static predicates to the reports a world can actually send. -/
def restrict (m : X → Stream) : BoundedLatticeHom Free (events m) where
  toFun A := ⟨m ⁻¹' A.val, by
    obtain ⟨n,h⟩ := finite_event.mp A.2
    exact finite_event.mpr ⟨n, fun x y e => h _ _ e⟩⟩
  map_bot' := rfl
  map_top' := rfl
  map_inf' _ _ := rfl
  map_sup' _ _ := rfl

theorem onto_restrict (m : X → Stream) : Function.Surjective (restrict m) := by
  intro A
  obtain ⟨d,h⟩ := mem_events_iff.mp A.2
  exact ⟨interpret coord d, Subtype.ext (Set.ext fun x =>
    (coord_iff d (m x)).trans (h x).symm)⟩

/-- A representation detects all static differences precisely when
every finite answer pattern is attainable. No surjectivity on complete
streams is required. -/
theorem faithful_iff (m : X → Stream) :
    Function.Injective (restrict m) ↔
      ∀ n, Function.Surjective (fun x => depth n (m x)) := by
  constructor
  · intro faithful n p
    by_contra miss
    let A : Free := ⟨{x | depth n x = p},
      finite_event.mpr ⟨n, fun _ _ h => iff_of_eq (congrArg (· = p) h)⟩⟩
    have empty : restrict m A = ⊥ := by
      exact Subtype.ext (Set.eq_empty_iff_forall_notMem.mpr (fun x h => miss ⟨x,h⟩))
    have impossible := faithful (empty.trans (map_bot (restrict m)).symm)
    have mem : splice p (fun _ => false) ∈ A.val := depth_splice _ _
    rw [impossible] at mem
    exact mem
  · intro full A B eq
    obtain ⟨k,hk⟩ := finite_event.mp A.2
    obtain ⟨n,hn⟩ := finite_event.mp B.2
    apply Subtype.ext
    ext x
    obtain ⟨y,hy⟩ := full (max k n) (depth (max k n) x)
    have here : m y ∈ A.val ↔ m y ∈ B.val :=
      Set.ext_iff.mp (congrArg Subtype.val eq) y
    exact (hk _ _ (congrArg (truncate (le_max_left k n)) hy)).symm.trans
      (here.trans (hn _ _ (congrArg (truncate (le_max_right k n)) hy)))

abbrev FiniteHistory := Σ n : ℕ, Fin n → Bool

def recorded (h : FiniteHistory) := splice h.2 (fun _ => false)

theorem finite_histories_suffice : Function.Injective (restrict recorded) :=
  (faithful_iff _).mpr fun n p => ⟨⟨n,p⟩, depth_splice p _⟩

theorem finite_histories_omit :
    ¬ ∃ h : FiniteHistory, recorded h = fun _ => true := by
  rintro ⟨⟨n,p⟩,e⟩
  have distant := congrFun e (0+n)
  exact Bool.false_ne_true ((splice_add p (fun _ => false) 0).symm.trans distant)

theorem compact_faithful [TopologicalSpace X] [CompactSpace X]
    {m : X → Stream} (hm : Continuous m) (all : Function.Injective (restrict m)) :
    Function.Surjective m := by
  intro p
  by_contra miss
  have closed : IsClosed (Set.range m) := (isCompact_range hm).isClosed
  have good : p ∈ (Set.range m)ᶜ := miss
  obtain ⟨n, avoid⟩ := exists_depth_subset closed.isOpen_compl good
  obtain ⟨x, hit⟩ := (faithful_iff _).mp all n (depth n p)
  exact avoid (m x) hit ⟨x,rfl⟩

theorem generated_iff (g : ℕ → B) (a : B) :
    a ∈ BooleanSubalgebra.closure (Set.range g) ↔ ∃ d, interpret g d = a := by
  constructor
  · intro h
    have inImage : a ∈ (⊤ : BooleanSubalgebra Free).map (extend g) := by
      refine (BooleanSubalgebra.closure_le.mpr ?_ :
        BooleanSubalgebra.closure (Set.range g) ≤
          (⊤ : BooleanSubalgebra Free).map (extend g)) h
      rintro _ ⟨i,rfl⟩
      exact ⟨coord i, BooleanSubalgebra.mem_top, extend_coord g i⟩
    obtain ⟨x, _, rfl⟩ := inImage
    obtain ⟨d,rfl⟩ := presents x
    exact ⟨d, by rw [natural, show extend g ∘ coord = g from funext (extend_coord g)]⟩
  · rintro ⟨d,rfl⟩
    induction d with
    | answer b =>
      cases b
      · exact BooleanSubalgebra.bot_mem
      · exact BooleanSubalgebra.top_mem
    | query i l r hl hr =>
      have mem : g i ∈ BooleanSubalgebra.closure (Set.range g) :=
        BooleanSubalgebra.subset_closure ⟨i,rfl⟩
      exact BooleanSubalgebra.sup_mem
        (BooleanSubalgebra.inf_mem (BooleanSubalgebra.compl_mem mem) hl)
        (BooleanSubalgebra.inf_mem mem hr)

theorem extend_derived (g : ℕ → B) (d : DecisionTree Bool) :
    extend g (interpret coord d) = interpret g d := by
  rw [natural, show extend g ∘ coord = g from funext (extend_coord g)]

/-- A change of carrier is possible exactly when no equation of the
source is broken. Generation makes the extension unique. The target
need not be generated by the translated questions. -/
theorem descent_iff {g : ℕ → B} (gen : BooleanSubalgebra.closure (Set.range g) = ⊤)
    (f : ℕ → D) :
    (∃! h : BoundedLatticeHom B D, ∀ i, h (g i) = f i) ↔
      ∀ p q, interpret g p = interpret g q → interpret f p = interpret f q := by
  constructor
  · rintro ⟨h, hg, _⟩ p q eq
    have e := congrArg h eq
    rwa [natural, natural, show h ∘ g = f from funext hg] at e
  · intro respect
    have onto (a : B) : ∃ x, extend g x = a := by
      obtain ⟨d,rfl⟩ := (generated_iff g a).mp (by rw [gen]; exact BooleanSubalgebra.mem_top)
      exact ⟨_,extend_derived g d⟩
    let pre (a : B) := (onto a).choose
    have sectionEq (a : B) : extend g (pre a) = a := (onto a).choose_spec
    let h (a : B) := extend f (pre a)
    have compute (x : Free) : h (extend g x) = extend f x := by
      have e := sectionEq (extend g x)
      unfold h
      generalize pre (extend g x) = y at e ⊢
      obtain ⟨p,rfl⟩ := presents y
      obtain ⟨q,rfl⟩ := presents x
      simp only [extend_derived] at e ⊢
      exact respect p q e
    let morphism : BoundedLatticeHom B D := {
      toFun := h
      map_bot' := by rw [← map_bot (extend g), compute, map_bot]
      map_top' := by rw [← map_top (extend g), compute, map_top]
      map_inf' := by
        intro a b
        obtain ⟨x,rfl⟩ := onto a
        obtain ⟨y,rfl⟩ := onto b
        rw [← map_inf, compute, compute, compute, map_inf]
      map_sup' := by
        intro a b
        obtain ⟨x,rfl⟩ := onto a
        obtain ⟨y,rfl⟩ := onto b
        rw [← map_sup, compute, compute, compute, map_sup] }
    refine ⟨morphism, fun i => ?_, fun k maps => ?_⟩
    · change h (g i) = f i
      rw [← extend_coord g i, compute, extend_coord]
    · apply DFunLike.ext
      intro a
      obtain ⟨x,rfl⟩ := onto a
      change k (extend g x) = h (extend g x)
      rw [compute]
      obtain ⟨d,rfl⟩ := presents x
      rw [extend_derived, extend_derived, natural, show k ∘ g = f from funext maps]

theorem source_collision :
    let same : ℕ → Bool := fun _ => true
    let split : ℕ → Bool := fun i => decide (i = 0)
    ¬ ∃ h : BoundedLatticeHom Bool Bool, ∀ i, h (same i) = split i := by
  rintro same split ⟨h,hh⟩
  exact Bool.false_ne_true ((hh 1).symm.trans (hh 0))

end Mettapedia.Logic.Metaphysics.Ultrainfinite.ReportAlgebra
