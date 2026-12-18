module

public import Mettapedia.GSLT.Compilation.Correctness.ReceivingEvidenceInd

/-!
# Several uses of one bag, related by one lift

A bag can be matched several times, by several rules or by several copies of one premise. All
uses read the same positions, so their receiving words must follow one common bijection of
positions. Relating each use on its own forgets this: three uses can agree pairwise and still
have no common bijection (`three_uses`).

The receiving evidence is therefore the whole list of uses of the carrier, related along an
interpretation when one label-preserving bijection carries every use (`bagUses`). This is the
relation decided by `joint` (`rel_iff_joint`). It is a lax functor into relations, and every
related pair is cocartesian (`bagUses_cocartesian`): decorating each position with its column
in every use turns a common bijection into a permutation of decorated labels (`marked_all`), and
permutations compose and cancel. When labels are distinct on the bag, the bijection is unique,
so a single bijection serves all uses automatically (`lift_unique`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReceivingBundles

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (LaxRelFunctor IndDiagram)
open Mettapedia.GSLT.Compilation.Correctness.CollectionSelections
open Mettapedia.GSLT.Compilation.Correctness.CollectionSelections.Placement
open Mettapedia.GSLT.Compilation.Correctness.CollectionSelections.Placement.Bag
open Mettapedia.GSLT.Compilation.Correctness.ReceivingEvidence.Ind (Labels Readable)

variable {p : Pool}

/-- The reading of a proof word. -/
noncomputable def steps (x : Readable p) : List Split := Classical.choose x.reads

theorem steps_spec (x : Readable p) :
    (align .hashBag x.closed x.fields p).finish x.word = some (steps x) :=
  Classical.choose_spec x.reads

/-- The closure and fields a use is read against. -/
def shape (x : Readable p) : Bool × List Field := (x.closed, x.fields)

/-- Each position decorated with its column in every use. -/
def markAll {α : Type} (x : ℕ → α) (ass : List (List Split)) (a : ℕ) :
    α × List (List (Bool × Bool)) :=
  (x a, ass.map fun as => column as a)

/-- Every use is carried along one bijection of positions. -/
def Follow (i : ℕ → ℕ) (xs ys : List (Readable p)) : Prop :=
  List.Forall₂ (fun x y => (rename i).translate .hashBag x.closed x.fields p x.word = some y.word)
    xs ys

/-- **A common bijection is a permutation of decorated labels.** -/
theorem marked_all {α β : Type} {x : ℕ → α} {y : ℕ → β} {f : α → β} {i : ℕ → ℕ} :
    ∀ (xs ys : List (Readable p)), xs.map shape = ys.map shape →
      (Lift p p (markAll x (xs.map steps)) (markAll y (ys.map steps)) (Prod.map f id) i ↔
        Lift p p x y f i ∧ Follow i xs ys)
  | [], [], _ => by
    constructor
    · rintro ⟨bij, val⟩
      exact ⟨⟨bij, fun a ha => congrArg Prod.fst (val a ha)⟩, .nil⟩
    · rintro ⟨⟨bij, val⟩, -⟩
      exact ⟨bij, fun a ha => Prod.ext (val a ha) rfl⟩
  | [], _ :: _, h => absurd h (by simp)
  | _ :: _, [], h => absurd h (by simp)
  | x₀ :: xs, y₀ :: ys, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨heads, tails⟩ := h
    obtain ⟨hc, hf⟩ := Prod.mk.inj heads
    have ih := marked_all (x := x) (y := y) (f := f) (i := i) xs ys tails
    have src := steps_spec x₀
    have dst : (align .hashBag x₀.closed x₀.fields p).finish y₀.word = some (steps y₀) := by
      rw [hc, hf]
      exact steps_spec y₀
    have one := marked_iff (x := x) (y := y) (f := f) (i := i) src dst
    constructor
    · rintro ⟨bij, val⟩
      have l₀ : Lift p p (mark x (steps x₀)) (mark y (steps y₀)) (Prod.map f id) i := by
        refine ⟨bij, fun a ha => ?_⟩
        have e := val a ha
        simp only [markAll, List.map_cons, Prod.map, Prod.mk.injEq, id_eq, List.cons.injEq] at e
        exact Prod.ext e.1 e.2.1
      have lr : Lift p p (markAll x (xs.map steps)) (markAll y (ys.map steps))
          (Prod.map f id) i := by
        refine ⟨bij, fun a ha => ?_⟩
        have e := val a ha
        simp only [markAll, List.map_cons, Prod.map, Prod.mk.injEq, id_eq, List.cons.injEq] at e
        exact Prod.ext e.1 e.2.2
      obtain ⟨l, t₀⟩ := one.mp l₀
      obtain ⟨-, tr⟩ := ih.mp lr
      exact ⟨l, .cons t₀ tr⟩
    · rintro ⟨l, follow⟩
      cases follow with
      | cons t₀ tr =>
        have l₀ := one.mpr ⟨l, t₀⟩
        have lr := ih.mpr ⟨l, tr⟩
        refine ⟨l.positions, fun a ha => ?_⟩
        have e₀ := l₀.value a ha
        have er := lr.value a ha
        simp only [markAll, mark, List.map_cons, Prod.map, Prod.mk.injEq] at e₀ er ⊢
        exact ⟨e₀.1, congrArg₂ List.cons e₀.2 er.2⟩

theorem translate_rename_comp {α β : Type} {x : ℕ → α} {y : ℕ → β} {f : α → β}
    {i j : ℕ → ℕ} {q : Pool} (l : Lift p q x y f i) {c : Bool} {fs : List Field}
    {ds es ws : Word} (h₁ : (rename i).translate .hashBag c fs p ds = some es)
    (h₂ : (rename j).translate .hashBag c fs q es = some ws) :
    (rename (j ∘ i)).translate .hashBag c fs p ds = some ws := by
  have composite : rename (j ∘ i) = (rename i).thenPlace (rename j) := by
    simp [rename, thenPlace, Placement.pool]
  rw [composite, translate_comp l.fits, l.pool, h₁, Option.bind_some, h₂]

theorem follow_id (xs : List (Readable p)) : Follow id xs xs :=
  List.forall₂_same.mpr fun x _ => translate_identity (steps_spec x)

theorem follow_comp {α β : Type} {x : ℕ → α} {y : ℕ → β} {f : α → β} {i j : ℕ → ℕ}
    (l : Lift p p x y f i) {xs ys zs : List (Readable p)} (hs : xs.map shape = ys.map shape)
    (h₁ : Follow i xs ys) (h₂ : Follow j ys zs) : Follow (j ∘ i) xs zs := by
  induction h₁ generalizing zs with
  | nil =>
    cases h₂
    exact .nil
  | @cons x₀ y₀ xs ys a _ ih =>
    cases h₂ with
    | cons b bs =>
      simp only [List.map_cons, List.cons.injEq] at hs
      obtain ⟨hc, hf⟩ := Prod.mk.inj hs.1
      refine .cons (translate_rename_comp l a ?_) (ih hs.2 bs)
      rw [hc, hf]
      exact b

/-- **All uses of one bag, related by one bijection of positions.** -/
def bagUses (p : Pool) : LaxRelFunctor.{0} (Labels p) where
  obj _ := List (Readable p)
  rel {S T} f xs ys :=
    xs.map shape = ys.map shape ∧ ∃ i, Lift p p S.label T.label f i ∧ Follow i xs ys
  rel_id _ xs := ⟨rfl, id, ⟨Set.bijOn_id _, fun _ _ => rfl⟩, follow_id xs⟩
  rel_comp := by
    intro S T U f g xs ys zs h k
    obtain ⟨s₁, i, li, fi⟩ := h
    obtain ⟨s₂, j, lj, fj⟩ := k
    exact ⟨s₁.trans s₂, j ∘ i, li.comp lj, follow_comp li s₁ fi fj⟩

/-- **Every related bundle is cocartesian.** -/
theorem bagUses_cocartesian {S T : Labels p} (f : S ⟶ T) (xs ys : List (Readable p))
    (h : (bagUses p).rel f xs ys) : (bagUses p).Cocartesian f xs ys := by
  intro U g zs hz
  obtain ⟨s₁, i, li, fi⟩ := h
  obtain ⟨s₂, n, ln, fn⟩ := hz
  have m₁ := (marked_all xs ys s₁).mpr ⟨li, fi⟩
  have m₂ := (marked_all xs zs s₂).mpr ⟨ln, fn⟩
  have perm₁ := lift_iff.mp ⟨i, m₁⟩
  have perm₂ := lift_iff.mp ⟨n, m₂⟩
  have perm : ((positions p).map (Prod.map g id ∘ markAll T.label (ys.map steps))).Perm
      ((positions p).map (markAll U.label (zs.map steps))) := by
    have moved := perm₁.map (Prod.map g id)
    rw [List.map_map, List.map_map] at moved
    exact moved.symm.trans perm₂
  obtain ⟨j, mj⟩ := lift_iff.mpr perm
  have s₃ : ys.map shape = zs.map shape := s₁.symm.trans s₂
  obtain ⟨lj, fj⟩ := (marked_all ys zs s₃).mp mj
  exact ⟨s₃, j, lj, fj⟩

/-- Every presentation of bundles of uses is cocartesian. -/
theorem bagUses_presentation_cocartesian {X : IndDiagram (Labels p)}
    (P : (bagUses p).Presentation X) : P.Cocartesian :=
  fun u x => bagUses_cocartesian _ x _ (P.rel_step u x)

/-- The uses as w10's `Use` records. -/
def uses (xs ys : List (Readable p)) : List Use :=
  List.zipWith (fun x y => ⟨x.closed, x.fields, x.word, y.word⟩) xs ys

theorem follow_iff (i : ℕ → ℕ) : ∀ {xs ys : List (Readable p)}, xs.length = ys.length →
    (Follow i xs ys ↔ ∀ u ∈ uses xs ys, u.follows p i)
  | [], [], _ => by simp [Follow, uses]
  | [], _ :: _, h => absurd h (by simp)
  | _ :: _, [], h => absurd h (by simp)
  | x₀ :: xs, y₀ :: ys, h => by
    have rest := follow_iff i (xs := xs) (ys := ys) (by simpa using h)
    simp only [Follow, List.forall₂_cons, uses, List.zipWith_cons_cons, List.mem_cons,
      forall_eq_or_imp] at rest ⊢
    rw [rest]
    rfl

/-- **The bundle relation is the one decided by `joint`.** -/
theorem rel_iff_joint {S T : Labels p} [DecidableEq T.Value] (f : S ⟶ T)
    (xs ys : List (Readable p)) :
    (bagUses p).rel f xs ys ↔
      xs.map shape = ys.map shape ∧ joint p p S.label T.label f (uses xs ys) := by
  change (xs.map shape = ys.map shape ∧ ∃ i, Lift p p S.label T.label f i ∧ Follow i xs ys) ↔ _
  constructor
  · rintro ⟨s, i, l, h⟩
    have len : xs.length = ys.length := by simpa using congrArg List.length s
    exact ⟨s, (joint_iff _).mpr ⟨i, l, (follow_iff i len).mp h⟩⟩
  · rintro ⟨s, h⟩
    have len : xs.length = ys.length := by simpa using congrArg List.length s
    obtain ⟨i, l, all⟩ := (joint_iff _).mp h
    exact ⟨s, i, l, (follow_iff i len).mpr all⟩

section Contrast

open Mettapedia.GSLT.Compilation.Correctness.ReceivingEvidence.Ind (bagWords)
open Mettapedia.GSLT.Compilation.Correctness.ReceivingEvidence.Ind.BagExamples

/-- **Bundles keep the joint choice that the product forgets.** Two uses of the bag with two
equal members both select the first copy. The product of the single-use relations lets the
identity send them to different copies; the bundle, with one bijection for both uses, does
not. -/
theorem bundle_not_componentwise :
    ((bagWords two).prod (bagWords two)).rel (𝟙 equal) (selectFirst, selectFirst)
        (selectFirst, selectSecond) ∧
      ¬ (bagUses two).rel (𝟙 equal) [selectFirst, selectFirst] [selectFirst, selectSecond] := by
  refine ⟨⟨(bagWords two).rel_id equal selectFirst, identity_exchanges_copies.1⟩, ?_⟩
  rintro ⟨-, i, -, follow⟩
  cases follow with
  | cons first rest =>
    cases rest with
    | cons second _ =>
      have same := first.symm.trans second
      simp [selectFirst, selectSecond] at same

end Contrast

/-- **With labels distinct on the bag the bijection is unique,** so one bijection serves all uses
of the bag automatically. -/
theorem lift_unique {α β : Type} {x : ℕ → α} {y : ℕ → β} {f : α → β} {i j : ℕ → ℕ}
    (distinct : Set.InjOn y (↑p)) (l : Lift p p x y f i) (l' : Lift p p x y f j) :
    ∀ a ∈ p, i a = j a := fun a ha =>
  distinct (l.positions.mapsTo ha) (l'.positions.mapsTo ha)
    ((l.value a ha).trans (l'.value a ha).symm)

end Mettapedia.GSLT.Compilation.Correctness.ReceivingBundles
