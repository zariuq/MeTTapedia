module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.BoundedMorphism
public import Mathlib.Logic.Relation
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Union

/-!
# Adjoining a fresh-name supply to a native structure

An allocation request provides an abstraction. Splits locate that request
inside a parallel term. An ordinary step keeps the supply fixed. An issue
step reserves a new atom and opens the abstraction, preserving its siblings.
The policy can admit several choices or select a representative.

The observations read the underlying process, retaining the current supply
when looking at its parts. Consequently a generated part of the old language
with no allocation constructors keeps all its forward types. Past modalities
can distinguish an allocation that enters it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic

universe u v

/-- The extra data of a name extension. A request at the root has a body
in a context extended by one atom. The policy may further limit issuance. -/
structure Allocation (Atom : Type u) (Term : Type v) where
  request : Term → (Atom → Term) → Prop
  parallel : Term → Term → Term
  support : Term → Finset Atom
  policy : Finset Atom → Atom → Prop
  rule : ℕ

namespace Allocation

variable {Atom : Type u} {Term : Type v} (A : Allocation Atom Term) (S : NativeStructure Term)

/-- Allocation may occur at a parallel component, even if the original
presentation of the whole does not exhibit that particular decomposition. -/
inductive Ready : Term → (Atom → Term) → Prop where
  | root {p k} (atRoot : A.request p k) : Ready p k
  | left {whole p q k} (parts : S.split whole .hashBag p q) (ready : Ready p k) :
      Ready whole (fun a => A.parallel (k a) q)
  | right {whole p q k} (parts : S.split whole .hashBag p q) (ready : Ready q k) :
      Ready whole (fun a => A.parallel p (k a))

variable [DecidableEq Atom]

/-- Every interleaving carries its own supply. -/
inductive Step : Finset Atom × Term → StepLabel → Finset Atom × Term → Prop where
  | ordinary {w p l q} (step : S.step p l q) : Step (w, p) l (w, q)
  | issue {w p l k a} (ready : A.Ready S p k) (fresh : a ∉ w)
      (chosen : A.policy w a) (label : l = .any ∨ l = .rule A.rule) :
      Step (w, p) l (insert a w, k a)

/-- Look at one process in its world. All of its subterms are observed in
that same world. Counts distinguish outcomes with different reservations. -/
def running : NativeStructure (Finset Atom × Term) where
  step := A.Step S
  built x c xs := ∃ parts, S.built x.2 c parts ∧ xs = parts.map (Prod.mk x.1)
  split x k p q := S.split x.2 k p.2 q.2 ∧ p.1 = x.1 ∧ q.1 = x.1
  empty x k := S.empty x.2 k
  single x k p := S.single x.2 k p.2 ∧ p.1 = x.1
  body x p := S.body x.2 p.2 ∧ p.1 = x.1
  multiBody x n p := S.multiBody x.2 n p.2 ∧ p.1 = x.1
  bound x i := S.bound x.2 i
  typed x τ := S.typed x.2 τ
  named x t := S.named x.2 t
  same x y := x.1 = y.1 ∧ S.same x.2 y.2
  apply x y := (x.1 ∪ y.1, S.apply x.2 y.2)
  inRelation x r := S.inRelation x.2 r

/-- Support conditions on the generators. -/
structure Supported : Prop where
  ordinary : ∀ {p l q}, S.step p l q → A.support q ⊆ A.support p
  parts : ∀ {whole p q}, S.split whole .hashBag p q → A.support p ∪ A.support q ⊆ A.support whole
  parallel : ∀ p q, A.support (A.parallel p q) ⊆ A.support p ∪ A.support q
  request : ∀ {p k}, A.request p k → ∀ a, A.support (k a) ⊆ insert a (A.support p)

variable {A S}

/-- An issue nested below any number of parallel frames introduces
at most its own chosen atom. -/
theorem Ready.support (h : A.Supported S) {p : Term} {k : Atom → Term} (ready : A.Ready S p k)
    (a : Atom) : A.support (k a) ⊆ insert a (A.support p) := by
  induction ready with
  | root atRoot => exact h.request atRoot a
  | left parts _ ih =>
    intro x hx
    rcases Finset.mem_union.mp (h.parallel _ _ hx) with left | right
    · rcases Finset.mem_insert.mp (ih left) with rfl | old
      · exact Finset.mem_insert_self ..
      · exact Finset.mem_insert_of_mem (h.parts parts (Finset.mem_union_left _ old))
    · exact Finset.mem_insert_of_mem (h.parts parts (Finset.mem_union_right _ right))
  | right parts _ ih =>
    intro x hx
    rcases Finset.mem_union.mp (h.parallel _ _ hx) with left | right
    · exact Finset.mem_insert_of_mem (h.parts parts (Finset.mem_union_left _ left))
    · rcases Finset.mem_insert.mp (ih right) with rfl | old
      · exact Finset.mem_insert_self ..
      · exact Finset.mem_insert_of_mem (h.parts parts (Finset.mem_union_right _ old))

/-- If the initial world reserves every live handle, no step can
silently introduce a private handle or make a reserved one available. -/
theorem Step.reservations (h : A.Supported S) {x y : Finset Atom × Term} {l : StepLabel}
    (step : A.Step S x l y) (held : A.support x.2 ⊆ x.1) :
    x.1 ⊆ y.1 ∧ A.support y.2 ⊆ y.1 := by
  cases step with
  | ordinary edge => exact ⟨le_rfl, (h.ordinary edge).trans held⟩
  | @issue w p _ k a ready _ _ _ =>
    exact ⟨Finset.subset_insert .., (ready.support h a).trans (Finset.insert_subset_insert a held)⟩

variable {Old : Term → Prop}

omit [DecidableEq Atom] in
/-- Only the root condition has to be checked on the old part. Closure
under splits then excludes requests in every parallel subcontext. -/
theorem Ready.outside (generated : S.Generated Old)
    (noRoot : ∀ {p k}, Old p → ¬ A.request p k)
    {p : Term} {k : Atom → Term} (ready : A.Ready S p k) : ¬ Old p := by
  induction ready with
  | root atRoot => exact fun old => noRoot old atRoot
  | left parts _ ih => exact fun old => ih (generated.split old parts).1
  | right parts _ ih => exact fun old => ih (generated.split old parts).2

/-- Step reflection on the old part includes exact preservation of the
world. A new rule may enter this part from outside. -/
theorem step_from_old (generated : S.Generated Old)
    (noRoot : ∀ {p k}, Old p → ¬ A.request p k)
    {w : Finset Atom} {p : Term} {l : StepLabel} {target : Finset Atom × Term}
    (old : Old p) :
    A.Step S (w, p) l target ↔ target.1 = w ∧ S.step p l target.2 := by
  constructor
  · intro step
    cases step with
    | ordinary edge => exact ⟨rfl, edge⟩
    | issue ready _ _ _ => exact (ready.outside generated noRoot old).elim
  · rcases target with ⟨w', q⟩
    rintro ⟨rfl, edge⟩
    exact .ordinary edge

/-- The same generated old process can be observed at any fixed world.
All structural witnesses carry that world, including both sides of a
split and every argument of a constructor. -/
def oldAt (generated : S.Generated Old) (noRoot : ∀ {p k}, Old p → ¬ A.request p k)
    (w : Finset Atom) : BoundedMorphism (NativeStructure.restrict generated) (A.running S) where
  map p := (w, p.val)
  step _ h := .ordinary h
  built {x c xs} h := by
    refine ⟨xs.map Subtype.val, h, ?_⟩
    rw [List.map_map]
    rfl
  split h := ⟨h, rfl, rfl⟩
  empty h := h
  single h := ⟨h, rfl⟩
  body h := ⟨h, rfl⟩
  multiBody h := ⟨h, rfl⟩
  bound h := h
  typed h := h
  named h := h
  inRelation h := h
  stepBack {x l target} own step := by
    obtain ⟨world, edge⟩ := (step_from_old generated noRoot x.property).mp step
    exact ⟨⟨target.2, generated.step own x.property edge⟩, edge, Prod.ext world.symm rfl⟩
  builtBack {x c xs} h := by
    obtain ⟨parts, built, rfl⟩ := h
    obtain ⟨sub, holds, rfl⟩ := generated.inclusion.builtBack (element := x) built
    refine ⟨sub, holds, ?_⟩
    rw [List.map_map]
    rfl
  splitBack {x k p q} h := by
    obtain ⟨split, left, right⟩ := h
    obtain ⟨hp, hq⟩ := generated.split x.property split
    exact ⟨⟨p.2, hp⟩, ⟨q.2, hq⟩, split, Prod.ext left.symm rfl, Prod.ext right.symm rfl⟩
  emptyBack h := h
  singleBack {x k p} h := by
    obtain ⟨single, world⟩ := h
    exact ⟨⟨p.2, generated.single x.property single⟩, single, Prod.ext world.symm rfl⟩
  bodyBack {x p} h := by
    obtain ⟨body, world⟩ := h
    exact ⟨⟨p.2, generated.body x.property body⟩, body, Prod.ext world.symm rfl⟩
  multiBodyBack {x n p} h := by
    obtain ⟨multi, world⟩ := h
    exact ⟨⟨p.2, generated.multiBody x.property multi⟩, multi, Prod.ext world.symm rfl⟩
  boundBack h := h
  typedBack h := h
  namedBack h := h
  inRelationBack h := h
  sameIff _ _ := ⟨fun h => ⟨rfl, h⟩, And.right⟩

/-- **Conservativity for every closed forward formula**, including
counting, spatial separation and alternating least and greatest fixed
points. The proof is independent of the allocator's choice policy. -/
theorem forward_iff (generated : S.Generated Old) (noRoot : ∀ {p k}, Old p → ¬ A.request p k)
    (w : Finset Atom) {p : Term} (old : Old p) (φ : Formula 0) (forward : φ.forward = true) :
    S.sat Env.closed φ p ↔ (A.running S).sat Env.closed φ (w, p) :=
  (generated.inclusion.sat_iff φ forward (BoundedMorphism.envPreimage_closed _) ⟨p, old⟩).symm.trans
    ((oldAt generated noRoot w).sat_iff φ forward (BoundedMorphism.envPreimage_closed _) ⟨p, old⟩)

/-- A reservation made along a computation remains unavailable thereafter. -/
theorem reachable_reservations (h : A.Supported S) {x y : Finset Atom × Term}
    (steps : Relation.ReflTransGen (fun u v => ∃ l, A.Step S u l v) x y)
    (held : A.support x.2 ⊆ x.1) : x.1 ⊆ y.1 ∧ A.support y.2 ⊆ y.1 := by
  induction steps with
  | refl => exact ⟨le_rfl, held⟩
  | tail _ edge ih =>
    obtain ⟨l, step⟩ := edge
    obtain ⟨monotone, supported⟩ := step.reservations h ih.2
    exact ⟨ih.1.trans monotone, supported⟩

/-- A policy stable under unrelated reservations still admits the same
two distinct choices in either order. The common endpoint has the same
body on each side and exactly the same world. -/
theorem issue_square (realizes : ∀ p q, S.split (A.parallel p q) .hashBag p q)
    (stable : ∀ w a b, A.policy w a → A.policy w b → a ≠ b → A.policy (insert b w) a)
    {w : Finset Atom} {p q : Term} {f g : Atom → Term} {a b : Atom}
    (left : A.Ready S p f) (right : A.Ready S q g)
    (freeA : a ∉ w) (freeB : b ∉ w) (distinct : a ≠ b)
    (pickA : A.policy w a) (pickB : A.policy w b) :
    let start := (w, A.parallel p q)
    let afterA := (insert a w, A.parallel (f a) q)
    let afterB := (insert b w, A.parallel p (g b))
    let finish := (insert a (insert b w), A.parallel (f a) (g b))
    A.Step S start .any afterA ∧ A.Step S afterA .any finish ∧
    A.Step S start .any afterB ∧ A.Step S afterB .any finish := by
  refine ⟨.issue (.left (realizes p q) left) freeA pickA (.inl rfl), ?_,
    .issue (.right (realizes p q) right) freeB pickB (.inl rfl), ?_⟩
  · rw [Finset.insert_comm]
    exact .issue (.right (realizes (f a) q) right) (by simp [Ne.symm distinct, freeB])
      (stable w b a pickB pickA (Ne.symm distinct)) (.inl rfl)
  · exact .issue (.left (realizes p (g b)) left) (by simp [distinct, freeA])
      (stable w a b pickA pickB distinct) (.inl rfl)

/-- A predecessor query can detect a new route *into* an old process.
The forward theorem has no such backwards conclusion. -/
theorem incoming_issue {w : Finset Atom} {p : Term} {k : Atom → Term} {a : Atom}
    (ready : A.Ready S p k) (fresh : a ∉ w) (pick : A.policy w a)
    (source : ∀ q, ¬ S.step q .any (k a)) :
    ¬ S.sat Env.closed (.sometimeBefore .any .top) (k a) ∧
    (A.running S).sat Env.closed (.sometimeBefore .any .top) (insert a w, k a) := by
  simp only [NativeStructure.sat]
  exact ⟨fun ⟨q, edge, _⟩ => source q edge,
    ⟨(w,p), Step.issue ready fresh pick (.inl rfl), trivial⟩⟩

/-- Even equal bodies give different outcomes when there are two
admissible choices and the observation distinguishes reservations. -/
theorem two_choices {w : Finset Atom} {p : Term} {k : Atom → Term} {a b : Atom}
    (ready : A.Ready S p k) (freeA : a ∉ w) (freeB : b ∉ w) (distinct : a ≠ b)
    (pickA : A.policy w a) (pickB : A.policy w b) :
    (A.running S).sat Env.closed (.atLeast 2 .forward .any .top) (w, p) := by
  simp only [NativeStructure.sat, NativeStructure.stepIn]
  let first := (insert a w, k a)
  let second := (insert b w, k b)
  refine ⟨[first, second], rfl, ?_, ?_⟩
  · simp only [List.pairwise_cons, List.mem_singleton, List.not_mem_nil, false_implies, implies_true,
      List.Pairwise.nil, and_true, forall_eq]
    intro same
    have eq : insert a w = insert b w := same.1
    have mem : a ∈ insert b w := eq ▸ (Finset.mem_insert_self a w)
    exact (Finset.mem_insert.mp mem).elim distinct freeA
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact ⟨Step.issue ready freeA pickA (.inl rfl), trivial⟩
    · exact ⟨Step.issue ready freeB pickB (.inl rfl), trivial⟩

end Allocation

end Mettapedia.OSLF.NativeTypes.GeneratedLogic
