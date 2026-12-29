module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.Semantics

/-!
# Reusing a plain modal decider when labels determine the whole relation

Some observations can name every ordinary step or no step at all.
Syntactic labels can have this property modulo equations even when
their witnesses differ. Keep the labels in the original semantics and
compile the questions to plain ones. The transformation works under
nested fixed points, counts of distinct targets and spatial observations.

The region of validity must contain the terms visited by the tested
observations. No claim is made for a predecessor, an external context
or a binder body outside that region.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.LabelReduction

open Mettapedia.OSLF.MeTTaIL.Syntax

universe u

/-- All observations except steps are shared. The projection property
is required only on the indicated region and for the term's own steps. -/
structure Region (X : Type u) (allowed : StepLabel → Bool) where
  base : NativeStructure X
  step : X → StepLabel → X → Prop
  inside : X → Prop
  projection : ∀ ⦃x l y⦄, inside x → l.isContext = false →
    (step x l y ↔ allowed l = true ∧ base.step x .any y)
  next : ∀ ⦃x y⦄, inside x → base.step x .any y → inside y
  parts : ∀ ⦃x k y z⦄, inside x → base.split x k y z → inside y ∧ inside z
  member : ∀ ⦃x k y⦄, inside x → base.single x k y → inside y
  fields : ∀ ⦃x c ys⦄, inside x → base.built x c ys → ∀ y ∈ ys, inside y

namespace Region

variable {X : Type u} {a : StepLabel → Bool} (D : Region X a)

def enriched : NativeStructure X := {D.base with step := D.step}

def Agree {n : ℕ} (e e' : Env X n) :=
  ∀ i, ∀ x, D.inside x → (x ∈ e i ↔ x ∈ e' i)

def Reads {n : ℕ} (p q : Formula n) : Prop :=
  ∀ ⦃e e' : Env X n⦄, D.Agree e e' → ∀ ⦃x⦄, D.inside x →
    (D.enriched.sat e p x ↔ D.base.sat e' q x)

def ReadsList {n : ℕ} (ps qs : Formulas n) : Prop :=
  ∀ ⦃e e' : Env X n⦄, D.Agree e e' → ∀ ⦃xs⦄, (∀ x ∈ xs, D.inside x) →
    (D.enriched.satAll e ps xs ↔ D.base.satAll e' qs xs) ∧
    (D.enriched.satSome e ps xs ↔ D.base.satSome e' qs xs)

variable {D} {n : ℕ} {p q : Formula n} {l : StepLabel}

theorem Agree.push {e e' : Env X n} (agree : D.Agree e e') {s t : Set X}
    (same : ∀ x, D.inside x → (x ∈ s ↔ x ∈ t)) : D.Agree (e.extend s) (e'.extend t) := by
  intro i
  exact Fin.cases same (fun j => agree j) i

theorem Reads.mu {p q : Formula (n+1)} (h : D.Reads p q) : D.Reads (.mu p) (.mu q) := by
  intro e e' agree x hx
  simp only [NativeStructure.sat]
  constructor
  · intro least closed pre
    have same := agree.push (s := {y | D.inside y → y ∈ closed}) (t := closed)
      (by intro y hy; simp [hy])
    exact least _ (fun y holds hy => pre y ((h same hy).mp holds)) hx
  · intro least closed pre
    have same := agree.push (s := closed) (t := {y | D.inside y → y ∈ closed})
      (by intro y hy; simp [hy])
    exact least _ (fun y holds hy => pre y ((h same hy).mpr holds)) hx

theorem Reads.nu {p q : Formula (n+1)} (h : D.Reads p q) : D.Reads (.nu p) (.nu q) := by
  intro e e' agree x hx
  simp only [NativeStructure.sat]
  constructor
  · rintro ⟨inv, member, post⟩
    have same := agree.push (s := inv) (t := {y | D.inside y ∧ y ∈ inv}) (by intro y hy; simp [hy])
    exact ⟨{y | D.inside y ∧ y ∈ inv}, ⟨hx, member⟩, fun y here => (h same here.1).mp (post y here.2)⟩
  · rintro ⟨inv, member, post⟩
    have same := agree.push (t := inv) (s := {y | D.inside y ∧ y ∈ inv}) (by intro y hy; simp [hy])
    exact ⟨{y | D.inside y ∧ y ∈ inv}, ⟨hx, member⟩, fun y here => (h same here.1).mpr (post y here.2)⟩

theorem Reads.possibly (h : D.Reads p q) (own : l.isContext = false) :
    D.Reads (.possibly l p) (if a l then .possibly .any q else .bot) := by
  intro e e' agree x hx
  split
  · rename_i ok
    simp only [NativeStructure.sat]
    constructor
    · rintro ⟨y, edge, holds⟩
      have step := ((D.projection hx own).mp edge).2
      exact ⟨y, step, (h agree (D.next hx step)).mp holds⟩
    · rintro ⟨y, edge, holds⟩
      exact ⟨y, (D.projection hx own).mpr ⟨ok, edge⟩, (h agree (D.next hx edge)).mpr holds⟩
  · rename_i no
    simp [enriched, NativeStructure.sat, D.projection hx own, no]

theorem Reads.necessarily (h : D.Reads p q) (own : l.isContext = false) :
    D.Reads (.necessarily l p) (if a l then .necessarily .any q else .top) := by
  intro e e' agree x hx
  split
  · rename_i ok
    simp only [NativeStructure.sat]
    constructor
    · intro all y edge
      exact (h agree (D.next hx edge)).mp (all y ((D.projection hx own).mpr ⟨ok,edge⟩))
    · intro all y edge
      have step := ((D.projection hx own).mp edge).2
      exact (h agree (D.next hx step)).mpr (all y step)
  · rename_i no
    simp [enriched, NativeStructure.sat, D.projection hx own, no]

theorem Reads.atLeast (h : D.Reads p q) (own : l.isContext = false) (k : ℕ) :
    D.Reads (.atLeast k .forward l p) (.atLeast k .forward .any (if a l then q else .bot)) := by
  intro e e' agree x hx
  simp only [NativeStructure.sat, NativeStructure.stepIn]
  apply NativeStructure.AtLeast.congr (S := D.base)
  intro y
  change D.step x l y ∧ D.enriched.sat e p y ↔ _
  rw [D.projection hx own]
  by_cases edge : D.base.step x .any y
  · rw [h agree (D.next hx edge)]
    split <;> simp_all [NativeStructure.sat]
  · simp [edge]

theorem Reads.allButFewer (h : D.Reads p q) (own : l.isContext = false) (k : ℕ) :
    D.Reads (.allButFewer k .forward l p) (.allButFewer k .forward .any (if a l then q else .top)) := by
  intro e e' agree x hx
  simp only [NativeStructure.sat, NativeStructure.stepIn]
  apply not_congr
  apply NativeStructure.AtLeast.congr (S := D.base)
  intro y
  change D.step x l y ∧ ¬ D.enriched.sat e p y ↔ _
  rw [D.projection hx own]
  by_cases edge : D.base.step x .any y
  · rw [h agree (D.next hx edge)]
    split <;> simp_all [NativeStructure.sat]
  · simp [edge]

theorem Reads.split {r t : Formula n} (left : D.Reads p q) (right : D.Reads r t) (k : CollType) :
    D.Reads (.split k p r) (.split k q t) := by
  intro e e' agree x hx
  simp only [NativeStructure.sat]
  constructor
  · rintro ⟨y, z, parts, first, last⟩
    obtain ⟨hy, hz⟩ := D.parts hx parts
    exact ⟨y, z, parts, (left agree hy).mp first, (right agree hz).mp last⟩
  · rintro ⟨y, z, parts, first, last⟩
    obtain ⟨hy, hz⟩ := D.parts hx parts
    exact ⟨y, z, parts, (left agree hy).mpr first, (right agree hz).mpr last⟩

theorem Reads.everySplit {r t : Formula n} (left : D.Reads p q) (right : D.Reads r t) (k : CollType) :
    D.Reads (.everySplit k p r) (.everySplit k q t) := by
  intro e e' agree x hx
  simp only [NativeStructure.sat]
  constructor <;> intro all y z parts
  · obtain ⟨hy, hz⟩ := D.parts hx parts
    exact (or_congr (left agree hy) (right agree hz)).mp (all y z parts)
  · obtain ⟨hy, hz⟩ := D.parts hx parts
    exact (or_congr (left agree hy) (right agree hz)).mpr (all y z parts)

theorem Reads.single (h : D.Reads p q) (k : CollType) :
    D.Reads (.single k p) (.single k q) := by
  intro e e' agree x hx
  simp only [NativeStructure.sat]
  constructor
  · rintro ⟨y, member, holds⟩
    exact ⟨y, member, (h agree (D.member hx member)).mp holds⟩
  · rintro ⟨y, member, holds⟩
    exact ⟨y, member, (h agree (D.member hx member)).mpr holds⟩

theorem Reads.everySingle (h : D.Reads p q) (k : CollType) :
    D.Reads (.everySingle k p) (.everySingle k q) := by
  intro e e' agree x hx
  simp only [NativeStructure.sat]
  exact ⟨fun all y member => (h agree (D.member hx member)).mp (all y member),
    fun all y member => (h agree (D.member hx member)).mpr (all y member)⟩

variable {ps qs : Formulas n}

theorem ReadsList.built (h : D.ReadsList ps qs) (c : String) :
    D.Reads (.built c ps) (.built c qs) := by
  intro e e' agree x hx
  simp only [NativeStructure.sat]
  constructor
  · rintro ⟨ys, shape, holds⟩
    exact ⟨ys, shape, (h agree (D.fields hx shape)).1.mp holds⟩
  · rintro ⟨ys, shape, holds⟩
    exact ⟨ys, shape, (h agree (D.fields hx shape)).1.mpr holds⟩

theorem ReadsList.everyBuilt (h : D.ReadsList ps qs) (c : String) :
    D.Reads (.everyBuilt c ps) (.everyBuilt c qs) := by
  intro e e' agree x hx
  simp only [NativeStructure.sat]
  exact ⟨fun all ys shape => (h agree (D.fields hx shape)).2.mp (all ys shape),
    fun all ys shape => (h agree (D.fields hx shape)).2.mpr (all ys shape)⟩

theorem ReadsList.nil : D.ReadsList (.nil (n := n)) .nil := by
  intro e e' agree xs _
  cases xs <;> exact ⟨Iff.rfl, Iff.rfl⟩

theorem ReadsList.cons (head : D.Reads p q) (tail : D.ReadsList ps qs) :
    D.ReadsList (.cons p ps) (.cons q qs) := by
  intro e e' agree xs good
  cases xs with
  | nil => exact ⟨Iff.rfl, Iff.rfl⟩
  | cons x xs =>
    have first := head agree (good x (List.mem_cons_self ..))
    have rest := tail agree (xs := xs) (fun y member => good y (List.mem_cons_of_mem _ member))
    simp only [NativeStructure.satAll, NativeStructure.satSome]
    exact ⟨and_congr first rest.1, or_congr first rest.2⟩

end Region

/-- A partial translation transports the semantics for all regions
satisfying the same label condition. The flag distinguishes a named
question from one already written entirely with plain modalities. -/
structure Compiled (a : StepLabel → Bool) {n : ℕ} (p : Formula n) where
  target : Formula n
  named : Bool
  correct : ∀ {X : Type u} (D : Region X a), D.Reads p target

structure Arguments (a : StepLabel → Bool) {n : ℕ} (ps : Formulas n) where
  target : Formulas n
  named : Bool
  correct : ∀ {X : Type u} (D : Region X a), D.ReadsList ps target

variable (a : StepLabel → Bool)

mutual
/-- Reduce the forward spatial fragment, including counting and both
fixed points. Context and backward observations require separate
conditions and are left to their own decision procedures. -/
def compile : {n : ℕ} → (p : Formula n) → Option (Compiled.{u} a p)
  | _, .top => some ⟨.top, false, by intro X D e e' agree x hx; exact Iff.rfl⟩
  | _, .bot => some ⟨.bot, false, by intro X D e e' agree x hx; exact Iff.rfl⟩
  | _, .is t => some ⟨.is t, false, by intro X D e e' agree x hx; exact Iff.rfl⟩
  | _, .isNot t => some ⟨.isNot t, false, by intro X D e e' agree x hx; exact Iff.rfl⟩
  | _, .typed t => some ⟨.typed t, false, by intro X D e e' agree x hx; exact Iff.rfl⟩
  | _, .untyped t => some ⟨.untyped t, false, by intro X D e e' agree x hx; exact Iff.rfl⟩
  | _, .bound i => some ⟨.bound i, false, by intro X D e e' agree x hx; exact Iff.rfl⟩
  | _, .notBound i => some ⟨.notBound i, false, by intro X D e e' agree x hx; exact Iff.rfl⟩
  | _, .empty k => some ⟨.empty k, false, by intro X D e e' agree x hx; exact Iff.rfl⟩
  | _, .nonEmpty k => some ⟨.nonEmpty k, false, by intro X D e e' agree x hx; exact Iff.rfl⟩
  | _, .inRelation r => some ⟨.inRelation r, false, by intro X D e e' agree x hx; exact Iff.rfl⟩
  | _, .notInRelation r => some ⟨.notInRelation r, false, by intro X D e e' agree x hx; exact Iff.rfl⟩
  | _, .var i => some ⟨.var i, false, by
      intro X D e e' agree x hx
      exact agree i x hx⟩
  | _, .and p q => do
    let x ← compile p
    let y ← compile q
    pure ⟨.and x.target y.target, x.named || y.named, by
      intro X D e e' agree s hs
      simp only [NativeStructure.sat]
      exact and_congr (x.correct D agree hs) (y.correct D agree hs)⟩
  | _, .or p q => do
    let x ← compile p
    let y ← compile q
    pure ⟨.or x.target y.target, x.named || y.named, by
      intro X D e e' agree s hs
      simp only [NativeStructure.sat]
      exact or_congr (x.correct D agree hs) (y.correct D agree hs)⟩
  | _, .mu body => do
    let x ← compile body
    pure ⟨.mu x.target, x.named, fun D => (x.correct D).mu⟩
  | _, .nu body => do
    let x ← compile body
    pure ⟨.nu x.target, x.named, fun D => (x.correct D).nu⟩
  | _, .possibly l body => do
    if own : l.isContext = false then
      let x ← compile body
      pure ⟨if a l then .possibly .any x.target else .bot, l != .any || x.named,
        fun D => (x.correct D).possibly own⟩
    else none
  | _, .necessarily l body => do
    if own : l.isContext = false then
      let x ← compile body
      pure ⟨if a l then .necessarily .any x.target else .top, l != .any || x.named,
        fun D => (x.correct D).necessarily own⟩
    else none
  | _, .atLeast k .forward l body => do
    if own : l.isContext = false then
      let x ← compile body
      pure ⟨.atLeast k .forward .any (if a l then x.target else .bot), l != .any || x.named,
        fun D => (x.correct D).atLeast own k⟩
    else none
  | _, .allButFewer k .forward l body => do
    if own : l.isContext = false then
      let x ← compile body
      pure ⟨.allButFewer k .forward .any (if a l then x.target else .top), l != .any || x.named,
        fun D => (x.correct D).allButFewer own k⟩
    else none
  | _, .split k p q => do
    let x ← compile p
    let y ← compile q
    pure ⟨.split k x.target y.target, x.named || y.named, fun D => (x.correct D).split (y.correct D) k⟩
  | _, .everySplit k p q => do
    let x ← compile p
    let y ← compile q
    pure ⟨.everySplit k x.target y.target, x.named || y.named,
      fun D => (x.correct D).everySplit (y.correct D) k⟩
  | _, .single k p => do
    let x ← compile p
    pure ⟨.single k x.target, x.named, fun D => (x.correct D).single k⟩
  | _, .everySingle k p => do
    let x ← compile p
    pure ⟨.everySingle k x.target, x.named, fun D => (x.correct D).everySingle k⟩
  | _, .built c ps => do
    let xs ← arguments ps
    pure ⟨.built c xs.target, xs.named, fun D => (xs.correct D).built c⟩
  | _, .everyBuilt c ps => do
    let xs ← arguments ps
    pure ⟨.everyBuilt c xs.target, xs.named, fun D => (xs.correct D).everyBuilt c⟩
  | _, _ => none

def arguments : {n : ℕ} → (ps : Formulas n) → Option (Arguments.{u} a ps)
  | _, .nil => some ⟨.nil, false, fun _ => Region.ReadsList.nil⟩
  | _, .cons p ps => do
    let x ← compile p
    let xs ← arguments ps
    pure ⟨.cons x.target xs.target, x.named || xs.named,
      fun D => Region.ReadsList.cons (x.correct D) (xs.correct D)⟩
end

/-- A compiled query can be run in the old structure without the
additional label information. -/
theorem valid {X : Type u} (D : Region X a) {p : Formula 0} (q : Compiled.{u} a p)
    {s : X} (admitted : D.inside s) :
    D.enriched.sat Env.closed p s ↔ D.base.sat Env.closed q.target s :=
  q.correct D (e := Env.closed) (e' := Env.closed) (fun i => i.elim0) admitted

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.LabelReduction
