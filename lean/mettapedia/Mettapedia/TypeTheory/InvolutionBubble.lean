module

public import Mettapedia.TypeTheory.BubbleConversion
public import Mettapedia.GSLT.Dynamics.RegionPortfolio

/-!
# Local involutions and the observations that permit reuse

A word of unary operations is a context around one fixed, scoped argument.
All operations have the same carrier. Each region selects the operations
whose double application it allows to cancel. No other equations are assumed.

The stack algorithm supplies a conversion tree. Equal stacks characterize
exactly these conversions. Semantics that justify the selected laws agree
on converted contexts at every argument. Reusing the result of a normalizer
in a different region depends on whether the question sees a conversion
class or the actual spelling of the normal form.
For dependent values, agreement on primitive steps with the chosen
normalization paths characterizes when parallel conversions act alike.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.InvolutionBubble

open BubbleConversion
open Mettapedia.GSLT.Dynamics.RegionObservations
open Mettapedia.GSLT.Dynamics.ObservationQualified.Applicability (available)

universe u v w
variable {Op : Type u} (laws : Op → Bool)

/-- Locations of cancellation are part of the evidence. -/
inductive Step : List Op → List Op → Type u where
  | cancel (f : Op) (xs : List Op) : laws f = true → Step (f :: f :: xs) xs
  | under (f : Op) {xs ys} : Step xs ys → Step (f :: xs) (f :: ys)

/-- One judgement fibre for endomorphisms of a fixed carrier. -/
abbrev system (Op : Type u) : Bubbles.{0,u,u,u} Unit where
  State _ := List Op
  Bubble := Op → Bool
  Step rules := Step rules

abbrev Conv (xs ys : List Op) := (system Op).Conv laws (index := ()) xs ys

def stationary (xs : List Op) : Conv laws xs xs :=
  JudgmentalEquality.ConversionEvidence.refl
    (computation := FreeConversion.computation (system Op).State ((system Op).Step laws))
    (index := ()) xs

def under (f : Op) {xs ys} (p : Conv laws xs ys) : Conv laws (f :: xs) (f :: ys) :=
  FreeConversion.Algebra.fold
    (State := (system Op).State) (Step := (system Op).Step laws)
    (Target := fun {_} xs ys => Conv laws (f :: xs) (f :: ys))
    { onStep := fun s => .step (Step.under f s)
      onRefl := fun tail => stationary laws (f :: tail)
      onSymm := fun path => .symm path
      onTrans := fun left right => .trans left right } p

variable {X : Type v}

def observed (g : List Op → X) : (system Op).GlobalEquality where
  Eq xs ys := PLift (g xs = g ys)
  refl _ := ⟨rfl⟩
  symm p := ⟨p.down.symm⟩
  trans p q := ⟨p.down.trans q.down⟩

theorem invariant (g : List Op → X) {xs ys}
    (p : Conv laws xs ys) (step : ∀ {u v}, Step laws u v → g u = g v) :
    g xs = g ys :=
  ((system Op).sound (observed g) (bubble := laws) (fun s => ⟨step s⟩) p).down

def applyTo (act : Op → X → X) (xs : List Op) (x : X) : X := xs.foldr act x

/-- A proof of each permitted involution suffices even inside arbitrary
surrounding unary operations. -/
theorem interpret (act : Op → X → X)
    (justified : ∀ f, laws f = true → Function.Involutive (act f))
    {xs ys : List Op} (p : Conv laws xs ys) (x : X) :
    applyTo act xs x = applyTo act ys x := by
  apply invariant laws (fun w => applyTo act w x) p
  intro u v s
  induction s with
  | cancel f tail h => exact justified f h (applyTo act tail x)
  | under f _ ih => exact congrArg (act f) ih

section Transport

variable {laws} (F : List Op → Type v)
  (move : ∀ {xs ys}, Step laws xs ys → F xs ≃ F ys)

/-- Track the effect of a particular conversion on the values at its source.
The symmetry and composition operations act on the functions themselves. -/
def fibres : (system Op).GlobalEquality where
  Eq xs ys := F xs ≃ F ys
  refl xs := Equiv.refl (F xs)
  symm := Equiv.symm
  trans := Equiv.trans

def carry {xs ys} (p : Conv laws xs ys) : F xs ≃ F ys :=
  (system Op).sound (fibres F) (bubble := laws) (fun s => move s) p

@[simp] theorem carry_step {xs ys} (s : Step laws xs ys) :
    carry F move (.step s) = move s := by simp [carry, Bubbles.sound, fibres]

@[simp] theorem carry_refl (xs : List Op) :
    carry F move (stationary laws xs) = Equiv.refl (F xs) := by
  simp [carry, stationary, Bubbles.sound, fibres]

@[simp] theorem carry_symm {xs ys} (p : Conv laws xs ys) :
    carry F move (.symm p) = (carry F move p).symm := by
  simp [carry, Bubbles.sound, fibres]

@[simp] theorem carry_trans {xs ys zs} (p : Conv laws xs ys) (q : Conv laws ys zs) :
    carry F move (.trans p q) = (carry F move p).trans (carry F move q) := by
  simp [carry, Bubbles.sound, fibres]

/-- Identity elimination in the family itself, with no choice of representatives. -/
def along (P : X → Type w) {a b : X} (h : a = b) : P a ≃ P b :=
  Eq.rec (motive := fun z _ => P a ≃ P z) (Equiv.refl (P a)) h

private theorem along_symm (P : X → Type w) {a b : X} (h : a = b) :
    (along P h).symm = along P h.symm := by
  cases h
  rfl

private theorem along_trans (P : X → Type w) {a b c : X} (h : a = b) (k : b = c) :
    (along P h).trans (along P k) = along P (h.trans k) := by
  cases h
  cases k
  rfl

variable (act : Op → X → X) (valid : ∀ f, laws f = true → Function.Involutive (act f))
  (P : X → Type w) (x : X)

/-- The interpretation for a family over the value of the index. -/
def reindex {xs ys} (s : Step laws xs ys) :
    P (applyTo act xs x) ≃ P (applyTo act ys x) :=
  along P (interpret laws act valid (.step s) x)

/-- Folding the individual changes of index agrees with substitution
along the interpreted equality, including reversed and composite paths. -/
theorem carry_reindex : ∀ {xs ys} (p : Conv laws xs ys),
    carry (fun w => P (applyTo act w x)) (reindex act valid P x) p =
      along P (interpret laws act valid p x)
  | _, _, .step s => carry_step _ _ s
  | _, _, .refl w => carry_refl _ _ w
  | _, _, .symm p => by
      rw [carry_symm, carry_reindex p, along_symm]
  | _, _, .trans p q => by
      rw [carry_trans, carry_reindex p, carry_reindex q, along_trans]

end Transport

variable [DecidableEq Op]

def push (f : Op) : List Op → List Op
  | [] => [f]
  | a :: xs => if laws f = true ∧ f = a then xs else f :: a :: xs

def normal (r : Op → Bool) : List Op → List Op
  | [] => []
  | f :: xs => push r f (normal r xs)

inductive Reduced : List Op → Prop where
  | nil : Reduced []
  | cons (f : Op) {xs} : Reduced xs → push laws f xs = f :: xs → Reduced (f :: xs)

theorem push_reduced (f : Op) {xs} (h : Reduced laws xs) : Reduced laws (push laws f xs) := by
  cases xs with
  | nil => exact .cons f h rfl
  | cons a xs =>
    by_cases drops : laws f = true ∧ f = a
    · rw [push, ite_eq_left drops]
      cases h with
      | cons _ rest _ => exact rest
    · have kept : push laws f (a :: xs) = f :: a :: xs := ite_eq_right drops
      rw [kept]
      exact .cons f h kept

theorem normal_reduced (xs) : Reduced laws (normal laws xs) := by
  induction xs with
  | nil => exact .nil
  | cons f _ ih => exact push_reduced laws f ih

theorem twice {f} (law : laws f = true) {xs} (h : Reduced laws xs) :
    push laws f (push laws f xs) = xs := by
  cases h with
  | nil => simp [push, law]
  | cons a xs kept =>
    by_cases same : f = a
    · subst a
      rw [push, ite_eq_left ⟨law, rfl⟩, kept]
    · rw [push, ite_eq_right (by simp [same]), push, ite_eq_left ⟨law, rfl⟩]

/-- Every deletion is witnessed and the rest of the tree is lifted under
the head, including heads without a declared involution. -/
def reach : (xs : List Op) → Conv laws xs (normal laws xs)
  | [] => stationary laws []
  | f :: xs => by
    refine .trans (under laws f (reach xs)) ?_
    rw [normal]
    cases normal laws xs with
    | nil => exact stationary laws _
    | cons a tail =>
      rw [push]
      split
      · next h =>
        obtain ⟨law, rfl⟩ := h
        exact .step (Step.cancel _ _ law)
      · exact stationary laws _

variable {laws} {dest : Op → Bool}

/-- A tree from a smaller region is respected by the larger normalizer. -/
theorem preserves (included : ∀ f, laws f = true → dest f = true)
    {xs ys} (p : Conv laws xs ys) : normal dest xs = normal dest ys := by
  apply invariant laws (normal dest) p
  intro u v s
  induction s with
  | cancel f tail h => exact twice dest (included f h) (normal_reduced dest tail)
  | under f _ ih => exact congrArg (push dest f) ih

theorem conv_iff {xs ys} :
    Nonempty (Conv laws xs ys) ↔ normal laws xs = normal laws ys := by
  constructor
  · rintro ⟨p⟩
    exact preserves (fun _ h => h) p
  · intro same
    have right := reach laws ys
    rw [← same] at right
    exact ⟨.trans (reach laws xs) (.symm right)⟩

private theorem commute (F : List Op → Type v)
    (move : ∀ {xs ys}, Step laws xs ys → F xs ≃ F ys)
    (square : ∀ {xs ys} (s : Step laws xs ys) (a : F xs),
      HEq (carry F move (reach laws xs) a) (carry F move (reach laws ys) (move s a))) :
    ∀ {xs ys} (p : Conv laws xs ys) (a : F xs),
      HEq (carry F move (reach laws xs) a) (carry F move (reach laws ys) (carry F move p a))
  | _, _, .step s, a => by
      rw [carry_step]
      exact square s a
  | _, _, .refl w, a => by
      rw [show carry F move (.refl w) = _ from carry_refl F move w]
      rfl
  | _, _, .symm p, a => by
      have h := commute F move square p ((carry F move p).symm a)
      rw [Equiv.apply_symm_apply] at h
      rw [carry_symm]
      exact h.symm
  | _, _, .trans p q, a => by
      rw [carry_trans]
      exact (commute F move square p a).trans (commute F move square q (carry F move p a))

/-- Exactly when may a consumer of transported values forget which
conversion was used? It suffices to check a single square at each
primitive step, using the normalizer's chosen paths on the two sides. -/
theorem carry_independent_iff (F : List Op → Type v)
    (move : ∀ {xs ys}, Step laws xs ys → F xs ≃ F ys) :
    (∀ {xs ys} (p q : Conv laws xs ys), carry F move p = carry F move q) ↔
    ∀ {xs ys} (s : Step laws xs ys) (a : F xs),
      HEq (carry F move (reach laws xs) a) (carry F move (reach laws ys) (move s a)) := by
  constructor
  · intro same xs ys s a
    have compare : ∀ {u v} (p : Conv laws xs u) (q : Conv laws xs v), u = v →
        HEq (carry F move p a) (carry F move q a) := by
      rintro u v p q rfl
      rw [same p q]
    have h := compare (reach laws xs) (.trans (.step s) (reach laws ys))
      (preserves (fun _ h => h) (.step s))
    simpa only [carry_trans, carry_step, Equiv.trans_apply] using h
  · intro square xs ys p q
    exact Equiv.ext fun a => (carry F move (reach laws ys)).injective
      (eq_of_heq ((commute F move square p a).symm.trans (commute F move square q a)))

def Step.plug (tail : List Op) : ∀ {xs ys}, Step laws xs ys → Step laws (xs ++ tail) (ys ++ tail)
  | _, _, .cancel f zs h => .cancel f (zs ++ tail) h
  | _, _, .under f s => .under f (Step.plug tail s)

/-- Plugging a unary context into the hole of either side preserves the
entire conversion tree. Redexes may newly straddle the join. -/
def plug (tail : List Op) {xs ys} (p : Conv laws xs ys) :
    Conv laws (xs ++ tail) (ys ++ tail) :=
  (system Op).substitute (bubble := laws) id (fun zs => List.append zs tail)
    (fun s => Step.plug tail s) p

theorem normal_append (xs ys) :
    normal laws (normal laws xs ++ ys) = normal laws (xs ++ ys) :=
  (preserves (fun _ h => h) (plug ys (reach laws xs))).symm

/-- A client may test conversion to any other context. It may not inspect
the shape of the conversion tree through this interface. -/
def comparisons (r : Op → Bool) : Family (List Op) where
  Question := List Op
  Answer _ := Prop
  read test xs := Nonempty (Conv r xs test)

theorem comparison_iff {xs ys} :
    (comparisons laws).Equivalent xs ys ↔ normal laws xs = normal laws ys := by
  constructor
  · intro same
    have e : Nonempty (Conv laws xs ys) = Nonempty (Conv laws ys ys) := same ys
    exact conv_iff.mp (e.mpr ⟨stationary laws ys⟩)
  · intro same test
    change List Op at test
    change Nonempty (Conv laws xs test) = Nonempty (Conv laws ys test)
    rw [conv_iff, conv_iff, same]

theorem absorb (included : ∀ f, laws f = true → dest f = true) (xs) :
    normal dest (normal laws xs) = normal dest xs :=
  (preserves included (reach laws xs)).symm

/-- This observer also sees the precise returned context. -/
def spelling (Op : Type u) : Family (List Op) where
  Question := Unit
  Answer _ := List Op
  read _ xs := xs

/-- Every context is allowed. A two-letter word witnesses each law that
the source would use but the receiving region lacks. -/
theorem reuse_iff :
    laws ∈ available normal (normal dest) (comparisons dest) Set.univ ↔
      ∀ f, laws f = true → dest f = true := by
  constructor
  · intro ok f on
    have h := comparison_iff.mp (ok (Set.mem_univ [f, f]))
    by_contra off
    simp [normal, push, on, off] at h
  · intro included word _
    exact comparison_iff.mpr ((absorb included word).trans
      (absorb (laws := dest) (fun _ h => h) word).symm)

/-- An exact normal form can be reused unchanged everywhere only for the
same laws, even if the new region has more conversions. -/
theorem spelling_iff :
    laws ∈ available normal (normal dest) (spelling Op) Set.univ ↔ laws = dest := by
  constructor
  · intro ok
    funext f
    have eq : normal laws [f,f] = normal dest [f,f] := ok (Set.mem_univ [f,f]) ()
    cases old : laws f <;> cases new : dest f <;> first | rfl | simp [normal, push, old, new] at eq
  · rintro rfl _ _ _
    rfl

/-- No assumption about how a plan computes is needed. It may already
have specialized its input. Even the specification changes here, because
the target region can remove additional pairs. -/
theorem transfer {Plan : Type u} (run : Plan → List Op → List Op)
    (included : ∀ f, laws f = true → dest f = true)
    {known possible : Set (List Op)} (narrow : known ⊆ possible) :
    available run (normal laws) (comparisons laws) possible ⊆
      available run (normal dest) (comparisons dest) known := by
  intro plan ok word hw
  obtain ⟨p⟩ := conv_iff.mpr (comparison_iff.mp (ok (narrow hw)))
  exact comparison_iff.mpr ((preserves included p).trans
    ((absorb included word).trans (absorb (laws := dest) (fun _ h => h) word).symm))

namespace Clock

inductive Switch where
  | next
  | stay
  deriving DecidableEq

open Switch

def plain (_ : Switch) := false
def time : Switch → Bool
  | next => true
  | stay => false

def act : Switch → Bool → Bool
  | next => Bool.not
  | stay => id

theorem clock (x : Bool) :
    applyTo act [next,next] x = x ∧
    plain ∈ available normal (normal time) (comparisons time) Set.univ ∧
    plain ∉ available normal (normal time) (spelling Switch) Set.univ ∧
    time ∉ available normal (normal plain) (comparisons plain) Set.univ := by
  refine ⟨?_, reuse_iff.mpr (by simp [plain]), ?_, ?_⟩
  · have step : Conv time [next,next] [] := .step (Step.cancel next [] rfl)
    apply interpret time act _ step x
    intro f on
    cases f <;> simp_all [time, act, Function.Involutive]
  · intro ok
    exact Bool.false_ne_true (congrFun (spelling_iff.mp ok) next)
  · intro ok
    exact Bool.false_ne_true (reuse_iff.mp ok next rfl)

theorem mixed :
    normal time [next,stay,stay,next] = [next,stay,stay,next] ∧
    normal (fun _ => true) [next,stay,stay,next] = [] ∧
    ¬Nonempty (Conv (fun _ => true) [next,stay] [stay,next]) := by
  rw [conv_iff]
  decide

/-- A readout keeps a bit for whether the cancellation occurred under
an operator. The two overlapping redexes have the same endpoints. -/
def mark : ∀ {xs ys}, Step time xs ys → Bool ≃ Bool
  | _, _, .cancel .. => Equiv.refl Bool
  | _, _, .under .. => ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩

theorem different_marks :
    ∃ p q : Conv time [next,next,next] [next],
      carry (fun _ => Bool) mark p false ≠ carry (fun _ => Bool) mark q false := by
  refine ⟨.step (Step.cancel next [next] rfl),
    .step (Step.under next (Step.cancel next [] rfl)), ?_⟩
  rw [carry_step, carry_step]
  exact Bool.false_ne_true

end Clock

#print axioms interpret
#print axioms carry_reindex
#print axioms carry_independent_iff
#print axioms Clock.different_marks
#print axioms conv_iff
#print axioms normal_append
#print axioms reuse_iff
#print axioms spelling_iff
#print axioms transfer
#print axioms Clock.clock
#print axioms Clock.mixed

end Mettapedia.TypeTheory.InvolutionBubble
