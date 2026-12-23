module

public import Mettapedia.GSLT.Compilation.Correctness.SortDisplays

/-!
# Collections with the same members display one another

A declared law splices nested collections of its operator and drops its
unit, one level at a time. Repeating this gives the list of the members
at the bottom. Two collections with the same such list display one
another, in whatever order the law is applied. A map of terms that
sends the operator, the unit and the elements to those of a second law
therefore preserves displays, also when it identifies terms.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType)
open ConstructorNames (collLit unfoldCollLit unfoldCollLit_iff)

/-- The law of an operator on collections: their kind and the type of
their elements, the constant of the operator, whether nested uses are
spliced, and the constant of the unit. -/
structure CollectionLaw where
  kind : CollType
  element : Term 0
  carrier : DeclName
  flatten : Bool
  unit : Option DeclName
  deriving DecidableEq

namespace CollectionLaw

variable (o : CollectionLaw) {n : Nat}

/-- The operator applied to these members. -/
def collection (xs : List (Term n)) : Term n :=
  .app (.const o.carrier) (collLit o.kind (liftClosed o.element) xs)

def neutral : Option (Term n) := o.unit.map .const

def members? : Term n → Option (List (Term n))
  | .app (.const c) m => match unfoldCollLit m with
    | some (k,t,ys) =>
      if c = o.carrier ∧ o.kind = k ∧ liftClosed o.element = t then some ys else none
    | none => none
  | _ => none

variable {o}

theorem members_iff {x : Term n} {ys : List (Term n)} :
    o.members? x = some ys ↔ x = o.collection ys := by
  constructor
  · intro seen
    unfold members? at seen
    split at seen
    · split at seen
      · rename_i one
        split at seen
        · rename_i same
          obtain ⟨rfl,rfl,rfl⟩ := same
          cases seen
          rw [ConstructorNames.unfoldCollLit_eq one]
          rfl
        · cases seen
      · cases seen
    · cases seen
  · rintro rfl
    have whole : unfoldCollLit (collLit o.kind (liftClosed o.element : Term n) ys) =
        some (o.kind,liftClosed o.element,ys) := unfoldCollLit_iff.mpr rfl
    simp only [members?,collection,whole,and_self,ite_true]

theorem members_neutral {x : Term n} (h : o.neutral = some x) : o.members? x = none := by
  obtain ⟨e,_,rfl⟩ := Option.map_eq_some_iff.mp h
  rfl

variable (o)

/-- One level of nesting. -/
def expose (x : Term n) : List (Term n) :=
  if o.flatten then (o.members? x).getD [x] else [x]

/-- What is left of one member after one use of the law. -/
def inside (x : Term n) : List (Term n) := (o.expose x).filter fun y => o.neutral != some y

/-- One use of the law on the members. -/
def core (xs : List (Term n)) : List (Term n) :=
  (xs.flatMap o.expose).filter fun x => o.neutral != some x

/-- What the law makes of a collection of these members. -/
def reduced (xs : List (Term n)) : Option (Term n) :=
  match o.core xs with
  | [] => o.neutral
  | [x] => if o.flatten then some x else if [x] ≠ xs then some (o.collection [x]) else none
  | ys => if ys ≠ xs then some (o.collection ys) else none

/-! ### The members at the bottom -/

theorem smaller {xs : List (Term n)} (k : CollType) (a : Term n) :
    ∀ x ∈ xs, sizeOf x < sizeOf (collLit k a xs) := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    intro x mem
    change sizeOf x < sizeOf (Tm.app (.app (.app (.const _) a) y) (collLit k a ys))
    simp only [Tm.app.sizeOf_spec]
    rcases List.mem_cons.mp mem with rfl | later
    · omega
    · have := ih x later
      omega

/-- The members of a term at the bottom of all nesting, without units. -/
def flat (x : Term n) : List (Term n) :=
  match _ : o.members? x with
  | some ys => if o.flatten then (ys.attach.map fun y => flat y.val).flatten
      else if o.neutral = some x then [] else [x]
  | none => if o.neutral = some x then [] else [x]
termination_by sizeOf x
decreasing_by
  rename_i here _
  obtain rfl := members_iff.mp here
  have := smaller o.kind (liftClosed o.element) y.val y.property
  simp only [collection,Tm.app.sizeOf_spec]
  omega

variable {o}

theorem flat_collection (yes : o.flatten) (ys : List (Term n)) :
    o.flat (o.collection ys) = ys.flatMap o.flat := by
  rw [flat]
  split
  · rename_i zs here
    obtain rfl : zs = ys := Option.some.inj (here.symm.trans (members_iff.mpr rfl))
    rw [ite_eq_left yes,List.attach_map_val,List.flatMap_def]
  · rename_i none
    rw [members_iff.mpr rfl] at none
    cases none

theorem flat_other {x : Term n} (alone : o.flatten → o.members? x = none) :
    o.flat x = if o.neutral = some x then [] else [x] := by
  rw [flat]
  split
  · rename_i here
    split
    · rename_i yes
      rw [alone yes] at here
      cases here
    · rfl
  · rfl

theorem flat_neutral {x : Term n} (h : o.neutral = some x) : o.flat x = [] := by
  rw [flat_other fun _ => members_neutral h,ite_eq_left h]

/-- A term is opened by one level, or it is a member at the bottom. -/
theorem inside_cases (x : Term n) :
    (∃ ys, o.flatten ∧ x = o.collection ys ∧
      o.inside x = ys.filter fun y => o.neutral != some y) ∨
    (o.neutral = some x ∧ o.inside x = []) ∨
    (o.neutral ≠ some x ∧ (o.flatten → o.members? x = none) ∧ o.inside x = [x]) := by
  have rest (one : o.expose x = [x]) (alone : o.flatten → o.members? x = none) :
      (o.neutral = some x ∧ o.inside x = []) ∨
      (o.neutral ≠ some x ∧ (o.flatten → o.members? x = none) ∧ o.inside x = [x]) := by
    by_cases h : o.neutral = some x
    · exact .inl ⟨h,by simp [inside,one,h]⟩
    · exact .inr ⟨h,alone,by simp [inside,one,h]⟩
  by_cases yes : o.flatten
  · cases found : o.members? x with
    | some ys =>
      exact .inl ⟨ys,yes,members_iff.mp found,by simp [inside,expose,yes,found]⟩
    | none => exact .inr (found ▸ rest (by simp [expose,yes,found]) fun _ => found)
  · exact .inr (rest (by simp [expose,yes]) fun h => absurd h yes)

theorem core_cons (x : Term n) (xs : List (Term n)) :
    o.core (x :: xs) = o.inside x ++ o.core xs := by
  simp [core,inside]

/-- Any reading of the members that forgets the unit and opens the
operator gives the same before and after one use of the law. -/
theorem read_core {α : Type} (g : Term n → List α)
    (opens : o.flatten → ∀ ys, g (o.collection ys) = ys.flatMap g)
    (drops : ∀ e, o.neutral = some e → g e = []) (xs : List (Term n)) :
    (o.core xs).flatMap g = xs.flatMap g := by
  have forget (ys : List (Term n)) :
      (ys.filter fun y => o.neutral != some y).flatMap g = ys.flatMap g := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      by_cases h : o.neutral = some y
      · rw [List.filter_cons_of_neg (by simp [h]),List.flatMap_cons,drops y h,ih]
        rfl
      · rw [List.filter_cons_of_pos (by simp [h]),List.flatMap_cons,List.flatMap_cons,ih]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [core_cons,List.flatMap_append,ih,List.flatMap_cons]
    congr 1
    rcases inside_cases (o := o) x with ⟨ys,yes,rfl,same⟩ | ⟨h,same⟩ | ⟨_,_,same⟩
    · rw [same,forget,opens yes]
    · rw [same,drops x h]
      rfl
    · rw [same]
      simp

theorem flat_core (xs : List (Term n)) : (o.core xs).flatMap o.flat = xs.flatMap o.flat :=
  read_core o.flat flat_collection (fun _ => flat_neutral) xs

/-! ### Each use of the law makes the members smaller -/

noncomputable def weight (xs : List (Term n)) : Nat := (xs.map sizeOf).sum

theorem weight_collection (ys : List (Term n)) : weight ys < sizeOf (o.collection ys) := by
  have lit : weight ys < sizeOf (collLit o.kind (liftClosed o.element : Term n) ys) := by
    induction ys with
    | nil =>
      change 0 < sizeOf (Tm.app _ _)
      simp only [Tm.app.sizeOf_spec]
      omega
    | cons y ys ih =>
      change sizeOf y + weight ys < sizeOf (Tm.app (.app (.app (.const _) _) y) (collLit _ _ ys))
      simp only [Tm.app.sizeOf_spec]
      omega
  simp only [collection,Tm.app.sizeOf_spec]
  omega

theorem weight_filter (p : Term n → Bool) (ys : List (Term n)) : weight (ys.filter p) ≤ weight ys := by
  induction ys with
  | nil => exact le_rfl
  | cons y ys ih =>
    by_cases h : p y
    · simp only [weight,List.filter_cons,h,ite_true,List.map_cons,List.sum_cons] at ih ⊢
      omega
    · simp only [weight,List.filter_cons,h,Bool.false_eq_true,ite_false,List.map_cons,
        List.sum_cons] at ih ⊢
      omega

theorem size_pos (x : Term n) : 0 < sizeOf x := by cases x <;> simp

/-- Either nothing is left to do, or one use of the law makes progress. -/
theorem weight_core (xs : List (Term n)) :
    (o.core xs = xs ∧ xs.flatMap o.flat = xs) ∨ weight (o.core xs) < weight xs := by
  induction xs with
  | nil => exact .inl ⟨rfl,rfl⟩
  | cons x xs ih =>
    have sum : weight (o.core (x :: xs)) = weight (o.inside x) + weight (o.core xs) := by
      simp [core_cons,weight]
    have whole : weight (x :: xs) = sizeOf x + weight xs := by simp [weight]
    have pos := size_pos x
    have le : weight (o.core xs) ≤ weight xs :=
      ih.elim (fun h => le_of_eq (congrArg weight h.1)) Nat.le_of_lt
    rcases inside_cases (o := o) x with ⟨ys,_,rfl,same⟩ | ⟨_,same⟩ | ⟨h,alone,same⟩
    · have one := weight_filter (fun y => o.neutral != some y) ys
      have two := weight_collection (o := o) ys
      rw [← same] at one
      exact .inr (by omega)
    · have : weight (o.inside x) = 0 := by rw [same]; rfl
      exact .inr (by omega)
    · have here : weight (o.inside x) = sizeOf x := by rw [same]; simp [weight]
      rcases ih with ⟨one,two⟩ | less
      · exact .inl ⟨by rw [core_cons,same,one]; rfl,
          by rw [List.flatMap_cons,two,flat_other alone,ite_eq_right h]; rfl⟩
      · exact .inr (by omega)

/-! ### What the law makes of a collection -/

theorem reduced_nil {xs : List (Term n)} (h : o.core xs = []) : o.reduced xs = o.neutral := by
  simp only [reduced,h]

theorem reduced_one {xs : List (Term n)} {x : Term n} (h : o.core xs = [x]) (yes : o.flatten) :
    o.reduced xs = some x := by
  simp only [reduced,h,yes,ite_true]

theorem reduced_other {xs : List (Term n)} (more : o.core xs ≠ [])
    (many : ¬ (o.flatten ∧ ∃ x, o.core xs = [x])) (less : o.core xs ≠ xs) :
    o.reduced xs = some (o.collection (o.core xs)) := by
  unfold reduced
  split
  · rename_i h; exact absurd h more
  · rename_i x h
    have no : ¬ o.flatten := fun yes => many ⟨yes,x,h⟩
    rw [ite_eq_right no,ite_eq_left (h ▸ less),h]
  · rw [ite_eq_left less]

theorem reduced_cases {xs : List (Term n)} {z : Term n} (h : o.reduced xs = some z) :
    (o.core xs = [] ∧ o.neutral = some z) ∨ (o.flatten ∧ o.core xs = [z]) ∨
      z = o.collection (o.core xs) := by
  unfold reduced at h
  split at h
  · rename_i none; exact .inl ⟨none,h⟩
  · rename_i x one
    split at h
    · rename_i yes; cases h; exact .inr (.inl ⟨yes,one⟩)
    · split at h
      · cases h; exact .inr (.inr (by rw [one]))
      · cases h
  · split at h
    · cases h; exact .inr (.inr rfl)
    · cases h

/-! ### Displays in a theory with the law -/

/-- The theory displays each collection as what the law makes of it. -/
def Applies (o : CollectionLaw) (T : Theory) : Prop :=
  ∀ {n : Nat} (xs : List (Term n)) (z : Term n), o.reduced xs = some z →
    Related T (o.collection xs) z

variable {T : Theory}

theorem related_members {xs ys : List (Term n)} (each : List.Forall₂ (Related T) xs ys) :
    Related T (o.collection xs) (o.collection ys) := by
  refine .app (.same _) ?_
  induction each with
  | nil => exact .same _
  | cons one _ ih => exact .app (.app (.same _) one) ih

theorem related_first {x y : Term n} (h : Related T x y) (xs : List (Term n)) :
    Related T (o.collection (x :: xs)) (o.collection (y :: xs)) :=
  related_members (.cons h (List.forall₂_same.mpr fun _ _ => .same _))

variable (o) in
/-- The collection of these members, or the only one of them, or the unit. -/
def simplest (xs : List (Term n)) : Term n :=
  match xs with
  | [] => o.neutral.getD (o.collection [])
  | [x] => if o.flatten then x else o.collection [x]
  | xs => o.collection xs

section Applied

variable (law : o.Applies T)
include law

/-- Without a unit the law does not rewrite a collection of empty ones.
It is related to the empty one through larger collections. -/
theorem empty_members (yes : o.flatten) (alone : o.unit = none) {xs : List (Term n)}
    (h : o.core xs = []) : Related T (o.collection xs) (o.collection []) := by
  have every (x : Term n) : (o.neutral != some x) = true := by simp [neutral,alone]
  have opened (ys : List (Term n)) : o.inside (o.collection ys) = ys := by
    simp [inside,expose,yes,members_iff.mpr rfl,every]
  have start (x : Term n) (none : o.inside x = []) : x = o.collection [] := by
    rcases inside_cases (o := o) x with ⟨ys,_,rfl,_⟩ | ⟨bad,_⟩ | ⟨_,_,same⟩
    · rw [opened] at none
      rw [none]
    · rw [neutral,alone] at bad
      cases bad
    · rw [same] at none
      cases none
  have to_one {ys : List (Term n)} {y : Term n} (one : o.core ys = [y]) :
      Related T (o.collection ys) y := law ys y (reduced_one one yes)
  let u : Term n := o.collection []
  let v : Term n := o.collection [u]
  let w : Term n := o.collection [u,u]
  have core_two (ys : List (Term n)) : o.core [o.collection ys,u] = ys := by
    rw [core_cons,core_cons,opened,opened]
    simp [core]
  have down : Related T (o.collection [v]) u := to_one (by rw [core_cons,opened]; rfl)
  have v_w : Related T v w := (to_one (core_two [v])).symm.trans (related_first down [u])
  have w_w : Related T (o.collection [w,u]) w := by
    have form := core_two [u,u]
    refine law _ _ ((reduced_other ?_ ?_ ?_).trans (by rw [form]))
    · rw [form]; simp
    · rw [form]; simp
    · rw [form]
      intro bad
      have size := congrArg sizeOf (List.cons.inj bad).1
      have less := smaller o.kind (liftClosed o.element) u (List.mem_cons_self (l := [u]))
      simp only [w,collection,Tm.app.sizeOf_spec] at size less
      omega
  have u_v : Related T u v :=
    (to_one (core_two [u])).symm.trans ((related_first v_w [u]).trans (w_w.trans v_w.symm))
  cases xs with
  | nil => exact .same _
  | cons x xs =>
    rw [core_cons,List.append_eq_nil_iff] at h
    obtain rfl := start x h.1
    refine (related_first u_v xs).trans (to_one ?_)
    rw [core_cons,opened,h.2]
    rfl

/-- Every collection displays the one of its members at the bottom. -/
theorem displays_simplest (xs : List (Term n)) :
    Related T (o.collection xs) (o.simplest (xs.flatMap o.flat)) := by
  generalize size : weight xs = k
  induction k using Nat.strong_induction_on generalizing xs with
  | _ k ih =>
    subst size
    rcases weight_core (o := o) xs with ⟨same,bottom⟩ | less
    · rw [bottom]
      unfold simplest
      split
      · cases e : (o.neutral : Option (Term n)) with
        | none => exact .same _
        | some e' => exact law _ _ ((reduced_nil same).trans e)
      · rename_i x
        split
        · rename_i yes; exact law _ _ (reduced_one same yes)
        · exact .same _
      · exact .same _
    · rw [← flat_core]
      by_cases none : o.core xs = []
      · rw [none]
        change Related T _ (o.neutral.getD _)
        cases e : (o.neutral : Option (Term n)) with
        | some e' => exact law _ _ ((reduced_nil none).trans e)
        | none =>
          have alone : o.unit = Option.none := Option.map_eq_none_iff.mp e
          have yes : o.flatten := by
            by_contra no
            have closed : (o.expose : Term n → _) = fun x => [x] := by
              funext x; simp [expose,no]
            have whole : o.core xs = xs := by simp [core,closed,neutral,alone]
            rw [whole] at less
            exact Nat.lt_irrefl _ less
          exact empty_members law yes alone none
      by_cases single : o.flatten ∧ ∃ x, o.core xs = [x]
      · obtain ⟨yes,x,one⟩ := single
        rw [one] at less ⊢
        refine .trans (law _ _ (reduced_one one yes)) ?_
        have small : sizeOf x < weight xs := by simpa [weight] using less
        rw [List.flatMap_cons,List.flatMap_nil,List.append_nil]
        cases found : o.members? x with
        | some ys =>
          obtain rfl := members_iff.mp found
          rw [flat_collection yes]
          exact ih _ ((weight_collection (o := o) ys).trans small) ys rfl
        | none =>
          rw [flat_other fun _ => found]
          split
          · rename_i e
            rw [simplest,e]
            exact .same _
          · rw [simplest,ite_eq_left yes]
            exact .same _
      · exact .trans (law _ _ (reduced_other none single fun same => by
            rw [same] at less
            exact Nat.lt_irrefl _ less))
          (ih _ less _ rfl)

theorem same_members {xs ys : List (Term n)} (same : xs.flatMap o.flat = ys.flatMap o.flat) :
    Related T (o.collection xs) (o.collection ys) :=
  .trans (displays_simplest law xs) (same ▸ .symm (displays_simplest law ys))

theorem no_members {xs : List (Term n)} {e : Term n} (h : o.neutral = some e)
    (none : xs.flatMap o.flat = []) : Related T (o.collection xs) e := by
  have go := displays_simplest law xs
  rwa [none,simplest,h] at go

/-- Under a splicing law a collection with one member displays it. -/
theorem one_member (yes : o.flatten) (x : Term n) : Related T (o.collection [x]) x := by
  rcases inside_cases (o := o) x with ⟨ys,_,rfl,_⟩ | ⟨h,_⟩ | ⟨_,_,same⟩
  · exact same_members law (by rw [List.flatMap_cons,flat_collection yes]; simp)
  · exact no_members law h (by rw [List.flatMap_cons,flat_neutral h]; rfl)
  · exact law _ _ (reduced_one (by rw [core_cons,same]; rfl) yes)

end Applied

/-! ### Images of a law -/

/-- The map sends the operator and unit of the first law to those of the second. -/
structure Sends {n m : Nat} (f : Term n → Term m) (o p : CollectionLaw) : Prop where
  collection : ∀ xs, f (o.collection xs) = p.collection (xs.map f)
  neutral : ∀ e, o.neutral = some e → p.neutral = some (f e)
  flatten : o.flatten → p.flatten

/-- What the first law makes of a collection is displayed after the
map, although the map can identify members with each other, with the
unit or with a collection. -/
theorem Sends.reduced {m : Nat} {f : Term n → Term m} {p : CollectionLaw} (sends : Sends f o p)
    (law : p.Applies T) {xs : List (Term n)} {z : Term n} (h : o.reduced xs = some z) :
    Related T (f (o.collection xs)) (f z) := by
  have same : (o.core xs).flatMap (fun x => p.flat (f x)) = (xs.map f).flatMap p.flat := by
    rw [read_core _ _ _ xs,List.flatMap_map]
    · intro yes ys
      rw [sends.collection,flat_collection (sends.flatten yes),List.flatMap_map]
    · intro e unit
      exact flat_neutral (sends.neutral e unit)
  rw [sends.collection]
  rcases reduced_cases h with ⟨none,unit⟩ | ⟨yes,one⟩ | rfl
  · exact no_members law (sends.neutral z unit) (by rw [← same,none]; rfl)
  · refine .trans (same_members law (ys := [f z]) ?_) (one_member law (sends.flatten yes) _)
    rw [← same,one]
    rfl
  · rw [sends.collection]
    exact same_members law (by rw [← same,List.flatMap_map])

#print axioms displays_simplest
#print axioms Sends.reduced

end CollectionLaw
end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display
