module

public import Mettapedia.SetTheory.Hyperuniverse.AdjoinSelf
public import Mettapedia.SetTheory.Profiles.ProfileFiniteScottCoherence

/-!
# Small parameters and positive classes

On closed finite graph parameters, a unary positive class either
admits a finite list covering its members or contains the universal
point. This dichotomy supplies a decision procedure even when the
argument to another class is itself one of these symbolic classes.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.SetTheory.Hyperuniverse.PositiveTests

open Set TopologicalSpace
open Mettapedia.SetTheory.Profiles.ProfileGraphReadout.Presentations
open Mettapedia.SetTheory.Profiles.ProfileFiniteScottCoherence.Presentations (reroot)
open Mettapedia.SetTheory.Profiles.ConstructiveFinite (complete)
open Mettapedia.TypeTheory.MaterialSets.Hypersets

def children (p : Checked) := (childSupport p).map (reroot p)

theorem listed (p : Checked) (i : Node p) :
    i ∈ childSupport p ↔ edge p (root p) i := by
  simp [childSupport, complete]

theorem child_image (p : Checked) :
    shadow '' {y : HSet.{0} | y ∈ material p} = point '' {a | a ∈ children p} := by
  ext u
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨i,hi,rfl⟩ := HSet.mem_decorate.mp hy
    exact ⟨reroot p i,List.mem_map.mpr ⟨i,(listed p i).mpr hi,rfl⟩,rfl⟩
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
    exact ⟨_,HSet.mem_decorate.mpr ⟨i,(listed p i).mp hi,rfl⟩,rfl⟩

theorem finite_children (p : Checked) :
    (decode (point p) : Set N) = point '' {a | a ∈ children p} := by
  rw [point,decode_shadow,child_image,
      ((List.finite_toSet _).image point).isClosed.closure_eq]

theorem member_point (x : N) (p : Checked) :
    member x (point p) ↔ ∃ a ∈ children p, point a = x := by
  rw [member_iff_mem_decode,finite_children]; rfl

theorem point_ne_univ (p : Checked) : point p ≠ univSet := by
  intro eq
  have covers : (Set.univ : Set N) ⊆ point '' {a | a ∈ children p} := by
    intro x _
    rw [← finite_children,eq,← member_iff_mem_decode]
    exact member_univ _
  exact Set.infinite_univ (((List.finite_toSet _).image point).subset covers)

theorem univ_not_member (p : Checked) : ¬ member univSet (point p) := by
  rw [member_point]
  exact fun ⟨a,_,e⟩ => point_ne_univ a e

abbrev Class := Query Checked
noncomputable def extension (q : Class) : N := setOfFormula (formula point q)

theorem mem_extension (x : N) (q : Class) :
    member x (extension q) ↔ realize (formula point q) (fun _ => x) :=
  member_setOfFormula _ _

/-- Either one conjunct bounds the solution set. For disjunction
both sides must be bounded. -/
def cover : Class → Option (List Checked)
  | .all | .self | .contains _ => none
  | .equal p => some [p]
  | .inside p => some (children p)
  | .both a b => (cover a).or (cover b)
  | .either a b => return (← cover a) ++ (← cover b)

def Covered (x : N) (ps : List Checked) : Prop :=
  ∀ y, member y x → ∃ p ∈ ps, point p = y

theorem mem_both (x : N) (a b : Class) :
    member x (extension (.both a b)) ↔ member x (extension a) ∧ member x (extension b) := by
  simp only [mem_extension,formula,realize]

theorem mem_either (x : N) (a b : Class) :
    member x (extension (.either a b)) ↔ member x (extension a) ∨ member x (extension b) := by
  simp only [mem_extension,formula,realize]

theorem covered (q : Class) {ps : List Checked} (eq : cover q = some ps) :
    Covered (extension q) ps := by
  induction q generalizing ps with
  | all | self | contains _ => contradiction
  | equal a =>
    cases eq
    exact fun y h => ⟨a,List.mem_cons_self,((mem_extension ..).mp h).symm⟩
  | inside a =>
    cases eq
    exact fun y h => (member_point y a).mp ((mem_extension ..).mp h)
  | both a b left right =>
    intro y h
    obtain ⟨ha,hb⟩ := (mem_both ..).mp h
    rw [cover] at eq
    cases ea : cover a with
    | none => rw [ea] at eq; exact right eq y hb
    | some xs => rw [ea] at eq; cases eq; exact left ea y ha
  | either a b left right =>
    simp only [cover,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at eq
    obtain ⟨xs,ex,ys,ey,rfl⟩ := eq
    intro y h
    rcases (mem_either ..).mp h with yes | yes
    · obtain ⟨p,hp,rfl⟩ := left ex y yes
      exact ⟨p,List.mem_append_left _ hp,rfl⟩
    · obtain ⟨p,hp,rfl⟩ := right ey y yes
      exact ⟨p,List.mem_append_right _ hp,rfl⟩

theorem covered_omits {x : N} {ps : List Checked} (h : Covered x ps) : ¬ member univSet x := by
  intro hit
  obtain ⟨p,_,eq⟩ := h _ hit
  exact point_ne_univ p eq

theorem uncovered (q : Class) (h : cover q = none) : member univSet (extension q) := by
  induction q with
  | all => exact (mem_extension ..).mpr rfl
  | self => exact (mem_extension ..).mpr member_univ_self
  | contains p => exact (mem_extension ..).mpr (member_univ _)
  | equal _ | inside _ => contradiction
  | both a b left right =>
    apply (mem_both ..).mpr
    rw [cover] at h
    cases ea : cover a with
    | none => rw [ea] at h; exact ⟨left ea,right h⟩
    | some xs => rw [ea] at h; contradiction
  | either a b left right =>
    apply (mem_either ..).mpr
    cases ea : cover a with
    | none => exact Or.inl (left ea)
    | some xs =>
      cases eb : cover b with
      | none => exact Or.inr (right eb)
      | some ys => simp [cover,ea,eb] at h

theorem cover_iff (q : Class) :
    cover q = none ↔ member univSet (extension q) := by
  refine ⟨uncovered q, fun h => ?_⟩
  cases e : cover q with
  | none => rfl
  | some _ => exact (covered_omits (covered q e) h).elim

theorem broad_ne {x : N} (big : member univSet x) (p : Checked) : x ≠ point p := by
  rintro rfl
  exact univ_not_member p big

theorem broad_outside {x : N} (big : member univSet x) (p : Checked) :
    ¬ member x (point p) := by
  rw [member_point]
  exact fun ⟨a,_,e⟩ => broad_ne big a e.symm

/-- The extension of a named class can be compared with a finite
picture without constructing a new graph. Check both inclusions. -/
def matchesPoint (q : Class) (p : Checked) : Bool :=
  match cover q with
  | none => false
  | some xs =>
      xs.all (fun a => !(decideAt a q) || membership a p) &&
        (children p).all (fun a => decideAt a q)

theorem decideAt_iff (p : Checked) (q : Class) :
    decideAt p q = true ↔ member (point p) (extension q) := decides _ _

theorem matchesPoint_iff (q : Class) (p : Checked) :
    matchesPoint q p = true ↔ extension q = point p := by
  unfold matchesPoint
  cases h : cover q with
  | none => exact iff_of_false Bool.false_ne_true (broad_ne (uncovered q h) p)
  | some xs =>
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      Partition.finite_test,decideAt_iff]
    constructor
    · rintro ⟨le,ge⟩
      apply member_ext
      intro z
      constructor
      · intro hz
        obtain ⟨a,ha,rfl⟩ := covered q h _ hz
        exact (le a ha).resolve_left (by rw [(decideAt_iff a q).mpr hz]; decide)
      · intro hz
        obtain ⟨a,ha,rfl⟩ := (member_point z p).mp hz
        exact ge a ha
    · intro eq
      constructor
      · intro a _
        cases d : decideAt a q
        · exact Or.inl rfl
        · have mem := (decideAt_iff ..).mp d
          rw [eq] at mem
          exact Or.inr mem
      · intro a ha
        rw [eq,member_point]
        exact ⟨a,ha,rfl⟩

def inPoint (q : Class) (p : Checked) :=
  (children p).any (matchesPoint q)

theorem inPoint_iff (q : Class) (p : Checked) :
    inPoint q p = true ↔ member (extension q) (point p) := by
  simp only [inPoint,List.any_eq_true,matchesPoint_iff,member_point]
  simp only [eq_comm]

end Mettapedia.SetTheory.Hyperuniverse.PositiveTests
