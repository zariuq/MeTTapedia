module

public import Mettapedia.GSLT.Compilation.Correctness.DependentPrograms
public import Mettapedia.GSLT.LanguageDef.ModuleSource.JointScopes

/-!
# Lexical positions of dependent judgments at a join

One slot in the registered signature belongs to each object declaration.
Every application can name just the slots supplied by its parents, in
their spelling there. Other slots keep their positions. The combined signature supplies
previously unresolved terms after the applications have joined.
The history of a shared declaration can therefore branch.
Each branch must still have a typed interpretation at the common target.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Shared

open Mettapedia.GSLT.LanguageDef
open ModuleSource
open ModuleSource.JointDeclarations (Result ComponentAt Application)
open ModuleSource.JudgmentTelescopes (Section headers inferences)
open ConstructorNames (Registry Named Positions)
open LbnfDecode (Decode)
open SortReadback (bind_ok)

def offered (i : Nat) (xs : Registry) : Option Named := do
  let x ← xs[i]?
  guard x.available
  return x

def inherited (parents : List Registry) (i : Nat) (x : Named) :=
  ((parents.filterMap (offered i)).head?).getD {x with available := false}

theorem visible (parents : List Registry) (i : Nat) (x : Named) :
    (inherited parents i x).available ↔
      ∃ xs ∈ parents, ∃ d, xs[i]? = some d ∧ d.available := by
  have supply (xs : Registry) (d : Named) :
      offered i xs = some d ↔ xs[i]? = some d ∧ d.available := by
    unfold offered
    cases xs[i]? with
    | none => simp
    | some a => cases m : a.available <;> simp [guard,m] <;> grind
  unfold inherited
  cases h : parents.filterMap (offered i) with
  | nil =>
    constructor
    · intro seen; contradiction
    · rintro ⟨xs,mem,d,here⟩
      have valid := List.mem_filterMap.mpr ⟨xs,mem,(supply xs d).mpr here⟩
      exact False.elim (List.not_mem_nil (h ▸ valid))
  | cons d more =>
    have valid : d ∈ parents.filterMap (offered i) := by simp [h]
    obtain ⟨xs,mem,here⟩ := List.mem_filterMap.mp valid
    obtain ⟨present,yes⟩ := (supply xs d).mp here
    exact ⟨fun _ => ⟨xs,mem,d,present,yes⟩,fun _ => yes⟩

def inheritAt (parents : List Registry) (xs : Registry) :=
  xs.mapIdx (inherited parents)

/-- A retained name is a declaration of an actual parent in this
slot. The choice is well defined even when a sibling also inherited
the original declaration. -/
theorem supplied {parents : List Registry} {xs : Registry} {i : Nat} {d : Named}
    (seen : (inheritAt parents xs)[i]? = some d) (used : d.available) :
    ∃ ys ∈ parents, ys[i]? = some d := by
  rw [inheritAt,List.getElem?_mapIdx] at seen
  obtain ⟨x,_,rfl⟩ := Option.map_eq_some_iff.mp seen
  unfold inherited at used ⊢
  cases h : parents.filterMap (offered i) with
  | nil => simp [h] at used
  | cons d more =>
    have valid : d ∈ parents.filterMap (offered i) := by simp [h]
    obtain ⟨ys,mem,yes⟩ := List.mem_filterMap.mp valid
    refine ⟨ys,mem,?_⟩
    simp only [offered,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at yes
    obtain ⟨_,atSite,_,_,rfl⟩ := yes
    exact atSite

structure State where
  current : Registry := []
  saved : List (Application × Registry) := []
  states : List Registry := []
  sections : List Section := []

def parent (s : State) (i : Application) : Decode Registry :=
  match s.saved.lookup i with
  | some xs => .ok xs
  | none => .error "a preceding lexical scope is missing"

def enter (s : State) (part : ComponentAt) : Decode State := do
  let sources ← part.parents.mapM (parent s)
  let before := inheritAt sources s.current
  let (after,views) ← ConstructorNames.history before part.body
  return ⟨after,(part.name,after) :: s.saved,s.states ++ views,
    s.sections ++ JudgmentTelescopes.locate s.states.length part.body⟩

theorem issued {s next : State} {part : ComponentAt} (done : enter s part = .ok next) :
    ∃ sources views, part.parents.mapM (parent s) = .ok sources ∧
      ConstructorNames.history (inheritAt sources s.current) part.body = .ok (next.current,views) ∧
      next.states = s.states ++ views ∧
      next.sections = s.sections ++ JudgmentTelescopes.locate s.states.length part.body := by
  unfold enter at done
  obtain ⟨ps,parents,more⟩ := bind_ok done
  obtain ⟨⟨xs,states⟩,checked,ok⟩ := bind_ok more
  obtain rfl := Except.ok.inj ok
  exact ⟨ps,states,parents,checked,rfl,rfl⟩

/-! Declarations may use an object supplied by another component.
A directive edits only a lexical predecessor. Only after applying all
directives do we look up additional names in the combined signature.
A visible local spelling takes precedence at its slot and against a
new declaration that reuses its name. -/
namespace Objects

open ConstructorNames (Spelling Version)

variable {A : Type} (key : A → ConstructorNames.Kind × String) (active : A → Bool) (hide : A → A)

def expose (all prior : List A) : List A :=
  all.mapIdx fun i x =>
    match prior[i]?.filter active with
    | some original => original
    | none => if prior.any (fun y => active y && key y == key x) then hide x else x

theorem lexical {all prior : List A} {i : Nat} {x y : A}
    (target : all[i]? = some x) (old : prior[i]? = some y) (seen : active y) :
    (expose key active hide all prior)[i]? = some y := by
  simp [expose,List.getElem?_mapIdx,target,old,Option.filter,seen]

theorem global {all prior : List A} {i : Nat} {x : A}
    (target : all[i]? = some x) (unused : prior[i]?.filter active = none)
    (fresh : ∀ y ∈ prior, active y → key y ≠ key x) :
    (expose key active hide all prior)[i]? = some x := by
  have none : prior.any (fun y => active y && key y == key x) = false := by
    rw [Bool.eq_false_iff]
    intro collision
    obtain ⟨y,m,h⟩ := List.any_eq_true.mp collision
    obtain ⟨yes,equal⟩ := Bool.and_eq_true_iff.mp h
    exact fresh y m yes (beq_iff_eq.mp equal)
  simp [expose,List.getElem?_mapIdx,target,unused,none,-List.any_eq_true]

theorem shadow {all prior : List A} {i : Nat} {x y : A}
    (target : all[i]? = some x) (unused : prior[i]?.filter active = none)
    (old : y ∈ prior) (seen : active y) (same : key y = key x) :
    (expose key active hide all prior)[i]? = some (hide x) := by
  have earlier : prior.any (fun z => active z && key z == key x) :=
    List.any_eq_true.mpr ⟨y,old,by simp [seen,same]⟩
  simp [expose,List.getElem?_mapIdx,target,unused,earlier,-List.any_eq_true]

def version (xs : Registry) (v : Version) : Version :=
  let names := expose (fun s : Spelling => (s.kind,s.label)) (·.available)
    (fun s => {s with available := false}) (ConstructorNames.vocabulary xs) v.visible
  {v with visible := names}

def scope (xs earlier : Registry) : Registry :=
  let names := expose (fun s : Named => (s.kind,s.label)) (·.available)
    (fun s => {s with available := false}) xs earlier
  names.map fun s => {s with active := version xs s.active,prior := s.prior.map (version xs)}

end Objects

def install (states : List Registry)
    (extras : DependentFormation.Table
      Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tower.Head := []) :
    Decode Entry := do
  match last : states.getLast? with
  | none => throw "empty dependent application"
  | some xs =>
    unless xs.all (·.available) do throw "a declaration is missing at the selected root"
    let target := Objects.scope xs xs
    let positions := states.map (Objects.scope xs)
    have final : positions.getLast? = some target := by simp [positions,target,last]
    match issued : positions.mapM (ConstructorNames.reading target) with
    | none => throw "a branch changed a dependent field, binder order or result"
    | some views => atPositions (xs := target) ⟨positions,views,issued,final⟩ extras

def compile (name : Path) (layout : Result) : Decode Language := do
  let s ← layout.components.foldlM enter {}
  let e ← install s.states (collectionProfiles s.sections)
  atEntry name s.sections e

private theorem names_locate (i : Nat) (bs : List Section) :
    (inferences (JudgmentTelescopes.locate i bs)).map (·.name) =
      (inferences bs).map (·.name) := by
  induction bs generalizing i with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [JudgmentTelescopes.locate,inferences,Function.comp_def,ih]

theorem retained {s t : State} {parts : List ComponentAt}
    (done : parts.foldlM enter s = .ok t) :
    (inferences t.sections).map (·.name) =
      (inferences s.sections).map (·.name) ++ (inferences (parts.flatMap (·.body))).map (·.name) := by
  induction parts generalizing s with
  | nil =>
    obtain rfl := Except.ok.inj done
    simp [inferences]
  | cons p ps ih =>
    rw [List.foldlM_cons] at done
    obtain ⟨u,first,tail⟩ := bind_ok done
    obtain ⟨_,_,_,_,_,eq⟩ := issued first
    rw [ih tail,eq]
    simp [JudgmentTelescopes.inferences_append,names_locate]

theorem order {name : Path} {layout : Result} {L}
    (yes : compile name layout = .ok L) :
    L.instructions.map Inference.label = (inferences layout.sections).map (·.name) := by
  unfold compile at yes
  obtain ⟨s,h,more⟩ := bind_ok yes
  obtain ⟨e,_,assembled⟩ := bind_ok more
  rw [(order_at assembled).2,retained h]
  rfl

#print axioms Objects.lexical
#print axioms Objects.global
#print axioms Objects.shadow
#print axioms visible
#print axioms supplied
#print axioms issued
#print axioms order

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Shared
