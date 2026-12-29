module

public import Mettapedia.GSLT.Compilation.Correctness.ResultDependencies

/-!
# When the result template can use direct movement

The comparison at every position is made before building the result.
A whole collection variable still has to supply a concrete run at the
binding site to use this shortcut. In particular a missing sequence
cannot be replaced by an empty one.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ResultDependencies

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep CaptureBindingSpec
open OccurrenceDependencies
open ScopedPatterns

variable {α : Type} (sites : Pattern) (bs : Bindings) (route : Annotate Passage)

/-- A remainder also needs the right shape and collection kind.
For ordinary occurrences the declared and supplied sorts may vary. -/
def accepts (name : String) (path : List ℕ) (d : ℕ) (kind : Option CollType) : Bool :=
  match bs.lookup name with
  | none => false
  | some value =>
    movable sites name d (route name path d) &&
      kind.all (fun k => (closedElements k value).isSome)

def tests (o : SpineOccurrence) : Bool :=
  accepts sites bs route o.occurrence.name o.occurrence.path o.depth o.restKind

def check (p : Pattern) : Bool :=
  (spineOccurrences (fun _ => 0) .right [] 0 p).all (tests sites bs route)

theorem accepts_iff (name : String) (path : List ℕ) (d : ℕ) (kind : Option CollType) :
    accepts sites bs route name path d kind ↔
      (∀ t, (route name path d).act t = (displacement (captureDepth name 0 sites) d).read t) ∧
      ∃ v, bs.lookup name = some v ∧
        ∀ k, kind = some k → ∃ xs, v = .collection k xs none := by
  rw [← movable_iff]
  cases found : bs.lookup name with
  | none => simp [accepts, found]
  | some v =>
    cases kind with
    | none => simp [accepts, found]
    | some k =>
      have form : (closedElements k v).isSome ↔ ∃ xs, v = .collection k xs none := by
        cases v <;> simp [closedElements]
        rename_i tail
        cases tail <;> simp
      simp only [accepts, found, Option.all_some, Bool.and_eq_true, form]
      simp

variable (mark : Annotate α) (fetch : α → Option Pattern)

def Reads : Prop :=
  ∀ name path d, fetch (mark name path d) = (bs.lookup name).bind (route name path d).act

theorem movement_ready (name : String) (d : ℕ) :
    ready (.move ((captureDepth name 0 sites).getD d) d) := by
  rw [ready_iff]
  exact ⟨.moving _ _,rfl,rfl⟩

variable {sites bs route mark fetch}

theorem value_direct (read : Reads bs route mark fetch) {name path d}
    (ok : accepts sites bs route name path d none) :
    (useValues fetch).value (mark name path d) = (useBindings bs).value (moved sites name path d) := by
  obtain ⟨acts, v, got, _⟩ := (accepts_iff _ _ _ _ _ _ _).mp ok
  have ready := read name path d
  rw [got, Option.bind_some, acts] at ready
  obtain ⟨⟨key,w⟩, h, rfl⟩ := Option.map_eq_some_iff.mp got
  simp only [useValues, useBindings, moved, h]
  exact ready

theorem tail_direct (read : Reads bs route mark fetch) {name path d k}
    (ok : accepts sites bs route name path d (some k)) :
    (useValues fetch).rest k (mark name path d) =
      (useBindings bs).rest k (moved sites name path d) := by
  obtain ⟨acts, v, got, shape⟩ := (accepts_iff _ _ _ _ _ _ _).mp ok
  obtain ⟨xs, eq⟩ := shape k rfl
  subst v
  have valid : ready (route name path d) := by
    have can : movable sites name d (route name path d) := (movable_iff _ _ _ _).mpr acts
    rw [movable, transports_iff] at can
    unfold ready
    rw [can]
    exact movement_ready sites name d
  have evaluated := read name path d
  rw [got, Option.bind_some, (distributed_iff _).mp valid] at evaluated
  obtain ⟨⟨key, value⟩, h, same⟩ := Option.map_eq_some_iff.mp got
  change value = _ at same
  subst value
  have eqAction := funext acts
  simp only [useValues, useBindings, moved, h, evaluated, restContribution, eqAction,
    beq_self_eq_true, ↓reduceIte]
  cases xs.mapM (displacement (captureDepth name 0 sites) d).read <;> simp

theorem suffix_direct (read : Reads bs route mark fetch) {path d k}
    (tail : Option String)
    (ok : ∀ o ∈ tail.toList.map (fun x =>
      (⟨⟨x, .right, path, captureSpine 0 d⟩, d, some k⟩ : SpineOccurrence)), tests sites bs route o) :
    (useValues fetch).suffix k (tail.map fun x => mark x path d) =
      (useBindings bs).suffix k (tail.map fun x => moved sites x path d) := by
  cases tail with
  | none => rfl
  | some x =>
    have last := ok ⟨⟨x, .right, path, captureSpine 0 d⟩, d, some k⟩ List.mem_cons_self
    exact tail_direct read (sites := sites) (name := x) (path := path) (d := d) (k := k) last

mutual
theorem build_direct (read : Reads bs route mark fetch) : ∀ (path : List ℕ) (d : ℕ) (p : Pattern),
    (∀ o ∈ spineOccurrences (fun _ => 0) .right path d p, tests sites bs route o) →
    build (useValues fetch) (lowerAt mark path d p) =
      build (useBindings bs) (lowerAt (moved sites) path d p)
  | path,d,.fvar x,h =>
    value_direct read (sites := sites) (name := x) (path := path) (d := d)
      (h ⟨⟨x, .right, path, captureSpine 0 d⟩, d, none⟩ List.mem_cons_self)
  | _,_,.bvar _,_ => rfl
  | path,d,.apply c xs,h => by
    simp only [lowerAt, build, list_direct read path d 0 xs h]
  | path,d,.lambda x t,h => by
    simp only [lowerAt, build, build_direct read (path ++ [0]) (d+1) t h]
  | path,d,.multiLambda n ns t,h => by
    simp only [lowerAt, build, build_direct read (path ++ [0]) (d+n) t h]
  | path,d,.subst t u,h => by
    rw [spineOccurrences] at h
    simp only [lowerAt, build, build_direct read (path ++ [0]) (d+1) t
      (fun o m => h o (List.mem_append.mpr (.inl m))), build_direct read (path ++ [1]) d u
      (fun o m => h o (List.mem_append.mpr (.inr m)))]
  | path,d,.collection k xs r,h => by
    rw [spineOccurrences] at h
    have suffix := suffix_direct read (sites := sites) (k := k) (path := path ++ [xs.length]) (d := d)
      r (fun o m => h o (List.mem_append.mpr (.inr m)))
    simp only [lowerAt, build, suffix, list_direct read path d 0 xs
      (fun o m => h o (List.mem_append.mpr (.inl m)))]
termination_by structural _ _ p _ => p

theorem list_direct (read : Reads bs route mark fetch) : ∀ (path : List ℕ) (d i : ℕ) (xs : List Pattern),
    (∀ o ∈ spineOccurrencesList (fun _ => 0) .right path d i xs, tests sites bs route o) →
    buildList (useValues fetch) (lowerList mark path d i xs) =
      buildList (useBindings bs) (lowerList (moved sites) path d i xs)
  | _,_,_,[],_ => rfl
  | path,d,i,x::xs,h => by
    rw [spineOccurrencesList] at h
    simp only [lowerList, buildList, build_direct read (path ++ [i]) d x
      (fun o m => h o (List.mem_append.mpr (.inl m))), list_direct read path d (i+1) xs
      (fun o m => h o (List.mem_append.mpr (.inr m)))]
termination_by structural _ _ _ xs _ => xs
end

theorem direct (read : Reads bs route mark fetch) {p : Pattern} (ok : check sites bs route p) :
    build (useValues fetch) (lowerAt mark [] 0 p) = applyBindingsMoved? sites bs 0 p := by
  rw [build_direct read [] 0 p (List.all_eq_true.mp ok), build_moved]

end Mettapedia.GSLT.Compilation.Correctness.ResultDependencies
