module

public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenEquationResume
public import Mettapedia.Machines.Cursor.ProjectedStampedIndex

/-!
# Stamped public clause lookup with PeTTa's attempt order

Index only the exact head-and-arity filter already performed by the
source. Every candidate still enters the original two-way matcher and
gets its original use, including a candidate that clashes. Installed
clauses remain a separate prefix. The index knows neither demand nor
body evaluation, and does not decide whether a call is saturated.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaStampedEquationPostings

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
open SpaceSemantics (Equation Program)
open PeTTaOpenEquationOrigins (View Occurrence Opening select)
open Mettapedia.Machines.Cursor
open StampedSnapshots (Store Reader Machine Event Admissible run)
open StampedSnapshotsIndex (Index Valid keyMatch)
open ProjectedStampedIndex (entries Entries ordinal)
open PeTTaPresentation (readEquation)

abbrev Key := String × Nat

def accepts (q : Key) (e : Equation) : Bool :=
  e.head == q.1 && e.arguments.length == q.2

def keys (a : Atom) : List Key :=
  (readEquation a).toList.map fun e => (e.head,e.arguments.length)

def stored (rank : Nat → Nat) (e : Nat × Atom) : Option Occurrence :=
  (readEquation e.2).map (fun q => ⟨.stored (rank e.1),q⟩)

private theorem field (q : Key) (a : Atom) :
    ProjectedStampedIndex.readsKey keys 0 q a = ((readEquation a).map (accepts q)).getD false := by
  obtain ⟨head,arity⟩ := q
  cases h : readEquation a with
  | none => simp [ProjectedStampedIndex.readsKey,keyMatch,keys,h]
  | some e =>
    apply Bool.eq_iff_iff.mpr
    simp [ProjectedStampedIndex.readsKey,keyMatch,keys,accepts,h,Prod.mk.injEq]

def installed (equations : List Equation) (q : Key) : List Occurrence :=
  (View.mk [] equations).candidates q.1 q.2

/-- Raw occurrence order is kept. The returned rank belongs to the
reader's visible list, not to the append-only slot table. -/
theorem stored_word (es : Entries Atom) (distinct : (es.map Prod.fst).Nodup) (q : Key) :
    ((es.filter (fun a => ProjectedStampedIndex.readsKey keys 0 q a.2)).filterMap (stored (ordinal es))) =
      (View.mk (es.map Prod.snd) []).candidates q.1 q.2 := by
  rw [View.candidates,View.entries]
  simp only [List.zipIdx_nil,List.map_nil,List.nil_append,PeTTaStoredApplication.declarations]
  rw [List.zipIdx_map,List.map_filterMap,List.filter_filterMap]
  have gather : (es.zipIdx.filter
      (fun p => ProjectedStampedIndex.readsKey keys 0 q p.1.2)).map Prod.fst =
        es.filter (fun a => ProjectedStampedIndex.readsKey keys 0 q a.2) := by
    change (es.zipIdx.filter ((fun a : Nat × Atom => ProjectedStampedIndex.readsKey keys 0 q a.2) ∘
      Prod.fst)).map Prod.fst = _
    rw [← List.filter_map,List.zipIdx_map_fst]
  rw [← gather,List.filterMap_map,List.filterMap_filter,List.filterMap_map]
  apply List.filterMap_congr
  intro item mem
  obtain ⟨⟨slot,raw⟩,i⟩ := item
  have original : es[i]? = some (slot,raw) := List.mem_zipIdx_iff_getElem?.mp mem
  have atRank : ordinal es slot = i := ProjectedStampedIndex.ordinal_at es distinct original
  change (if ProjectedStampedIndex.readsKey keys 0 q raw then stored (ordinal es) (slot,raw) else none) = _
  rw [field]
  cases parsed : readEquation raw with
  | none => simp [parsed,Option.filter]
  | some e => cases keep : accepts q e <;> simp [stored,parsed,atRank,accepts,Option.filter]

/-- Missing coverage is separate from finding no candidate. Installed
clauses are supplied by the entry, not materialized in a guest space. -/
def candidates (s : Store Atom) (idx : Index Key) (r : Reader) (code : List Equation) (q : Key) :
    Option (List Occurrence) :=
  (ProjectedStampedIndex.read s idx r 0 q).map fun public_ =>
    installed code q ++ public_.filterMap (stored (ordinal (entries s r)))

theorem candidates_exact (s : Store Atom) (idx : Index Key) (r : Reader)
    (ok : Valid (ProjectedStampedIndex.encode keys s) idx) (covered : r.ceiling ≤ idx.coverage)
    (code : List Equation) (q : Key) :
    candidates s idx r code q = some ((View.mk ((entries s r).map Prod.snd) code).candidates q.1 q.2) := by
  rw [candidates,ProjectedStampedIndex.read_exact keys s idx ok,ite_eq_left covered,Option.map_some,
    stored_word _ (ProjectedStampedIndex.distinct_slots s r)]
  simp [installed,View.candidates,View.entries,List.filter_append,PeTTaStoredApplication.declarations]

/-- Read coverage first, then use PeTTa's existing selection. The
count is the source's allocation interval on a completed selection,
not the number of successes or of visits before an exhaustion.
A covered solver exhaustion is distinct from an uncovered search. -/
def openFrom (s : Store Atom) (idx : Index Key) (r : Reader) (code : List Equation)
    (head : String) (env : Subst) (values : List Atom) (use : Nat) :
    Option (Option (List Opening) × Nat) :=
  (candidates s idx r code (head,values.length)).map fun ps => (select env values use ps,ps.length)

theorem open_exact (s : Store Atom) (idx : Index Key) (r : Reader)
    (ok : Valid (ProjectedStampedIndex.encode keys s) idx) (covered : r.ceiling ≤ idx.coverage)
    (code : List Equation) (head : String) (env : Subst) (values : List Atom) (use : Nat) :
    let ps := (View.mk ((entries s r).map Prod.snd) code).candidates head values.length
    openFrom s idx r code head env values use = some (select env values use ps,ps.length) := by
  rw [openFrom,candidates_exact s idx r ok covered]
  rfl

theorem historical_open (m : Machine Atom) (idx : Index Key)
    (ok : Valid (ProjectedStampedIndex.encode keys m.store) idx) (full : idx.coverage = m.store.next)
    (events : List (Event Atom)) (r : Reader) (entry : Admissible m.store r) (code : List Equation)
    (head : String) (env : Subst) (values : List Atom) (use : Nat) :
    openFrom (run m events).1.store (events.foldl (ProjectedStampedIndex.maintain keys) idx) r code head env values use =
      openFrom m.store idx r code head env values use := by
  obtain ⟨_,same⟩ := ProjectedStampedIndex.historical m events entry
  simp only [openFrom,candidates,ProjectedStampedIndex.historical_read keys m idx ok full events r entry,same]

/-- Use a checked indexed word in the actual saturated dynamic
application. Admission stays with that rule: the index neither
resolves the callee nor decides that a primitive should be called. -/
theorem dynamic_from_index (registry : Program) (c : Unifying.Configuration)
    (s : Store Atom) (idx : Index Key) (r : Reader) (head : String) (env : Subst) (callee : Atom)
    (supplied : List Atom) (xs : List Opening) (attempts : Nat)
    (stateView : (entries s r).map Prod.snd = c.state.core)
    (valid : Valid (ProjectedStampedIndex.encode keys s) idx) (covered : r.ceiling ≤ idx.coverage)
    (site : c.control = .dynamic env callee supplied) (resolved : Unifying.resolve env callee = .symbol head)
    (dataHead : (Eval.ioHead head || StdLib.known head) = false)
    (registered : (Unifying.codeEquations c.state c.privateCode).any (·.head == head) = true)
    (saturated : supplied.length ∈ Eval.arities (Unifying.runtimeRegistry registry c.state c.privateCode) head)
    (checked : openFrom s idx r c.privateCode head env (supplied.map (Unifying.resolve env)) c.uses =
      some (some xs,attempts)) :
    Unifying.Transition registry c {c with
      control := .sequence (xs.map Opening.control) []
      uses := c.uses + attempts
      frames := .dynamicCall :: c.frames} := by
  let ps := (View.mk c.state.core c.privateCode).candidates head supplied.length
  have opened := open_exact s idx r valid covered c.privateCode head env (supplied.map (Unifying.resolve env)) c.uses
  simp only [stateView,List.length_map] at opened
  change _ = some (select env (supplied.map (Unifying.resolve env)) c.uses ps,ps.length) at opened
  have matched := Prod.mk.inj (Option.some.inj (opened.symm.trans checked))
  rw [← matched.2]
  exact PeTTaOpenEquationOrigins.dynamic_capture registry c head env callee supplied
    site resolved dataHead registered saturated xs matched.1

end Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaStampedEquationPostings
