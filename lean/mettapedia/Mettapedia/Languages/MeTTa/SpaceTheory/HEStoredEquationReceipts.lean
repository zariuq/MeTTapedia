module

public import Mettapedia.Languages.MeTTa.HE.EquationFreshening
public import Mettapedia.Languages.MeTTa.HE.ContextualData

/-! # Observing a bounded HE equation lookup before evaluating a body

An alternative names its physical occurrence in this lookup, not just its
head, body or ordinal among successes. The raw equation stays inert; fresh
pattern, fresh body and returned bindings belong to the call. A position
is snapshot-relative; it is not an immutable ID across space edits. -/

@[expose] public section

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEStoredEquationReceipts
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.HE
open Spec.Eval.Steps (EquationWork)

def results (avoid : List String) (query : Atom) (fuel i : Nat) (stored : Atom) : List EquationWork :=
  if fuel = 0 then [] else match stored with
  | .expression [.symbol "=",lhs,rhs] =>
    let opened := freshenEquationAvoiding avoid i lhs rhs
    let pat := opened.1
    let body := opened.2
    (matchAtoms query pat fuel).flatMap fun matched =>
      (mergeBindings matched Bindings.empty fuel).filterMap fun frame =>
        if frame.hasLoop then none else some ⟨i,lhs,rhs,pat,body,frame⟩
  | _ => []

def scan (avoid : List String) (query : Atom) (fuel : Nat) (atoms : List Atom) (start := 0) :=
  atoms.zipIdx start |>.flatMap fun (atom,i) => results avoid query fuel i atom

def answer (w : EquationWork) := (w.body,w.bindings)

/-- Exact ordered erasure to the independently defined HE scoped query,
including fuel zero, misses, multiplicity, and the precise binding record.
An empty bounded list is not evidence that an unbounded query completed. -/
theorem scan_exact (avoid : List String) (space : Space) (query : Atom) (fuel : Nat) :
    (scan avoid query fuel space.atoms).map answer = queryEquationsAvoiding avoid space query fuel := by
  cases fuel with
  | zero => simp [scan,results,queryEquationsAvoiding]
  | succ n =>
    simp only [scan,queryEquationsAvoiding,List.map_flatMap]
    apply List.flatMap_congr
    rintro ⟨atom,i⟩ _
    simp only [results,Nat.succ_ne_zero,ite_false]
    split
    · simp [List.map_flatMap,List.map_filterMap,apply_ite,answer]
    · split <;> simp_all

/-- Scanning a newly appended suffix does not disturb the old selections.
Its ordinals start after *all* old occurrences, not only the equations
or those that matched. This is a fresh lookup, not a rescan of pending work. -/
theorem scan_append (avoid : List String) (query : Atom) (fuel start : Nat) (xs ys : List Atom) :
    scan avoid query fuel (xs++ys) start =
      scan avoid query fuel xs start ++ scan avoid query fuel ys (start+xs.length) := by
  simp [scan,List.zipIdx_append]

private theorem from_slot {av q n i raw w} (hit : w ∈ results av q n i raw) :
    w.position=i := by
  unfold results at hit
  split at hit
  · simp at hit
  · split at hit
    · simp only [List.mem_flatMap,List.mem_filterMap] at hit
      obtain ⟨_,_,_,_,h⟩ := hit
      split at h
      · contradiction
      · exact congrArg EquationWork.position (Option.some.inj h).symm
    · simp at hit

/-- Check a *canonical* receipt against the referenced physical occurrence.
Different fresh-name conventions require an explicit correspondence fixing
the caller, not dropping variable names or bindings from this comparison. -/
def accepts (av : List String) (s : Space) (q : Atom) (fuel : Nat) (w : EquationWork) : Bool :=
  match s.atoms[w.position]? with
  | none => false
  | some raw => (results av q fuel w.position raw).any fun v =>
      decide (ContextualData.equationWorkData v = ContextualData.equationWorkData w)

theorem accepts_iff (av : List String) (s : Space) (q : Atom) (fuel : Nat) (w : EquationWork) :
    accepts av s q fuel w = true ↔ w ∈ scan av q fuel s.atoms := by
  simp only [scan,List.mem_flatMap]
  constructor
  · intro yes
    unfold accepts at yes
    split at yes
    · contradiction
    · rename_i raw h
      obtain ⟨v,member,same⟩ := List.any_eq_true.mp yes
      obtain rfl := ContextualData.equationWorkData_injective (of_decide_eq_true same)
      exact ⟨(raw,v.position),List.mem_zipIdx_iff_getElem?.mpr h,member⟩
  · rintro ⟨⟨raw,i⟩,atIndex,hit⟩
    have pos := from_slot hit
    have atPos := List.mem_zipIdx_iff_getElem?.mp atIndex
    simp only [accepts,pos,atPos,List.any_eq_true,decide_eq_true_eq]
    exact ⟨w,hit,rfl⟩

def names (pair : Atom × Atom) :=
  (Spec.Match.SolutionTheory.encodeModelAtom pair.1).vars ++
    (Spec.Match.SolutionTheory.encodeModelAtom pair.2).vars

/-- A second use can avoid all still-visible names of the first one, including
variables occurring only in its RHS. -/
theorem reopen_apart (avoid extra : List String) (i j : Nat) (lhs rhs : Atom) :
    let first := freshenEquationAvoiding avoid i lhs rhs
    let next := freshenEquationAvoiding (names first ++ extra) j lhs rhs
    ∀ name ∈ names next, name ∉ names first ∧ name ∉ extra := by
  intro first next name used
  have apart := EquationFreshening.freshRule_variables_avoid (names first ++ extra) j lhs rhs name used
  simpa using apart

end Mettapedia.Languages.MeTTa.SpaceTheory.HEStoredEquationReceipts
