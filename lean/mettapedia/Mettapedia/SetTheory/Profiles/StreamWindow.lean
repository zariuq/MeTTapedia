module

public import Mettapedia.SetTheory.Profiles.LabelledEntries
public import Mettapedia.SetTheory.Hyperuniverse.StreamResolution

/-!
# A finite representative of a labelled stream observation

Members of the last group form a spine of states. Each points to
one labelled transition, except for the single unresolved tail.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.SetTheory.Profiles.StreamWindow

open Mettapedia.TypeTheory.MaterialSets.Hypersets
open ProfileGraphReadout.Presentations
open LabelledEntries
open Hyperuniverse.StreamResolution

variable {m : ℕ} (r : List (Fin m))

def table : Table m r.length (r.length+1) where
  label i := r[i]
  target i := node i.succ
  links j := if h : j.val < r.length then [entry ⟨j,h⟩] else [node j]

def picture := LabelledEntries.picture (table r) (node 0)
def state (i : Fin (r.length + 1)) := read (table r) (node i)

theorem end_state : state r (Fin.last r.length) = HSet.quineAtom := by
  apply HSet.eq_quineAtom_of_eq_singleton
  apply HSet.ext
  intro y
  rw [state,node_iff,HSet.mem_singleton]
  simp [table,eq_comm]

theorem step_state (i : Fin r.length) :
    state r i.castSucc = {HSet.kpair (NaturalOrdinalModel.ordinal r[i].val) (state r i.succ)} := by
  apply HSet.ext
  intro y
  rw [state,node_iff,HSet.mem_singleton]
  have next : (table r).links i.castSucc = [entry i] := by simp [table,i.isLt]
  rw [next]
  simp only [List.mem_singleton,exists_eq_left,read_entry]
  exact eq_comm

def labels := r.map Fin.val

theorem suffix (i : Fin (r.length+1)) :
    state r i = withLoop ((labels r).drop i.val) := by
  induction i using Fin.reverseInduction with
  | last =>
    rw [end_state]
    have nil : (labels r).drop (Fin.last r.length).val = [] :=
      List.drop_eq_nil_of_le (by simp [labels])
    rw [nil,withLoop]
  | cast i ih =>
    rw [step_state,ih]
    simp only [Fin.val_castSucc,Fin.val_succ,labels,← List.map_drop]
    rw [List.drop_eq_getElem_cons i.isLt,List.map_cons,withLoop]
    rfl

theorem interpreted : material (picture r) = withLoop (labels r) := by
  rw [picture,result]
  simpa only [state,Fin.val_zero,List.drop_zero] using suffix r 0

theorem exact_at (s : ℕ → ℕ) (d : ℕ) (ok : labels r = window s d) :
    Hyperuniverse.shadowAt (material (picture r)) d =
      Hyperuniverse.shadowAt (stream.{0} s) d := by
  rw [interpreted,ok,← display]

theorem cost :
    cells (picture r) = m*(m+1)/2 + 10*r.length + 2 := by
  rw [picture,charge]
  have one (i) : ((table r).links i).length = 1 := by
    simp only [table]; split <;> rfl
  simp only [one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  omega

def bounded (m : ℕ) (ns : List ℕ) : Option (List (Fin m)) :=
  ns.mapM fun i => if h : i < m then some ⟨i,h⟩ else none

theorem bounded_iff (xs : List ℕ) : bounded m xs = some r ↔ labels r = xs := by
  induction xs generalizing r with
  | nil => cases r <;> simp [bounded,labels]
  | cons x xs ih =>
    rw [bounded,List.mapM_cons]
    simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq]
    constructor
    · rintro ⟨a,h,l,map,rfl⟩
      split at h
      · cases h; exact congrArg (x :: ·) ((ih l).mp map)
      · contradiction
    · cases r with
      | nil => simp [labels]
      | cons a t =>
        intro h
        obtain ⟨rfl,rfl⟩ := List.cons.inj h
        exact ⟨a,by simp,t,(ih t).mpr rfl,rfl⟩

def screen (d : ℕ) (xs : List ℕ) : List ℕ :=
  xs.zipIdx.map fun p => min p.1 (budget d p.2)

theorem screen_eq (s : ℕ → ℕ) (d : ℕ) :
    screen d ((List.range (seenLabels d)).map s) = window s d := by
  apply List.ext_getElem
  · simp [screen,window]
  · intro i h k
    simp [screen,window,atDepth,List.getElem_zipIdx]

/-- The input labels are the original observations, before capping.
The dictionary width is checked against the supplied table size before
it can cause any enumeration. -/
def review (d m : ℕ) (xs : List ℕ) (p : Checked) : Bool :=
  if xs.length = seenLabels d ∧ m*(m+1)/2 + 10*xs.length + 2 = cells p then
    match bounded m (screen d xs) with
    | none => false
    | some ns => decide ((picture ns).val = p.val)
  else false

theorem review_iff (d m : ℕ) (xs : List ℕ) (p : Checked) :
    review d m xs p = true ↔ xs.length = seenLabels d ∧
      ∃ r : List (Fin m), labels r = screen d xs ∧ picture r = p := by
  constructor
  · intro test
    unfold review at test
    split at test <;> try contradiction
    rename_i ok
    split at test <;> try contradiction
    rename_i r hr
    exact ⟨ok.1,r,(bounded_iff ..).mp hr,Subtype.ext (of_decide_eq_true test)⟩
  · rintro ⟨len,r,ok,rfl⟩
    have same := congrArg List.length ok
    simp only [labels,screen,List.length_map,List.length_zipIdx] at same
    have size : m*(m+1)/2 + 10*xs.length + 2 = cells (picture r) := by rw [cost,same]
    rw [review,ite_eq_left ⟨len,size⟩,(bounded_iff ..).mpr ok]
    simp

theorem reviewed_at (s : ℕ → ℕ) {d m : ℕ} {p : Checked}
    (ok : review d m ((List.range (seenLabels d)).map s) p = true) :
    Hyperuniverse.shadowAt (material p) d = Hyperuniverse.shadowAt (stream.{0} s) d := by
  obtain ⟨_,r,h,rfl⟩ := (review_iff ..).mp ok
  exact exact_at r s d (h.trans (screen_eq s d))

theorem enough (s : ℕ → ℕ) (d : ℕ) :
    ∃ r : List (Fin (d+1)), review d (d+1)
        ((List.range (seenLabels d)).map s) (picture r) = true := by
  let code := fun i => (⟨atDepth d s i,by unfold atDepth budget; omega⟩ : Fin (d+1))
  let r := (List.range (seenLabels d)).map code
  refine ⟨r,(review_iff ..).mpr ⟨by simp,r,?_,rfl⟩⟩
  rw [screen_eq]
  simp [labels,r,code,window,Function.comp_def]

end Mettapedia.SetTheory.Profiles.StreamWindow
