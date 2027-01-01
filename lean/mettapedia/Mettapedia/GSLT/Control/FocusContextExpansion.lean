module

public import Mettapedia.GSLT.Control.AuthoredFocusSemantics

/-! # Elaborating a named seq directive into typed visual contexts -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.AuthoredEvaluation.Named
open Mettapedia.OSLF.MeTTaIL.Syntax
open Declaration (FieldContext fieldContexts)
open Focus (Mark)

def markAt (row : FieldContext) (q : Nat) : Mark :=
  if q = row.hole then .hole else if q ∈ row.prerequisites then .value else .wildcard

def display (arity : Nat) (row : FieldContext) := List.ofFn fun i : Fin arity => markAt row i
def expand (arity : Nat) (order : List Nat) := (fieldContexts [] order).map (display arity)

/-- An actual ordinary constructor field can be tested or selected. -/
def Ordinary (ps : List TermParam) (i : Nat) : Prop := ∃ name ty, ps[i]? = some (.simple name ty)

private theorem ordinary_bound {ps : List TermParam} {i : Nat} (ok : Ordinary ps i) : i < ps.length := by
  obtain ⟨_,_,h⟩ := ok
  exact (List.getElem?_eq_some_iff.mp h).1

private theorem indices_display {m : Mark} {q n : Nat} {r : FieldContext} :
    q ∈ indices (display n r) m ↔ q < n ∧ markAt r q = m := by
  rw [mem_indices,display,List.getElem?_ofFn]
  by_cases h : q < n <;> simp [h]

private theorem displayed (ps : List TermParam) (r : FieldContext)
    (fresh : r.hole ∉ r.prerequisites) (once : r.prerequisites.Nodup)
    (field : Ordinary ps r.hole) (guards : ∀ i ∈ r.prerequisites, Ordinary ps i) :
    let marks := display ps.length r
    let row : FieldContext := ⟨r.hole,indices marks .value⟩
    WrittenSite ps marks row ∧ Focus.shape row = Focus.shape r := by
  dsimp only
  have nodup (m : Mark) : (indices (display ps.length r) m).Nodup := List.nodup_range.filter _
  have one : (indices (display ps.length r) .hole).Perm [r.hole] := by
    apply (List.perm_ext_iff_of_nodup (nodup _) (by simp)).mpr
    intro q
    rw [indices_display]
    by_cases h : q = r.hole
    · simp [markAt,h,ordinary_bound field]
    · simp [markAt,h]; split <;> simp
  have all_ : (indices (display ps.length r) .value).Perm r.prerequisites := by
    apply (List.perm_ext_iff_of_nodup (nodup _) once).mpr
    intro q
    rw [indices_display]
    by_cases h : q = r.hole <;> by_cases g : q ∈ r.prerequisites <;>
      simp_all [markAt,ordinary_bound]
  refine ⟨⟨by simp [display],?_,one.eq_singleton,rfl⟩,Prod.ext rfl (Multiset.coe_eq_coe.mpr all_)⟩
  intro pair seen
  have someAt := List.mem_iff_getElem?.mp seen
  obtain ⟨i,at_⟩ := someAt
  obtain ⟨inside,same⟩ := List.getElem?_eq_some_iff.mp at_
  have hi : i < ps.length := by simpa [display] using inside
  obtain ⟨p,m⟩ := pair
  simp [List.getElem_zip,display,List.getElem_ofFn] at same
  obtain ⟨rfl,rfl⟩ := same
  by_cases hole : i = r.hole
  · obtain ⟨name,ty,typed⟩ := field
    exact Or.inr ⟨name,ty,by simpa [←hole,hi] using typed⟩
  · by_cases required : i ∈ r.prerequisites
    · obtain ⟨name,ty,typed⟩ := guards i required
      exact Or.inr ⟨name,ty,by simpa [hi] using typed⟩
    · exact Or.inl (by simp [markAt,hole,required])

private theorem display_rows (ps : List TermParam) (prior order : List Nat)
    (distinct : (prior ++ order).Nodup) (typed : ∀ i ∈ prior ++ order, Ordinary ps i) :
    ∃ rows, List.Forall₂ (WrittenSite ps) ((fieldContexts prior order).map (display ps.length)) rows ∧
      rows.map Focus.shape = (fieldContexts prior order).map Focus.shape := by
  induction order generalizing prior with
  | nil => exact ⟨[],.nil,rfl⟩
  | cons h rest ih =>
    have head : (prior ++ [h]).Nodup := by
      apply List.Nodup.of_append_left (l₂ := rest); simpa using distinct
    have once := List.nodup_cons.mp (List.nodup_append_comm.mp head)
    obtain ⟨t,read,equiv⟩ := ih (prior ++ [h]) (by simpa using distinct) (by simpa using typed)
    obtain ⟨rh,sh⟩ := displayed ps ⟨h,prior⟩ once.1 once.2 (typed h (by simp))
      (fun i inside => typed i (List.mem_append_left _ inside))
    refine ⟨_ :: t,List.Forall₂.cons rh read,?_⟩
    simp only [fieldContexts,List.map_cons,sh,equiv]

/-- Every distinct sequence of ordinary fields of the indicated constructor
has a visual spelling. Reading its patterns recovers the original sequence. -/
theorem expand_order (l : LanguageDef.Source) (head : String) (ps : List TermParam) (order : List Nat)
    (params : parameters l head = .ok ps) (once : order.Nodup) (typed : ∀ i ∈ order, Ordinary ps i) :
    focusOrder l head (expand ps.length order) = .ok ⟨head,order⟩ := by
  obtain ⟨g,found,rfl⟩ := (parameters_iff ..).mp params
  obtain ⟨rows,read,shapes⟩ := display_rows g.params [] order once typed
  exact (focusOrder_iff ..).mpr ⟨rfl,g,found,rows,read,once,List.Perm.of_eq shapes⟩

/-- An authored named sequence supplies the sorting and uniqueness facts
for its own visual expansion. Re-reading does not need a validation oracle. -/
theorem expand_fields (l : LanguageDef.Source) (head : String) (ps : List TermParam)
    (names : List String) (slots : List (Fin ps.length)) (params : parameters l head = .ok ps)
    (distinct : names.Nodup) (resolved : names.mapM (field head ps) = .ok slots) :
    focusOrder l head (expand ps.length (slots.map Fin.val)) = .ok ⟨head,slots.map Fin.val⟩ := by
  have pairs := Mettapedia.Data.List.mapM_success_forall₂ _ _ _ resolved
  have access {i : Fin ps.length} {x : String} (ok : field head ps x = .ok i) :
      (ps.get i).bodyName = x ∧ Ordinary ps i := by
    obtain ⟨⟨ty,eq⟩,_⟩ := field_sound ok
    exact ⟨by rw [eq]; rfl, x,ty, (List.getElem?_eq_some_iff).mpr ⟨i.isLt,eq⟩⟩
  have keys : slots.map (fun i => (ps.get i).bodyName) = names := by
    clear resolved distinct
    induction pairs with
    | nil => rfl
    | cons h _ ih => simp only [List.map_cons,(access h).1,ih]
  apply expand_order l head ps _ params
  · exact (List.Nodup.of_map _ (keys ▸ distinct)).map Fin.val_injective
  · intro j member
    obtain ⟨i,slot,rfl⟩ := List.mem_map.mp member
    obtain ⟨x,_,read⟩ := Mettapedia.Data.List.mapM_success_origin _ _ _ resolved i slot
    exact (access read).2

end Mettapedia.GSLT.Control.AuthoredEvaluation.Named
