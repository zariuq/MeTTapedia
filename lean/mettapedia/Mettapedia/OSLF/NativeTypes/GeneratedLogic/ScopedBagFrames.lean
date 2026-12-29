module

public import Mettapedia.OSLF.MeTTaIL.MatchOrder
public import Mettapedia.OSLF.MeTTaIL.MatchSpec
public import Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec

/-!
# Changing the remainder of a scoped bag rule

Match selected occurrences at the same payloads. The rest can then be
placed in an arbitrary order, with a different value in its single
remainder slot. All other captured values and their uses under binders
are unchanged. Nonlinear equality tests on the selected occurrences
remain tests on exactly the same payloads.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.ScopedBags.Frames

open Mettapedia.OSLF.MeTTaIL
open Syntax Match MatchSpec CaptureBindingSpec

abbrev bag (xs : List Pattern) : Pattern := .collection .hashBag xs none

def replace (name : String) (value : Pattern) (bs : Bindings) : Bindings :=
  bs.map fun pair => (pair.1, if pair.1 = name then value else pair.2)

variable {name : String} {value : Pattern} {first second final : Bindings}

theorem find_replace (bs : Bindings) (key : String) :
    (replace name value bs).find? (·.1 == key) =
      (bs.find? (·.1 == key)).map (fun pair => (pair.1, if pair.1 = name then value else pair.2)) := by
  simp only [replace,List.find?_map]
  rfl

theorem untouched (bs : Bindings) {key : String} (different : key ≠ name) :
    (replace name value bs).find? (·.1 == key) = bs.find? (·.1 == key) := by
  rw [find_replace]
  cases found : bs.find? (·.1 == key) with
  | none => rfl
  | some pair =>
    have same := List.find?_some found
    rw [beq_iff_eq] at same
    simp [same,different]
    exact Prod.ext same.symm rfl

theorem merge_replace (h : mergeBindings first second = some final) :
    mergeBindings (replace name value first) (replace name value second) = some (replace name value final) := by
  have unfold (initial : Bindings) (item : String × Pattern) (rest : Bindings) :
      mergeBindings initial (item :: rest) =
        (match initial.find? (fun p : String × Pattern => p.1 == item.1) with
         | none => some (item :: initial)
         | some (_,x) => if x == item.2 then some initial else none).bind
          (fun next => mergeBindings next rest) := by
    cases item
    rfl
  induction second generalizing first with
  | nil =>
    simp [mergeBindings] at h
    subst final
    rfl
  | cons item rest ih =>
    obtain ⟨key,x⟩ := item
    rw [unfold] at h
    rw [show replace name value ((key,x) :: rest) =
      (key,if key = name then value else x) :: replace name value rest from rfl,unfold,find_replace]
    cases found : first.find? (·.1 == key) with
    | none =>
      rw [found] at h
      exact ih (first := (key,x)::first) h
    | some pair =>
      obtain ⟨k,y⟩ := pair
      have got := List.find?_some found
      have same : k = key := beq_iff_eq.mp got
      subst k
      rw [found] at h
      by_cases eq : y = x
      · subst y
        simp only [Option.map_some,beq_self_eq_true,↓reduceIte,Option.bind_some] at h ⊢
        exact ih h
      · simp [eq] at h

theorem matched_unchanged {p t : Pattern} (matched : MatchRel p t first)
    (absent : name ∉ MatchOrder.pattern p) : replace name value first = first := by
  have hit := matchPattern_iff_matchRel.mpr matched
  rw [← matchPatternReading_identity [] 0] at hit
  have keys := MatchOrder.fixed p (· == ·) identityReading hit
  rw [← keys] at absent
  unfold replace
  conv_rhs => rw [← List.map_id first]
  apply List.map_congr_left
  intro pair mem
  have ne : pair.1 ≠ name := fun eq => absent (List.mem_map.mpr ⟨pair,mem,eq⟩)
  simp [ne]

private theorem pick_perm : ∀ (xs : List Pattern) (i : ℕ) (h : i < xs.length),
    xs.Perm (xs[i] :: xs.eraseIdx i)
  | _ :: _, 0, _ => by simp
  | x :: xs, i+1, bound => by
    simp only [List.getElem_cons_succ,List.eraseIdx_cons_succ]
    exact ((pick_perm xs i (by simpa using bound)).cons x).trans (.swap ..)

/-- The selected components and the untouched remainder partition the
actual occurrences. The same selection works at every rearrangement with
another remainder, subject to the isolation of the rest variable. -/
theorem decompose (test : Pattern → Bool) {ps xs : List Pattern}
    (clean : ∀ p ∈ ps, name ∉ MatchOrder.pattern p)
    (atomic : ∀ p ∈ ps, ∀ t bs, MatchRel p t bs → test t = true)
    (matched : MatchBagRel ps (some name) .hashBag xs final) :
    ∃ picked kept, xs.Perm (picked ++ kept) ∧ (∀ t ∈ picked, test t = true) ∧
      (picked.length = ps.length) ∧ final.find? (·.1 == name) = some (name,bag kept) ∧
      ∀ ys others, ys.Perm (picked ++ others) → ∃ actual, actual.Perm others ∧
        MatchBagRel ps (some name) .hashBag ys (replace name (bag actual) final) := by
  induction ps generalizing xs final with
  | nil =>
    cases matched
    refine ⟨[],xs,.refl _,by simp,rfl,by simp,?_⟩
    intro ys others perm
    refine ⟨ys,perm,?_⟩
    simp only [replace,List.map_cons,List.map_nil,↓reduceIte]
    exact .nilRest
  | cons p ps ih =>
    cases matched with
    | cons i hi head tail merged =>
      obtain ⟨picked,kept,perm,all,count,found,transfer⟩ :=
        ih (fun q mem => clean q (List.mem_cons_of_mem _ mem))
          (fun q mem => atomic q (List.mem_cons_of_mem _ mem)) tail
      have original := pick_perm xs i hi
      refine ⟨xs[i] :: picked,kept,original.trans (List.Perm.cons _ perm),?_,
        by simp [count],mergeBindings_subsumed_right merged found,?_⟩
      · intro t h
        rcases List.mem_cons.mp h with rfl | m
        · exact atomic p List.mem_cons_self _ _ head
        · exact all t m
      · intro ys others reordered
        have member : xs[i] ∈ ys := reordered.symm.subset (by simp)
        have bound := List.idxOf_lt_length_of_mem member
        have atIndex := List.getElem_idxOf bound
        have remainder : (ys.eraseIdx (ys.idxOf xs[i])).Perm (picked ++ others) := by
          rw [← List.erase_eq_eraseIdx_of_idxOf rfl]
          simpa using reordered.erase xs[i]
        obtain ⟨actual,same,moved⟩ := transfer _ _ remainder
        have newMerge := merge_replace (name := name) (value := bag actual) merged
        rw [matched_unchanged head (clean p List.mem_cons_self)] at newMerge
        exact ⟨actual,same,.cons _ bound (atIndex.symm ▸ head) moved newMerge⟩

def independent (name : String) (outputs : List Pattern) : Bool :=
  (spineOccurrencesList (fun _ => 0) .right [] 0 0 outputs).all fun e => e.occurrence.name != name

theorem preserved (sites : Pattern) {outputs : List Pattern} (apart : independent name outputs)
    {kept : List Pattern} (found : final.find? (·.1 == name) = some (name,bag kept))
    (others : List Pattern) :
    ∃ built,
      applyBindingsScoped sites final 0 (.collection .hashBag outputs (some name)) = bag (built ++ kept) ∧
      applyBindingsScoped sites (replace name (bag others) final) 0 (.collection .hashBag outputs (some name)) =
        bag (built ++ others) := by
  have moved : (replace name (bag others) final).find? (·.1 == name) = some (name,bag others) := by
    rw [find_replace,found]
    simp
  have same : outputs.map (applyBindingsScoped sites (replace name (bag others) final) 0) =
      outputs.map (applyBindingsScoped sites final 0) := by
    apply applyBindingsScopedList_congr (fun _ => 0) .right [] _ 0
    intro e mem
    rw [untouched _ (by simpa using List.all_eq_true.mp apart e mem)]
  have splice {bs : Bindings} {rows : List Pattern}
      (h : bs.find? (·.1 == name) = some (name,bag rows)) :
      restSplice sites bs 0 .hashBag (some name) = (rows,none) := by
    rw [restSplice,h]
    cases captureDepth name 0 sites <;> simp
    rw [show Substitution.liftBVars 0 0 = id from funext fun x => Substitution.liftBVars_zero x 0,List.map_id]
  refine ⟨outputs.map (applyBindingsScoped sites final 0),?_,?_⟩
  · rw [applyBindingsScoped,splice found,applyBindingsScopedList_eq_map]
  · rw [applyBindingsScoped,splice moved,applyBindingsScopedList_eq_map,same]

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.ScopedBags.Frames
