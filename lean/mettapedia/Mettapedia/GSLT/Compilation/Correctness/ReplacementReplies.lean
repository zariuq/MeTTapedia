module

public import Mettapedia.GSLT.Compilation.Correctness.ReplacementInputs
public import Mettapedia.GSLT.Compilation.Correctness.ScopedInputs
public import Mettapedia.OSLF.MeTTaIL.DeclaredMatchingConverse

/-!
# Reconciling replies after an argument permutation

The receiver may discover several new names in a different order.
It constructs its own final binding list by merging a reply with the
entered assignment. Replaying a request from that list recovers exactly
the assignment that was used to make it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match
open DeclaredInstantiation (lookup_of_mergeBindingsWith_eq_some
  agree_of_mergeBindingsWith_eq_some mergeBindingsWith_nodup mergeBindingsWith_isSome)
open Control.OperatorTemplates (term args)
open LanguageDef.ModuleSource

variable {old new : GrammarRule} (r : Image old new) (named : namedArguments? old new)

include named in
theorem display (p : Pattern) :
    (term r.action p).eraseBinderMetadata = term r.action p.eraseBinderMetadata := by
  induction p using Pattern.inductionOn with
  | hbvar | hfvar => rfl
  | hlambda _ _ ih | hmultiLambda _ _ _ ih =>
    simp only [term,Pattern.eraseBinderMetadata,ih]
  | hsubst _ _ left right => simp only [term,Pattern.eraseBinderMetadata,left,right]
  | happly op xs ih =>
    rw [r.acts named,Pattern.eraseBinderMetadata,Pattern.eraseBinderMetadata,r.acts named]
    rw [Pattern.eraseBinderMetadataList_eq_map,Pattern.eraseBinderMetadataList_eq_map,List.length_map,
      ← reorder.map,List.map_map,List.map_map]
    congr 2
    exact List.map_congr_left fun x mem => ih x mem
  | hcollection k xs rest ih =>
    simp only [term,args,Pattern.eraseBinderMetadata,Pattern.eraseBinderMetadataList_eq_map,List.map_map]
    exact congrArg (fun ys => Pattern.collection k ys rest) (List.map_congr_left fun x mem => ih x mem)

include named in
theorem agrees {p q : Pattern} (yes : Frame.agrees p q) :
    Frame.agrees (term r.action p) (term r.action q) := by
  rw [Frame.agrees,display r named,display r named]
  exact beq_iff_eq.mpr (congrArg _ (beq_iff_eq.mp (show _ == _ from yes)))

namespace Assignment

variable {f : Control.OperatorTemplates.Action} {bs cs : Bindings}

theorem distinct (h : Assignment f bs cs) : (cs.map Prod.fst).Nodup := by
  apply (h.pairs.map Prod.fst).symm.nodup
  simpa only [List.map_map,Function.comp_def] using h.unique

private theorem membership (unique : (bs.map Prod.fst).Nodup) (x : String) (p : Pattern) :
    (x,p) ∈ bs ↔ bs.lookup x = some p := by
  rw [ScopedInputs.lookup_iff]
  constructor
  · intro inside
    cases hit : bs.find? (·.1 == x) with
    | none =>
      have bad := List.find?_eq_none.mp hit (x,p) inside
      simp at bad
    | some e =>
      have key := List.find?_some hit
      exact congrArg some (List.inj_on_of_nodup_map unique
        (List.mem_of_find?_eq_some hit) inside (beq_iff_eq.mp key))
  · exact List.mem_of_find?_eq_some

theorem of_lookup (left : (bs.map Prod.fst).Nodup) (right : (cs.map Prod.fst).Nodup)
    (same : ∀ x, cs.lookup x = (bs.lookup x).map (term f)) : Assignment f bs cs := by
  have mapped : (bs.map fun p => (p.1,term f p.2) : Bindings).map Prod.fst = bs.map Prod.fst := by
    simp [List.map_map,Function.comp_def]
  refine ⟨left,(List.perm_ext_iff_of_nodup (List.Nodup.of_map _ right)
    (List.Nodup.of_map Prod.fst (mapped.symm ▸ left))).mpr ?_⟩
  rintro ⟨x,p⟩
  rw [membership right,same,Option.map_eq_some_iff,List.mem_map]
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨(x,v),(membership left _ _).mpr hv,rfl⟩
  · rintro ⟨⟨y,v⟩,mem,eq⟩
    cases eq
    exact ⟨v,(membership left _ _).mp mem,rfl⟩

variable {reply received result : Bindings}
  (h : Assignment r.action bs cs) (a : Assignment r.action reply received)

include named h a in
theorem merge (ok : Inputs.schematic.combine bs reply = some result) :
    ∃ out, Inputs.schematic.combine cs received = some out ∧ Assignment r.action result out := by
  change mergeBindingsWith Frame.agrees bs reply = some result at ok
  have allowed : (mergeBindingsWith Frame.agrees cs received).isSome := by
    apply mergeBindingsWith_isSome a.distinct
    intro x p q left right
    rw [h.lookup] at left
    rw [a.lookup] at right
    obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp left
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp right
    exact agrees r named (agree_of_mergeBindingsWith_eq_some ok hu hv)
  obtain ⟨out,found⟩ := Option.isSome_iff_exists.mp allowed
  refine ⟨out,found,of_lookup (mergeBindingsWith_nodup ok h.unique)
    (mergeBindingsWith_nodup found h.distinct) ?_⟩
  intro x
  rw [lookup_of_mergeBindingsWith_eq_some found,lookup_of_mergeBindingsWith_eq_some ok,h.lookup,a.lookup]
  cases bs.lookup x <;> rfl

include named h a in
theorem resolve {x : Pattern} {u v : Pattern} {d depth : Nat} {request : Pattern}
    (place : ∀ name ∈ result.map Prod.fst, captureDepth name 0 u = captureDepth name 0 v)
    (issued : Inputs.schematic.request? (implicitFrame u depth) bs d x result = some request)
    (ok : Inputs.schematic.resolve? bs x reply result = some result) :
    ∃ out, Assignment r.action result out ∧
      Inputs.schematic.request? (implicitFrame v depth) cs d (term r.action x) out =
        some (term r.action request) ∧
      Inputs.schematic.resolve? cs (term r.action x) received out = some out := by
  obtain ⟨known,left,sent⟩ := Option.bind_eq_some_iff.mp issued
  have merged : Inputs.schematic.combine known reply = some result := by
    simp only [Inputs.resolve?,left,Option.bind_eq_bind,Option.bind_some] at ok
    exact ok
  have prior : (known.map Prod.fst).Nodup := by
    obtain ⟨extra,_,built⟩ := Option.bind_eq_some_iff.mp left
    exact mergeBindingsWith_nodup (equivalent := (· == ·)) built h.unique
  have unique := mergeBindingsWith_nodup (equivalent := Frame.agrees) merged prior
  let image : Bindings := result.map fun p => (p.1,term r.action p.2)
  have assigned : Assignment r.action result image := ⟨unique,.refl _⟩
  have eq := enter r named h assigned x
  rw [left] at eq
  cases right : Inputs.schematic.enter? cs (term r.action x) image with
  | none => rw [right] at eq;cases eq
  | some current =>
    rw [right] at eq
    cases eq with
    | some pair =>
      obtain ⟨out,last,ready⟩ := merge r named pair a merged
      refine ⟨out,ready,(ScopedInputs.solve_iff ..).mp ⟨image,current,right,?_,last⟩⟩
      change applyBindingsMoved? v current d (term r.action x) = _
      rw [moved r named pair (u := u) (v := v) _ d x]
      · change applyBindingsMoved? u known d x = some request at sent
        rw [sent]
        rfl
      · intro key member
        apply place
        obtain ⟨⟨name,p⟩,here,eq⟩ := List.mem_map.mp member
        subst_vars
        have first := (membership prior name p).mp here
        have preserved := lookup_of_mergeBindingsWith_eq_some (equivalent := Frame.agrees) merged name
        rw [first] at preserved
        exact List.mem_map.mpr ⟨(name,p),(membership unique name p).mpr preserved,rfl⟩

#print axioms merge
#print axioms resolve

end Assignment
end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations
