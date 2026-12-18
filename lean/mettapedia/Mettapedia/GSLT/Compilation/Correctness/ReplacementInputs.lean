module

public import Mettapedia.GSLT.Compilation.Correctness.ParameterBindings
public import Mettapedia.GSLT.Compilation.Correctness.ReplacementGuardsAt
public import Mettapedia.Data.List.EraseDups

/-!
# Shared variables first supplied by a request

The interpreter takes missing variables from a proposed result in the
order they occur in the request. An operator permutation changes that
order. It must still supply the same keyed values, count each name
only once, and leave the parent's bindings intact. Missing values in
the proposal cause both readings to stop at the request.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match
open LanguageDef.ModuleSource
open Control.OperatorTemplates (term)

variable {old new : GrammarRule} (r : Image old new) (named : namedArguments? old new)
  {bs cs data more : Bindings} (h : Assignment r.action bs cs) (proposal : Assignment r.action data more)

include named h in
theorem missing (p : Pattern) :
    (Inputs.missing cs (term r.action p)).Perm (Inputs.missing bs p) := by
  refine (List.perm_ext_iff_of_nodup (List.nodup_eraseDups _) (List.nodup_eraseDups _)).mpr ?_
  intro x
  simp only [List.mem_eraseDups,List.mem_filter,free_inputs r named,h.lookup,Option.isNone_map]

private def pick (values : Bindings) (x : String) :=
  (values.lookup x).map fun y => (x,y)

private theorem supplied (values : Bindings) (names : List String) :
    (Inputs.additions names values).isSome ↔ ∀ x ∈ names, (values.lookup x).isSome := by
  rw [Inputs.additions,reorder.allDefined]
  simp only [Option.isSome_map]

private theorem selected {names : List String} {values result : Bindings}
    (found : Inputs.additions names values = some result) :
    result.map Prod.fst = names ∧ result = names.filterMap (pick values) := by
  induction names generalizing result with
  | nil => cases found; exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    rw [Inputs.additions,List.mapM_cons] at found
    obtain ⟨v,hv,rest⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨tail,ht,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    obtain ⟨key,filtered⟩ := ih ht
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hv
    exact ⟨by rw [List.map_cons,key],by rw [List.filterMap_cons,pick,hy,Option.map_some,filtered]⟩

private theorem names_disjoint {p : Pattern} {extra : Bindings} (unique : (bs.map Prod.fst).Nodup)
    (read : Inputs.additions (Inputs.missing bs p) data = some extra) :
    (bs.map Prod.fst ++ extra.map Prod.fst).Nodup := by
  rw [(selected read).1]
  refine List.nodup_append.mpr ⟨unique,List.nodup_eraseDups _,?_⟩
  intro x old y added equal
  subst y
  obtain ⟨p,mem,eq⟩ := List.mem_map.mp old
  have none := (List.mem_filter.mp (List.mem_eraseDups.mp added)).2
  have seen : (bs.lookup x).isSome := by
    unfold Bindings.lookup
    rw [Option.isSome_map,List.find?_isSome]
    exact ⟨p,mem,show (p.1 == x) = true from beq_iff_eq.mpr eq⟩
  rw [Option.isNone_iff_eq_none.mp none] at seen
  contradiction

include proposal in
private theorem additions {a b : List String} (order : b.Perm a)
    {before after : Bindings} (left : Inputs.additions a data = some before)
    (right : Inputs.additions b more = some after) :
    after.Perm (before.map fun p => (p.1,term r.action p.2)) := by
  rw [(selected left).2,(selected right).2,List.map_filterMap]
  have same : pick more = (fun x => (pick data x).map fun p => (p.1,term r.action p.2)) := by
    funext x
    simp only [pick,proposal.lookup,Option.map_map,Function.comp_def]
  rw [same]
  exact order.filterMap _

include h named proposal in
theorem enter (p : Pattern) :
    Option.Rel (Assignment r.action) (Inputs.schematic.enter? bs p data)
      (Inputs.schematic.enter? cs (term r.action p) more) := by
  have order := missing r named h p
  have same : (Inputs.additions (Inputs.missing bs p) data).isSome ↔
      (Inputs.additions (Inputs.missing cs (term r.action p)) more).isSome := by
    simp only [supplied,order.mem_iff,proposal.lookup,Option.isSome_map]
  simp only [Inputs.enter?,Option.bind_eq_bind]
  cases left : Inputs.additions (Inputs.missing bs p) data with
  | none =>
    rw [left] at same
    cases e : Inputs.additions (Inputs.missing cs (term r.action p)) more with
    | none => exact .none
    | some =>
      rw [e] at same
      exact (Bool.false_ne_true (same.mpr rfl)).elim
  | some before =>
    obtain ⟨after,right⟩ := Option.isSome_iff_exists.mp (same.mp (Option.isSome_iff_exists.mpr ⟨_,left⟩))
    have moved := additions r proposal order left right
    have source := names_disjoint h.unique left
    have sent : cs.Perm (bs.map fun p => (p.1,term r.action p.2)) := h.pairs
    have target : (cs.map Prod.fst ++ after.map Prod.fst).Nodup := by
      have pre : (cs.map Prod.fst).Perm (bs.map Prod.fst) := by
        simpa [List.map_map,Function.comp_def] using sent.map Prod.fst
      have post : (after.map Prod.fst).Perm (before.map Prod.fst) := by
        simpa [List.map_map,Function.comp_def] using moved.map Prod.fst
      exact (pre.append post).symm.nodup source
    have first : mergeBindings bs before = some (before.reverse ++ bs) :=
      ParameterBindings.separate (· == ·) bs before source
    have last : mergeBindings cs after = some (after.reverse ++ cs) :=
      ParameterBindings.separate (· == ·) cs after target
    rw [right,Option.bind_some,Option.bind_some,first,last]
    apply Option.Rel.some
    constructor
    · rw [List.map_append,List.map_reverse]
      exact (List.perm_append_comm.trans (List.Perm.refl _ |>.append (List.reverse_perm _))).nodup_iff.mpr source
    · rw [List.map_append,List.map_reverse]
      exact ((List.reverse_perm _).trans (moved.trans (List.reverse_perm _).symm)).append sent

theorem request_keys {p : Pattern} {actual : Bindings}
    (unique : (bs.map Prod.fst).Nodup)
    (ready : Inputs.schematic.enter? bs p data = some actual) :
    actual.map Prod.fst = (Inputs.missing bs p).reverse ++ bs.map Prod.fst := by
  obtain ⟨extra,read,doneAt⟩ := Option.bind_eq_some_iff.mp ready
  have merged : mergeBindings bs extra = some (extra.reverse ++ bs) :=
    ParameterBindings.separate (· == ·) bs extra (names_disjoint unique read)
  have same := Option.some.inj (doneAt.symm.trans merged)
  rw [same,List.map_append,List.map_reverse,(selected read).1]

include h named proposal in
theorem request (p : Pattern) (u v : Pattern) (d depth : Nat)
    (sites : ∀ x, x ∈ bs.map Prod.fst ∨ x ∈ p.freeFvarNames →
      captureDepth x 0 u = captureDepth x 0 v) :
    Inputs.schematic.request? (implicitFrame v depth) cs d (term r.action p) more =
      (Inputs.schematic.request? (implicitFrame u depth) bs d p data).map (term r.action) := by
  have recovered := enter r named h proposal p
  unfold Inputs.request?
  cases left : Inputs.schematic.enter? bs p data with
  | none =>
    rw [left] at recovered
    cases right : Inputs.schematic.enter? cs (term r.action p) more with
    | none => rfl
    | some => rw [right] at recovered;cases recovered
  | some current =>
    rw [left] at recovered
    cases right : Inputs.schematic.enter? cs (term r.action p) more with
    | none => rw [right] at recovered;cases recovered
    | some next =>
      rw [right] at recovered
      cases recovered with
      | some good =>
        refine Assignment.moved r named good (u := u) (v := v) ?_ d p
        intro x mem
        rw [request_keys h.unique left,List.mem_append,List.mem_reverse] at mem
        apply sites
        exact mem.elim (fun fresh => .inr (List.mem_filter.mp (List.mem_eraseDups.mp fresh)).1) .inl

#print axioms request

#print axioms missing
#print axioms enter

end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations
