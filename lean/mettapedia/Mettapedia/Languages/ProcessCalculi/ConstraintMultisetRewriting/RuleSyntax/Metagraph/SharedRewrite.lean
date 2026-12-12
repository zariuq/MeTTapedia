module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PersistentParts

/-! # Explicit replacement at a shared node
A second persistent version may change a node at a fixed address. Its meaning
is replacement simultaneously at all paths reaching the old node, not an edit
at one occurrence. Replacements below a hit are not revisited. Both versions
must be chronological; this statement is not about rational trees or mutation
of a live implementation's intern table. -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Algorithms.Compression.CompactDag

private theorem gather_in_bounds {α : Type*} {vs : List α} {ids : List Nat} {ts : List α}
    (g : gather vs ids = some ts) {j : Nat} (mem : j ∈ ids) : j < vs.length := by
  obtain ⟨k,hk,hj⟩ := List.mem_iff_getElem.mp mem
  have port := gather_port g k
  have ht : k < ts.length := by rwa [gather_length vs ts ids g]
  rw [List.getElem?_eq_getElem ht,List.getElem?_eq_getElem hk,hj] at port
  exact (List.getElem?_eq_some_iff.mp port.symm).choose

theorem Layout.earlier {h vs} (layout : Layout h vs) {i : Nat} {tag ids}
    (record : h[i]? = some (.node tag ids)) {j : Nat} (mem : j ∈ ids) : j < i := by
  induction layout with
  | empty => simp at record
  | @push h vs r v _ resolved ih =>
    by_cases old : i < h.length
    · rw [List.getElem?_append_left old] at record
      exact ih record
    · have lt := (List.getElem?_eq_some_iff.mp record).choose
      have index : i = h.length := by simp at lt; omega
      subst i
      simp at record
      subst r
      cases g : gather vs ids with
      | none => simp [resolve,g] at resolved
      | some ts =>
        rename_i previous
        exact previous.length_eq ▸ gather_in_bounds g mem

/-- Independent, top-down unfolding specification. At a hit take the
replacement; at a miss follow every old port in order (including duplicates). -/
inductive Parallel (h : Heap) (focus : Nat) (replacement : Tree) : Nat → Tree → Prop where
  | hit : Parallel h focus replacement focus replacement
  | leaf {i bs} : i ≠ focus → h[i]? = some (.leaf bs) → Parallel h focus replacement i (.leaf bs)
  | link {i tag ids ts} : i ≠ focus → h[i]? = some (.node tag ids) → ids.length = ts.length →
      (∀ (k j : Nat) (t : Tree), ids[k]? = some j → ts[k]? = some t → Parallel h focus replacement j t) →
      Parallel h focus replacement i (.node tag ts)

private theorem gathers {T : Type*} (vs : List T) (ids : List Nat)
    (ok : ∀ i ∈ ids, i < vs.length) : ∃ ts, gather vs ids = some ts := by
  induction ids with
  | nil => exact ⟨[],rfl⟩
  | cons i ids ih =>
    obtain ⟨xs,get⟩ := ih (fun j hj => ok j (List.mem_cons_of_mem _ hj))
    exact ⟨vs[i]'(ok i List.mem_cons_self) :: xs,by simp [gather,get,List.getElem?_eq_getElem (ok i List.mem_cons_self)]⟩

/-- This check is on edges, not on equality of decoded output trees. -/
def Earlier (h : Heap) := ∀ (i : Nat) (tag : KolmogorovComplexity.BinString) (ids : List Nat),
  h[i]? = some (Record.node tag ids) → ∀ j ∈ ids, j < i

theorem layout_exists_iff (h : Heap) : (∃ vs, Layout h vs) ↔ Earlier h := by
  refine ⟨fun ⟨_,layout⟩ _ _ _ get _ mem => layout.earlier get mem,?_⟩
  induction h using List.reverseRecOn with
  | nil => exact fun _ => ⟨[],.empty⟩
  | append_singleton h r ih =>
    intro earlier
    have old : Earlier h := fun _ _ _ get _ mem =>
      earlier _ _ _ ((List.getElem?_append_left (List.getElem?_eq_some_iff.mp get).choose).trans get) _ mem
    obtain ⟨vs,lay⟩ := ih old
    cases r with
    | leaf bs => exact ⟨_,lay.push (r := .leaf bs) rfl⟩
    | node tag ids =>
      obtain ⟨ts,gs⟩ := gathers vs ids (fun j mem =>
        lay.length_eq ▸ earlier h.length tag ids (by simp) j mem)
      exact ⟨vs ++ [(.node tag ts : Tree)],lay.push (r := .node tag ids) (by simp [resolve,gs])⟩

/-- Changing one definition preserves finite unfoldability if its new
references point backward. A persistent version does not mutate the source. -/
theorem replacement_layout {h vs} (layout : Layout h vs) {focus : Nat} (valid : focus < h.length)
    (r : Record) (back : ∀ tag ids, r = .node tag ids → ∀ j ∈ ids, j < focus) :
    ∃ out, Layout (h.set focus r) out := by
  apply (layout_exists_iff _).mpr
  intro i tag ids get j mem
  by_cases same : i = focus
  · subst i
    rw [List.getElem?_set_self valid] at get
    exact back _ _ (Option.some.inj get) _ mem
  · rw [List.getElem?_set_ne (Ne.symm same)] at get
    exact layout.earlier get mem

/-- The persistent single-record update and parallel unfolding agree in
both directions for every root, not merely for the changed address. -/
theorem parallel_exact {h : Heap} {old new : List Tree} (layout : Layout h old)
    (focus : Nat) (r : Record) (updated : Layout (h.set focus r) new)
    {u : Tree} (atFocus : new[focus]? = some u) (i : Nat) (v : Tree) :
    Parallel h focus u i v ↔ new[i]? = some v := by
  constructor
  · intro step
    induction step with
    | hit => exact atFocus
    | leaf ne hr =>
      obtain ⟨v,hv,eq⟩ := updated.record (by rwa [List.getElem?_set_ne ne.symm] : (h.set focus r)[_]? = _)
      cases eq
      exact hv
    | @link i tag ids ts ne hr len _ ih =>
      have phys : (h.set focus r)[i]? = some (.node tag ids) := by rwa [List.getElem?_set_ne ne.symm]
      obtain ⟨out,hv,eq⟩ := updated.record phys
      cases gs : gather new ids with
      | none => simp [resolve,gs] at eq
      | some zs =>
        simp [resolve,gs] at eq
        subst out
        suffices zs = ts by rwa [← this]
        apply List.ext_getElem
        · exact (gather_length _ _ _ gs).trans len
        · intro k hz ht
          have hk : k < ids.length := len ▸ ht
          have found := gather_port gs k
          rw [List.getElem?_eq_getElem hk,List.getElem?_eq_getElem hz] at found
          exact Option.some.inj (found.trans (ih k _ _ (List.getElem?_eq_getElem hk) (List.getElem?_eq_getElem ht)))
  · induction i using Nat.strong_induction_on generalizing v with
    | ind i ih =>
      intro get
      by_cases hit : i = focus
      · subst i; obtain rfl := Option.some.inj (get.symm.trans atFocus); exact .hit
      · have lt : i < h.length := by
          have := (List.getElem?_eq_some_iff.mp get).choose
          simpa only [← updated.length_eq,List.length_set] using this
        have hr := List.getElem?_eq_getElem (l := h) lt
        have phys := (List.getElem?_set_ne (l := h) (a := r) (Ne.symm hit)).trans hr
        obtain ⟨out,hv,eq⟩ := updated.record phys
        obtain rfl := Option.some.inj (hv.symm.trans get)
        cases kind : h[i] with
        | leaf bs =>
          simp [kind,resolve] at eq; subst out
          exact .leaf hit (hr.trans (congrArg some kind))
        | node tag ids =>
          cases gs : gather new ids with
          | none => simp [kind,resolve,gs] at eq
          | some ts =>
            simp [kind,resolve,gs] at eq; subst out
            have orig := hr.trans (congrArg some kind)
            refine .link hit orig (gather_length _ _ _ gs).symm ?_
            intro k j t nth val
            have test := gather_port gs k
            rw [nth,val] at test
            exact ih j (layout.earlier orig (List.mem_of_getElem? nth)) _ test.symm

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
