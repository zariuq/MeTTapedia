module

public import Mettapedia.Languages.Lean.Spec.NestedProgram

/-!
# Expansion preserves original signatures and aligns every generated row
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested

open Lean4Lean

/-- All input rows in their processing order. -/
def inputs (src : InductDecl) (ds : List Loaded) : List Row :=
  src.types.map (sourceRow src) ++ ds.map Loaded.row

def fieldSorts (E : Env) (fuel : Nat) (src : InductDecl) (ext : Bool)
    (safety : Lean.DefinitionSafety) (eqL : List Equation) (pg : ProjGuardPolicy)
    (ds : List Loaded) : Block.SortOracle :=
  Check.sortOf ext pg (withHeaders E src (inputs src ds) safety) eqL safety fuel

def fieldWhnf (E : Env) (fuel : Nat) (src : InductDecl) (ext : Bool)
    (safety : Lean.DefinitionSafety) (eqL : List Equation) (pg : ProjGuardPolicy)
    (ds : List Loaded) : List Expr → Expr → Check.Res Expr :=
  fun Γ e => Check.run ext pg (withHeaders E src (inputs src ds) safety) eqL [] src.uvars safety fuel
    (.whnfTy (Γ.map .cdecl) e)

/-- A successful expansion is tied to the actual queue, installed
declarations, complete source and generated telescopes, and oracle
computed from the type formers. -/
structure Trace (E : Env) (fuel : Nat) (src : InductDecl) (ext : Bool)
    (safety : Lean.DefinitionSafety) (eqL : List Equation) (pg : ProjGuardPolicy)
    (p : Expansion) (rs : List Request) (ds : List Loaded) : Prop where
  source : SourceOK src
  uvars : p.auxiliary.uvars = src.uvars
  params : p.auxiliary.params = src.params
  copies : p.copies = ds.map Loaded.copy
  discovered : gather E src fuel = .ok rs
  generated : List.Forall₂ (fun r d => d.copy.container = r.container ∧
    d.row.name = r.temporary ∧ Installed E src d.copy d.row) rs ds
  written : List.Forall₂ (Written E src rs ((inputs src ds).map Row.name)
    (fieldSorts E fuel src ext safety eqL pg ds)
    (fieldWhnf E fuel src ext safety eqL pg ds) (decide (safety = .unsafe)) fuel) (inputs src ds) p.auxiliary.types

variable {E : Env} {fuel : Nat} {src : InductDecl} {ext : Bool}
    {safety : Lean.DefinitionSafety} {eqL : List Equation} {pg : ProjGuardPolicy}
    {p : Expansion} {rs : List Request} {ds : List Loaded}

theorem expand_trace (ok : expand E fuel src ext safety eqL pg = .ok p) :
    ∃ rs ds, Trace E fuel src ext safety eqL pg p rs ds := by
  unfold expand at ok
  split at ok
  · next valid =>
    obtain ⟨requests, discovered, rest⟩ := bind_ok.mp ok
    obtain ⟨loaded, l, rest⟩ := bind_ok.mp rest
    obtain ⟨types, w, out⟩ := bind_ok.mp rest
    cases pure_ok.mp out
    exact ⟨requests, loaded, valid, rfl, rfl, rfl, discovered,
      (mapM_ok.mp l).imp fun _ _ h => load_sound h,
      (mapM_ok.mp w).imp fun _ _ h => readRow_sound h⟩
  · contradiction

namespace Trace

variable (h : Trace E fuel src ext safety eqL pg p rs ds)
include h

theorem count : p.auxiliary.ntypes = src.ntypes + p.copies.length := by
  simpa only [InductDecl.ntypes, inputs, List.length_append, List.length_map, h.copies]
    using h.written.length_eq.symm

theorem ordinary : p.auxiliary.norig = p.auxiliary.ntypes := by
  have every : ∀ t ∈ p.auxiliary.types, t.container.isNone = true := by
    intro t ht
    obtain ⟨r, _, written⟩ := h.written.forall_exists_r t ht
    rw [written.ordinary]
    rfl
  rw [InductDecl.norig, List.takeWhile_eq_take_findIdx_not, List.length_take,
    Nat.min_eq_left List.findIdx_le_length]
  apply List.findIdx_eq_length_of_false
  intro t ht
  simp [every t ht]

theorem names :
    p.auxiliary.types.map InductiveType.name = src.types.map InductiveType.name ++
      rs.map Request.temporary := by
  have eq : (inputs src ds).map Row.name = p.auxiliary.types.map InductiveType.name :=
    aligned_maps h.written fun _ _ w => w.name.symm
  have labels : rs.map Request.temporary = ds.map (fun d => d.row.name) :=
    aligned_maps h.generated fun _ _ g => g.2.1.symm
  rw [← eq, labels, inputs, List.map_append, List.map_map, List.map_map]
  rfl

/-- Split the common traversal at the actual source length. Both halves
are position-wise, so a permutation of either constructors or type formers
would change this statement. -/
theorem split :
    List.Forall₂ (fun t => Written E src rs ((inputs src ds).map Row.name)
      (fieldSorts E fuel src ext safety eqL pg ds)
      (fieldWhnf E fuel src ext safety eqL pg ds) (decide (safety = .unsafe)) fuel (sourceRow src t))
      src.types (p.auxiliary.types.take src.ntypes) ∧
    List.Forall₂ (fun d => Written E src rs ((inputs src ds).map Row.name)
      (fieldSorts E fuel src ext safety eqL pg ds)
      (fieldWhnf E fuel src ext safety eqL pg ds) (decide (safety = .unsafe)) fuel d.row)
      ds (p.auxiliary.types.drop src.ntypes) := by
  have eq := h.written
  rw [← List.take_append_drop src.ntypes p.auxiliary.types] at eq
  have len : (src.types.map (sourceRow src)).length =
      (p.auxiliary.types.take src.ntypes).length := by
    have le : src.ntypes ≤ p.auxiliary.types.length :=
      show src.ntypes ≤ p.auxiliary.ntypes by rw [h.count]; omega
    rw [List.length_map, List.length_take, Nat.min_eq_left le]
    rfl
  exact ⟨List.forall₂_map_left_iff.mp ((List.Forall₂.append_of_left len).mp eq).1,
    List.forall₂_map_left_iff.mp ((List.Forall₂.append_of_left len).mp eq).2⟩

theorem installed : ∀ d ∈ ds, Installed E src d.copy d.row := by
  intro d hd
  obtain ⟨_, _, _, _, origin⟩ := h.generated.forall_exists_r d hd
  exact origin

theorem arguments : ∀ c ∈ p.copies, c.Scoped p.auxiliary.uvars p.auxiliary.nparams := by
  rw [h.copies, h.uvars, InductDecl.nparams, h.params]
  intro c hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
  exact (h.installed d hd).scope

end Trace

/-- The order-sensitive data retained by a declared row. -/
def signature (t : InductiveType) : Name × Expr × List Expr × VLevel × List Name :=
  (t.name, t.type, t.indices, t.level, t.ctors.map Constructor.name)

/-- Public boundary facts needed for eliminating temporary rows. -/
structure Shape (src : InductDecl) (p : Expansion) : Prop where
  source : SourceOK src
  uvars : p.auxiliary.uvars = src.uvars
  params : p.auxiliary.params = src.params
  ordinary : p.auxiliary.norig = p.auxiliary.ntypes
  count : p.auxiliary.ntypes = src.ntypes + p.copies.length
  declared : (p.auxiliary.types.take src.ntypes).map signature = src.types.map signature
  lengths : (p.auxiliary.types.drop src.ntypes).map (fun t => t.ctors.length) =
    p.copies.map (fun c => c.ctors.length)
  arguments : ∀ c ∈ p.copies, c.Scoped p.auxiliary.uvars p.auxiliary.nparams

theorem expand_shape (ok : expand E fuel src ext safety eqL pg = .ok p) : Shape src p := by
  obtain ⟨_, _, h⟩ := expand_trace ok
  refine ⟨h.source, h.uvars, h.params, h.ordinary, h.count, ?_, ?_, h.arguments⟩
  · symm
    apply aligned_maps h.split.1
    intro t x w
    simp [signature, w.name, w.type, w.indices, w.level, w.names_eq, sourceRow, List.map_map,
      Function.comp_def]
  · rw [h.copies, List.map_map]
    symm
    apply aligned_maps h.split.2.and_mem
    intro d t w
    exact (h.installed d w.2.1).ctor_count.symm.trans w.1.constructors.length_eq

theorem Shape.positive (h : Shape src p) : p.copies.length < p.auxiliary.ntypes := by
  rw [h.count]
  exact Nat.lt_add_of_pos_left h.source.2.1

theorem Shape.originals (h : Shape src p) :
    p.auxiliary.ntypes - p.copies.length = src.ntypes := by
  rw [h.count, Nat.add_sub_cancel]

end Mettapedia.Languages.Lean.Spec.Nested
