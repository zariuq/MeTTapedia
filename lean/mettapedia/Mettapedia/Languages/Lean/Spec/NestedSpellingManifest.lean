module

public import Mettapedia.Languages.Lean.Spec.NestedSpellingRead

/-!
# Meaning of a successful spelling-sensitive expansion

Source rows retain their declared positions. Every imported row has
an installed constructor family and one paired request. The number of
public motives and the order of the auxiliary rows follow from these
facts, including when two rows have equal erased parameters.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested.Spelling

open Lean4Lean

variable {input : Input} {E : Env} {src : InductDecl} {fuel : Nat} {b : Batch}
    {ext : Bool} {safety : _root_.Lean.DefinitionSafety} {eqL : List Equation}
    {pg : ProjGuardPolicy} {p : Expansion} {χ : Decoder}

structure Prepared (input : Input) (E : Env) (src : InductDecl) (fuel : Nat) (b : Batch) : Prop where
  issued : discover input E src fuel = .ok b.book
  stated : List.Forall₂ (fun t s => s.row = sourceRow src t ∧
    input.first src s.row.ctors = .ok s.bodies) src.types b.first
  acquired : List.Forall₂ (fun e d => load E src e.request = .ok d.1 ∧
    input.later E e d.1 = .ok d.2) b.book.entries b.later

theorem prepared (ok : prepare input E src fuel = .ok b) :
    Prepared input E src fuel b := by
  obtain ⟨q,issued,next⟩ := bind_ok.mp ok
  obtain ⟨own,stated,next⟩ := bind_ok.mp next
  obtain ⟨other,acquired,done⟩ := bind_ok.mp next
  cases pure_ok.mp done
  refine ⟨issued,(mapM_ok.mp stated).imp ?_,(mapM_ok.mp acquired).imp ?_⟩
  · intro ty script step
    obtain ⟨ts,texts,result⟩ := bind_ok.mp step
    cases pure_ok.mp result
    exact ⟨rfl,texts⟩
  · intro e d step
    obtain ⟨raw,loaded,next⟩ := bind_ok.mp step
    obtain ⟨ts,texts,result⟩ := bind_ok.mp next
    cases pure_ok.mp result
    exact ⟨loaded,texts⟩

namespace Prepared

variable (h : Prepared input E src fuel b)
include h

theorem valid : Valid E src b.book := (discover_valid h.issued).1

theorem size : b.loaded.length = b.book.entries.length := by
  rw [Batch.loaded,List.length_map,h.acquired.length_eq]

theorem keys :
    b.loaded.map (fun d => d.copy.container) = b.book.entries.map (fun e => e.request.container) := by
  rw [Batch.loaded,List.map_map]
  symm
  exact aligned_maps h.acquired fun _ _ x => (load_sound x.1).1.symm

theorem loaded :
    (requests b.book).mapM (load E src) = .ok b.loaded := by
  rw [mapM_ok,requests,Book.erase,Batch.loaded]
  simp only [List.forall₂_map_left_iff,List.forall₂_map_right_iff]
  exact h.acquired.imp fun _ _ x => x.1

theorem installed {d : Loaded} (atRow : d ∈ b.loaded) : Installed E src d.copy d.row := by
  obtain ⟨_,_,test⟩ := (mapM_ok.mp h.loaded).forall_exists_r d atRow
  exact (load_sound test).2.2

theorem rows : b.scripts.map Script.row = inputs src b.loaded := by
  have eq : src.types.map (sourceRow src) = b.first.map Script.row :=
    aligned_maps h.stated fun _ _ test => test.1.symm
  rw [Batch.scripts,List.map_append,inputs,eq,Batch.loaded,List.map_map,List.map_map]
  rfl

theorem names :
    (inputs src b.loaded).map Row.name = src.types.map InductiveType.name ++
      (requests b.book).map Request.temporary := by
  have eq : (requests b.book).map Request.temporary = b.loaded.map (fun d => d.row.name) :=
    aligned_maps (mapM_ok.mp h.loaded) fun _ _ test => (load_sound test).2.1.symm
  rw [inputs,List.map_append,List.map_map,List.map_map,eq]
  rfl

theorem bodies {s : Script} (mem : s ∈ b.scripts) :
    s.bodies.map Term.erase = s.row.ctors.map Telescope.body := by
  rcases List.mem_append.mp mem with own | later
  · obtain ⟨_,_,_,ok⟩ := h.stated.forall_exists_r _ own
    exact first_body ok
  · obtain ⟨pair,whereAt,rfl⟩ := List.mem_map.mp later
    obtain ⟨_,slot,loaded,raw⟩ := h.acquired.forall_exists_r _ whereAt
    exact later_body h.valid slot loaded raw

end Prepared

structure Realized (input : Input) (E : Env) (src : InductDecl)
    (fuel : Nat) (ext : Bool) (safety : _root_.Lean.DefinitionSafety)
    (eqL : List Equation) (pg : ProjGuardPolicy) (p : Expansion) (b : Batch)
    : Prop extends Prepared input E src fuel b where
  source : SourceOK src
  uvars : p.auxiliary.uvars = src.uvars
  params : p.auxiliary.params = src.params
  copies : p.copies = b.loaded.map Loaded.copy
  written : List.Forall₂ (b.reader E src fuel ext safety eqL pg).RowRead b.scripts p.auxiliary.types

theorem realize_sound (ok : expand input E fuel src ext safety eqL pg = .ok p) :
    ∃ b, Realized input E src fuel ext safety eqL pg p b := by
  unfold expand at ok
  split at ok
  · rename_i source
    obtain ⟨batch,prep,rows⟩ := bind_ok.mp ok
    obtain ⟨types,formed,out⟩ := bind_ok.mp rows
    cases pure_ok.mp out
    exact ⟨batch,prepared prep,source,rfl,rfl,rfl,
      (mapM_ok.mp formed).imp fun _ _ row => Reader.rowRead row⟩
  · contradiction

namespace Realized

variable (h : Realized input E src fuel ext safety eqL pg p b)
include h

theorem count : p.auxiliary.ntypes = src.ntypes + p.copies.length := by
  have size := h.written.length_eq.symm
  rw [Batch.scripts,List.length_append,← h.stated.length_eq,List.length_map] at size
  rw [h.copies,List.length_map,Batch.loaded,List.length_map]
  exact size

theorem positions : p.copies.length = b.book.entries.length := by
  rw [h.copies,List.length_map,h.toPrepared.size]

theorem ordinary : p.auxiliary.norig = p.auxiliary.ntypes := by
  have every (t) (mem : t ∈ p.auxiliary.types) : t.container.isNone := by
    obtain ⟨_,_,row⟩ := h.written.forall_exists_r t mem
    rw [row.ordinary]
    rfl
  rw [InductDecl.norig,List.takeWhile_eq_take_findIdx_not,List.length_take,
    Nat.min_eq_left List.findIdx_le_length]
  apply List.findIdx_eq_length_of_false
  intro t mem
  simp [every t mem]

theorem split :
    List.Forall₂ (b.reader E src fuel ext safety eqL pg).RowRead b.first
      (p.auxiliary.types.take src.ntypes) ∧
    List.Forall₂ (fun d => (b.reader E src fuel ext safety eqL pg).RowRead
      ⟨d.1.row,d.2⟩) b.later (p.auxiliary.types.drop src.ntypes) := by
  have entire := h.written
  rw [← List.take_append_drop src.ntypes p.auxiliary.types] at entire
  have le : src.ntypes ≤ p.auxiliary.types.length :=
    show src.ntypes ≤ p.auxiliary.ntypes by rw [h.count]; omega
  have len : b.first.length = (p.auxiliary.types.take src.ntypes).length := by
    rw [List.length_take,Nat.min_eq_left le,← h.stated.length_eq]
    rfl
  rw [Batch.scripts] at entire
  obtain ⟨first,second⟩ := (List.Forall₂.append_of_left len).mp entire
  exact ⟨first,List.forall₂_map_left_iff.mp second⟩

theorem shape : Shape src p := by
  refine ⟨h.source,h.uvars,h.params,h.ordinary,h.count,?_,?_,?_⟩
  · let rowSignature (s : Script) :=
      (s.row.name,s.row.type,s.row.indices,s.row.level,s.row.ctors.map Telescope.name)
    have same : src.types.map signature = b.first.map rowSignature := by
      apply aligned_maps h.stated
      intro t s selected
      simp [rowSignature,selected.1,sourceRow,signature,Function.comp_def]
    rw [same]
    symm
    apply aligned_maps h.split.1
    intro s t row
    simp [rowSignature,signature,row.name,row.type,row.indices,row.level,row.names]
  · rw [h.copies,Batch.loaded,List.map_map,List.map_map]
    symm
    apply aligned_maps h.split.2.and_mem
    intro d t row
    have mem : d.1 ∈ b.loaded := List.mem_map_of_mem row.2.1
    have count := congrArg List.length row.1.names
    rw [List.length_map,List.length_map] at count
    exact ((h.toPrepared.installed mem).ctor_count.symm.trans count.symm)
  · rw [h.copies,h.uvars,InductDecl.nparams,h.params]
    intro c member
    obtain ⟨d,mem,rfl⟩ := List.mem_map.mp member
    exact (h.toPrepared.installed mem).scope

end Realized

end Mettapedia.Languages.Lean.Spec.Nested.Spelling
