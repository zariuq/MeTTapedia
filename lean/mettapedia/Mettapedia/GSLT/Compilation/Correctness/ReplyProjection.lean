module

public import Mettapedia.GSLT.Compilation.Correctness.ReductProjection
public import Mettapedia.GSLT.Compilation.Correctness.CoreRewritesAdequacy
public import Mettapedia.OSLF.MeTTaIL.PremiseBindingOrder
public import Mettapedia.Data.List.EraseDups

/-!
# Joint assignments for inputs and replies

A value supplied by an earlier field is compared up to α at the
occurrence, then read back at its original spelling. At the final
merge all repeated entries agree literally. This distinction matters
when the same open term occurs twice with different binder names.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.BinderProjection

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep RuleBinding
open Pattern (eraseBinderMetadata)
open MatchProjection (project entry)
open DeclaredInstantiation (lookup_of_mergeBindingsWith_eq_some mergeBindingsWith_nodup
  mergeBindingsWith_isSome exists_occurrence_of_lookup)

structure Fits (a b : Bindings) : Prop where
  unique : (b.map Prod.fst).Nodup
  same : ∀ x u v, a.lookup x = some u → b.lookup x = some v → u = v

variable {a b c d : Bindings}

theorem exact_merge {u : Bindings} (h : mergeBindings a b = some u) :
    mergeBindingsWith Frame.agrees a b = some u := by
  induction b generalizing a with
  | nil => exact h
  | cons p tail ih =>
    obtain ⟨x,v⟩ := p
    simp only [mergeBindings,mergeBindingsWith,List.foldlM_cons] at h ⊢
    cases e : a.find? (·.1 == x) with
    | none => rw [e] at h; exact ih h
    | some p =>
      obtain ⟨y,w⟩ := p
      rw [e] at h
      by_cases ok : w = v
      · subst w
        simp only [Frame.agrees,beq_self_eq_true,↓reduceIte] at h ⊢
        exact ih h
      · simp [ok] at h

theorem Fits.join (h : Fits a b) : ∃ c, mergeBindings a b = some c :=
  Option.isSome_iff_exists.mp <|
    mergeBindingsWith_isSome (equivalent := (· == ·)) h.unique
      (fun x u v l r => beq_iff_eq.mpr (h.same x u v l r))

theorem Fits.project_merge (h : Fits a b) :
    mergeBindings (project a) (project b) = (mergeBindings a b).map project := by
  obtain ⟨u,ok⟩ := h.join
  rw [← MatchProjection.merge,exact_merge ok,ok]

theorem Fits.after (h : Fits a b) (joined : mergeBindings a b = some c) (tail : Fits c d) :
    Fits b d ∧ ∀ z, mergeBindings b d = some z → Fits a z := by
  refine ⟨⟨tail.unique,fun x u v e => tail.same x u v (ScopedInputs.take joined e)⟩,?_⟩
  intro z ok
  refine ⟨mergeBindingsWith_nodup (equivalent := (· == ·)) ok h.unique,?_⟩
  intro x u v known found
  rw [lookup_of_mergeBindingsWith_eq_some (equivalent := (· == ·)) ok] at found
  cases e : b.lookup x with
  | none => rw [e] at found; exact tail.same x u v (ScopedInputs.keep joined known) found
  | some y => rw [e] at found; cases found; exact h.same x u _ known e

theorem Fits.matching {f : Frame} {i : Nat} {p v : Pattern}
    (seen : b ∈ matchPatternReading Frame.agrees (f.compareAt a i) [] f.depth p v) :
    Fits a b := by
  refine ⟨CoreRewrites.nodup_of_mem_matchPatternReading _ _ _ _ _ _ _ seen,?_⟩
  intro x u t known found
  have within : v.isWellScopedAt (f.depth + v.looseBVarRange) := by
    rw [Pattern.isWellScopedAt_iff_looseBVarRange_le]
    omega
  obtain ⟨_,_,_,_,read⟩ := exists_occurrence_of_lookup _ _ _ _ _ _ _ _ seen within x t found
  simp only [Frame.compareAt,known,Option.bind_eq_bind] at read
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp read
  split at ok
  · exact Option.some.inj ok
  · contradiction

theorem Fits.received {f : Frame} {i : Nat} {p v : Pattern} (seen : b ∈ f.receive a i p v) :
    Fits a b := by
  cases p <;> try exact Fits.matching seen
  rename_i x
  simp only [Frame.receive] at seen
  cases h : a.lookup x with
  | none =>
    rw [h] at seen
    simp only [Frame.readback,matchPatternReading,readBinding] at seen
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp seen)
    exact ⟨by simp,by
      intro y u t known found
      obtain ⟨rfl,_⟩ := DeclaredInstantiation.bindings_lookup_singleton.mp found
      simp [h] at known⟩
  | some t =>
    rw [h] at seen
    dsimp only at seen
    split at seen <;> simp at seen
    subst b
    exact ⟨by simp, by simp [Bindings.lookup]⟩

theorem Fits.fields {a b : Bindings} (f : Frame) (i : Nat) :
    ∀ ps ts, b ∈ f.readFields a i ps ts → Fits a b
  | [], [], h => by
    simp only [Frame.readFields,List.mem_singleton] at h
    subst b
    exact ⟨by simp,by simp [Bindings.lookup]⟩
  | [], _ :: _, h | _ :: _, [], h => by simp [Frame.readFields] at h
  | p :: ps, t :: ts, h => by
    rw [Frame.readFields] at h
    obtain ⟨first,r,more⟩ := List.mem_flatMap.mp h
    cases j : mergeBindings a first with
    | none => simp [j] at more
    | some c =>
      rw [j] at more
      obtain ⟨tail,hit,k⟩ := List.mem_filterMap.mp more
      exact ((Fits.received r).after j (Fits.fields f (i+1) ps ts hit)).2 _ k
termination_by ps => ps.length

theorem receive (f : Frame) (bs : Bindings) (i : Nat) (p t : Pattern) :
    (frame f).receive (project bs) i p.eraseBinderMetadata t.eraseBinderMetadata =
      (f.receive bs i p t).map project := by
  cases p <;> try exact (compare f bs i).matches _ f.depth _ _
  rename_i x
  simp only [eraseBinderMetadata,Frame.receive,look]
  cases bs.lookup x with
  | none => exact (back f i).one x [] f.depth t
  | some v =>
    simp only [Option.map_some, show (frame f).depth = f.depth from rfl, sent,act,Option.any_map,agrees]
    split <;> rfl

theorem fields (f : Frame) (bs : Bindings) (i : Nat) :
    ∀ ps ts, (frame f).readFields (project bs) i (ps.map eraseBinderMetadata) (ts.map eraseBinderMetadata) =
      (f.readFields bs i ps ts).map project
  | [], [] | [], _ :: _ | _ :: _, [] => by simp [Frame.readFields,project]
  | p :: ps, t :: ts => by
    rw [List.map_cons,List.map_cons,Frame.readFields,Frame.readFields,receive,List.flatMap_map,List.map_flatMap]
    apply List.flatMap_congr
    intro x h
    have read := Fits.received h
    rw [read.project_merge]
    obtain ⟨c,j⟩ := read.join
    rw [j,Option.map_some]
    simp only [fields f c _ ps ts,List.filterMap_map,List.map_filterMap]
    apply List.filterMap_congr
    intro d more
    exact (read.after j (Fits.fields f (i+1) ps ts more)).1.project_merge
termination_by ps => ps.length

#print axioms fields

theorem gather (xs : List String) (bs : Bindings) :
    Inputs.additions xs (project bs) = (Inputs.additions xs bs).map project := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold Inputs.additions at *
    rw [List.mapM_cons,List.mapM_cons,ih,look]
    simp only [Option.bind_eq_bind,Option.pure_def,Option.map_bind,Option.bind_map,
      Option.map_some,Option.map_map,Function.comp_def]
    rfl

theorem missing (bs : Bindings) (s : Pattern) :
    Inputs.missing (project bs) s.eraseBinderMetadata = Inputs.missing bs s := by
  simp only [Inputs.missing,names,look,Option.isNone_map]

theorem Fits.additions {p : Pattern}
    (h : Inputs.additions (Inputs.missing a p) c = some b) : Fits a b := by
  have domain := MatchOrder.added h
  refine ⟨?_,?_⟩
  · rw [show b.map Prod.fst = _ from domain]
    exact List.nodup_eraseDups _
  intro x u v h₁ h₂
  have found : x ∈ MatchOrder.keys b := by
    by_contra no
    rw [(MatchOrder.lookup _ _).mpr no] at h₂
    contradiction
  rw [domain,Inputs.missing,List.mem_eraseDups] at found
  have empty := (List.mem_filter.mp found).2
  simp [h₁] at empty

theorem enter (a : Bindings) (s : Pattern) (b : Bindings) :
    Inputs.schematic.enter? (project a) s.eraseBinderMetadata (project b) =
      (Inputs.schematic.enter? a s b).map project := by
  simp only [Inputs.enter?,missing,gather,Option.bind_eq_bind]
  cases h : Inputs.additions (Inputs.missing a s) b with
  | none => rfl
  | some c => exact (Fits.additions h).project_merge

theorem outputs (f : Frame) (d : Nat) (p t : Pattern) (bs : Option Bindings) :
    Inputs.schematic.outputs (frame f) d p.eraseBinderMetadata t.eraseBinderMetadata (bs.map project) =
      (Inputs.schematic.outputs f d p t bs).map project := by
  simp only [Inputs.outputs,frame]
  cases h : f.address with
  | none => exact (atSite _).matches ..
  | some a =>
    cases bs with
    | none => rfl
    | some b => simpa only [frame,h,Option.map_some] using (compare f b 1).matches [] d p t

theorem ask (f : Frame) (bs : Bindings) (d : Nat) (p : Pattern) (final : Bindings) :
    Inputs.schematic.request? (frame f) (project bs) d p.eraseBinderMetadata (project final) =
      (Inputs.schematic.request? f bs d p final).map eraseBinderMetadata := by
  simp only [Inputs.request?,enter,Option.bind_eq_bind,Option.map_bind,Option.bind_map,
    Function.comp_def,request]

theorem resolve (a : Bindings) (s : Pattern) (b c : Bindings) :
    Inputs.schematic.resolve? (project a) s.eraseBinderMetadata (project b) (project c) =
      (Inputs.schematic.resolve? a s b c).map project := by
  simp only [Inputs.resolve?,enter,Option.bind_eq_bind,Option.bind_map,
    Option.map_bind,Function.comp_def,Inputs.combine,Inputs.equality,merge]

theorem localValue (bs : Bindings) (x : String) (t : Pattern) :
    bindParameter (project bs) x t.eraseBinderMetadata = project (bindParameter bs x t) := by
  simp only [bindParameter,project,List.map_cons,List.filter_map,Function.comp_def,entry]

#print axioms ask
#print axioms outputs

end Mettapedia.GSLT.Compilation.Correctness.BinderProjection
