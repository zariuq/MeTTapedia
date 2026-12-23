module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedReplyFibres

/-!
# Primitive provenance in a native query

An answer retains its candidate ordinal, the originating proof and
submission position when authored, and the actual extension that
survived the requested merge. Built-ins retain their ordinal without
inventing an inference proof.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match
open AuthoredStages.Derived.Ordered.Native (Reply)
open Paths (Mode)

structure Query where
  frame : Frame
  input : Bindings
  name : String
  arguments : List Pattern
  result : Bindings

def Query.offer (q : Query) := Guard.offer (some q.frame) q.input q.arguments

def Query.block (q : Query) (t : List Pattern) : List Reply :=
  ((Guard.accept (some q.frame) q.input q.arguments t).filter fun δ =>
    decide (mergeBindings q.input δ = some q.result)).map (Reply.mk t)

theorem Query.tuple {q : Query} {t : List Pattern} {r : Reply} (h : r ∈ q.block t) :
    r.tuple = t := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  rfl

abbrev Origin (m : Mode) := Option (Record m × Nat)
abbrev Candidate (m : Mode) := Origin m × List Pattern
abbrev Tagged (m : Mode) := Nat × Origin m × Reply

namespace Catalog

variable (a : Catalog) (ps : List (Record a.mode)) (q : Query)

def candidates : List (Candidate a.mode) :=
  match q.offer with
  | none => []
  | some request =>
    (Engine.builtinRelationTuples a.source.language q.name request).map (none,·) ++
      ((a.rows ps).filter fun x => x.1.1.head == q.name).map
        fun x => (some (x.1.2,x.2),x.1.1.tuple)

def replies : List (Tagged a.mode) :=
  Fibres.trace Prod.fst (fun x => q.block x.2) 0 (a.candidates ps q)

def plain : List Reply :=
  AuthoredStages.Derived.Ordered.Native.replies (a.provider ps) a.source.language
    q.frame q.input q.name q.arguments q.result

theorem provided :
    (a.candidates ps q).map Prod.snd =
      Guard.provided (some q.frame) (a.provider ps) a.source.language q.input q.name q.arguments := by
  unfold candidates Guard.provided Query.offer
  cases Guard.offer (some q.frame) q.input q.arguments <;>
    simp [List.map_map,Function.comp_def,provider]

theorem erased : (a.replies ps q).map (·.2.2) = a.plain ps q := by
  rw [replies,Fibres.plain,plain,AuthoredStages.Derived.Ordered.Native.replies,← provided,
    List.flatMap_map]
  rfl

theorem observable : a.replies ps q ≠ [] ↔
    q.result ∈ Guard.observe (some q.frame) (a.provider ps) a.source.language q.input
      (.relationQuery q.name q.arguments) := by
  rw [← AuthoredStages.Derived.Ordered.Native.replies_iff]
  change _ ↔ a.plain ps q ≠ []
  rw [← erased]
  simp

private theorem traced {m : Mode} (q : Query) {i j : Nat} {xs : List (Candidate m)}
    {r : Tagged m}
    (mem : r ∈ Fibres.trace Prod.fst (fun x => q.block x.2) i xs)
    (position : r.1 = i+j) :
    ∃ t, xs[j]? = some (r.2.1,t) ∧ r.2.2 ∈ q.block t := by
  induction xs generalizing i j with
  | nil => contradiction
  | cons x xs ih =>
    rw [Fibres.trace] at mem
    rcases List.mem_append.mp mem with first | later
    · obtain ⟨reply,h,rfl⟩ := List.mem_map.mp first
      have zero : j = 0 := by simp at position; exact position
      subst j
      exact ⟨x.2,rfl,h⟩
    · cases j with
      | zero =>
        have le := Fibres.lower _ _ later
        omega
      | succ j => exact ih later (show r.1 = i+1+j by omega)

theorem submitted {i j : Nat} {p : Record a.mode} {r : Reply}
    (h : (i,some (p,j),r) ∈ a.replies ps q) :
    (a.candidates ps q)[i]? = some (some (p,j),r.tuple) ∧
    ps[j]? = some p ∧ a.issue p = some ⟨q.name,r.tuple⟩ ∧
    r.extension ∈ Guard.accept (some q.frame) q.input q.arguments r.tuple ∧
    mergeBindings q.input r.extension = some q.result := by
  obtain ⟨t,slot,read⟩ := traced q h (j := i) (Nat.zero_add _).symm
  obtain ⟨δ,used,eq⟩ := List.mem_map.mp read
  change Reply.mk t δ = r at eq
  subst r
  have candidate : (some (p,j),t) ∈ a.candidates ps q := List.mem_of_getElem? slot
  unfold candidates at candidate
  split at candidate
  · contradiction
  rcases List.mem_append.mp candidate with builtin | issued
  · simp at builtin
  · obtain ⟨⟨⟨⟨label,tuple⟩,record⟩,pos⟩,good,same⟩ := List.mem_map.mp issued
    obtain ⟨present,head⟩ := List.mem_filter.mp good
    obtain ⟨index,proof⟩ := (a.rows_iff _).mp present
    obtain ⟨old,rfl⟩ := Prod.mk.inj same
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj old)
    have name : label = q.name := beq_iff_eq.mp head
    subst label
    obtain ⟨accepted,merged⟩ := List.mem_filter.mp used
    exact ⟨slot,index,proof,accepted,of_decide_eq_true merged⟩

end Catalog

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive
