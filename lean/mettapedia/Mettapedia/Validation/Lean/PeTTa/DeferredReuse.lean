module

public import Mettapedia.Validation.Lean.PeTTa.DeferredBuilder

/-!
# Reusing a PeTTa image across lexical frames

A cached reference identifies the source and result in one shared
graph. The assignment on precisely the locals that occur is necessary
and sufficient for the result to keep its identity in another frame.
Reading a typed judgment additionally uses the ordered scope and
the actual local references.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.PeTTa.Terms.Deferred

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Machines.Delayed
open Mettapedia.Machines.Delayed.BindingTrees.Abstraction (Frame)
open Abstraction (Slot)

open Mettapedia.Languages.Lean.Spec (Expr)
open Mettapedia.Languages.MeTTa.PeTTa.SpaceSemantics (Program)
open Mettapedia.Languages.MeTTa.PeTTa.Effects (State)

def Entry (ns : List Node) (i : Nat) (F : Frame Key) (out : Nat) : Prop :=
  ∃ x b, Read ns i x ∧ Represents b x ∧ Read ns out (b F)

def Agree (x : Tree) (F G : Frame Key) : Prop :=
  ∀ k, BindingTrees.Abstraction.mentions k (encode x) → F.place k = G.place k

variable {ns ms : List Node} {i j out other : Nat} {b : Build} {x : Tree}
  {F G : Frame Key} {ks ls : List Key} {p : Program} {s t : State}
  {m : Intern.Table} {h h' : Heap} {Γ : Scope.Context} {e : Expr}
  {xs : List Slot} {ys : List Tree} {σ : List Expr}

theorem Entry.more (old : Entry ns i F out) (inc : List.IsPrefix ns ms) :
    Entry ms i F out := by
  obtain ⟨x,b,before,known,after⟩ := old
  exact ⟨_,_,before.more inc,known,after.more inc⟩

theorem Entry.read (entry : Entry ns i F out) (store : Store p s m ns)
    (source : Read ns i x) (ok : Represents b x) (frame : F.Represents ks) :
    Read ns out (b F) := by
  obtain ⟨y,c,before,other,after⟩ := entry
  cases source.unique before store
  have eq : b F = c F := injective ((ok.read frame).trans (other.read frame).symm)
  rw [eq]
  exact after

theorem Entry.exact_reuse (old : Entry ns i F out) (store : Store p s m ns)
    (source : Read ns i x) (left : F.Represents ks) (right : G.Represents ls) :
    Entry ns i G out ↔ Agree x F G := by
  obtain ⟨y,c,before,other,after⟩ := old
  cases source.unique before store
  constructor
  · intro reuse
    exact (other.reuse left right).mp (after.unique (reuse.read store source other right) store)
  · intro eq
    exact ⟨_,c,source,other,(other.reuse left right).mpr eq ▸ after⟩

theorem Entry.same_id (old : Entry ns i F out) (new : Entry ns i G other)
    (store : Store p s m ns) (source : Read ns i x)
    (left : F.Represents ks) (right : G.Represents ls) :
    out = other ↔ Agree x F G := by
  rw [← old.exact_reuse store source left right]
  constructor
  · rintro rfl; exact new
  · intro next
    obtain ⟨y,c,before,known,after⟩ := new
    exact (next.read store before known right).shared after store

theorem Entry.read_slots (result : Entry ns i (Frame.empty.enter (xs.map key)) out)
    (store : Store p s m ns) (source : Read ns i x) :
    Read ns out (Abstraction.close xs 0 x) := by
  obtain ⟨y,c,before,known,after⟩ := result
  cases source.unique before store
  rw [← known.immediate]
  exact after

theorem Entry.typed (result : Entry h.nodes i (Frame.empty.enter (xs.map key)) out)
    (store : Store p s h.pairs h.nodes) (source : Read h.nodes i x)
    (typed : Abstraction.Template h Γ xs x e) : Denotes h Γ xs.length (number out) e :=
  ⟨_,_,rfl,result.read_slots store source,typed.reading⟩

theorem Entry.ordered (result : Entry h.nodes i (Frame.empty.enter (xs.map key)) out)
    (store : Store p s h.pairs h.nodes) (source : Read h.nodes i x)
    (ordered : Scope.Ordered (xs.map Slot.entry ++ Γ))
    (present : Opening.Present h.nodes (xs.map Slot.ref))
    (reading : Meaning h (xs.map Slot.entry ++ Γ) 0 x e) :
    Denotes h Γ xs.length (number out) e :=
  result.typed store source (Abstraction.Template.of_scope store ordered present reading)

theorem Entry.extended (result : Entry h.nodes i (Frame.empty.enter (xs.map key)) out)
    {law : ImageLaw} (growth : Growth p law s h t h') (source : Read h.nodes i x)
    (typed : Abstraction.Template h Γ xs x e) :
    Denotes h' Γ xs.length (number out) e :=
  (result.more growth.nodes).typed growth.memory.toStore (source.more growth.nodes)
    (typed.stays growth)

theorem Represents.replace (good : Represents b x) (typed : Abstraction.Template h Γ xs x e)
    (high : ∀ v ∈ xs, j ≤ v.level) (length : ys.length = xs.length)
    (args : List.Forall₂ (Meaning h Γ 0) ys σ) :
    ∃ r, (atSlots b xs).opened ys 0 = some r ∧ Meaning h Γ 0 r (e.substAll σ 0) :=
  ⟨_,good.opened high length,typed.replace high args length⟩

end Mettapedia.Validation.Lean.PeTTa.Terms.Deferred

