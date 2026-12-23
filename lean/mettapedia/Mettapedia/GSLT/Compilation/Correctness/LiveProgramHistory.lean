module

public import Mettapedia.GSLT.Compilation.Correctness.LiveProgramQueue
public import Mettapedia.GSLT.Compilation.Correctness.DerivedBlockAlternatives

/-!
# Replay of complete proof words

A submitted word contains the actual events, including subproofs,
placements, binder choices and exterior conversion levels. The list
must be connected at the stated endpoints. A successful queue run with
the placement checks reconstructs a unique compiled path with precisely
that word. Conversely every such path has a successful submission.

Lists from several stages can be checked in one run. Provenance is a
separate question about the interpretation that relates the paths.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Live

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings
open Interface (Frames)
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Mettapedia.GSLT.Control (Selected)
open CallConversion (RequestAt)
open ScopedPremiseCorrespondence (answer Response)

universe u

variable {I : Type} (languages : I → Stage) [DecidableEq I]
  {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
  (X : Frames Tm Hom) (a : Obj) (prior : G)
open Derived (Firing History Block)
open Mettapedia.GSLT.Core.InteractionComposition (EventPath)

def joined : Pattern → Pattern → List Event → Prop
  | x,y,[] => x = y
  | x,y,e :: es => e.start = x ∧ joined e.finish y es

variable {A : Stage} {x y : Derived.State A}

def word (p : Derived.Trace A x y) : List Event :=
  (p.sites _).map fun e => e.val

theorem reads (p : Derived.Trace A x y) :
    joined x y (word p) ∧ ∀ e ∈ word p, Event.program A e := by
  induction p with
  | nil => exact ⟨rfl,fun _ h => nomatch h⟩
  | @cons a b c e h p ih =>
    change joined a c (e.val :: word p) ∧ ∀ f ∈ e.val :: word p, _
    obtain ⟨l,r⟩ := Prod.mk.inj h.down
    refine ⟨⟨l,?_⟩,?_⟩
    · exact (congrArg (fun t => joined t c (word p)) r).mpr ih.1
    intro f m
    rcases List.mem_cons.mp m with rfl|t
    · exact e.property
    · exact ih.2 f t

theorem injective (p q : Derived.Trace A x y) : word p = word q → p = q := by
  induction p with
  | nil =>
    cases q with
    | nil => exact fun _ => rfl
    | cons => exact fun h => nomatch h
  | @cons a b c e h tail ih =>
    cases q with
    | nil => exact fun h => nomatch h
    | @cons _ b' _ d u rest =>
      intro hw
      obtain ⟨same,more⟩ := List.cons.inj (show e.val :: word tail = d.val :: word rest from hw)
      have hd : e = d := Subtype.ext same
      subst d
      have hb : b = b' := (Prod.mk.inj (h.down.symm.trans u.down)).2
      subst b'
      have ht := ih rest more
      subst rest
      have sameEdge : h = u := by cases h; cases u; rfl
      subst u
      rfl

theorem reconstruct (es : List Event)
    (chain : joined x y es) (valid : ∀ e ∈ es, Event.program A e) :
    ∃ p : Derived.Trace A x y, word p = es := by
  induction es generalizing x with
  | nil =>
    change x = y at chain
    subst y
    exact ⟨.nil _,rfl⟩
  | cons e es ih =>
    obtain ⟨l,next⟩ := chain
    obtain ⟨tail,rest⟩ := ih next (fun f h => valid f (List.mem_cons_of_mem _ h))
    let site : Firing A := ⟨e,valid e List.mem_cons_self⟩
    refine ⟨.cons (site := site) (middle := e.finish) ⟨Prod.ext l rfl⟩ tail,?_⟩
    exact congrArg (e :: ·) rest

theorem written_iff (es : List Event) :
    es ≠ [] ∧ joined x y es ∧ (∀ e ∈ es, Event.program A e) ↔
      ∃! p : Block A x y, word p.val = es := by
  constructor
  · rintro ⟨ne,chain,valid⟩
    obtain ⟨p,rfl⟩ := reconstruct es chain valid
    have positive : 0 < p.pathLength _ := by
      have good := List.length_pos_of_ne_nil ne
      erw [word,List.length_map,Derived.sites_length] at good
      exact good
    refine ⟨⟨p,positive⟩,rfl,?_⟩
    exact fun q same => Subtype.ext (injective _ _ same)
  · rintro ⟨⟨p,pos⟩,rfl,_⟩
    refine ⟨?_,reads p⟩
    apply List.ne_nil_of_length_pos
    erw [word,List.length_map,Derived.sites_length]
    exact pos

def issued (i : I) (x y : Pattern) (es : List Event) :=
  es ≠ [] ∧ joined x y es ∧
  ∃ ps, ps.map Packet.erase = es.map (Prod.mk i) ∧ accepted languages X a prior ps

theorem issued_iff (i : I) (x y : Pattern) (es : List Event) :
    issued languages X a prior i x y es ↔
      ∃! p : Block (languages i) x y, word p.val = es := by
  erw [issued,submit,← written_iff]
  simp only [List.forall_mem_map]

def chronological (i : I) (p : History (languages i)) : List (I × Event) :=
  (word p.block.val).map (Prod.mk i)

abbrev Plans := Σ i : I, History (languages i)

/-- The store run can include the source and all proposed images,
even when those live in different language stages. -/
theorem joint (todo : List (Plans languages)) :
    ∃ ps, ps.map Packet.erase = todo.flatMap (fun x => chronological languages x.1 x.2) ∧
      accepted languages X a prior ps := by
  rw [submit]
  intro pair h
  obtain ⟨⟨i,p⟩,_,picked⟩ := List.mem_flatMap.mp h
  obtain ⟨e,seen,rfl⟩ := List.mem_map.mp picked
  exact (reads p.block.val).2 e seen

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Live
