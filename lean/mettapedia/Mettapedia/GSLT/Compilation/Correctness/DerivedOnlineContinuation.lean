module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedOnlineSynthesis

/-!
# Continuation at a pair of proof histories

The full cuts of every earlier receiving block need not be inspected
again. A pair of checked words determines the challenges a translator
still has to meet. The memory can retain the cuts for provenance.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

/-- A nonempty demanded prefix always spells a checked input. Once
the input has been fixed, any matching list of rows spells a checked
output, since each row contributes its checked image at both ends. -/
theorem connected {R : History A → History B → Prop} (rs : List (Row f))
    (nonempty : rs ≠ []) (d : Demand R (source rs)) :
    ∃ p q, Segments p q rs := by
  obtain ⟨p,q,_,tail,eq⟩ := d
  have ne : source rs ≠ [] := by simpa [source] using nonempty
  have view := Live.reads p.block.val
  rw [← eq] at view
  obtain ⟨z,left,_⟩ := split_join view.1
  obtain ⟨b,read⟩ := ((Live.written_iff (A := A) (x := p.start) (y := z) (source rs)).mp
    ⟨ne,left,fun e m => view.2 e (List.mem_append_left _ m)⟩).exists
  have start : Follows (player rs) rs rs [] :=
    (follows_iff ..).mpr (List.append_nil _).symm
  have sent := (record (player rs) rs [] (word b.val) (target rs)).mpr
    ⟨rs,start,read.symm,rfl⟩
  obtain ⟨u,run,wordEq⟩ := (Live.substitute_iff (player rs) b.val _ [] (target rs)).mp sent
  have positive := lt_of_lt_of_le b.property ((player rs).grows run)
  exact ⟨⟨_,_,b⟩,⟨_,_,⟨u,positive⟩⟩,rfl,rfl,read.symm,wordEq.symm⟩

abbrev RelationAt (A B : Stage) := History A → History B → Prop

variable (R W : RelationAt A B)

def At (xs ys : List Event) :=
  ∃ p q, W p q ∧ word p.block.val = xs ∧ word q.block.val = ys

def Ready (f : State A → State B) (xs ys : List Event) : Prop :=
  ∀ e : Firing A, Demand R (xs ++ [e.val]) →
    ∃ b : Output f e, At W (xs ++ [e.val]) (ys ++ word b.val)

/-- At a winning pair no possible next source event requires revision
of a previously emitted block. -/
structure Closed (f : State A → State B) : Prop where
  allowed : ∀ p q, W p q → R p q
  forward : ∀ p q, W p q → Ready R W f (word p.block.val) (word q.block.val)

def atRows (rs : List (Row f)) : Prop := rs = [] ∨ At W (source rs) (target rs)

def visible (S : List (Row f) → Prop) (p : History A) (q : History B) :=
  ∃ rs, S rs ∧ Segments p q rs

variable {R W} {S : List (Row f) → Prop}

theorem visible_step (h : Invariant R S) {rs} (inside : S rs) :
    Ready R (visible S) f (source rs) (target rs) := by
  intro e need
  obtain ⟨b,next⟩ := h.progress rs inside e need
  have d : Demand R (source (extend rs e b)) := by simpa [source,extend] using need
  obtain ⟨p,q,seg⟩ := connected (extend rs e b) (by simp [extend]) d
  refine ⟨b,p,q,⟨_,next,seg⟩,?_,?_⟩
  · simpa [source,extend] using seg.2.2.1.symm
  · simpa [target,extend] using seg.2.2.2.symm

theorem closed_visible (h : Invariant R S) : Closed R (visible S) f where
  allowed _ _ := by
    rintro ⟨rs,yes,s⟩
    exact h.safe _ yes _ _ s
  forward _ _ := by
    rintro ⟨rs,yes,s⟩
    rw [← s.2.2.1,← s.2.2.2]
    exact visible_step h yes

theorem Closed.safe {rs : List (Row f)} (h : Closed R W f) (a : atRows W rs) :
    Permitted R rs := by
  intro p q seg
  rcases a with rfl | ⟨x,y,inW,left,right⟩
  · have ne := nonempty_word p.block
    rw [← seg.2.2.1] at ne
    exact absurd ne (Nat.lt_irrefl 0)
  · obtain rfl := same_history x p (left.trans seg.2.2.1)
    obtain rfl := same_history y q (right.trans seg.2.2.2)
    exact h.allowed _ _ inW

theorem Closed.ready {rs : List (Row f)} (h : Closed R W f) (start : Ready R W f [] [])
    (a : atRows W rs) : Ready R W f (source rs) (target rs) := by
  rcases a with rfl | ⟨x,y,hxy,left,right⟩
  · exact start
  · rw [← left,← right]
    exact h.forward _ _ hxy

theorem Closed.invariant (h : Closed R W f) (start : Ready R W f [] []) :
    Invariant R (atRows (f := f) W) where
  safe _ := h.safe
  progress rs good e need := by
    obtain ⟨b,found⟩ := h.ready start good e need
    exact ⟨b,Or.inr (by simpa [source,target,extend] using found)⟩

theorem closed_iff (R : RelationAt A B) (f : State A → State B) :
    (∃ u : Controller A B f, Selects R u) ↔ ∃ W, Closed R W f ∧ Ready R W f [] [] := by
  rw [selects_iff]
  constructor
  · rintro ⟨S,empty,h⟩
    exact ⟨visible S,closed_visible h,visible_step h empty⟩
  · rintro ⟨W,h,start⟩
    exact ⟨_,Or.inl rfl,h.invariant start⟩

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online
