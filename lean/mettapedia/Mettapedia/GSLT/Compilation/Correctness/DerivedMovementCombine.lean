module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementInstructions

/-!
# Connecting proof readers across erased commands

The second reader processes exactly the checked word produced by the
first, including any equation commands. If the word is empty it must
get an empty key list. Refusal and successful deletion remain distinct.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Native.Copying.Converting (Proof)

variable {A B C : Stage} {f g : Pattern → Pattern}

namespace Reader

variable {X Y Z : Object} {κ ι : Type} (r : Reader X Y κ) (s : Reader Y Z ι)

def unit (X : Object) : Reader X X Unit where
  term := id
  read c _ := some ⟨[c.val],(cons ..).mpr ⟨rfl,c.property,(nil ..).mpr rfl⟩,
    fun h => by simp [Silent,proper,h]⟩

theorem unit_view (X : Object) : (unit X).view = Map.identity X := by
  refine Map.ext rfl ?_
  funext c ys
  apply propext
  constructor
  · rintro ⟨proof,_,b,step,eq⟩
    cases step
    exact ⟨proof,eq.symm⟩
  rintro ⟨proof,rfl⟩
  exact ⟨proof,(),_,rfl,rfl⟩

def middle {f : Pattern → Pattern} {c : Command} (b : Image Y f c) : Path Y.stage :=
  ⟨_,_,b.steps,b.checked⟩

def stageTwo {f : Pattern → Pattern} {c : Command} (b : Image Y f c)
    (q : Path Z.stage) (ok : s.view.carries (middle b) q) :
    Image Z (s.term ∘ f) c where
  steps := q.steps
  checked := s.view.run b.checked ok.2.2
  quiet h := s.view.silent ok.2.2 (b.quiet h)

def combine : Reader X Z (κ × List ι) where
  term := s.term ∘ r.term
  read c ks := (r.read c ks.1).bind fun b =>
    (s.result (middle b) ks.2).pmap (fun q h =>
      stageTwo s b q ((s.exact ..).mp ⟨ks.2,h⟩)) (fun _ h => h)

theorem one_iff (c : Ticket X) (ks : κ × List ι) (ys : Word) :
    (∃ z, (combine r s).read c ks = some z ∧ z.steps = ys) ↔
      ∃ b q, r.read c ks.1 = some b ∧ s.result (middle b) ks.2 = some q ∧ q.steps = ys := by
  constructor
  · rintro ⟨z,ok,rfl⟩
    obtain ⟨b,one,hit⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨q,_,two,rfl⟩ := Option.pmap_eq_some_iff.mp hit
    exact ⟨_,_,one,two,rfl⟩
  · rintro ⟨b,q,one,two,rfl⟩
    refine ⟨stageTwo s b q ((s.exact ..).mp ⟨_,two⟩),?_,rfl⟩
    exact Option.bind_eq_some_iff.mpr ⟨b,one,Option.pmap_eq_some_iff.mpr ⟨q,two,two,rfl⟩⟩

theorem composite : (combine r s).view = r.view.comp s.view := by
  refine Map.ext rfl ?_
  funext c ys
  apply propext
  constructor
  · rintro ⟨valid,ks,image,ok,eq⟩
    obtain ⟨b,q,one,two,rfl⟩ := (r.one_iff s ⟨c,valid⟩ ks _).mp ⟨image,ok,eq⟩
    exact ⟨_,⟨valid,_,_,one,rfl⟩,((s.exact ..).mp ⟨_,two⟩).2.2⟩
  · rintro ⟨_,⟨valid,k,b,one,rfl⟩,all⟩
    let q : Path Z.stage := ⟨_,_,ys,s.view.run b.checked all⟩
    obtain ⟨ks,ok⟩ := (s.exact (middle b) q).mpr ⟨rfl,rfl,all⟩
    exact ⟨valid,(k,ks),(r.one_iff s ⟨c,valid⟩ _ _).mpr ⟨b,q,one,ok,rfl⟩⟩

theorem no_keys (x : Pattern) (ks : List ι) :
    s.result (Path.stay x) ks = some (Path.stay (s.term x)) ↔ ks = [] := by
  rw [returned]
  cases ks with
  | nil => exact ⟨fun _ => rfl,fun _ => ⟨rfl,rfl,[],rfl,rfl⟩⟩
  | cons k ks =>
    constructor
    · rintro ⟨_,_,_,hit,_⟩;contradiction
    exact fun h => nomatch h

end Reader

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement
