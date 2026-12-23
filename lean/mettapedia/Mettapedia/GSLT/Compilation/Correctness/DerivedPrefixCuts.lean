module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedPrefixReader

/-!
# All segmentations of two checked histories

There is no bound on a block other than the remaining receiving word.
At every cut the actual source firing supplies both interpreted endpoints.
The machine can therefore compare lists of heterogeneous proofs without
deciding any open premise.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Mettapedia.GSLT.Control (Focus)
open Live (word substitutes)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

open Mettapedia.GSLT.Core.InteractionComposition (EventPath)

def choices (f : State A → State B) : List (Firing A) → List (Firing B) → List (List (Row f))
  | [], [] => [[]]
  | [], _ :: _ => []
  | e :: es, ys =>
      (List.range (ys.length + 1)).flatMap fun n =>
        (blockAt (f e.val.start) (f e.val.finish) (ys.take n)).toList.flatMap fun b =>
          (choices f es (ys.drop n)).map fun tail => ⟨e,b⟩ :: tail

theorem chosen_iff (xs : List (Firing A)) (ys : List (Firing B)) (rs : List (Row f)) :
    rs ∈ choices f xs ys ↔
      source rs = xs.map Subtype.val ∧ target rs = ys.map Subtype.val := by
  induction xs generalizing ys rs with
  | nil =>
    cases ys <;> cases rs <;> simp [choices,source,target]
  | cons e xs ih =>
    rw [choices]
    simp only [List.mem_flatMap,List.mem_range,Option.mem_toList,List.mem_map]
    constructor
    · rintro ⟨n,_,b,h,ts,tail,rfl⟩
      obtain ⟨left,right⟩ := (ih _ _).mp tail
      refine ⟨congrArg (e.val :: ·) left,?_⟩
      change word b.val ++ target ts = _
      rw [(block_iff ..).mp h,right,← List.map_append,List.take_append_drop]
    · cases rs with
      | nil => simp [source]
      | cons r rs =>
        rcases r with ⟨d,b⟩
        rintro ⟨before,after⟩
        obtain ⟨eq,left⟩ := List.cons.inj (show d.val :: source rs = e.val :: xs.map Subtype.val from before)
        have eqe : d = e := Subtype.ext eq
        subst d
        change word b.val ++ target rs = ys.map Subtype.val at after
        let n := (word b.val).length
        have size := congrArg List.length after
        rw [List.length_map,List.length_append] at size
        have cut : n < ys.length + 1 := by unfold n;omega
        refine ⟨n,cut,b,(block_iff ..).mpr ?_,rs,(ih _ _).mpr ⟨left,?_⟩,rfl⟩
        · rw [List.map_take,← after,List.take_left]
        · rw [List.map_drop,← after,List.drop_left]

def endpoints (f : State A → State B) (p : History A) (q : History B) : Bool :=
  let check (a b : Pattern) := decide (a = b)
  check q.start (f p.start) && check q.finish (f p.finish)

theorem endpoints_iff (p : History A) (q : History B) :
    endpoints f p q = true ↔ q.start = f p.start ∧ q.finish = f p.finish := by
  simp [endpoints]
  rfl

def plans (f : State A → State B) (p : History A) (q : History B) : List (List (Row f)) :=
  if endpoints f p q then choices f (authentic p.block.val) (authentic q.block.val) else []

theorem plan_iff (p : History A) (q : History B) (rs : List (Row f)) :
    rs ∈ plans f p q ↔ Segments p q rs := by
  rw [plans,Segments]
  split
  · rename_i h
    obtain ⟨a,b⟩ := (endpoints_iff ..).mp h
    rw [chosen_iff]
    exact ⟨fun h => ⟨a,b,h⟩,fun h => h.2.2⟩
  · rename_i h
    constructor
    · intro bad; cases bad
    · rintro ⟨a,b,_⟩
      exact (h ((endpoints_iff ..).mpr ⟨a,b⟩)).elim

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes
