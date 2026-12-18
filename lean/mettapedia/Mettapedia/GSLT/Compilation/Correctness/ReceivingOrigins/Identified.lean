module

public import Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.Pack

/-!
# A declared equation read as an identification of members

The module `Identifications` packs `Pair` into the bag `Items`, as `argument_partitions` does, and
its theory `Identified` then declares the equation `Same . |- "A"() = "B"()`. The equations are read
from the elaborated theory (`identification_read`). This file reads each equation between two
constants as a relabelling of members that sends the right constant to the left one
(`identification`). That is a reading of the equation, not CeTTa's stage semantics: an equation is a
conversion in the theory, and CeTTa keeps the constants distinct at this stage. On the compiled
theory, `Observe` on `Expose(Items(B,A))` with conclusion `View(B,A)` checks with `[0,1,1]` and is
rejected with `[1,0,1]`, and the pool stays `A, B`. Nothing here claims that the runtime identifies
the members. The same identification written as two replacements into one label is refused by the
elaboration (`by_name_refused`).

* `identification_fails_route`: **the failing control under the reading.** The bag puts `B` (source
  occurrence `0`) after `A`; read as an identification, the equation ties them, so translating a
  word stage by stage differs from translating it along the composite placement. This holds of the
  reading; CeTTa's stage keeps the pool `A, B`.
* `identification_not_functorial`: under the reading, packing `Pair(B,A)` and then relabelling keeps
  the packed order and gives `[0,1,1]`; packing the relabelled application `Pair(A,A)` gives
  `[1,0,1]`. The two derivations differ only in their words.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.Identified

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.PatternLexOrder (lexLe)
open Mettapedia.GSLT.Compilation.Correctness.CollectionSelections
open Mettapedia.GSLT.Compilation.Correctness.CollectionSelections.StableOrder

section Declarations

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
open Mettapedia.OSLF.MeTTaIL.LanguageDefDSL

/- Packing `Pair` into the bag `Items`, then declaring an equation between `A` and `B`; and an
identification written as two replacements into one label. -/
Module Identifications {
  Theory Commutative() {
    Types { T; }
    Terms {
      A . |- "a" : T;
      B . |- "b" : T;
      Unit . |- "unit" : T;
      Pair . l:T, r:T |- "pair" l r : T;
      Expose . x:T |- "expose" x : T;
      View . x:T, y:T |- "view" x y : T;
    }
    Equations {
      Associate . x:T, y:T, z:T |- "Pair"("Pair"(x,y),z) = "Pair"(x,"Pair"(y,z));
      LeftUnit . x:T |- "Pair"("Unit"(),x) = x;
      RightUnit . x:T |- "Pair"(x,"Unit"()) = x;
      Exchange . x:T, y:T |- "Pair"(x,y) = "Pair"(y,x);
    }
    Rewrites {
      Observe . x:T, y:T |- "Expose"("Pair"(x,y)) ~> "View"(x,y);
    }
  }
  Theory Multiset(src:Commutative) {
    src
    Replacements { Pair => Items . xs:HashBag(T) |- "items" xs : T; }
  }
  Theory Same(src:Commutative) {
    src
    Equations { Same . |- "A"() = "B"(); }
  }
  Theory SameByName(src:Commutative) {
    src
    Replacements {
      A => K . |- "k" : T;
      B => K . |- "k" : T;
    }
  }
  Theory BagEntry() { Multiset(Commutative()) }
  Theory Identified() { Same(Multiset(Commutative())) }
  Theory IdentifiedByName() { SameByName(Multiset(Commutative())) }
  theory Commutative()
}

end Declarations

/-- **Equations between constants read as identifications**: an equation `a() = b()` is read as
sending `b` to `a`. -/
def identifies (equations : List Equation) (h : String) : String :=
  match equations.find? (fun e => match e.left, e.right with
      | .apply a [], .apply b [] => b == h && a != b
      | _, _ => false) with
  | some e => match e.left with
    | .apply a [] => a
    | _ => h
  | none => h

/-- **The equation of `Identified` read as a relabelling of members**, from its declarations. This
is a reading of the equation, not CeTTa's stage semantics, which keeps `A` and `B` distinct. -/
def identification : Pattern → Pattern :=
  relabel (identifies (((Cases.stage Identifications.library Identifications.module
    "Identified").map (·.equations)).getD []))

/-- The packing stage of `Identifications` receives `Pair` by the bag `Items`, as `BagEntry` of
`argument_partitions` does; read as a relabelling, the declared equation sends `B` to `A` and keeps
`A`. -/
theorem identification_read :
    Cases.tableOf Identifications.library Identifications.module "BagEntry" "Pair" =
        some Cases.itemsReception ∧
      identification (Cases.c "B") = Cases.c "A" ∧ identification (Cases.c "A") = Cases.c "A" := by
  decide +kernel

/-- **The same identification by two replacements into one label is refused** (a join
collision). -/
theorem by_name_refused :
    (match Mettapedia.GSLT.LanguageDef.ModuleSource.applyTheory Identifications.library
        Identifications.module ["IdentifiedByName"] [] with
      | .error (.collision _) => true
      | _ => false) = true := by
  decide +kernel

/-! ## The failing control, with the equation read as an identification -/

/-- The bag puts `B` (occurrence `0`) after `A` (occurrence `1`); read as an identification, the
declared equation ties them. -/
theorem identification_ties :
    Stages.keyOf (Stages.flipOccurrence.key Stages.bagEntry) 1 <
        Stages.keyOf (Stages.flipOccurrence.key Stages.bagEntry) 0 ∧
      ∀ i j, Stages.laterKeys Stages.bagEntry Stages.flipOccurrence identification i =
        Stages.laterKeys Stages.bagEntry Stages.flipOccurrence identification j ∨ 2 ≤ max i j := by
  refine ⟨?_, fun i j => ?_⟩
  · change lexLe _ _ = true ∧ ¬ lexLe _ _ = true
    decide +kernel
  · by_cases h : 2 ≤ max i j
    · exact .inr h
    · left
      have hi : i = 0 ∨ i = 1 := by omega
      have hj : j = 0 ∨ j = 1 := by omega
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> decide +kernel

/-- **Failure under the reading.** With the declared equation read as an identification, some word
is translated differently stage by stage and along the composite. -/
theorem identification_fails_route :
    ¬ ∀ closed fs ds,
      ((plan (Finset.range 2) (Stages.keyOf (Stages.flipOccurrence.key Stages.bagEntry))).translate
          .hashBag closed fs (Finset.range 2) ds).bind
        ((plan ((plan (Finset.range 2)
            (Stages.keyOf (Stages.flipOccurrence.key Stages.bagEntry))).pool (Finset.range 2))
            (Stages.laterKeys Stages.bagEntry Stages.flipOccurrence identification)).translate
          .hashBag closed fs ((plan (Finset.range 2)
            (Stages.keyOf (Stages.flipOccurrence.key Stages.bagEntry))).pool (Finset.range 2))) =
      (plan (Finset.range 2) (Stages.laterKeys Stages.bagEntry Stages.flipOccurrence identification ∘
        (plan (Finset.range 2)
          (Stages.keyOf (Stages.flipOccurrence.key Stages.bagEntry))).position)).translate
          .hashBag closed fs (Finset.range 2) ds := by
  obtain ⟨reversed, tie⟩ := identification_ties
  have dense := plan_dense (Finset.range 2) (Stages.keyOf (Stages.flipOccurrence.key Stages.bagEntry))
  have bound (i : ℕ) (hi : i ∈ Finset.range 2) :
      (plan (Finset.range 2) (Stages.keyOf (Stages.flipOccurrence.key Stages.bagEntry))).position i <
        2 := by
    have := Finset.mem_image_of_mem
      (plan (Finset.range 2) (Stages.keyOf (Stages.flipOccurrence.key Stages.bagEntry))).position hi
    rw [dense.2, Finset.card_range] at this
    exact Finset.mem_range.mp this
  refine Stages.fails_of_inversion (i := 0) (j := 1) (by simp) (by simp) (by decide) ?_ reversed
  rcases tie _ _ with h | h
  · exact h
  · have := bound 0 (by simp)
    have := bound 1 (by simp)
    omega

/-! ## Emitted choices under the reading -/

/-- `Observe` on `Expose(Pair(A,A))`: the source application relabelled by the reading. -/
def sameSource : Pack.Source Stages.bagEntry where
  occurrence := ofVariables Cases.itemsReception 0 [Cases.c "A", Cases.c "A"]
  bag := rfl
  fits := Pack.memberFits_of_groups _ _ (by decide) (by decide +kernel)

/-- The relabelled application is the source application relabelled by the reading. -/
theorem same_args :
    sameSource.occurrence.args = Pack.observeSource.occurrence.args.map identification := by
  change [Cases.c "A", Cases.c "A"] = [Cases.c "B", Cases.c "A"].map identification
  decide +kernel

/-- After the relabelling the packed members tie and keep their packed order. -/
theorem identified_order :
    bagOrder (Stages.stageKey identification (Pack.pack Pack.observeSource))
      (Pack.pack Pack.observeSource).size = [0, 1] := by
  decide +kernel

/-- **Under the reading, the emitted words differ**: relabelling after packing keeps `[0,1,1]`,
packing the relabelled application gives `[1,0,1]`. CeTTa's stage, which keeps `A` and `B`
distinct, accepts only `[0,1,1]` for `Expose(Items(B,A))`. -/
theorem identification_not_functorial :
    (Stages.afterStage identification (Pack.pack Pack.observeSource)).tree =
        .step ReceivingWords.binary [{Cases.c "A"}, {Cases.c "A"}] [0, 1, 1] [] [] ∧
      (Pack.pack sameSource).tree =
        .step ReceivingWords.binary [{Cases.c "A"}, {Cases.c "A"}] [1, 0, 1] [] [] := by
  constructor
  · have size : (Pack.pack Pack.observeSource).size = 2 := by decide +kernel
    have kept : Set.EqOn (placement .hashBag (Stages.stageKey identification
        (Pack.pack Pack.observeSource)) (Pack.pack Pack.observeSource).size).position
        Placement.identity.position ↑(Finset.range (Pack.pack Pack.observeSource).size) := by
      intro i hi
      rw [size, Finset.coe_range, Set.mem_Iio] at hi
      change (bagOrder _ _).idxOf i = i
      rw [identified_order]
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl <;> rfl
    obtain ⟨steps, read, -⟩ := Option.map_eq_some_iff.mp
      (Pack.pack_reads Stages.bagEntry Stages.flipOccurrence rfl Pack.observeSource.fits)
    have moved : (placement .hashBag (Stages.stageKey identification (Pack.pack Pack.observeSource))
        (Pack.pack Pack.observeSource).size).translate .hashBag true Stages.flipOccurrence.fields
        (Finset.range (Pack.pack Pack.observeSource).size)
        (Stages.flipOccurrence.word Stages.bagEntry) =
          some (Stages.flipOccurrence.word Stages.bagEntry) :=
      (Pack.translate_congr _ kept rfl).trans (Placement.translate_identity read)
    have tree : (Pack.pack Pack.observeSource).tree =
        Pack.packTree Stages.bagEntry Stages.flipOccurrence := rfl
    simp only [Stages.afterStage]
    rw [tree]
    simp only [Pack.packTree, Derivations.move, Derivations.moveAll, Derivations.Tree.step.injEq,
      and_true]
    rw [moved, Option.getD_some]
    refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
  · simp only [Pack.pack, Pack.packTree, Derivations.Tree.step.injEq, and_true]
    refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

end Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.Identified
