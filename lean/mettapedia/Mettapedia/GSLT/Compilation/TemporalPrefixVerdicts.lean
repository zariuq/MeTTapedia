module

public import Mettapedia.GSLT.Compilation.FiniteTemporalQueries
public import Mettapedia.GSLT.Core.PrefixVerdicts
public import Mettapedia.GSLT.Core.GSLT

/-! # Exact temporal verdicts after a partially observed execution

Each reported tick constrains the state at that tick. Processing these
constraints in the model/tableau product retains alternative histories.
Separate accepting continuations of a formula and its negation distinguish
a definitive answer, a genuine open branch, and an impossible report.
-/


@[expose] public section

namespace Mettapedia.GSLT.Compilation.TemporalPrefixVerdicts

open Mettapedia.Logic.FutureLTL
open Mettapedia.Logic.Relation
open GeneralizedBuchi (Fits)
open FiniteTemporalQueries (productNext productStarts)

variable {X P Y : Type}

theorem fits_map (tests : List (X → Bool)) (view : Y → X) (path : Nat → Y) :
    Fits (tests.map (fun test y => test (view y))) path ↔ Fits tests (fun n => view (path n)) := by
  induction tests generalizing path with
  | nil => rfl
  | cons test rest ih =>
    exact and_congr_right fun _ => ih (fun n => path (n+1))

theorem holds_map (view : Y → X) (read : X → P → Bool) (path : Nat → Y) (f : Formula P) (n : Nat) :
    Holds (fun y p => read (view y) p) path f n ↔ Holds read (fun t => view (path t)) f n := by
  induction f generalizing n with
  | top | atom => rfl
  | neg p ih => exact not_congr (ih n)
  | conj p q ih jh => exact and_congr (ih n) (jh n)
  | next p ih => exact ih _
  | untilF p q ih jh =>
    exact exists_congr fun d => and_congr (jh _) (forall_congr' fun i => forall_congr' fun _ => ih _)

def Compatible (next : X → Finset X) (start : Finset X) (tests : List (X → Bool)) (path : Nat → X) : Prop :=
  path 0 ∈ start ∧ (∀ n, path (n+1) ∈ next (path n)) ∧ Fits tests path

variable [Fintype X] [DecidableEq X] [DecidableEq P]

def mayAfter (next : X → Finset X) (start : Finset X) (read : X → P → Bool) (tests : List (X → Bool)) (f : Formula P) :=
  let graph := productNext next read f
  let starts := GeneralizedBuchi.residualStarts graph (tests.map (fun c s => c s.1)) (productStarts start f)
  GeneralizedBuchi.check graph starts (fun i s => accepting f i s.2)

theorem mayAfter_iff (next : X → Finset X) (start : Finset X) (read : X → P → Bool) (tests : List (X → Bool)) (f : Formula P) :
    mayAfter next start read tests f = true ↔ ∃ path, Compatible next start tests path ∧ Holds read path f 0 := by
  rw [mayAfter,GeneralizedBuchi.check_iff,GeneralizedBuchi.residual_iff]
  simp only [fits_map]
  rw [FiniteTemporalQueries.product_paths next start read f (Fits tests)]
  constructor
  · rintro ⟨path,initialState,steps,yes,marks⟩
    exact ⟨path,⟨initialState,steps,marks⟩,yes⟩
  · rintro ⟨path,⟨initialState,steps,marks⟩,yes⟩
    exact ⟨path,initialState,steps,yes,marks⟩

def verdict (next : X → Finset X) (start : Finset X) (read : X → P → Bool) (tests : List (X → Bool)) (f : Formula P) :=
  PrefixVerdicts.fromPossibilities (mayAfter next start read tests f) (mayAfter next start read tests (.neg f))

theorem exact (next : X → Finset X) (start : Finset X) (read : X → P → Bool) (tests : List (X → Bool)) (f : Formula P) :
    verdict next start read tests f = PrefixVerdicts.verdict (Compatible next start) (fun path => Holds read path f 0) tests :=
  PrefixVerdicts.fromPossibilities_exact _ _ _ _ _ (mayAfter_iff ..) (mayAfter_iff next start read tests (.neg f))

/-- Real GSLT executions of a single start inside the observed region. -/
def SourceCompatible (S : GSLT) (s : S.Term) (tests : List (S.Term → Bool)) (path : Nat → S.Term) :=
  path 0 = s ∧ (∀ n, S.Step (path n) (path (n+1))) ∧ Fits tests path

section Region
variable {S : GSLT} [DecidableEq S.Term] (D : Finset S.Term) (rows : S.Term → Finset S.Term)
variable (closed : ∀ x ∈ D, rows x ⊆ D) (covers : ∀ x ∈ D, ∀ y, y ∈ rows x ↔ S.Step x y)

def regionRows (x : D) : Finset D := (rows x.val).subtype (· ∈ D)

include closed covers in
theorem region_may (s : D) (read : S.Term → P → Bool) (tests : List (S.Term → Bool)) (f : Formula P) :
    mayAfter (regionRows D rows) {s} (fun x p => read x.val p) (tests.map (fun c x => c x.val)) f = true ↔
      ∃ path, SourceCompatible S s.val tests path ∧ Holds read path f 0 := by
  rw [mayAfter_iff]
  constructor
  · rintro ⟨path,⟨start,edges,info⟩,yes⟩
    have startEq : path 0 = s := Finset.mem_singleton.mp start
    refine ⟨fun n => (path n).val,⟨congrArg Subtype.val startEq,?_,(fits_map ..).mp info⟩,(holds_map ..).mp yes⟩
    intro n
    apply (covers _ (path n).property _).mp
    exact Finset.mem_subtype.mp (edges n)
  · rintro ⟨path,⟨start,edges,info⟩,yes⟩
    have inside (n : Nat) : path n ∈ D := by
      induction n with
      | zero => exact start ▸ s.property
      | succ n ih => exact closed _ ih ((covers _ ih _).mpr (edges n))
    let lift := fun n => (⟨path n,inside n⟩ : D)
    refine ⟨lift,⟨Finset.mem_singleton.mpr (Subtype.ext start),?_,(fits_map tests Subtype.val lift).mpr info⟩,
      (holds_map Subtype.val read lift f 0).mpr yes⟩
    intro n
    exact Finset.mem_subtype.mpr ((covers _ (inside n) _).mpr (edges n))

include closed covers in
theorem gslt_verdict (s : D) (read : S.Term → P → Bool) (tests : List (S.Term → Bool)) (f : Formula P) :
    verdict (regionRows D rows) {s} (fun x p => read x.val p) (tests.map (fun c x => c x.val)) f =
      PrefixVerdicts.verdict (SourceCompatible S s.val) (fun path => Holds read path f 0) tests :=
  PrefixVerdicts.fromPossibilities_exact _ _ _ _ _ (region_may D rows closed covers s read tests f)
    (region_may D rows closed covers s read tests (.neg f))

end Region
end Mettapedia.GSLT.Compilation.TemporalPrefixVerdicts
