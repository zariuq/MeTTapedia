module

public import Mettapedia.GSLT.Compilation.TemporalPrefixVerdicts
public import Mathlib.Computability.DFA

/-! # Streaming a future-LTL verdict

The observer keeps both sets of possible model/tableau states. One
tracks continuations satisfying the formula and the other tracks its
negation. A new report advances each set once. A query policy can
recognize any chosen subset of the four verdicts.
-/

@[expose] public section

namespace Mettapedia.GSLT.Compilation.TemporalVerdictMonitor

open Mettapedia.Logic.FutureLTL
open Mettapedia.Logic.Relation
open FiniteTemporalQueries (productNext productStarts)
variable {X P A : Type} [Fintype X] [DecidableEq X] [DecidableEq P]

abbrev Memory (X : Type) {P : Type} [DecidableEq P] (f : Formula P) :=
  Finset (X × State f) × Finset (X × State (.neg f))

instance memoryDecidableEq (X : Type) [DecidableEq X] {P : Type} [DecidableEq P] (f : Formula P) :
    DecidableEq (Memory X f) := by
  let side (g : Formula P) : DecidableEq (Finset (X × State g)) := inferInstance
  let pair (U V : Type) [DecidableEq U] [DecidableEq V] : DecidableEq (U × V) := inferInstance
  exact @pair _ _ (side f) (side (.neg f))

def initial (start : Finset X) (f : Formula P) : Memory X f :=
  (productStarts start f,productStarts start (.neg f))

def advance (next : X → Finset X) (read : X → P → Bool) (g : Formula P)
    (current : Finset (X × State g)) (report : X → Bool) :=
  (current.filter (fun x => report x.1)).biUnion (productNext next read g)

def update (next : X → Finset X) (read : X → P → Bool) (f : Formula P) (current : Memory X f)
    (report : X → Bool) : Memory X f :=
  (advance next read f current.1 report,advance next read (.neg f) current.2 report)

def answer (next : X → Finset X) (read : X → P → Bool) (f : Formula P) (current : Memory X f) :=
  PrefixVerdicts.fromPossibilities
    (GeneralizedBuchi.check (productNext next read f) current.1 (fun i x => accepting f i x.2))
    (GeneralizedBuchi.check (productNext next read (.neg f)) current.2 (fun i x => accepting (.neg f) i x.2))

omit [Fintype X] in
theorem folded (next : X → Finset X) (read : X → P → Bool) (f : Formula P) (tests : List (X → Bool)) (r : Memory X f) :
    tests.foldl (update next read f) r =
      (GeneralizedBuchi.residualStarts (productNext next read f) (tests.map (fun c x => c x.1)) r.1,
       GeneralizedBuchi.residualStarts (productNext next read (.neg f)) (tests.map (fun c x => c x.1)) r.2) := by
  induction tests generalizing r with
  | nil => rfl
  | cons test rest ih => exact ih _

theorem verdict (next : X → Finset X) (start : Finset X) (read : X → P → Bool) (f : Formula P)
    (tests : List (X → Bool)) :
    answer next read f (tests.foldl (update next read f) (initial start f)) =
      TemporalPrefixVerdicts.verdict next start read tests f := by
  rw [folded]
  rfl

/-- Every finite report alphabet can use the same memory update. The
selected verdicts need not be accepting in the source temporal formula. -/
def monitor (next : X → Finset X) (start : Finset X) (read : X → P → Bool) (f : Formula P)
    (sensor : A → X → Bool) (wanted : Option PrefixVerdicts.Verdict → Bool) : DFA A (Memory X f) where
  start := initial start f
  step r a := update next read f r (sensor a)
  accept := {r | wanted (answer next read f r) = true}

theorem accepts_iff (next : X → Finset X) (start : Finset X) (read : X → P → Bool) (f : Formula P)
    (sensor : A → X → Bool) (wanted : Option PrefixVerdicts.Verdict → Bool) (reports : List A) :
    reports ∈ (monitor next start read f sensor wanted).accepts ↔
      wanted (PrefixVerdicts.verdict (TemporalPrefixVerdicts.Compatible next start)
        (fun path => Holds read path f 0) (reports.map sensor)) = true := by
  have fold (xs : List A) (r : Memory X f) :
      (monitor next start read f sensor wanted).evalFrom r xs = (xs.map sensor).foldl (update next read f) r := by
    induction xs generalizing r with
    | nil => rfl
    | cons x xs ih => exact ih _
  change wanted (answer next read f ((monitor next start read f sensor wanted).evalFrom (initial start f) reports)) = true ↔ _
  rw [fold,verdict,TemporalPrefixVerdicts.exact]

end Mettapedia.GSLT.Compilation.TemporalVerdictMonitor
