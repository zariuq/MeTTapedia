module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.ObserverSpaces
meta import Mettapedia.Languages.MeTTa.PrimeComparisons.ObserverSpaces

/-!
# Running observer programs

From the Lean project, after building PrimeComparisons.StudyBuild:
`lake env lean ../../examples/observable-realization/Observers.lean`.
The computations below call the functions used by the theorems.
-/

@[expose] public section
set_option autoImplicit false

namespace ObserverDemo

open Mettapedia.Logic.Metaphysics.Ultrainfinite
open Mettapedia.GSLT.Dynamics
open Mettapedia.TypeTheory.Calculi.SingleBaseSTLC.IntrinsicSTT.Observer
open Mettapedia.Languages.MeTTa.PrimeComparisons
open ObserverPrograms ObserverRealizability
open InteractiveReports

def installed := Uniform.nestedRead.substitute (Uniform.wire Uniform.alwaysFirst)
def relayed := reify (DecisionTree.relay (Uniform.messages Uniform.alwaysFirst)
  (compile Uniform.nestedRead))

-- These programs agree on every static Boolean interpretation.
#eval (Synthesis.counter (BooleanReading.agreement installed relayed)).isNone
-- A one-reply script exposes the extra request.
#eval separate (compile installed) (compile relayed)
#eval separate (compile relayed) (compile installed)

def changing : Instrument Bool := fun _ s => (!s, s)
#eval ((interact changing (compile installed) false).2,
       (interact changing (compile relayed) false).2)

def trial : Signal.Subject := (fun i => decide (i = 2), fun i => decide (i = 2))

def inspect (k : ℕ) :=
  let d := compile (Signal.client k)
  (Signal.logical trial d, Signal.physical trial d)

-- A silent prefix, then two confirmations on a single specimen read.
#eval inspect 2
#eval inspect 4

-- Count sensors or pay for their declared prices.
open Synthesis.Costs in
#eval (Synthesis.cheapest offer correct [false,true] List.length [0,1,2],
       Synthesis.cheapest offer correct [false,true] price [0,1,2])

-- A query at a large address need not enumerate intervening positions.
#eval (Synthesis.Sparse.search (Synthesis.repeatCheck 1000000) (fun _ => none)).2

-- One explicit feedback calculation: equations versus simultaneous iteration.
open Feedback Presentations in
#eval ((update Swap.system (fun _ => true))^[10] (Swap.opposed false) 0,
       (update Swap.system (fun _ => true))^[11] (Swap.opposed false) 0,
       (exportAnswer (law Swap.system) port (peer 0) 1).run (fun _ => true))

open Feedback Presentations in
#eval (resolved (law Contrast.system) port (peer 0) 2,
       resolved (law Contrast.system) port Contrast.apart 2)

-- Can a reader report disagreement without choosing anyone's private bit?
open Feedback Presentations Publication in
#eval (resolved (law (duo (Synthesis.Examples.bit 1))) port Contrast.apart 2,
       resolved (law (duo (Synthesis.Examples.bit 1))) channel Contrast.apart 2,
       resolved (law (duo gated)) channel Contrast.apart 2)

open Feedback Publication in
#eval let plan := compile (publisher (duo gated) Contrast.apart 2)
      (Signal.physical (fun _ => false, fun _ => true) plan,
       Signal.physical (fun _ => true, fun _ => true) plan)

-- A failed publication supplies a pair of distinguishable raw worlds
-- that would give the reader the same reports.
open Publication in
#eval ((blocked gated).isNone, (blocked (Synthesis.Examples.bit 1)).map fun x =>
        let y := FirstSignalService.view (tapes x)
        ((x 0,x 1), (y 0,y 1)))

-- A correct answer can have different occurrence evidence on a fresh read.
open ObserverSpaces.Example in
#eval [(decision ready, slots ready), (decision (change true), slots (change true))]

end ObserverDemo
