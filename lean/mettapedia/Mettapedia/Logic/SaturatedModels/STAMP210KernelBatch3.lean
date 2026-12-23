module

public import Mettapedia.Logic.SaturatedModels.FiniteObstructionKernel

/-! # Lean 4 Kernel Replay of STAMP Finite-Impossibility Batch 3 (70 problems) -/

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 200000

namespace Mettapedia.Logic.SaturatedModels.STAMP210KernelBatch3

open Mettapedia.Languages.MeTTa.Relay.ClauseArticle
open Mettapedia.Logic.SaturatedModels.FiniteObstructionKernel

def entry_3150_2135 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 1)]), (.slot 0)]), (.slot 1)])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "m" [(.node "b" []), (.node "b" [])]), (.node "b" [])]), (.node "m" [(.node "a" []), (.node "b" [])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 0), (.slot 1)]) (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 1)]), (.slot 0)]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "b" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_3150_411 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 1)]), (.slot 0)]), (.slot 1)])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "a" [])])])])])]))])], [
    .cancelLeft 0 true 0 2 3 (.node "m" [(.slot 0), (.slot 1)]) (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 1)]), (.slot 0)]),
    .rotate 0 true 0 (.node "m" [(.slot 0), (.slot 1)]) (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 1)]), (.slot 0)]),
    .fo (.superpose 3 0 false 2 0 [1]),
    .fo (.superpose 3 0 false 3 0 [1, 2]),
    .fo (.superpose 3 0 false 4 0 [2, 2]),
    .fo (.superpose 5 0 false 3 0 [1, 2]),
    .fo (.delete 6 0),
    .fo (.superpose 7 0 true 3 0 [1, 1]),
    .fo (.superpose 8 0 false 0 0 [2, 1, 1]),
    .fo (.superpose 10 0 true 9 0 [1, 1, 2]),
    .fo (.superpose 3 0 false 11 0 [1, 1]),
    .fo (.superpose 12 0 false 1 0 [2]),
    .fo (.delete 13 0)
  ])

def entry_3150_477 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 1)]), (.slot 0)]), (.slot 1)])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "b" []), (.node "m" [(.node "a" []), (.node "m" [(.node "b" []), (.node "m" [(.node "b" []), (.node "b" [])])])])])]))])], [
    .cancelLeft 0 true 0 2 3 (.node "m" [(.slot 0), (.slot 1)]) (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 1)]), (.slot 0)]),
    .rotate 0 true 0 (.node "m" [(.slot 0), (.slot 1)]) (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 1)]), (.slot 0)]),
    .fo (.superpose 3 0 false 2 0 [1]),
    .fo (.superpose 3 0 false 3 0 [1, 2]),
    .fo (.superpose 3 0 false 4 0 [2, 2]),
    .fo (.superpose 5 0 false 3 0 [1, 2]),
    .fo (.delete 6 0),
    .fo (.superpose 7 0 true 3 0 [1, 1]),
    .fo (.superpose 8 0 false 0 0 [2, 1, 1]),
    .fo (.superpose 10 0 true 9 0 [1, 1, 2]),
    .fo (.superpose 3 0 false 11 0 [1, 1]),
    .fo (.superpose 12 0 false 1 0 [2]),
    .fo (.delete 13 0)
  ])

def entry_3161_1426 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 2)]), (.slot 0)]), (.slot 2)])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "a" [])])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 0), (.slot 2)]) (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 2)]), (.slot 0)]),
    .fo (.superpose 0 0 true 0 0 [2, 1]),
    .fo (.superpose 3 0 false 1 0 [2, 1]),
    .fo (.superpose 3 0 false 4 0 [2, 2, 2]),
    .inst 5 [(10, (.slot 21))],
    .fo (.superpose 2 0 false 2 0 [1, 2]),
    .fo (.superpose 7 0 true 6 0 [2]),
    .fo (.superpose 7 0 false 8 0 [2]),
    .inst 9 [(4, (.node "a" [])), (87, (.slot 0))],
    .fo (.superpose 3 0 false 10 0 [2, 1]),
    .fo (.superpose 2 0 false 11 0 [2]),
    .fo (.delete 12 0)
  ])

def entry_3161_1429 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 2)]), (.slot 0)]), (.slot 2)])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "m" [(.node "a" []), (.node "m" [(.node "b" []), (.node "b" [])])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 0), (.slot 2)]) (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 2)]), (.slot 0)]),
    .fo (.superpose 0 0 true 0 0 [2, 1]),
    .fo (.superpose 3 0 false 1 0 [2, 2, 2]),
    .fo (.superpose 3 0 false 4 0 [2, 1]),
    .fo (.superpose 2 0 false 5 0 [2]),
    .fo (.delete 6 0)
  ])

def entry_3161_1488 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 2)]), (.slot 0)]), (.slot 2)])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "b" []), (.node "a" [])]), (.node "m" [(.node "b" []), (.node "m" [(.node "a" []), (.node "a" [])])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 0), (.slot 2)]) (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 2)]), (.slot 0)]),
    .fo (.superpose 0 0 true 0 0 [2, 1]),
    .fo (.superpose 3 0 false 1 0 [2, 2, 2]),
    .fo (.superpose 2 0 false 0 0 [2, 1, 1]),
    .fo (.superpose 5 0 true 4 0 [2]),
    .fo (.delete 6 0)
  ])

def entry_3161_1492 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 2)]), (.slot 0)]), (.slot 2)])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "b" []), (.node "a" [])]), (.node "m" [(.node "b" []), (.node "m" [(.node "b" []), (.node "b" [])])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 0), (.slot 2)]) (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 2)]), (.slot 0)]),
    .fo (.superpose 0 0 true 0 0 [2, 1]),
    .fo (.superpose 3 0 false 1 0 [2, 2, 2]),
    .fo (.superpose 2 0 false 0 0 [2, 1, 1]),
    .fo (.superpose 5 0 true 4 0 [2]),
    .fo (.delete 6 0)
  ])

def entry_3161_1496 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("c", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 2)]), (.slot 0)]), (.slot 2)])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "b" []), (.node "a" [])]), (.node "m" [(.node "b" []), (.node "m" [(.node "c" []), (.node "c" [])])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 0), (.slot 2)]) (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 2)]), (.slot 0)]),
    .fo (.superpose 0 0 true 0 0 [2, 1]),
    .fo (.superpose 3 0 false 1 0 [2, 2, 2]),
    .fo (.superpose 2 0 false 0 0 [2, 1, 1]),
    .fo (.superpose 5 0 true 4 0 [2]),
    .fo (.delete 6 0)
  ])

def entry_3161_1515 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 2)]), (.slot 0)]), (.slot 2)])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "b" []), (.node "b" [])]), (.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "a" [])])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 0), (.slot 2)]) (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 2)]), (.slot 0)]),
    .fo (.superpose 0 0 true 0 0 [2, 1]),
    .fo (.superpose 3 0 false 1 0 [2, 1]),
    .inst 4 [(10, (.node "a" []))],
    .fo (.superpose 3 0 false 5 0 [2, 1]),
    .fo (.superpose 3 0 false 6 0 [2, 2, 2]),
    .inst 7 [(10, (.slot 21))],
    .fo (.superpose 2 0 false 2 0 [1, 1]),
    .fo (.superpose 9 0 false 8 0 [2, 2]),
    .fo (.superpose 3 0 false 10 0 [2, 1]),
    .inst 11 [(9, (.slot 0)), (10, (.node "a" []))],
    .fo (.superpose 9 0 false 12 0 [2]),
    .fo (.delete 13 0)
  ])

def entry_3161_1519 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 2)]), (.slot 0)]), (.slot 2)])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "b" []), (.node "b" [])]), (.node "m" [(.node "a" []), (.node "m" [(.node "b" []), (.node "b" [])])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 0), (.slot 2)]) (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 2)]), (.slot 0)]),
    .fo (.superpose 0 0 true 0 0 [2, 1]),
    .fo (.superpose 3 0 false 1 0 [2, 1]),
    .fo (.superpose 3 0 false 4 0 [2, 2, 2]),
    .inst 5 [(10, (.slot 21))],
    .fo (.superpose 2 0 false 2 0 [1, 2]),
    .fo (.superpose 7 0 true 6 0 [2]),
    .fo (.superpose 7 0 false 8 0 [2]),
    .inst 9 [(4, (.node "a" [])), (87, (.slot 0))],
    .fo (.superpose 3 0 false 10 0 [2, 1]),
    .fo (.superpose 2 0 false 11 0 [2]),
    .fo (.delete 12 0)
  ])

def entry_3161_1523 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("c", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 2)]), (.slot 0)]), (.slot 2)])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "b" []), (.node "b" [])]), (.node "m" [(.node "a" []), (.node "m" [(.node "c" []), (.node "c" [])])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 0), (.slot 2)]) (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 2)]), (.slot 0)]),
    .fo (.superpose 0 0 true 0 0 [2, 1]),
    .fo (.superpose 3 0 false 1 0 [2, 1]),
    .fo (.superpose 3 0 false 4 0 [2, 2, 2]),
    .inst 5 [(10, (.node "a" [])), (21, (.node "a" []))],
    .fo (.superpose 3 0 false 6 0 [2, 1]),
    .fo (.superpose 3 0 false 7 0 [2, 2, 2]),
    .inst 8 [(10, (.slot 21))],
    .fo (.superpose 2 0 false 2 0 [1, 1]),
    .fo (.superpose 10 0 false 9 0 [2, 2]),
    .fo (.superpose 3 0 false 11 0 [2, 1]),
    .inst 12 [(9, (.slot 0)), (10, (.node "a" []))],
    .fo (.superpose 10 0 false 13 0 [2]),
    .fo (.delete 14 0)
  ])

def entry_3161_2041 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 2)]), (.slot 0)]), (.slot 2)])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "b" [])]), (.node "m" [(.node "a" []), (.node "b" [])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 0), (.slot 2)]) (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 2)]), (.slot 0)]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "a" [])), (2, (.node "b" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_3161_2135 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 2)]), (.slot 0)]), (.slot 2)])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "m" [(.node "b" []), (.node "b" [])]), (.node "b" [])]), (.node "m" [(.node "a" []), (.node "b" [])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 0), (.slot 2)]) (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 2)]), (.slot 0)]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "b" [])), (2, (.node "b" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_3161_2146 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("c", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 2)]), (.slot 0)]), (.slot 2)])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "m" [(.node "b" []), (.node "b" [])]), (.node "c" [])]), (.node "m" [(.node "a" []), (.node "c" [])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 0), (.slot 2)]) (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 2)]), (.slot 0)]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "b" [])), (2, (.node "c" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_3161_411 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 2)]), (.slot 0)]), (.slot 2)])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "a" [])])])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 0), (.slot 2)]) (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 2)]), (.slot 0)]),
    .fo (.superpose 0 0 true 0 0 [2, 1]),
    .fo (.superpose 3 0 false 1 0 [2, 2, 2, 2]),
    .fo (.superpose 2 0 false 2 0 [1, 1]),
    .fo (.superpose 5 0 false 4 0 [2]),
    .fo (.delete 6 0)
  ])

def entry_3161_414 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 2)]), (.slot 0)]), (.slot 2)])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "m" [(.node "b" []), (.node "b" [])])])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 0), (.slot 2)]) (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 2)]), (.slot 0)]),
    .fo (.superpose 0 0 true 0 0 [2, 1]),
    .fo (.superpose 3 0 false 1 0 [2, 2, 2, 2]),
    .fo (.superpose 2 0 false 2 0 [1, 1]),
    .fo (.superpose 5 0 false 4 0 [2]),
    .fo (.delete 6 0)
  ])

def entry_3161_473 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 2)]), (.slot 0)]), (.slot 2)])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "b" []), (.node "m" [(.node "a" []), (.node "m" [(.node "b" []), (.node "m" [(.node "a" []), (.node "a" [])])])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 0), (.slot 2)]) (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 2)]), (.slot 0)]),
    .fo (.superpose 0 0 true 0 0 [2, 1]),
    .fo (.superpose 3 0 false 1 0 [2, 2, 2, 2]),
    .fo (.superpose 2 0 false 2 0 [1, 1]),
    .fo (.superpose 5 0 false 4 0 [2]),
    .fo (.delete 6 0)
  ])

def entry_3161_477 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 2)]), (.slot 0)]), (.slot 2)])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "b" []), (.node "m" [(.node "a" []), (.node "m" [(.node "b" []), (.node "m" [(.node "b" []), (.node "b" [])])])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 0), (.slot 2)]) (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 2)]), (.slot 0)]),
    .fo (.superpose 0 0 true 0 0 [2, 1]),
    .fo (.superpose 3 0 false 1 0 [2, 2, 2, 2]),
    .fo (.superpose 2 0 false 2 0 [1, 1]),
    .fo (.superpose 5 0 false 4 0 [2]),
    .fo (.delete 6 0)
  ])

def entry_3161_481 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("c", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 2)]), (.slot 0)]), (.slot 2)])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "b" []), (.node "m" [(.node "a" []), (.node "m" [(.node "b" []), (.node "m" [(.node "c" []), (.node "c" [])])])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 0), (.slot 2)]) (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 2)]), (.slot 0)]),
    .fo (.superpose 0 0 true 0 0 [2, 1]),
    .fo (.superpose 3 0 false 1 0 [2, 2, 2, 2]),
    .fo (.superpose 2 0 false 2 0 [1, 1]),
    .fo (.superpose 5 0 false 4 0 [2]),
    .fo (.delete 6 0)
  ])

def entry_3588_3862 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.node "m" [(.slot 0), (.slot 1)]), (.node "m" [(.slot 2), (.node "m" [(.node "m" [(.slot 0), (.slot 1)]), (.slot 2)])])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "m" [(.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "a" [])])]), (.node "a" [])])]))])], [
    .rotateImage 0 true 3 (.node "m" [(.slot 2), (.slot 3)]) (.node "m" [(.slot 3), (.slot 2)]) (.node "m" [(.slot 0), (.slot 1)]) [(0, (.slot 2)), (1, (.slot 3))] [(0, (.slot 3)), (1, (.slot 2))],
    .inst 2 [(0, (.node "a" [])), (1, (.node "a" [])), (2, (.node "a" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_3588_3878 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.node "m" [(.slot 0), (.slot 1)]), (.node "m" [(.slot 2), (.node "m" [(.node "m" [(.slot 0), (.slot 1)]), (.slot 2)])])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "m" [(.node "m" [(.node "b" []), (.node "m" [(.node "a" []), (.node "a" [])])]), (.node "b" [])])]))])], [
    .rotateImage 0 true 3 (.node "m" [(.slot 2), (.slot 3)]) (.node "m" [(.slot 3), (.slot 2)]) (.node "m" [(.slot 0), (.slot 1)]) [(0, (.slot 2)), (1, (.slot 3))] [(0, (.slot 3)), (1, (.slot 2))],
    .inst 2 [(0, (.node "a" [])), (1, (.node "a" [])), (2, (.node "b" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_3588_3917 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.node "m" [(.slot 0), (.slot 1)]), (.node "m" [(.slot 2), (.node "m" [(.node "m" [(.slot 0), (.slot 1)]), (.slot 2)])])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "a" []), (.node "b" [])]), (.node "m" [(.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "b" [])])]), (.node "a" [])])]))])], [
    .rotateImage 0 true 3 (.node "m" [(.slot 2), (.slot 3)]) (.node "m" [(.slot 3), (.slot 2)]) (.node "m" [(.slot 0), (.slot 1)]) [(0, (.slot 2)), (1, (.slot 3))] [(0, (.slot 3)), (1, (.slot 2))],
    .inst 2 [(0, (.node "a" [])), (1, (.node "b" [])), (2, (.node "a" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_3588_3955 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.node "m" [(.slot 0), (.slot 1)]), (.node "m" [(.slot 2), (.node "m" [(.node "m" [(.slot 0), (.slot 1)]), (.slot 2)])])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "a" []), (.node "b" [])]), (.node "m" [(.node "m" [(.node "b" []), (.node "m" [(.node "a" []), (.node "b" [])])]), (.node "b" [])])]))])], [
    .rotateImage 0 true 3 (.node "m" [(.slot 2), (.slot 3)]) (.node "m" [(.slot 3), (.slot 2)]) (.node "m" [(.slot 0), (.slot 1)]) [(0, (.slot 2)), (1, (.slot 3))] [(0, (.slot 3)), (1, (.slot 2))],
    .inst 2 [(0, (.node "a" [])), (1, (.node "b" [])), (2, (.node "b" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_3588_3994 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("c", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.node "m" [(.slot 0), (.slot 1)]), (.node "m" [(.slot 2), (.node "m" [(.node "m" [(.slot 0), (.slot 1)]), (.slot 2)])])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "a" []), (.node "b" [])]), (.node "m" [(.node "m" [(.node "c" []), (.node "m" [(.node "a" []), (.node "b" [])])]), (.node "c" [])])]))])], [
    .rotateImage 0 true 3 (.node "m" [(.slot 2), (.slot 3)]) (.node "m" [(.slot 3), (.slot 2)]) (.node "m" [(.slot 0), (.slot 1)]) [(0, (.slot 2)), (1, (.slot 3))] [(0, (.slot 3)), (1, (.slot 2))],
    .inst 2 [(0, (.node "a" [])), (1, (.node "b" [])), (2, (.node "c" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_3994_3456 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.node "m" [(.slot 0), (.slot 1)]), (.node "m" [(.node "m" [(.slot 2), (.node "m" [(.slot 0), (.slot 1)])]), (.slot 2)])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "m" [(.node "a" []), (.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "a" [])])])]))])], [
    .rotateImage 0 true 3 (.node "m" [(.slot 3), (.slot 2)]) (.node "m" [(.slot 2), (.slot 3)]) (.node "m" [(.slot 0), (.slot 1)]) [(0, (.slot 3)), (1, (.slot 2))] [(0, (.slot 2)), (1, (.slot 3))],
    .inst 2 [(0, (.node "a" [])), (1, (.node "a" [])), (2, (.node "a" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_3994_3472 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.node "m" [(.slot 0), (.slot 1)]), (.node "m" [(.node "m" [(.slot 2), (.node "m" [(.slot 0), (.slot 1)])]), (.slot 2)])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "m" [(.node "b" []), (.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "b" [])])])]))])], [
    .rotateImage 0 true 3 (.node "m" [(.slot 3), (.slot 2)]) (.node "m" [(.slot 2), (.slot 3)]) (.node "m" [(.slot 0), (.slot 1)]) [(0, (.slot 3)), (1, (.slot 2))] [(0, (.slot 2)), (1, (.slot 3))],
    .inst 2 [(0, (.node "a" [])), (1, (.node "a" [])), (2, (.node "b" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_3994_3511 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.node "m" [(.slot 0), (.slot 1)]), (.node "m" [(.node "m" [(.slot 2), (.node "m" [(.slot 0), (.slot 1)])]), (.slot 2)])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "a" []), (.node "b" [])]), (.node "m" [(.node "a" []), (.node "m" [(.node "m" [(.node "a" []), (.node "b" [])]), (.node "a" [])])])]))])], [
    .rotateImage 0 true 3 (.node "m" [(.slot 3), (.slot 2)]) (.node "m" [(.slot 2), (.slot 3)]) (.node "m" [(.slot 0), (.slot 1)]) [(0, (.slot 3)), (1, (.slot 2))] [(0, (.slot 2)), (1, (.slot 3))],
    .inst 2 [(0, (.node "a" [])), (1, (.node "b" [])), (2, (.node "a" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_3994_3549 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.node "m" [(.slot 0), (.slot 1)]), (.node "m" [(.node "m" [(.slot 2), (.node "m" [(.slot 0), (.slot 1)])]), (.slot 2)])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "a" []), (.node "b" [])]), (.node "m" [(.node "b" []), (.node "m" [(.node "m" [(.node "a" []), (.node "b" [])]), (.node "b" [])])])]))])], [
    .rotateImage 0 true 3 (.node "m" [(.slot 3), (.slot 2)]) (.node "m" [(.slot 2), (.slot 3)]) (.node "m" [(.slot 0), (.slot 1)]) [(0, (.slot 3)), (1, (.slot 2))] [(0, (.slot 2)), (1, (.slot 3))],
    .inst 2 [(0, (.node "a" [])), (1, (.node "b" [])), (2, (.node "b" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_3994_3588 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("c", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.node "m" [(.slot 0), (.slot 1)]), (.node "m" [(.node "m" [(.slot 2), (.node "m" [(.slot 0), (.slot 1)])]), (.slot 2)])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "a" []), (.node "b" [])]), (.node "m" [(.node "c" []), (.node "m" [(.node "m" [(.node "a" []), (.node "b" [])]), (.node "c" [])])])]))])], [
    .rotateImage 0 true 3 (.node "m" [(.slot 3), (.slot 2)]) (.node "m" [(.slot 2), (.slot 3)]) (.node "m" [(.slot 0), (.slot 1)]) [(0, (.slot 3)), (1, (.slot 2))] [(0, (.slot 2)), (1, (.slot 3))],
    .inst 2 [(0, (.node "a" [])), (1, (.node "b" [])), (2, (.node "c" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_467_2847 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 0), (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.slot 1)])])])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "a" [])])]), (.node "a" [])]), (.node "a" [])])]))])], [
    .introInjectiveInverse 0 true 0 1 2 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.slot 1)])])]) (.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 2)])]) "sinv_0",
    .cancelLeft 0 true 0 2 3 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.slot 1)])])]),
    .fo (.superpose 2 0 false 0 0 [2, 2, 2, 2]),
    .fo (.superpose 0 0 true 5 0 [2, 2]),
    .fo (.superpose 6 0 false 5 0 [2, 1]),
    .fo (.superpose 6 0 true 7 0 [2, 1]),
    .fo (.superpose 6 0 true 8 0 [2, 2, 2]),
    .fo (.superpose 6 0 true 9 0 [2, 2]),
    .fo (.superpose 2 0 false 4 0 [1]),
    .fo (.superpose 2 0 false 5 0 [2, 2, 2]),
    .fo (.superpose 10 0 false 6 0 [2, 1]),
    .fo (.superpose 12 0 true 11 0 [2]),
    .fo (.delete 14 0),
    .fo (.superpose 0 0 true 11 0 [2]),
    .fo (.superpose 2 0 false 16 1 [2, 2, 2]),
    .fo (.delete 17 1),
    .fo (.superpose 15 0 true 13 0 [2, 1]),
    .fo (.superpose 18 0 true 1 0 [2, 1, 1]),
    .fo (.superpose 15 0 true 20 0 [2, 1]),
    .fo (.superpose 19 0 true 21 0 [2]),
    .fo (.delete 22 0)
  ])

def entry_477_1426 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 1), (.slot 1)])])])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "a" [])])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 1), (.slot 1)])])]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "a" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_477_1492 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 1), (.slot 1)])])])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "b" []), (.node "a" [])]), (.node "m" [(.node "b" []), (.node "m" [(.node "b" []), (.node "b" [])])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 1), (.slot 1)])])]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "b" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_477_1519 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 1), (.slot 1)])])])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "b" []), (.node "b" [])]), (.node "m" [(.node "a" []), (.node "m" [(.node "b" []), (.node "b" [])])])])]))])], [
    .cancelLeft 0 true 0 2 3 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 1), (.slot 1)])])]),
    .rotate 0 true 0 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 1), (.slot 1)])])]),
    .fo (.superpose 3 0 false 2 0 [1]),
    .fo (.superpose 3 0 false 4 0 [2, 1]),
    .fo (.delete 5 0),
    .fo (.superpose 6 0 false 0 0 [2, 2, 2]),
    .fo (.superpose 7 0 true 1 0 [2]),
    .fo (.delete 8 0)
  ])

def entry_477_2035 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 1), (.slot 1)])])])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "a" [])]), (.node "m" [(.node "a" []), (.node "a" [])])])]))])], [
    .cancelLeft 0 true 0 2 3 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 1), (.slot 1)])])]),
    .rotate 0 true 0 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 1), (.slot 1)])])]),
    .fo (.superpose 3 0 false 2 0 [1]),
    .fo (.superpose 3 0 false 4 0 [2, 1]),
    .fo (.delete 5 0),
    .fo (.superpose 6 0 false 3 0 [1, 2]),
    .fo (.superpose 7 0 false 1 0 [2]),
    .fo (.delete 8 0)
  ])

def entry_477_2128 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 1), (.slot 1)])])])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "m" [(.node "b" []), (.node "b" [])]), (.node "a" [])]), (.node "m" [(.node "b" []), (.node "b" [])])])]))])], [
    .cancelLeft 0 true 0 2 3 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 1), (.slot 1)])])]),
    .rotate 0 true 0 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 1), (.slot 1)])])]),
    .fo (.superpose 3 0 false 2 0 [1]),
    .fo (.superpose 3 0 false 4 0 [2, 1]),
    .fo (.delete 5 0),
    .fo (.superpose 6 0 false 3 0 [1, 2]),
    .fo (.superpose 7 0 false 1 0 [2]),
    .fo (.delete 8 0)
  ])

def entry_477_2135 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 1), (.slot 1)])])])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "m" [(.node "b" []), (.node "b" [])]), (.node "b" [])]), (.node "m" [(.node "a" []), (.node "b" [])])])]))])], [
    .cancelLeft 0 true 0 2 3 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 1), (.slot 1)])])]),
    .rotate 0 true 0 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 1), (.slot 1)])])]),
    .fo (.superpose 3 0 false 2 0 [1]),
    .fo (.superpose 3 0 false 3 0 [1, 1]),
    .fo (.superpose 3 0 false 4 0 [2, 1]),
    .fo (.superpose 5 0 false 3 0 [1, 1]),
    .fo (.delete 6 0),
    .fo (.superpose 7 0 true 3 0 [1, 2]),
    .fo (.superpose 8 0 false 0 0 [2, 2, 2]),
    .fo (.superpose 7 0 true 0 0 [2, 2, 2]),
    .fo (.superpose 10 0 true 9 0 [1, 2, 1]),
    .fo (.superpose 10 0 true 11 0 [2, 2, 2, 1]),
    .fo (.superpose 3 0 false 12 0 [1, 2]),
    .fo (.superpose 14 0 false 13 0 [2, 2, 2]),
    .fo (.superpose 3 0 false 15 0 [2, 1, 1, 1, 1]),
    .fo (.superpose 3 0 false 16 0 [2, 1, 1, 2, 1]),
    .fo (.superpose 10 0 true 17 0 [2, 1, 1, 1]),
    .fo (.superpose 10 0 true 18 0 [2, 1, 1, 2]),
    .fo (.superpose 3 0 false 19 0 [2, 2, 2, 1]),
    .fo (.superpose 3 0 false 20 0 [2, 2, 2]),
    .fo (.superpose 21 0 true 1 0 [2]),
    .fo (.delete 22 0)
  ])

def entry_477_3050 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 1), (.slot 1)])])])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "a" [])]), (.node "a" [])]), (.node "a" [])])]))])], [
    .cancelLeft 0 true 0 2 3 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 1), (.slot 1)])])]),
    .rotate 0 true 0 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 1), (.slot 1)])])]),
    .fo (.superpose 3 0 false 2 0 [1]),
    .fo (.superpose 3 0 false 3 0 [1, 1]),
    .fo (.superpose 3 0 false 4 0 [2, 1]),
    .fo (.superpose 5 0 false 3 0 [1, 1]),
    .fo (.delete 6 0),
    .fo (.superpose 7 0 true 3 0 [1, 2]),
    .fo (.superpose 8 0 false 0 0 [2, 2, 2]),
    .fo (.superpose 10 0 true 9 0 [1, 2, 1]),
    .fo (.superpose 3 0 false 11 0 [1, 2]),
    .fo (.superpose 12 0 false 1 0 [2]),
    .fo (.delete 13 0)
  ])

def entry_477_3150 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 1), (.slot 1)])])])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "m" [(.node "m" [(.node "b" []), (.node "b" [])]), (.node "b" [])]), (.node "a" [])]), (.node "b" [])])]))])], [
    .cancelLeft 0 true 0 2 3 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 1), (.slot 1)])])]),
    .rotate 0 true 0 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 1), (.slot 1)])])]),
    .fo (.superpose 3 0 false 2 0 [1]),
    .fo (.superpose 3 0 false 3 0 [1, 1]),
    .fo (.superpose 3 0 false 4 0 [2, 1]),
    .fo (.superpose 5 0 false 3 0 [1, 1]),
    .fo (.delete 6 0),
    .fo (.superpose 7 0 true 3 0 [1, 2]),
    .fo (.superpose 8 0 false 0 0 [2, 2, 2]),
    .fo (.superpose 10 0 true 9 0 [1, 2, 1]),
    .fo (.superpose 3 0 false 11 0 [1, 2]),
    .fo (.superpose 12 0 false 1 0 [2]),
    .fo (.delete 13 0)
  ])

def entry_481_1488 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 2), (.slot 2)])])])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "b" []), (.node "a" [])]), (.node "m" [(.node "b" []), (.node "m" [(.node "a" []), (.node "a" [])])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 2), (.slot 2)])])]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "b" [])), (2, (.node "a" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_481_1492 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 2), (.slot 2)])])])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "b" []), (.node "a" [])]), (.node "m" [(.node "b" []), (.node "m" [(.node "b" []), (.node "b" [])])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 2), (.slot 2)])])]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "b" [])), (2, (.node "b" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_481_1496 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("c", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 2), (.slot 2)])])])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "b" []), (.node "a" [])]), (.node "m" [(.node "b" []), (.node "m" [(.node "c" []), (.node "c" [])])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 2), (.slot 2)])])]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "b" [])), (2, (.node "c" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_481_2035 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 2), (.slot 2)])])])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "a" [])]), (.node "m" [(.node "a" []), (.node "a" [])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 2), (.slot 2)])])]),
    .fo (.superpose 0 0 true 0 0 [2, 2]),
    .fo (.superpose 3 0 false 1 0 [2, 1, 1]),
    .fo (.superpose 3 0 false 4 0 [2, 2]),
    .inst 5 [(6, (.slot 13))],
    .fo (.superpose 2 0 false 2 0 [1, 1]),
    .fo (.superpose 7 0 true 6 0 [2]),
    .fo (.superpose 7 0 false 8 0 [2]),
    .inst 9 [(8, (.node "a" [])), (55, (.slot 0))],
    .fo (.superpose 3 0 false 10 0 [2, 2]),
    .fo (.superpose 2 0 false 11 0 [2]),
    .fo (.delete 12 0)
  ])

def entry_481_2038 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 2), (.slot 2)])])])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "a" [])]), (.node "m" [(.node "b" []), (.node "b" [])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 2), (.slot 2)])])]),
    .fo (.superpose 0 0 true 0 0 [2, 2]),
    .fo (.superpose 3 0 false 1 0 [2, 2]),
    .inst 4 [(6, (.node "a" []))],
    .fo (.superpose 3 0 false 5 0 [2, 1, 1]),
    .fo (.superpose 3 0 false 6 0 [2, 2]),
    .inst 7 [(6, (.slot 13))],
    .fo (.superpose 2 0 false 2 0 [1, 2]),
    .fo (.superpose 9 0 false 8 0 [2, 1]),
    .fo (.superpose 3 0 false 10 0 [2, 2]),
    .inst 11 [(6, (.node "a" [])), (17, (.slot 0))],
    .fo (.superpose 9 0 false 12 0 [2]),
    .fo (.delete 13 0)
  ])

def entry_481_2041 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 2), (.slot 2)])])])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "b" [])]), (.node "m" [(.node "a" []), (.node "b" [])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 2), (.slot 2)])])]),
    .fo (.superpose 0 0 true 0 0 [2, 2]),
    .fo (.superpose 3 0 false 1 0 [2, 1, 1]),
    .fo (.superpose 2 0 false 0 0 [2, 2, 2]),
    .fo (.superpose 5 0 true 4 0 [2]),
    .fo (.delete 6 0)
  ])

def entry_481_2124 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 2), (.slot 2)])])])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "m" [(.node "b" []), (.node "b" [])]), (.node "a" [])]), (.node "m" [(.node "a" []), (.node "a" [])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 2), (.slot 2)])])]),
    .fo (.superpose 0 0 true 0 0 [2, 2]),
    .fo (.superpose 3 0 false 1 0 [2, 1, 1]),
    .fo (.superpose 3 0 false 4 0 [2, 2]),
    .fo (.superpose 2 0 false 5 0 [2]),
    .fo (.delete 6 0)
  ])

def entry_481_2128 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 2), (.slot 2)])])])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "m" [(.node "b" []), (.node "b" [])]), (.node "a" [])]), (.node "m" [(.node "b" []), (.node "b" [])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 2), (.slot 2)])])]),
    .fo (.superpose 0 0 true 0 0 [2, 2]),
    .fo (.superpose 3 0 false 1 0 [2, 1, 1]),
    .fo (.superpose 3 0 false 4 0 [2, 2]),
    .inst 5 [(6, (.slot 13))],
    .fo (.superpose 2 0 false 2 0 [1, 1]),
    .fo (.superpose 7 0 true 6 0 [2]),
    .fo (.superpose 7 0 false 8 0 [2]),
    .inst 9 [(8, (.node "a" [])), (55, (.slot 0))],
    .fo (.superpose 3 0 false 10 0 [2, 2]),
    .fo (.superpose 2 0 false 11 0 [2]),
    .fo (.delete 12 0)
  ])

def entry_481_2132 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("c", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 2), (.slot 2)])])])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "m" [(.node "b" []), (.node "b" [])]), (.node "a" [])]), (.node "m" [(.node "c" []), (.node "c" [])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 2), (.slot 2)])])]),
    .fo (.superpose 0 0 true 0 0 [2, 2]),
    .fo (.superpose 3 0 false 1 0 [2, 1, 1]),
    .fo (.superpose 3 0 false 4 0 [2, 2]),
    .inst 5 [(6, (.node "a" [])), (13, (.node "a" []))],
    .fo (.superpose 3 0 false 6 0 [2, 1, 1]),
    .fo (.superpose 3 0 false 7 0 [2, 2]),
    .inst 8 [(6, (.slot 13))],
    .fo (.superpose 2 0 false 2 0 [1, 2]),
    .fo (.superpose 10 0 false 9 0 [2, 1]),
    .fo (.superpose 3 0 false 11 0 [2, 2]),
    .inst 12 [(6, (.node "a" [])), (17, (.slot 0))],
    .fo (.superpose 10 0 false 13 0 [2]),
    .fo (.delete 14 0)
  ])

def entry_481_2135 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 2), (.slot 2)])])])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "m" [(.node "b" []), (.node "b" [])]), (.node "b" [])]), (.node "m" [(.node "a" []), (.node "b" [])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 2), (.slot 2)])])]),
    .fo (.superpose 0 0 true 0 0 [2, 2]),
    .fo (.superpose 3 0 false 1 0 [2, 1, 1]),
    .fo (.superpose 2 0 false 0 0 [2, 2, 2]),
    .fo (.superpose 5 0 true 4 0 [2]),
    .fo (.delete 6 0)
  ])

def entry_481_2146 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("c", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 2), (.slot 2)])])])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "m" [(.node "b" []), (.node "b" [])]), (.node "c" [])]), (.node "m" [(.node "a" []), (.node "c" [])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 2), (.slot 2)])])]),
    .fo (.superpose 0 0 true 0 0 [2, 2]),
    .fo (.superpose 3 0 false 1 0 [2, 1, 1]),
    .fo (.superpose 2 0 false 0 0 [2, 2, 2]),
    .fo (.superpose 5 0 true 4 0 [2]),
    .fo (.delete 6 0)
  ])

def entry_481_3050 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 2), (.slot 2)])])])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "a" [])]), (.node "a" [])]), (.node "a" [])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 2), (.slot 2)])])]),
    .fo (.superpose 0 0 true 0 0 [2, 2]),
    .fo (.superpose 3 0 false 1 0 [2, 1, 1, 1]),
    .fo (.superpose 2 0 false 2 0 [1, 2]),
    .fo (.superpose 5 0 false 4 0 [2]),
    .fo (.delete 6 0)
  ])

def entry_481_3056 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 2), (.slot 2)])])])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "b" [])]), (.node "a" [])]), (.node "b" [])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 2), (.slot 2)])])]),
    .fo (.superpose 0 0 true 0 0 [2, 2]),
    .fo (.superpose 3 0 false 1 0 [2, 1, 1, 1]),
    .fo (.superpose 2 0 false 2 0 [1, 2]),
    .fo (.superpose 5 0 false 4 0 [2]),
    .fo (.delete 6 0)
  ])

def entry_481_3139 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 2), (.slot 2)])])])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "m" [(.node "m" [(.node "b" []), (.node "b" [])]), (.node "a" [])]), (.node "a" [])]), (.node "a" [])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 2), (.slot 2)])])]),
    .fo (.superpose 0 0 true 0 0 [2, 2]),
    .fo (.superpose 3 0 false 1 0 [2, 1, 1, 1]),
    .fo (.superpose 2 0 false 2 0 [1, 2]),
    .fo (.superpose 5 0 false 4 0 [2]),
    .fo (.delete 6 0)
  ])

def entry_481_3150 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 2), (.slot 2)])])])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "m" [(.node "m" [(.node "b" []), (.node "b" [])]), (.node "b" [])]), (.node "a" [])]), (.node "b" [])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 2), (.slot 2)])])]),
    .fo (.superpose 0 0 true 0 0 [2, 2]),
    .fo (.superpose 3 0 false 1 0 [2, 1, 1, 1]),
    .fo (.superpose 2 0 false 2 0 [1, 2]),
    .fo (.superpose 5 0 false 4 0 [2]),
    .fo (.delete 6 0)
  ])

def entry_481_3161 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("c", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 2), (.slot 2)])])])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "m" [(.node "m" [(.node "b" []), (.node "b" [])]), (.node "c" [])]), (.node "a" [])]), (.node "c" [])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 2), (.slot 2)])])]),
    .fo (.superpose 0 0 true 0 0 [2, 2]),
    .fo (.superpose 3 0 false 1 0 [2, 1, 1, 1]),
    .fo (.superpose 2 0 false 2 0 [1, 2]),
    .fo (.superpose 5 0 false 4 0 [2]),
    .fo (.delete 6 0)
  ])

def entry_504_1629 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 1), (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.slot 1)])])])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "a" [])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.slot 1), (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.slot 1)])])]),
    .fo (.superpose 2 0 false 0 0 [2, 2, 2]),
    .fo (.superpose 3 0 true 1 0 [2]),
    .fo (.delete 4 0)
  ])

def entry_504_1832 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 1), (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.slot 1)])])])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "a" [])])]), (.node "m" [(.node "a" []), (.node "a" [])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 1), (.node "m" [(.slot 1), (.slot 0)])]) (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.slot 1)])]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "a" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_504_1925 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 1), (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.slot 1)])])])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "b" []), (.node "m" [(.node "b" []), (.node "a" [])])]), (.node "m" [(.node "b" []), (.node "b" [])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 1), (.node "m" [(.slot 1), (.slot 0)])]) (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.slot 1)])]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "b" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_504_817 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 1), (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.slot 1)])])])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "a" []), (.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "m" [(.node "a" []), (.node "a" [])])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.slot 1), (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.slot 1)])])]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "a" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_504_910 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 1), (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.slot 1)])])])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "b" []), (.node "m" [(.node "m" [(.node "b" []), (.node "a" [])]), (.node "m" [(.node "b" []), (.node "b" [])])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.slot 1), (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.slot 1)])])]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "b" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_680_1629 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 0), (.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 1)])])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "a" [])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 1)])]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "a" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_680_1695 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 0), (.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 1)])])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "b" []), (.node "a" [])]), (.node "m" [(.node "m" [(.node "b" []), (.node "b" [])]), (.node "b" [])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 1)])]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "b" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_680_1832 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 0), (.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 1)])])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "a" [])])]), (.node "m" [(.node "a" []), (.node "a" [])])])]))])], [
    .cancelLeft 0 true 0 2 3 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 1)])]),
    .rotate 0 true 0 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 1)])]),
    .fo (.superpose 3 0 false 2 0 [1]),
    .fo (.superpose 3 0 false 4 0 [2, 1]),
    .fo (.delete 5 0),
    .fo (.superpose 6 0 false 0 0 [2, 2, 2]),
    .fo (.superpose 7 0 true 1 0 [2]),
    .fo (.delete 8 0)
  ])

def entry_680_1932 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 0), (.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 1)])])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "b" []), (.node "m" [(.node "b" []), (.node "b" [])])]), (.node "m" [(.node "a" []), (.node "b" [])])])]))])], [
    .cancelLeft 0 true 0 2 3 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 1)])]),
    .rotate 0 true 0 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 1)])]),
    .fo (.superpose 3 0 false 2 0 [1]),
    .fo (.superpose 3 0 false 4 0 [2, 1]),
    .fo (.delete 5 0),
    .fo (.superpose 6 0 false 0 0 [2, 2, 2]),
    .fo (.superpose 7 0 true 1 0 [2]),
    .fo (.delete 8 0)
  ])

def entry_680_2847 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 0), (.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 1)])])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "a" [])])]), (.node "a" [])]), (.node "a" [])])]))])], [
    .cancelLeft 0 true 0 2 3 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 1)])]),
    .rotate 0 true 0 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 1)])]),
    .fo (.superpose 3 0 false 2 0 [1]),
    .fo (.superpose 3 0 false 4 0 [2, 1]),
    .fo (.delete 5 0),
    .fo (.superpose 6 0 false 3 0 [1, 2]),
    .fo (.superpose 7 0 false 1 0 [2]),
    .fo (.delete 8 0)
  ])

def entry_680_2947 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 0), (.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 1)])])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "m" [(.node "b" []), (.node "m" [(.node "b" []), (.node "b" [])])]), (.node "a" [])]), (.node "b" [])])]))])], [
    .cancelLeft 0 true 0 2 3 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 1)])]),
    .rotate 0 true 0 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 1)])]),
    .fo (.superpose 3 0 false 2 0 [1]),
    .fo (.superpose 3 0 false 4 0 [2, 1]),
    .fo (.delete 5 0),
    .fo (.superpose 6 0 false 3 0 [1, 2]),
    .fo (.superpose 7 0 false 1 0 [2]),
    .fo (.delete 8 0)
  ])

def entry_707_2940 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 1), (.node "m" [(.node "m" [(.slot 0), (.slot 1)]), (.slot 1)])])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "m" [(.node "b" []), (.node "m" [(.node "b" []), (.node "a" [])])]), (.node "b" [])]), (.node "b" [])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 1), (.node "m" [(.slot 1), (.slot 0)])]) (.node "m" [(.node "m" [(.slot 0), (.slot 1)]), (.slot 1)]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "b" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_713_1426 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.slot 1), (.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.slot 0)])])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "a" [])])])])]))])], [
    .cancelLeft 0 true 0 2 3 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.slot 1), (.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.slot 0)])]),
    .rotate 0 true 0 (.node "m" [(.slot 1), (.node "m" [(.slot 1), (.slot 0)])]) (.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.slot 0)]),
    .rotate 0 true 0 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.slot 1), (.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.slot 0)])]),
    .fo (.superpose 0 0 true 0 0 [2, 2, 2, 1]),
    .fo (.superpose 0 0 true 5 0 [2, 2, 2]),
    .fo (.superpose 6 0 false 3 0 [1, 1, 2, 2]),
    .fo (.superpose 6 0 false 7 0 [1, 2, 2]),
    .fo (.superpose 3 0 false 8 0 [1]),
    .fo (.superpose 9 0 true 2 0 [1]),
    .fo (.superpose 9 0 true 0 0 [2, 2, 2, 1]),
    .fo (.superpose 9 0 true 11 0 [2, 2, 2]),
    .fo (.superpose 4 0 false 10 0 [2]),
    .fo (.delete 13 0),
    .fo (.superpose 12 0 true 14 0 [2, 1]),
    .fo (.superpose 15 0 false 0 0 [2, 2, 2, 1]),
    .fo (.superpose 15 0 true 16 0 [2, 2, 2, 1]),
    .fo (.superpose 15 0 true 17 0 [2, 2, 2, 1]),
    .fo (.superpose 15 0 true 18 0 [2, 2, 2]),
    .fo (.superpose 19 0 false 12 0 [2, 2]),
    .fo (.superpose 20 0 true 1 0 [2]),
    .fo (.delete 21 0)
  ])

def entry_883_2101 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.node "m" [(.slot 0), (.slot 1)]), (.node "m" [(.slot 1), (.slot 1)])])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "m" [(.node "b" []), (.node "a" [])]), (.node "b" [])]), (.node "m" [(.node "b" []), (.node "b" [])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.node "m" [(.slot 0), (.slot 1)]), (.node "m" [(.slot 1), (.slot 1)])]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "b" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_883_2238 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.node "m" [(.slot 0), (.slot 1)]), (.node "m" [(.slot 1), (.slot 1)])])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "a" [])])])]), (.node "a" [])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 1), (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.slot 1)])])]) (.node "m" [(.slot 0), (.slot 1)]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "a" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_906_3862 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.node "m" [(.slot 0), (.slot 0)])])])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "m" [(.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "a" [])])]), (.node "a" [])])]))])], [
    .inst 0 [(1, (.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "a" [])])]))],
    .rotate 0 true 0 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.node "m" [(.slot 0), (.slot 0)])]),
    .inst 3 [(0, (.node "a" [])), (1, (.node "a" []))],
    .inst 0 [(0, (.node "a" [])), (1, (.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "a" [])])]))],
    .fo (.superpose 5 0 false 4 0 [2]),
    .cancelLeft 2 true 0 1 2 (.node "m" [(.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "a" [])])]), (.slot 0)]) (.node "m" [(.node "m" [(.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "a" [])])]), (.slot 0)]), (.node "m" [(.slot 0), (.slot 0)])]),
    .inst 7 [(1, (.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "m" [(.node "a" []), (.node "a" [])])])), (2, (.node "m" [(.node "m" [(.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "a" [])])]), (.node "a" [])]), (.node "m" [(.node "a" []), (.node "a" [])])]))],
    .fo (.superpose 6 0 false 8 0 [1]),
    .fo (.delete 9 0),
    .binarySwapFiber 0 true 0 1 2 3 4 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.node "m" [(.slot 0), (.slot 0)])]) (.node "m" [(.slot 2), (.node "m" [(.slot 0), (.slot 0)])]),
    .inst 11 [(0, (.node "a" [])), (3, (.node "a" [])), (4, (.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "a" [])])]))],
    .fo (.superpose 10 0 false 12 0 [1]),
    .fo (.delete 13 0),
    .fo (.superpose 14 0 false 1 0 [1]),
    .fo (.delete 15 0)
  ])

def batch3 : List (Alphabet × Inputs × List FiniteStep) := [
  entry_3150_2135, entry_3150_411, entry_3150_477, entry_3161_1426, entry_3161_1429, entry_3161_1488, entry_3161_1492, entry_3161_1496, entry_3161_1515, entry_3161_1519, entry_3161_1523, entry_3161_2041, entry_3161_2135, entry_3161_2146, entry_3161_411, entry_3161_414, entry_3161_473, entry_3161_477, entry_3161_481, entry_3588_3862, entry_3588_3878, entry_3588_3917, entry_3588_3955, entry_3588_3994, entry_3994_3456, entry_3994_3472, entry_3994_3511, entry_3994_3549, entry_3994_3588, entry_467_2847, entry_477_1426, entry_477_1492, entry_477_1519, entry_477_2035, entry_477_2128, entry_477_2135, entry_477_3050, entry_477_3150, entry_481_1488, entry_481_1492, entry_481_1496, entry_481_2035, entry_481_2038, entry_481_2041, entry_481_2124, entry_481_2128, entry_481_2132, entry_481_2135, entry_481_2146, entry_481_3050, entry_481_3056, entry_481_3139, entry_481_3150, entry_481_3161, entry_504_1629, entry_504_1832, entry_504_1925, entry_504_817, entry_504_910, entry_680_1629, entry_680_1695, entry_680_1832, entry_680_1932, entry_680_2847, entry_680_2947, entry_707_2940, entry_713_1426, entry_883_2101, entry_883_2238, entry_906_3862
]

theorem batch3_length : batch3.length = 70 := rfl

theorem batch3_all_refuted : batch3.all (fun e => refutesFinite e.1 e.2.1 e.2.2) = true := by decide

theorem batch3_no_finite_models :
    ∀ e ∈ batch3, ∃ problem, decode e.1 e.2.1 = some problem ∧
      ∀ (D : Type) [Finite D] [Nonempty D] (s : (Mettapedia.Logic.LP.FirstOrderBridge.language (sig e.1)).Structure D),
        ¬ @Mettapedia.Logic.LP.ClauseModels.Models (sig e.1) problem D s := by
  intro e he
  exact refutesFinite_sound e.1 e.2.1 e.2.2 (List.all_eq_true.mp batch3_all_refuted e he)

end Mettapedia.Logic.SaturatedModels.STAMP210KernelBatch3
