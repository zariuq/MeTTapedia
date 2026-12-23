module

public import Mettapedia.Logic.SaturatedModels.FiniteObstructionKernel

/-! # Lean 4 Kernel Replay of STAMP Finite-Impossibility Batch 2 (70 problems) -/

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 200000

namespace Mettapedia.Logic.SaturatedModels.STAMP210KernelBatch2

open Mettapedia.Languages.MeTTa.Relay.ClauseArticle
open Mettapedia.Logic.SaturatedModels.FiniteObstructionKernel

def entry_2037_3253 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.slot 0)]), (.node "m" [(.slot 1), (.slot 0)])])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "a" [])])])])]))])], [
    .inst 0 [(1, (.node "m" [(.slot 0), (.slot 0)]))],
    .rotate 2 true 0 (.node "m" [(.slot 0), (.slot 0)]) (.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.slot 0)]),
    .fo (.superpose 3 0 false 0 0 [2, 1]),
    .fo (.superpose 4 0 true 1 0 [2]),
    .fo (.delete 5 0)
  ])

def entry_2037_3258 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.slot 0)]), (.node "m" [(.slot 1), (.slot 0)])])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "m" [(.node "a" []), (.node "m" [(.node "b" []), (.node "m" [(.node "a" []), (.node "a" [])])])])]))])], [
    .inst 0 [(1, (.node "m" [(.slot 0), (.slot 0)]))],
    .rotate 2 true 0 (.node "m" [(.slot 0), (.slot 0)]) (.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.slot 0)]),
    .fo (.superpose 3 0 false 0 0 [2, 1]),
    .fo (.superpose 4 0 true 1 0 [2]),
    .fo (.delete 5 0)
  ])

def entry_2038_4270 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.slot 0)]), (.node "m" [(.slot 1), (.slot 1)])])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "a" [])])]), (.node "m" [(.node "a" []), (.node "m" [(.node "b" []), (.node "b" [])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.slot 1)])]) (.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.slot 0)]),
    .uniqueRightInv 2 false 0 (.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.slot 1)])]) [(1, 2)],
    .fo (.superpose 3 0 false 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_2038_4341 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("c", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.slot 0)]), (.node "m" [(.slot 1), (.slot 1)])])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "a" []), (.node "m" [(.node "b" []), (.node "b" [])])]), (.node "m" [(.node "a" []), (.node "m" [(.node "c" []), (.node "c" [])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.slot 1)])]) (.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.slot 0)]),
    .uniqueRightInv 2 false 0 (.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.slot 1)])]) [(1, 2)],
    .fo (.superpose 3 0 false 1 0 [1]),
    .fo (.superpose 3 0 false 4 0 [2]),
    .fo (.delete 5 0)
  ])

def entry_2040_2050 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.slot 1)]), (.node "m" [(.slot 0), (.slot 0)])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "m" [(.node "a" []), (.node "b" [])]), (.node "a" [])]), (.node "m" [(.node "a" []), (.node "a" [])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.node "m" [(.slot 0), (.slot 1)]), (.slot 0)]) (.node "m" [(.slot 0), (.slot 0)]),
    .uniqueRightInv 2 false 0 (.node "m" [(.slot 0), (.slot 0)]) (.node "m" [(.node "m" [(.slot 0), (.slot 1)]), (.slot 0)]) [(1, 2)],
    .fo (.superpose 3 0 false 1 0 [2, 1]),
    .fo (.superpose 0 0 true 4 0 [2]),
    .fo (.delete 5 0)
  ])

def entry_2040_4584 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.slot 1)]), (.node "m" [(.slot 0), (.slot 0)])])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "a" [])]), (.node "m" [(.node "m" [(.node "a" []), (.node "b" [])]), (.node "a" [])])]))])], [
    .rotate 0 true 0 (.node "m" [(.node "m" [(.slot 0), (.slot 1)]), (.slot 0)]) (.node "m" [(.slot 0), (.slot 0)]),
    .uniqueRightInv 2 false 0 (.node "m" [(.slot 0), (.slot 0)]) (.node "m" [(.node "m" [(.slot 0), (.slot 1)]), (.slot 0)]) [(1, 2)],
    .fo (.superpose 3 0 false 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_2040_4631 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("c", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.slot 1)]), (.node "m" [(.slot 0), (.slot 0)])])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "m" [(.node "a" []), (.node "b" [])]), (.node "a" [])]), (.node "m" [(.node "m" [(.node "a" []), (.node "c" [])]), (.node "a" [])])]))])], [
    .rotate 0 true 0 (.node "m" [(.node "m" [(.slot 0), (.slot 1)]), (.slot 0)]) (.node "m" [(.slot 0), (.slot 0)]),
    .uniqueRightInv 2 false 0 (.node "m" [(.slot 0), (.slot 0)]) (.node "m" [(.node "m" [(.slot 0), (.slot 1)]), (.slot 0)]) [(1, 2)],
    .fo (.superpose 3 0 false 1 0 [1]),
    .fo (.superpose 3 0 false 4 0 [2]),
    .fo (.delete 5 0)
  ])

def entry_2093_1020 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.slot 0)]), (.node "m" [(.slot 2), (.slot 0)])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "a" []), (.node "m" [(.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "a" [])])]), (.node "a" [])])])]))])], [
    .inst 0 [(2, (.node "m" [(.slot 1), (.slot 0)]))],
    .rotate 2 true 0 (.node "m" [(.slot 0), (.slot 0)]) (.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.slot 0)]),
    .fo (.superpose 3 0 false 3 0 [1, 1]),
    .fo (.superpose 4 0 false 1 0 [2, 2, 1]),
    .fo (.superpose 4 0 false 5 0 [2]),
    .fo (.delete 6 0)
  ])

def entry_2093_1832 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.slot 0)]), (.node "m" [(.slot 2), (.slot 0)])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "a" [])])]), (.node "m" [(.node "a" []), (.node "a" [])])])]))])], [
    .inst 0 [(2, (.node "m" [(.slot 1), (.slot 0)]))],
    .rotate 2 true 0 (.node "m" [(.slot 0), (.slot 0)]) (.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.slot 0)]),
    .inst 3 [(0, (.node "a" [])), (1, (.node "a" []))],
    .fo (.superpose 4 0 true 1 0 [1]),
    .fo (.delete 5 0)
  ])

def entry_2093_1884 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.slot 0)]), (.node "m" [(.slot 2), (.slot 0)])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "b" []), (.node "m" [(.node "a" []), (.node "a" [])])]), (.node "m" [(.node "a" []), (.node "a" [])])])]))])], [
    .inst 0 [(2, (.node "m" [(.slot 1), (.slot 0)]))],
    .rotate 2 true 0 (.node "m" [(.slot 0), (.slot 0)]) (.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.slot 0)]),
    .inst 3 [(0, (.node "a" [])), (1, (.node "b" []))],
    .fo (.superpose 4 0 true 1 0 [1]),
    .fo (.delete 5 0)
  ])

def entry_2093_3253 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.slot 0)]), (.node "m" [(.slot 2), (.slot 0)])])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "a" [])])])])]))])], [
    .inst 0 [(2, (.node "m" [(.slot 1), (.slot 0)]))],
    .rotate 2 true 0 (.node "m" [(.slot 0), (.slot 0)]) (.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.slot 0)]),
    .fo (.superpose 3 0 false 3 0 [1, 1]),
    .fo (.superpose 4 0 false 1 0 [2, 2]),
    .fo (.delete 5 0)
  ])

def entry_2093_3258 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.slot 0)]), (.node "m" [(.slot 2), (.slot 0)])])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "m" [(.node "a" []), (.node "m" [(.node "b" []), (.node "m" [(.node "a" []), (.node "a" [])])])])]))])], [
    .inst 0 [(2, (.node "m" [(.slot 1), (.slot 0)]))],
    .rotate 2 true 0 (.node "m" [(.slot 0), (.slot 0)]) (.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.slot 0)]),
    .fo (.superpose 3 0 false 0 0 [2, 1]),
    .fo (.superpose 4 0 true 1 0 [2]),
    .fo (.delete 5 0)
  ])

def entry_2093_3319 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.slot 0)]), (.node "m" [(.slot 2), (.slot 0)])])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "a" []), (.node "b" [])]), (.node "m" [(.node "a" []), (.node "m" [(.node "b" []), (.node "m" [(.node "b" []), (.node "b" [])])])])]))])], [
    .inst 0 [(2, (.node "m" [(.slot 1), (.slot 0)]))],
    .rotate 2 true 0 (.node "m" [(.slot 0), (.slot 0)]) (.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.slot 0)]),
    .fo (.superpose 3 0 false 3 0 [1, 1]),
    .fo (.superpose 4 0 false 1 0 [2, 2]),
    .fo (.delete 5 0)
  ])

def entry_2093_3915 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.slot 0)]), (.node "m" [(.slot 2), (.slot 0)])])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "a" []), (.node "b" [])]), (.node "m" [(.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "a" [])])]), (.node "b" [])])]))])], [
    .inst 0 [(2, (.node "m" [(.slot 1), (.slot 0)]))],
    .rotate 2 true 0 (.node "m" [(.slot 0), (.slot 0)]) (.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.slot 0)]),
    .fo (.superpose 3 0 false 3 0 [1, 1]),
    .fo (.superpose 4 0 false 1 0 [2, 1]),
    .fo (.delete 5 0)
  ])

def entry_2093_411 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.slot 0)]), (.node "m" [(.slot 2), (.slot 0)])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "a" [])])])])])]))])], [
    .inst 0 [(2, (.node "m" [(.slot 1), (.slot 0)]))],
    .rotate 2 true 0 (.node "m" [(.slot 0), (.slot 0)]) (.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.slot 0)]),
    .fo (.superpose 3 0 false 3 0 [1, 1]),
    .fo (.superpose 4 0 false 1 0 [2, 2, 2]),
    .fo (.superpose 4 0 false 5 0 [2]),
    .fo (.delete 6 0)
  ])

def entry_2093_416 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.slot 0)]), (.node "m" [(.slot 2), (.slot 0)])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "m" [(.node "b" []), (.node "m" [(.node "a" []), (.node "a" [])])])])])]))])], [
    .inst 0 [(2, (.node "m" [(.slot 1), (.slot 0)]))],
    .rotate 2 true 0 (.node "m" [(.slot 0), (.slot 0)]) (.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.slot 0)]),
    .fo (.superpose 3 0 false 0 0 [2, 1]),
    .fo (.superpose 3 0 false 3 0 [1, 1]),
    .fo (.superpose 4 0 true 1 0 [2, 2]),
    .fo (.superpose 5 0 false 6 0 [2]),
    .fo (.delete 7 0)
  ])

def entry_2093_4587 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.slot 0)]), (.node "m" [(.slot 2), (.slot 0)])])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "a" [])]), (.node "m" [(.node "m" [(.node "b" []), (.node "a" [])]), (.node "a" [])])]))])], [
    .inst 0 [(2, (.node "m" [(.slot 1), (.slot 0)]))],
    .uniqueRightInv 2 true 0 (.node "m" [(.slot 0), (.slot 0)]) (.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.slot 0)]) [(1, 2)],
    .fo (.superpose 3 0 false 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_2093_4666 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("c", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.slot 0)]), (.node "m" [(.slot 2), (.slot 0)])])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "m" [(.node "a" []), (.node "b" [])]), (.node "b" [])]), (.node "m" [(.node "m" [(.node "c" []), (.node "b" [])]), (.node "b" [])])]))])], [
    .inst 0 [(2, (.node "m" [(.slot 1), (.slot 0)]))],
    .uniqueRightInv 2 true 0 (.node "m" [(.slot 0), (.slot 0)]) (.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.slot 0)]) [(1, 2)],
    .fo (.resolve 3 0 1 0)
  ])

def entry_2093_8 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.slot 0)]), (.node "m" [(.slot 2), (.slot 0)])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "a" [])])])]))])], [
    .inst 0 [(2, (.node "m" [(.slot 1), (.slot 0)]))],
    .rotate 2 true 0 (.node "m" [(.slot 0), (.slot 0)]) (.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.slot 0)]),
    .fo (.superpose 3 0 false 3 0 [1, 1]),
    .fo (.superpose 4 0 false 1 0 [2]),
    .fo (.delete 5 0)
  ])

def entry_2128_1426 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 0)]), (.node "m" [(.slot 1), (.slot 1)])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "a" [])])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.slot 1)])]) (.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 0)]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "a" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_2128_1519 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 0)]), (.node "m" [(.slot 1), (.slot 1)])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "b" []), (.node "b" [])]), (.node "m" [(.node "a" []), (.node "m" [(.node "b" []), (.node "b" [])])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.slot 1)])]) (.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 0)]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "b" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_2132_1426 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 0)]), (.node "m" [(.slot 2), (.slot 2)])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "a" [])])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 0), (.node "m" [(.slot 2), (.slot 2)])]) (.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 0)]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "a" [])), (2, (.node "a" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_2132_1429 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 0)]), (.node "m" [(.slot 2), (.slot 2)])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "m" [(.node "a" []), (.node "m" [(.node "b" []), (.node "b" [])])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 0), (.node "m" [(.slot 2), (.slot 2)])]) (.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 0)]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "a" [])), (2, (.node "b" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_2132_1515 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 0)]), (.node "m" [(.slot 2), (.slot 2)])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "b" []), (.node "b" [])]), (.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "a" [])])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 0), (.node "m" [(.slot 2), (.slot 2)])]) (.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 0)]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "b" [])), (2, (.node "a" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_2132_1519 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 0)]), (.node "m" [(.slot 2), (.slot 2)])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "b" []), (.node "b" [])]), (.node "m" [(.node "a" []), (.node "m" [(.node "b" []), (.node "b" [])])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 0), (.node "m" [(.slot 2), (.slot 2)])]) (.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 0)]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "b" [])), (2, (.node "b" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_2132_1523 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("c", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 0)]), (.node "m" [(.slot 2), (.slot 2)])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "b" []), (.node "b" [])]), (.node "m" [(.node "a" []), (.node "m" [(.node "c" []), (.node "c" [])])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 0), (.node "m" [(.slot 2), (.slot 2)])]) (.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 0)]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "b" [])), (2, (.node "c" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_219_4588 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.slot 0), (.slot 0)])]), (.slot 1)])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "a" [])]), (.node "m" [(.node "m" [(.node "b" []), (.node "a" [])]), (.node "b" [])])]))])], [
    .rotate 0 true 0 (.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.slot 1)]) (.node "m" [(.slot 0), (.slot 0)]),
    .uniqueRightInv 2 false 0 (.node "m" [(.slot 0), (.slot 0)]) (.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.slot 1)]) [(1, 2)],
    .fo (.superpose 3 0 false 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_219_4647 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("c", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.slot 0), (.slot 0)])]), (.slot 1)])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "m" [(.node "a" []), (.node "b" [])]), (.node "a" [])]), (.node "m" [(.node "m" [(.node "c" []), (.node "b" [])]), (.node "c" [])])]))])], [
    .rotate 0 true 0 (.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.slot 1)]) (.node "m" [(.slot 0), (.slot 0)]),
    .uniqueRightInv 2 false 0 (.node "m" [(.slot 0), (.slot 0)]) (.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.slot 1)]) [(1, 2)],
    .fo (.resolve 3 0 1 0)
  ])

def entry_219_880 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.slot 0), (.slot 0)])]), (.slot 1)])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "b" []), (.node "m" [(.node "m" [(.node "a" []), (.node "b" [])]), (.node "m" [(.node "a" []), (.node "b" [])])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 0), (.slot 1)]) (.node "m" [(.slot 1), (.node "m" [(.slot 0), (.slot 0)])]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "b" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_2291_4588 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 0)])])]), (.slot 1)])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "a" [])]), (.node "m" [(.node "m" [(.node "b" []), (.node "a" [])]), (.node "b" [])])]))])], [
    .rotate 0 true 0 (.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.slot 1)]) (.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 0)])]),
    .uniqueRightInv 2 false 0 (.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 0)])]) (.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.slot 1)]) [(1, 2)],
    .fo (.superpose 3 0 false 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_2291_4647 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("c", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 0)])])]), (.slot 1)])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "m" [(.node "a" []), (.node "b" [])]), (.node "a" [])]), (.node "m" [(.node "m" [(.node "c" []), (.node "b" [])]), (.node "c" [])])]))])], [
    .rotate 0 true 0 (.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.slot 1)]) (.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 0)])]),
    .uniqueRightInv 2 false 0 (.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 0)])]) (.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.slot 1)]) [(1, 2)],
    .fo (.resolve 3 0 1 0)
  ])

def entry_229_125 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.slot 1), (.slot 0)])]), (.slot 1)])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "b" []), (.node "m" [(.node "m" [(.node "b" []), (.node "a" [])]), (.node "b" [])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.slot 1)]) (.node "m" [(.slot 1), (.slot 0)]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "b" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_2338_4435 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.slot 1), (.node "m" [(.slot 1), (.slot 0)])])]), (.slot 1)])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "a" []), (.node "m" [(.node "b" []), (.node "a" [])])]), (.node "m" [(.node "m" [(.node "a" []), (.node "b" [])]), (.node "a" [])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 0), (.slot 1)]) (.node "m" [(.slot 1), (.node "m" [(.slot 1), (.node "m" [(.slot 1), (.slot 0)])])]),
    .fo (.superpose 2 0 false 0 0 [2, 1, 2]),
    .fo (.superpose 3 0 false 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_2497_1629 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.slot 1)])]), (.slot 1)])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "a" [])])])]))])], [
    .cancelLeft 0 true 0 2 3 (.node "m" [(.slot 0), (.slot 1)]) (.node "m" [(.slot 1), (.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.slot 1)])]),
    .rotate 0 true 0 (.node "m" [(.slot 0), (.slot 1)]) (.node "m" [(.slot 1), (.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.slot 1)])]),
    .fo (.superpose 3 0 false 2 0 [1]),
    .fo (.superpose 3 0 false 0 0 [2, 1, 2]),
    .fo (.superpose 5 0 true 4 0 [2]),
    .fo (.delete 6 0),
    .fo (.superpose 7 0 false 3 0 [1, 2, 1, 2]),
    .fo (.superpose 7 0 false 8 0 [1, 2, 1, 1]),
    .fo (.superpose 3 0 false 9 0 [1]),
    .fo (.superpose 10 0 false 3 0 [1, 2]),
    .fo (.superpose 11 0 false 1 0 [2, 2]),
    .fo (.superpose 11 0 false 12 0 [2]),
    .fo (.delete 13 0)
  ])

def entry_2497_23 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.slot 1)])]), (.slot 1)])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "a" [])])]))])], [
    .cancelLeft 0 true 0 2 3 (.node "m" [(.slot 0), (.slot 1)]) (.node "m" [(.slot 1), (.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.slot 1)])]),
    .rotate 0 true 0 (.node "m" [(.slot 0), (.slot 1)]) (.node "m" [(.slot 1), (.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.slot 1)])]),
    .fo (.superpose 3 0 false 2 0 [1]),
    .fo (.superpose 3 0 false 0 0 [2, 1, 2]),
    .fo (.superpose 5 0 true 4 0 [2]),
    .fo (.delete 6 0),
    .fo (.superpose 7 0 false 3 0 [1, 2, 1, 2]),
    .fo (.superpose 7 0 false 8 0 [1, 2, 1, 1]),
    .fo (.superpose 3 0 false 9 0 [1]),
    .fo (.superpose 10 0 false 3 0 [1, 2]),
    .fo (.superpose 11 0 false 1 0 [2]),
    .fo (.delete 12 0)
  ])

def entry_2497_3050 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.slot 1)])]), (.slot 1)])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "a" [])]), (.node "a" [])]), (.node "a" [])])]))])], [
    .cancelLeft 0 true 0 2 3 (.node "m" [(.slot 0), (.slot 1)]) (.node "m" [(.slot 1), (.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.slot 1)])]),
    .rotate 0 true 0 (.node "m" [(.slot 0), (.slot 1)]) (.node "m" [(.slot 1), (.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.slot 1)])]),
    .fo (.superpose 3 0 false 2 0 [1]),
    .fo (.superpose 3 0 false 0 0 [2, 1, 2]),
    .fo (.superpose 5 0 true 4 0 [2]),
    .fo (.delete 6 0),
    .fo (.superpose 7 0 false 3 0 [1, 2, 1, 2]),
    .fo (.superpose 7 0 false 8 0 [1, 2, 1, 1]),
    .fo (.superpose 3 0 false 9 0 [1]),
    .fo (.superpose 10 0 false 3 0 [1, 2]),
    .fo (.superpose 11 0 false 1 0 [2, 1, 1]),
    .fo (.superpose 11 0 false 12 0 [2]),
    .fo (.delete 13 0)
  ])

def entry_2497_3456 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.slot 1)])]), (.slot 1)])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "m" [(.node "a" []), (.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "a" [])])])]))])], [
    .cancelLeft 0 true 0 2 3 (.node "m" [(.slot 0), (.slot 1)]) (.node "m" [(.slot 1), (.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.slot 1)])]),
    .rotate 0 true 0 (.node "m" [(.slot 0), (.slot 1)]) (.node "m" [(.slot 1), (.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.slot 1)])]),
    .fo (.superpose 3 0 false 2 0 [1]),
    .fo (.superpose 3 0 false 0 0 [2, 1, 2]),
    .fo (.superpose 5 0 true 4 0 [2]),
    .fo (.delete 6 0),
    .fo (.superpose 7 0 false 3 0 [1, 2, 1, 2]),
    .fo (.superpose 7 0 false 8 0 [1, 2, 1, 1]),
    .fo (.superpose 3 0 false 9 0 [1]),
    .fo (.superpose 10 0 false 3 0 [1, 2]),
    .fo (.superpose 11 0 false 1 0 [2, 2]),
    .fo (.delete 12 0)
  ])

def entry_2497_3522 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.slot 1)])]), (.slot 1)])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "a" []), (.node "b" [])]), (.node "m" [(.node "a" []), (.node "m" [(.node "m" [(.node "b" []), (.node "b" [])]), (.node "b" [])])])]))])], [
    .cancelLeft 0 true 0 2 3 (.node "m" [(.slot 0), (.slot 1)]) (.node "m" [(.slot 1), (.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.slot 1)])]),
    .rotate 0 true 0 (.node "m" [(.slot 0), (.slot 1)]) (.node "m" [(.slot 1), (.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.slot 1)])]),
    .fo (.superpose 3 0 false 2 0 [1]),
    .fo (.superpose 3 0 false 0 0 [2, 1, 2]),
    .fo (.superpose 5 0 true 4 0 [2]),
    .fo (.delete 6 0),
    .fo (.superpose 7 0 false 3 0 [1, 2, 1, 2]),
    .fo (.superpose 7 0 false 8 0 [1, 2, 1, 1]),
    .fo (.superpose 3 0 false 9 0 [1]),
    .fo (.superpose 10 0 false 3 0 [1, 2]),
    .fo (.superpose 11 0 false 1 0 [2, 2]),
    .fo (.delete 12 0)
  ])

def entry_2497_4065 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.slot 1)])]), (.slot 1)])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "m" [(.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "a" [])]), (.node "a" [])])]))])], [
    .cancelLeft 0 true 0 2 3 (.node "m" [(.slot 0), (.slot 1)]) (.node "m" [(.slot 1), (.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.slot 1)])]),
    .rotate 0 true 0 (.node "m" [(.slot 0), (.slot 1)]) (.node "m" [(.slot 1), (.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.slot 1)])]),
    .fo (.superpose 3 0 false 2 0 [1]),
    .fo (.superpose 3 0 false 0 0 [2, 1, 2]),
    .fo (.superpose 5 0 true 4 0 [2]),
    .fo (.delete 6 0),
    .fo (.superpose 7 0 false 3 0 [1, 2, 1, 2]),
    .fo (.superpose 7 0 false 8 0 [1, 2, 1, 1]),
    .fo (.superpose 3 0 false 9 0 [1]),
    .fo (.superpose 10 0 false 3 0 [1, 2]),
    .fo (.superpose 11 0 false 1 0 [2, 1]),
    .fo (.delete 12 0)
  ])

def entry_2497_4118 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.slot 1)])]), (.slot 1)])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "a" []), (.node "b" [])]), (.node "m" [(.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "a" [])]), (.node "b" [])])]))])], [
    .cancelLeft 0 true 0 2 3 (.node "m" [(.slot 0), (.slot 1)]) (.node "m" [(.slot 1), (.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.slot 1)])]),
    .rotate 0 true 0 (.node "m" [(.slot 0), (.slot 1)]) (.node "m" [(.slot 1), (.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.slot 1)])]),
    .fo (.superpose 3 0 false 2 0 [1]),
    .fo (.superpose 3 0 false 0 0 [2, 1, 2]),
    .fo (.superpose 5 0 true 4 0 [2]),
    .fo (.delete 6 0),
    .fo (.superpose 7 0 false 3 0 [1, 2, 1, 2]),
    .fo (.superpose 7 0 false 8 0 [1, 2, 1, 1]),
    .fo (.superpose 3 0 false 9 0 [1]),
    .fo (.superpose 10 0 false 3 0 [1, 2]),
    .fo (.superpose 11 0 false 1 0 [2, 1]),
    .fo (.delete 12 0)
  ])

def entry_2541_1629 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 0)])]), (.slot 1)])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "a" [])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.slot 1)]) (.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 0)]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "a" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_2541_1729 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 0)])]), (.slot 1)])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "b" []), (.node "b" [])]), (.node "m" [(.node "m" [(.node "b" []), (.node "a" [])]), (.node "b" [])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.slot 1)]) (.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 0)]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "b" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_2541_817 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 0)])]), (.slot 1)])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "a" []), (.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "m" [(.node "a" []), (.node "a" [])])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 0), (.slot 1)]) (.node "m" [(.slot 1), (.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 0)])]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "a" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_2541_917 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 0)])]), (.slot 1)])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "b" []), (.node "m" [(.node "m" [(.node "b" []), (.node "b" [])]), (.node "m" [(.node "a" []), (.node "b" [])])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 0), (.slot 1)]) (.node "m" [(.slot 1), (.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 0)])]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "b" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_2647_3456 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.node "m" [(.slot 0), (.slot 1)])]), (.slot 1)])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "m" [(.node "a" []), (.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "a" [])])])]))])], [
    .inst 0 [(1, (.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "a" [])]))],
    .rotate 0 true 0 (.node "m" [(.slot 0), (.slot 1)]) (.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.node "m" [(.slot 0), (.slot 1)])]),
    .inst 3 [(0, (.node "a" [])), (1, (.node "a" []))],
    .inst 0 [(0, (.node "a" [])), (1, (.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "a" [])]))],
    .fo (.superpose 5 0 false 4 0 [2]),
    .cancelLeft 2 true 0 1 2 (.node "m" [(.slot 0), (.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "a" [])])]) (.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.node "m" [(.slot 0), (.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "a" [])])])]),
    .inst 7 [(1, (.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "m" [(.node "a" []), (.node "a" [])])])), (2, (.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "m" [(.node "a" []), (.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "a" [])])])]))],
    .fo (.superpose 6 0 false 8 0 [1]),
    .fo (.delete 9 0),
    .binarySwapFiber 0 true 0 1 2 3 4 (.node "m" [(.slot 0), (.slot 1)]) (.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.node "m" [(.slot 0), (.slot 1)])]) (.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.slot 2)]),
    .inst 11 [(0, (.node "a" [])), (3, (.node "a" [])), (4, (.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "a" [])]))],
    .fo (.superpose 10 0 false 12 0 [1]),
    .fo (.delete 13 0),
    .fo (.superpose 14 0 false 1 0 [1]),
    .fo (.delete 15 0)
  ])

def entry_2744_1223 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.node "m" [(.slot 1), (.slot 0)])]), (.slot 1)])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "a" []), (.node "m" [(.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "a" [])]), (.node "a" [])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 0)]), (.slot 1)]) (.node "m" [(.slot 1), (.slot 0)]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "a" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_2856_2644 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 1)])]), (.slot 1)]), (.slot 1)])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "m" [(.node "a" []), (.node "a" [])])]), (.node "a" [])])]))])], [
    .cancelLeft 0 true 0 2 3 (.node "m" [(.slot 0), (.slot 1)]) (.node "m" [(.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 1)])]), (.slot 1)]),
    .rotate 0 true 0 (.node "m" [(.node "m" [(.slot 0), (.slot 1)]), (.slot 1)]) (.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 1)])]),
    .rotate 0 true 0 (.node "m" [(.slot 0), (.slot 1)]) (.node "m" [(.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 1)])]), (.slot 1)]),
    .fo (.superpose 0 0 true 0 0 [2, 1, 1, 2]),
    .fo (.superpose 0 0 true 5 0 [2, 1, 1]),
    .fo (.superpose 6 0 false 3 0 [1, 1, 1]),
    .fo (.superpose 6 0 false 7 0 [1, 2, 1, 1]),
    .fo (.superpose 3 0 false 8 0 [1]),
    .fo (.superpose 9 0 true 2 0 [1]),
    .fo (.superpose 9 0 true 0 0 [2, 1, 1, 2]),
    .fo (.superpose 9 0 true 11 0 [2, 1, 1]),
    .fo (.superpose 4 0 false 10 0 [2]),
    .fo (.delete 13 0),
    .fo (.superpose 12 0 true 14 0 [2, 2]),
    .fo (.superpose 15 0 true 1 0 [2]),
    .fo (.delete 16 0)
  ])

def entry_2856_307 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 1)])]), (.slot 1)]), (.slot 1)])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "a" [])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.node "m" [(.slot 0), (.slot 1)]), (.slot 1)]) (.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 1)])]),
    .fo (.superpose 0 0 true 0 0 [2, 1, 1, 2]),
    .fo (.superpose 0 0 true 3 0 [2, 1, 1]),
    .fo (.superpose 4 0 false 2 0 [1, 1, 1]),
    .fo (.superpose 4 0 false 5 0 [1, 2, 1, 1]),
    .fo (.superpose 2 0 false 6 0 [1]),
    .fo (.superpose 7 0 true 1 0 [2]),
    .fo (.delete 8 0)
  ])

def entry_2856_3253 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 1)])]), (.slot 1)]), (.slot 1)])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "a" [])])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.node "m" [(.slot 0), (.slot 1)]), (.slot 1)]) (.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 1)])]),
    .fo (.superpose 0 0 true 0 0 [2, 1, 1, 2]),
    .fo (.superpose 0 0 true 3 0 [2, 1, 1]),
    .fo (.superpose 4 0 false 2 0 [1, 1, 1]),
    .fo (.superpose 4 0 false 5 0 [1, 2, 1, 1]),
    .fo (.superpose 2 0 false 6 0 [1]),
    .fo (.superpose 7 0 true 1 0 [2, 2]),
    .fo (.superpose 7 0 true 8 0 [2]),
    .fo (.delete 9 0)
  ])

def entry_2940_1223 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.node "m" [(.slot 1), (.slot 0)])]), (.slot 1)]), (.slot 1)])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "a" []), (.node "m" [(.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "a" [])]), (.node "a" [])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.slot 1)]), (.slot 1)]) (.node "m" [(.slot 1), (.slot 0)]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "a" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_2940_2238 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.node "m" [(.slot 1), (.slot 0)])]), (.slot 1)]), (.slot 1)])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "a" [])])])]), (.node "a" [])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 0), (.slot 1)]) (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.slot 1), (.slot 0)])]), (.slot 1)]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "a" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_2940_2331 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.node "m" [(.slot 1), (.slot 0)])]), (.slot 1)]), (.slot 1)])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "b" []), (.node "m" [(.node "b" []), (.node "m" [(.node "a" []), (.node "b" [])])])]), (.node "b" [])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 0), (.slot 1)]) (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.slot 1), (.slot 0)])]), (.slot 1)]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "b" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_2940_707 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.node "m" [(.slot 1), (.slot 0)])]), (.slot 1)]), (.slot 1)])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "b" []), (.node "m" [(.node "b" []), (.node "m" [(.node "m" [(.node "a" []), (.node "b" [])]), (.node "b" [])])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.node "m" [(.slot 0), (.slot 1)]), (.slot 1)]) (.node "m" [(.slot 1), (.node "m" [(.slot 1), (.slot 0)])]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "b" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_2947_1629 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.node "m" [(.slot 1), (.slot 1)])]), (.slot 0)]), (.slot 1)])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "a" [])])])]))])], [
    .cancelLeft 0 true 0 2 3 (.node "m" [(.slot 0), (.slot 1)]) (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.slot 1), (.slot 1)])]), (.slot 0)]),
    .rotate 0 true 0 (.node "m" [(.slot 0), (.slot 1)]) (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.slot 1), (.slot 1)])]), (.slot 0)]),
    .fo (.superpose 3 0 false 2 0 [1]),
    .fo (.superpose 3 0 false 4 0 [2, 2]),
    .fo (.delete 5 0),
    .fo (.superpose 6 0 false 0 0 [2, 1, 1]),
    .fo (.superpose 7 0 true 1 0 [2]),
    .fo (.delete 8 0)
  ])

def entry_2947_1695 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.node "m" [(.slot 1), (.slot 1)])]), (.slot 0)]), (.slot 1)])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "b" []), (.node "a" [])]), (.node "m" [(.node "m" [(.node "b" []), (.node "b" [])]), (.node "b" [])])])]))])], [
    .cancelLeft 0 true 0 2 3 (.node "m" [(.slot 0), (.slot 1)]) (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.slot 1), (.slot 1)])]), (.slot 0)]),
    .rotate 0 true 0 (.node "m" [(.slot 0), (.slot 1)]) (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.slot 1), (.slot 1)])]), (.slot 0)]),
    .fo (.superpose 3 0 false 2 0 [1]),
    .fo (.superpose 3 0 false 4 0 [2, 2]),
    .fo (.delete 5 0),
    .fo (.superpose 6 0 false 0 0 [2, 1, 1]),
    .fo (.superpose 7 0 true 1 0 [2]),
    .fo (.delete 8 0)
  ])

def entry_2947_1832 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.node "m" [(.slot 1), (.slot 1)])]), (.slot 0)]), (.slot 1)])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "a" [])])]), (.node "m" [(.node "a" []), (.node "a" [])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 0), (.slot 1)]) (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.slot 1), (.slot 1)])]), (.slot 0)]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "a" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_2947_1932 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.node "m" [(.slot 1), (.slot 1)])]), (.slot 0)]), (.slot 1)])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "b" []), (.node "m" [(.node "b" []), (.node "b" [])])]), (.node "m" [(.node "a" []), (.node "b" [])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 0), (.slot 1)]) (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.slot 1), (.slot 1)])]), (.slot 0)]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "b" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_2947_614 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.node "m" [(.slot 1), (.slot 1)])]), (.slot 0)]), (.slot 1)])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "a" [])])])])]))])], [
    .cancelLeft 0 true 0 2 3 (.node "m" [(.slot 0), (.slot 1)]) (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.slot 1), (.slot 1)])]), (.slot 0)]),
    .rotate 0 true 0 (.node "m" [(.slot 0), (.slot 1)]) (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.slot 1), (.slot 1)])]), (.slot 0)]),
    .fo (.superpose 3 0 false 2 0 [1]),
    .fo (.superpose 3 0 false 4 0 [2, 2]),
    .fo (.delete 5 0),
    .fo (.superpose 6 0 false 3 0 [1, 1]),
    .fo (.superpose 7 0 false 1 0 [2]),
    .fo (.delete 8 0)
  ])

def entry_2947_680 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.node "m" [(.slot 1), (.slot 1)])]), (.slot 0)]), (.slot 1)])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "b" []), (.node "m" [(.node "a" []), (.node "m" [(.node "m" [(.node "b" []), (.node "b" [])]), (.node "b" [])])])])]))])], [
    .cancelLeft 0 true 0 2 3 (.node "m" [(.slot 0), (.slot 1)]) (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.slot 1), (.slot 1)])]), (.slot 0)]),
    .rotate 0 true 0 (.node "m" [(.slot 0), (.slot 1)]) (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.slot 1), (.slot 1)])]), (.slot 0)]),
    .fo (.superpose 3 0 false 2 0 [1]),
    .fo (.superpose 3 0 false 4 0 [2, 2]),
    .fo (.delete 5 0),
    .fo (.superpose 6 0 false 3 0 [1, 1]),
    .fo (.superpose 7 0 false 1 0 [2]),
    .fo (.delete 8 0)
  ])

def entry_3140_614 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 0)]), (.slot 0)]), (.slot 1)])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "a" [])])])])]))])], [
    .introInjectiveInverse 0 true 0 1 2 (.node "m" [(.slot 0), (.slot 1)]) (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 0)]), (.slot 0)]) (.node "m" [(.node "m" [(.slot 2), (.slot 0)]), (.slot 0)]) "sinv_0",
    .cancelLeft 0 true 0 2 3 (.node "m" [(.slot 0), (.slot 1)]) (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 0)]), (.slot 0)]),
    .fo (.superpose 2 0 false 0 0 [2, 1, 1, 1]),
    .fo (.superpose 0 0 true 5 0 [2, 1]),
    .fo (.superpose 6 0 false 5 0 [2, 1, 1]),
    .fo (.superpose 6 0 true 7 0 [2, 1, 1]),
    .fo (.superpose 6 0 true 8 0 [2, 1, 1]),
    .fo (.superpose 6 0 true 9 0 [2, 1]),
    .fo (.superpose 2 0 false 4 0 [1]),
    .fo (.superpose 2 0 false 5 0 [2, 1, 1]),
    .fo (.superpose 10 0 false 6 0 [2, 2]),
    .fo (.superpose 12 0 true 11 0 [2]),
    .fo (.delete 14 0),
    .fo (.superpose 0 0 true 11 0 [2]),
    .fo (.superpose 2 0 false 16 1 [2, 1, 1]),
    .fo (.delete 17 1),
    .fo (.superpose 15 0 true 13 0 [2, 2]),
    .fo (.superpose 18 0 true 1 0 [2, 2, 2]),
    .fo (.superpose 15 0 true 20 0 [2, 2]),
    .fo (.superpose 19 0 true 21 0 [2]),
    .fo (.delete 22 0)
  ])

def entry_3143_1629 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 0)]), (.slot 1)]), (.slot 1)])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "a" [])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.node "m" [(.slot 0), (.slot 1)]), (.slot 1)]) (.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 0)]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "a" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_3143_1722 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 0)]), (.slot 1)]), (.slot 1)])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "b" []), (.node "b" [])]), (.node "m" [(.node "m" [(.node "a" []), (.node "b" [])]), (.node "b" [])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.node "m" [(.slot 0), (.slot 1)]), (.slot 1)]) (.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 0)]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "b" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_3143_1832 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 0)]), (.slot 1)]), (.slot 1)])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "a" [])])]), (.node "m" [(.node "a" []), (.node "a" [])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 0), (.slot 1)]) (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 0)]), (.slot 1)]),
    .fo (.superpose 2 0 false 0 0 [2, 1, 1]),
    .fo (.superpose 3 0 true 1 0 [2]),
    .fo (.delete 4 0)
  ])

def entry_3143_2644 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 0)]), (.slot 1)]), (.slot 1)])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "m" [(.node "a" []), (.node "a" [])])]), (.node "a" [])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 0), (.slot 1)]) (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 0)]), (.slot 1)]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "a" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_3143_2737 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 0)]), (.slot 1)]), (.slot 1)])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "m" [(.node "b" []), (.node "b" [])]), (.node "m" [(.node "a" []), (.node "b" [])])]), (.node "b" [])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 0), (.slot 1)]) (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 0)]), (.slot 1)]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "b" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_3150_1426 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 1)]), (.slot 0)]), (.slot 1)])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "a" [])])])])]))])], [
    .cancelLeft 0 true 0 2 3 (.node "m" [(.slot 0), (.slot 1)]) (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 1)]), (.slot 0)]),
    .rotate 0 true 0 (.node "m" [(.slot 0), (.slot 1)]) (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 1)]), (.slot 0)]),
    .fo (.superpose 3 0 false 2 0 [1]),
    .fo (.superpose 3 0 false 4 0 [2, 2]),
    .fo (.delete 5 0),
    .fo (.superpose 6 0 false 3 0 [1, 1]),
    .fo (.superpose 7 0 false 1 0 [2]),
    .fo (.delete 8 0)
  ])

def entry_3150_1492 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 1)]), (.slot 0)]), (.slot 1)])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "b" []), (.node "a" [])]), (.node "m" [(.node "b" []), (.node "m" [(.node "b" []), (.node "b" [])])])])]))])], [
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
    .fo (.superpose 7 0 true 12 0 [1, 2]),
    .fo (.superpose 10 0 true 13 0 [1, 2, 2]),
    .fo (.superpose 10 0 true 14 0 [1, 2]),
    .fo (.superpose 8 0 false 3 0 [1, 1]),
    .fo (.superpose 15 0 true 0 0 [2, 1, 1, 1]),
    .fo (.superpose 16 0 false 17 0 [2, 1, 1]),
    .fo (.superpose 18 0 true 1 0 [2]),
    .fo (.delete 19 0)
  ])

def entry_3150_1519 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 1)]), (.slot 0)]), (.slot 1)])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "b" []), (.node "b" [])]), (.node "m" [(.node "a" []), (.node "m" [(.node "b" []), (.node "b" [])])])])]))])], [
    .cancelLeft 0 true 0 2 3 (.node "m" [(.slot 0), (.slot 1)]) (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 1)]), (.slot 0)]),
    .rotate 0 true 0 (.node "m" [(.slot 0), (.slot 1)]) (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 1)]), (.slot 0)]),
    .fo (.superpose 3 0 false 2 0 [1]),
    .fo (.superpose 3 0 false 4 0 [2, 2]),
    .fo (.delete 5 0),
    .fo (.superpose 6 0 false 3 0 [1, 1]),
    .fo (.superpose 7 0 false 1 0 [2]),
    .fo (.delete 8 0)
  ])

def entry_3150_2035 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 1)]), (.slot 0)]), (.slot 1)])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "a" [])]), (.node "m" [(.node "a" []), (.node "a" [])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 0), (.slot 1)]) (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 1)]), (.slot 0)]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "a" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_3150_2128 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 1)]), (.slot 0)]), (.slot 1)])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "m" [(.node "b" []), (.node "b" [])]), (.node "a" [])]), (.node "m" [(.node "b" []), (.node "b" [])])])]))])], [
    .cancelLeft 0 true 0 2 3 (.node "m" [(.slot 0), (.slot 1)]) (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 1)]), (.slot 0)]),
    .rotate 0 true 0 (.node "m" [(.slot 0), (.slot 1)]) (.node "m" [(.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 1)]), (.slot 0)]),
    .fo (.superpose 3 0 false 2 0 [1]),
    .fo (.superpose 3 0 false 4 0 [2, 2]),
    .fo (.delete 5 0),
    .fo (.superpose 6 0 false 0 0 [2, 1, 1]),
    .fo (.superpose 7 0 true 1 0 [2]),
    .fo (.delete 8 0)
  ])

def batch2 : List (Alphabet × Inputs × List FiniteStep) := [
  entry_2037_3253, entry_2037_3258, entry_2038_4270, entry_2038_4341, entry_2040_2050, entry_2040_4584, entry_2040_4631, entry_2093_1020, entry_2093_1832, entry_2093_1884, entry_2093_3253, entry_2093_3258, entry_2093_3319, entry_2093_3915, entry_2093_411, entry_2093_416, entry_2093_4587, entry_2093_4666, entry_2093_8, entry_2128_1426, entry_2128_1519, entry_2132_1426, entry_2132_1429, entry_2132_1515, entry_2132_1519, entry_2132_1523, entry_219_4588, entry_219_4647, entry_219_880, entry_2291_4588, entry_2291_4647, entry_229_125, entry_2338_4435, entry_2497_1629, entry_2497_23, entry_2497_3050, entry_2497_3456, entry_2497_3522, entry_2497_4065, entry_2497_4118, entry_2541_1629, entry_2541_1729, entry_2541_817, entry_2541_917, entry_2647_3456, entry_2744_1223, entry_2856_2644, entry_2856_307, entry_2856_3253, entry_2940_1223, entry_2940_2238, entry_2940_2331, entry_2940_707, entry_2947_1629, entry_2947_1695, entry_2947_1832, entry_2947_1932, entry_2947_614, entry_2947_680, entry_3140_614, entry_3143_1629, entry_3143_1722, entry_3143_1832, entry_3143_2644, entry_3143_2737, entry_3150_1426, entry_3150_1492, entry_3150_1519, entry_3150_2035, entry_3150_2128
]

theorem batch2_length : batch2.length = 70 := rfl

theorem batch2_all_refuted : batch2.all (fun e => refutesFinite e.1 e.2.1 e.2.2) = true := by decide

theorem batch2_no_finite_models :
    ∀ e ∈ batch2, ∃ problem, decode e.1 e.2.1 = some problem ∧
      ∀ (D : Type) [Finite D] [Nonempty D] (s : (Mettapedia.Logic.LP.FirstOrderBridge.language (sig e.1)).Structure D),
        ¬ @Mettapedia.Logic.LP.ClauseModels.Models (sig e.1) problem D s := by
  intro e he
  exact refutesFinite_sound e.1 e.2.1 e.2.2 (List.all_eq_true.mp batch2_all_refuted e he)

end Mettapedia.Logic.SaturatedModels.STAMP210KernelBatch2
