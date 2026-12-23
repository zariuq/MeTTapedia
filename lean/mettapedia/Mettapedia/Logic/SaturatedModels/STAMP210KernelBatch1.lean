module

public import Mettapedia.Logic.SaturatedModels.FiniteObstructionKernel

/-! # Lean 4 Kernel Replay of STAMP Finite-Impossibility Batch 1 (70 problems) -/

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 200000

namespace Mettapedia.Logic.SaturatedModels.STAMP210KernelBatch1

open Mettapedia.Languages.MeTTa.Relay.ClauseArticle
open Mettapedia.Logic.SaturatedModels.FiniteObstructionKernel

def entry_1086_1832 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.node "m" [(.slot 0), (.node "m" [(.slot 1), (.slot 1)])]), (.slot 1)])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "a" [])])]), (.node "m" [(.node "a" []), (.node "a" [])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 1), (.node "m" [(.slot 0), (.slot 1)])]) (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.slot 1)])]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "a" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_1086_1898 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.node "m" [(.slot 0), (.node "m" [(.slot 1), (.slot 1)])]), (.slot 1)])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "b" []), (.node "m" [(.node "a" []), (.node "b" [])])]), (.node "m" [(.node "b" []), (.node "b" [])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 1), (.node "m" [(.slot 0), (.slot 1)])]) (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.slot 1)])]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "b" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_1086_2644 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.node "m" [(.slot 0), (.node "m" [(.slot 1), (.slot 1)])]), (.slot 1)])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "m" [(.node "a" []), (.node "a" [])])]), (.node "a" [])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.node "m" [(.slot 0), (.node "m" [(.slot 1), (.slot 1)])]), (.slot 1)]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "a" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_1086_2710 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.node "m" [(.slot 0), (.node "m" [(.slot 1), (.slot 1)])]), (.slot 1)])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "m" [(.node "b" []), (.node "a" [])]), (.node "m" [(.node "b" []), (.node "b" [])])]), (.node "b" [])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.node "m" [(.slot 0), (.node "m" [(.slot 1), (.slot 1)])]), (.slot 1)]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "b" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_1110_1832 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.slot 0), (.slot 0)])]), (.slot 1)])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "a" [])])]), (.node "m" [(.node "a" []), (.node "a" [])])])]))])], [
    .cancelLeft 0 true 0 2 3 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.slot 0), (.slot 0)])]), (.slot 1)]),
    .rotate 0 true 0 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.slot 0), (.slot 0)])]), (.slot 1)]),
    .fo (.superpose 3 0 false 2 0 [1]),
    .fo (.superpose 3 0 false 0 0 [2, 2, 1]),
    .fo (.superpose 5 0 true 4 0 [2]),
    .fo (.delete 6 0),
    .fo (.superpose 7 0 false 3 0 [1, 1, 2, 2]),
    .fo (.superpose 7 0 false 8 0 [1, 1, 2, 1]),
    .fo (.superpose 3 0 false 9 0 [1]),
    .fo (.superpose 10 0 false 3 0 [1, 1]),
    .fo (.superpose 11 0 false 1 0 [2, 1]),
    .fo (.superpose 11 0 false 12 0 [2]),
    .fo (.delete 13 0)
  ])

def entry_1110_3253 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.slot 0), (.slot 0)])]), (.slot 1)])])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "a" [])])])])]))])], [
    .cancelLeft 0 true 0 2 3 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.slot 0), (.slot 0)])]), (.slot 1)]),
    .rotate 0 true 0 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.slot 0), (.slot 0)])]), (.slot 1)]),
    .fo (.superpose 3 0 false 2 0 [1]),
    .fo (.superpose 3 0 false 0 0 [2, 2, 1]),
    .fo (.superpose 5 0 true 4 0 [2]),
    .fo (.delete 6 0),
    .fo (.superpose 7 0 false 3 0 [1, 1, 2, 2]),
    .fo (.superpose 7 0 false 8 0 [1, 1, 2, 1]),
    .fo (.superpose 3 0 false 9 0 [1]),
    .fo (.superpose 10 0 false 3 0 [1, 1]),
    .fo (.superpose 11 0 false 1 0 [2, 2]),
    .fo (.delete 12 0)
  ])

def entry_1110_3319 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.slot 0), (.slot 0)])]), (.slot 1)])])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "a" []), (.node "b" [])]), (.node "m" [(.node "a" []), (.node "m" [(.node "b" []), (.node "m" [(.node "b" []), (.node "b" [])])])])]))])], [
    .cancelLeft 0 true 0 2 3 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.slot 0), (.slot 0)])]), (.slot 1)]),
    .rotate 0 true 0 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.slot 0), (.slot 0)])]), (.slot 1)]),
    .fo (.superpose 3 0 false 2 0 [1]),
    .fo (.superpose 3 0 false 0 0 [2, 2, 1]),
    .fo (.superpose 5 0 true 4 0 [2]),
    .fo (.delete 6 0),
    .fo (.superpose 7 0 false 3 0 [1, 1, 2, 2]),
    .fo (.superpose 7 0 false 8 0 [1, 1, 2, 1]),
    .fo (.superpose 3 0 false 9 0 [1]),
    .fo (.superpose 10 0 false 3 0 [1, 1]),
    .fo (.superpose 11 0 false 1 0 [2, 2]),
    .fo (.delete 12 0)
  ])

def entry_1110_3862 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.slot 0), (.slot 0)])]), (.slot 1)])])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "m" [(.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "a" [])])]), (.node "a" [])])]))])], [
    .cancelLeft 0 true 0 2 3 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.slot 0), (.slot 0)])]), (.slot 1)]),
    .rotate 0 true 0 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.slot 0), (.slot 0)])]), (.slot 1)]),
    .fo (.superpose 3 0 false 2 0 [1]),
    .fo (.superpose 3 0 false 0 0 [2, 2, 1]),
    .fo (.superpose 5 0 true 4 0 [2]),
    .fo (.delete 6 0),
    .fo (.superpose 7 0 false 3 0 [1, 1, 2, 2]),
    .fo (.superpose 7 0 false 8 0 [1, 1, 2, 1]),
    .fo (.superpose 3 0 false 9 0 [1]),
    .fo (.superpose 10 0 false 3 0 [1, 1]),
    .fo (.superpose 11 0 false 1 0 [2, 1]),
    .fo (.delete 12 0)
  ])

def entry_1110_3915 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.slot 0), (.slot 0)])]), (.slot 1)])])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "a" []), (.node "b" [])]), (.node "m" [(.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "a" [])])]), (.node "b" [])])]))])], [
    .cancelLeft 0 true 0 2 3 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.slot 0), (.slot 0)])]), (.slot 1)]),
    .rotate 0 true 0 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.slot 0), (.slot 0)])]), (.slot 1)]),
    .fo (.superpose 3 0 false 2 0 [1]),
    .fo (.superpose 3 0 false 0 0 [2, 2, 1]),
    .fo (.superpose 5 0 true 4 0 [2]),
    .fo (.delete 6 0),
    .fo (.superpose 7 0 false 3 0 [1, 1, 2, 2]),
    .fo (.superpose 7 0 false 8 0 [1, 1, 2, 1]),
    .fo (.superpose 3 0 false 9 0 [1]),
    .fo (.superpose 10 0 false 3 0 [1, 1]),
    .fo (.superpose 11 0 false 1 0 [2, 1]),
    .fo (.delete 12 0)
  ])

def entry_1110_411 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.slot 0), (.slot 0)])]), (.slot 1)])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "a" [])])])])])]))])], [
    .cancelLeft 0 true 0 2 3 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.slot 0), (.slot 0)])]), (.slot 1)]),
    .rotate 0 true 0 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.slot 0), (.slot 0)])]), (.slot 1)]),
    .fo (.superpose 3 0 false 2 0 [1]),
    .fo (.superpose 3 0 false 0 0 [2, 2, 1]),
    .fo (.superpose 5 0 true 4 0 [2]),
    .fo (.delete 6 0),
    .fo (.superpose 7 0 false 3 0 [1, 1, 2, 2]),
    .fo (.superpose 7 0 false 8 0 [1, 1, 2, 1]),
    .fo (.superpose 3 0 false 9 0 [1]),
    .fo (.superpose 10 0 false 3 0 [1, 1]),
    .fo (.superpose 11 0 false 1 0 [2, 2, 2]),
    .fo (.superpose 11 0 false 12 0 [2]),
    .fo (.delete 13 0)
  ])

def entry_1110_8 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.slot 0), (.slot 0)])]), (.slot 1)])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "a" [])])])]))])], [
    .cancelLeft 0 true 0 2 3 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.slot 0), (.slot 0)])]), (.slot 1)]),
    .rotate 0 true 0 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.slot 0), (.slot 0)])]), (.slot 1)]),
    .fo (.superpose 3 0 false 2 0 [1]),
    .fo (.superpose 3 0 false 0 0 [2, 2, 1]),
    .fo (.superpose 5 0 true 4 0 [2]),
    .fo (.delete 6 0),
    .fo (.superpose 7 0 false 3 0 [1, 1, 2, 2]),
    .fo (.superpose 7 0 false 8 0 [1, 1, 2, 1]),
    .fo (.superpose 3 0 false 9 0 [1]),
    .fo (.superpose 10 0 false 3 0 [1, 1]),
    .fo (.superpose 11 0 false 1 0 [2]),
    .fo (.delete 12 0)
  ])

def entry_1113_2441 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.slot 0), (.slot 1)])]), (.slot 1)])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "a" []), (.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "a" [])])]), (.node "a" [])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.slot 0), (.slot 1)])]), (.slot 1)]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "a" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_1113_2534 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.slot 0), (.slot 1)])]), (.slot 1)])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "b" []), (.node "m" [(.node "m" [(.node "b" []), (.node "a" [])]), (.node "b" [])])]), (.node "b" [])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.slot 0), (.slot 1)])]), (.slot 1)]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "b" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_115_2707 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.slot 1)])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "m" [(.node "b" []), (.node "a" [])]), (.node "m" [(.node "b" []), (.node "a" [])])]), (.node "b" [])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.slot 1)]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "b" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_115_4273 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.slot 1)])])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "a" [])])]), (.node "m" [(.node "b" []), (.node "m" [(.node "a" []), (.node "b" [])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 1), (.node "m" [(.slot 0), (.slot 1)])]) (.node "m" [(.slot 0), (.slot 0)]),
    .uniqueRightInv 2 false 0 (.node "m" [(.slot 0), (.slot 0)]) (.node "m" [(.slot 1), (.node "m" [(.slot 0), (.slot 1)])]) [(1, 2)],
    .fo (.superpose 3 0 false 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_115_4332 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("c", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.slot 1)])])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "a" []), (.node "m" [(.node "b" []), (.node "a" [])])]), (.node "m" [(.node "c" []), (.node "m" [(.node "b" []), (.node "c" [])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 1), (.node "m" [(.slot 0), (.slot 1)])]) (.node "m" [(.slot 0), (.slot 0)]),
    .uniqueRightInv 2 false 0 (.node "m" [(.slot 0), (.slot 0)]) (.node "m" [(.slot 1), (.node "m" [(.slot 0), (.slot 1)])]) [(1, 2)],
    .fo (.resolve 3 0 1 0)
  ])

def entry_118_274 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.node "m" [(.slot 0), (.slot 1)]), (.slot 1)])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "m" [(.node "b" []), (.node "a" [])]), (.node "b" [])]), (.node "b" [])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.node "m" [(.slot 0), (.slot 1)]), (.slot 1)]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "b" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_118_4435 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.node "m" [(.slot 0), (.slot 1)]), (.slot 1)])])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "a" []), (.node "m" [(.node "b" []), (.node "a" [])])]), (.node "m" [(.node "m" [(.node "a" []), (.node "b" [])]), (.node "a" [])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 1), (.node "m" [(.slot 0), (.slot 1)])]) (.node "m" [(.slot 0), (.slot 1)]),
    .fo (.superpose 2 0 false 2 0 [1, 1, 2]),
    .fo (.superpose 3 0 false 1 0 [2]),
    .fo (.delete 4 0)
  ])

def entry_124_1924 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.slot 0)])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "b" []), (.node "m" [(.node "b" []), (.node "a" [])])]), (.node "m" [(.node "b" []), (.node "a" [])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.slot 0)]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "b" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_1276_4273 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.slot 0)]), (.slot 1)])])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "a" [])])]), (.node "m" [(.node "b" []), (.node "m" [(.node "a" []), (.node "b" [])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 1), (.node "m" [(.slot 0), (.slot 1)])]) (.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.slot 0)]),
    .uniqueRightInv 2 false 0 (.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.slot 0)]) (.node "m" [(.slot 1), (.node "m" [(.slot 0), (.slot 1)])]) [(1, 2)],
    .fo (.superpose 3 0 false 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_1276_4332 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("c", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.slot 0)]), (.slot 1)])])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "a" []), (.node "m" [(.node "b" []), (.node "a" [])])]), (.node "m" [(.node "c" []), (.node "m" [(.node "b" []), (.node "c" [])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 1), (.node "m" [(.slot 0), (.slot 1)])]) (.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.slot 0)]),
    .uniqueRightInv 2 false 0 (.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.slot 0)]) (.node "m" [(.slot 1), (.node "m" [(.slot 0), (.slot 1)])]) [(1, 2)],
    .fo (.resolve 3 0 1 0)
  ])

def entry_1289_3116 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.slot 1), (.node "m" [(.node "m" [(.node "m" [(.slot 0), (.slot 1)]), (.slot 1)]), (.slot 1)])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "m" [(.node "m" [(.node "b" []), (.node "a" [])]), (.node "b" [])]), (.node "b" [])]), (.node "b" [])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 1), (.slot 0)]) (.node "m" [(.node "m" [(.node "m" [(.slot 0), (.slot 1)]), (.slot 1)]), (.slot 1)]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "b" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_1431_1428 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.node "m" [(.slot 1), (.node "m" [(.slot 0), (.slot 0)])])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "m" [(.node "a" []), (.node "m" [(.node "b" []), (.node "a" [])])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.slot 0)])]) (.node "m" [(.slot 0), (.slot 0)]),
    .uniqueRightInv 2 false 0 (.node "m" [(.slot 0), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.slot 0)])]) [(1, 2)],
    .fo (.superpose 3 0 false 1 0 [2, 2]),
    .fo (.superpose 0 0 true 4 0 [2]),
    .fo (.delete 5 0)
  ])

def entry_1431_4269 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.node "m" [(.slot 1), (.node "m" [(.slot 0), (.slot 0)])])])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "a" [])])]), (.node "m" [(.node "a" []), (.node "m" [(.node "b" []), (.node "a" [])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.slot 0)])]) (.node "m" [(.slot 0), (.slot 0)]),
    .uniqueRightInv 2 false 0 (.node "m" [(.slot 0), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.slot 0)])]) [(1, 2)],
    .fo (.superpose 3 0 false 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_1431_4316 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("c", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.node "m" [(.slot 1), (.node "m" [(.slot 0), (.slot 0)])])])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "a" []), (.node "m" [(.node "b" []), (.node "a" [])])]), (.node "m" [(.node "a" []), (.node "m" [(.node "c" []), (.node "a" [])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.slot 0)])]) (.node "m" [(.slot 0), (.slot 0)]),
    .uniqueRightInv 2 false 0 (.node "m" [(.slot 0), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.slot 0)])]) [(1, 2)],
    .fo (.superpose 3 0 false 1 0 [1]),
    .fo (.superpose 3 0 false 4 0 [2]),
    .fo (.delete 5 0)
  ])

def entry_1441_4065 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 0), (.slot 1)]), (.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 0)])])])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "m" [(.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "a" [])]), (.node "a" [])])]))])], [
    .inst 0 [(1, (.node "m" [(.slot 0), (.slot 0)]))],
    .rotate 2 true 0 (.node "m" [(.slot 0), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 0)])]),
    .fo (.superpose 3 0 false 0 0 [2, 2]),
    .fo (.superpose 4 0 true 1 0 [2]),
    .fo (.delete 5 0)
  ])

def entry_1441_4067 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 0), (.slot 1)]), (.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 0)])])])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "m" [(.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "b" [])]), (.node "a" [])])]))])], [
    .inst 0 [(1, (.node "m" [(.slot 0), (.slot 0)]))],
    .rotate 2 true 0 (.node "m" [(.slot 0), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 0)])]),
    .fo (.superpose 3 0 false 0 0 [2, 2]),
    .fo (.superpose 4 0 true 1 0 [2]),
    .fo (.delete 5 0)
  ])

def entry_1443_1629 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 0), (.slot 1)]), (.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 2)])])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "a" [])])])]))])], [
    .inst 0 [(1, (.node "m" [(.slot 0), (.slot 2)]))],
    .rotate 2 true 0 (.node "m" [(.slot 0), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 2)])]),
    .inst 3 [(0, (.node "a" [])), (2, (.node "a" []))],
    .fo (.superpose 4 0 true 1 0 [1]),
    .fo (.delete 5 0)
  ])

def entry_1443_1630 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 0), (.slot 1)]), (.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 2)])])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "b" [])])])]))])], [
    .inst 0 [(1, (.node "m" [(.slot 0), (.slot 2)]))],
    .rotate 2 true 0 (.node "m" [(.slot 0), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 2)])]),
    .inst 3 [(0, (.node "a" [])), (2, (.node "b" []))],
    .fo (.superpose 4 0 true 1 0 [1]),
    .fo (.delete 5 0)
  ])

def entry_1443_23 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 0), (.slot 1)]), (.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 2)])])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "a" [])])]))])], [
    .inst 0 [(1, (.node "m" [(.slot 0), (.slot 2)]))],
    .rotate 2 true 0 (.node "m" [(.slot 0), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 2)])]),
    .fo (.superpose 3 0 false 3 0 [1, 2]),
    .fo (.superpose 4 0 false 1 0 [2]),
    .fo (.delete 5 0)
  ])

def entry_1443_2441 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 0), (.slot 1)]), (.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 2)])])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "a" []), (.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "a" [])])]), (.node "a" [])])]))])], [
    .inst 0 [(1, (.node "m" [(.slot 0), (.slot 2)]))],
    .rotate 2 true 0 (.node "m" [(.slot 0), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 2)])]),
    .fo (.superpose 3 0 false 3 0 [1, 2]),
    .fo (.superpose 4 0 false 1 0 [2, 1, 2]),
    .fo (.superpose 4 0 false 5 0 [2]),
    .fo (.delete 6 0)
  ])

def entry_1443_3050 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 0), (.slot 1)]), (.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 2)])])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "a" [])]), (.node "a" [])]), (.node "a" [])])]))])], [
    .inst 0 [(1, (.node "m" [(.slot 0), (.slot 2)]))],
    .rotate 2 true 0 (.node "m" [(.slot 0), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 2)])]),
    .fo (.superpose 3 0 false 3 0 [1, 2]),
    .fo (.superpose 4 0 false 1 0 [2, 1, 1]),
    .fo (.superpose 4 0 false 5 0 [2]),
    .fo (.delete 6 0)
  ])

def entry_1443_3055 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 0), (.slot 1)]), (.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 2)])])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "b" [])]), (.node "a" [])]), (.node "a" [])])]))])], [
    .inst 0 [(1, (.node "m" [(.slot 0), (.slot 2)]))],
    .rotate 2 true 0 (.node "m" [(.slot 0), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 2)])]),
    .fo (.superpose 3 0 false 0 0 [2, 2]),
    .fo (.superpose 3 0 false 3 0 [1, 2]),
    .fo (.superpose 4 0 true 1 0 [2, 1]),
    .fo (.superpose 5 0 false 6 0 [2]),
    .fo (.delete 7 0)
  ])

def entry_1443_3522 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 0), (.slot 1)]), (.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 2)])])])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "a" []), (.node "b" [])]), (.node "m" [(.node "a" []), (.node "m" [(.node "m" [(.node "b" []), (.node "b" [])]), (.node "b" [])])])]))])], [
    .inst 0 [(1, (.node "m" [(.slot 0), (.slot 2)]))],
    .rotate 2 true 0 (.node "m" [(.slot 0), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 2)])]),
    .fo (.superpose 3 0 false 3 0 [1, 2]),
    .fo (.superpose 4 0 false 1 0 [2, 2]),
    .fo (.delete 5 0)
  ])

def entry_1443_4065 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 0), (.slot 1)]), (.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 2)])])])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "m" [(.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "a" [])]), (.node "a" [])])]))])], [
    .inst 0 [(1, (.node "m" [(.slot 0), (.slot 2)]))],
    .rotate 2 true 0 (.node "m" [(.slot 0), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 2)])]),
    .fo (.superpose 3 0 false 3 0 [1, 2]),
    .fo (.superpose 4 0 false 1 0 [2, 1]),
    .fo (.delete 5 0)
  ])

def entry_1443_4067 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 0), (.slot 1)]), (.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 2)])])])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "m" [(.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "b" [])]), (.node "a" [])])]))])], [
    .inst 0 [(1, (.node "m" [(.slot 0), (.slot 2)]))],
    .rotate 2 true 0 (.node "m" [(.slot 0), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 2)])]),
    .fo (.superpose 3 0 false 0 0 [2, 2]),
    .fo (.superpose 4 0 true 1 0 [2]),
    .fo (.delete 5 0)
  ])

def entry_1443_4118 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 0), (.slot 1)]), (.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 2)])])])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "a" []), (.node "b" [])]), (.node "m" [(.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "a" [])]), (.node "b" [])])]))])], [
    .inst 0 [(1, (.node "m" [(.slot 0), (.slot 2)]))],
    .rotate 2 true 0 (.node "m" [(.slot 0), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 2)])]),
    .fo (.superpose 3 0 false 3 0 [1, 2]),
    .fo (.superpose 4 0 false 1 0 [2, 1]),
    .fo (.delete 5 0)
  ])

def entry_1443_4268 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 0), (.slot 1)]), (.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 2)])])])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "a" [])])]), (.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "b" [])])])]))])], [
    .inst 0 [(1, (.node "m" [(.slot 0), (.slot 2)]))],
    .uniqueRightInv 2 true 0 (.node "m" [(.slot 0), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 2)])]) [(2, 3)],
    .fo (.superpose 3 0 false 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_1443_4282 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("c", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 0), (.slot 1)]), (.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 2)])])])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "b" [])])]), (.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "c" [])])])]))])], [
    .inst 0 [(1, (.node "m" [(.slot 0), (.slot 2)]))],
    .uniqueRightInv 2 true 0 (.node "m" [(.slot 0), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 2)])]) [(2, 3)],
    .fo (.superpose 3 0 false 1 0 [1]),
    .fo (.superpose 3 0 false 4 0 [2]),
    .fo (.delete 5 0)
  ])

def entry_1515_4590 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 0)])])])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "a" [])]), (.node "m" [(.node "m" [(.node "b" []), (.node "b" [])]), (.node "a" [])])]))])], [
    .rotate 0 true 0 (.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 0)])]),
    .uniqueRightInv 2 false 0 (.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 0)])]) (.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 0)]) [(1, 2)],
    .fo (.superpose 3 0 false 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_1515_4622 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("c", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 0)])])])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "b" [])]), (.node "m" [(.node "m" [(.node "c" []), (.node "c" [])]), (.node "b" [])])]))])], [
    .rotate 0 true 0 (.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 0)])]),
    .uniqueRightInv 2 false 0 (.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 0)])]) (.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 0)]) [(1, 2)],
    .fo (.resolve 3 0 1 0)
  ])

def entry_1519_2035 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.slot 1)])])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "a" [])]), (.node "m" [(.node "a" []), (.node "a" [])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.slot 1)])]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "a" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_1519_2128 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.slot 1)])])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "m" [(.node "b" []), (.node "b" [])]), (.node "a" [])]), (.node "m" [(.node "b" []), (.node "b" [])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 1), (.slot 1)])]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "b" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_1523_2035 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.node "m" [(.slot 0), (.node "m" [(.slot 2), (.slot 2)])])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "a" [])]), (.node "m" [(.node "a" []), (.node "a" [])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 2), (.slot 2)])]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "a" [])), (2, (.node "a" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_1523_2038 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.node "m" [(.slot 0), (.node "m" [(.slot 2), (.slot 2)])])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "a" [])]), (.node "m" [(.node "b" []), (.node "b" [])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 2), (.slot 2)])]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "a" [])), (2, (.node "b" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_1523_2124 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.node "m" [(.slot 0), (.node "m" [(.slot 2), (.slot 2)])])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "m" [(.node "b" []), (.node "b" [])]), (.node "a" [])]), (.node "m" [(.node "a" []), (.node "a" [])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 2), (.slot 2)])]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "b" [])), (2, (.node "a" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_1523_2128 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.node "m" [(.slot 0), (.node "m" [(.slot 2), (.slot 2)])])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "m" [(.node "b" []), (.node "b" [])]), (.node "a" [])]), (.node "m" [(.node "b" []), (.node "b" [])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 2), (.slot 2)])]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "b" [])), (2, (.node "b" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_1523_2132 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("c", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.node "m" [(.slot 0), (.node "m" [(.slot 2), (.slot 2)])])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "m" [(.node "b" []), (.node "b" [])]), (.node "a" [])]), (.node "m" [(.node "c" []), (.node "c" [])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.node "m" [(.slot 1), (.slot 1)]), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 2), (.slot 2)])]),
    .inst 2 [(0, (.node "a" [])), (1, (.node "b" [])), (2, (.node "c" []))],
    .fo (.superpose 3 0 true 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_1630_4268 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.slot 1)])])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "a" [])])]), (.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "b" [])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 1)])]) (.node "m" [(.slot 0), (.slot 0)]),
    .uniqueRightInv 2 false 0 (.node "m" [(.slot 0), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 1)])]) [(1, 2)],
    .fo (.superpose 3 0 false 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_1630_4282 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("c", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.slot 1)])])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "b" [])])]), (.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "c" [])])])]))])], [
    .rotate 0 true 0 (.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 1)])]) (.node "m" [(.slot 0), (.slot 0)]),
    .uniqueRightInv 2 false 0 (.node "m" [(.slot 0), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 1)])]) [(1, 2)],
    .fo (.superpose 3 0 false 1 0 [1]),
    .fo (.superpose 3 0 false 4 0 [2]),
    .fo (.delete 5 0)
  ])

def entry_1633_4268 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.node "m" [(.node "m" [(.slot 0), (.slot 1)]), (.slot 2)])])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "a" [])])]), (.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "b" [])])])]))])], [
    .inst 0 [(0, (.slot 1))],
    .rotate 2 true 1 (.node "m" [(.slot 1), (.node "m" [(.slot 1), (.slot 2)])]) (.node "m" [(.slot 1), (.slot 1)]),
    .uniqueRightInv 3 false 1 (.node "m" [(.slot 1), (.slot 1)]) (.node "m" [(.slot 1), (.node "m" [(.slot 1), (.slot 2)])]) [(2, 3)],
    .fo (.superpose 4 0 false 1 0 [1]),
    .fo (.delete 5 0)
  ])

def entry_1633_4282 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("c", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.node "m" [(.node "m" [(.slot 0), (.slot 1)]), (.slot 2)])])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "b" [])])]), (.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "c" [])])])]))])], [
    .inst 0 [(0, (.slot 1))],
    .rotate 2 true 1 (.node "m" [(.slot 1), (.node "m" [(.slot 1), (.slot 2)])]) (.node "m" [(.slot 1), (.slot 1)]),
    .uniqueRightInv 3 false 1 (.node "m" [(.slot 1), (.slot 1)]) (.node "m" [(.slot 1), (.node "m" [(.slot 1), (.slot 2)])]) [(2, 3)],
    .fo (.superpose 4 0 false 1 0 [1]),
    .fo (.superpose 4 0 false 5 0 [2]),
    .fo (.delete 6 0)
  ])

def entry_1681_3862 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.slot 0)])])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "m" [(.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "a" [])])]), (.node "a" [])])]))])], [
    .inst 0 [(1, (.node "m" [(.slot 0), (.slot 0)]))],
    .rotate 2 true 0 (.node "m" [(.slot 0), (.slot 0)]) (.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.slot 0)]),
    .fo (.superpose 3 0 false 0 0 [2, 2]),
    .fo (.superpose 4 0 true 1 0 [2]),
    .fo (.delete 5 0)
  ])

def entry_1681_3877 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.slot 0)])])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "m" [(.node "m" [(.node "b" []), (.node "m" [(.node "a" []), (.node "a" [])])]), (.node "a" [])])]))])], [
    .inst 0 [(1, (.node "m" [(.slot 0), (.slot 0)]))],
    .rotate 2 true 0 (.node "m" [(.slot 0), (.slot 0)]) (.node "m" [(.node "m" [(.slot 0), (.slot 0)]), (.slot 0)]),
    .fo (.superpose 3 0 false 0 0 [2, 2]),
    .fo (.superpose 4 0 true 1 0 [2]),
    .fo (.delete 5 0)
  ])

def entry_1701_1020 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.node "m" [(.node "m" [(.slot 2), (.slot 0)]), (.slot 0)])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "a" []), (.node "m" [(.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "a" [])])]), (.node "a" [])])])]))])], [
    .inst 0 [(1, (.node "m" [(.slot 2), (.slot 0)]))],
    .rotate 2 true 0 (.node "m" [(.slot 0), (.slot 0)]) (.node "m" [(.node "m" [(.slot 2), (.slot 0)]), (.slot 0)]),
    .fo (.superpose 3 0 false 3 0 [1, 1]),
    .fo (.superpose 4 0 false 1 0 [2, 2, 1]),
    .fo (.superpose 4 0 false 5 0 [2]),
    .fo (.delete 6 0)
  ])

def entry_1701_1035 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.node "m" [(.node "m" [(.slot 2), (.slot 0)]), (.slot 0)])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "a" []), (.node "m" [(.node "m" [(.node "b" []), (.node "m" [(.node "a" []), (.node "a" [])])]), (.node "a" [])])])]))])], [
    .inst 0 [(1, (.node "m" [(.slot 2), (.slot 0)]))],
    .rotate 2 true 0 (.node "m" [(.slot 0), (.slot 0)]) (.node "m" [(.node "m" [(.slot 2), (.slot 0)]), (.slot 0)]),
    .fo (.superpose 3 0 false 0 0 [2, 2]),
    .fo (.superpose 3 0 false 3 0 [1, 1]),
    .fo (.superpose 4 0 true 1 0 [2, 2]),
    .fo (.superpose 5 0 false 6 0 [2]),
    .fo (.delete 7 0)
  ])

def entry_1701_1832 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.node "m" [(.node "m" [(.slot 2), (.slot 0)]), (.slot 0)])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "a" [])])]), (.node "m" [(.node "a" []), (.node "a" [])])])]))])], [
    .inst 0 [(1, (.node "m" [(.slot 2), (.slot 0)]))],
    .rotate 2 true 0 (.node "m" [(.slot 0), (.slot 0)]) (.node "m" [(.node "m" [(.slot 2), (.slot 0)]), (.slot 0)]),
    .inst 3 [(0, (.node "a" [])), (2, (.node "a" []))],
    .fo (.superpose 4 0 true 1 0 [1]),
    .fo (.delete 5 0)
  ])

def entry_1701_3862 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.node "m" [(.node "m" [(.slot 2), (.slot 0)]), (.slot 0)])])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "m" [(.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "a" [])])]), (.node "a" [])])]))])], [
    .inst 0 [(1, (.node "m" [(.slot 2), (.slot 0)]))],
    .rotate 2 true 0 (.node "m" [(.slot 0), (.slot 0)]) (.node "m" [(.node "m" [(.slot 2), (.slot 0)]), (.slot 0)]),
    .fo (.superpose 3 0 false 3 0 [1, 1]),
    .fo (.superpose 4 0 false 1 0 [2, 1]),
    .fo (.delete 5 0)
  ])

def entry_1701_4587 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.node "m" [(.node "m" [(.slot 2), (.slot 0)]), (.slot 0)])])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "a" [])]), (.node "m" [(.node "m" [(.node "b" []), (.node "a" [])]), (.node "a" [])])]))])], [
    .inst 0 [(1, (.node "m" [(.slot 2), (.slot 0)]))],
    .uniqueRightInv 2 true 0 (.node "m" [(.slot 0), (.slot 0)]) (.node "m" [(.node "m" [(.slot 2), (.slot 0)]), (.slot 0)]) [(2, 3)],
    .fo (.superpose 3 0 false 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_1701_4666 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("c", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.node "m" [(.node "m" [(.slot 2), (.slot 0)]), (.slot 0)])])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "m" [(.node "a" []), (.node "b" [])]), (.node "b" [])]), (.node "m" [(.node "m" [(.node "c" []), (.node "b" [])]), (.node "b" [])])]))])], [
    .inst 0 [(1, (.node "m" [(.slot 2), (.slot 0)]))],
    .uniqueRightInv 2 true 0 (.node "m" [(.slot 0), (.slot 0)]) (.node "m" [(.node "m" [(.slot 2), (.slot 0)]), (.slot 0)]) [(2, 3)],
    .fo (.resolve 3 0 1 0)
  ])

def entry_1701_8 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.node "m" [(.node "m" [(.slot 2), (.slot 0)]), (.slot 0)])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "a" []), (.node "m" [(.node "a" []), (.node "a" [])])])]))])], [
    .inst 0 [(1, (.node "m" [(.slot 2), (.slot 0)]))],
    .rotate 2 true 0 (.node "m" [(.slot 0), (.slot 0)]) (.node "m" [(.node "m" [(.slot 2), (.slot 0)]), (.slot 0)]),
    .fo (.superpose 3 0 false 3 0 [1, 1]),
    .fo (.superpose 4 0 false 1 0 [2]),
    .fo (.delete 5 0)
  ])

def entry_1833_3456 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 0)])]), (.node "m" [(.slot 0), (.slot 1)])])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "m" [(.node "a" []), (.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "a" [])])])]))])], [
    .inst 0 [(1, (.node "m" [(.slot 0), (.slot 0)]))],
    .rotate 2 true 0 (.node "m" [(.slot 0), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 0)])]),
    .fo (.superpose 3 0 false 0 0 [2, 1]),
    .fo (.superpose 4 0 true 1 0 [2]),
    .fo (.delete 5 0)
  ])

def entry_1833_3457 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 0)])]), (.node "m" [(.slot 0), (.slot 1)])])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "m" [(.node "a" []), (.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "b" [])])])]))])], [
    .inst 0 [(1, (.node "m" [(.slot 0), (.slot 0)]))],
    .rotate 2 true 0 (.node "m" [(.slot 0), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 0)])]),
    .fo (.superpose 3 0 false 0 0 [2, 1]),
    .fo (.superpose 4 0 true 1 0 [2]),
    .fo (.delete 5 0)
  ])

def entry_1839_1629 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 1)])]), (.node "m" [(.slot 0), (.slot 2)])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "a" [])])])]))])], [
    .inst 0 [(2, (.node "m" [(.slot 0), (.slot 1)]))],
    .rotate 2 true 0 (.node "m" [(.slot 0), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 1)])]),
    .inst 3 [(0, (.node "a" [])), (1, (.node "a" []))],
    .fo (.superpose 4 0 true 1 0 [1]),
    .fo (.delete 5 0)
  ])

def entry_1839_23 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 1)])]), (.node "m" [(.slot 0), (.slot 2)])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "a" [])])]))])], [
    .inst 0 [(2, (.node "m" [(.slot 0), (.slot 1)]))],
    .rotate 2 true 0 (.node "m" [(.slot 0), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 1)])]),
    .fo (.superpose 3 0 false 3 0 [1, 2]),
    .fo (.superpose 4 0 false 1 0 [2]),
    .fo (.delete 5 0)
  ])

def entry_1839_3050 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 1)])]), (.node "m" [(.slot 0), (.slot 2)])])]))]), (0, [(false, (.node "eq" [(.node "a" []), (.node "m" [(.node "m" [(.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "a" [])]), (.node "a" [])]), (.node "a" [])])]))])], [
    .inst 0 [(2, (.node "m" [(.slot 0), (.slot 1)]))],
    .rotate 2 true 0 (.node "m" [(.slot 0), (.slot 0)]) (.node "m" [(.slot 0), (.node "m" [(.slot 0), (.slot 1)])]),
    .fo (.superpose 3 0 false 3 0 [1, 2]),
    .fo (.superpose 4 0 false 1 0 [2, 1, 1]),
    .fo (.superpose 4 0 false 5 0 [2]),
    .fo (.delete 6 0)
  ])

def entry_1884_4587 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.slot 0), (.slot 0)])]), (.node "m" [(.slot 0), (.slot 0)])])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "a" [])]), (.node "m" [(.node "m" [(.node "b" []), (.node "a" [])]), (.node "a" [])])]))])], [
    .rotate 0 true 0 (.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.slot 0)]) (.node "m" [(.slot 0), (.slot 0)]),
    .uniqueRightInv 2 false 0 (.node "m" [(.slot 0), (.slot 0)]) (.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.slot 0)]) [(1, 2)],
    .fo (.superpose 3 0 false 1 0 [1]),
    .fo (.delete 4 0)
  ])

def entry_1884_4666 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("c", 0), ("m", 2)], []⟩, [(2, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.slot 0), (.slot 0)])]), (.node "m" [(.slot 0), (.slot 0)])])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "m" [(.node "a" []), (.node "b" [])]), (.node "b" [])]), (.node "m" [(.node "m" [(.node "c" []), (.node "b" [])]), (.node "b" [])])]))])], [
    .rotate 0 true 0 (.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.slot 0)]) (.node "m" [(.slot 0), (.slot 0)]),
    .uniqueRightInv 2 false 0 (.node "m" [(.slot 0), (.slot 0)]) (.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.slot 0)]) [(1, 2)],
    .fo (.resolve 3 0 1 0)
  ])

def entry_1958_4587 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.slot 2), (.slot 0)])]), (.node "m" [(.slot 0), (.slot 0)])])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "m" [(.node "a" []), (.node "a" [])]), (.node "a" [])]), (.node "m" [(.node "m" [(.node "b" []), (.node "a" [])]), (.node "a" [])])]))])], [
    .inst 0 [(2, (.slot 0))],
    .rotate 2 true 0 (.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.slot 0)]) (.node "m" [(.slot 0), (.slot 0)]),
    .uniqueRightInv 3 false 0 (.node "m" [(.slot 0), (.slot 0)]) (.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.slot 0)]) [(1, 2)],
    .fo (.superpose 4 0 false 1 0 [1]),
    .fo (.delete 5 0)
  ])

def entry_1958_4666 : Alphabet × Inputs × List FiniteStep :=
  (⟨[("a", 0), ("b", 0), ("c", 0), ("m", 2)], []⟩, [(3, [(true, (.node "eq" [(.slot 0), (.node "m" [(.node "m" [(.slot 1), (.node "m" [(.slot 2), (.slot 0)])]), (.node "m" [(.slot 0), (.slot 0)])])]))]), (0, [(false, (.node "eq" [(.node "m" [(.node "m" [(.node "a" []), (.node "b" [])]), (.node "b" [])]), (.node "m" [(.node "m" [(.node "c" []), (.node "b" [])]), (.node "b" [])])]))])], [
    .inst 0 [(2, (.slot 0))],
    .rotate 2 true 0 (.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.slot 0)]) (.node "m" [(.slot 0), (.slot 0)]),
    .uniqueRightInv 3 false 0 (.node "m" [(.slot 0), (.slot 0)]) (.node "m" [(.node "m" [(.slot 1), (.slot 0)]), (.slot 0)]) [(1, 2)],
    .fo (.resolve 4 0 1 0)
  ])

def batch1 : List (Alphabet × Inputs × List FiniteStep) := [
  entry_1086_1832, entry_1086_1898, entry_1086_2644, entry_1086_2710, entry_1110_1832, entry_1110_3253, entry_1110_3319, entry_1110_3862, entry_1110_3915, entry_1110_411, entry_1110_8, entry_1113_2441, entry_1113_2534, entry_115_2707, entry_115_4273, entry_115_4332, entry_118_274, entry_118_4435, entry_124_1924, entry_1276_4273, entry_1276_4332, entry_1289_3116, entry_1431_1428, entry_1431_4269, entry_1431_4316, entry_1441_4065, entry_1441_4067, entry_1443_1629, entry_1443_1630, entry_1443_23, entry_1443_2441, entry_1443_3050, entry_1443_3055, entry_1443_3522, entry_1443_4065, entry_1443_4067, entry_1443_4118, entry_1443_4268, entry_1443_4282, entry_1515_4590, entry_1515_4622, entry_1519_2035, entry_1519_2128, entry_1523_2035, entry_1523_2038, entry_1523_2124, entry_1523_2128, entry_1523_2132, entry_1630_4268, entry_1630_4282, entry_1633_4268, entry_1633_4282, entry_1681_3862, entry_1681_3877, entry_1701_1020, entry_1701_1035, entry_1701_1832, entry_1701_3862, entry_1701_4587, entry_1701_4666, entry_1701_8, entry_1833_3456, entry_1833_3457, entry_1839_1629, entry_1839_23, entry_1839_3050, entry_1884_4587, entry_1884_4666, entry_1958_4587, entry_1958_4666
]

theorem batch1_length : batch1.length = 70 := rfl

theorem batch1_all_refuted : batch1.all (fun e => refutesFinite e.1 e.2.1 e.2.2) = true := by decide

theorem batch1_no_finite_models :
    ∀ e ∈ batch1, ∃ problem, decode e.1 e.2.1 = some problem ∧
      ∀ (D : Type) [Finite D] [Nonempty D] (s : (Mettapedia.Logic.LP.FirstOrderBridge.language (sig e.1)).Structure D),
        ¬ @Mettapedia.Logic.LP.ClauseModels.Models (sig e.1) problem D s := by
  intro e he
  exact refutesFinite_sound e.1 e.2.1 e.2.2 (List.all_eq_true.mp batch1_all_refuted e he)

end Mettapedia.Logic.SaturatedModels.STAMP210KernelBatch1
