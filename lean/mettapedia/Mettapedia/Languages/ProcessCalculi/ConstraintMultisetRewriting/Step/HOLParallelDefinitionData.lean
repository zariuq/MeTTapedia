module

public import Lean.Data.Json

/-! # Received HOL parallel-definition data

Generated from the independent HOL proof closure. The registered
receiver checks these records; this data carries no correctness claim.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.HOLParallelDefinitionData

def node0 : Lean.Json := Lean.toJson (132166 : Nat)
def node1 : Lean.Json := Lean.Json.str "DEFINITION"
def node2 : Lean.Json := Lean.Json.str "app"
def node3 : Lean.Json := Lean.Json.str "const"
def node4 : Lean.Json := Lean.Json.str "="
def node5 : Lean.Json := Lean.Json.str "op"
def node6 : Lean.Json := Lean.Json.str "fun"
def node7 : Lean.Json := Lean.Json.str "var"
def node8 : Lean.Json := Lean.Json.str "T"
def node9 : Lean.Json := Lean.Json.arr #[node7, node8]
def node10 : Lean.Json := Lean.Json.str "bool"
def node11 : Lean.Json := Lean.Json.arr #[]
def node12 : Lean.Json := Lean.Json.arr #[node5, node10, node11]
def node13 : Lean.Json := Lean.Json.arr #[node9, node12]
def node14 : Lean.Json := Lean.Json.arr #[node5, node6, node13]
def node15 : Lean.Json := Lean.Json.arr #[node9, node14]
def node16 : Lean.Json := Lean.Json.arr #[node5, node6, node15]
def node17 : Lean.Json := Lean.Json.arr #[node16, node16]
def node18 : Lean.Json := Lean.Json.arr #[node5, node6, node17]
def node19 : Lean.Json := Lean.Json.arr #[node16, node18]
def node20 : Lean.Json := Lean.Json.arr #[node5, node6, node19]
def node21 : Lean.Json := Lean.Json.arr #[node20, node12]
def node22 : Lean.Json := Lean.Json.arr #[node5, node6, node21]
def node23 : Lean.Json := Lean.Json.arr #[node20, node22]
def node24 : Lean.Json := Lean.Json.arr #[node5, node6, node23]
def node25 : Lean.Json := Lean.Json.arr #[node3, node4, node24]
def node26 : Lean.Json := Lean.Json.str "tc_parallel_store"
def node27 : Lean.Json := Lean.Json.arr #[node3, node26, node20]
def node28 : Lean.Json := Lean.Json.arr #[node2, node25, node27]
def node29 : Lean.Json := Lean.Json.str "abs"
def node30 : Lean.Json := Lean.Json.str "left"
def node31 : Lean.Json := Lean.Json.arr #[node7, node30, node16]
def node32 : Lean.Json := Lean.Json.str "right"
def node33 : Lean.Json := Lean.Json.arr #[node7, node32, node16]
def node34 : Lean.Json := Lean.Json.str "x"
def node35 : Lean.Json := Lean.Json.arr #[node7, node34, node9]
def node36 : Lean.Json := Lean.Json.str "y"
def node37 : Lean.Json := Lean.Json.arr #[node7, node36, node9]
def node38 : Lean.Json := Lean.Json.str "\\/"
def node39 : Lean.Json := Lean.Json.arr #[node12, node12]
def node40 : Lean.Json := Lean.Json.arr #[node5, node6, node39]
def node41 : Lean.Json := Lean.Json.arr #[node12, node40]
def node42 : Lean.Json := Lean.Json.arr #[node5, node6, node41]
def node43 : Lean.Json := Lean.Json.arr #[node3, node38, node42]
def node44 : Lean.Json := Lean.Json.arr #[node2, node31, node35]
def node45 : Lean.Json := Lean.Json.arr #[node2, node44, node37]
def node46 : Lean.Json := Lean.Json.arr #[node2, node43, node45]
def node47 : Lean.Json := Lean.Json.arr #[node2, node33, node35]
def node48 : Lean.Json := Lean.Json.arr #[node2, node47, node37]
def node49 : Lean.Json := Lean.Json.arr #[node2, node46, node48]
def node50 : Lean.Json := Lean.Json.arr #[node29, node37, node49]
def node51 : Lean.Json := Lean.Json.arr #[node29, node35, node50]
def node52 : Lean.Json := Lean.Json.arr #[node29, node33, node51]
def node53 : Lean.Json := Lean.Json.arr #[node29, node31, node52]
def node54 : Lean.Json := Lean.Json.arr #[node2, node28, node53]
def node55 : Lean.Json := Lean.Json.arr #[node54, node26, node20]
def node56 : Lean.Json := Lean.Json.mkObj [("hypotheses", node11), ("conclusion", node54)]
def node57 : Lean.Json := Lean.Json.mkObj [("id", node0), ("rule", node1), ("arguments", node55), ("theorem", node56)]
def node58 : Lean.Json := Lean.toJson (132207 : Nat)
def node59 : Lean.Json := Lean.Json.str "O"
def node60 : Lean.Json := Lean.Json.arr #[node7, node59]
def node61 : Lean.Json := Lean.Json.arr #[node60, node12]
def node62 : Lean.Json := Lean.Json.arr #[node5, node6, node61]
def node63 : Lean.Json := Lean.Json.arr #[node62, node62]
def node64 : Lean.Json := Lean.Json.arr #[node5, node6, node63]
def node65 : Lean.Json := Lean.Json.arr #[node62, node64]
def node66 : Lean.Json := Lean.Json.arr #[node5, node6, node65]
def node67 : Lean.Json := Lean.Json.arr #[node66, node12]
def node68 : Lean.Json := Lean.Json.arr #[node5, node6, node67]
def node69 : Lean.Json := Lean.Json.arr #[node66, node68]
def node70 : Lean.Json := Lean.Json.arr #[node5, node6, node69]
def node71 : Lean.Json := Lean.Json.arr #[node3, node4, node70]
def node72 : Lean.Json := Lean.Json.str "tc_parallel_present"
def node73 : Lean.Json := Lean.Json.arr #[node3, node72, node66]
def node74 : Lean.Json := Lean.Json.arr #[node2, node71, node73]
def node75 : Lean.Json := Lean.Json.arr #[node7, node30, node62]
def node76 : Lean.Json := Lean.Json.arr #[node7, node32, node62]
def node77 : Lean.Json := Lean.Json.str "occ"
def node78 : Lean.Json := Lean.Json.arr #[node7, node77, node60]
def node79 : Lean.Json := Lean.Json.arr #[node2, node75, node78]
def node80 : Lean.Json := Lean.Json.arr #[node2, node43, node79]
def node81 : Lean.Json := Lean.Json.arr #[node2, node76, node78]
def node82 : Lean.Json := Lean.Json.arr #[node2, node80, node81]
def node83 : Lean.Json := Lean.Json.arr #[node29, node78, node82]
def node84 : Lean.Json := Lean.Json.arr #[node29, node76, node83]
def node85 : Lean.Json := Lean.Json.arr #[node29, node75, node84]
def node86 : Lean.Json := Lean.Json.arr #[node2, node74, node85]
def node87 : Lean.Json := Lean.Json.arr #[node86, node72, node66]
def node88 : Lean.Json := Lean.Json.mkObj [("hypotheses", node11), ("conclusion", node86)]
def node89 : Lean.Json := Lean.Json.mkObj [("id", node58), ("rule", node1), ("arguments", node87), ("theorem", node88)]

def records : List Lean.Json := [node57, node89]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.HOLParallelDefinitionData
