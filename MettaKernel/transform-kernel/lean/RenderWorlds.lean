import Mettapedia.Logic.TierZero.LogicalFramework.Examples
import Mettapedia.Logic.TierZero.Adequacy.HOLWorlds

/-!
# Messages and verdicts of the LogicalFramework test worlds, printed for the running kernel

Classification: derived (the output is computed from the Lean definitions; nothing here is
checked by hand).

For every world this prints, one item a line:

* `world NAME`
* `A MESSAGE`: an admission, as `Admission.render` writes it;
* `W MESSAGE`: a claim, as `Claim.render` writes it;
* `accepted (ID ...)`: the accepted board `(runWorld 10000 w).T`, computed by Lean;
* `rules (NAME ...)`: the names of the rules on the board after the run.

It also prints the presentation `holRules` alone (`presentation hol`), as admissions.
-/

open Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.Logic.TierZero.LogicalFramework.Examples
open Mettapedia.Logic.TierZero.Adequacy.HOL
open Mettapedia.Logic.TierZero.Adequacy.HOL.Controls

/-! ## Three more worlds

The worlds of `LogicalFramework.Examples` and `Adequacy.HOLWorlds` never reach a `dv` premise that holds, a
dummy with its local and local distinct pair, or a claim that waits for a rule.  These do; their
verdicts are computed by `runWorld` like the others. -/

/-- `(wff (ok x))` from `(set x)`, `(set y)` and `(dv x y)`. -/
def okRule : Admission String :=
  .rule "ok" ⟨2, [.judg (J "set" [pv 0]), .judg (J "set" [pv 1]), .dv (pv 0) (pv 1)],
    J "wff" [ap "ok" [pv 0]]⟩

/-- `dv` decided by the pairs a claim declares: `declared` has the pair, `undeclared` lacks it,
`same` asks a name distinct from itself, `compound` asks it of every name of a compound term. -/
def distinct : World String := world
  [ .judgment "set" 1, .judgment "wff" 1, okRule,
    .rule "pair" ⟨2, [.judg (J "set" [pv 0]), .judg (J "set" [pv 1])], J "set" [ap "pr" [pv 0, pv 1]]⟩ ]
  [ claim "declared" 2 [.judg (J "set" [pv 0]), .judg (J "set" [pv 1]), .dv (pv 0) (pv 1)]
      (J "wff" [ap "ok" [pv 0]]) [] [(1, "ok", [.hyp 0, .hyp 1])] (.node 1),
    claim "undeclared" 2 [.judg (J "set" [pv 0]), .judg (J "set" [pv 1])]
      (J "wff" [ap "ok" [pv 0]]) [] [(1, "ok", [.hyp 0, .hyp 1])] (.node 1),
    claim "same" 1 [.judg (J "set" [pv 0]), .dv (pv 0) (pv 0)]
      (J "wff" [ap "ok" [pv 0]]) [] [(1, "ok", [.hyp 0, .hyp 0])] (.node 1),
    claim "compound" 3 [.judg (J "set" [pv 0]), .judg (J "set" [pv 1]), .judg (J "set" [pv 2]),
        .dv (pv 0) (pv 2), .dv (pv 2) (pv 1)]
      (J "wff" [ap "ok" [ap "pr" [pv 0, pv 1]]]) []
      [(1, "pair", [.hyp 0, .hyp 1]), (2, "ok", [.node 1, .hyp 2])] (.node 2),
    claim "compound-short" 3 [.judg (J "set" [pv 0]), .judg (J "set" [pv 1]), .judg (J "set" [pv 2]),
        .dv (pv 0) (pv 2)]
      (J "wff" [ap "ok" [ap "pr" [pv 0, pv 1]]]) []
      [(1, "pair", [.hyp 0, .hyp 1]), (2, "ok", [.node 1, .hyp 2])] (.node 2) ]

/-- A claim with a dummy: its local `(set d)`, and its local distinct pair. -/
def localClaim (id sort : String) (dummy : ℕ) (dvl : List (Pat × Pat)) : Claim String :=
  ⟨id, [.name], [.name], [.judg (J "set" [pv 0])], [(sort, dummy)], dvl, J "wff" [ap "ok" [pv 0]], [],
    [⟨1, "ok", [.hyp 0, .loc 0]⟩], .node 1⟩

/-- Dummies: `with-pair` declares the dummy distinct from the formal; `no-pair` does not;
`not-a-sort` gives the local a judgment that is no sort; `formal-local` names a formal. -/
def dummies : World String := world
  [ .judgment "set" 1, .judgment "wff" 1, .sort "set", .sort "nothing", okRule ]
  [ localClaim "with-pair" "set" 1 [(pv 0, pv 1)],
    localClaim "no-pair" "set" 1 [],
    localClaim "not-a-sort" "wff" 1 [(pv 0, pv 1)],
    localClaim "formal-local" "set" 0 [(pv 0, pv 1)],
    claim "use-with-pair" 0 [] (J "wff" [ap "ok" [psym "a"]]) []
      [(1, "set-a", []), (2, "with-pair", [.node 1])] (.node 2),
    claim "set-a-late" 0 [] (J "set" [psym "a"]) [] [(1, "set-a", [])] (.node 1) ]

/-- Claims that wait: `id-use` cites `id` before `id` is checked, and is checked again once `id`
is a rule; `orphan` cites a rule that never comes. -/
def waiting : World String := world hilbertRules
  [ claim "id-use" 0 [] (J "|-" [wi (psym "q") (psym "q")]) []
      [(1, "wq", []), (2, "id", [.node 1])] (.node 2),
    claim "orphan" 0 [] (J "|-" [wi (psym "q") (psym "q")]) []
      [(1, "wq", []), (2, "never", [.node 1])] (.node 2),
    claim "id" 1 [.judg (J "wff" [pv 0])] (J "|-" [wi (pv 0) (pv 0)]) [] idNodes (.node 11),
    claim "id-again" 0 [] (J "|-" [wi (psym "q") (psym "q")]) []
      [(1, "wq", []), (2, "id-use", [])] (.node 2) ]

/-- A list of names as one parenthesized line. -/
def namesLine (xs : List String) : String := "(" ++ " ".intercalate xs ++ ")"

/-- One world: its messages, then what Lean's kernel decides. -/
def printWorld (name : String) (w : World String) : IO Unit := do
  IO.println s!"world {name}"
  for m in w.A do IO.println s!"A {m.render}"
  for c in w.W do IO.println s!"W {c.render}"
  let done := runWorld 10000 w
  IO.println s!"accepted {namesLine done.T}"
  IO.println s!"rules {namesLine (done.L.rules.map Prod.fst)}"

#eval do
  printWorld "hilbert" hilbert
  printWorld "order" order
  printWorld "reserved" reserved
  printWorld "binders" binders
  printWorld "terms" terms
  printWorld "f5-honest" f5Honest
  printWorld "f5-absent" f5Absent
  printWorld "kinds" kinds
  printWorld "opaque-heads" opaqueHeads
  printWorld "capture" capture
  printWorld "sets" sets
  printWorld "forms" forms
  printWorld "each" eachWorld
  printWorld "absent-by-structure" absStructWorld
  printWorld "hol" holWorld
  printWorld "distinct" distinct
  printWorld "dummies" dummies
  printWorld "waiting" waiting
  IO.println "presentation hol"
  for m in admissions holRules do IO.println s!"A {m.render}"
  IO.println "end"
