module

public import Mettapedia.Validation.Lean.DerivationReplay
public import Mettapedia.Validation.Lean.SharedTerms
public import Std.Data.TreeMap.Lemmas

/-!
# Graphs of proof steps

The evidence for a declaration is a few graphs. A graph is an array of steps, each of which cites lines
before it, or lines of graphs that were read earlier (`Step.earlier`). Here are the steps, and what is
kept of a graph once it was read: its steps, and what its lines say.
-/

public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.ProjectionReplay

open SharedTerms (Term)

/-- The three extra operations consume ordered, earlier proofs. A field
number never licenses a projection by itself. -/
inductive Step where
  | core (s : DerivationReplay.Step)
  | field (index structureTy receiver : Nat) (telescope : List Nat)
  | project (field value : Nat) (args : List Nat)
  | expand (element expansion : Nat)
  /-- `lit n ≡ lit n : Nat`. -/
  | natLit (n : Nat)
  /-- `lit s ≡ lit s : String`. -/
  | strLit (s : String)
  /-- `lit n ≡ Nat.zero` or `lit (k+1) ≡ Nat.succ (lit k)`, at `Nat`. -/
  | natExpand (n : Nat)
  /-- `lit s ≡ String.ofList [chars]`, at `String`. -/
  | strExpand (s : String)
  /-- `op (lit m) (lit n) ≡ v`, `v` computed here. A well-founded operation names the
  family node that licenses it. -/
  | natOp (op : String) (args : List Nat) (family : Option Nat)
  /-- A family of a well-founded operation or of a Boolean helper, proved from the
  role nodes named by its keys. -/
  | family (kind : String) (name : Option Lean.Name) (roles : List (String × Nat))
  /-- What the line `line` of the earlier graph `graph` says, read at the scope without its `k`
  innermost entries. Graphs are numbered from zero, in the order in which they are read. -/
  | earlier (k graph line : Nat)

/-- The lines that a step of the core calculus or a projection rests on at its own scope, each with the
number of variables that are bound there. A weakening rests on a line of another scope, and so does a
function at several arguments. -/
def Step.premises : Step → List (Nat × Nat)
  | .core (.symm i) | .core (.eta i) => [(0, i)]
  | .core (.trans i j) | .core (.app i j) | .core (.conv i j) | .expand i j => [(0, i), (0, j)]
  | .core (.lam i j) | .core (.pi i j) => [(0, i), (1, j)]
  | .core (.beta i j) => [(1, i), (0, j)]
  | .core (.proofIrrel i j k) => [(0, i), (0, j), (0, k)]
  | .field _ i j refs => (i :: j :: refs).map (0, ·)
  | .project i j args => (i :: j :: args).map (0, ·)
  | _ => []

/-- What a line of a graph says: `left ≡ right : type` in the scope `scope`. -/
structure Judgment where
  scope : List Term
  left : Term
  right : Term
  type : Term

/-- A graph that was read at `levels` universe parameters. A line that is a family has no judgment. -/
structure Graph where
  levels : Nat
  steps : Array Step
  lines : Array (Option Judgment)

/-- The graphs that were read, by number. -/
abbrev Graphs := Std.TreeMap Nat Graph

/-- The place and the step behind an earlier line. A line that only cites another one leads to that, in
a graph before its own, so `g + 1` steps are enough. -/
def Graphs.origin (graphs : Graphs) : (fuel g j : Nat) → Option (Nat × Nat × Step)
  | 0, _, _ => none
  | fuel + 1, g, j => do
    match ← (← graphs[g]?).steps[j]? with
    | .earlier _ g j => graphs.origin fuel g j
    | step => some (g, j, step)

/-- Forget the oldest graphs, from the number `first` on, until at most `limit` of their `lines` lines
are left. `fuel` is the number of graphs. The result is what is left, its first number and its lines. -/
def Graphs.forget (limit : Nat) : (graphs : Graphs) → (fuel first lines : Nat) → Graphs × Nat × Nat
  | graphs, 0, first, lines => (graphs, first, lines)
  | graphs, fuel + 1, first, lines =>
    if lines ≤ limit then (graphs, first, lines)
    else
      let size := (graphs[first]?.map fun graph => graph.lines.size).getD 0
      forget limit (graphs.erase first) fuel (first + 1) (lines - size)

/-- The scan can remove only the consecutive indices it visits, even
if the line count is larger than the total size of those graphs. -/
theorem Graphs.forget_after (limit fuel : Nat) (graphs : Graphs) (first lines g : Nat)
    (later : first + fuel ≤ g) :
    (graphs.forget limit fuel first lines).1[g]? = graphs[g]? := by
  induction fuel generalizing graphs first lines with
  | zero => rfl
  | succ fuel ih =>
    rw [Graphs.forget]
    split
    · rfl
    · rw [ih _ _ _ (by omega), Std.TreeMap.getElem?_erase]
      split
      · rename_i eq
        simp at eq
        omega
      · rfl

theorem Graphs.forget_kept {limit fuel : Nat} : ∀ {graphs : Graphs} {first lines g : Nat} {graph : Graph},
    (graphs.forget limit fuel first lines).1[g]? = some graph → graphs[g]? = some graph := by
  induction fuel with
  | zero => intro _ _ _ _ _ found; exact found
  | succ fuel ih =>
    intro graphs first lines g graph found
    unfold Graphs.forget at found
    split at found
    · exact found
    · have := ih found
      rw [Std.TreeMap.getElem?_erase] at this
      split at this
      · cases this
      · exact this

end Mettapedia.Validation.Lean.ProjectionReplay
