module

public import Mettapedia.Validation.Lean.ProjectionGraph
public import Mettapedia.Languages.Lean.Spec.TelescopeBeta

/-!
# One proof for all occurrences of a `let`

Every occurrence of `let x : T := v in b` in a declaration makes a claim: `v : T` in the scope of that
occurrence. Where an expression is shared, its claims repeat, in scopes that differ in entries which the
`let` does not mention.

So a packet may prove a claim once, as a closed function: `fun (X₁ : A₁) .. (Xₙ : Aₙ) => v`, over the
variables that `v` and `T` mention and those that the types of these mention. Here the proof at an
occurrence is made from that: the function, cited from its graph, is applied to the variables of the
occurrence (`Step.betas`), and `v ≡ v : T` follows by symmetry and transitivity.

Nothing here is trusted. The reader reads the graph of every occurrence at its scope.
-/

public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.ClosedLets

open Mettapedia.Languages.Lean.Spec (Expr)
open ProjectionReplay (Step Judgment Graphs)

/-- The variables of its scope that a term mentions below `bound` binders, as a bit mask over their
indices. -/
def mentions : Expr → (bound : Nat := 0) → Nat
  | .bvar i, bound => if i < bound then 0 else 1 <<< (i - bound)
  | .sort _, _ | .const _ _, _ | .lit _, _ => 0
  | .app f a, bound => mentions f bound ||| mentions a bound
  | .lam A b, bound | .forallE A b, bound => mentions A bound ||| mentions b (bound + 1)
  | .letE A v b, bound => mentions A bound ||| mentions v bound ||| mentions b (bound + 1)
  | .proj _ _ s, bound => mentions s bound

/-- Those variables and the ones that their types mention. The type of a variable mentions outer ones
only, so one pass over the scope is enough. `i` is the index of the first entry. -/
def needed : (scope : List Expr) → (mask : Nat) → (i : Nat := 0) → Nat
  | [], mask, _ => mask
  | A :: Γ, mask, i =>
    needed Γ (if mask.testBit i then mask ||| (mentions A <<< (i + 1)) else mask) (i + 1)

/-- A term of the scope `n` entries further out, read in the scope that has the variables `vars` only. -/
def renamed (vars : List Nat) (length n : Nat) (e : Expr) : Expr :=
  e.substAll ((List.range (length - n)).map fun i => .bvar (vars.idxOf (n + i))) 0

/-- `value : type`, in a scope of its own. -/
structure Claim where
  scope : List Expr
  value : Expr
  type : Expr
  deriving BEq

def claimed (judgment : Judgment) : Claim :=
  ⟨judgment.scope.map (·.expr), judgment.left.expr, judgment.type.expr⟩

private def mix (a b : Nat) : Nat := (a * 16777619 + b) % 2147483647

/-- A number that equal terms have in common. Names are left out of it. -/
def fingerprint : Expr → Nat
  | .bvar i => mix 2 i
  | .sort _ => 3
  | .const _ ls => mix 5 ls.length
  | .lit _ => 7
  | .app f a => mix (mix 11 (fingerprint f)) (fingerprint a)
  | .lam A b => mix (mix 13 (fingerprint A)) (fingerprint b)
  | .forallE A b => mix (mix 17 (fingerprint A)) (fingerprint b)
  | .letE A v b => mix (mix (mix 19 (fingerprint A)) (fingerprint v)) (fingerprint b)
  | .proj _ i s => mix (mix 23 i) (fingerprint s)

def Claim.fingerprint (c : Claim) : Nat :=
  c.scope.foldl (fun n A => mix n (ClosedLets.fingerprint A))
    (mix (ClosedLets.fingerprint c.value) (ClosedLets.fingerprint c.type))

/-- The claim of an occurrence `Γ ⊢ v : T`, with its variables, the innermost first. -/
def claim (Γ : List Expr) (v T : Expr) : List Nat × Claim :=
  let mask := needed Γ (mentions v ||| mentions T)
  let vars := (List.range Γ.length).filter mask.testBit
  let scope := (vars.tails.zip vars).map fun (inner, x) =>
    renamed inner.tail Γ.length (x + 1) (Γ.getD x (.bvar 0))
  (vars, ⟨scope, renamed vars Γ.length 0 v, renamed vars Γ.length 0 T⟩)

/-- A function taken apart: its body, as it was read below its domains, with the lines of both. A line
is given by its graph and its place there. -/
structure Body where
  domains : List (Nat × Nat)
  line : Nat × Nat
  claim : Claim
  /-- The claim's. Many claims differ only deep inside. -/
  fingerprint : Nat

/-- The functions that a line derives: the term itself, as one of no arguments, and the body of every
`fun` at its head. -/
def bodies (graphs : Graphs) (domains : List (Nat × Nat)) : Expr → (g j : Nat) → List Body
  | term, g, j => Id.run do
    let some (some judgment) := (graphs[g]?.bind (·.lines[j]?)) | return []
    let whole : Body := ⟨domains.reverse, (g, j), claimed judgment, (claimed judgment).fingerprint⟩
    let .lam _ body := term | return [whole]
    let some (g, _, .core (.lam domain j)) := graphs.origin (g + 1) g j | return [whole]
    return whole :: bodies graphs ((g, domain) :: domains) body g j

/-- The proof at an occurrence with the scope length `length`, from the function `f` at `vars`. -/
def occurrence (length : Nat) (f : Body) (vars : List Nat) : Array Step :=
  let n := vars.length
  if n = 0 then #[.earlier length f.line.1 f.line.2]
  else
    let parts := (f.domains ++ [f.line]).map fun (g, j) => Step.earlier 0 g j
    let arguments := vars.reverse.map fun i => Step.core (.var i)
    let reduced := 2 * n + 1
    (parts ++ arguments).toArray ++
      #[Step.core (.betas length (List.range n) n ((List.range n).map (n + 1 + ·))),
        Step.core (.symm reduced), Step.core (.trans (reduced + 1) reduced)]

/-- The functions that the last line of a graph derives. -/
def functions (graphs : Graphs) (g : Nat) : List Body :=
  match graphs[g]?.bind (·.lines.back?) with
  | some (some judgment) =>
    bodies graphs [] judgment.left.expr g ((graphs[g]?.map (·.lines.size)).getD 0 - 1)
  | _ => []

/-- Can the graph be read at the empty scope? Then it reads no variable that it does not bind, and
neither a weakening nor the scope of an earlier line asks for an entry from outside. The number of
entries that a line needs is found from those of its premises. -/
def isClosed (graphs : Graphs) (graph : Array Step) : Bool :=
  let needs := graph.foldl (init := #[]) fun needs step =>
    let of (refs : List (Nat × Nat)) : Nat :=
      refs.foldl (fun n (bound, line) => max n (needs.getD line 0 - bound)) 0
    needs.push <| match step with
      | .core (.var i) => i + 1
      | .core (.weak k i) => k + of [(0, i)]
      | .earlier k g j =>
        match graphs[g]?.bind (·.lines[j]?) with
        | some (some judgment) => k + judgment.scope.length
        | _ => k
      | .core (.betas k domains body args) =>
        max (k + of ((domains ++ [body]).zipIdx.map Prod.swap)) (of (args.map (0, ·)))
      | step => of step.premises
  needs.back? == some 0

/-- The proof at the occurrence `Γ ⊢ v : T` from the functions that were proved, if one of them is its
claim. -/
def proofAt (functions : List Body) (Γ : List Expr) (v T : Expr) : Option (Array Step) := do
  let (vars, claim) := claim Γ v T
  let fingerprint := claim.fingerprint
  let f ← functions.find? fun f => f.fingerprint == fingerprint && f.claim == claim
  return occurrence Γ.length f vars

end Mettapedia.Validation.Lean.ClosedLets
