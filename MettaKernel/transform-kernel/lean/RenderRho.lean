import Mettapedia.Logic.TierZero.Adequacy.RhoPresWorlds

/-!
# The rho worlds: certificates of runs of rho programs, printed for the running kernel

Classification: derived (every world and verdict is computed from the Lean definitions of
`Mettapedia.Logic.TierZero.Adequacy.Rho`); `readProcess` is an untrusted source adapter (it reads
mrho, the MeTTa syntax of CeTTa's rho calculus; a wrong reading yields a certificate about another
program, which its claim states).

Run from the Mettapedia Lean root with the manifest of `tools/rho_programs.sh`:

    lake env lean --run RenderRho.lean MANIFEST > RenderRho.out

For each program of the manifest that is closed and sealed (no binder reaches into a quotation),
it prints a world in the format of `RenderWorlds.lean` (`world`, `A`, `W`, `accepted`, `rules`):
the admissions of `rhoRules`, then the claim `run`, a certificate that the program runs to the
residual the reference interpreter printed, and three mutations of it, `run-wrong-residual`
(the same derivation claimed for another residual), `run-reversed-kids` (one node's children in
reverse order) and `run-truncated` (the root's node removed). The verdicts are `runWorld`'s.
Then the world `rho-hand` (`Certificates.handClaims`) and the presentation alone
(`presentation rho`). Lines starting with `#` report what was read and measured.
-/

open Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.Logic.TierZero.Adequacy.Rho
open Mettapedia.Logic.TierZero.Adequacy.Rho.Certificates
open Mettapedia.GSLT.Contracts.PaperRho

/-! ## Reading mrho -/

/-- An S-expression. -/
inductive SExp where
  | atom (s : String)
  | list (xs : List SExp)

/-- The words of a text: parentheses, and the runs of other characters between spaces. -/
def tokens (s : String) : List String :=
  let flush (acc : List String) (cur : List Char) : List String :=
    if cur.isEmpty then acc else String.ofList cur.reverse :: acc
  let step (st : List String × List Char) (c : Char) : List String × List Char :=
    if c == '(' || c == ')' then ((toString c) :: flush st.1 st.2, [])
    else if c == ' ' || c == '\n' || c == '\t' || c == '\r' then (flush st.1 st.2, [])
    else (st.1, c :: st.2)
  let r := s.toList.foldl step ([], [])
  (flush r.1 r.2).reverse

mutual

partial def parseSExp : List String → Option (SExp × List String)
  | "(" :: rest => parseList rest []
  | ")" :: _ => none
  | w :: rest => some (.atom w, rest)
  | [] => none

partial def parseList : List String → List SExp → Option (SExp × List String)
  | ")" :: rest, acc => some (.list acc.reverse, rest)
  | ts, acc =>
      match parseSExp ts with
      | some (e, rest) => parseList rest (e :: acc)
      | none => none

end

/-- `P₁ | (P₂ | …)`. -/
def parFold : List Process → Process
  | [] => .zero
  | [p] => p
  | p :: ps => .par p (parFold ps)

mutual

/-- A name: a variable bound by an enclosing receive (innermost first in `env`), or a quotation. -/
partial def readName (env : List String) : SExp → Except String Name
  | .atom v =>
      if v.startsWith "$" then
        match env.findIdx? (· == v) with
        | some i => .ok (.bound i)
        | none => .error s!"free name {v}"
      else .error s!"not a name: {v}"
  | .list [.atom "rho:quote", p] => (readProcess env p).map .quote
  | _ => .error "not a name"

/-- A process of the paper's syntax. -/
partial def readProcess (env : List String) : SExp → Except String Process
  | .atom "rho:nil" => .ok .zero
  | .list (.atom "rho:par" :: ps) => do
      let qs ← ps.mapM (readProcess env)
      pure (parFold qs)
  | .list [.atom "rho:send", x, p] => do
      let n ← readName env x
      let q ← readProcess env p
      pure (.send n q)
  | .list [.atom "rho:recv", x, .atom v, p] => do
      let n ← readName env x
      let q ← readProcess (v :: env) p
      pure (.receive n q)
  | .list [.atom "rho:drop", x] => (readName env x).map .drop
  | _ => .error "not a process"

end

/-- Read one mrho process. -/
def readText (s : String) : Except String Process :=
  match parseSExp (tokens s) with
  | some (e, []) => readProcess [] e
  | _ => .error "not one expression"

/-! ## Printing -/

/-- A list of names as one parenthesized line. -/
def namesLine (xs : List String) : String := "(" ++ " ".intercalate xs ++ ")"

/-- One world: its messages, then what Lean's kernel decides. -/
def printWorld (name : String) (w : World String) : IO (List String) := do
  IO.println s!"world {name}"
  for m in w.A do IO.println s!"A {m.render}"
  for c in w.W do IO.println s!"W {c.render}"
  let done := runWorld 100000 w
  IO.println s!"accepted {namesLine done.T}"
  IO.println s!"rules {namesLine (done.L.rules.map Prod.fst)}"
  return done.T

/-- The world name of a program: its manifest name with `.` as `-`. -/
def worldName (name : String) : String := "rho-" ++ name.replace "." "-"

/-! ## The programs -/

structure Tally where
  read : ℕ := 0
  skipped : ℕ := 0
  certified : ℕ := 0
  uncertified : ℕ := 0
  accepted : ℕ := 0
  refused : ℕ := 0
  unexpected : ℕ := 0
  nodes : ℕ := 0
  cong : ℕ := 0

def program (t : Tally) (line : String) : IO Tally := do
  match line.splitOn "\t" with
  | [name, mode, steps, src, res] =>
      let t := { t with read := t.read + 1 }
      match readText src, readText res with
      | .ok p, .ok r =>
          if !(sealedP 0 p && sealedP 0 r) then
            IO.println s!"# skip {name}: a bound name inside a quotation (not sealed)"
            return { t with skipped := t.skipped + 1 }
          let exact := mode == "limit"
          let fuel := if exact then steps.toNat! else 16
          match runCert r exact fuel p with
          | none =>
              IO.println s!"# uncertified {name}: no run to the printed residual found"
              return { t with uncertified := t.uncertified + 1 }
          | some c =>
              let genuine := runClaim "run" p r c
              let claims := [genuine, wrongResidual p r genuine] ++ (reversedKids genuine).toList ++
                [truncated genuine]
              let acc ← printWorld (worldName name) (rhoWorld claims)
              let (n, k) := c.nodes
              let ok := acc == ["run"]
              IO.println s!"# certified {name} mode {mode} nodes {n} congruence {k} accepted {namesLine acc} {if ok then "as-intended" else "UNEXPECTED"}"
              return { t with certified := t.certified + 1, accepted := t.accepted + acc.length,
                              refused := t.refused + (claims.length - acc.length),
                              unexpected := t.unexpected + (if ok then 0 else 1),
                              nodes := t.nodes + n, cong := t.cong + k }
      | .error e, _ | _, .error e =>
          IO.println s!"# skip {name}: {e}"
          return { t with read := t.read, skipped := t.skipped + 1 }
  | _ => return t

def main (args : List String) : IO Unit := do
  let manifest ← match args with
    | [m] => pure m
    | _ => throw (IO.userError "usage: RenderRho.lean MANIFEST")
  let text ← IO.FS.readFile manifest
  let mut t : Tally := {}
  for line in text.splitOn "\n" do
    if line.startsWith "#" || line.isEmpty then
      if line.startsWith "# skip" then
        IO.println s!"# skip {(line.drop 7).toString}: the reference interpreter refuses it"
        t := { t with skipped := t.skipped + 1 }
      continue
    t ← program t line
  let hand ← printWorld "rho-hand" (rhoWorld handClaims)
  let handOk := hand == ["core-comm", "swapped-redex"]
  IO.println s!"# hand accepted {namesLine hand} of {handClaims.length} {if handOk then "as-intended" else "UNEXPECTED"}"
  IO.println s!"# programs read {t.read}, skipped {t.skipped}, certified {t.certified}, uncertified {t.uncertified}"
  IO.println s!"# program claims accepted {t.accepted}, refused {t.refused}, unexpected worlds {t.unexpected}"
  IO.println s!"# nodes {t.nodes}, congruence and name nodes {t.cong}"
  IO.println "presentation rho"
  for m in admissions do IO.println s!"A {m.render}"
  IO.println "end"
