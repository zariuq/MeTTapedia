module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.ProofsByCases
public meta import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.ProofsByCases
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.WrittenValues
public meta import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.WrittenValues
public import Std.Data.HashMap
public meta import Std.Data.HashMap

/-!
# Proofs by cases as texts

A proof (`Reasoning.Proof`) has the values of all unknowns at every step. Most of them follow from what is to be shown
and from the rest of the proof. This file reads proofs in which such values are left out. Nothing is claimed about the
reader. What it finds is a proof with all values, and that is checked (`Proof.proves`).

A proof is written as a step with the proofs of what the step leaves, in brackets.

* `(Trans p q)`: the clause with this name, with a proof of each premise.
* `#3`: the premise of the state at the place 3. If it has hypotheses, then `(#3 p q)`, with a proof of each.
* `(first p q)`: what `p` shows is a further premise for `q`. If this is not seen from `p`, then it is written as the
  judgment `j` in `(first j p q)`.
* `(cases 3 p q)`: the clauses by which the premise at the place 3 can hold, with a proof of each case that is possible.
  `(induction 3 p q)` has the hypotheses of the induction as further premises.
* `(same 3 p)`: the two terms of the premise at the place 3 are the same. `(never 3)`: this premise does not hold.
* `(more 1 t 1 h p)`: one more unknown, the term `t` for it, and one hypothesis `h` about it.
* `(Trans 1= t p q)`: the value of the unknown 1 of the clause is `t`. This is written where it does not follow.

`proofs% S from t` stands for the proofs in the texts `t`.

A term or a judgment is written as its name with its fields, in brackets. A number is an unknown of the state, and
`(4 t)` is the unknown 4 at `t`. A variable that is bound is `x0`, `x1` and so on, the last one first. `(fun t)` is a
function whose variable is `x0` in `t`.
-/

public meta section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CodedDerivations

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Term Fields mapHeads)
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme

namespace Values
open Lean
deriving instance ToExpr for ProofStep
deriving instance ToExpr for Reasoning.Proof, Reasoning.Proofs
end Values

namespace ProofTexts

instance : Inhabited SchemeTree := ⟨.idx 0⟩

/-! ## Words in brackets -/

inductive Phrase where
  | word (w : String)
  | group (parts : List Phrase)
  deriving Inhabited

/-- The words of a text. A bracket is a word. -/
def wordsOf (text : String) : List String :=
  (((text.replace "(" " ( ").replace ")" " ) ").replace "\n" " ").splitOn " " |>.filter (· ≠ "")

/-- The phrases up to the next closing bracket, and the words behind it. -/
partial def phrases : List String → List Phrase × List String
  | [] => ([], [])
  | ")" :: rest => ([], rest)
  | "(" :: rest =>
      let (inside, rest) := phrases rest
      let (others, rest) := phrases rest
      (.group inside :: others, rest)
  | w :: rest =>
      let (others, rest) := phrases rest
      (.word w :: others, rest)

/-- The first word of a phrase and what follows it. -/
def Phrase.split : Phrase → String × List Phrase
  | .word w => (w, [])
  | .group (.word w :: parts) => (w, parts)
  | .group _ => ("", [])

/-- A phrase as it is written. -/
partial def Phrase.text : Phrase → String
  | .word w => w
  | .group parts => "(" ++ " ".intercalate (parts.map Phrase.text) ++ ")"

/-! ## Terms -/

/-- What a text speaks of: the checker with its operations, judgments and clauses, each with its name. -/
structure Subject where
  reasoning : Reasoning
  operations : Std.HashMap String Nat
  judgments : Std.HashMap String Nat
  names : Std.HashMap String Nat
  clauses : Array InferenceCode

/-- The places of the names in a list. -/
def placesOf (names : List String) : Std.HashMap String Nat := .ofList names.zipIdx

def subject (R : Reasoning) (operations judgments names : List String) (clauses : List InferenceCode) : Subject :=
  ⟨R, placesOf operations, placesOf judgments, placesOf names, clauses.toArray⟩

/-- The head with this name, for a term of the sort `q`. -/
def Subject.head (S : Subject) (w : String) (q : SortCode) : Option (HeadCode ⊕ Nat) :=
  if w.isNat then w.toNat?.map .inr
  else if w == "fun" then match q with
    | .arrow a b => some (.inl (.lambda a b))
    | _ => none
  else match S.operations[w]?, S.judgments[w]? with
    | some i, _ => some (.inl (.operation i []))
    | none, some i => some (.inl (.judgment i []))
    | none, none => none

/-- Reads a term of the sort `q` over the unknowns `us`. -/
partial def Subject.term (S : Subject) (us : List Arity) (q : SortCode) (p : Phrase) : Option SchemeTree := do
  let (w, parts) := p.split
  if w.startsWith "x" && (w.drop 1).isNat && parts.isEmpty then return .idx (← (w.drop 1).toNat?)
  let h ← S.head w q
  let arities ← match h with
    | .inl (.lambda a b) => some [([a], b)]
    | .inl h => (S.reasoning.arity h).map (·.1)
    | .inr n => (us[n]?).map fun a => a.1.map fun q => (([] : List SortCode), q)
  if arities.length ≠ parts.length then none
  let fields ← (arities.zip parts).mapM fun (a, p) => return (a.1.length, ← S.term us a.2 p)
  return .node h (fields.foldr (fun (n, t) rest => .cons n t rest) .nil)

/-- The sort of a term over the unknowns `us`. -/
def Subject.sortOf (S : Subject) (us : List Arity) : SchemeTree → Option SortCode
  | .node (.inl (.lambda a b)) _ => some (.arrow a b)
  | .node (.inl h) _ => (S.reasoning.arity h).map (·.2)
  | .node (.inr n) _ => (us[n]?).map (·.2)
  | .idx _ => none

/-! ## The values that follow -/

/-- For the equations of a step the unknowns of the state are constants, and those of the step are numbered from 0. -/
def constant (n : Nat) : HeadCode ⊕ Nat → HeadCode ⊕ Nat
  | .inr i => if i < n then .inl (.unknown i) else .inr (i - n)
  | h => h

/-- The unknowns of the state again. -/
def unknown : HeadCode ⊕ Nat → HeadCode ⊕ Nat
  | .inl (.unknown i) => .inr i
  | h => h

mutual
/-- Whether a scheme has no unknowns. -/
partial def isKnown : SchemeTree → Bool
  | .idx _ => true
  | .node (.inr _) _ => false
  | .node (.inl _) fields => areKnown fields

partial def areKnown : Fields (HeadCode ⊕ Nat) → Bool
  | .nil => true
  | .cons _ t rest => isKnown t && areKnown rest
end

/-- The values of the unknowns `vs` that follow from equations over the unknowns of the state and `vs`, which are
numbered behind those of the state. -/
def Subject.solved (S : Subject) (g : InferenceCode) (vs : List Arity) (es : List Equation) :
    List (Option SchemeTree) :=
  let arity : HeadCode → Option (List Arity × SortCode)
    | .unknown i => (g.unknowns[i]?).map fun a => (a.1.map fun q => ([], q), a.2)
    | h => S.reasoning.arity h
  let change := mapHeads (constant g.unknowns.length)
  match solve arity vs 1000 (es.map fun e => ⟨e.depth, change e.left, change e.right⟩) [] (itself vs) with
  | none => vs.map fun _ => none
  | some s => (List.range vs.length).map fun i => if isKnown (s i) then some (mapHeads unknown (s i)) else none

/-- The values that are written before the parts: `1= t`. -/
partial def Subject.written (S : Subject) (us vs : List Arity) :
    List Phrase → List (Nat × SchemeTree) × List Phrase
  | .word w :: p :: rest =>
      if !w.endsWith "=" then ([], .word w :: p :: rest) else
        let (others, rest) := S.written us vs rest
        match do
          let i ← (w.dropEnd 1).toNat?
          let a ← vs[i]?
          return (i, ← S.term us a.2 p) with
        | some value => (value :: others, rest)
        | none => (others, rest)
  | ps => ([], ps)

/-- What a step uses: a premise of the state or a clause. Its unknowns are numbered behind those of the state. -/
structure Used where
  unknowns : List Arity
  premises : List PremiseCode
  conclusion : SchemeTree
  step : List SchemeTree → ProofStep

/-- What the step with this first word uses. -/
def Subject.used (S : Subject) (g : InferenceCode) (w : String) : Option Used :=
  let n := g.unknowns.length
  if w.startsWith "#" then do
    let k ← (w.drop 1).toNat?
    let p ← g.premises[k]?
    let b := p.binders.length
    return ⟨plainArities p.binders, p.hypotheses.map fun h => plainPremise (opened n b h), opened n b p.judgment,
      .given k⟩
  else do
    let i ← S.names[w]?
    let c ← S.clauses[i]?
    return ⟨c.unknowns, c.premises.map (·.renumbered n), renumbered n c.conclusion, .clause i⟩

/-- An equation for each value that is written. -/
def Used.given (u : Used) (g : InferenceCode) (values : List (Nat × SchemeTree)) : List Equation :=
  values.map fun (i, t) =>
    ⟨((u.unknowns[i]?).map (·.1.length)).getD 0, itself (g.unknowns ++ u.unknowns) (g.unknowns.length + i), t⟩

/-- Whether this is the first word of a step that uses no premise and no clause. -/
def isOther (w : String) : Bool := ["first", "cases", "induction", "same", "never", "more"].contains w

mutual
/-- **What a proof shows**, if this is seen without knowing it. -/
partial def Subject.shows (S : Subject) (g : InferenceCode) (p : Phrase) : Option SchemeTree := do
  let (w, parts) := p.split
  if w == "first" then
    let (j, parts) ← S.first g parts
    S.shows { g with premises := g.premises ++ [plainPremise j] } (← parts[1]?)
  else if isOther w then none
  else
    let u ← S.used g w
    let (values, parts) := S.written g.unknowns u.unknowns parts
    let found ← (S.solved g u.unknowns (u.given g values ++ S.partsShow g u parts)).mapM id
    let n := g.unknowns.length
    return fill Sum.inl (fun i => if i < n then itself g.unknowns i else valueOf found (i - n)) 0 u.conclusion

/-- What is shown first, with a proof of it and what follows from it. -/
partial def Subject.first (S : Subject) (g : InferenceCode) : List Phrase → Option (SchemeTree × List Phrase)
  | [p, q] => return (← S.shows g p, [p, q])
  | [j, p, q] => return (← S.term g.unknowns stated j, [p, q])
  | _ => none

/-- What the parts of a proof show, as equations with the premises of what is used. -/
partial def Subject.partsShow (S : Subject) (g : InferenceCode) (u : Used) (parts : List Phrase) : List Equation :=
  (u.premises.zip parts).filterMap fun (p, part) =>
    if !p.binders.isEmpty || !p.hypotheses.isEmpty then none else (S.shows g part).map (⟨0, p.judgment, ·⟩)
end

/-- The values for a step, as far as they follow from what is written, from what is to be shown, and from the parts of
the proof. -/
def Subject.values (S : Subject) (g : InferenceCode) (u : Used) (written : List (Nat × SchemeTree))
    (parts : List Phrase) : List (Option SchemeTree) :=
  let equations := u.given g written ++ [⟨0, u.conclusion, g.conclusion⟩]
  let found := S.solved g u.unknowns equations
  if found.all (·.isSome) then found else S.solved g u.unknowns (equations ++ S.partsShow g u parts)

/-! ## Proofs -/

/-- The known clauses. -/
def Subject.known (S : Subject) (i : Nat) : Option InferenceCode := S.clauses[i]?

/-- A number. -/
def Phrase.number : Phrase → Option Nat
  | .word w => w.toNat?
  | .group _ => none

/-- The first step of a proof of the state `g`, with all its values, and the proofs of what it leaves. -/
def Subject.step (S : Subject) (g : InferenceCode) (p : Phrase) : Option (ProofStep × List Phrase) := do
  match p.split with
  | ("first", parts) => do
      let (j, parts) ← S.first g parts
      return (.cut (plainPremise j), parts)
  | ("cases", k :: parts) => return (.cases (← k.number), parts)
  | ("induction", k :: parts) => return (.induction (← k.number), parts)
  | ("same", k :: parts) => return (.identify (← k.number), parts)
  | ("never", k :: parts) => return (.absurd (← k.number), parts)
  | ("more", n :: rest) => do
      let n ← n.number
      let values ← (rest.take n).mapM (S.term g.unknowns (.variable 0))
      let sorts ← values.mapM (S.sortOf g.unknowns)
      let m :: rest := rest.drop n | none
      let m ← m.number
      return (.extend sorts (← (rest.take m).mapM (S.term g.unknowns stated)) values, rest.drop m)
  | (w, parts) => do
      let u ← S.used g w
      let (values, parts) := S.written g.unknowns u.unknowns parts
      return (u.step (← (S.values g u values parts).mapM id), parts)

/-- **Reads a proof of a state**, or says which step is not read. -/
partial def Subject.proof (S : Subject) (g : InferenceCode) (p : Phrase) : Except String Reasoning.Proof := do
  let some (step, parts) := S.step g p | throw s!"no such step: {p.text}"
  let some states := S.reasoning.asked S.known g step | throw s!"a step that does not fit: {p.text}"
  if states.length ≠ parts.length then throw s!"{states.length} parts are asked: {p.text}"
  let proofs ← (states.zip parts).mapM fun (g, p) => S.proof g p
  return .step step (proofs.foldr .cons .nil)

/-- The entries of a text. Each begins on a new line with a name and a colon, and goes on in lines that begin with a
space. -/
def entries (text : String) : List (String × String) :=
  let joined := (text.splitOn "\n").foldl (init := ([] : List String)) fun done line =>
    if line.isEmpty then done else if line.startsWith " " then match done with
      | last :: others => (last ++ line) :: others
      | [] => []
    else line :: done
  joined.reverse.map fun entry =>
    let name := ((entry.splitOn ":").head?).getD ""
    (name, (entry.drop (name.length + 1)).toString)

/-- **Reads the proof of a clause.** -/
def Subject.proofOf (S : Subject) (name text : String) : Except String (Nat × Reasoning.Proof) := do
  let some i := S.names[name]? | throw s!"no clause {name}"
  let some c := S.clauses[i]? | throw s!"no clause {name}"
  let some p := (phrases (wordsOf text)).1.head? | throw s!"no proof of {name}"
  match S.proof c p with
  | .ok p => return (i, p)
  | .error message => throw s!"{name}: {message}"

/-- **Reads proofs of clauses**, each with the place of the clause. What is not read comes first. -/
def Subject.proofs (S : Subject) (texts : List String) : List String × List (Nat × Reasoning.Proof) :=
  (texts.flatMap entries).foldr (init := ([], [])) fun (name, text) (failed, found) =>
    match S.proofOf name text with
    | .ok p => (failed, p :: found)
    | .error message => (message :: failed, found)

open Lean Elab in
/-- `proofs% S from t` stands for the proofs in the texts `t`, written out, each with the place of its clause. The
subject `S` says what the names mean (`ProofTexts.subject`). A proof that is not read is an error. -/
elab "proofs% " subject:term:max " from " texts:term:max : term => do
  let subject ← Term.elabTermEnsuringType subject (some (mkConst ``Subject))
  let texts ← Term.elabTermEnsuringType texts (some (toTypeExpr (List String)))
  Term.synthesizeSyntheticMVarsNoPostponing
  let S ← unsafe Meta.evalExpr Subject (mkConst ``Subject) (← instantiateMVars subject) (checkMeta := false)
  let texts ← unsafe Meta.evalExpr (List String) (toTypeExpr (List String)) (← instantiateMVars texts)
    (checkMeta := false)
  match S.proofs texts with
  | ([], found) => return toExpr found
  | (failed, _) => throwError ("\n".intercalate failed)

end ProofTexts
end Mettapedia.GSLT.Compilation.Correctness.CodedDerivations

end
