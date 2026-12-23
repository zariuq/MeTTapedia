module

meta import Lean
public import Mettapedia.Languages.MM0.LeanLogic.SpecTables
public meta import Mettapedia.Languages.MM0.LeanLogic.SpecTables
public meta import Mettapedia.Languages.MM0.SpecParserSoundness.Composition
meta import Mettapedia.Tools.KernelReflexivity
import all Mettapedia.Languages.MM0.SpecParserSoundness.Composition
import all Mettapedia.Languages.MM0.SpecParserSoundness.Statements

/-!
# Verifying a specification's bytes in chunks

`specVerifyBytes? bs decls` runs the byte parser over the whole stream and admits the declarations
(`specVerifyBytes?_eq`). Checked as one kernel reduction, it needs memory for the whole stream at
once. The tactic `verify_in_chunks` proves `(specVerifyBytes? bs decls).isSome = true` by one kernel
check per chunk of the stream.

Each chunk starts from a parser state written out as a term (a checkpoint) and must end, by kernel
reduction, in the next checkpoint (`ReadsAll.chunk`). A chunk's check parses only that chunk's
bytes; of the bytes after them it computes only the number, the parser's fuel. The check that the
stream is valid UTF-8, without null bytes and without blanks other than spaces and newlines, is made
once, before the first chunk (`readsAll_init`). The checkpoints are not trusted: a wrong one makes a
chunk's check fail.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.LeanLogic.SpecByteChunks

open Mettapedia.Languages.MM0.Kernel
open Mettapedia.Languages.MM0.Kernel.SpecificationAdmission
open Mettapedia.Languages.MM0.RuleModuleSpecSoundness
open Mettapedia.Languages.MM0.SpecParserSoundness
open Mettapedia.Languages.MM0.LeanLogic.SpecTables

@[expose] public section

/-- From `st` the byte parser reads the declarations `decls`, and the stream ends after them. -/
abbrev ReadsAll (st : SpecByteState) (decls : List ProofDeclaration) : Prop :=
  ((decls.foldlM parseDecl? st).bind stepFinishBytes).isSome = true

/-- After the first `a` declarations the parser is in `st`. If it reads the next `n` and is then in
`st'`, what is left is to read the others from `st'`. -/
theorem ReadsAll.chunk {st st' : SpecByteState} {decls : List ProofDeclaration} {a n : Nat}
    (chunk : ((decls.drop a).take n).foldlM parseDecl? st = some st')
    (others : ReadsAll st' (decls.drop (a + n))) : ReadsAll st (decls.drop a) := by
  have split := List.take_append_drop n (decls.drop a)
  rw [List.drop_drop] at split
  rw [ReadsAll, ← split, List.foldlM_append, chunk]
  exact others

/-- What the parser does before the first statement, the check of the stream's bytes and the skip
over blanks and comments, can be done beforehand. -/
theorem readsAll_init {bs : List UInt8} (checked : specCheckBytes bs = true)
    (decls : List ProofDeclaration) :
    ReadsAll (SpecByteState.init bs) decls ↔
      ReadsAll { rest := wsOuter bs, bytesOk := true } decls := by
  have next (want : WantDecl) : nextDecl want (SpecByteState.init bs) =
      nextDecl want { rest := wsOuter bs, bytesOk := true } := by
    simp [nextDecl, SpecByteState.init, checked]
  induction decls with
  | nil => simp [ReadsAll, stepFinishBytes, next]
  | cons d ds ih =>
    rcases d with ⟨adm, _ | _⟩
    · have step : parseDecl? (SpecByteState.init bs) ⟨adm, false⟩ =
          parseDecl? { rest := wsOuter bs, bytesOk := true } ⟨adm, false⟩ := by
        cases adm <;> simp only [parseDecl?, Bool.false_eq_true, ite_false, stepSortBytes,
          stepTermBytes, stepDefBytes, stepDefBytesCore, stepThmBytes, stepThmBytesCore, next]
      simp only [ReadsAll, List.foldlM_cons, step]
    · cases aux : ProofDeclaration.auxiliary adm <;>
        simp_all [ReadsAll, List.foldlM_cons, parseDecl?]

theorem specVerifyBytes?_isSome_of_readsAll {bs : List UInt8} {decls : List ProofDeclaration}
    (checked : specCheckBytes bs = true)
    (reads : ReadsAll { rest := wsOuter bs, bytesOk := true } (decls.drop 0))
    (admitted : (Theory.run? {} (decls.map ProofDeclaration.admission)).isSome = true) :
    (specVerifyBytes? bs decls).isSome = true := by
  have reads := (readsAll_init checked decls).mpr reads
  simp only [ReadsAll, Option.isSome_iff_exists, Option.bind_eq_some_iff] at reads admitted
  obtain ⟨_, _, parsed, finished⟩ := reads
  obtain ⟨_, admitted⟩ := admitted
  simp [specVerifyBytes?_eq, parsed, finished, admitted]

end

/-! ## The tactic -/

public meta section

open Lean Meta Elab Tactic Qq

/-- The size of a chunk. Larger chunks need more memory at a time; more chunks compute the length of
the bytes after them more often. -/
def chunkBytes : Nat := 12000

/-- The numeral `n`. -/
def lit (n : Nat) : Q(Nat) := toExpr n

/-- A lemma for the closed equation `p`, checked by the kernel's reduction. -/
def kernelLemma (p : Q(Prop)) : MetaM Q($p) := do
  let some (_, _, rhs) := (← whnfR p).eq? | throwError "an equation is expected{indentExpr p}"
  return .const (← mkAuxLemma [] p (← mkEqRefl rhs) (cache := false)) []

/-- The delimiter updates that the `delimiter` statements among the tokens make, in the parser's
order: the first math string's characters as left delimiters, then the second's (or the first's
again) as right delimiters. -/
def delimiterUpdates : List OuterTok → List (Nat × Nat)
  | .ident "delimiter" :: .math l :: .math r :: toks => flag 1 l ++ flag 2 r ++ delimiterUpdates toks
  | .ident "delimiter" :: .math g :: toks => flag 1 g ++ flag 2 g ++ delimiterUpdates toks
  | _ :: toks => delimiterUpdates toks
  | [] => []
where
  flag (f : Nat) (g : String) : List (Nat × Nat) :=
    (g.toList.filter (!·.isWhitespace)).map fun c => (c.toNat, f)

/-- The state `st`, which the parser reaches from the checkpoint `prev` by reading the declarations
`decls` from the bytes `read`, as a term. The delimiters and the term signature are functions; they
are written as those of `prev`, extended in the form in which the parser extends them. -/
def checkpointTerm (prev : Q(SpecByteState)) (read : List UInt8) (decls : List ProofDeclaration)
    (st : SpecByteState) (rest : Q(List UInt8)) : MetaM Q(SpecByteState) := do
  unless st.tokens.length == 2 && st.coe.coe.isEmpty do
    throwError "notation statements other than `delimiter` are not supported"
  let table (names : List (String × Nat)) : Q(List (String × Nat)) := toExpr names
  let thmNames : Q(List String) := toExpr st.thmNames
  let prov : Q(List (Nat × Nat)) := toExpr st.coe.prov
  let toks := (lexOuter (String.fromUTF8! ⟨read.toArray⟩)).getD []
  let delims : Q(Nat → Nat) := (delimiterUpdates toks).foldl (init := q(($prev).delims))
    fun (d : Q(Nat → Nat)) (c, f) => q(addDelimFlag $d $(lit c) $(lit f))
  let termSig : Q(TermSignature) := decls.foldl (init := q(($prev).termSig))
    fun (sig : Q(TermSignature)) d => match d.admission with
      | .term idx decl =>
        let decl : Q(TermDecl) := toExpr decl
        q(fun i => if i == $(lit idx) then some $decl else $sig i)
      | _ => sig
  return q({
    rest := $rest, bytesOk := true
    sortMap := $(table st.sortMap), termMap := $(table st.termMap), thmNames := $thmNames
    nsorts := $(lit st.nsorts), nterms := $(lit st.nterms), nthms := $(lit st.nthms)
    delims := $delims, coe := { prov := $prov }, termSig := $termSig })

/-- Prove `ReadsAll st (decls.drop a)` by one kernel check per chunk of `size` bytes. The state `st`
has the value `state`, and `decls.drop a` has the value `left`. The term `rest n` is the stream from
its last `n` bytes on. -/
partial def proveReadsAll (size : Nat) (decls : Q(List ProofDeclaration))
    (rest : Nat → Q(List UInt8)) (st : Q(SpecByteState)) (a : Q(Nat)) (state : SpecByteState)
    (left : List ProofDeclaration) : MetaM Q(ReadsAll $st (($decls).drop $a)) := do
  let mut next := state
  let mut n := 0
  for d in left do
    if next.rest.length + size ≤ state.rest.length then break
    let some s := parseDecl? next d | throwError "the parser refuses{indentExpr (toExpr d)}"
    next := s
    n := n + 1
  if n == left.length then return ← kernelLemma q(ReadsAll $st (($decls).drop $a))
  let read := state.rest.take (state.rest.length - next.rest.length)
  let value ← checkpointTerm st read (left.take n) next (rest next.rest.length)
  let st' : Q(SpecByteState) ←
    mkAuxDefinition (← mkAuxDeclName `_checkpoint) q(SpecByteState) value (compile := false)
  have len := lit n
  let chunk ← kernelLemma q(((($decls).drop $a).take $len).foldlM parseDecl? $st = some $st')
  let others ← proveReadsAll size decls rest st' q($a + $len) next (left.drop n)
  return q(.chunk $chunk $others)

/-- `verify_in_chunks` proves `(specVerifyBytes? bs decls).isSome = true` by one kernel check per
chunk of the stream. A chunk ends with the first declaration that ends `chunkBytes` bytes or more
after the chunk's start; `verify_in_chunks n` takes `n` bytes. The stream `bs` must be defined as
`List.flatten pieces`, with pieces of equal size. -/
syntax (name := verifyInChunks) "verify_in_chunks" (ppSpace num)? : tactic

@[tactic verifyInChunks] unsafe def evalVerifyInChunks : Tactic := fun stx => do
  let `(tactic| verify_in_chunks $[$size]?) := stx | throwUnsupportedSyntax
  let size := (size.map (·.getNat)).getD chunkBytes
  closeMainGoalUsing `verify_in_chunks fun goal _ =>
    -- one kernel check at a time; the work is bounded by the size of the stream, not by heartbeats
    withOptions (Elab.async.set · false) <|
    withTheReader Core.Context ({ · with maxHeartbeats := 0 }) do
    have goal : Q(Prop) := goal
    let ~q((specVerifyBytes? $bs $decls).isSome = true) := goal
      | throwError "the goal is not `(specVerifyBytes? bs decls).isSome = true`"
    let some value ← unfoldDefinition? bs | throwError "{bs} is not a definition"
    let_expr List.flatten _ pieces := value | throwError "{bs} is not defined by `List.flatten`"
    have pieces : Q(List (List UInt8)) := pieces
    let pieceVals ← evalExpr (List (List UInt8)) q(List (List UInt8)) pieces (checkMeta := false)
    let declVals ←
      evalExpr (List ProofDeclaration) q(List ProofDeclaration) decls (checkMeta := false)
    let bytes := pieceVals.flatten
    let pieceSize := (pieceVals.headD []).length
    let rest (n : Nat) : Q(List UInt8) :=
      let skip := bytes.length - n
      q((($pieces).drop $(lit (skip / pieceSize))).flatten.drop $(lit (skip % pieceSize)))
    let checked ← kernelLemma q(specCheckBytes $bs = true)
    let reads ← proveReadsAll size decls rest q({ rest := wsOuter $bs, bytesOk := true }) q(0)
      { rest := wsOuter bytes, bytesOk := true } declVals
    let admitted ← kernelLemma
      q((Theory.run? {} (($decls).map ProofDeclaration.admission)).isSome = true)
    return q(specVerifyBytes?_isSome_of_readsAll $checked $reads $admitted)

end

/-! ## Controls -/

/-- The `delimiter` statement follows another one on its line, takes two lines, and is followed by a
comment with dollar signs. -/
private meta def controlText : String :=
  "strict provable sort wff; delimiter\n  $ ( $ $ ) $; -- 5$ or 6$\nterm im: wff > wff > wff;\n\
   axiom mp (p q: wff): $ im p q $ > $ p $ > $ q $;\naxiom k (p q: wff): $ im p (im q p) $;\n"

run_cmd elabMM0SpecDefs `control controlText

example : (specVerifyBytes? controlBytes controlDecls).isSome = true := by
  verify_in_chunks 40

/-- A checkpoint: the parser's state after the first three declarations. -/
private def controlCheckpoint : SpecByteState := {
  rest := controlBytes.drop 138, bytesOk := true
  sortMap := [("wff", 0)], termMap := [("im", 0)], thmNames := ["mp"]
  nsorts := 1, nterms := 1, nthms := 1
  delims := addDelimFlag (addDelimFlag initDelims 40 1) 41 2, coe := { prov := [(0, 0)] }
  termSig := fun i => if i == 0 then some ⟨[.regular 0 ∅, .regular 0 ∅], 0, ∅⟩ else none }

/-- The kernel accepts this state, and no other: it refuses a wrong position, a wrong term signature
and a wrong table of names. -/
example : True := by
  have : (controlDecls.take 3).foldlM parseDecl? { rest := controlBytes, bytesOk := true } =
      some controlCheckpoint := by kernel_reflexivity
  fail_if_success
    have : (controlDecls.take 3).foldlM parseDecl? { rest := controlBytes, bytesOk := true } =
      some { controlCheckpoint with rest := controlBytes.drop 139 } := by kernel_reflexivity
  fail_if_success
    have : (controlDecls.take 3).foldlM parseDecl? { rest := controlBytes, bytesOk := true } =
      some { controlCheckpoint with termSig := fun _ => none } := by kernel_reflexivity
  fail_if_success
    have : (controlDecls.take 3).foldlM parseDecl? { rest := controlBytes, bytesOk := true } =
      some { controlCheckpoint with termMap := [("in", 0)] } := by kernel_reflexivity
  trivial

/-- A declaration left out is refused, wherever it stands; so is axiom `k` with its last `p` changed
to `q` (113). In a comment a `5` (53) may be changed to `x` (120), but not to a tab (9). -/
example :
    (∀ i < 4, (specVerifyBytes? controlBytes (controlDecls.eraseIdx i)).isSome = false) ∧
    (specVerifyBytes? (controlBytes.set 171 113) controlDecls).isSome = false ∧
    controlBytes[54]? = some 53 ∧
    (specVerifyBytes? (controlBytes.set 54 120) controlDecls).isSome = true ∧
    (specVerifyBytes? (controlBytes.set 54 9) controlDecls).isSome = false := by
  decide +kernel

/-- The tactic does not prove a false statement. -/
example : True := by
  fail_if_success
    have : (specVerifyBytes? controlBytes (controlDecls.eraseIdx 3)).isSome = true := by
      verify_in_chunks 40
  trivial

end Mettapedia.Languages.MM0.LeanLogic.SpecByteChunks
