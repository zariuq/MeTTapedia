module

public import Mettapedia.Validation.GSLT.ModalDifferential
public import Mettapedia.Validation.GSLT.IndFiringModalControls

/-!
# Comparing the signed tree after a dependent equation is added

Read the native one-parent derivation against the exact stage selected
by the dependent collection test. The premise and rule indices refer to
different tables. The focus of the movement is reached by changing the
second member at the stated address and contracting the resulting set.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.ModalDifferential.Stages

open Mettapedia.GSLT.Compilation.Correctness ModalReceipts
open Mettapedia.GSLT.LanguageDef.ModuleSource (presented authoredNames)
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.OSLF.NativeTypes.Decision.Reference.Core (Formula)
open DependentGuardStageTransport S7ThreeStage
open ModuleGrammar (Files)
open MovementReceipt (natural)

variable {f₀ f₁ f₂ : Files Atom} (c : Change f₀ f₁ f₂)

def head (p : Pattern) : Decode Atom := return .expression [text (← nameOf p)]

/-- Preserve the dependent `El` index on the actual set operand. -/
def operand : Pattern → Decode Atom
  | .apply f [a,.collection .hashSet xs none] => do
    let index ← head a
    let element := Atom.expression [text "El",index]
    let carrier := Atom.expression [.symbol "HashSet",element]
    return .expression [text f,index,.expression (carrier :: (← xs.mapM head))]
  | p => head p

def terminalTest : Formula Pattern := .conj (.outgoingUniversal .bottom) (.neg (.possibility .top))

def exitTest : Formula Pattern :=
  .possibility (.conj (.atom c.finish.term) (.neg (.atom c.start.term)))

def early (sign : Bool) (proof : Atom) :
    Decode (PLift (Nonempty (Receipt (localPoints c.stages.S1) Change.stopped c.start sign))) := do
  let .expression [.symbol "from-both",.expression [.symbol "coverage",.symbol "LNil"],
    .expression [.symbol "negated",.expression [.symbol "coverage",.symbol "LNil"]]] := proof
    | throw "expected both complete empty frontiers"
  if yes : sign = true then return ⟨by rw [yes]; exact ⟨c.terminal⟩⟩
  else throw "wrong sign before the new equation"

/-- The one leaf is column-checked against the actual authorized reply. -/
def parent (inference : Atom) : Decode Unit := do
  let .expression [.symbol "inference",.expression [.symbol "sequent",slot,
      .expression (.symbol "arguments" :: args),.expression [.symbol "context"]],index,
      .expression [.symbol "fresh",a,b],.expression [.symbol "parents"],
      .expression [.symbol "reads"],.expression [.symbol "members"]] := inference
    | throw "expected a closed leaf inference"
  let [answer] := c.supply.answers | throw "expected a single issued reply"
  let [.enter t,.test,.yield ()] := answer.proof | throw "expected a leaf record"
  let .rule i .. := t.citation | throw "expected a declared rule"
  let r := c.stages.S2.reading
  let some q := r.request c.stages.S2.caller answer.use | throw "unregistered answer"
  unless (← natural slot) = q.goal.index.val ∧ (← natural index) = i.val ∧
      (← natural a) = 0 ∧ (← natural b) = 0 do
    throw "the premise slots or freshness scope changed"
  unless args = (← answer.use.result.mapM head) ∧ r.approved c.stages.S2.caller answer do
    throw "the cited reply does not authorize these operands"

/-- Recover the public names from their owners before matching against
the issued table. Internal equation names can include instance marks. -/
def authored : LanguageDef.Source :=
  let entry := c.stages.S2.reading.entry
  presented entry.name (authoredNames entry.value)

def address (data : Atom) : Decode Unit := do
  let .expression [.symbol "forward",.grounded (.string law),
      .expression [.symbol "at",i,j],focus] := data
    | throw "expected an oriented member conversion"
  let equations := (authored c).equations
  let [n] := (List.finRange equations.length).filter fun n => (equations.get n).name == law
    | throw s!"unknown or ambiguous member equation {law} among {equations.map (·.name)}"
  let some equation := c.stages.S2.program.signature.equations[n.val]?
    | throw "missing compiled equation"
  let .apply _ [_,.collection .hashSet xs none] := c.start.term | throw "expected a pair"
  unless (← natural i) = 1 ∧ (← natural j) = 1 ∧ xs = [equation.right,equation.left] ∧
      equation.premises = [] ∧ equation.typeContext = [] do
    throw "wrong equation or member address"
  unless onceSetSite.written = [equation.right,equation.right] ∧
      onceSetSite.observed = [equation.right] ∧ focus = (← operand c.focus.term) do
    throw "the checked conversion and set focus disagree"

def root (data : Atom) : Decode Unit := do
  let .expression [.symbol "rewrite",.grounded (.string name),.expression [.symbol "at"],out,
    .expression [.symbol "premises",.expression [.symbol "each-proof",
      .expression [.symbol "judgment",ref]]]] := data | throw "expected a singleton membership proof"
  let .rule k _ [.forAll [_]] := c.occurrence.event.proof | throw "the visit changed arity"
  let rules := (authored c).rewrites
  unless (rules[k]?).map (·.name) = some name ∧ (← natural ref) = 1 ∧
      out = (← head c.occurrence.event.target) do
    throw "wrong rewrite, target or parent reference"

/-- Check all copies of the displayed sequent, the ordered proof graph,
and the exact conversion and firing evidence within it. -/
def claim (data : Atom) : Decode Unit := do
  let .expression [.symbol "prove",sort,input,.symbol "~>",output,
      .expression [.symbol "derivation",leaf,
        .expression [.symbol "computed",sequent,ordinal,proof,.expression [.symbol "parents",ref]]]] :=
    data | throw "expected a computation with one declared parent"
  parent c leaf
  let .expression [.symbol "sequent",slot,.expression (.symbol "arguments" :: fields),
      .symbol "arguments",.expression [.symbol "context"]] := sequent
    | throw "unexpected computation sequent"
  let language := c.stages.S2.reading.language
  unless (← natural slot) = language.judgments.length ∧
      (← natural ordinal) = language.instructions.length ∧ (← natural ref) = 1 do
    throw "wrong computation positions"
  let .expression [.symbol "prove",sort',input',.symbol "~>",output',
    .expression [.symbol "witness",law,rule]] := proof | throw "missing root computation proof"
  unless sort = text "Answer" ∧ input = (← operand c.start.term) ∧ output = (← head c.finish.term) ∧
      fields = [sort,input,.symbol "~>",output] ∧ [sort',input',output'] = [sort,input,output] do
    throw "the displayed sequent changed"
  address c law
  root c rule

variable (ok : c.stages.S2.exits (· == "CheckSet"))

include ok in
def late (sign : Bool) (proof : Atom) :
    Decode (PLift (Nonempty (Receipt (localPoints c.stages.S2) Change.stopped
      (c.next.mapState c.start) sign))) := do
  if no : sign = false then
    match proof with
    | .expression [.symbol "from-left",.expression [.symbol "counterexample",edge,.symbol "bot"]] =>
      claim c edge
      return ⟨by rw [no]; exact (c.exit_receipts ok).2.1⟩
    | .expression [.symbol "from-right",.expression [.symbol "negated",
        .expression [.symbol "witness",edge,.symbol "top"]]] =>
      claim c edge
      return ⟨by
        rw [no]
        obtain ⟨e,_⟩ := c.occurrence_edge
        exact ⟨.right (.flip (.witness e .top))⟩⟩
    | _ => throw "expected a refutation of one conjunct"
  else throw "an enabled step rules out both empty coverages"

include ok in
/-- Even with a current header, the old empty rows cannot cover the
newly enabled target. No replacement proof of the old sign exists. -/
theorem stale :
    ¬ Covers (localPoints c.stages.S2) (x := c.next.mapState c.start) [] ∧
    ¬ Nonempty (Receipt (localPoints c.stages.S2) Change.stopped (c.next.mapState c.start) true) := by
  refine ⟨?_,(c.exit_receipts ok).2.2⟩
  intro closed
  obtain ⟨_,impossible,_⟩ := closed c.finish c.step
  contradiction

include ok in
def leaving (sign : Bool) (proof : Atom) :
    Decode (PLift (Nonempty (Receipt (localPoints c.stages.S2)
      (.dia () (.conj (.atom c.finish) (.neg (.atom (c.next.mapState c.start)))))
      (c.next.mapState c.start) sign))) := do
  let .expression [.symbol "witness",edge,.expression [.symbol "from-both",.symbol "same",
    .expression [.symbol "negated",.symbol "separated"]]] := proof
    | throw "expected the two point decisions at the result"
  claim c edge
  if yes : sign = true then return ⟨by rw [yes]; exact (c.exit_receipts ok).1⟩
  else throw "wrong sign for the exit"

#print axioms stale
#print axioms early
#print axioms late
#print axioms leaving

end Mettapedia.Validation.GSLT.ModalDifferential.Stages
