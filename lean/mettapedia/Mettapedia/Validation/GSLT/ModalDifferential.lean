module

public import Mettapedia.GSLT.Compilation.Correctness.ModalReceiptSearch
public import Mettapedia.GSLT.Compilation.Correctness.ModuleReplay
public import Mettapedia.GSLT.Compilation.Correctness.ModuleTrees
public import Mettapedia.GSLT.LanguageDef.WellSortedChecker
public import Mettapedia.OSLF.Framework.TypeSynthesis
public import Mettapedia.Validation.GSLT.MovementReceiptReplay

/-!
# Comparing signed observations of a selected source

On a closed equation-free fragment the existing root engine enumerates
all successors. Each received edge must select a unique authored rule
and pass typed replay at the stated endpoints. A coverage node matches
the distinct destinations, with independent choices of physical proof.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.ModalDifferential

open Mettapedia.GSLT.Compilation.Correctness ModalReceipts
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open Mettapedia.GSLT.LanguageDef.WellSorted (checkOpenPatternWellSorted)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.Framework.TypeSynthesis
open Mettapedia.OSLF.MeTTaIL Syntax Engine ContextualStep
open Mettapedia.OSLF.NativeTypes.Decision.Reference.Core
open ModuleGrammar

def text (name : String) : Atom := .grounded (.string name)

def constant (name : String) : Pattern := .apply name []

def nameOf : Pattern → Decode String
  | .apply f [] => return f
  | _ => throw "expected a closed nullary constructor"

/-- The accepted wire has one sort and nullary, premise-free root
rewrites. The semantic equation and contextual restrictions are checked
on the selected language. -/
structure Source where
  entry : Entry
  sort : String
  equationFree : entry.language.isEquationFree
  plain : ∀ r ∈ entry.language.rewrites, r.premises = []
  typed : TypedOccurrenceReader.Reading entry.language

def select (tree : Atom) (sort : String) : Decode Source := do
  let some e := Reader.ordinary .nominal ⟨[],tree⟩ | throw "no ordinary entry"
  let typed ← TypedOccurrenceReader.read e.language []
  if eqs : e.language.isEquationFree then
    if ok : e.language.rewrites.all (fun r => r.premises.isEmpty) then
      return ⟨e,sort,eqs,fun r h => List.isEmpty_iff.mp (List.all_eq_true.mp ok r h),typed⟩
    else throw "expected premise-free root rules"
  else throw "expected an equation-free entry"

namespace Source

variable (s : Source)

abbrev system := langGSLT s.entry.language

def issued (x : Pattern) : List (String × Pattern) :=
  s.entry.language.rewrites.flatMap fun r =>
    (applyRuleWithPremises s.entry.language r x).map fun y => (r.name,y)

theorem outputs (x : Pattern) :
    (s.issued x).map Prod.snd = rewriteStepWithPremises s.entry.language x := by
  simp [issued,List.map_flatMap,applyRuleWithPremises,rewriteStepWithPremises,
    rewriteStepWithPremisesUsing,Function.comp_def]

theorem stepped (x y : Pattern) : y ∈ (s.issued x).map Prod.snd ↔ s.system.Step x y := by
  rw [outputs]
  refine mem_rootFrontier_iff_langGSLTUsing_step RelationEnv.empty s.entry.language
    s.equationFree ?_ x y
  intro r h
  rw [s.plain r h]
  exact .nil

abbrev domain (x : Pattern) := x ∈ (Set.univ : Set Pattern)

/-- A full frontier at each request. The evaluator's separate recursion
budget is determined by the actual query and its complete frontiers. -/
def backend : Backend s.system domain where
  Receipt _ := String × Pattern
  target _ e := e.2
  frontier _ x := s.issued x
  closed _ _ := true
  sound _ x r h := (s.stepped x r.2).mp (List.mem_map.mpr ⟨r,h,rfl⟩)
  coverage _ x _ y step := by
    obtain ⟨r,h,rfl⟩ := List.mem_map.mp ((s.stepped x y).mpr step)
    exact ⟨r,h,s.system.equations.iseqv.refl _⟩
  target_admitted _ _ _ _ _ := Set.mem_univ _
  completionBudget _ := 0
  complete_at _ _ := rfl
  frontier_stable _ _ _ := rfl
  closed_stable _ _ _ := rfl

def tests (a : Pattern) : Test s.system domain :=
  Test.ofBoolean (point s.system a) (fun (x : Pattern) => decide (x = a)) (fun (x : Pattern) =>
    decide_eq_true_iff.trans (langGSLT_equiv_iff_eq_of_equation_free s.equationFree x a).symm)

abbrev readings := Search.recording s.backend s.tests

def formed (p : Pattern) : Decode Unit := do
  unless checkOpenPatternWellSorted s.entry.language .empty [] (.base s.sort) p do
    throw "operand does not have the selected sort"

def node (p : Pattern) : Decode Atom := do
  s.formed p
  return .expression [text (← nameOf p)]

/-- Check the indicated original declaration at its own position before
looking for it in the emitted frontier. -/
def physical (x : Pattern) (proof : Atom) : Decode (s.readings.Edge x) := do
  let .expression [.symbol "prove",sort,input,.symbol "~>",output,.expression [.symbol "witness",
    .expression [.symbol "rewrite",.grounded (.string label),.expression [.symbol "at"],result]]] :=
      proof | throw "expected one declared root rewrite"
  let .expression [.grounded (.string name)] := output | throw "expected a constant destination"
  let y := constant name
  unless sort = text s.sort ∧ input = (← s.node x) ∧ output = result do
    throw "wrong sort, source or repeated destination"
  s.formed y
  let rules := s.entry.language.rewrites
  let [i] := (List.finRange rules.length).filter fun i => (rules.get i).name == label
    | throw "expected one declaration of the cited name"
  let choice ← s.typed.propose i
  let a := TypeExpr.base s.sort
  unless ModuleReplay.verifySource s.typed .empty .empty [] a a x (.rule i.val [] []) y
      s.entry [ModuleReplay.record s.typed choice.val] 0 do
    throw "the selected source occurrence did not replay"
  if ok : (label,y) ∈ s.issued x then
    return ⟨0,⟨label,y⟩,ok⟩
  else throw "unlisted output for this physical firing"

variable {x : Pattern} {p : Question Pattern} {b : Bool}

abbrev Row (x : Pattern) (p : Question Pattern) (b : Bool) :=
  Σ e : s.readings.Edge x, Receipt s.readings p (s.readings.target e) b

/-- Child selection is by the actual occurrence, not by a printed
name. Equal validated occurrences share an admissible child. -/
def child : (rs : List (s.Row x p b)) → ∀ e ∈ rs.map Sigma.fst,
    Receipt s.readings p (s.readings.target e) b
  | [],_,h => nomatch h
  | r :: rs,e,h => by
    let _ : DecidableEq (s.readings.Edge x) := inferInstanceAs
      (DecidableEq (Σ _ : Nat, {d : String × Pattern // d ∈ s.issued x}))
    exact if eq : r.1 = e then eq ▸ r.2 else
      child rs e ((List.mem_cons.mp h).resolve_left (Ne.symm eq))

def complete (rs : List (s.Row x p b)) : Decode (PLift (Covers s.readings (rs.map Sigma.fst))) := do
  let ys : List Pattern := (rs.map Sigma.fst).map s.readings.target
  let targets := ((s.issued x).map Prod.snd).eraseDups
  if perm : ys.Perm targets then
    return ⟨covers_of_targets s.readings (targets := targets)
      (fun (y : Pattern) h => (List.mem_eraseDups (α := Pattern)).mpr ((s.stepped x y).mpr h)) perm⟩
  else throw "omitted, repeated or unexpected destination"

def table (x : Pattern) (p : Question Pattern) (b : Bool) (data : Atom)
    (read : ∀ y, Atom → Decode (Receipt s.readings p y b)) : Decode (List (s.Row x p b)) := do
  let items ← Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode.items data
  items.mapM fun row => do
    let .expression [.symbol "at-edge",proof,sub] := row | throw "expected a signed child"
    let e ← s.physical x proof
    return ⟨e,← read (s.readings.target e) sub⟩

/-- Decode only the supplied choices. This never runs a search to
replace an absent child or choose a more convenient edge. -/
def decode : Nat → Formula Pattern → (p : Question Pattern) → (x : Pattern) → (b : Bool) →
    Atom → Decode (Receipt s.readings p x b)
  | 0,_,_,_,_,_ => throw "malformed receipt depth"
  | _+1,.top,.top,_,true,.symbol "top" => return .top
  | _+1,.bottom,.neg .top,_,false,.symbol "bot" => return .flip .top
  | _+1,.atom _,.atom a,x,sign,.symbol tag => do
    unless tag == (if sign then "same" else "separated") do throw "unexpected literal evidence"
    if ok : ((s.tests a).run 0 x).answer = some sign then
      return .atom ⟨0,ok⟩
    else throw "wrong literal decision"
  | k+1,.neg q,.neg a,x,true,.expression [.symbol "negated",c] =>
    return .flip (← decode k q a x false c)
  | k+1,.neg q,.neg a,x,false,.expression [.symbol "negated",c] =>
    return .flip (← decode k q a x true c)
  | k+1,.conj q r,.conj a d,x,true,.expression [.symbol "from-both",l,m] =>
    return .both (← decode k q a x true l) (← decode k r d x true m)
  | k+1,.conj q _,.conj a _,x,false,.expression [.symbol "from-left",c] =>
    return .left (← decode k q a x false c)
  | k+1,.conj _ r,.conj _ d,x,false,.expression [.symbol "from-right",c] =>
    return .right (← decode k r d x false c)
  | k+1,.disj q r,.neg (.conj (.neg a) (.neg d)),x,false,.expression [.symbol "from-both",l,m] =>
    return Receipt.neither (← decode k q a x false l) (← decode k r d x false m)
  | k+1,.disj q _,.neg (.conj (.neg a) (.neg _)),x,true,.expression [.symbol "from-left",c] =>
    return Receipt.fromLeft (← decode k q a x true c)
  | k+1,.disj _ r,.neg (.conj (.neg _) (.neg d)),x,true,.expression [.symbol "from-right",c] =>
    return Receipt.fromRight (← decode k r d x true c)
  | k+1,.possibility q,.dia () a,x,true,.expression [.symbol "witness",claim,c] => do
    let e ← s.physical x claim
    return .witness e (← decode k q a (s.readings.target e) true c)
  | k+1,.outgoingUniversal q,.neg (.dia () (.neg a)),x,false,
      .expression [.symbol "counterexample",claim,c] => do
    let e ← s.physical x claim
    return Receipt.counterexample e (← decode k q a (s.readings.target e) false c)
  | k+1,.possibility q,.dia () a,x,false,.expression [.symbol "coverage",data] => do
    let rows ← s.table x a false data (fun y => decode k q a y false)
    let ⟨closed⟩ ← s.complete rows
    return .coverage _ closed (s.child rows)
  | k+1,.outgoingUniversal q,.neg (.dia () (.neg a)),x,true,.expression [.symbol "coverage",data] => do
    let rows ← s.table x a true data (fun y => decode k q a y true)
    let ⟨closed⟩ ← s.complete rows
    return Receipt.all _ closed (s.child rows)
  | _,_,_,_,_,_ => throw "the evidence does not fit the formula and sign"

open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (gsltOSLF)

/-- Read the submitted tree and compare its sign with the evaluator.
The returned proof concerns the generated native type itself. -/
def confirm (φ : Formula Pattern) (x : Pattern) (b : Bool) (proof : Atom) :
    Decode (PLift ((gsltOSLF s.system).satisfies (S := ()) x
      (nativeType s.tests φ s.backend.spatial.theory).pred ↔ b = true)) := do
  match ok : Search.question φ with
  | none => throw "unsupported modal operator"
  | some q =>
    let tree ← s.decode (MovementReceipt.height proof) φ q x b proof
    let budget := workBound s.backend s.tests φ x
    unless (check s.backend s.tests φ x budget).answer = some b do
      throw "the independent native evaluator disagrees with the receipt"
    return ⟨(Search.native_iff s.backend s.tests ok x).trans tree.sound⟩

open Mettapedia.GSLT.IndexedOperational (mustReach)

/-- On a dead end, `must` reduces to the goal at the initial point.
An exhaustively discharged future box cannot take the place of this test. -/
theorem terminal_must {x y : Pattern} (closed : s.issued x = []) :
    mustReach (point s.system y) x ↔ x = y := by
  constructor
  · intro h
    cases h with
    | hit yes => exact (langGSLT_equiv_iff_eq_of_equation_free s.equationFree x y).mp yes
    | progress enabled _ =>
      obtain ⟨z,edge⟩ := enabled
      have impossible := (s.stepped _ _).mpr edge
      simp [closed] at impossible
  · rintro rfl
    exact .hit (s.system.equations.iseqv.refl _)

/-- Contrast with an enabled singleton successor which is the goal. -/
theorem single_must {x y : Pattern} (closed : (s.issued x).map Prod.snd = [y]) :
    mustReach (point s.system y) x := by
  refine .progress ⟨y,(s.stepped ..).mp (by simp [closed])⟩ ?_
  intro z step
  have inside := (s.stepped _ _).mpr step
  erw [closed,List.mem_singleton] at inside
  subst z
  exact .hit (s.system.equations.iseqv.refl _)

def checkMust (x goal : Pattern) (sign : Bool) :
    Decode (PLift (mustReach (point s.system goal) x ↔ sign = true)) := do
  if stopped : s.issued x = [] then
    if eq : (x = goal ↔ sign = true) then return ⟨(s.terminal_must stopped).trans eq⟩
    else throw "unexpected success claim at a terminal"
  else if one : (s.issued x).map Prod.snd = [goal] then
    if yes : sign then return ⟨iff_of_true (s.single_must one) yes⟩
    else throw "the only successor is the goal"
  else throw "expected a terminal or a direct forced hit"

end Source

/-- The two encodings of the same request are used at query time
and when validating the receipt header. -/
def wire {α : Type} (pack : α → Decode Atom) (sort : String) : Formula α → Decode (Atom × Atom)
  | .top => return (.symbol "top",.symbol "MTop")
  | .bottom => return (.symbol "bot",.symbol "MBot")
  | .atom a => do
    let v := Atom.expression [.symbol "point",text sort,← pack a]
    return (.expression [.symbol "is",v],.expression [.symbol "MIs",v])
  | .neg p => do
    let (a,b) ← wire pack sort p
    return (.expression [.symbol "not",a],.expression [.symbol "MNeg",b])
  | .conj p q => do
    let (a,b) ← wire pack sort p
    let (c,d) ← wire pack sort q
    return (.expression [.symbol "and",a,c],.expression [.symbol "MBinary",.symbol "no",b,d])
  | .disj p q => do
    let (a,b) ← wire pack sort p
    let (c,d) ← wire pack sort q
    return (.expression [.symbol "or",a,c],.expression [.symbol "MBinary",.symbol "yes",b,d])
  | .possibility p => do
    let (a,b) ← wire pack sort p
    return (.expression [.symbol "dia",a],.expression [.symbol "MDia",b])
  | .outgoingUniversal p => do
    let (a,b) ← wire pack sort p
    return (.expression [.symbol "box",a],.expression [.symbol "MBox",b])
  | _ => throw "not a finite future query"

structure Request where
  endpoint : Atom
  formula : Atom
  code : Atom

def request {α : Type} (pack : α → Decode Atom) (file target sort : String) (term : Atom)
    (φ : Formula α) : Decode Request := do
  let stage := Atom.expression [.symbol "stage",text file,text target]
  let (input,code) ← wire pack sort φ
  return ⟨.expression [.symbol "at",stage,text sort,term],input,code⟩

def Request.header (q : Request) : Atom :=
  .expression [.symbol "question",.symbol "declared",q.endpoint,.symbol "presentation",q.code]

def Request.answer (q : Request) (row : Atom) : Decode (Bool × Atom) := do
  let .expression [.symbol "modal",.symbol sign,head,proof] := row
    | throw "no decisive modal response"
  unless head = q.header do throw "changed modal header"
  match sign with
  | "yes" => return (true,proof)
  | "no" => return (false,proof)
  | _ => throw "invalid polarity"

#print axioms Source.stepped
#print axioms Source.confirm
#print axioms Source.checkMust

end Mettapedia.Validation.GSLT.ModalDifferential
