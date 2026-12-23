module

public import Mettapedia.GSLT.Compilation.Correctness.AuthoredMotionReplay
public import Mettapedia.GSLT.Compilation.Correctness.AuthoredMotionAgreement
public import Mettapedia.Validation.GSLT.DependentMovement
public import Mettapedia.GSLT.Compilation.Correctness.ModuleNotation

/-!
# Checked applications of the joint inference reader

The declaration proposal is only a way of finding a receipt. The
ordinary replay checks that receipt. The controls use the complete
packed chart and submit named instances of the actual inference rows.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.AuthoredMotion

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open LbnfDecode (Decode)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.AuthoredMotion (Reading Program)
open DependentJudgments
open ModuleGrammar (Files)
open RelationReads (Use)

variable {files : Files Atom}

structure Checked (files : Files Atom) where
  reading : Reading files
  evidence : Receipts reading.program.declarations
  verified : replay reading.registry reading.program.declarations evidence

theorem Checked.formed (c : Checked files) : c.reading.program.Formed :=
  c.reading.program.declared.mp ((replay_iff ..).mp ⟨_,c.verified⟩)

def verify (r : Reading files) : Option (Checked files) := do
  let h ← propose r.registry (Motion.allowance r.registry) r.program.declarations
  if accepted : replay r.registry r.program.declarations h then return ⟨r,h,accepted⟩
  else none

def inspect (files : Files Atom) : Decode (List (Checked files)) := do
  let rs ← Mettapedia.GSLT.Compilation.Correctness.AuthoredMotion.read files
  return rs.filterMap verify

def chart (src : String) : Decode (List (Files Atom)) := do
  let some R := ModuleGrammar.Notation.moduleReader | throw "no module grammar"
  let some results := R.packed ⟨[],src⟩ 8192 some | throw "incomplete module chart"
  if results.isEmpty then throw "no accepted syntax tree"
  return results.map Prod.snd

/-- Change just the root theory application inside the entry. -/
def replaceRoot (tree app : Atom) : Decode Atom := do
  match ← LbnfDecode.subterms tree with
  | ("MFamilyEntry",[keyword,name,rows,rest]) =>
    Judgments.Decode.setItems tree [keyword,name,rows,← replaceRoot rest app]
  | ("MEntry",_) => return app
  | _ => throw "missing root application"
termination_by sizeOf tree

/-- Retain the predecessors of the chosen closed application. Reuse
the identifier token of its declaration. All declarations and their
source positions are unchanged. -/
def selectEntry (tree : Atom) (original target : String) : Decode Atom := do
  let selected ← TheorySelection.retain tree [target]
  let (_,_,ts,_,root) ← LbnfDecode.checkedFields selected
  let (_,entry) ← FamilySyntax.splitEntry root
  let ("MEntry",[path,args]) ← LbnfDecode.node entry | throw "missing root application"
  let ("MPathOne",[_]) ← LbnfDecode.node path | throw "expected a local entry"
  unless (← LbnfDecode.path path) = [original] && (← LbnfDecode.list args).isEmpty do
    throw "unexpected original application"
  let names ← (← LbnfDecode.list ts).filterMapM fun t => do
    let ("MTheory",[key,params,_]) ← LbnfDecode.node t | throw "expected a theory"
    if (← LbnfDecode.token key) == target && (← LbnfDecode.list params).isEmpty then
      return some key
    else return none
  let [token] := names | throw s!"no unique closed theory {target}"
  if original == target then return selected
  let p ← Judgments.Decode.setItems path [token]
  let app ← Judgments.Decode.setItems entry [p,args]
  let (_,fields) ← LbnfDecode.node selected
  Judgments.Decode.setItems selected (fields.dropLast ++ [← replaceRoot root app])

variable (r : Reading files)

abbrev Caller := r.program.Caller
abbrev Site := r.program.Site
abbrev Hint := r.program.Hint

def empty : Caller r := Guards.Caller.empty r.program.ordinary

def hints (p q : Pattern) (left right : r.program.Choices := []) : Hint r :=
  some ((p,left,.inl (Motion.allowance r.registry)),(q,right,.inl (Motion.allowance r.registry)))

/-- Arguments are given in source order. The vector operation reconstructs
the substitution into this occurrence's rule telescope. -/
def applications (label : String) (γ : Caller r) (args : List (Term γ.depth))
    (ports : List (Hint r)) : List (Site r) :=
  (List.finRange r.program.schemes.length).filterMap fun i => do
    let row ← r.selectedRules[i.val]?
    guard (row.name = label)
    let σ ← vector (r.program.schemes.get i).size args
    r.program.suggest (Motion.allowance r.registry) ⟨γ,.inr ⟨i,σ⟩⟩ ports

def named (label : String) (γ : Caller r) (args : List (Term γ.depth))
    (ports : List (Hint r) := []) : Decode (Site r) := do
  let [s] := applications r label γ args ports
    | throw s!"no unique checked invocation of {label}"
  return s

def scope (s : Site r) : Decode (Caller r) := do
  let some q := (r.program.fire s.invocation).obligations.children.head?
    | throw "missing opened premise"
  return r.program.caller q

def assumption (γ : Caller r) : Decode (Site r) := do
  let some i := (List.finRange γ.assumptions.length).head? | throw "missing local hypothesis"
  let some s := r.program.suggest (Motion.allowance r.registry) ⟨γ,.inl i⟩ []
    | throw "ill-formed local hypothesis"
  return s

def prove (sites : List (Site r)) (us : List Use) (s : Site r) (n : Nat) :=
  r.program.test r.entry.language .empty sites us s n

def replayAt (sites : List (Site r)) (us : List Use) (s : Site r)
    (conversions calls : Nat) :=
  r.program.replayFrom r.entry.language .empty us conversions calls [] (sites ++ [s])

def atom (s : String) : Pattern := .apply s []
def relation (s : String) (args : List Pattern) : Use := ⟨s,args,args⟩

abbrev Tests := List (String × Bool)

/-- Without a key the proposed inference cites its own condition. -/
def conditional (key : Bool) : Decode Tests := do
  let left := atom "Cold"
  let right := atom "Ready"
  let again ← named r "Again" (empty r) [] [hints r left right]
  let calls := [relation "permit" []]
  let attempts ← if key then do pure [again,← named r "Key" (empty r) []] else pure [again]
  let exchange := r.program.guide r.entry.language .empty attempts calls
  let moved := JointDerivation.Search.check exchange 2 (.step (empty r) left (atom "Done"))
  return [("permit",prove r attempts calls again 2 == key),
    ("conversion before contraction",moved == key),
    ("missing answer",!prove r attempts [] again 2),
    ("wrong operand",(applications r "Again" (empty r) [] [hints r left (atom "Done")]).isEmpty)]

def collections : Decode Tests := do
  let nil ← named r "Empty" (empty r) []
  let [t] := forward nil.head.goal.values | throw "missing collection argument"
  let γ : Caller r := ⟨_,nil.head.context,nil.head.assumptions⟩
  let self ← named r "Self" γ [t]
  let use ← named r "Use" γ [t] [none,none]
  return [("typed empty literal",prove r [self,nil] [] use 1),
    ("missing emptiness proof",!prove r [self] [] use 1)]

def value (γ : Caller r) (p : Pattern) : Decode (Term γ.depth) := do
  let some x := expression r.registry (n := γ.depth) (fun _ => none) p
    | throw "unreadable actual argument"
  return x

def op (label : String) (x : Pattern) := Pattern.apply label [x]

def choices (label : String) : Decode r.program.Choices := do
  let [(_,cs)] := r.views.filter (fun v => v.1.name == label)
    | throw s!"missing choices for {label}"
  return cs

/-- Each member has its own proof. The outer rule additionally asks
for the same guarded transition twice. -/
def each : Decode Tests := do
  let Γ := empty r
  let first ← named r "First" Γ []
  let second ← named r "Second" Γ []
  let a := atom "A"
  let b := atom "B"
  let act := op "Check" (.collection .hashSet [a,b] none)
  let done := atom "Done"
  let both ← named r "Both" Γ [] [hints r act done (← choices r "Both")]
  let nested ← named r "Nested" Γ [] [hints r (op "Twice" act) done (← choices r "Nested")]
  let calls := [relation "ok" [a],relation "ok" [b]]
  return [("all members",replayAt r [first,second] calls both 0 2),
    ("missing member",!replayAt r [first] calls both 0 2),
    ("two nested calls",replayAt r [first,second] calls nested 0 4),
    ("missing nested member",!replayAt r [second] calls nested 0 4)]

def localCalls : Decode Tests := do
  let x := Pattern.bvar 0
  let h := hints r (op "Request" x) (atom "Done")
  let root ← named r "TwiceOpen" (empty r) [] [h,h]
  let γ ← scope r root
  let localFact ← assumption r γ
  let mark ← named r "Mark" γ [← value r γ x] [none]
  let calls := [relation "marked" [x]]
  return [("repeated scoped use",root.body.length == 2 && replayAt r [localFact,mark] calls root 0 2),
    ("missing local assumption",!replayAt r [mark] calls root 0 2),
    ("escaping local", (Guards.request (empty r) (relation "marked" [x])).isNone),
    ("dropped premise",(applications r "TwiceOpen" (empty r) [] [h]).isEmpty)]

def proofGraph : Decode Tests := do
  let Γ := empty r
  let n := op "Next" (atom "Zero")
  let step := hints r (op "Wait" n) (op "Done" n)
  let arg ← value r Γ n
  let observe ← named r "Observe" Γ [arg] [step]
  return [("forked path",replayAt r [] [] observe 0 3),
    ("wrong path end",(applications r "Observe" Γ [arg]
      [hints r (op "Wait" n) (op "End" n)]).isEmpty)]

def scopedConversion : Decode Tests := do
  let root ← named r "Under" (empty r) [] [none]
  let γ ← scope r root
  let assumed ← assumption r γ
  let x := Pattern.bvar 0
  let y := op "Alias" x
  let a ← value r γ x
  let b ← value r γ y
  let here ← value r γ (atom "Here")
  let form ← named r "AliasForm" γ [a,here] [none]
  let h := hints r y x
  let joined ← named r "Guard" γ [b,a,here] [none,h,none,h]
  return [("two conversions",replayAt r [assumed,form] [] joined 1 1),
    ("under a local hypothesis",replayAt r [assumed,form,joined] [] root 1 1),
    ("no inherited fact",!replayAt r [form,joined] [] root 1 1),
    ("wrong proof order",(applications r "Guard" γ [b,a,here] [none,none,h,h]).isEmpty)]

def operands : Decode Tests := do
  let Γ := empty r
  let x := atom "A"
  let s := op "Ready" x
  let t := op "Selected" x
  let a ← value r Γ s
  let b ← value r Γ t
  let proof := hints r s t
  let repeated ← named r "Twice" Γ [a,b] [proof,proof]
  let contexts ← named r "AcrossContexts" Γ [a,b] [proof,proof]
  let first := op "Ready" (atom "B")
  let last := op "Selected" (atom "B")
  let denied ← named r "ByEquation" Γ [← value r Γ first,← value r Γ last] [hints r first last]
  let [one,two] := (r.program.fire contexts.invocation).obligations.children
    | throw "local comparison occurrences collapsed"
  return [("selected ticket",replayAt r [] [] repeated 2 2),
    ("failed ticket",!replayAt r [] [] denied 2 2),
    ("different assumptions",decide (one ≠ two) && replayAt r [] [] contexts 2 2),
    ("changed operand",(applications r "Twice" Γ [a,b] [proof,hints r s s]).isEmpty)]

def checks (name : String) : Decode Tests := do
  match name with
  | "Open" => conditional r true
  | "Cycle" => conditional r false
  | "Collections" => collections r
  | "Source" => each r
  | "Share" => localCalls r
  | "ProofGraph" => proofGraph r
  | "Hypothetical" => scopedConversion r
  | "Checked" => operands r
  | _ => throw s!"no operation controls for {name}"

namespace Paths

open Mettapedia.GSLT.Compilation.Correctness.AuthoredMotion.Native (children issue)
open DependentMovement (chosen literal goal accepted sourceProof call)

variable (T : Motion.Theory)

/-- A guarded step opens a fresh index, then asks for a heterogeneous
path there. The first step needs conversion and another scoped path. -/
def typedPaths : Decode Tests := do
  let Γ : Context 1 := .snoc .nil (literal "Index")
  let x : Term 1 := .var 0
  let key : Term 0 := literal "Key"
  let outer ← chosen T "Release" .nil [] [key]
  let observe ← chosen T "Observe" Γ [] [x]
  let eq ← chosen T "Represent" Γ [] [x]
  let kick ← chosen T "Kick" Γ [] [x]
  let finish ← chosen T "Return" Γ [] [x]
  let other ← chosen T "Return" .nil [] [key]
  let [inner] := DependentMovement.children T kick | throw "missing inner reflexive path"
  let [path] := DependentMovement.children T outer | throw "missing scoped path"
  let [observed] := DependentMovement.children T observe | throw "missing observation"
  let begin : Motion.Endpoint 1 := ⟨literal "Input",.app (literal "Begin") x⟩
  let middle : Motion.Endpoint 1 := ⟨literal "Middle",.app (literal "Running") x⟩
  let first : Motion.Query T := ⟨1,Γ,[],.step begin middle⟩
  let link (flip : Bool) := PathConversion.Use.mk [(goal T eq,flip)] (goal T kick) []
  let steps := [first,goal T finish]
  let zero : Motion.Record T := [.enter (.inr []),.yield ()]
  let start : Motion.Record T := .enter (.inl (.inr (link false,kick))) ::
    call T (goal T eq) (sourceProof T eq) ++ .test :: call T inner zero ++ [.yield ()]
  let route : Motion.Record T := .enter (.inr steps) :: call T first start ++
    call T (goal T finish) (sourceProof T finish) ++ [.yield ()]
  let some root := issue T (goal T outer,.inl (.inl outer)) | throw "no guarded step"
  let some transit := issue T (path,.inr steps) | throw "no path link"
  let some opening := issue T (first,.inl (.inr (link false,kick))) | throw "missing transport"
  return [("same scoped route",decide (observed = path)),
    ("one original request",decide (root.inputs = [path])),
    ("ordered steps",decide (transit.inputs = steps)),
    ("conversion then nested path",decide (opening.inputs = [goal T eq,inner])),
    ("inner binder",inner.depth == 2),
    ("execute release",accepted T (goal T outer) (sourceProof T outer (call T path route))),
    ("execute observation",accepted T (goal T observe) (sourceProof T observe (call T path route))),
    ("wrong direction",(issue T (first,.inl (.inr (link true,kick)))).isNone),
    ("missing step",(issue T (path,.inr [first])).isNone),
    ("wrong scope",(issue T (path,.inr [first,goal T other])).isNone),
    ("heterogeneous identity",(issue T (path,.inr [])).isNone)]

def routes : Decode Tests := do
  let go ← chosen T "Go" .nil [] []
  let some root := issue T (goal T go,.inl (.inl go)) | throw "missing outer inference"
  let [q,_] := root.inputs | throw "unexpected dependent request list"
  let some h := (List.finRange q.assumptions.length).head? | throw "missing assumption"
  let some hypothesis := Motion.suggest T (Motion.allowance T.entry)
    (.assumption q.context q.assumptions h) | throw "invalid assumption"
  let some supplied := issue T (goal T hypothesis,.inl (.inl hypothesis))
    | throw "missing native hypothesis"
  return [("scoped requests",root.inputs == DependentMovement.children T go),
    ("assumption leaf",supplied.inputs.isEmpty),
    ("wrong question",(issue T (q,.inl (.inl hypothesis))).isNone)] ++
    (← DependentMovement.controls T)

def validate (name : String) (docs : Files Atom) : Decode Nat := do
  let t ← Motion.read docs.library docs.main none Motion.infer
  if name == "Bad" then
    unless Motion.refuted t do throw "missing off-index refutation"
    return 1
  unless (propose t.entry (Motion.allowance t.entry) t.declarations).isSome do
    throw "no native declaration receipt"
  let checks ← if name == "Main" then routes t else typedPaths t
  let failures := checks.filter (!·.2)
  unless failures.isEmpty do throw s!"{name} rejected {failures.map Prod.fst}"
  return checks.length

end Paths

def validate (name : String) (docs : Files Atom) : Decode Nat := do
  if name ∈ ["Main","Bad","TypedPaths"] then return ← Paths.validate name docs
  let readings ← inspect docs
  if readings.isEmpty then throw "no replayed declaration reading"
  let results ← readings.mapM fun c => checks c.reading name
  let failures := results.flatten.filter (!·.2)
  unless failures.isEmpty do throw s!"{name} rejected {failures.map Prod.fst}"
  return results.flatten.length

/-- A path crosses a different sort at its intermediate endpoint.
Both member actions share the caller but use their own member slot. -/
def memberRoutes := include_str "../../../../../metta/gslt/examples/MemberRoutes.module"

section Members

open DependentMovement (chosen literal goal children sourceProof accepted)
open Motion (Query Record Ticket)
open ConstructorNames (collTy collLit)

def pathFor (T : Motion.Theory) (x : Term 0) : Query T :=
  ⟨0,.nil,[],.path ⟨literal "Item",.app (literal "Probe") x⟩
    ⟨literal "Verdict",literal "Done"⟩⟩

def leg (T : Motion.Theory) (first last : Ticket T) : Record T :=
  .enter (.inr [goal T first,goal T last]) ::
    DependentMovement.call T (goal T first) (sourceProof T first) ++
    DependentMovement.call T (goal T last) (sourceProof T last) ++ [.yield ()]

def answer (T : Motion.Theory) (root step : Ticket T) (ps : Record T) : Bool :=
  accepted T (goal T root) (sourceProof T root
    (DependentMovement.call T (goal T step) (sourceProof T step ps)))

def memberChecks (docs : Files Atom) : Decode Nat := do
  let T ← Motion.read docs.library docs.main none Motion.infer
  let fuel := Motion.allowance T.entry
  unless (propose T.entry fuel T.declarations).isSome do throw "untyped collection movement"
  let a : Term 0 := literal "A"
  let b : Term 0 := literal "B"
  let c : Term 0 := literal "C"
  let set := collLit .hashSet (literal "Item" : Term 0)
  let vectorOf := collLit .vec (literal "Item" : Term 0)
  let atSet := fun xs => chosen T "Every" .nil [] [set xs]
  let single ← atSet [a]
  let repeated ← atSet [a,a]
  let two ← atSet [a,c]
  let bad ← atSet [a,b]
  let empty ← atSet []
  let slots ← chosen T "AllSlots" .nil [] [vectorOf [a,a]]
  let first ← chosen T "Start" .nil [] [a]
  let last ← chosen T "Finish" .nil [] []
  let other ← chosen T "Start" .nil [] [c]
  let endC ← chosen T "Other" .nil [] []
  let route := fun x first last =>
    DependentMovement.call T (pathFor T x) (leg T first last)
  let left := route a first last
  let right := route c other endC
  let submit := fun label => chosen T label .nil [] []
  let good ← submit "Good"
  let pair ← submit "Pair"
  let wrong ← submit "Bad"
  let vacuous ← submit "Empty"
  let twice ← submit "Twice"
  let Γ : Context 1 := .snoc .nil (collTy .hashSet (literal "Item"))
  let checks := [
    ("actual path",answer T good single left),
    ("empty carrier",answer T vacuous empty []),
    ("two paths",answer T pair two (left ++ right)),
    ("set duplicate",answer T twice repeated left),
    ("vector duplicate",accepted T (goal T slots) (sourceProof T slots (left ++ left))),
    ("ordered children",decide (children T two = [pathFor T a,pathFor T c])),
    ("unresolved carrier",(Motion.named T fuel "Every" Γ [] [.var 0]).isEmpty),
    ("wrong family",(Motion.named T fuel "Every" .nil [] [vectorOf [a]]).isEmpty),
    ("missing vector visit",!accepted T (goal T slots) (sourceProof T slots left)),
    ("extra set visit",!answer T twice repeated (left ++ left)),
    ("no member proof",!answer T good single []),
    ("no second path",!answer T pair two left),
    ("reverse paths",!answer T pair two (right ++ left)),
    ("wrong route",!answer T wrong bad (left ++ right)),
    ("wrong end",!answer T good single (route a first endC)),
    ("same answer, wrong carrier",!answer T good repeated left)]
  let failures := checks.filter (!·.2)
  unless failures.isEmpty do throw s!"member proof failures {failures.map Prod.fst}"
  return checks.length

end Members

end Mettapedia.Validation.GSLT.AuthoredMotion
