module

public import Mettapedia.GSLT.Compilation.Correctness.SharedMemberSteps
public import Mettapedia.GSLT.Compilation.Correctness.SharedJudgmentExecution
public import Mettapedia.GSLT.Compilation.Correctness.RequestAdmission
public import Mettapedia.Validation.GSLT.IndexedMembers

/-!
# Collection values and dependent tickets in one unified endpoint

The question is supplied independently of the certificate. One single
dependent evaluator accepts collection clauses, dependent-indexed
tickets, cross-predicate calls and genuinely dependent collections
(`AllClosed`-style), and refuses counterfeits with a wrong value,
wrong fiber or wrong issuer.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.CollectionJudgments

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open DependentJudgments (chosen allowance leaf node result)

def direct :=
  IndexedMembers.variant ("Shared(Points()) Judgments { audit[x:Bag]; } " ++
    "Inferences { Audit . |- audit(\"Bunch\"({\"A\"()})); }")

def collection (name : String) : Pattern :=
  .apply "Bunch" [.collection .hashBag [.apply name []] none]

def use (name : String) : RelationReads.Use := ⟨"audit",[collection name],[collection name]⟩

def ticket (name : String) : RelationReads.Use :=
  let sample := Pattern.apply name []
  RelationReads.Use.mk "ticket" [sample] [sample,.apply "Issue" [sample]]

def controls (files : ModuleGrammar.Files Atom) : Decode (List (String × Bool)) := do
  let r ← SharedJudgments.read files
  let l := r.language
  let some proof := DependentJudgments.propose l.entry (allowance l.entry) l.declarations
    | throw "no declaration proof for the unified language"
  let audit ← chosen l "Audit" .nil []
  let entry ← chosen l "First" .nil []
  let native := leaf l audit
  let indexed := leaf l entry
  let check := fun u log => r.replay r.empty u proof log
  return [
    ("all declarations",r.declarations proof),
    ("all labels",l.instructions.map (·.label) == ["First","Second","Other","Mark","Audit"]),
    ("collection proof",check (use "A") native),
    ("indexed proof",check (ticket "A") indexed),
    ("collection operand",!check (use "B") native),
    ("indexed operand",!check (ticket "B") indexed),
    ("wrong collection ticket",!check (use "A") indexed),
    ("wrong indexed ticket",!check (ticket "A") native),
    ("unknown collection",!check (use "Unknown") native),
    ("missing collection evidence",!check (use "A") native.tail)]

def joint (reverse : Bool := false) :=
  let tests := if reverse then "marked(x), ready(x)" else "ready(x), marked(x)"
  IndexedMembers.variant ("Shared(Points()) " ++
    "Terms { Check. p:Point |- \"check\" p : Answer; } " ++
    "Judgments { audit[x:Bag]; copy[x:Point]; ready[x:Point]; } " ++
    "Inferences { Audit. |- audit(\"Bunch\"({\"A\"()})); " ++
    "Copy. | audit(\"Bunch\"({\"A\"()})), audit(\"Bunch\"({\"A\"()})) |- copy(\"A\"()); " ++
    "Forward. | copy(\"A\"()) |- ready(\"A\"()); } " ++
    "Rewrites { Checked. x:Point | " ++ tests ++ " |- \"Check\"(x) ~> \"Done\"(); }")

def crossed := (joint false).replace "Forward. | copy"
  "Forward. | ticket(\"A\"(),\"Issue\"(\"A\"())), copy"

def treeNode (l : DependentJudgments.Language) (t : DependentJudgments.Ticket l)
    (children : List (DependentJudgments.Request l.judgments × DependentJudgments.Record l)) :
    DependentJudgments.Record l :=
  .enter t :: .test :: children.flatMap (fun (q,log) => .push q :: log ++ [.pop ()]) ++ [.yield ()]

def applies (files : ModuleGrammar.Files Atom) : Decode (List (String × Bool)) := do
  let r ← SharedJudgments.read files
  let l := r.language
  let caller := r.empty
  let some e := DependentJudgments.propose l.entry (allowance l.entry) caller.requirements
    | throw "no checked ambient context"
  let audit ← chosen l "Audit" .nil []
  let copy ← chosen l "Copy" .nil []
  let out ← chosen l "Forward" .nil []
  let firstTicket ← chosen l "First" .nil []
  let secondTicket ← chosen l "Second" .nil []
  let badTicket ← chosen l "Other" .nil []
  let a := Pattern.apply "A" []
  let claims := RelationReads.Use.mk "ready" [a] [a]
  let jobs := (DependentJudgments.activate l out.citation).obligations.children
  let recorded (auditCount : Nat) (ticket : DependentJudgments.Ticket l) : r.Reply :=
    let copyLog := treeNode l copy (List.replicate auditCount (result l audit, leaf l audit))
    let children := match jobs with
      | [earlier,last] => [(earlier, leaf l ticket), (last, copyLog)]
      | [last] => [(last, copyLog)]
      | _ => []
    DependentJudgments.Guards.CitationFor.mk claims (treeNode l out children)
  let first ← IndexedMembers.citation l "A" "First"
  let second ← IndexedMembers.citation l "A" "Second"
  let wrong ← IndexedMembers.citation l "A" "Other"
  let both := recorded 2 firstTicket
  let other := recorded 2 secondTicket
  let forged := recorded 2 badTicket
  let one := recorded 1 firstTicket
  let supports := r.issue caller .empty e
  let host ← r.objects
  let answer : DependentJudgments.Term caller.depth := .const (Lean.Name.mkSimple "Answer")
  let some q := r.boundary caller answer answer | throw "no answer boundary"
  let source := Pattern.apply "Check" [a]
  let target := Pattern.apply "Done" []
  let fuel := allowance l.entry
  let give := DependentJudgments.propose l.entry fuel
  let form (x : Pattern) := DependentJudgments.Objects.admitWith l.entry caller.context x answer give
  let some input := form source | throw "ill-typed subject of Check"
  let some output := form target | throw "ill-typed result of Check"
  let hints := input.advice answer fuel
  let domain : DependentJudgments.Objects.Domain := DependentJudgments.Objects.ordinary l.entry
  let run (ps : List r.Reply) : Option Pattern := do
    let v ← r.submit caller e ps
    let x ← (host.moves q .empty domain v hints input give 1).head?
    return x.target
  let final := some target
  let bs := [("x",a)]
  let proof := ReferenceStep.Witness.rule 3 bs [.base bs,.base bs]
  let choices := ResolvedCollections.table r.entry.literals host.reading 0
  let typed ps pos := (r.submit caller e ps).any fun v => choices.any fun site =>
    site.offer.position.val == pos &&
      (host.check q .empty domain v hints input output proof [site.offer] 1).isSome
  let additional := if jobs.length = 2 then [
    ("second indexed witness",run [first,other] == final),
    ("all four proofs",([first,second].all fun p => [both,other].all fun q => typed [p,q] 3)),
    ("wrong indexed witness",(supports [first,forged]).isNone)] else []
  return additional ++ [
    ("all clauses retained",l.instructions.map (·.label) ==
      ["First","Second","Other","Mark","Audit","Copy","Forward"]),
    ("typed movement",typed [first,both] 3),
    ("other source occurrence",!typed [first,both] 2),
    ("missing typed proof",!typed [first] 3),
    ("truncated typed certificate",!typed [first,one] 3),
    ("joint proof",run [first,both] == final),
    ("other proof",run [second,both] == final),
    ("repeated occurrence",(supports [first,one]).isNone),
    ("changed index",(supports [wrong,both]).isNone),
    ("missing indexed call",(run [both]).isNone),
    ("missing collection call",(run [first]).isNone),
    ("no supplied answers",(run []).isNone)]

def scopedCall (scope : String) := (joint false).replace "Forward. | copy(\"A\"())" ("Forward. | " ++ scope)

def scopedExamples : List (String × Nat) :=
  [(scopedCall "fresh z:Point in {with copy(z) in {copy(z)}}",1),
   (scopedCall "fresh a:Point in {with copy(a) in {copy(a)}}",1),
   (scopedCall "fresh z:Point in {with copy(\"A\"()) in {with copy(z) in {copy(z)}}}",2),
   (scopedCall "fresh z:Point in {copy(z)}",0)]

def scopeChecks (files : ModuleGrammar.Files Atom) (count : Nat) : Decode (List (String × Bool)) := do
  let r ← SharedJudgments.read files
  let l := r.language
  let caller := r.empty
  let some e := DependentJudgments.propose l.entry (allowance l.entry) caller.requirements
    | throw "no checked ambient context"
  let out ← chosen l "Forward" .nil []
  let [child] := (DependentJudgments.activate l out.citation).obligations.children
    | throw "expected a single scoped call"
  let a := Pattern.apply "A" []
  let wanted := RelationReads.Use.mk "ready" [a] [a]
  let check := fun i =>
    if h : i < child.assumptions.length then
      match DependentJudgments.suggest l (allowance l.entry)
          (.hypothesis child.context child.assumptions ⟨i,h⟩) with
      | none => false
      | some hyp =>
        let answer : r.Reply := ⟨wanted, treeNode l out [(child, leaf l hyp)]⟩
        (r.issue caller .empty e [answer]).isSome
    else false
  let localCaller : r.Caller := ⟨child.depth, child.context, child.assumptions⟩
  let escapeUse := RelationReads.Use.mk "copy" [.bvar 1] [.bvar 1]
  let wrongSort := RelationReads.Use.mk "copy" [.apply "Done" []] [.apply "Done" []]
  let wrongProof := match r.request r.empty wrongSort with
    | none => true
    | some q => (DependentJudgments.propose l.entry (allowance l.entry) q.guards).isNone
  return [
    ("bound depth",child.depth == 1),
    ("ordered assumptions",child.assumptions.length == count),
    ("active hypothesis",check 0 == (count > 0)),
    ("wrong hypothesis",!check 1),
    ("out of range",!check 2),
    ("local escape",(r.request localCaller escapeUse).isNone),
    ("wrong slot sort",wrongProof)]

def singletonInput (i y : Pattern) : Pattern :=
  .apply "Check" [i,.collection .hashBag [y] none]

/-- Exercise the rewritten subject at exactly the scope of its caller.
The second ambient name has type El of the first, and its membership
proof is available only in the extended hypothesis list. -/
def localMembers {files : ModuleGrammar.Files Atom} (r : SharedJudgments.Reading files)
    (p : r.ObjectProgram) : Decode (List (String × Bool)) := do
  let l := r.language
  let e := l.entry
  let fuel := allowance e
  let give := DependentJudgments.propose e fuel
  let Γ : DependentJudgments.Context 2 :=
    .snoc (.snoc .nil (.const (Lean.Name.mkSimple "U")))
      (.app (.const (Lean.Name.mkSimple "El")) (.var 0))
  let a := Pattern.bvar 1
  let x := Pattern.bvar 0
  let u := RelationReads.Use.mk "closed" [a,x] [a,x]
  let some fact := DependentJudgments.readCall e l.judgments (n := 2) (fun _ => none)
      ⟨"closed",[a,x]⟩ | throw "missing local declaration"
  let caller : r.Caller := ⟨2,Γ,[fact]⟩
  let empty : r.Caller := ⟨2,Γ,[]⟩
  let some proof := DependentJudgments.suggest l fuel (.hypothesis Γ [fact] ⟨0,Nat.zero_lt_succ _⟩)
    | throw "no typed local proof"
  let reply : r.Reply := ⟨u,leaf l proof⟩
  let some context := give caller.requirements | throw "missing local context"
  let some support := r.submit caller context [reply] | throw "unverified local answer"
  let answer : DependentJudgments.Term caller.depth := .const (Lean.Name.mkSimple "Answer")
  let ⟨goals,_⟩ ← DependentJudgments.Guards.selected (r.boundary caller answer answer)
    "missing local sorts"
  let some start := DependentJudgments.Objects.admitWith e caller.context (singletonInput a x) answer give
    | throw "local dependent input is unformed"
  let hints := start.advice answer fuel
  let moves := p.moves goals .empty (DependentJudgments.Objects.ordinary e) support hints start give 1
  return [
    ("an open dependent member uses its own hypothesis",
      moves.any (fun z => z.target == .apply "Done" [])),
    ("a local answer cannot escape its hypothesis",!r.approved empty reply),
    ("ambient variables retain their order",
      (DependentJudgments.Objects.admitWith e caller.context (singletonInput x a) answer give).isNone),
    ("ambient index outside the caller",
      (DependentJudgments.Objects.admitWith e caller.context (singletonInput a (.bvar 2)) answer give).isNone)]

/-- Use the checked object grammar of this application. The erased
categories alone allow an unsound contraction on the mixed bag. -/
def objectSteps {files : ModuleGrammar.Files Atom} (r : SharedJudgments.Reading files)
    (z o : r.Record) : Decode (List (String × Bool)) := do
  let p ← r.objects
  let e := r.language.entry
  let fuel := allowance e
  let give := DependentJudgments.propose e fuel
  let nat := Pattern.apply "Nat" []
  let bool := Pattern.apply "Bool" []
  let zero := Pattern.apply "Zero" []
  let one := Pattern.apply "One" []
  let tt := Pattern.apply "Tt" []
  let answer : DependentJudgments.Term 0 := .const (Lean.Name.mkSimple "Answer")
  let some q := r.boundary r.empty answer answer | throw "no boundary for answers"
  let some receipt := give r.empty.requirements | throw "no scope evidence"
  let cite := fun x => RelationReads.Use.mk "closed" [nat,x] [nat,x]
  let first : r.Reply := ⟨cite zero,z⟩
  let second : r.Reply := ⟨cite one,o⟩
  let some support := r.submit r.empty receipt [first,second] | throw "unverified answers"
  let some single := r.submit r.empty receipt [first] | throw "unverified first answer"
  let pack (op : String) (k : CollType) (index : Pattern) (xs : List Pattern) (ys : List Pattern) :
      MemberPresentations.Visit := ⟨.apply op [index] .hole [],k,xs,ys⟩
  let xs := [zero,one,zero]
  let bag := pack "Check" .hashBag nat xs xs
  let both := pack "CheckSet" .hashSet nat xs (MemberPresentations.members .hashSet xs)
  let duplicate := pack "CheckSet" .hashSet nat xs xs
  let dropped := pack "Check" .hashBag nat xs [zero,one]
  let mixed := (pack "Check" .hashBag nat [zero,tt] []).input
  let crossed := (pack "Check" .hashBag bool [zero] []).input
  let covered := (pack "Check" .hashBag bool [tt] []).input
  let form (y : Pattern) := DependentJudgments.Objects.admitWith e .nil y answer give
  let some admitted := form bag.input | throw "no bag formation"
  let some wellTyped := form covered | throw "no Boolean formation"
  let hints := admitted.advice answer fuel
  let domain : DependentJudgments.Objects.Domain := DependentJudgments.Objects.ordinary e
  let marks : MemberConversion.Marks := p.signature.terms.map fun g name => name == g.label
  let via (original : List Pattern) (site : MemberPresentations.Visit) : Option (List ((Nat × Nat) × Bool × Pattern)) := do
    let x ← form (site.context.fill (MemberPresentations.carrier site.kind original))
    let hints := x.advice answer fuel
    let choices := p.memberSteps q .empty domain support original site hints marks x give give give 1
    return choices.map fun (step : p.MemberStep q .empty domain support original site) =>
      let y := step.event
      let again := p.check q .empty domain support hints y.input y.output y.proof y.data 1
      let missing := p.check q .empty domain support hints y.input y.output y.proof [] 1
      let choice := match y.proof with
        | .rule i _ [.forAll ws] => (i,ws.length)
        | .rule i _ ws => (i,ws.length)
        | _ => (0,0)
      (choice,again.isSome && missing.isNone,y.target)
  let run (site : MemberPresentations.Visit) := via site.written site
  let alt := Pattern.apply "ZeroAlias" []
  let once := pack "CheckSet" .hashSet nat [zero,zero] [zero]
  let singleAlias := pack "CheckSet" .hashSet nat [zero] [zero]
  let pairReps := pack "CheckSet" .hashSet nat [zero,zero,one] [zero,one]
  let doubled := pack "CheckSet" .hashSet nat [zero,alt] [zero,alt]
  let doneAt (n : Nat) (original : List Pattern) (site : MemberPresentations.Visit) :=
    (via original site).any fun steps => steps == [((2,n),true,.apply "Done" [])]
  let some bs := run bag | throw "no input bag"
  let some ss := run both | throw "no input set"
  let ops := (ResolvedCollections.table r.entry.literals p.reading 0).map fun v =>
    (v.offer.position.val,v.result.source.name)
  let structural := ResolvedCollections.answers r.entry.literals p.reading (support.provider .empty)
    (OpenTypingSearch.typed p.signature .empty) [] q.input q.output mixed 1
  let fewer := p.moves q .empty domain single hints admitted give 1
  let results : List (String × Bool) := [
    ("one formation at each source occurrence",
      ops == [(0,"EachBag"),(1,"PeelBag"),(2,"EachSet")]),
    ("the three bag positions give independent remainders",
      bs.map Prod.fst == [(0,3),(1,1),(1,1),(1,1)]),
    ("the set has one proof per distinct member",
      ss.map Prod.fst == [(2,2)] && ss.map (·.2.2) == [.apply "Done" []]),
    ("the alias and its definition need one citation in either order",
      doneAt 1 [alt,zero] once && doneAt 1 [zero,alt] once),
    ("a singleton uses the proof of its equal representative", doneAt 1 [alt] singleAlias),
    ("a second class remains distinct",
      doneAt 2 [alt,zero,one] pairReps && doneAt 2 [zero,alt,one] pairReps),
    ("no predicate may separate the two aliases",
      !MemberConversion.separates r.entry.literals p.signature [(· == "Zero"), (· == "ZeroAlias")] doubled),
    ("a stable head predicate separates One",
      HeadSeparation.check (· == "One") r.entry.literals p.signature &&
      !HeadSeparation.check (· == "Zero") r.entry.literals p.signature),
    ("a conversion cannot change One to Zero", (via [one] singleAlias).any List.isEmpty),
    ("a bag keeps both convertible positions",
      (via [alt,one,zero] bag).any fun steps => steps.map Prod.fst == [(0,3),(1,1),(1,1),(1,1)]),
    ("all proofs need their formation", (bs ++ ss).all (·.2.1)),
    ("a bag cannot drop a repeated member", (run dropped).any List.isEmpty),
    ("a set cannot duplicate a citation", (run duplicate).any List.isEmpty),
    ("missing answer leaves just the two Zero choices",
      fewer.length == 2 && fewer.all (fun z => z.target != .apply "Done" [])),
    ("an answer cannot borrow its sibling's proof", (r.submit r.empty receipt [⟨cite one,z⟩]).isNone),
    ("a formed value can lack a judgment", (p.moves q .empty domain support
        (wellTyped.advice answer fuel) wellTyped give 1).isEmpty),
    ("a heterogeneous tail fools only the structural test",
      !structural.isEmpty && (form mixed).isNone &&
        (p.answers q .empty domain support hints mixed 1).isEmpty),
    ("wrong element fibre", (form crossed).isNone),
    ("the incompatible member is in the second cell of the second field",
      DependentJudgments.Objects.mismatch e .nil mixed answer 3 == some [2,3,2]),
    ("the wrong index already fails at the first cell",
      DependentJudgments.Objects.mismatch e .nil crossed answer 2 == some [2,2]),
    ("a short search cannot refute a well-formed subject",
      match DependentJudgments.Objects.review e .nil bag.input answer 3 (fun _ => none) with
      | .pending => true
      | _ => false)]
  return results ++ (← localMembers r p)

def dependentCollectionSource :=
  include_str "../../../../../metta/gslt/examples/DependentCollections.module"

/-- Both outside endpoints are Done. The only possible distinction
is the demanded object of the nested step. -/
def nestedSource := dependentCollectionSource.replace "    Rewrites {" "    Rewrites {
      ThroughBag : if \"Check\"(\"Nat\"(), {\"Zero\"(), \"One\"()}) ~> \"Check\"(\"Nat\"(), {\"One\"()})
        then \"Done\"() ~> \"Done\"();
      ThroughMixed : if \"Check\"(\"Nat\"(), {\"Zero\"(), \"Tt\"()}) ~> \"Check\"(\"Nat\"(), {\"Tt\"()})
        then \"Done\"() ~> \"Done\"();"

def nestedSteps (files : ModuleGrammar.Files Atom) : Decode (List (String × Bool)) := do
  let r ← SharedJudgments.read files
  let p ← r.objects
  let e := r.language.entry
  let fuel := allowance e
  let give := DependentJudgments.propose e fuel
  let answer : DependentJudgments.Term 0 := .const (Lean.Name.mkSimple "Answer")
  let some q := r.boundary r.empty answer answer | throw "no boundary for answers"
  let some receipt := give r.empty.requirements | throw "no scope evidence"
  let zero ← chosen r.language "ClosedZero" .nil []
  let args := [Pattern.apply "Nat" [], Pattern.apply "Zero" []]
  let reply : r.Reply := ⟨⟨"closed",args,args⟩,leaf r.language zero⟩
  let some v := r.submit r.empty receipt [reply] | throw "no verified answer"
  let s := Pattern.apply "Done" []
  let some x := DependentJudgments.Objects.admitWith e .nil s answer give
    | throw "no formation of the outside endpoint"
  let bag := Pattern.apply "Check" [.apply "Nat" [],.collection .hashBag [] none]
  let some field := DependentJudgments.Objects.admitWith e .nil bag answer give
    | throw "missing collection declaration"
  let h := field.advice answer fuel
  let domain : DependentJudgments.Objects.Domain := DependentJudgments.Objects.ordinary e
  let bare := ResolvedCollections.answers r.entry.literals p.reading (v.provider .empty)
    (OpenTypingSearch.typed p.signature .empty) [] q.input q.output s 2
  let typed := p.moves q .empty domain v h x give 2
  let order := AuthoredStages.RuleObservations.positions
  let .error (.inr ⟨selected,issue⟩) := r.review r.empty
    | throw "the bad field was missed when reading the declaration"
  return [
    ("the conflict is in the first premise of ThroughMixed",
      issue.position.val == 1 && (selected.signature.rewrites.get issue.position).name == "ThroughMixed" &&
      issue.paths == [(0,[2,3,2])]),
    ("the valid declaration before it is preserved",
      (p.failures r.empty).map (·.position.val) == [1]),
    ("the independent categories cannot see the wrong argument of the child",
      bare.map (fun entry => order entry.1) == [[0,3],[1,3]]),
    ("only the homogeneous child can justify a typed answer",
      typed.map (fun z => order z.proof) == [[0,3]]),
    ("typed replay rejects the hidden mismatch",
      bare.map (fun z => (p.check q .empty domain v h x x z.1 z.2.2 2).isSome) == [true,false])]

def dependentCollectionChecks (files : ModuleGrammar.Files Atom) : Decode (List (String × Bool)) := do
  let r ← SharedJudgments.read files
  let l := r.language
  let some proof := DependentJudgments.propose l.entry (allowance l.entry) l.declarations
    | throw "no declaration proof for DependentCollections"
  let nat : DependentJudgments.Term 0 := .const (Lean.Name.mkSimple "Nat")
  let bool : DependentJudgments.Term 0 := .const (Lean.Name.mkSimple "Bool")
  let zero : DependentJudgments.Term 0 := .const (Lean.Name.mkSimple "Zero")
  let one : DependentJudgments.Term 0 := .const (Lean.Name.mkSimple "One")
  let tt : DependentJudgments.Term 0 := .const (Lean.Name.mkSimple "Tt")
  let el := fun a => Tm.app (.const (Lean.Name.mkSimple "El")) a
  let closedZero ← chosen l "ClosedZero" .nil []
  let closedOne ← chosen l "ClosedOne" .nil []
  let emptyBag ← chosen l "EmptyBag" .nil [nat]
  let singleBag ← chosen l "SingleBag" .nil [nat, zero]
  let pairBag01 ← chosen l "PairBag" .nil [nat, zero, one]
  let pairBag10 ← chosen l "PairBag" .nil [nat, one, zero]
  let singleSet ← chosen l "SingleSet" .nil [nat, zero]
  let pairSet01 ← chosen l "PairSet" .nil [nat, zero, one]
  let assumedOne ← chosen l "AssumedOne" .nil [bool, tt]
  let [assumedChild] := (DependentJudgments.activate l assumedOne.citation).obligations.children
    | throw "expected a single assumed child for AssumedOne"
  let [singleAssumed] := DependentJudgments.named l (allowance l.entry) "SingleBag"
      assumedChild.context assumedChild.assumptions [liftClosed bool, liftClosed tt]
    | throw "no unique checked SingleBag under assumed closed(Bool, Tt)"
  let [hypChild] := (DependentJudgments.activate l singleAssumed.citation).obligations.children
    | throw "expected a single hypothesis child for SingleBag"
  let some hypTicket :=
      if h : 0 < hypChild.assumptions.length then
        DependentJudgments.suggest l (allowance l.entry)
          (.hypothesis hypChild.context hypChild.assumptions ⟨0, h⟩)
      else none
    | throw "missing local hypothesis ticket for closed(Bool, Tt)"
  let pNat := Pattern.apply "Nat" []
  let pBool := Pattern.apply "Bool" []
  let pZero := Pattern.apply "Zero" []
  let pOne := Pattern.apply "One" []
  let pTt := Pattern.apply "Tt" []
  let bagUse := fun a xs =>
    let args := [a, Pattern.collection .hashBag xs none]
    RelationReads.Use.mk "allClosed" args args
  let setUse := fun a xs =>
    let args := [a, Pattern.collection .hashSet xs none]
    RelationReads.Use.mk "allClosedSet" args args
  let assumedUse := RelationReads.Use.mk "assumedAll" [pBool, pTt] [pBool, pTt]
  let check := fun u log => r.replay r.empty u proof log
  let singleBagLog := node l singleBag [closedZero]
  let pairBag01Log := node l pairBag01 [closedZero, closedOne]
  let pairBag10Log := node l pairBag10 [closedOne, closedZero]
  let singleSetLog := node l singleSet [closedZero]
  let pairSet01Log := node l pairSet01 [closedZero, closedOne]
  let assumedLog := treeNode l assumedOne
    [(assumedChild, treeNode l singleAssumed [(hypChild, leaf l hypTicket)])]
  let badBoolMismatch := DependentFormation.mismatchAt l.entry.registration zero (el bool)
  let badMixedMismatch := DependentFormation.mismatchAt l.entry.registration tt (el nat)
  let hasForAll := fun (name : String) =>
    (r.entry.language.rewrites.find? (·.name == name)).any fun rw =>
      rw.premises.any fun
        | .forAll "xs" "x" (.relationQuery "closed" _) => true
        | _ => false
  let hasSplice := (r.entry.language.rewrites.find? (·.name == "PeelBag")).any fun rw =>
    match rw.left with
    | .apply "Check" [_, .collection .hashBag [_] (some "rest")] => true
    | _ => false
  let moves ← objectSteps r (leaf l closedZero) (leaf l closedOne)
  return moves ++ [
    ("no closed request conflict in the original language", (r.review r.empty).isOk),
    ("declarations",r.declarations proof),
    ("labels",l.instructions.map (·.label) ==
      ["ClosedZero","ClosedOne","EmptyBag","SingleBag","PairBag","SingleSet","PairSet","AssumedOne"]),
    ("empty bag",check (bagUse pNat []) (leaf l emptyBag)),
    ("singleton bag",check (bagUse pNat [pZero]) singleBagLog),
    ("pair bag",check (bagUse pNat [pZero, pOne]) pairBag01Log),
    ("permuted pair bag",check (bagUse pNat [pOne, pZero]) pairBag10Log),
    ("singleton set",check (setUse pNat [pZero]) singleSetLog),
    ("pair set",check (setUse pNat [pZero, pOne]) pairSet01Log),
    ("assumed local bag",check assumedUse assumedLog),
    ("wrong assumed proof",!check assumedUse (node l assumedOne [closedZero])),
    ("each and splice rewrites",
      r.entry.language.rewrites.map RewriteRule.name == ["EachBag","PeelBag","EachSet"]),
    ("dependent equations",
      r.entry.language.equations.map Equation.name == ["Alias@0","ZeroEq@0"]),
    ("each bag forAll premise",hasForAll "EachBag"),
    ("each set forAll premise",hasForAll "EachSet"),
    ("peel bag splice",hasSplice),
    ("wrong bag proof",!check (bagUse pNat [pZero, pOne]) singleBagLog),
    ("bool zero mismatch",badBoolMismatch),
    ("bool zero refused",!check (bagUse pBool [pZero]) singleBagLog),
    ("heterogeneous tt mismatch",badMixedMismatch),
    ("heterogeneous bag refused",!check (bagUse pNat [pZero, pTt]) pairBag01Log),
    ("heterogeneous set refused",!check (setUse pNat [pZero, pTt]) pairSet01Log)]

def withoutZeroEq := dependentCollectionSource.replace "      ZeroEq . |- \"ZeroAlias\"() = \"Zero\"();\n" ""

/-- The same distinction becomes provable after removing just one law. -/
def separated (files : ModuleGrammar.Files Atom) : Decode (List (String × Bool)) := do
  let r ← SharedJudgments.read files
  let p ← r.objects
  let zero := Pattern.apply "Zero" []
  let alt := Pattern.apply "ZeroAlias" []
  let context := DerivedContexts.OneHoleContext.apply "CheckSet" [.apply "Nat" []] .hole []
  let site : MemberPresentations.Visit := ⟨context,.hashSet,[zero,alt],[zero,alt]⟩
  let mark : String → Bool := (· == "Zero")
  return [
    ("only the type alias remains", p.signature.equations.map (·.name) == ["Alias@0"]),
    ("the value alias is now a separate class", HeadSeparation.check mark r.entry.literals p.signature &&
      MemberConversion.separates r.entry.literals p.signature [mark] site),
    ("both operand orders require two classes",
      !(MemberConversion.assign r.entry.literals p.reading .empty [zero,alt] [zero,zero]).run 1 &&
      !(MemberConversion.assign r.entry.literals p.reading .empty [alt,zero] [zero,zero]).run 1)]

def dependentCollectionRefused (files : ModuleGrammar.Files Atom) : Decode (List (String × Bool)) := do
  let r ← SharedJudgments.read files
  let l := r.language
  let refused := (DependentJudgments.propose l.entry (allowance l.entry) l.declarations).isNone
  return [("ill-typed dependent collection theory refused", refused)]

abbrev Inspect := ModuleGrammar.Files Atom → Decode (List (String × Bool))

def inspect (test : Inspect) (files : ModuleGrammar.Files Atom) : Decode Nat := do
  let results ← test files
  let errors := results.filter (!·.2)
  unless errors.isEmpty do throw s!"failed {errors.map Prod.fst}"
  return results.length

def cases : List (String × Inspect) :=
  [(direct,controls),(joint false,applies),(joint true,applies),(crossed,applies),
   (dependentCollectionSource, dependentCollectionChecks),
   (nestedSource, nestedSteps),(withoutZeroEq, separated),
   (dependentCollectionSource.replace "theory Universe()" "theory BadBool()", dependentCollectionRefused),
   (dependentCollectionSource.replace "theory Universe()" "theory BadHetero()", dependentCollectionRefused)] ++
    scopedExamples.map fun (src,count) => (src,fun files => scopeChecks files count)

def chart (src : String) (test : Inspect) : Decode Nat := do
  let some reader := ModuleGrammar.Notation.moduleReader | throw "missing module grammar"
  let some alternatives := reader.packed ⟨[],src⟩ 8192 some | throw "unfinished typed module chart"
  if alternatives.isEmpty then throw "missing syntax reading"
  return (← alternatives.mapM fun pair => inspect test pair.2).sum

end Mettapedia.Validation.GSLT.CollectionJudgments
