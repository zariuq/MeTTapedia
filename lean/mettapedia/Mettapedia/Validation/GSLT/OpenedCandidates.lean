module

public import Mettapedia.Validation.GSLT.ReceiptAssignment
public import Mettapedia.Validation.GSLT.MovementReceipt
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ContextualApplications
public import Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching
public import Mettapedia.GSLT.Compilation.Correctness.CollectionComputation

/-!
# Recovering the actual arguments of a rule under binders

An occurrence of F applied to local names determines an abstraction.
Read those names at the source position of the occurrence. The result
is only a proposed assignment. The typed site and the actual operands
of the submitted sequent independently check every proposal.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.MovementReceipt

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.MeTTaIL Syntax
open DependentJudgments

def contextualArguments (ambient : Nat) (m : Movements.Movement)
    (source target : Pattern) : List (List Pattern) := do
  let row : RewriteRule := ⟨m.label,m.context,[],m.left,m.right,none⟩
  let side := if m.producesEquation then ContextualApplications.Endpoints.equation else .rewrite
  let .ok r := (ContextualApplications.collect side row).run' [] | []
  let some spec := r.bindings | []
  -- A residual may move under a binder on just one side of an equation.
  -- Its occurrence at the root supplies a closed spine for matching.
  -- The typed instance must still reproduce both operands at their scopes.
  let roots := r.typeContext.filterMap fun (x,_) =>
    if !spec.dependencies.any (fun d => d.1 == x) &&
        (Match.captureDepth x 0 r.left == some 0 || Match.captureDepth x 0 r.right == some 0)
    then some (x,[]) else none
  let spec := {spec with dependencies := spec.dependencies ++ roots}
  let initial := ScopedRuleMatching.matchRuleAt r spec ambient source
  let through := initial.flatMap fun bs =>
    ScopedRuleMatching.matchAt r spec ambient .right [] 0 bs r.right target
  let back := ScopedRuleMatching.matchAt r spec ambient .right [] 0 [] r.right target
  let bs ← initial ++ through ++ back
  let some args := m.context.mapM (fun (x,_) => do
    let value ← ScopedRuleMatching.lookup bs x
    -- Occurrence arguments are numbered in application order.
    -- In a nested lambda the first argument is the outermost binder.
    let arity := value.dependencies.length
    let spine := (List.range arity).reverse.map Pattern.bvar
    let body ← RuleBinding.instantiateValue? value ambient arity spine
    return value.dependencies.foldr (fun _ p => Pattern.lambda none p) body)
    | []
  return args

/-- Intermediates determined by a guard need not occur at either
endpoint. Use the submitted tuples and step endpoints to propose their
values. The line checker still requires a proof of each such premise. -/
def clues (T : Motion.Theory) (n : Nat) (p : ParametricDecode.Hypothesis TypeExpr)
    (evidence : Mettapedia.Languages.MeTTa.OSLFCore.Atom) : List (Pattern × Pattern) :=
  let pair := fun (args : List Pattern) (observed : List Mettapedia.Languages.MeTTa.OSLFCore.Atom) =>
    match values T n [] observed with
    | .error _ => []
    | .ok xs => args.zip (xs.map Prod.fst)
  match p,evidence with
  | .each _ _ inner,.expression (.symbol "each-proof" :: replies) =>
    (replies.head?.map (clues T n inner)).getD []
  | .call c,.expression [.symbol "fact",_,_,.expression (.symbol "tuple" :: xs)] => pair c.args xs
  | .proving _ [] _ x y,.expression [.symbol "step",_,l,r,_]
  | .proving _ [] _ x y,.expression [.symbol "prove",_,l,_,r,_] => pair [x,y] [l,r]
  | _,_ => []

def fromPremises (T : Motion.Theory) (n : Nat) (m : Movements.Movement)
    (s t : Pattern) (rows : List Mettapedia.Languages.MeTTa.OSLFCore.Atom) : List (List Pattern) := do
  let pairs := (m.premises.zip rows).flatMap fun (p,record) => clues T n p record
  if pairs.isEmpty then [] else
    let bs ← Match.matchArgs (m.left :: m.right :: pairs.map Prod.fst) (s :: t :: pairs.map Prod.snd)
    let some args := m.context.mapM (fun (x,_) => Match.Bindings.lookup bs x) | []
    return args

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)

/-- Read the output of each submitted proof in depth-first visit order.
Opening the surrounding abstractions here constructs a proposal only.
The regular premise check later reads the entire proof at its own site. -/
def localResults : Atom → Option (List Atom)
  | .expression (.symbol "each-proof" :: ps) | .expression (.symbol "each-at" :: _ :: ps) => do
    return (← ps.mapM localResults).flatten
  | .expression [.symbol "scope",.expression (.symbol "sorts" :: xs),body] => do
    let mut term := body
    let mut binders := []
    for _ in xs do
      let .expression [.symbol x,p] := term | none
      let _ ← (binder x).toOption
      term := p
      binders := x :: binders
    let output ← match term with
      | .expression [.symbol "step",_,_,y,_]
      | .expression [.symbol "prove",_,_,_,y,_] => pure y
      | _ => none
    return [binders.foldl (fun t x => .expression [.symbol x,t]) output]
  | .expression [.symbol "step",_,_,y,_]
  | .expression [.symbol "prove",_,_,_,y,_] => some [y]
  | _ => none

/-- The place of the only parameter with a value for each member of the only
premise. -/
def replyAt (row : MovementTelescopes.Movement) : Option Nat := do
  let [_] := row.premises | none
  let own := fun x => 0 < Motion.LocalReplies.level (Motion.outcome row) row.premises x
  let [j] := (List.range row.context.length).filter fun j => (row.context[j]?).any (own ·.1) | none
  return j

def localAssignment (T : Motion.Theory) {n : Nat} (i : T.Index)
    (source : Nat) (rows : List Atom)
    (hints : ReceiptAssignment.Clues n) : Option (List (Term n)) := do
  let row ← rows.head?
  let replies ← (← localResults row).mapM fun token => do
    return (← (value T n [] token).toOption).2
  let scheme := T.atIndex i
  let ty ← slotTypeAt scheme.telescope source
  let (.vec,a) ← collElement? ty | none
  let earlier ← (List.range source).mapM fun j => hints.lookup (scheme.size - 1 - j)
  let σ ← vector source earlier
  let actual := ConstructorNames.collLit .vec
    (Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.subst σ a) replies
  ReceiptAssignment.assignment scheme.size ((scheme.size - 1 - source,actual) :: hints)

/-- The selected occurrence can supply a parameter that never occurs
at either endpoint. Recover its body under the actual formal binders.
This proposes arguments only. The issued call must still admit the
specific occurrence under the installed provider. -/
def fromMembers {n : Nat} {ds : Signature} (scheme : Motion.Scheme ds)
    (rows : List Atom) (hints : ReceiptAssignment.Clues n) : ReceiptAssignment.Clues n := Id.run do
  let memberIndex : Atom → Option Atom
    | .expression [.symbol "member-proof",i] | .expression [.symbol "member-at",_,i] => some i
    | _ => none
  unless rows.any (fun x => (memberIndex x).isSome) do
    return hints
  let written := (scheme.premises (fun i => .var i) scheme.telescope []).children
  let mut found := hints
  for (p,row) in written.zip rows do
    let some index := memberIndex row | continue
    let .ok j := natural index | continue
    let .judgment call := p.goal | continue
    let [.var pos,item] := forward call.values | continue
    let depth := p.depth - scheme.size
    if pos.val < depth then continue
    let some input := found.lookup (pos.val-depth) | continue
    let some (k,_,items) := ConstructorNames.unfoldCollLit (Motion.applySlots input) | continue
    let some value := (PremiseValues.Classes.equality.visits k items)[j]? | continue
    if depth = 0 then found := found ++ ReceiptAssignment.extract false n 0 item value
  return found

def openedCandidates (T : Motion.Theory) {n : Nat} (Γ : Context n) (q : Motion.Query T)
    (equation : Bool) (label : String) (s t : Pattern) (rows : List Mettapedia.Languages.MeTTa.OSLFCore.Atom)
    (goal : Motion.Goal T.judgments n) (hs : List (Call T.judgments n)) (parents : List (Motion.Query T)) :
    List (Motion.Ticket T × List (String × Term n) × List (ParametricDecode.Hypothesis TypeExpr)) :=
  ((List.finRange T.source.sites.length).zip T.source.sites).flatMap fun (i,site) => do
    let .movement row := site.statement | []
    if row.producesEquation != equation || row.label != label then []
    else
      let names := row.context.map Prod.fst
      let extra := match row.ordinary? with
        | some m => contextualArguments n m s t ++ fromPremises T n m s t rows
        | none => []
      let direct := fun (lhs vs : List Pattern) => (Match.matchArgs lhs vs).filterMap fun bs =>
        names.mapM fun x => Match.Bindings.lookup bs x
      let raw := extra ++ direct [row.left,row.right] [s,t] ++ direct [row.left] [s] ++ direct [row.right] [t]
      let assignments := raw.eraseDups.filterMap fun args =>
        readTelescope T.entry (n := n) (fun _ => none) (T.atIndex i).telescope Fin.elim0 args
      let hints := ReceiptAssignment.inputs (T.atIndex i) goal parents
      let hints := fromMembers (T.atIndex i) rows hints
      let proposals :=
        if let some j := replyAt row then
          if row.premises.length != rows.length then [] else (localAssignment T i j rows hints).toList
        else if ReceiptAssignment.hasOmissions row then (omitted T Γ row rows hints).toList
        else if rows.length != row.premises.length then []
        else assignments ++ ReceiptAssignment.assignments (T.atIndex i).size hints
      proposals.eraseDups.filterMap fun xs => do
        let ticket ← ReceiptAssignment.ticket T i Γ hs xs
        let actual := (Motion.activate T ticket.citation).result
        guard (actual = q ∨ Motion.Display.agrees T (Motion.allowance T.entry) actual q)
        return (ticket,names.zip xs,row.premises)

end Mettapedia.Validation.GSLT.MovementReceipt
