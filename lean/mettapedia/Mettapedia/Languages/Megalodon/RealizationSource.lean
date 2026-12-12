module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
import all Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.OSLF.MeTTaIL.InterpretedContextualStep
import all Mettapedia.OSLF.MeTTaIL.InterpretedContextualStep
import all Mathlib.Data.List.Nodup
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
/-! Source-bound admission contracts for the GSLT implementation of Megalodon.
The four definition admission rows are checked as typed patterns. The observer
also surveys every rule of a judgment returning Thy to account for mutations
of the term declaration store. -/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

namespace Mettapedia.Languages.Megalodon.RealizationSource
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.MeTTaIL.Syntax

section
open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
#module_file "../../../../../metta/gslt/module/MegalodonKernel.module"
end

def linearBlocks : Expr → Option (List Block)
  | .extend none blocks => some blocks
  | .extend (some base) blocks => (linearBlocks base).map (· ++ blocks)
  | _ => none

/-- Only the single closed Kernel theory with these three blocks is admitted
by this source certificate. A new import or an equation changes this premise. -/
def sourceTable? (m : ModuleData) : Option (List GrammarRule × List RewriteRule) := do
  let ⟨[], "MegalodonKernel", [⟨"Kernel", [], body⟩], some (["Kernel"], [])⟩ := m | none
  let [.types _, .terms constructors [], .rewrites rows] ← linearBlocks body | none
  return (constructors, rows)

def constructors := ((sourceTable? MegalodonKernel.module).map Prod.fst).getD []
def rows := ((sourceTable? MegalodonKernel.module).map Prod.snd).getD []

abbrev op := Pattern.apply
abbrev varP := Pattern.fvar
abbrev unitP (name : String) := op name []
abbrev stepP := Premise.congruence

structure Law where
  left : Pattern
  premises : List Premise
  right : Pattern
  deriving DecidableEq, Repr

def lawOf (r : RewriteRule) : Law := ⟨r.left,r.premises,r.right⟩

inductive StoreKind | list | index deriving DecidableEq, Repr

def expected (k : StoreKind) (realizes : Bool) (vars : List Pattern) : Option Law := do
  let zero := unitP "nat.z"
  let empty := unitP "tps.nil"
  let yes := unitP "bool.t"
  let no := unitP "bool.f"
  let mk (world : Pattern) (n a b : Pattern) (lookup infer reachable : Pattern)
      (write : List Premise) (result : Pattern) : Law :=
    ⟨op "thy.admit-def" [world,n,a,b],
     [stepP (op "thy.fresh-term" [world,n]) (if realizes then no else yes)] ++
     (if realizes then [stepP lookup (op "te.param" [a])] else []) ++
     [stepP (op "tp.poly" [zero,a]) yes, stepP (op "tm.prot" [b]) yes,
      stepP (op "tm.nf" [b]) b, stepP infer a] ++
     (if realizes then [.relationQuery "identity" [n,a,b],stepP reachable no] else []) ++ write, result⟩
  match k, vars with
  | .list, [ps,rs,ds,ss,n,a,b] =>
    let world := op "thy" [ps,rs,ds,ss]
    let entry := op (if realizes then "d.real" else "d.def") [n,a,b]
    return mk world n a b (op "thy.term" [world,n]) (op "tm.infer" [world,zero,empty,b])
      (op "tm.reaches.ds" [ds,n,b]) [] (op "thy" [ps,rs,op "ds.cons" [entry,ds],ss])
  | .index, [ps,tt,rs,seq,kt,sp,sk,n,a,b,tt2] =>
    let env := op "tenv" [ps,tt]
    let world := op "thy.idx" [env,rs,seq,kt,sp,sk]
    return mk world n a b (op "tt.get" [tt,n]) (op "tm.infer.env" [env,zero,empty,b])
      (op "tm.reaches.tt" [tt,n,b]) [stepP (op "tt.put" [tt,n,op "te.def" [a,b],seq]) tt2]
      (op "thy.idx" [op "tenv" [ps,tt2],rs,op "nat.s" [seq],kt,sp,sk])
  | _, _ => none

/-- Variables are taken from the ordered binding context. Thus simultaneous
renaming is allowed, but swapping two uses of well-typed variables is visible. -/
def matchesAdmission (k : StoreKind) (realizes : Bool) (r : RewriteRule) : Bool :=
  let names := r.typeContext.map Prod.fst
  let sorts := match k with
    | .list => ["Prims","Names","Decls","Sels","Name","Tp","Tm"]
    | .index => ["Prims","TermTrie","Names","Nat","KnownTrie","SelTrie","SelTrie","Name","Tp","Tm","TermTrie"]
  names.Nodup && (r.typeContext.map Prod.snd == sorts.map TypeExpr.base) &&
    r.bindings.isNone && (expected k realizes (names.map varP) == some (lawOf r))

def head? : Pattern → Option String
  | .apply h _ => some h
  | _ => none

def admitDefs (rs : List RewriteRule) := rs.filter fun r => head? r.left == some "thy.admit-def"

def kinds := [(StoreKind.list,false),(.list,true),(.index,false),(.index,true)]

theorem definition_admission_rows :
    (admitDefs rows).map (fun r => (r.name,kinds.filter (fun (k,v) => matchesAdmission k v r))) =
      [("ADMIT-DEF",[(.list,false)]),("ADMIT-DEF-REALIZE",[(.list,true)]),
       ("ADMIT-DEF-IDX",[(.index,false)]),("ADMIT-DEF-REALIZE-IDX",[(.index,true)])] := by decide +kernel

/-- In a transition that returns a theory, the term store is kept, extended
by a parameter, extended by one of the checked definition rules, or extended
by an entry in the separate proof namespace. Unknown state shapes fail. -/
def permittedWrite (r : RewriteRule) : Bool :=
  match r.left,r.right with
  | .apply operation (world@(.apply "thy" [ps,_,ds,_]) :: args), .apply "thy" [ps',_,next,_] =>
    ps == ps' && (if operation == "thy.admit-def" then matchesAdmission .list false r || matchesAdmission .list true r
    else if next == ds then true
    else match next with
      | .apply "ds.cons" [.apply entry fields,tail] =>
        tail == ds && (match operation,entry,args,fields with
          | "thy.admit-param","d.param",[n,a],[m,t] =>
            n == m && a == t && r.premises.contains (stepP (op "thy.fresh-term" [world,n]) (unitP "bool.t"))
          | "thy.admit-axiom","d.axiom",_,_ | "thy.admit-hole","d.hole",_,_
          | "thy.admit-thm","d.thm",_,_ => true
          | _,_,_,_ => false)
      | _ => false)
  | .apply operation (world@(.apply "thy.idx" [env,rs,seq,kt,sp,sk]) :: args),
    .apply "thy.idx" [next,rs',seq',kt',sp',sk'] =>
    if operation == "thy.admit-def" then matchesAdmission .index false r || matchesAdmission .index true r
    else if next == env then true
    else match operation,args,env,next with
      | "thy.admit-param",[n,a],.apply "tenv" [ps,tt],.apply "tenv" [ps',tt2] =>
        ps == ps' && rs == rs' && kt == kt' && sp == sp' && sk == sk' && seq' == op "nat.s" [seq] &&
        r.premises.contains (stepP (op "thy.fresh-term" [world,n]) (unitP "bool.t")) &&
        r.premises.contains (stepP (op "tt.put" [tt,n,op "te.param" [a],seq]) tt2)
      | _,_,_,_ => false
  | _,_ => false

def theoryHeads := (constructors.filter (fun g => g.category == "Thy")).map GrammarRule.label
def theoryWriters := rows.filter fun r => (head? r.left).any theoryHeads.contains

theorem writer_census : (theoryWriters.length, theoryWriters.all permittedWrite) = (21,true) := by decide +kernel

theorem all_theory_writers {r : RewriteRule} (inKernel : r ∈ rows) (writes : (head? r.left).any theoryHeads.contains) :
    permittedWrite r = true :=
  List.all_eq_true.mp (congrArg Prod.snd writer_census) r (List.mem_filter.mpr ⟨inKernel,writes⟩)

mutual
  def containsHead (name : String) : Pattern → Bool
    | .apply h xs => name == h || containsHeadList name xs
    | .lambda _ t | .multiLambda _ _ t => containsHead name t
    | .subst l r => containsHead name l || containsHead name r
    | .collection _ xs _ => containsHeadList name xs
    | _ => false
  def containsHeadList (name : String) : List Pattern → Bool
    | [] => false
    | x :: xs => containsHead name x || containsHeadList name xs
end

def callsPut : Premise → Bool
  | .congruence lhs _ => head? lhs == some "tt.put"
  | _ => false

/-- All direct callers of the pure trie-update judgment, apart from its own
recursive clauses. The indexed definition calls above check the exact input
and the returned trie used in the published theory. -/
theorem trie_update_callers :
    ((rows.filter fun r => head? r.left != some "tt.put" && r.premises.any callsPut).map RewriteRule.name) =
    ["ADMIT-PARAM-IDX","ADMIT-DEF-IDX","ADMIT-DEF-REALIZE-IDX"] := by decide +kernel

theorem list_realization_writers :
    ((rows.filter fun r => containsHead "d.real" r.right).map RewriteRule.name) =
      ["ADMIT-DEF-REALIZE"] := by decide +kernel

/-- Both stores run the same reachability control. A named reference first
tests its identity, then consults the visited set, then reads the entry from
the same store. Only definition entries recurse into their bodies. -/
def reachProgram (store : StoreKind) : List Law := Id.run do
  let (stem,env,lookup) := match store with
    | .list => ("tm.reaches.ds",varP "ds","ds.term")
    | .index => ("tm.reaches.tt",varP "tt","tt.get")
  let n := varP "n"
  let seen := varP "seen"
  let seen1 := varP "seen1"
  let m := varP "m"
  let a := varP "a"
  let b := varP "b"
  let m2 := varP "m2"
  let r := varP "r"
  let r1 := varP "r1"
  let yes := unitP "bool.t"
  let no := unitP "bool.f"
  let hit := unitP "reach.hit"
  let miss := op "reach.miss" [seen]
  let call (part : String) (args : List Pattern) := op (stem ++ part) (env :: n :: args)
  let go (atSeen arg : Pattern) := call ".go" [atSeen,arg]
  let named (flag : Pattern) := call ".nm" [seen,m,flag]
  let visited (flag : Pattern) := call ".seen" [seen,m,flag]
  let entry (atSeen e : Pattern) := call ".ent" [atSeen,e]
  let leaf (h : String) : Law := ⟨go seen (op h [varP "i"]), [], miss⟩
  let unary (h : String) (fields : List Pattern) (next : Pattern) : Law :=
    ⟨go seen (op h fields), [stepP (go seen next) r], r⟩
  let binary (h : String) (l rr : Pattern) : Law :=
    ⟨go seen (op h [l,rr]), [stepP (go seen l) r1,stepP (call ".bin" [r1,rr]) r], r⟩
  return [
    ⟨call "" [m], [stepP (go (unitP "ns.nil") m) r,stepP (op "reach.bool" [r]) (varP "res")],varP "res"⟩,
    leaf "Tm.db", leaf "Tm.prim",
    ⟨go seen (op "Tm.named" [m]), [stepP (op "name.eq" [n,m]) (varP "eq"),stepP (named (varP "eq")) r],r⟩,
    binary "Tm.app" (varP "f") (varP "x"), unary "Tm.lam" [a,b] b,
    binary "Tm.imp" (varP "p") (varP "q"), unary "Tm.all" [a,b] b,
    unary "Tm.typeApp" [varP "f",a] (varP "f"), unary "Tm.typeLam" [b] b, unary "Tm.typeAll" [b] b,
    ⟨call ".bin" [hit,m2],[],hit⟩, ⟨call ".bin" [miss,m2],[stepP (go seen m2) r],r⟩,
    ⟨named yes,[],hit⟩, ⟨named no,[stepP (op "ns.has" [seen,m]) (varP "vis"),stepP (visited (varP "vis")) r],r⟩,
    ⟨visited yes,[],miss⟩,
    ⟨visited no,[stepP (op "ns.single" [m]) (varP "ms"),stepP (op "ns.union" [seen,varP "ms"]) seen1,
                 stepP (op lookup [env,m]) (varP "e"),stepP (entry seen1 (varP "e")) r],r⟩,
    ⟨entry seen (unitP "te.absent"),[],miss⟩, ⟨entry seen (op "te.param" [a]),[],miss⟩,
    ⟨entry seen (op "te.def" [a,b]),[stepP (go seen b) r],r⟩]

def reachOutput : List Law :=
  [⟨op "reach.bool" [unitP "reach.hit"],[],unitP "bool.t"⟩,
   ⟨op "reach.bool" [op "reach.miss" [varP "seen"]],[],unitP "bool.f"⟩]

def isReach (r : RewriteRule) := (head? r.left).any fun s =>
    s == "reach.bool" || s.startsWith "tm.reaches.ds" || s.startsWith "tm.reaches.tt"

theorem reachability_clauses :
    ((rows.filter isReach).map lawOf) = reachOutput ++ reachProgram .list ++ reachProgram .index := by
  decide +kernel

def alterReach (replace : Bool) (r : RewriteRule) : RewriteRule :=
  { r with premises := r.premises.filterMap fun premise => match premise with
    | .congruence (.apply h [env,_,b]) value =>
      if h == "tm.reaches.ds" || h == "tm.reaches.tt" then
        if replace then some (stepP (op h [env,unitP "nm.nil",b]) value) else none
      else some premise
    | _ => some premise }

/-- Benign AST controls remove the guard or wire a different Name input.
Neither changed rule satisfies the realized-definition contract. -/
theorem altered_guards_refused :
    ((admitDefs rows).filterMap fun r => kinds.findSome? (fun (k,v) =>
      if v && matchesAdmission k true r then some (matchesAdmission k true (alterReach false r),
        matchesAdmission k true (alterReach true r)) else none)) = [(false,false),(false,false)] := by
  decide +kernel

/-- The scan of direct calls covers all actual premise forms in the module. -/
theorem first_order_premises :
    rows.all (fun r => (head? r.left).isSome && r.premises.all (fun
      | .congruence lhs _ => (head? lhs).isSome
      | .relationQuery _ _ => true
      | _ => false)) = true := by decide +kernel

private def identityGuard := Premise.relationQuery "identity" [varP "n",varP "a",varP "b"]
def reachCall (k : StoreKind) := match k with
  | .list => op "tm.reaches.ds" [varP "ds",varP "n",varP "b"]
  | .index => op "tm.reaches.tt" [varP "tt",varP "n",varP "b"]

def realizationLabel (k : StoreKind) := match k with
  | .list => "ADMIT-DEF-REALIZE"
  | .index => "ADMIT-DEF-REALIZE-IDX"

private def hasGuardSlots (k : StoreKind) (r : RewriteRule) :=
  decide (r.premises = r.premises.take 6 ++ identityGuard :: stepP (reachCall k) (unitP "bool.f") :: r.premises.drop 8)

private theorem checked_slots : ∀ k, rows.all (fun r => r.name != realizationLabel k || hasGuardSlots k r) = true := by
  intro k; cases k <;> decide +kernel

open Mettapedia.OSLF.MeTTaIL.InterpretedContextualStep
open Mettapedia.OSLF.MeTTaIL.ContextualStep (BasePremiseEvaluator)
open Mettapedia.OSLF.MeTTaIL.Match (Bindings matchPattern applyBindings)

private theorem consecutive {I : RuleInterpretation} {B : BasePremiseEvaluator} {L : LanguageDef}
    {fuel : Nat} {initial final : Bindings} {p q : Premise} (pre post : List Premise)
    (ran : PremisesAt I B L fuel initial (pre ++ p :: q :: post) final) :
    ∃ before middle after, PremiseAt I B L fuel before p middle ∧ PremiseAt I B L fuel middle q after := by
  induction pre generalizing initial with
  | nil =>
    cases ran with | cons a rest =>
      cases rest with | cons b _ => exact ⟨_,_,_,a,b⟩
  | cons _ rest ih => cases ran with | cons _ tail => exact ih tail

private theorem matched_false {term : Pattern} {b : Bindings}
    (matched : b ∈ matchPattern (unitP "bool.f") term) : term = unitP "bool.f" := by
  cases term with
  | apply h args =>
    by_cases name : "bool.f" = h
    · subst h; cases args <;> simp_all [unitP,op,matchPattern]
    · simp [unitP,op,matchPattern,name] at matched
  | _ => simp [unitP,op,matchPattern] at matched

/-- In a successful premise execution of either *actual source* realization
row, the identity query must succeed and the immediately following recursive
call on the bound store, name and body must step to literal false. The
identity provider's returned environment is the reachability call's input.
Interpreting those guest subjudgments is a separate semantic theorem. -/
theorem realized_premises_inv (k : StoreKind) {r : RewriteRule} (source : r ∈ rows) (label : r.name = realizationLabel k)
    {I : RuleInterpretation} {B : BasePremiseEvaluator} {L : LanguageDef} {fuel : Nat} {initial final : Bindings}
    (ran : PremisesAt I B L fuel initial r.premises final) :
    ∃ before mid, mid ∈ B L before (.relationQuery "identity" [varP "n",varP "a",varP "b"]) ∧
      StepAt I B L fuel (applyBindings mid (reachCall k)) (unitP "bool.f") := by
  have checked := List.all_eq_true.mp (checked_slots k) r source
  have shape : r.premises = r.premises.take 6 ++ identityGuard :: stepP (reachCall k) (unitP "bool.f") :: r.premises.drop 8 := by
    simpa [label,hasGuardSlots] using checked
  rw [shape] at ran
  obtain ⟨before,mid,_,ident,reach⟩ := consecutive _ _ ran
  cases ident with | relationQuery provided =>
    cases reach with | congruence stepped matched _ =>
      exact ⟨before,mid,provided, matched_false matched ▸ stepped⟩

end Mettapedia.Languages.Megalodon.RealizationSource
