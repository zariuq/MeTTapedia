module

public import Mettapedia.GSLT.Control.NamedFields
public import Mettapedia.GSLT.Control.FocusCounterexamples
public import Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode

/-! # Named fields in a sequential evaluation strategy -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.AuthoredEvaluation.Named
open Mettapedia.OSLF.MeTTaIL.Syntax

def parameters (l : LanguageDef.Source) (head : String) : Except String (List TermParam) :=
  match l.terms.filter (fun g => g.label == head) with
  | [g] => .ok g.params
  | [] => .error s!"unknown constructor {head}"
  | _ => .error s!"ambiguous constructor {head}"

def indices (marks : List Focus.Mark) (m : Focus.Mark) :=
  (List.range marks.length).filter (fun i => decide (marks[i]? = some m))

def inspectedBinder : TermParam × Focus.Mark → Bool
  | (_, .wildcard) | (.simple .., _) => false
  | _ => true

/-- The selected and tested fields must be ordinary parameters. An
uninspected wildcard may retain an open binder of any shape. -/
def site (head : String) (ps : List TermParam) (marks : List Focus.Mark) : Except String Declaration.FieldContext :=
  if marks.length != ps.length then .error s!"wrong context arity for {head}"
  else match (ps.zip marks).find? inspectedBinder with
  | some (p,_) => .error s!"binding field {head}.{p.bodyName}"
  | none => match indices marks .hole with
    | [i] => .ok ⟨i,indices marks .value⟩
    | [] => .error s!"missing hole in {head}"
    | _ => .error s!"multiple holes in {head}"

def atHead {α : Type} (head : String) (rs : List (String × α)) :=
  (rs.filter (fun r => r.1 == head)).map Prod.snd

def focusOrder (l : LanguageDef.Source) (head : String) (contexts : List (List Focus.Mark)) : Except String Order := do
  let ps ← parameters l head
  let rows ← contexts.mapM (site head ps)
  match Focus.classify rows with
  | .sequential order => return ⟨head,order⟩
  | .overlap a b => throw s!"overlapping contexts for {head} with pending fields {a} and {b}"
  | .uncovered settled => throw s!"uncovered context for {head} with settled fields {settled}"

def focusOrders (l : LanguageDef.Source) (rs : List (String × List Focus.Mark)) : Except String (List Order) :=
  (rs.map Prod.fst).eraseDups.mapM fun head => focusOrder l head (atHead head rs)

def resolveValue (l : LanguageDef.Source) (v : String × Nat) : Except String String := do
  let ps ← parameters l v.1
  if ps.length != v.2 then throw s!"wrong value-pattern arity for {v.1}"
  return v.1

def namedOrder (l : LanguageDef.Source) (row : String × List String) : Except String Order := do
  let ps ← parameters l row.1
  if !row.2.Nodup then throw s!"repeated field in {row.1}"
  let slots ← row.2.mapM (field row.1 ps)
  return ⟨row.1,slots.map Fin.val⟩

def resolveOrders (l : LanguageDef.Source) (orders : List (String × List String)) := orders.mapM (namedOrder l)

/-- Both authoring forms share the same target and value-pattern checks. -/
def resolveWith (target : String) (l : LanguageDef.Source) (theoryName : String) (vs : List (String × Nat))
    (orders : Unit → Except String (List Order)) : Except String Spec := do
  if theoryName != target then throw s!"strategy expects {theoryName}, selected {target}"
  let values ← vs.mapM (resolveValue l)
  return ⟨values,← orders ()⟩

def resolve (target : String) (l : LanguageDef.Source) (b : Block) : Except String Spec :=
  resolveWith target l b.theoryName b.values (fun _ => resolveOrders l b.sequences)

def resolveStrategy (target : String) (l : LanguageDef.Source) : StrategyBlock → Except String Spec
  | .structural key _ _ (.questions _) => .error s!"{key}: select a judgment search"
  | .structural key _ _ (.words ..) => .error s!"{key}: select the local-word machine"
  | .structural .. => .error "head-value placement requires an unconditional value constructor"
  | .named b => resolve target l b
  | .focus _ theoryName vs rs => resolveWith target l theoryName vs (fun _ => focusOrders l rs)

end Mettapedia.GSLT.Control.AuthoredEvaluation.Named
