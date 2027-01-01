module

public import Mettapedia.GSLT.Compilation.EvaluationSortedQueries
public meta import Mettapedia.GSLT.Compilation.EvaluationSortedQueries
public import Mettapedia.Languages.MeTTa.PLeaTTa.Proofs.ReaderAdequacy
public meta import Mettapedia.Languages.MeTTa.PLeaTTa.Proofs.ReaderAdequacy
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.GSLT.LanguageDef.ModuleSource.CheckedViews
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.CheckedViews

import all Mettapedia.GSLT.Compilation.EvaluationSortedQueries
import all Mettapedia.Languages.MeTTa.PLeaTTa.Proofs.ReaderAdequacy
import all Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
import all Mettapedia.GSLT.LanguageDef.ModuleSource.CheckedViews
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-! # A source-defined family of heterogeneous choice presentations

The test field may come before or after the first result field. A strategy may
force the test alone or force the first result field and then the test. The
grammar, rewrite, and strategy are specified without inspecting emitted rows.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SortedExecution.HeterogeneousChoice
open Mettapedia.OSLF.MeTTaIL.Syntax
open LanguageDef.ModuleSource (Module Theory withEntry)

inductive Fields | testFirst | resultFirst deriving DecidableEq, Repr
inductive Demand | test | resultThenTest deriving DecidableEq, Repr

def fields {α : Type} : Fields → α → α → List α
  | .testFirst, b, t => [b,t]
  | .resultFirst, b, t => [t,b]

/-- The gate returns its actual argument only after its test matches Open. -/
def source (o : Fields) : Module :=
  let ty := [TypeDecl.plain "Bool",TypeDecl.plain "Term"]
  let grammar := [constructorRow "Open" "Bool" [],constructorRow "Closed" "Bool" [],constructorRow "Answer" "Term" [],
    constructorRow "Gate" "Term" (fields o (baseParam "test" "Bool") (baseParam "result" "Term"))]
  let lhs := Pattern.apply "Gate" (fields o (.apply "Open" []) (.fvar "result"))
  let r := controlRule "Pass" [("result",.base "Term")] lhs (.fvar "result")
  let th : Theory := ⟨"GateTheory",[],.extend none [.types ty,.terms grammar,.equations [],.rewrites [r]]⟩
  LanguageDef.ModuleSource.Module.mk [] "GateModule" [th] (some (["GateTheory"],[]))

def strategy (o : Fields) (d : Demand) : String :=
  let order := match o,d with
    | .testFirst,.test => "0"
    | .resultFirst,.test => "1"
    | .testFirst,.resultThenTest => "1 0"
    | .resultFirst,.resultThenTest => "0 1"
  "(evaluation (values \"Open\" \"Closed\" \"Answer\") (strict \"Gate\" " ++ order ++ "))"

open scoped LanguageDef.ModuleSource.ComputedViews
open Control.AuthoredEvaluation (Spec Machine RuleScanClass deriveModule)

def readings (src : Module) : Option (LanguageDef.Source × List LogicRelationDecl) :=
  (ModuleProgram.read [] src).toOption.map (fun entry => (entry.language,entry.signatures))

/-- The reader proposes plain source data. The equality below certifies
both the language and its relation signature before any use. -/
def guest : Fields → LanguageDef.Source
  | .testFirst => module_language_view% ((readings (source .testFirst)).map Prod.fst)
  | .resultFirst => module_language_view% ((readings (source .resultFirst)).map Prod.fst)

theorem readings_staged (src : Module) :
    readings src = ((withEntry [] src LanguageDef.ModuleSource.CheckedViews.rows).toOption.bind
      LanguageDef.ModuleSource.CheckedViews.readOutput) := by
  rw [← LanguageDef.ModuleSource.CheckedViews.stages [] src .nominal]
  unfold readings LanguageDef.ModuleSource.CheckedViews.views
  rw [← ModuleProgram.read_total]
  cases ModuleProgram.read [] src <;> rfl

private def guestRows : Fields → LanguageDef.Source
  | .testFirst => module_language_view% ((withEntry [] (source .testFirst) LanguageDef.ModuleSource.CheckedViews.rows).toOption)
  | .resultFirst => module_language_view% ((withEntry [] (source .resultFirst) LanguageDef.ModuleSource.CheckedViews.rows).toOption)

set_option maxHeartbeats 400000 in
private theorem guest_represented (o : Fields) :
    (withEntry [] (source o) LanguageDef.ModuleSource.CheckedViews.rows).toOption = some (guestRows o) := by
  cases o <;> decide_cbv

set_option maxHeartbeats 400000 in
private theorem guest_inferred (o : Fields) :
    LanguageDef.ModuleSource.CheckedViews.readOutput (guestRows o) = some (guest o,[]) := by
  cases o <;> decide_cbv

theorem guest_read (o : Fields) : readings (source o) = some (guest o,[]) := by
  rw [readings_staged,guest_represented,Option.bind_some,guest_inferred]

def positions : Fields → Demand → List Nat
  | .testFirst,.test => [0]
  | .resultFirst,.test => [1]
  | .testFirst,.resultThenTest => [1,0]
  | .resultFirst,.resultThenTest => [0,1]

def declaration (o : Fields) (d : Demand) : Spec where
  values := ["Open","Closed","Answer"]
  orders := [⟨"Gate",positions o d⟩]

theorem admitted (o : Fields) (d : Demand) : RuleScanClass (guest o) (declaration o d) := by
  constructor
  · cases o <;> decide_cbv
  · apply (Control.AuthoredEvaluation.issues_iff ..).mp
    cases o <;> cases d <;> decide_cbv
  · cases o <;> decide_cbv
  · apply (RecursiveGuestLowering.asksGuest_iff _).mp
    cases o <;> decide_cbv

def machine (o : Fields) (d : Demand) : Machine := ⟨guest o,declaration o d,admitted o d⟩

theorem read_exists {src : Module} {l : LanguageDef.Source} {sigs : List LogicRelationDecl}
    (h : readings src = some (l,sigs)) :
    ∃ e, ModuleProgram.read [] src = .ok e ∧ e.language = l ∧ e.signatures = sigs := by
  unfold readings at h
  cases actual : ModuleProgram.read [] src with
  | error bad => rw [actual] at h; contradiction
  | ok e =>
    rw [actual] at h
    obtain ⟨hl,hs⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨e,rfl,hl,hs⟩

open Mettapedia.Languages.MeTTa.PLeaTTa.Source (Atom)
open Mettapedia.Languages.MeTTa.PLeaTTa.Source.Runtime (tokenizeSExpr parseTokenAt parseTokens parseSExpr)

private def digits : Fields → Demand → List String
  | .testFirst,.test => ["0"]
  | .resultFirst,.test => ["1"]
  | .testFirst,.resultThenTest => ["1","0"]
  | .resultFirst,.resultThenTest => ["0","1"]

private def tokens (o : Fields) (d : Demand) : List String :=
  ["(","evaluation","(","values","\"Open\"","\"Closed\"","\"Answer\"",")","(","strict","\"Gate\""] ++
    digits o d ++ [")",")"]

private def fieldsWritten (o : Fields) (d : Demand) : List Control.AuthoredEvaluation.Field :=
  [.values ["Open","Closed","Answer"],.strict ⟨"Gate",positions o d⟩]

private theorem lexed (o : Fields) (d : Demand) : tokenizeSExpr (strategy o d) = .ok (tokens o d) := by
  cases o <;> cases d <;> decide_cbv

private inductive Token where | symbol (s : String) | quoted (s : String) | integer (i : Int)
  deriving DecidableEq

private def Token.read : Atom → Option Token
  | .sym s => some (.symbol s)
  | .gnd (.str s) => some (.quoted s)
  | .gnd (.int i) => some (.integer i)
  | _ => none

private def Token.atom : Token → Atom
  | .symbol s => .sym s
  | .quoted s => .gnd (.str s)
  | .integer i => .gnd (.int i)

private theorem Token.reflect {a : Atom} {t : Token} (h : Token.read a = some t) : a = t.atom := by
  cases a with
  | sym x => cases h; rfl
  | gnd g => cases g <;> cases h <;> rfl
  | var | expr => cases h

private theorem token_at (i : Nat) (text : String) (atom : Token) (named : (text == "$_") = false)
    (checked : Token.read (Mettapedia.Languages.MeTTa.PLeaTTa.Source.Runtime.parseAtomToken text) = some atom) :
    parseTokenAt i text = atom.atom := by
  simpa only [parseTokenAt,named,Bool.false_eq_true,↓reduceIte] using Token.reflect checked

private theorem atom_evaluation (i : Nat) : parseTokenAt i "evaluation" = (Token.atom (.symbol "evaluation")) :=
  token_at i "evaluation" _ (by decide_cbv) (by decide_cbv)
private theorem atom_values (i : Nat) : parseTokenAt i "values" = (Token.atom (.symbol "values")) :=
  token_at i "values" _ (by decide_cbv) (by decide_cbv)
private theorem atom_strict (i : Nat) : parseTokenAt i "strict" = (Token.atom (.symbol "strict")) :=
  token_at i "strict" _ (by decide_cbv) (by decide_cbv)
private theorem atom_open_ (i : Nat) : parseTokenAt i "\"Open\"" = (Token.atom (.quoted "Open")) :=
  token_at i "\"Open\"" _ (by decide_cbv) (by decide_cbv)
private theorem atom_closed (i : Nat) : parseTokenAt i "\"Closed\"" = (Token.atom (.quoted "Closed")) :=
  token_at i "\"Closed\"" _ (by decide_cbv) (by decide_cbv)
private theorem atom_answer (i : Nat) : parseTokenAt i "\"Answer\"" = (Token.atom (.quoted "Answer")) :=
  token_at i "\"Answer\"" _ (by decide_cbv) (by decide_cbv)
private theorem atom_gate (i : Nat) : parseTokenAt i "\"Gate\"" = (Token.atom (.quoted "Gate")) :=
  token_at i "\"Gate\"" _ (by decide_cbv) (by decide_cbv)
private theorem atom_zero (i : Nat) : parseTokenAt i "0" = (Token.atom (.integer 0)) :=
  token_at i "0" _ (by decide_cbv) (by decide_cbv)
private theorem atom_one (i : Nat) : parseTokenAt i "1" = (Token.atom (.integer 1)) :=
  token_at i "1" _ (by decide_cbv) (by decide_cbv)

private theorem parsed (o : Fields) (d : Demand) :
    parseTokens [[]] (tokens o d) = .ok [.expr (.sym "evaluation" :: (fieldsWritten o d).map (·.atom))] := by
  let Leaf := fun (_ : Nat) (text : String) (atom : Atom) => ∀ i, parseTokenAt i text = atom
  apply Mettapedia.Languages.MeTTa.PLeaTTa.ReaderAdequacy.parseTokens_complete (Leaf := Leaf) ?_
    (fun position _ _ h => h position)
  cases o <;> cases d <;> simp only [tokens,digits,List.cons_append,List.nil_append]
  all_goals
    repeat' first
      | exact .done _
      | apply Mettapedia.Languages.MeTTa.PLeaTTa.PeTTaSpec.Reader.ParsesTokens.push
      | apply Mettapedia.Languages.MeTTa.PLeaTTa.PeTTaSpec.Reader.ParsesTokens.pop
      | apply Mettapedia.Languages.MeTTa.PLeaTTa.PeTTaSpec.Reader.ParsesTokens.leaf (by decide_cbv) (by decide_cbv) (atom_evaluation)
      | apply Mettapedia.Languages.MeTTa.PLeaTTa.PeTTaSpec.Reader.ParsesTokens.leaf (by decide_cbv) (by decide_cbv) (atom_values)
      | apply Mettapedia.Languages.MeTTa.PLeaTTa.PeTTaSpec.Reader.ParsesTokens.leaf (by decide_cbv) (by decide_cbv) (atom_strict)
      | apply Mettapedia.Languages.MeTTa.PLeaTTa.PeTTaSpec.Reader.ParsesTokens.leaf (by decide_cbv) (by decide_cbv) (atom_open_)
      | apply Mettapedia.Languages.MeTTa.PLeaTTa.PeTTaSpec.Reader.ParsesTokens.leaf (by decide_cbv) (by decide_cbv) (atom_closed)
      | apply Mettapedia.Languages.MeTTa.PLeaTTa.PeTTaSpec.Reader.ParsesTokens.leaf (by decide_cbv) (by decide_cbv) (atom_answer)
      | apply Mettapedia.Languages.MeTTa.PLeaTTa.PeTTaSpec.Reader.ParsesTokens.leaf (by decide_cbv) (by decide_cbv) (atom_gate)
      | apply Mettapedia.Languages.MeTTa.PLeaTTa.PeTTaSpec.Reader.ParsesTokens.leaf (by decide_cbv) (by decide_cbv) (atom_zero)
      | apply Mettapedia.Languages.MeTTa.PLeaTTa.PeTTaSpec.Reader.ParsesTokens.leaf (by decide_cbv) (by decide_cbv) (atom_one)

private theorem written (o : Fields) (d : Demand) : Control.AuthoredEvaluation.Written (strategy o d) (declaration o d) := by
  refine ⟨fieldsWritten o d,?_,rfl,rfl⟩
  simp [parseSExpr,lexed,parsed,bind,Except.bind]

theorem derived (o : Fields) (d : Demand) :
    deriveModule [] (source o) (strategy o d) = .ok (machine o d) := by
  refine (Control.AuthoredEvaluation.deriveModule_iff [] (source o) (strategy o d) .nominal (machine o d)).mpr
    ⟨?_,written o d⟩
  obtain ⟨e,read,lang,_⟩ := read_exists (guest_read o)
  have observed : LanguageDef.ModuleSource.elaborate [] (source o) = .ok e.language := by
    unfold LanguageDef.ModuleSource.elaborate
    rw [((ModuleProgram.read_iff [] (source o) e).mp read).1]
    rfl
  exact observed.trans (congrArg Except.ok lang)

def generated (o : Fields) (d : Demand) : Code :=
  (emit (machine o d)).toOption.getD ⟨{stem := ""},"",source o⟩

theorem emitted (o : Fields) (d : Demand) : emit (machine o d) = .ok (generated o d) := by
  have ok : (emit (machine o d)).isOk = true := by cases o <;> cases d <;> decide_cbv
  unfold generated
  cases actual : emit (machine o d) with
  | error reason => rw [actual] at ok; contradiction
  | ok code => rfl

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SortedExecution.HeterogeneousChoice

end
