module

public import Mettapedia.GSLT.Compilation.EvaluationMixedReaderCheck

import all Mettapedia.GSLT.Compilation.EvaluationMixedReaderCheck
import all Batteries.Data.List.Basic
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

/-! # Exact public operational rows for a mixed binding evaluator

Sort contexts may be inferred at the public read. All remaining fields
are recovered in the original order, including the expanded binder in a
value or ready instruction and the declared arguments of a contraction.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
open Mettapedia.OSLF.MeTTaIL
open Syntax
open Control.AuthoredEvaluation (Machine)
open SourceInventory
open Administration (operationalRow rawRows)
open LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource (parameter_of_constructor)

private theorem each_row {m : Machine} (covered : MixedSource m.language m.spec) {c : Code} (em : emit m = .ok c)
    {r : RewriteRule} (inRows : r ∈ rows m.language m.spec false) :
    ∃ q, readInstruction? m.language m.spec r = some q ∧
      operationalRow q = operationalRow (representRow (rowPresentation m.language m.spec) r) := by
  let l := m.language
  let s := m.spec
  have params (g : GrammarRule) (mem : g ∈ l.terms) := parameter_of_constructor (covered.constructors g mem)
  simp only [rows,Bool.false_eq_true,↓reduceIte,List.nil_append,List.mem_append] at inRows
  rcases inRows with (ctl | halt) | wrap
  · obtain ⟨g,found,member⟩ := List.mem_flatMap.mp ctl
    exact control_inventory em params found (covered.regular g found) (covered.constructors g found) member
  · obtain ⟨ty,decl,rfl⟩ := List.mem_map.mp halt
    exact ⟨_,halt_read m.admitted.valid decl,congrArg operationalRow (represent_halt s m.admitted.valid decl).symm⟩
  · obtain ⟨⟨old,i⟩,at_,member⟩ := List.mem_flatMap.mp wrap
    have mem := List.fst_mem_of_mem_zipIdx at_
    have source := covered.rules old mem
    obtain ⟨sort,selected,rfl⟩ := List.mem_map.mp member
    obtain ⟨ty,choice,which⟩ := List.mem_filterMap.mp selected
    cases ty <;> cases which
    refine ⟨_,premise_free_contraction s m.admitted.valid params covered.regular (covered.quiet old mem) source i sort choice,?_⟩
    exact congrArg operationalRow (represent_contraction s m.admitted.valid params covered.regular old (covered.quiet old mem)
      source.left source.right source.leftForm source.rightForm i sort (source.roots sort choice).1).symm

private theorem map_read {α β γ : Type} (f : α → Option β) (g : β → γ) (spec : α → γ) (xs : List α)
    (each : ∀ a ∈ xs, ∃ b, f a = some b ∧ g b = spec a) :
    (xs.mapM f).map (List.map g) = some (xs.map spec) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨b,read,law⟩ := each a List.mem_cons_self
    have tail := ih (fun x mem => each x (List.mem_cons_of_mem _ mem))
    cases run : xs.mapM f with
    | none => rw [run] at tail; cases tail
    | some ys =>
      rw [run] at tail
      have same := Option.some.inj tail
      simp [List.mapM_cons,read,run,bind,Option.bind,pure,law,same]

theorem public_inventory {m : Machine} (covered : MixedSource m.language m.spec) {c : Code} (em : emit m = .ok c)
    {e : ModuleProgram.Entry} (read : ModuleProgram.read [] c.module_ = .ok e) :
    let l := m.language
    let s := m.spec
    e.language.rewrites.map operationalRow = (rawRows c).map (fun r => operationalRow (representRow (rowPresentation l s) r)) := by
  have empty := LanguageDef.EquationSemantics.equations_eq_nil_of_isEquationFree m.admitted.equationFree
  have scopes : SourceInventory.ResolvedSource m.language := ⟨covered.regular, fun r mem => by
    rcases (covered.rules r mem).binding with ⟨bare, _, _⟩ | ⟨d, dec, okd, _, _⟩
    · exact .implicit bare ((covered.rules r mem).left.unapplied covered.regular) ((covered.rules r mem).right.unapplied covered.regular)
    · exact .declared dec okd⟩
  obtain ⟨code,em',out⟩ := rows_of_source m.admitted.valid empty covered.quiet covered.arity
    (fun g mem => parameter_of_constructor (covered.constructors g mem)) covered.base covered.located scopes
  have same := Except.ok.inj (em'.symm.trans em)
  subst code
  rw [read] at out
  change some (e.language,e.signatures) = _ at out
  obtain ⟨rs,local_,pair⟩ := Option.map_eq_some_iff.mp out.symm
  have rowsEq := congrArg (fun (v : LanguageDef.Source × List LogicRelationDecl) => v.1.rewrites) pair
  change rs = e.language.rewrites at rowsEq
  have inventory := map_read (readInstruction? m.language m.spec) operationalRow
    (fun r => operationalRow (representRow (rowPresentation m.language m.spec) r)) (rows m.language m.spec false)
    (fun _ mem => each_row covered em mem)
  rw [local_] at inventory
  rw [←rowsEq,emitted_rows em]
  exact Option.some.inj inventory

#print axioms public_inventory
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource

end
