module

public import Mettapedia.GSLT.Compilation.EvaluationReadProvenance
public import Mettapedia.GSLT.Compilation.EvaluationFirstOrderRepresentation
public import Mettapedia.GSLT.Compilation.EvaluationMachineLowering

/-! # Reading the evaluator inventory from an ordinary first-order guest -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
open Mettapedia.OSLF.MeTTaIL
open Syntax
open GeneralFirstOrderProjection (FirstOrder)
open Control.AuthoredEvaluation (Spec Machine)
open LanguageDef.ModuleSource
open Administration (rawRows operationalRow)
open DeclarationKeys (allTypes allTerms)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory (BaseParams)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering (sortCtors)

theorem emitted_base_params (l : LanguageDef.Source) (s : Spec) (src : OrdinarySource l) :
    ∀ g ∈ allTerms l s, BaseParams g.params := by
  have original (g : GrammarRule) (mem : g ∈ l.terms) : BaseParams g.params := by
    intro p ins
    have h := List.all_eq_true.mp (src.ordinary g mem).1 p ins
    cases p with
    | simple x t => cases t <;> first | exact ⟨_,_,rfl⟩ | contradiction
    | _ => contradiction
  intro g member
  rcases List.mem_append.mp member with earlier | frame
  · rcases List.mem_append.mp earlier with old | new_
    · exact original g old
    · obtain ⟨t,_,here⟩ := List.mem_flatMap.mp new_
      simp only [sortCtors,List.mem_cons,List.not_mem_nil,or_false] at here
      rcases here with rfl | rfl | rfl | rfl | rfl <;> simp [BaseParams,constructorRow,baseParam]
  · obtain ⟨source,inG,added⟩ := List.mem_flatMap.mp frame
    obtain ⟨⟨p,i⟩,_,rfl⟩ := List.mem_map.mp added
    intro f ins
    rcases List.mem_append.mp ins with h | h
    · exact original source inG f (List.mem_of_mem_eraseIdx h)
    · exact (List.mem_singleton.mp h) ▸ ⟨_,_,rfl⟩

private theorem pair (h : String) {a b : Pattern} (first : FirstOrder a) (second : FirstOrder b) :
    FirstOrder (.apply h [a,b]) :=
  .constructor _ _ (by simp [first,second])

protected theorem ordinary_controls (n : Layout) (s : Spec) (g : GrammarRule) (ss : List OperandSlot)
    {r : RewriteRule} (mem : r ∈ controlRules n s g ss) : r.bindings = none ∧ r.premises = [] ∧ FirstOrder r.left ∧ FirstOrder r.right := by
  let x := fun i => Pattern.fvar (register n.forbidden g.params.length (argName i))
  let k := Pattern.fvar (register n.forbidden g.params.length "continuation")
  let args := (List.range g.params.length).map x
  have argsOK : ∀ a ∈ args, FirstOrder a := by
    intro a h; obtain ⟨i,_,rfl⟩ := List.mem_map.mp h; exact .metavariable _
  have obj : FirstOrder (.apply g.label args) := .constructor _ _ argsOK
  have frame (i j : Nat) : FirstOrder (packFrame n g.label j (args.eraseIdx i) k) := by
    apply FirstOrder.constructor
    intro a h
    rcases List.mem_append.mp h with old | last
    · exact argsOK a (List.mem_of_mem_eraseIdx old)
    · exact (List.mem_singleton.mp last) ▸ FirstOrder.metavariable _
  have row (name ctx a b) (one : FirstOrder a) (two : FirstOrder b) :
      let rule := controlRule name ctx a b
      rule.bindings = none ∧ rule.premises = [] ∧ FirstOrder rule.left ∧ FirstOrder rule.right := ⟨rfl,rfl,one,two⟩
  by_cases val : g.label ∈ s.values
  · simp only [controlRules,val,↓reduceIte,Id.run_pure,List.mem_singleton] at mem
    subst r; exact row _ _ _ _ (pair _ obj (.metavariable _)) (pair _ obj (.metavariable _))
  · cases ss with
    | nil =>
      simp only [controlRules,val,↓reduceIte,List.head?_nil,Id.run_pure,List.mem_singleton] at mem
      subst r; exact row _ _ _ _ (pair _ obj (.metavariable _)) (pair _ obj (.metavariable _))
    | cons h t =>
      simp only [controlRules,val,↓reduceIte,List.head?_cons,Id.run_pure,List.mem_cons] at mem
      rcases mem with rfl | later
      · exact row _ _ _ _ (pair _ obj (.metavariable _)) (pair _ (.metavariable _) (frame _ _))
      · obtain ⟨⟨p,j⟩,_,rfl⟩ := List.mem_map.mp later
        apply row _ _ _ _ (pair _ (.metavariable _) (frame _ _))
        cases (h::t)[j+1]? with
        | none => exact pair _ obj (.metavariable _)
        | some q => exact pair _ (.metavariable _) (frame _ _)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory (ordinary_controls)

theorem rows_first_order {l : LanguageDef.Source} {s : Spec} {c : Code} (em : emitFor l s false = .ok c)
    (source : FirstOrderRows l) : ∀ r ∈ rawRows c, r.premises = [] ∧ FirstOrder r.left ∧ FirstOrder r.right := by
  intro r member
  rw [emitted_rows em] at member
  simp only [rows,Bool.false_eq_true,↓reduceIte,List.nil_append,List.mem_append] at member
  rcases member with (control | halt) | wrap
  · obtain ⟨g,_,ins⟩ := List.mem_flatMap.mp control; exact (ordinary_controls _ _ _ _ ins).2
  · obtain ⟨ty,_,rfl⟩ := List.mem_map.mp halt
    exact ⟨rfl,pair _ (.metavariable _) (.constructor _ _ (fun _ h => nomatch h)),.constructor _ _ (by simp [FirstOrder.metavariable])⟩
  · obtain ⟨⟨guest,i⟩,idx,one⟩ := List.mem_flatMap.mp wrap
    obtain ⟨ty,_,rfl⟩ := List.mem_map.mp one
    obtain ⟨prem,a,b⟩ := source guest (List.fst_mem_of_mem_zipIdx idx)
    exact ⟨prem,pair _ a (.metavariable _),pair _ b (.metavariable _)⟩

theorem rows_undeclared {l : LanguageDef.Source} {s : Spec} {c : Code} (em : emitFor l s false = .ok c)
    (source : OrdinarySource l) : ∀ r ∈ rawRows c, r.bindings = none := by
  intro r member
  rw [emitted_rows em] at member
  simp only [rows,Bool.false_eq_true,↓reduceIte,List.nil_append,List.mem_append] at member
  rcases member with (control | halt) | wrap
  · obtain ⟨g,_,ins⟩ := List.mem_flatMap.mp control; exact (ordinary_controls _ _ _ _ ins).1
  · obtain ⟨ty,_,rfl⟩ := List.mem_map.mp halt; rfl
  · obtain ⟨⟨guest,i⟩,idx,one⟩ := List.mem_flatMap.mp wrap
    obtain ⟨ty,_,rfl⟩ := List.mem_map.mp one
    simp [contractionRule,(source.direct guest (List.fst_mem_of_mem_zipIdx idx)).2.1]

/-- The public reader has exactly the source-determined operational rows.
Every directory test follows for an arbitrary number of sorts and fields. -/
theorem read_checked_source {m : Machine} (src : OrdinarySource m.language) (fo : FirstOrderRows m.language)
    {c : Code} (em : emit m = .ok c) (root : String) (decl : root ∈ m.language.typeNames)
    {entry : ModuleProgram.Entry} (read : ModuleProgram.read [] c.module_ = .ok entry) :
    entry.language.eraseBinderMetadata.rewrites.map operationalRow = (rawRows c).map operationalRow ∧
      SortedExecution.check m c.layout entry.language.eraseBinderMetadata root = true := by
  have raw := inserted em m.admitted.valid (LanguageDef.EquationSemantics.equations_eq_nil_of_isEquationFree m.admitted.equationFree)
    (fun r mem => (fo r mem).1)
  have exactRows := read_first_order (congrArg Except.toOption raw) (emitted_base_params _ _ src) (rows_first_order em fo) rfl
    (by rw [emitted_rows em]; exact src.scopes.instructions m.spec) read
  exact ⟨exactRows,(check_respects_operational_rows (b := {m.language with «rewrites» := rawRows c}) exactRows m c.layout root).trans (raw_checks src em root decl)⟩

#print axioms read_checked_source
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
