module

public import Mettapedia.GSLT.Compilation.EvaluationSourceInventory
public import Mettapedia.GSLT.Compilation.EvaluationRuleBindings
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ImplicitApplications

/-!
# Resolving applications through evaluation contexts

If a guest's argument sites have already been resolved, surrounding each
contraction by its evaluation context keeps those sites resolved. The
evaluation-context constructors do not apply any formal to a new argument.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory

open Mettapedia.OSLF.MeTTaIL Syntax
open Control.AuthoredEvaluation (Spec)
open LanguageDef.ModuleSource.ContextualApplications (Unapplied Resolved)

structure ResolvedSource (l : LanguageDef.Source) : Prop where
  regular : ∀ g ∈ l.terms, g.label ≠ Pattern.evalHead
  resolved : ∀ r ∈ l.rewrites, Resolved r

def ResolvedSource.check (l : LanguageDef.Source) : Bool :=
  (l.terms.all (fun g => g.label != Pattern.evalHead)) &&
  (l.rewrites.all fun r =>
    match r.bindings with
    | none => Unapplied.test r.left && Unapplied.test r.right
    | some d => RuleBinding.admittedFor r d)

theorem ResolvedSource.check_iff (l : LanguageDef.Source) : ResolvedSource.check l ↔ ResolvedSource l := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,bne_iff_ne]
  constructor
  · intro read
    refine ⟨read.1,fun r h => ?_⟩
    have ok := read.2 r h
    cases stated : r.bindings with
    | none =>
      rw [stated] at ok
      exact .implicit stated ((Unapplied.test_iff _).mp (Bool.and_eq_true_iff.mp ok).1)
        ((Unapplied.test_iff _).mp (Bool.and_eq_true_iff.mp ok).2)
    | some d => rw [stated] at ok; exact .declared stated ok
  · intro read
    refine ⟨read.regular,fun r h => ?_⟩
    cases read.resolved r h with
    | implicit bare left right => simp [bare,left,right]
    | declared d ok => rw [d]; exact ok

private theorem instruction (op : String) (separator : '_' ∈ op.toList) :
    op ≠ Pattern.evalHead := by
  intro eq
  subst op
  exact (by decide : '_' ∉ Pattern.evalHead.toList) separator

private theorem binary {op : String} (separator : '_' ∈ op.toList)
    {x y : Pattern} (a : Unapplied x) (b : Unapplied y) :
    Unapplied (.apply op [x,y]) := .app _ _ (instruction _ separator) (by simp [a,b])

private theorem controls (n : Layout) (s : Spec) (g : GrammarRule) (ss : List OperandSlot)
    (regular : g.label ≠ Pattern.evalHead) {r : RewriteRule} (mem : r ∈ controlRules n s g ss) :
    Resolved r := by
  let x := fun i => Pattern.fvar (register n.forbidden g.params.length (argName i))
  let k := Pattern.fvar (register n.forbidden g.params.length "continuation")
  let args := (List.range g.params.length).map x
  have operands : ∀ a ∈ args, Unapplied a := by
    intro a h; obtain ⟨i,_,rfl⟩ := List.mem_map.mp h; exact .free _
  have obj : Unapplied (.apply g.label args) := .app _ _ regular operands
  have frame (i j : Nat) : Unapplied (packFrame n g.label j (args.eraseIdx i) k) := by
    apply Unapplied.app _ _ (instruction _ (by simp [Layout.frame,String.toList_append]))
    intro a h
    rcases List.mem_append.mp h with old | last
    · exact operands a (List.mem_of_mem_eraseIdx old)
    · exact (List.mem_singleton.mp last) ▸ Unapplied.free _
  have enter : Unapplied (.apply (n.eval g.category) [.apply g.label args,k]) :=
    binary (by simp [Layout.eval,String.toList_append]) obj (.free _)
  have reduce : Unapplied (.apply (n.reduce g.category) [.apply g.label args,k]) :=
    binary (by simp [Layout.reduce,String.toList_append]) obj (.free _)
  have push (slot : OperandSlot) (j : Nat) : Unapplied
      (.apply (n.eval slot.sort) [x slot.index,packFrame n g.label j (args.eraseIdx slot.index) k]) :=
    binary (by simp [Layout.eval,String.toList_append]) (.free _) (frame _ _)
  by_cases val : g.label ∈ s.values
  · simp only [controlRules,val,↓reduceIte,Id.run_pure,List.mem_singleton] at mem
    subst r
    exact .implicit rfl enter (binary (by simp [Layout.ret,String.toList_append]) obj (.free _))
  · cases ss with
    | nil =>
      simp only [controlRules,val,↓reduceIte,List.head?_nil,Id.run_pure,List.mem_singleton] at mem
      subst r
      exact .implicit rfl enter reduce
    | cons h t =>
      simp only [controlRules,val,↓reduceIte,List.head?_cons,Id.run_pure,List.mem_cons] at mem
      rcases mem with rfl | later
      · exact .implicit rfl enter (push h 0)
      · obtain ⟨⟨p,j⟩,_,rfl⟩ := List.mem_map.mp later
        refine .implicit rfl (binary (by simp [Layout.ret,String.toList_append]) (.free _) (frame _ _)) ?_
        dsimp only [controlRule]
        cases (h::t)[j+1]? with
        | none => exact reduce
        | some q => exact push q _

private theorem halt (n : Layout) (sort : String) : Resolved (haltRule n sort) := by
  refine .implicit rfl ?_ ?_
  · exact binary (by simp [Layout.ret,String.toList_append]) (.free _)
      (.app _ _ (instruction _ (by simp [Layout.halt,String.toList_append])) (by simp))
  · exact .app _ _ (instruction _ (by simp [Layout.done_,String.toList_append]))
      (by simp [Unapplied.free,var_])

private theorem surround (n : Layout) (r : RewriteRule) (i : Nat) (sort : String)
    (ready : Resolved r) : Resolved (contractionRule n r i sort (n.wrapperName r)) := by
  cases ready with
  | implicit bare left right =>
    exact .implicit (by simp [contractionRule,bare]) (binary
      (by simp [Layout.reduce,String.toList_append]) left (.free _))
      (binary (by simp [Layout.eval,String.toList_append]) right (.free _))
  | @declared d stated ok =>
    exact .declared (d := completedBindings (n.wrapperName r) d)
      (by simp [contractionRule,stated]) (contraction_admitted n r i sort d stated ok)

theorem ResolvedSource.instructions {l : LanguageDef.Source} (h : ResolvedSource l) (s : Spec)
    (r : RewriteRule) (member : r ∈ rows l s false) : Resolved r := by
  simp only [rows,Bool.false_eq_true,↓reduceIte,List.nil_append,List.mem_append] at member
  rcases member with (control | stop) | wrap
  · obtain ⟨g,known,ins⟩ := List.mem_flatMap.mp control
    exact controls _ _ _ _ (h.regular g known) ins
  · obtain ⟨ty,_,rfl⟩ := List.mem_map.mp stop
    exact halt _ _
  · obtain ⟨⟨guest,i⟩,idx,one⟩ := List.mem_flatMap.mp wrap
    obtain ⟨ty,_,rfl⟩ := List.mem_map.mp one
    exact surround _ _ _ _ (h.resolved guest (List.fst_mem_of_mem_zipIdx idx))

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory

#print axioms Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory.ResolvedSource.instructions
