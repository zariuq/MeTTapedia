module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordSites

/-! # Every selected unary field has an installed physical site

The field name and ordinal are recovered from the public presentation.
The completeness condition requires the actual argument vector to have
the declared arity and each selected binder argument to have its wrapper.
Every term in the seven lambda semantics meets this condition.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.Sites
open Mettapedia.OSLF.MeTTaIL.Syntax
open Control.LocalStrategy (Place namedSlot)
open Control.AuthoredEvaluation.Named (parameters)
open Control.Sestoft

private theorem registered {p : Program} {head ps} (valid : parameters p.presentation head = .ok ps) :
    ∃ (i : Nat) (g : GrammarRule), p.presentation.terms[i]? = some g ∧ g.label = head ∧ g.params = ps := by
  unfold parameters at valid
  generalize table : p.presentation.terms.filter (fun g => g.label == head) = rows at valid
  cases rows with
  | nil => contradiction
  | cons g tail => cases tail with
    | cons => contradiction
    | nil =>
      obtain rfl := Except.ok.inj valid
      have inside := List.mem_filter.mp (table ▸ (List.mem_singleton_self g))
      obtain ⟨i,found⟩ := List.getElem?_of_mem inside.1
      exact ⟨i,g,found,beq_iff_eq.mp inside.2,rfl⟩

theorem slot_name {ps f i} (chosen : namedSlot ps f = some i) : (ps.get i).bodyName = f := by
  unfold namedSlot at chosen
  generalize selected : (List.finRange ps.length).filter (fun j => (ps.get j).bodyName == f) = hits at chosen
  cases hits with
  | nil => contradiction
  | cons j js => cases js with
    | cons => contradiction
    | nil =>
      obtain rfl := Option.some.inj chosen
      have inside : j ∈ (List.finRange ps.length).filter (fun k => (ps.get k).bodyName == f) := selected ▸ List.mem_singleton_self j
      exact beq_iff_eq.mp (List.mem_filter.mp inside).2

structure Conforms (ps : List TermParam) (args : List Pattern) : Prop where
  arity : args.length = ps.length
  operands : ∀ i : Fin ps.length, ∃ (wrap : Wrapper) (child : Pattern),
    wrap.fits (ps.get i) = true ∧ args[i.val]? = some (wrap.put child)

theorem site_of_lookup {p : Program} {head ps args field x} (decl : parameters p.presentation head = .ok ps)
    (typed : Conforms ps args) (lookup : p.interface.locate (.apply head args) field = some x) :
    ∃ s : Site p, s.parent = .apply head args ∧ s.key = field ∧ s.child = x.child ∧ s.put = x.put := by
  obtain ⟨ordinal,g,found,rfl,rfl⟩ := registered decl
  cases slot : namedSlot g.params field with
  | none =>
    simp only [Program.interface,Program.strategies,Strategies.interface,place,decl,bind,Except.toOption,Option.bind,slot,
      Option.map_none] at lookup
    contradiction
  | some i =>
    have name := slot_name slot
    obtain ⟨wrap,child,fits,selected⟩ := typed.operands i
    let site : Site p := {
      ordinal, grammar := g, registered := found, slot := i, parametersAt := decl, byName := name.symm ▸ slot
      arguments := args, arity := typed.arity, wrapper := wrap, supported := fits, child, selected }
    have key : site.key = field := name
    have got : some x = some (⟨site.child,site.put⟩ : Place Pattern) := by
      rw [←site.located,key]; exact lookup.symm
    obtain rfl := Option.some.inj got
    exact ⟨site,rfl,key,rfl,rfl⟩

private theorem plain_conforms {ps args} (arity : args.length = ps.length)
    (ordinary : ∀ p ∈ ps, ∃ name ty, p = TermParam.simple name ty) : Conforms ps args := by
  refine ⟨arity,fun i => ?_⟩
  have within : i.val < args.length := by rw [arity]; exact i.isLt
  obtain ⟨n,t,eq⟩ := ordinary (ps.get i) (List.get_mem ..)
  exact ⟨.argument,args[i.val],by rw [eq]; rfl,List.getElem?_eq_getElem within⟩

theorem empty_locate (p : Program) (h f : String) : p.interface.locate (.apply h []) f = none := by
  cases decl : parameters p.presentation h with
  | error => simp [Program.interface,Program.strategies,Strategies.interface,place,decl,bind,Except.toOption,Option.bind]
  | ok ps =>
    cases slot : namedSlot ps f <;>
      simp [Program.interface,Program.strategies,Strategies.interface,place,decl,slot,bind,Except.toOption,Option.bind]

/-- Every named port actually exposed on a lambda input, including a port
used only to test a sibling, belongs to its compiled constructor row. -/
theorem lambda_site {p : Program} {layout t field x} (law : SestoftAgreement.Laws p layout) (term : Term layout t)
    (found : p.interface.locate t field = some x) :
    ∃ s : Site p, s.parent = t ∧ s.key = field ∧ s.child = x.child ∧ s.put = x.put := by
  cases term with
  | free | bound => contradiction
  | ok => rw [empty_locate] at found; contradiction
  | abs d body =>
    apply site_of_lookup law.bodyField _ found
    refine ⟨rfl,fun i => ?_⟩
    have only : i = ⟨0,by decide⟩ := Fin.ext (by change i.val = 0; have := i.isLt; change i.val < 1 at this; omega)
    subst i
    exact ⟨.binder d,_,rfl,rfl⟩
  | apply fn arg =>
    apply site_of_lookup law.functionFields _ found
    apply plain_conforms
    · cases layout <;> rfl
    · intro p mem
      cases layout <;> simp only [SestoftAgreement.appPorts,Bool.false_eq_true,ite_true,ite_false,List.mem_cons,List.mem_nil_iff,or_false] at mem <;>
        rcases mem with rfl | rfl <;> exact ⟨_,_,rfl⟩

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.Sites
