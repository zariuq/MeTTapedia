module

public import Mettapedia.GSLT.Compilation.EvaluationSourceInventory

/-! # Unique evaluator entry rows in the source-generated inventory -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.Control.AuthoredEvaluation (Spec)
open Administration (ControlShape possibleHead rawRows)

theorem ret_ne_eval (n : Layout) (a b : String) : n.ret a ≠ n.eval b := by
  intro eq
  have rest : "Apply_" ++ a = "Eval_" ++ b := (String.append_right_inj n.stem).mp (by simpa only [Layout.ret,Layout.eval,String.append_assoc] using eq)
  have impossible := congrArg (fun s : String => s.toList.head?) rest
  simp at impossible

protected theorem reduce_ne_eval (n : Layout) (a b : String) : n.reduce a ≠ n.eval b := by
  intro eq
  have rest : "Reduce_" ++ a = "Eval_" ++ b := (String.append_right_inj n.stem).mp (by simpa only [Layout.reduce,Layout.eval,String.append_assoc] using eq)
  have impossible := congrArg (fun s : String => s.toList.head?) rest
  simp at impossible
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory (reduce_ne_eval)

theorem source_entry {n : Layout} (s : Spec) (g : GrammarRule) (ps : List OperandSlot) :
    ∃ r, (controlRules n s g ps).take 1 = [r] ∧ ∃ xs k,
      r.left = .apply (n.eval g.category) [.apply g.label xs,k] ∧ r.premises = [] := by
  by_cases val : g.label ∈ s.values
  · simp [controlRules,val,controlRule]
  · cases ps with
    | nil => simp [controlRules,val,controlRule]
    | cons h t => simp [controlRules,val,controlRule]

theorem source_resumes {n : Layout} (s : Spec) (g : GrammarRule) (ps : List OperandSlot)
    {r : RewriteRule} (member : r ∈ (controlRules n s g ps).tail) :
    ∃ inner x stage ks, r.left = .apply (n.ret inner) [x,.apply (n.frame g.label stage) ks] := by
  by_cases val : g.label ∈ s.values
  · simp [controlRules,val] at member
  · cases ps with
    | nil => simp [controlRules,val] at member
    | cons h t =>
      simp only [controlRules,val,↓reduceIte,List.head?_cons,Id.run_pure,List.tail_cons,List.mem_map] at member
      obtain ⟨⟨p,j⟩,_,rfl⟩ := member
      exact ⟨p.sort,_,j,_,rfl⟩

private theorem entry_single {n : Layout} (s : Spec) (g : GrammarRule) (ps : List OperandSlot)
    (sort head : String) :
    (controlRules n s g ps).filter (fun r => (ControlShape.first (n.eval sort) head).admits r.left) =
      if g.category = sort ∧ g.label = head then (controlRules n s g ps).take 1 else [] := by
  let rules := controlRules n s g ps
  have partition : rules = rules.take 1 ++ rules.tail := by
    cases rules <;> rfl
  obtain ⟨r,only,args,k,form,_⟩ := source_entry (n := n) s g ps
  have tail : rules.tail.filter (fun r => (ControlShape.first (n.eval sort) head).admits r.left) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro row member
    obtain ⟨inner,x,j,ks,shape⟩ := source_resumes s g ps member
    simp [shape,ControlShape.admits,ret_ne_eval]
  change rules.filter _ = if _ then rules.take 1 else []
  conv_lhs => rw [partition,List.filter_append,tail,List.append_nil]
  change rules.take 1 = [r] at only
  rw [only]
  simp only [List.filter_cons,List.filter_nil]
  simp [form,ControlShape.admits,possibleHead,Layout.eval]

theorem flat_at {α β : Type} [DecidableEq α] (needle : α) (output : α → List β) (xs : List α)
    (unique : xs.Nodup) (present : needle ∈ xs) :
    xs.flatMap (fun a => if a = needle then output a else []) = output needle := by
  induction xs with
  | nil => cases present
  | cons x xs ih =>
    obtain ⟨absent,distinct⟩ := List.nodup_cons.mp unique
    by_cases same : x = needle
    · subst x
      have empty : xs.flatMap (fun a => if a = needle then output a else []) = [] := by
        apply List.flatMap_eq_nil_iff.mpr
        intro a mem
        have diff : a ≠ needle := fun eq => absent (eq ▸ mem)
        simp [diff]
      simp [empty]
    · have inside := (List.mem_cons.mp present).resolve_left (Ne.symm same)
      simpa [same] using ih distinct inside

/-- All other constructor entries, resume rows, returns and contractions
are excluded from the complete Eval selector using only the source grammar
and its ordinary validation. -/
theorem eval_candidates {l : LanguageDef.Source} {s : Spec} {code : Code}
    (valid : l.validate = []) (emitted : emitFor l s false = .ok code) {g : GrammarRule} (declared : g ∈ l.terms) :
    (rawRows code).filter (fun r => (ControlShape.first ((layout l).eval g.category) g.label).admits r.left) =
      (controlRules (layout l) s g (slots s g)).take 1 := by
  let n := layout l
  let p := fun r : RewriteRule => (ControlShape.first (n.eval g.category) g.label).admits r.left
  have ha : (l.typeNames.map (haltRule n)).filter p = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r member
    obtain ⟨ty,_,rfl⟩ := List.mem_map.mp member
    simp [p,haltRule,controlRule,ControlShape.admits,ret_ne_eval]
  have hw : (l.rewrites.zipIdx.flatMap (wrappers n l)).filter p = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r member
    obtain ⟨⟨row,idx⟩,_,one⟩ := List.mem_flatMap.mp member
    obtain ⟨ty,_,rfl⟩ := List.mem_map.mp one
    simp [p,contractionRule,wrapRule,ControlShape.admits,reduce_ne_eval]
  have unique := LanguageDef.Source.constructorLabels_nodup_of_validate_eq_nil l valid
  have just : (l.terms.flatMap (fun x => controlRules n s x (slots s x))).filter p =
        (controlRules n s g (slots s g)).take 1 := by
    rw [List.filter_flatMap]
    refine Eq.trans (List.flatMap_congr (fun x mem => ?_)) (flat_at g (fun x => (controlRules n s x (slots s x)).take 1) _ unique.of_map declared)
    have iff : (x.category = g.category ∧ x.label = g.label) ↔ x = g :=
      ⟨fun h => List.inj_on_of_nodup_map unique mem declared h.2,fun e => e ▸ ⟨rfl,rfl⟩⟩
    exact (entry_single s x (slots s x) g.category g.label).trans (if_congr iff rfl rfl)
  rw [emitted_rows emitted]
  change ([] ++ ((l.terms.flatMap (fun x => controlRules n s x (slots s x))) ++ l.typeNames.map (haltRule n) ++
    l.rewrites.zipIdx.flatMap (wrappers n l))).filter p = _
  rw [List.nil_append,List.filter_append,List.filter_append,ha,hw,List.append_nil,List.append_nil]
  exact just

/-- Every legal Eval input has exactly one raw candidate, with its input
constructor and no premises, before the ordinary reader infers types. -/
theorem eval_unique {l : LanguageDef.Source} {s : Spec} {code : Code} (valid : l.validate = [])
    (emitted : emitFor l s false = .ok code) {g : GrammarRule} (declared : g ∈ l.terms) :
    let n := layout l
    ∃ r, (rawRows code).filter (fun row => (ControlShape.first (n.eval g.category) g.label).admits row.left) = [r] ∧
      ∃ xs k, r.left = .apply (n.eval g.category) [.apply g.label xs,k] ∧ r.premises = [] := by
  dsimp only
  rw [eval_candidates valid emitted declared]
  exact source_entry s g (slots s g)

private theorem choose_entry {l : LanguageDef.Source} {s : Spec} {c : Code} (valid : l.validate = [])
    (emitted : emitFor l s false = .ok c) {g : GrammarRule} (declared : g ∈ l.terms)
    {r : RewriteRule} (head : (controlRules (layout l) s g (slots s g)).take 1 = [r])
    (emp : r.premises = []) :
    (ControlShape.first ((layout l).eval g.category) g.label).select? {l with «rewrites» := rawRows c} = some r := by
  unfold ControlShape.select?
  change (match (rawRows c).filter _ with | [row] => if row.premises.isEmpty then some row else none | _ => none) = some r
  rw [eval_candidates valid emitted declared,head]
  change (if r.premises.isEmpty then some r else none) = some r
  simp [emp]

open Administration (whole atSlot selectsLayout OperandView vars_rows operands kont)

/-- Source-only symbolic admission of the complete initial control check
on the raw output, for every validated grammar and every legal strict
order, including genuine sort changes. -/
theorem enter_checked {l : LanguageDef.Source} {s : Spec} {c : Code} (valid : l.validate = [])
    (emitted : emitFor l s false = .ok c) {g : GrammarRule} (declared : g ∈ l.terms) :
    StrictExecution.enterFor (SortedExecution.argumentSort g) s (layout l) {l with «rewrites» := rawRows c} g g.category = true := by
  let n := layout l
  let ctx := [(register n.forbidden g.params.length "continuation",TypeExpr.base (n.kont g.category))]
  let src := whole (n.eval g.category) g n.forbidden
  have choosing (name : String) (dst : OperandView g.params.length n.forbidden)
      (first : (controlRules n s g (slots s g)).take 1 = [controlRule name ctx src.schema dst.schema]) :
      selectsLayout {l with «rewrites» := rawRows c} name src dst = true := by
    have sel := choose_entry valid emitted declared first rfl
    change ((ControlShape.first (n.eval g.category) g.label).select? {l with «rewrites» := rawRows c}).any _ = true
    rw [sel]; simp [controlRule]
  by_cases val : g.label ∈ s.values
  · simp only [StrictExecution.enterFor,val,↓reduceIte]
    apply choosing
    simp [controlRules,val,src,whole,OperandView.schema,OperandView.render,vars_rows,kont,ctx]
    rfl
  · cases h : s.order g.label with
    | nil =>
      simp only [StrictExecution.enterFor,val,↓reduceIte,h]
      apply choosing
      simp [controlRules,slots,h,val,src,whole,OperandView.schema,OperandView.render,vars_rows,kont,ctx]
      rfl
    | cons i rest =>
      have base := ((emitFor_coverage l s false).mp ⟨c,emitted⟩).1
      obtain ⟨x,ty,found⟩ := base g declared i (by simp [h])
      have fits := (List.getElem?_eq_some_iff.mp found).1
      simp only [StrictExecution.enterFor,val,↓reduceIte,h,dite_eq_left fits]
      apply choosing
      simp [controlRules,slots,h,val,src,whole,atSlot,OperandView.schema,OperandView.render,vars_rows,operands,kont,ctx,packFrame]
      rfl

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
