module

public import Mettapedia.GSLT.Compilation.EvaluationSourceReturns

/-! # Symbolic admission of continuation transfer

A source-declared stage supplies its numbered row in the real generated
block. Uniqueness of its source catalogue key excludes any competitor. The
argument and result sorts can change at both ends of a resume.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
open Mettapedia.OSLF.MeTTaIL.Syntax
open Control.AuthoredEvaluation (Spec)
open Administration (ControlShape OperandView selectsLayout rawRows whole atSlot vars_rows operands kont)
open SortedExecution (argumentSort)

private theorem selected {l : LanguageDef.Source} {s : Spec} {c : Code} (em : emitFor l s false = .ok c)
    {arity : Nat} {inner frame name : String} {i : Fin arity} {dest : OperandView arity (layout l).forbidden} {ctx : List (String × TypeExpr)}
    (single : (returnKeys l s).count ((layout l).ret inner,frame) = 1)
    (member : controlRule name ctx (OperandView.focused (avoid := (layout l).forbidden) ((layout l).ret inner) frame i).schema dest.schema ∈ rawRows c) :
    selectsLayout {l with «rewrites» := rawRows c} name (.focused ((layout l).ret inner) frame i) dest = true := by
  let row := controlRule name ctx (OperandView.focused (avoid := (layout l).forbidden) ((layout l).ret inner) frame i).schema dest.schema
  let q := ControlShape.second ((layout l).ret inner) frame
  let rs := (rawRows c).filter (fun r => q.admits r.left)
  have size : rs.length = 1 := (return_candidate_count em inner frame).trans single
  have inside : row ∈ rs := List.mem_filter.mpr ⟨member,by simp [row,q,ControlShape.admits,Administration.possibleHead,
    controlRule,OperandView.schema,OperandView.render]⟩
  have one : rs = [row] := by
    cases h : rs with
    | nil => rw [h] at inside; cases inside
    | cons hd tail =>
      rw [h] at size inside
      cases tail with
      | nil => exact congrArg (fun r => [r]) (List.mem_singleton.mp inside).symm
      | cons a t => simp at size
  have pick : q.select? {l with «rewrites» := rawRows c} = some row := by
    change (match rs with | [r] => if r.premises.isEmpty then some r else none | _ => none) = _
    rw [one]; rfl
  change (q.select? _).any _ = true
  rw [pick]; exact beq_self_eq_true _

private theorem controls_inside {l : LanguageDef.Source} {s : Spec} {c : Code} (em : emitFor l s false = .ok c)
    {g : GrammarRule} (inLang : g ∈ l.terms) {r}
    (mem : r ∈ controlRules (layout l) s g (slots s g)) : r ∈ rawRows c := by
  rw [emitted_rows em]
  simp only [rows,Bool.false_eq_true,↓reduceIte,List.nil_append,List.mem_append]
  exact Or.inl (Or.inl (List.mem_flatMap.mpr ⟨g,inLang,mem⟩))

private theorem source_slot {l : LanguageDef.Source} {s : Spec} {keep : Bool} {c : Code}
    (em : emitFor l s keep = .ok c) {g : GrammarRule} (inLang : g ∈ l.terms) {j i : Nat}
    (here : (s.order g.label)[j]? = some i) :
    StrictExecution.slotCheck g (argumentSort g i) i = true := by
  obtain ⟨x,ty,found⟩ := ((emitFor_coverage l s keep).mp ⟨c,em⟩).1 g inLang i
    (List.mem_iff_getElem?.mpr ⟨j,here⟩)
  simp [StrictExecution.slotCheck,argumentSort,readSlot,found,Except.toOption]

theorem resume_checked {l : LanguageDef.Source} {s : Spec} {c : Code} (em : emitFor l s false = .ok c)
    {g : GrammarRule} (inLang : g ∈ l.terms) (active : g.label ∉ s.values) {j i : Nat}
    (here : (s.order g.label)[j]? = some i)
    (single : (returnKeys l s).count ((layout l).ret (argumentSort g i),(layout l).frame g.label j) = 1) :
    StrictExecution.resumeFor (argumentSort g) (layout l) {l with «rewrites» := rawRows c} g g.category j i
      (s.order g.label)[j+1]? = true := by
  let n := layout l
  let ps := slots s g
  let p : OperandSlot := ⟨i,argumentSort g i⟩
  have hp := (StrictExecution.slot_spec (source_slot em inLang here)).1
  have picked : ps[j]? = some p := by simp [ps,slots,List.getElem?_map,here,p]
  let src := atSlot n (n.ret p.sort) g j p hp
  let nm := n.stem ++ "Resume_" ++ g.label ++ "_" ++ toString j
  let ctx := [(register n.forbidden g.params.length "continuation",TypeExpr.base (n.kont g.category))]
  cases live : ps with
  | nil => rw [live] at picked; simp at picked
  | cons h t =>
    rw [live] at picked
    have zipped : (p,j) ∈ (h::t).zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr picked
    have choose (dest : OperandView g.params.length n.forbidden)
        (hit : controlRule nm ctx src.schema dest.schema ∈ controlRules n s g (h::t)) :
        selectsLayout {l with «rewrites» := rawRows c} nm src dest = true :=
      selected em (i := ⟨i,hp⟩) single (controls_inside em inLang (live ▸ hit))
    cases next : (s.order g.label)[j+1]? with
    | none =>
      have last : (h::t)[j+1]? = none := by rw [←live]; simp [ps,slots,List.getElem?_map,next]
      simp only [StrictExecution.resumeFor,dite_eq_left hp]
      apply choose
      simp only [controlRules,active,↓reduceIte,List.head?_cons,Id.run_pure,List.mem_cons,List.mem_map]
      right
      refine ⟨(p,j),zipped,?_⟩
      simp [src,atSlot,whole,OperandView.schema,OperandView.render,vars_rows,operands,kont,packFrame,last,nm,ctx]
      rfl
    | some k =>
      let q : OperandSlot := ⟨k,argumentSort g k⟩
      have hq := (StrictExecution.slot_spec (source_slot em inLang next)).1
      have another : (h::t)[j+1]? = some q := by rw [←live]; simp [ps,slots,List.getElem?_map,next,q]
      simp only [StrictExecution.resumeFor,dite_eq_left hp,dite_eq_left hq]
      apply choose
      simp only [controlRules,active,↓reduceIte,List.head?_cons,Id.run_pure,List.mem_cons,List.mem_map]
      right
      refine ⟨(p,j),zipped,?_⟩
      simp [src,atSlot,OperandView.schema,OperandView.render,vars_rows,operands,kont,packFrame,another,nm,ctx,p,q]
      rfl

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
