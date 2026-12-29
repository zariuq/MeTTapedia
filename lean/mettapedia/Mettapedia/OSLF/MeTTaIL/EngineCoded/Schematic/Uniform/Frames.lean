module

public import Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform.Bindings

/-!
# Operands, instantiation and readback at a frame, on codes, with the frame as an input

A frame carries the binding sites of a premise and the address of the premise in its rule. The computations the
public checker makes at a frame are recursions on a pattern that track the child address and the binder depth
(`placeCalls`), and recursions along a list of arguments. With the frame, the bindings and the pattern as inputs,
a call (`call_computable'`), an operand (`expression_computable'`), a passage resolved at the bindings
(`resolveUse_computable`), a conclusion and a finished reduct (`conclusion_computable'`, `finish_computable'`), the
scoped instantiation of a request (`instantiate_computable'`), its offer (`offer_computable'`), and the readback of a
returned tuple (`receive_computable'`, `readFields_computable'`) are computable on codes.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform

open Mettapedia.Computability
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match (Bindings captureDepth mergeBindings matchPatternReading OccurrenceReading)
open Mettapedia.OSLF.MeTTaIL.PatternCode
open Mettapedia.OSLF.MeTTaIL.PatternCode.CodeComputable'
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (Passage Frame extraScope closedElements asRemainder)
open Mettapedia.OSLF.MeTTaIL.EngineCoded (stringBEq patternBEq lookup_computable mergeBindings_computable
  instantiateBVar_computable allSome allSome_computable allSome_cons mapM_eq_allSome parts_computable
  partBinders_computable getD_map_const getD_eq_getElem_of_lt optionString_casesOn)
open CodeComputable

/-! ## Recursion that tracks the child address and the binder depth -/

section Places

variable {γ : Type} [Coded γ]

/-- The calls of a recursion that tracks the child address and the binder depth: every part, at its address and
under its binders. -/
def placeCalls (parameter : γ × List ℕ × ℕ) (pattern : Pattern) : List ((γ × List ℕ × ℕ) × Pattern) :=
  (List.range (parts pattern).length).map fun index =>
    ((parameter.1, parameter.2.1 ++ [index], parameter.2.2 + (partBinders pattern).getD index 0),
      (parts pattern).getD index (.bvar 0))

theorem placeCalls_computable : CodeComputable₂ (placeCalls (γ := γ)) :=
  list_map (image := fun (x : (γ × List ℕ × ℕ) × Pattern) (index : ℕ) =>
      ((x.1.1, x.1.2.1 ++ [index], x.1.2.2 + (partBinders x.2).getD index 0), (parts x.2).getD index (.bvar 0)))
    (list_range (list_length (parts_computable.comp snd)))
    (pair (pair (fst.comp (fst.comp fst)) (pair (list_append (fst.comp (snd.comp (fst.comp fst)))
        (list_cons snd (const [])))
      (nat_add (snd.comp (snd.comp (fst.comp fst))) (list_getD 0 (partBinders_computable.comp (snd.comp fst)) snd))))
      (list_getD (.bvar 0) (parts_computable.comp (snd.comp fst)) snd))

omit [Coded γ] in
theorem placeCalls_smaller (parameter : γ × List ℕ × ℕ) (pattern : Pattern) :
    ∀ call ∈ placeCalls parameter pattern, patternCode call.2 < patternCode pattern := by
  intro call member
  obtain ⟨index, inside, rfl⟩ := List.mem_map.mp member
  apply patternCode_lt_of_mem_parts
  rw [getD_eq_getElem_of_lt _ _ (List.mem_range.mp inside)]
  exact List.getElem_mem _

end Places

theorem map_range_getD {β δ : Type} (g : β → δ) (items : List β) (fallback : β) :
    (List.range items.length).map (fun index => g (items.getD index fallback)) = items.map g := by
  have listed := EngineCoded.map_getD_range items fallback
  calc (List.range items.length).map (fun index => g (items.getD index fallback))
      = ((List.range items.length).map fun index => items.getD index fallback).map g := by
        rw [List.map_map]; rfl
    _ = items.map g := by rw [listed]

theorem bind_pure_cons {β : Type} (first : Option β) (rest : Option (List β)) :
    (do let x ← first; let xs ← rest; return x :: xs) = first.bind fun x => rest.map (x :: ·) := by
  cases first <;> cases rest <;> rfl

/-- The values of an argument list, each read at its own address. -/
theorem indexed_eq {g : ℕ → Pattern → Option Pattern} {run : ℕ → List Pattern → Option (List Pattern)}
    (nil : ∀ i, run i [] = some [])
    (cons : ∀ i t ts, run i (t :: ts) = (g i t).bind fun v => (run (i + 1) ts).map (v :: ·)) :
    ∀ (i : ℕ) (ts : List Pattern),
      run i ts = allSome ((List.range ts.length).map fun j => g (i + j) (ts.getD j (.bvar 0)))
  | i, [] => by rw [nil]; rfl
  | i, t :: ts => by
      rw [cons, indexed_eq nil cons (i + 1) ts, List.length_cons, List.range_succ_eq_map, List.map_cons, allSome_cons]
      simp only [Nat.add_zero, List.getD_cons_zero, List.map_map, Function.comp_def, List.getD_cons_succ]
      have shifted : ∀ j : ℕ, i + 1 + j = i + (j + 1) := fun j => by omega
      simp only [shifted]

/-! ## Calls and splices -/

/-- What a call reads: the frame, the bindings, the depth, the name and the supplied arguments. -/
abbrev CallInput := Frame × Bindings × ℕ × String × List Pattern

/-- **A call at a frame is computable on codes in all its data.** -/
theorem call_computable' : CodeComputable fun x : CallInput => x.1.call x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 :=
  (bindOf (fun x value => ((x.1.parameter x.2.2.2.1 x.2.2.1).supply x.2.2.2.2).act value)
    (lookup_computable.comp (pair (fst.comp snd) (fst.comp (snd.comp (snd.comp snd)))))
    (act_computable'.comp (pair (supply_computable.comp (pair (parameter_computable.comp (pair (fst.comp fst)
      (pair (fst.comp (snd.comp (snd.comp (snd.comp fst)))) (fst.comp (snd.comp (snd.comp fst))))))
      (snd.comp (snd.comp (snd.comp (snd.comp fst)))))) snd))).of_eq fun _ => rfl

theorem closedElements_computable' : CodeComputable₂ closedElements :=
  (casesOn (pattern := fun x : CollType × Pattern => x.2) (onBVar := fun _ _ => (none : Option (List Pattern)))
    (onFVar := fun _ _ => none) (onApply := fun _ _ _ => none) (onLambda := fun _ _ _ => none)
    (onMultiLambda := fun _ _ _ _ => none) (onSubst := fun _ _ _ => none)
    (onCollection := fun x actual values rest => if (rest.isNone && actual == x.1) = true then some values else none)
    snd (const none) (const none) (const none) (const none) (const none) (const none)
    (CodeComputable.ite (CodeComputable.and (optionStringIsNone.comp (snd.comp (snd.comp snd)))
        (collTypeBEq.comp (pair (fst.comp snd) (fst.comp fst))))
      (option_some (fst.comp (snd.comp snd))) (const none))).of_eq fun x => by
    rcases x with ⟨kind, value⟩
    cases value with
    | collection actual values rest => cases rest <;> simp [closedElements]
    | _ => rfl

/-- What a splice reads: the frame, the bindings, the depth, the kind and the rest name. -/
abbrev SpliceInput := Frame × Bindings × ℕ × CollType × Option String

theorem splice_computable' :
    CodeComputable fun x : SpliceInput => x.1.splice x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  have called : CodeComputable fun y : SpliceInput × String =>
      (y.1.1.call y.1.2.1 y.1.2.2.1 y.2 []).bind (closedElements y.1.2.2.2.1) :=
    bindOf (fun (y : SpliceInput × String) value => closedElements y.1.2.2.2.1 value)
      (call_computable'.comp (pair (fst.comp fst) (pair (fst.comp (snd.comp fst)) (pair
        (fst.comp (snd.comp (snd.comp fst))) (pair snd (const []))))))
      (closedElements_computable'.comp (pair (fst.comp (snd.comp (snd.comp (snd.comp (fst.comp fst))))) snd))
  refine (optionString_casesOn (onNone := fun _ => some []) (onSome := fun x name =>
      (x.1.call x.2.1 x.2.2.1 name []).bind (closedElements x.2.2.2.1))
    (snd.comp (snd.comp (snd.comp snd))) (const (some [])) called).of_eq fun x => ?_
  rcases x with ⟨f, bs, depth, kind, rest⟩
  cases rest <;> rfl

/-! ## Operands -/

/-- The parameter of an operand: the frame and the bindings, with a child address and the depth. -/
abbrev OperandParameter := (Frame × Bindings) × List ℕ × ℕ

/-- What the combination at a node reads: the parameter, the node and the values of its parts. -/
abbrev NodeInput := OperandParameter × Pattern × List (Option Pattern)

theorem expressions_eq (f : Frame) (bs : Bindings) (depth : ℕ) : ∀ patterns : List Pattern,
    f.expressions bs depth patterns = allSome (patterns.map (f.expression bs depth))
  | [] => rfl
  | pattern :: patterns => by
      rw [List.map_cons, allSome_cons, ← expressions_eq f bs depth patterns]
      simp only [Frame.expressions]
      exact bind_pure_cons _ _

/-- An evaluated application: a head written as a call reads the values of the other arguments. -/
def evalCall (f : Frame) (bs : Bindings) (depth : ℕ) (arguments : List Pattern) (values : List (Option Pattern))
    (ordinary : Option Pattern) : Option Pattern :=
  Option.casesOn (motive := fun _ => Option Pattern) arguments.head? ordinary fun head =>
    @Pattern.casesOn (fun _ => Option Pattern) head (fun _ => ordinary)
      (fun name => (allSome values.tail).bind (f.call bs depth name)) (fun _ _ => ordinary) (fun _ _ => ordinary)
      (fun _ _ _ => ordinary) (fun _ _ => ordinary) (fun _ _ _ => ordinary)

/-- The operand of a node from the operands of its parts. -/
def expressionCombine (p : OperandParameter) (pattern : Pattern) (values : List (Option Pattern)) :
    Option Pattern :=
  @Pattern.casesOn (fun _ => Option Pattern) pattern (fun index => some (.bvar index))
    (fun name => p.1.1.call p.1.2 p.2.2 name [])
    (fun label arguments => if (label == Pattern.evalHead) = true then
        evalCall p.1.1 p.1.2 p.2.2 arguments values ((allSome values).map (.apply label))
      else (allSome values).map (.apply label))
    (fun binder _ => (values.headD none).map (.lambda binder))
    (fun arity binders _ => (values.headD none).map (.multiLambda arity binders))
    (fun _ _ => (values.getD 0 none).bind fun body => (values.getD 1 none).map fun value =>
      Substitution.instantiateBVar value body)
    (fun kind _ rest => (allSome values).bind fun fields => (p.1.1.splice p.1.2 p.2.2 kind rest).map fun suffix =>
      .collection kind (fields ++ suffix) none)

theorem expression_node (p : OperandParameter) (pattern : Pattern) :
    p.1.1.expression p.1.2 p.2.2 pattern = expressionCombine p pattern ((placeCalls p pattern).map fun call =>
      call.1.1.1.expression call.1.1.2 call.1.2.2 call.2) := by
  rcases p with ⟨⟨f, bs⟩, path, depth⟩
  cases pattern with
  | bvar index => simp [Frame.expression, expressionCombine]
  | fvar name => simp [Frame.expression, expressionCombine]
  | apply label arguments =>
      simp only [placeCalls, parts, partBinders, getD_map_const, Nat.add_zero, List.map_map, Function.comp_def]
      rw [map_range_getD (f.expression bs depth)]
      simp only [expressionCombine]
      rw [← expressions_eq]
      cases arguments with
      | nil => simp [Frame.expression, evalCall]
      | cons head rest =>
          cases head with
          | fvar name =>
              by_cases evaluated : (label == Pattern.evalHead) = true
              · simp only [Frame.expression, evaluated, ↓reduceIte, evalCall, List.head?_cons, List.map_cons,
                  List.tail_cons]
                rw [← expressions_eq]
                rfl
              · simp only [Frame.expression, evaluated, Bool.false_eq_true, ↓reduceIte]
          | _ =>
              by_cases evaluated : (label == Pattern.evalHead) = true
              · simp only [Frame.expression, evaluated, ↓reduceIte, evalCall, List.head?_cons]
              · simp only [Frame.expression, evaluated, Bool.false_eq_true, ↓reduceIte]
  | lambda binder body => simp [Frame.expression, expressionCombine, placeCalls, parts, partBinders]
  | multiLambda arity binders body => simp [Frame.expression, expressionCombine, placeCalls, parts, partBinders]
  | subst body replacement =>
      simp only [Frame.expression, expressionCombine, placeCalls, parts, partBinders, List.length_cons,
        List.length_nil, List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
        List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero, List.cons_append]
      cases f.expression bs (depth + 1) body <;> cases f.expression bs depth replacement <;> rfl
  | collection kind elements rest =>
      simp only [placeCalls, parts, partBinders, getD_map_const, Nat.add_zero, List.map_map, Function.comp_def]
      rw [map_range_getD (f.expression bs depth)]
      simp only [Frame.expression, expressionCombine]
      rw [← expressions_eq]
      cases f.expressions bs depth elements <;> cases f.splice bs depth kind rest <;> rfl

theorem evalCall_computable :
    CodeComputable fun x : Frame × Bindings × ℕ × List Pattern × List (Option Pattern) × Option Pattern =>
      evalCall x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 := by
  have ordinary : CodeComputable fun y : (Frame × Bindings × ℕ × List Pattern × List (Option Pattern) ×
      Option Pattern) × Pattern => y.1.2.2.2.2.2 := snd.comp (snd.comp (snd.comp (snd.comp (snd.comp fst))))
  have called : CodeComputable fun z : ((Frame × Bindings × ℕ × List Pattern × List (Option Pattern) ×
      Option Pattern) × Pattern) × String =>
      (allSome z.1.1.2.2.2.2.1.tail).bind (z.1.1.1.call z.1.1.2.1 z.1.1.2.2.1 z.2) :=
    bindOf (fun (z : ((Frame × Bindings × ℕ × List Pattern × List (Option Pattern) × Option Pattern) × Pattern) ×
        String) actual => z.1.1.1.call z.1.1.2.1 z.1.1.2.2.1 z.2 actual)
      (allSome_computable.comp (list_tail (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (fst.comp fst))))))))
      (call_computable'.comp (pair (fst.comp (fst.comp (fst.comp fst))) (pair (fst.comp (snd.comp (fst.comp (fst.comp fst))))
        (pair (fst.comp (snd.comp (snd.comp (fst.comp (fst.comp fst))))) (pair (snd.comp fst) snd)))))
  exact option_casesOn (list_head? (fst.comp (snd.comp (snd.comp snd)))) (snd.comp (snd.comp (snd.comp (snd.comp snd))))
    (casesOn (pattern := fun y : (Frame × Bindings × ℕ × List Pattern × List (Option Pattern) × Option Pattern) ×
        Pattern => y.2)
      (onBVar := fun y _ => y.1.2.2.2.2.2)
      (onFVar := fun y name => (allSome y.1.2.2.2.2.1.tail).bind (y.1.1.call y.1.2.1 y.1.2.2.1 name))
      (onApply := fun y _ _ => y.1.2.2.2.2.2) (onLambda := fun y _ _ => y.1.2.2.2.2.2)
      (onMultiLambda := fun y _ _ _ => y.1.2.2.2.2.2) (onSubst := fun y _ _ => y.1.2.2.2.2.2)
      (onCollection := fun y _ _ _ => y.1.2.2.2.2.2) snd (ordinary.comp fst) called (ordinary.comp fst)
      (ordinary.comp fst) (ordinary.comp fst) (ordinary.comp fst) (ordinary.comp fst))

theorem expressionCombine_computable :
    CodeComputable fun x : OperandParameter × Pattern × List (Option Pattern) =>
      expressionCombine x.1 x.2.1 x.2.2 := by
  have frame : CodeComputable fun x : OperandParameter × Pattern × List (Option Pattern) => x.1.1.1 :=
    fst.comp (fst.comp fst)
  have bs : CodeComputable fun x : OperandParameter × Pattern × List (Option Pattern) => x.1.1.2 :=
    snd.comp (fst.comp fst)
  have depth : CodeComputable fun x : OperandParameter × Pattern × List (Option Pattern) => x.1.2.2 :=
    snd.comp (snd.comp fst)
  have values : CodeComputable fun x : OperandParameter × Pattern × List (Option Pattern) => x.2.2 := snd.comp snd
  have every : CodeComputable fun x : OperandParameter × Pattern × List (Option Pattern) => allSome x.2.2 :=
    allSome_computable.comp values
  have first : CodeComputable fun x : OperandParameter × Pattern × List (Option Pattern) => x.2.2.headD none :=
    (list_headI values).of_eq fun x => by cases x.2.2 <;> rfl
  have ordinary : CodeComputable fun y : (OperandParameter × Pattern × List (Option Pattern)) × String ×
      List Pattern => (allSome y.1.2.2).map (Pattern.apply y.2.1) :=
    option_map (image := fun (y : NodeInput × String × List Pattern) values => Pattern.apply y.2.1 values)
      (every.comp fst) (apply (fst.comp (snd.comp fst)) snd)
  exact (casesOn (pattern := fun x : OperandParameter × Pattern × List (Option Pattern) => x.2.1)
    (onBVar := fun _ index => some (Pattern.bvar index))
    (onFVar := fun x name => x.1.1.1.call x.1.1.2 x.1.2.2 name [])
    (onApply := fun x label arguments => if (label == Pattern.evalHead) = true then
        evalCall x.1.1.1 x.1.1.2 x.1.2.2 arguments x.2.2 ((allSome x.2.2).map (.apply label))
      else (allSome x.2.2).map (.apply label))
    (onLambda := fun x binder _ => (x.2.2.headD none).map (.lambda binder))
    (onMultiLambda := fun x arity binders _ => (x.2.2.headD none).map (.multiLambda arity binders))
    (onSubst := fun x _ _ => (x.2.2.getD 0 none).bind fun body => (x.2.2.getD 1 none).map fun value =>
      Substitution.instantiateBVar value body)
    (onCollection := fun x kind _ rest => (allSome x.2.2).bind fun fields =>
      (x.1.1.1.splice x.1.1.2 x.1.2.2 kind rest).map fun suffix => .collection kind (fields ++ suffix) none)
    (fst.comp snd) (option_some (bvar snd))
    (call_computable'.comp (pair (frame.comp fst) (pair (bs.comp fst) (pair (depth.comp fst) (pair snd (const []))))))
    (CodeComputable.ite (stringBEq.comp (pair (fst.comp snd) (const Pattern.evalHead)))
      (evalCall_computable.comp (pair (frame.comp fst) (pair (bs.comp fst) (pair (depth.comp fst) (pair (snd.comp snd)
        (pair (values.comp fst) ordinary))))))
      ordinary)
    (option_map (image := fun (y : NodeInput × Option String × Pattern) body => Pattern.lambda y.2.1 body)
      (first.comp fst) (lambda (fst.comp (snd.comp fst)) snd))
    (option_map (image := fun (y : NodeInput × ℕ × List String × Pattern) body => Pattern.multiLambda y.2.1 y.2.2.1 body)
      (first.comp fst) (multiLambda (fst.comp (snd.comp fst)) (fst.comp (snd.comp (snd.comp fst))) snd))
    (bindOf (fun (y : NodeInput × Pattern × Pattern) body =>
        (y.1.2.2.getD 1 none).map fun value => Substitution.instantiateBVar value body)
      (list_getD none (values.comp fst) (const 0))
      (option_map (image := fun (z : (NodeInput × Pattern × Pattern) × Pattern) value =>
          Substitution.instantiateBVar value z.2)
        (list_getD none (values.comp (fst.comp fst)) (const 1)) (instantiateBVar_computable.comp (pair snd (snd.comp fst)))))
    (bindOf (fun (y : NodeInput × CollType × List Pattern × Option String) fields =>
        (y.1.1.1.1.splice y.1.1.1.2 y.1.1.2.2 y.2.1 y.2.2.2).map fun suffix =>
          Pattern.collection y.2.1 (fields ++ suffix) none)
      (every.comp fst)
      (option_map (image := fun (z : (NodeInput × CollType × List Pattern × Option String) × List Pattern) suffix =>
          Pattern.collection z.1.2.1 (z.2 ++ suffix) none)
        (splice_computable'.comp (pair (frame.comp (fst.comp fst)) (pair (bs.comp (fst.comp fst)) (pair
          (depth.comp (fst.comp fst)) (pair (fst.comp (snd.comp fst)) (snd.comp (snd.comp (snd.comp fst))))))))
        (collection (fst.comp (snd.comp (fst.comp fst))) (list_append (snd.comp fst) snd) (const none))))).of_eq
    fun _ => rfl

/-- **An operand at a frame is computable on codes in the frame, the bindings, the depth and the pattern.** -/
theorem expression_computable' :
    CodeComputable fun x : Frame × Bindings × ℕ × Pattern => x.1.expression x.2.1 x.2.2.1 x.2.2.2 :=
  ((structural (value := fun (p : OperandParameter) pattern => p.1.1.expression p.1.2 p.2.2 pattern)
    (calls := placeCalls) (combine := expressionCombine) expression_node placeCalls_smaller placeCalls_computable
    expressionCombine_computable).comp (pair (pair (pair fst (fst.comp snd)) (pair (const []) (fst.comp (snd.comp snd))))
      (snd.comp (snd.comp snd)))).of_eq fun _ => rfl

theorem expressions_computable' :
    CodeComputable fun x : Frame × Bindings × ℕ × List Pattern => x.1.expressions x.2.1 x.2.2.1 x.2.2.2 :=
  (allSome_computable.comp (list_map (image := fun (x : Frame × Bindings × ℕ × List Pattern) pattern =>
      x.1.expression x.2.1 x.2.2.1 pattern)
    (snd.comp (snd.comp snd)) (expression_computable'.comp (pair (fst.comp fst) (pair (fst.comp (snd.comp fst))
      (pair (fst.comp (snd.comp (snd.comp fst))) snd)))))).of_eq fun _ => (expressions_eq _ _ _ _).symm

/-! ## Passages resolved at the bindings -/

/-- **A passage resolved at the bindings is computable on codes** in the frame, the bindings and the passage. -/
theorem resolveUse_computable :
    CodeComputable fun x : Frame × Bindings × Passage => x.1.resolveUse x.2.1 x.2.2 := by
  have operands : CodeComputable fun y : (Frame × Bindings × Passage) × List TypeExpr × ℕ × List Pattern × ℕ ×
      List Pattern × ℕ => y.1.1.expressions y.1.2.1 y.2.2.2.2.1 y.2.2.2.2.2.1 :=
    expressions_computable'.comp (pair (fst.comp fst) (pair (fst.comp (snd.comp fst)) (pair
      (fst.comp (snd.comp (snd.comp (snd.comp snd)))) (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))))))
  have resolved : CodeComputable fun z : ((Frame × Bindings × Passage) × List TypeExpr × ℕ × List Pattern × ℕ ×
      List Pattern × ℕ) × List Pattern =>
      Passage.apply z.1.2.1 z.1.2.2.1 z.1.2.2.2.1 z.1.2.2.2.2.1 z.2 (extraScope z.1.2.2.2.2.1 z.2) :=
    passage_apply.comp (pair (fst.comp (snd.comp fst)) (pair (fst.comp (snd.comp (snd.comp fst))) (pair
      (fst.comp (snd.comp (snd.comp (snd.comp fst)))) (pair (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp fst)))))
        (pair snd (extraScope_computable'.comp (pair (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp fst))))) snd)))))))
  refine (passage_cases (passage := fun x : Frame × Bindings × Passage => x.2.2)
    (onKeep := fun _ => Passage.keep) (onMove := fun _ capture use => Passage.move capture use)
    (onApply := fun x domains depth arguments target operands _ => Option.casesOn (motive := fun _ => Passage)
      (x.1.expressions x.2.1 target operands) Passage.blocked fun actual =>
        Passage.apply domains depth arguments target actual (extraScope target actual))
    (onBlocked := fun _ => Passage.blocked) (snd.comp snd) passage_keep (passage_move.comp snd)
    (option_casesOn operands passage_blocked resolved) passage_blocked).of_eq fun x => ?_
  rcases x with ⟨f, bs, passage⟩
  cases passage with
  | apply domains depth arguments target operands outer =>
      simp only [casePassage, Frame.resolveUse]
      cases f.expressions bs target operands <;> rfl
  | keep => rfl
  | move => rfl
  | blocked => rfl

/-! ## Conclusions and finished reducts -/

/-- **A conclusion at a frame is computable on codes in all its data.** -/
theorem conclusion_computable' :
    CodeComputable fun x : Frame × Bindings × String × List ℕ × ℕ => x.1.conclusion x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 :=
  (bindOf (fun x value => (x.1.resolveUse x.2.1 (x.1.production x.2.2.1 x.2.2.2.1 x.2.2.2.2)).act value)
    (lookup_computable.comp (pair (fst.comp snd) (fst.comp (snd.comp snd))))
    (act_computable'.comp (pair (resolveUse_computable.comp (pair (fst.comp fst) (pair (fst.comp (snd.comp fst))
      (production_computable.comp (pair (fst.comp fst) (snd.comp (snd.comp fst))))))) snd))).of_eq fun _ => rfl

/-- What a finished rest reads: the frame, the bindings, the address, the depth, the kind and the rest name. -/
abbrev FinishRestInput := Frame × Bindings × List ℕ × ℕ × CollType × Option String

theorem finishRest_computable' :
    CodeComputable fun x : FinishRestInput => x.1.finishRest x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 := by
  have concluded : CodeComputable fun y : FinishRestInput × String =>
      (y.1.1.conclusion y.1.2.1 y.2 y.1.2.2.1 y.1.2.2.2.1).bind (closedElements y.1.2.2.2.2.1) :=
    bindOf (fun (y : FinishRestInput × String) value => closedElements y.1.2.2.2.2.1 value)
      (conclusion_computable'.comp (pair (fst.comp fst) (pair (fst.comp (snd.comp fst)) (pair snd (pair
        (fst.comp (snd.comp (snd.comp fst))) (fst.comp (snd.comp (snd.comp (snd.comp fst)))))))))
      (closedElements_computable'.comp (pair (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (fst.comp fst)))))) snd))
  refine (optionString_casesOn (onNone := fun _ => some []) (onSome := fun x name =>
      (x.1.conclusion x.2.1 name x.2.2.1 x.2.2.2.1).bind (closedElements x.2.2.2.2.1))
    (snd.comp (snd.comp (snd.comp (snd.comp snd)))) (const (some [])) concluded).of_eq fun x => ?_
  rcases x with ⟨f, bs, path, depth, kind, rest⟩
  cases rest <;> rfl

theorem finished_eq (f : Frame) (bs : Bindings) (path : List ℕ) (depth : ℕ) (i : ℕ) (patterns : List Pattern) :
    f.finished bs path depth i patterns = allSome ((List.range patterns.length).map fun j =>
      f.finish bs (path ++ [i + j]) depth (patterns.getD j (.bvar 0))) :=
  indexed_eq (run := fun i patterns => f.finished bs path depth i patterns)
    (g := fun i pattern => f.finish bs (path ++ [i]) depth pattern) (fun _ => by simp [Frame.finished])
    (fun i t ts => by simp only [Frame.finished]; exact bind_pure_cons _ _) i patterns

/-- The finished reduct of a node from the finished reducts of its parts. -/
def finishCombine (p : OperandParameter) (pattern : Pattern) (values : List (Option Pattern)) : Option Pattern :=
  @Pattern.casesOn (fun _ => Option Pattern) pattern (fun index => some (.bvar index))
    (fun name => p.1.1.conclusion p.1.2 name p.2.1 p.2.2)
    (fun label _ => (allSome values).map (.apply label))
    (fun binder _ => (values.headD none).map (.lambda binder))
    (fun arity binders _ => (values.headD none).map (.multiLambda arity binders))
    (fun _ _ => (values.getD 1 none).bind fun value => (values.getD 0 none).map fun hole =>
      Substitution.instantiateBVar value hole)
    (fun kind elements rest => (allSome values).bind fun fields =>
      (p.1.1.finishRest p.1.2 (p.2.1 ++ [elements.length]) p.2.2 kind rest).map fun more =>
        .collection kind (fields ++ more) none)

theorem finish_node (p : OperandParameter) (pattern : Pattern) :
    p.1.1.finish p.1.2 p.2.1 p.2.2 pattern = finishCombine p pattern ((placeCalls p pattern).map fun call =>
      call.1.1.1.finish call.1.1.2 call.1.2.1 call.1.2.2 call.2) := by
  rcases p with ⟨⟨f, bs⟩, path, depth⟩
  cases pattern with
  | bvar index => simp [Frame.finish, finishCombine]
  | fvar name => simp [Frame.finish, finishCombine]
  | apply label arguments =>
      simp only [placeCalls, parts, partBinders, getD_map_const, Nat.add_zero, List.map_map, Function.comp_def]
      simp only [Frame.finish, finishCombine, finished_eq, Nat.zero_add]
  | lambda binder body => simp [Frame.finish, finishCombine, placeCalls, parts, partBinders]
  | multiLambda arity binders body => simp [Frame.finish, finishCombine, placeCalls, parts, partBinders]
  | subst body replacement =>
      simp only [Frame.finish, finishCombine, placeCalls, parts, partBinders, List.length_cons,
        List.length_nil, List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
        List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero, List.cons_append]
      cases f.finish bs (path ++ [1]) depth replacement <;> cases f.finish bs (path ++ [0]) (depth + 1) body <;> rfl
  | collection kind elements rest =>
      simp only [placeCalls, parts, partBinders, getD_map_const, Nat.add_zero, List.map_map, Function.comp_def]
      simp only [Frame.finish, finishCombine, finished_eq, Nat.zero_add]
      cases allSome ((List.range elements.length).map fun j => f.finish bs (path ++ [j]) depth
        (elements.getD j (.bvar 0))) <;> cases f.finishRest bs (path ++ [elements.length]) depth kind rest <;> rfl

theorem finishCombine_computable :
    CodeComputable fun x : OperandParameter × Pattern × List (Option Pattern) => finishCombine x.1 x.2.1 x.2.2 := by
  have frame : CodeComputable fun x : OperandParameter × Pattern × List (Option Pattern) => x.1.1.1 :=
    fst.comp (fst.comp fst)
  have bs : CodeComputable fun x : OperandParameter × Pattern × List (Option Pattern) => x.1.1.2 :=
    snd.comp (fst.comp fst)
  have path : CodeComputable fun x : OperandParameter × Pattern × List (Option Pattern) => x.1.2.1 :=
    fst.comp (snd.comp fst)
  have depth : CodeComputable fun x : OperandParameter × Pattern × List (Option Pattern) => x.1.2.2 :=
    snd.comp (snd.comp fst)
  have values : CodeComputable fun x : OperandParameter × Pattern × List (Option Pattern) => x.2.2 := snd.comp snd
  have every : CodeComputable fun x : OperandParameter × Pattern × List (Option Pattern) => allSome x.2.2 :=
    allSome_computable.comp values
  have first : CodeComputable fun x : OperandParameter × Pattern × List (Option Pattern) => x.2.2.headD none :=
    (list_headI values).of_eq fun x => by cases x.2.2 <;> rfl
  exact (casesOn (pattern := fun x : OperandParameter × Pattern × List (Option Pattern) => x.2.1)
    (onBVar := fun _ index => some (Pattern.bvar index))
    (onFVar := fun x name => x.1.1.1.conclusion x.1.1.2 name x.1.2.1 x.1.2.2)
    (onApply := fun x label _ => (allSome x.2.2).map (.apply label))
    (onLambda := fun x binder _ => (x.2.2.headD none).map (.lambda binder))
    (onMultiLambda := fun x arity binders _ => (x.2.2.headD none).map (.multiLambda arity binders))
    (onSubst := fun x _ _ => (x.2.2.getD 1 none).bind fun value => (x.2.2.getD 0 none).map fun hole =>
      Substitution.instantiateBVar value hole)
    (onCollection := fun x kind elements rest => (allSome x.2.2).bind fun fields =>
      (x.1.1.1.finishRest x.1.1.2 (x.1.2.1 ++ [elements.length]) x.1.2.2 kind rest).map fun more =>
        .collection kind (fields ++ more) none)
    (fst.comp snd) (option_some (bvar snd))
    (conclusion_computable'.comp (pair (frame.comp fst) (pair (bs.comp fst) (pair snd (pair (path.comp fst)
      (depth.comp fst))))))
    (option_map (image := fun (y : NodeInput × String × List Pattern) values => Pattern.apply y.2.1 values)
      (every.comp fst) (apply (fst.comp (snd.comp fst)) snd))
    (option_map (image := fun (y : NodeInput × Option String × Pattern) body => Pattern.lambda y.2.1 body)
      (first.comp fst) (lambda (fst.comp (snd.comp fst)) snd))
    (option_map (image := fun (y : NodeInput × ℕ × List String × Pattern) body => Pattern.multiLambda y.2.1 y.2.2.1 body)
      (first.comp fst) (multiLambda (fst.comp (snd.comp fst)) (fst.comp (snd.comp (snd.comp fst))) snd))
    (bindOf (fun (y : NodeInput × Pattern × Pattern) value =>
        (y.1.2.2.getD 0 none).map fun hole => Substitution.instantiateBVar value hole)
      (list_getD none (values.comp fst) (const 1))
      (option_map (image := fun (z : (NodeInput × Pattern × Pattern) × Pattern) hole =>
          Substitution.instantiateBVar z.2 hole)
        (list_getD none (values.comp (fst.comp fst)) (const 0)) (instantiateBVar_computable.comp (pair (snd.comp fst) snd))))
    (bindOf (fun (y : NodeInput × CollType × List Pattern × Option String) fields =>
        (y.1.1.1.1.finishRest y.1.1.1.2 (y.1.1.2.1 ++ [y.2.2.1.length]) y.1.1.2.2 y.2.1 y.2.2.2).map
          fun more => Pattern.collection y.2.1 (fields ++ more) none) (every.comp fst)
      (option_map (image := fun (z : (NodeInput × CollType × List Pattern × Option String) × List Pattern) more =>
          Pattern.collection z.1.2.1 (z.2 ++ more) none)
        (finishRest_computable'.comp (pair (frame.comp (fst.comp fst)) (pair (bs.comp (fst.comp fst)) (pair
          (list_append (path.comp (fst.comp fst)) (list_cons (list_length (fst.comp (snd.comp (snd.comp fst))))
            (const []))) (pair (depth.comp (fst.comp fst)) (pair (fst.comp (snd.comp fst))
              (snd.comp (snd.comp (snd.comp fst)))))))))
        (collection (fst.comp (snd.comp (fst.comp fst))) (list_append (snd.comp fst) snd) (const none))))).of_eq
    fun _ => rfl

/-- **A finished reduct at a frame is computable on codes in the frame, the bindings, the address, the depth and the
pattern.** -/
theorem finish_computable' :
    CodeComputable fun x : Frame × Bindings × List ℕ × ℕ × Pattern =>
      x.1.finish x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 :=
  ((structural (value := fun (p : OperandParameter) pattern => p.1.1.finish p.1.2 p.2.1 p.2.2 pattern)
    (calls := placeCalls) (combine := finishCombine) finish_node placeCalls_smaller placeCalls_computable
    finishCombine_computable).comp (pair (pair (pair fst (fst.comp snd)) (pair (fst.comp (snd.comp snd))
      (fst.comp (snd.comp (snd.comp snd))))) (snd.comp (snd.comp (snd.comp snd))))).of_eq fun _ => rfl

/-! ## Scoped instantiation of a request -/

/-- **A passage sending a value at a frame is computable on codes in all its data.** -/
theorem sending_computable :
    CodeComputable fun x : Frame × Bindings × ℕ × String × List ℕ × ℕ =>
      x.1.sending x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 :=
  (resolveUse_computable.comp (pair fst (pair (fst.comp snd) (forward_computable.comp (pair fst
    (snd.comp snd)))))).of_eq fun _ => rfl

/-- What the values spliced at a rest read: the frame, the port, the bindings, the name, the address, the depth and
the kind. -/
abbrev RestInput := Frame × ℕ × Bindings × String × List ℕ × ℕ × CollType

theorem restIndex_computable :
    CodeComputable fun x : RestInput × Pattern => some (asRemainder x.1.2.2.2.1
        (((x.1.1.sending x.1.2.2.1 x.1.2.1 x.1.2.2.2.1 x.1.2.2.2.2.1 x.1.2.2.2.2.2.1).act x.2).bind (closedElements x.1.2.2.2.2.2.2))) := by
  have sent : CodeComputable fun x : RestInput × Pattern =>
      (x.1.1.sending x.1.2.2.1 x.1.2.1 x.1.2.2.2.1 x.1.2.2.2.2.1 x.1.2.2.2.2.2.1).act x.2 :=
    act_computable'.comp (pair (sending_computable.comp (pair (fst.comp fst) (pair (fst.comp (snd.comp (snd.comp fst))) (pair (fst.comp (snd.comp fst)) (pair (fst.comp (snd.comp (snd.comp (snd.comp fst)))) (pair (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp fst))))) (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp fst)))))))))))) snd)
  have read : CodeComputable fun x : RestInput × Pattern =>
      ((x.1.1.sending x.1.2.2.1 x.1.2.1 x.1.2.2.2.1 x.1.2.2.2.2.1 x.1.2.2.2.2.2.1).act x.2).bind (closedElements x.1.2.2.2.2.2.2) :=
    bindOf (fun (x : RestInput × Pattern) v => closedElements x.1.2.2.2.2.2.2 v)
      sent (closedElements_computable'.comp (pair (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (fst.comp fst))))))) snd))
  have pending : CodeComputable fun x : RestInput × Pattern => (([] : List Pattern), some x.1.2.2.2.1) :=
    pair (const []) (someString_computable.comp (fst.comp (snd.comp (snd.comp (snd.comp fst)))))
  have present : CodeComputable fun x : (RestInput × Pattern) × List Pattern => (x.2, (none : Option String)) :=
    pair snd (const none)
  refine (option_some (option_casesOn (onNone := fun x : RestInput × Pattern =>
    (([] : List Pattern), some x.1.2.2.2.1)) (onSome := fun _ xs => (xs, (none : Option String)))
    read pending present)).of_eq ?_
  intro x
  cases ((x.1.1.sending x.1.2.2.1 x.1.2.1 x.1.2.2.2.1 x.1.2.2.2.2.1 x.1.2.2.2.2.2.1).act x.2).bind
    (closedElements x.1.2.2.2.2.2.2) <;> rfl

theorem restValues_computable' :
    CodeComputable fun x : RestInput × Pattern =>
      restValues x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2.1 x.1.2.2.2.2.2.1 x.1.2.2.2.2.2.2 x.2 := by
  have unchanged : CodeComputable fun y : (RestInput × Pattern) × CollType × List Pattern × Option String =>
      (some ([], some y.1.1.2.2.2.1) : Option (List Pattern × Option String)) :=
    option_some (pair (const []) (someString_computable.comp (fst.comp (snd.comp (snd.comp (snd.comp (fst.comp fst)))))))
  have sent : CodeComputable fun z : ((RestInput × Pattern) × CollType × List Pattern × Option String) × Pattern =>
      (z.1.1.1.1.sending z.1.1.1.2.2.1 z.1.1.1.2.1 z.1.1.1.2.2.2.1 z.1.1.1.2.2.2.2.1 z.1.1.1.2.2.2.2.2.1).act z.2 :=
    act_computable'.comp (pair (sending_computable.comp (pair (fst.comp (fst.comp (fst.comp fst))) (pair
      (fst.comp (snd.comp (snd.comp (fst.comp (fst.comp fst))))) (pair (fst.comp (snd.comp (fst.comp (fst.comp fst))))
        (pair (fst.comp (snd.comp (snd.comp (snd.comp (fst.comp (fst.comp fst))))))
          (pair (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (fst.comp (fst.comp fst)))))))
            (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (fst.comp (fst.comp fst)))))))))))))) snd)
  have moved : CodeComputable fun y : (RestInput × Pattern) × CollType × List Pattern × Option String =>
      (y.2.2.1.mapM (y.1.1.1.sending y.1.1.2.2.1 y.1.1.2.1 y.1.1.2.2.2.1 y.1.1.2.2.2.2.1 y.1.1.2.2.2.2.2.1).act).map
        fun ys => (ys, (none : Option String)) :=
    (option_map (image := fun (_ : (RestInput × Pattern) × CollType × List Pattern × Option String) ys =>
        (ys, (none : Option String)))
      (allSome_computable.comp (list_map (fst.comp (snd.comp snd)) sent)) (pair snd (const none))).of_eq fun _ => by
      rw [mapM_eq_allSome]
  have stuck : CodeComputable fun x : RestInput × Pattern =>
      (some ([], some x.1.2.2.2.1) : Option (List Pattern × Option String)) :=
    option_some (pair (const []) (someString_computable.comp (fst.comp (snd.comp (snd.comp (snd.comp fst))))))
  refine (casesOn (pattern := fun x : RestInput × Pattern => x.2)
    (onBVar := fun x _ => some (asRemainder x.1.2.2.2.1
        (((x.1.1.sending x.1.2.2.1 x.1.2.1 x.1.2.2.2.1 x.1.2.2.2.2.1 x.1.2.2.2.2.2.1).act x.2).bind (closedElements x.1.2.2.2.2.2.2))))
    (onFVar := fun x _ => some ([], some x.1.2.2.2.1))
    (onApply := fun x _ _ => some ([], some x.1.2.2.2.1)) (onLambda := fun x _ _ => some ([], some x.1.2.2.2.1))
    (onMultiLambda := fun x _ _ _ => some ([], some x.1.2.2.2.1))
    (onSubst := fun x _ _ => some ([], some x.1.2.2.2.1))
    (onCollection := fun x actual values rest =>
      if rest.isNone = true then
        (if (actual == x.1.2.2.2.2.2.2) = true then
          (values.mapM (x.1.1.sending x.1.2.2.1 x.1.2.1 x.1.2.2.2.1 x.1.2.2.2.2.1 x.1.2.2.2.2.2.1).act).map
            fun ys => (ys, none)
        else some ([], some x.1.2.2.2.1))
      else some ([], some x.1.2.2.2.1))
    snd (restIndex_computable.comp fst) (stuck.comp fst) (stuck.comp fst) (stuck.comp fst) (stuck.comp fst) (stuck.comp fst)
    (CodeComputable.ite (optionStringIsNone.comp (snd.comp (snd.comp snd)))
      (CodeComputable.ite (collTypeBEq.comp (pair (fst.comp snd) (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp
          (snd.comp (fst.comp fst)))))))))
        moved unchanged)
      unchanged)).of_eq fun x => by
    rcases x with ⟨⟨f, port, bs, name, path, depth, kind⟩, value⟩
    cases value with
    | collection actual values rest => cases rest <;> rfl
    | _ => rfl

theorem found_computable' : CodeComputable₂ fun (bs : Bindings) (name : String) => bs.find? (·.1 == name) :=
  list_find? fst (stringBEq.comp (pair (fst.comp snd) (snd.comp fst)))

theorem rest_computable' :
    CodeComputable fun x : RestInput × Option String =>
      x.1.1.rest x.1.2.1 x.1.2.2.1 x.1.2.2.2.2.2.2 x.1.2.2.2.2.1 x.1.2.2.2.2.2.1 x.2 := by
  have named : CodeComputable fun y : (RestInput × Option String) × String =>
      Option.casesOn (motive := fun _ => Option (List Pattern × Option String)) (y.1.1.2.2.1.find? (·.1 == y.2))
        (some ([], some y.2)) fun entry =>
          restValues y.1.1.1 y.1.1.2.1 y.1.1.2.2.1 y.2 y.1.1.2.2.2.2.1 y.1.1.2.2.2.2.2.1 y.1.1.2.2.2.2.2.2 entry.2 :=
    option_casesOn (found_computable'.comp (pair (fst.comp (snd.comp (snd.comp (fst.comp fst)))) snd))
      (option_some (pair (const []) (someString_computable.comp snd)))
      (restValues_computable'.comp (pair (pair (fst.comp (fst.comp (fst.comp fst))) (pair
        (fst.comp (snd.comp (fst.comp (fst.comp fst)))) (pair (fst.comp (snd.comp (snd.comp (fst.comp (fst.comp fst)))))
          (pair (snd.comp fst) (snd.comp (snd.comp (snd.comp (snd.comp (fst.comp (fst.comp fst)))))))))) (snd.comp snd)))
  refine (optionString_casesOn (onNone := fun _ => some ([], none)) (onSome := fun x name =>
      Option.casesOn (motive := fun _ => Option (List Pattern × Option String)) (x.1.2.2.1.find? (·.1 == name))
        (some ([], some name)) fun entry =>
          restValues x.1.1 x.1.2.1 x.1.2.2.1 name x.1.2.2.2.2.1 x.1.2.2.2.2.2.1 x.1.2.2.2.2.2.2 entry.2)
    snd (const (some ([], none))) named).of_eq fun x => ?_
  rcases x with ⟨⟨f, port, bs, name', path, depth, kind⟩, rest⟩
  cases rest with
  | none => rfl
  | some name =>
    simp only [Frame.rest]
    cases bs.find? (·.1 == name) <;> rfl

/-- The parameter of a scoped instantiation: the frame, the port and the bindings, with the address and depth. -/
abbrev InstantiateParameter := (Frame × ℕ × Bindings) × List ℕ × ℕ

/-- What the combination of a scoped instantiation at a node reads. -/
abbrev InstNode := InstantiateParameter × Pattern × List (Option Pattern)

theorem arguments_eq' (f : Frame) (port : ℕ) (bs : Bindings) (path : List ℕ) (depth : ℕ) (i : ℕ)
    (patterns : List Pattern) :
    f.arguments port bs path depth i patterns = allSome ((List.range patterns.length).map fun j =>
      f.instantiate port bs (path ++ [i + j]) depth (patterns.getD j (.bvar 0))) :=
  indexed_eq (run := fun i patterns => f.arguments port bs path depth i patterns)
    (g := fun i pattern => f.instantiate port bs (path ++ [i]) depth pattern) (fun _ => by simp [Frame.arguments])
    (fun i t ts => by simp only [Frame.arguments]; exact bind_pure_cons _ _) i patterns

/-- The scoped instantiation of a node from those of its parts. -/
def instantiateCombine (p : InstantiateParameter) (pattern : Pattern) (values : List (Option Pattern)) :
    Option Pattern :=
  @Pattern.casesOn (fun _ => Option Pattern) pattern (fun index => some (.bvar index))
    (fun name => Option.casesOn (motive := fun _ => Option Pattern) (p.1.2.2.find? (·.1 == name)) (some (.fvar name))
      fun entry => (p.1.1.sending p.1.2.2 p.1.2.1 name p.2.1 p.2.2).act entry.2)
    (fun label _ => (allSome values).map (.apply label))
    (fun binder _ => (values.headD none).map (.lambda binder))
    (fun arity binders _ => (values.headD none).map (.multiLambda arity binders))
    (fun _ _ => (values.getD 1 none).bind fun argument => (values.getD 0 none).map fun body =>
      Substitution.instantiateBVar argument body)
    (fun kind elements tail => (allSome values).bind fun fields =>
      (p.1.1.rest p.1.2.1 p.1.2.2 kind (p.2.1 ++ [elements.length]) p.2.2 tail).map fun more =>
        .collection kind (fields ++ more.1) more.2)

theorem instantiate_node (p : InstantiateParameter) (pattern : Pattern) :
    p.1.1.instantiate p.1.2.1 p.1.2.2 p.2.1 p.2.2 pattern = instantiateCombine p pattern
      ((placeCalls p pattern).map fun call => call.1.1.1.instantiate call.1.1.2.1 call.1.1.2.2 call.1.2.1 call.1.2.2
        call.2) := by
  rcases p with ⟨⟨f, port, bs⟩, path, depth⟩
  cases pattern with
  | bvar index => simp [Frame.instantiate, instantiateCombine]
  | fvar name =>
      simp only [Frame.instantiate, instantiateCombine]
      cases bs.find? (·.1 == name) with
      | none => rfl
      | some entry => rfl
  | apply label arguments =>
      simp only [placeCalls, parts, partBinders, getD_map_const, Nat.add_zero, List.map_map, Function.comp_def]
      simp only [Frame.instantiate, instantiateCombine, arguments_eq', Nat.zero_add]
  | lambda binder body => simp [Frame.instantiate, instantiateCombine, placeCalls, parts, partBinders]
  | multiLambda arity binders body => simp [Frame.instantiate, instantiateCombine, placeCalls, parts, partBinders]
  | subst body value =>
      simp only [Frame.instantiate, instantiateCombine, placeCalls, parts, partBinders, List.length_cons,
        List.length_nil, List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
        List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero, List.cons_append]
      cases f.instantiate port bs (path ++ [1]) depth value <;>
        cases f.instantiate port bs (path ++ [0]) (depth + 1) body <;> rfl
  | collection kind elements tail =>
      simp only [placeCalls, parts, partBinders, getD_map_const, Nat.add_zero, List.map_map, Function.comp_def]
      simp only [Frame.instantiate, instantiateCombine, arguments_eq', Nat.zero_add]
      cases allSome ((List.range elements.length).map fun j => f.instantiate port bs (path ++ [j]) depth
        (elements.getD j (.bvar 0))) <;> cases f.rest port bs kind (path ++ [elements.length]) depth tail <;> rfl

theorem instantiateCombine_computable :
    CodeComputable fun x : InstantiateParameter × Pattern × List (Option Pattern) =>
      instantiateCombine x.1 x.2.1 x.2.2 := by
  have frame : CodeComputable fun x : InstantiateParameter × Pattern × List (Option Pattern) => x.1.1.1 :=
    fst.comp (fst.comp fst)
  have port : CodeComputable fun x : InstantiateParameter × Pattern × List (Option Pattern) => x.1.1.2.1 :=
    fst.comp (snd.comp (fst.comp fst))
  have bs : CodeComputable fun x : InstantiateParameter × Pattern × List (Option Pattern) => x.1.1.2.2 :=
    snd.comp (snd.comp (fst.comp fst))
  have path : CodeComputable fun x : InstantiateParameter × Pattern × List (Option Pattern) => x.1.2.1 :=
    fst.comp (snd.comp fst)
  have depth : CodeComputable fun x : InstantiateParameter × Pattern × List (Option Pattern) => x.1.2.2 :=
    snd.comp (snd.comp fst)
  have values : CodeComputable fun x : InstantiateParameter × Pattern × List (Option Pattern) => x.2.2 :=
    snd.comp snd
  have every : CodeComputable fun x : InstantiateParameter × Pattern × List (Option Pattern) => allSome x.2.2 :=
    allSome_computable.comp values
  have first : CodeComputable fun x : InstantiateParameter × Pattern × List (Option Pattern) => x.2.2.headD none :=
    (list_headI values).of_eq fun x => by cases x.2.2 <;> rfl
  have named : CodeComputable fun y : (InstantiateParameter × Pattern × List (Option Pattern)) × String =>
      Option.casesOn (motive := fun _ => Option Pattern) (y.1.1.1.2.2.find? (·.1 == y.2)) (some (.fvar y.2))
        fun entry => (y.1.1.1.1.sending y.1.1.1.2.2 y.1.1.1.2.1 y.2 y.1.1.2.1 y.1.1.2.2).act entry.2 :=
    option_casesOn (found_computable'.comp (pair (bs.comp fst) snd)) (option_some (EngineCoded.fvar_computable.comp snd))
      (act_computable'.comp (pair (sending_computable.comp (pair (frame.comp (fst.comp fst)) (pair (bs.comp (fst.comp fst))
        (pair (port.comp (fst.comp fst)) (pair (snd.comp fst) (pair (path.comp (fst.comp fst))
          (depth.comp (fst.comp fst)))))))) (snd.comp snd)))
  exact (casesOn (pattern := fun x : InstantiateParameter × Pattern × List (Option Pattern) => x.2.1)
    (onBVar := fun _ index => some (Pattern.bvar index))
    (onFVar := fun x name => Option.casesOn (motive := fun _ => Option Pattern) (x.1.1.2.2.find? (·.1 == name))
      (some (.fvar name)) fun entry => (x.1.1.1.sending x.1.1.2.2 x.1.1.2.1 name x.1.2.1 x.1.2.2).act entry.2)
    (onApply := fun x label _ => (allSome x.2.2).map (.apply label))
    (onLambda := fun x binder _ => (x.2.2.headD none).map (.lambda binder))
    (onMultiLambda := fun x arity binders _ => (x.2.2.headD none).map (.multiLambda arity binders))
    (onSubst := fun x _ _ => (x.2.2.getD 1 none).bind fun argument => (x.2.2.getD 0 none).map fun body =>
      Substitution.instantiateBVar argument body)
    (onCollection := fun x kind elements tail => (allSome x.2.2).bind fun fields =>
      (x.1.1.1.rest x.1.1.2.1 x.1.1.2.2 kind (x.1.2.1 ++ [elements.length]) x.1.2.2 tail).map fun more =>
        .collection kind (fields ++ more.1) more.2)
    (fst.comp snd) (option_some (bvar snd)) named
    (option_map (image := fun (y : InstNode × String × List Pattern) values => Pattern.apply y.2.1 values)
      (every.comp fst) (apply (fst.comp (snd.comp fst)) snd))
    (option_map (image := fun (y : InstNode × Option String × Pattern) body => Pattern.lambda y.2.1 body)
      (first.comp fst) (lambda (fst.comp (snd.comp fst)) snd))
    (option_map (image := fun (y : InstNode × ℕ × List String × Pattern) body => Pattern.multiLambda y.2.1 y.2.2.1 body)
      (first.comp fst) (multiLambda (fst.comp (snd.comp fst)) (fst.comp (snd.comp (snd.comp fst))) snd))
    (bindOf (fun (y : InstNode × Pattern × Pattern) argument =>
        (y.1.2.2.getD 0 none).map fun body => Substitution.instantiateBVar argument body)
      (list_getD none (values.comp fst) (const 1))
      (option_map (image := fun (z : (InstNode × Pattern × Pattern) × Pattern) body => Substitution.instantiateBVar z.2 body)
        (list_getD none (values.comp (fst.comp fst)) (const 0)) (instantiateBVar_computable.comp (pair (snd.comp fst) snd))))
    (bindOf (fun (y : InstNode × CollType × List Pattern × Option String) fields =>
        (y.1.1.1.1.rest y.1.1.1.2.1 y.1.1.1.2.2 y.2.1 (y.1.1.2.1 ++ [y.2.2.1.length]) y.1.1.2.2
          y.2.2.2).map fun more => Pattern.collection y.2.1 (fields ++ more.1) more.2) (every.comp fst)
      (option_map (image := fun (z : (InstNode × CollType × List Pattern × Option String) × List Pattern)
          (more : List Pattern × Option String) => Pattern.collection z.1.2.1 (z.2 ++ more.1) more.2)
        (rest_computable'.comp (pair (pair (frame.comp (fst.comp fst)) (pair (port.comp (fst.comp fst)) (pair
          (bs.comp (fst.comp fst)) (pair (const "") (pair (list_append (path.comp (fst.comp fst))
            (list_cons (list_length (fst.comp (snd.comp (snd.comp fst)))) (const []))) (pair (depth.comp (fst.comp fst))
              (fst.comp (snd.comp fst))))))))
          (snd.comp (snd.comp (snd.comp fst)))))
        (collection (fst.comp (snd.comp (fst.comp fst))) (list_append (snd.comp fst) (fst.comp snd)) (snd.comp snd))))).of_eq
    fun _ => rfl

/-- **The scoped instantiation of a pattern at a frame is computable on codes in all its data.** -/
theorem instantiate_computable' :
    CodeComputable fun x : Frame × ℕ × Bindings × List ℕ × ℕ × Pattern =>
      x.1.instantiate x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 :=
  ((structural (value := fun (p : InstantiateParameter) pattern =>
      p.1.1.instantiate p.1.2.1 p.1.2.2 p.2.1 p.2.2 pattern)
    (calls := placeCalls) (combine := instantiateCombine) instantiate_node placeCalls_smaller placeCalls_computable
    instantiateCombine_computable).comp (pair (pair (pair fst (pair (fst.comp snd) (fst.comp (snd.comp snd))))
      (pair (fst.comp (snd.comp (snd.comp snd))) (fst.comp (snd.comp (snd.comp (snd.comp snd))))))
      (snd.comp (snd.comp (snd.comp (snd.comp snd)))))).of_eq fun _ => rfl

theorem offer_eq (f : Frame) (bs : Bindings) (i : ℕ) (arguments : List Pattern) :
    f.offer bs i arguments = allSome ((List.range arguments.length).map fun j =>
      f.instantiate (i + j) bs [] f.depth (arguments.getD j (.bvar 0))) :=
  indexed_eq (run := fun i arguments => f.offer bs i arguments)
    (g := fun i argument => f.instantiate i bs [] f.depth argument) (fun _ => by simp [Frame.offer])
    (fun i t ts => by simp only [Frame.offer]; exact bind_pure_cons _ _) i arguments

/-- **The offer of a relation query at a frame is computable on codes** in the frame, the bindings, the first port
and the arguments. -/
theorem offer_computable' :
    CodeComputable fun x : Frame × Bindings × ℕ × List Pattern => x.1.offer x.2.1 x.2.2.1 x.2.2.2 :=
  (allSome_computable.comp (list_map (image := fun (x : Frame × Bindings × ℕ × List Pattern) j =>
      x.1.instantiate (x.2.2.1 + j) x.2.1 [] x.1.depth (x.2.2.2.getD j (.bvar 0)))
    (list_range (list_length (snd.comp (snd.comp snd))))
    (instantiate_computable'.comp (pair (fst.comp fst) (pair (nat_add (fst.comp (snd.comp (snd.comp fst))) snd)
      (pair (fst.comp (snd.comp fst)) (pair (const []) (pair (frame_depth.comp (fst.comp fst))
        (list_getD (.bvar 0) (snd.comp (snd.comp (snd.comp fst))) snd))))))))).of_eq fun _ =>
    (offer_eq _ _ _ _).symm

/-! ## Readback of a returned tuple -/

/-- **Comparing a returned field with the bindings at a frame is a reading computable on codes** in the frame, the
bindings and the port. -/
theorem compareReading' : ReadingComputable' (γ := Frame × Bindings × ℕ) fun p => p.1.compareAt p.2.1 p.2.2 := by
  have held : CodeComputable fun y : ((Frame × Bindings × ℕ) × String × List ℕ × ℕ × Pattern) × Pattern =>
      ((y.1.1.1.sending y.1.1.2.1 y.1.1.2.2 y.1.2.1 y.1.2.2.1 y.1.2.2.2.1).act y.2).bind fun expected =>
        if Frame.agrees expected y.1.2.2.2.2 then some y.2 else none :=
    bindOf (fun (y : ((Frame × Bindings × ℕ) × String × List ℕ × ℕ × Pattern) × Pattern) expected =>
        if Frame.agrees expected y.1.2.2.2.2 then some y.2 else none)
      (act_computable'.comp (pair (sending_computable.comp (pair (fst.comp (fst.comp fst)) (pair
        (fst.comp (snd.comp (fst.comp fst))) (pair (snd.comp (snd.comp (fst.comp fst))) (pair (fst.comp (snd.comp fst))
          (pair (fst.comp (snd.comp (snd.comp fst))) (fst.comp (snd.comp (snd.comp (snd.comp fst)))))))))) snd))
      (CodeComputable.ite (agrees_computable.comp (pair snd (snd.comp (snd.comp (snd.comp (snd.comp (fst.comp fst)))))))
        (option_some (snd.comp fst)) option_none)
  refine (option_casesOn (onNone := fun x : (Frame × Bindings × ℕ) × String × List ℕ × ℕ × Pattern =>
      (x.1.1.backward x.1.2.2 x.2.1 x.2.2.1 x.2.2.2.1).act x.2.2.2.2)
    (onSome := fun (x : (Frame × Bindings × ℕ) × String × List ℕ × ℕ × Pattern) value =>
      ((x.1.1.sending x.1.2.1 x.1.2.2 x.2.1 x.2.2.1 x.2.2.2.1).act value).bind fun expected =>
      if Frame.agrees expected x.2.2.2.2 then some value else none)
    (lookup_computable.comp (pair (fst.comp (snd.comp fst)) (fst.comp snd)))
    (act_computable'.comp (pair (backward_computable.comp (pair (fst.comp fst) (pair (snd.comp (snd.comp fst))
      (pair (fst.comp snd) (pair (fst.comp (snd.comp snd)) (fst.comp (snd.comp (snd.comp snd)))))))) (snd.comp (snd.comp (snd.comp snd)))))
    held).of_eq fun x => ?_
  simp only [Frame.compareAt]
  cases x.1.2.1.lookup x.2.1 <;> rfl

/-- Reading back along the backward passages of a frame is a reading computable on codes in the frame and the
port. -/
theorem backReading' :
    ReadingComputable' (γ := Frame × ℕ) fun p name path depth => (p.1.backward p.2 name path depth).act :=
  act_computable'.comp (pair (backward_computable.comp (pair (fst.comp fst) (pair (snd.comp fst) (pair (fst.comp snd)
    (pair (fst.comp (snd.comp snd)) (fst.comp (snd.comp (snd.comp snd)))))))) (snd.comp (snd.comp (snd.comp snd))))

/-- What a received field reads: the frame, the bindings, the port, the written argument and the value. -/
abbrev ReceiveInput := Frame × Bindings × ℕ × Pattern × Pattern

/-- **Receiving a field is computable on codes in all its data.** -/
theorem receive_computable' :
    CodeComputable fun x : ReceiveInput => x.1.receive x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  have general : CodeComputable fun x : ReceiveInput =>
      matchPatternReading Frame.agrees (x.1.compareAt x.2.1 x.2.2.1) [] x.1.depth x.2.2.2.1 x.2.2.2.2 :=
    (matchReading_computable (γ := Frame × Bindings × ℕ) agrees_computable compareReading').comp
      (pair (pair fst (pair (fst.comp snd) (fst.comp (snd.comp snd)))) (pair (const []) (pair (frame_depth.comp fst)
        (pair (fst.comp (snd.comp (snd.comp snd))) (snd.comp (snd.comp (snd.comp snd)))))))
  have readBack : CodeComputable fun y : ReceiveInput × String =>
      y.1.1.readback y.1.2.2.1 y.1.1.depth (.fvar y.2) y.1.2.2.2.2 :=
    (matchReading_computable (γ := Frame × ℕ) patternBEq backReading').comp
      (pair (pair (fst.comp fst) (fst.comp (snd.comp (snd.comp fst)))) (pair (const []) (pair (frame_depth.comp (fst.comp fst))
        (pair (EngineCoded.fvar_computable.comp snd) (snd.comp (snd.comp (snd.comp (snd.comp fst))))))))
  have known : CodeComputable fun z : (ReceiveInput × String) × Pattern =>
      if ((z.1.1.1.sending z.1.1.2.1 z.1.1.2.2.1 z.1.2 [] z.1.1.1.depth).act z.2).any (Frame.agrees z.1.1.2.2.2.2) then
        [[]] else ([] : List Bindings) :=
    CodeComputable.ite (optionAny_computable (test := fun (z : (ReceiveInput × String) × Pattern) value =>
        Frame.agrees z.1.1.2.2.2.2 value)
      (act_computable'.comp (pair (sending_computable.comp (pair (fst.comp (fst.comp fst)) (pair
        (fst.comp (snd.comp (fst.comp fst))) (pair (fst.comp (snd.comp (snd.comp (fst.comp fst)))) (pair (snd.comp fst)
          (pair (const []) (frame_depth.comp (fst.comp (fst.comp fst))))))))) snd))
      (agrees_computable.comp (pair (snd.comp (snd.comp (snd.comp (snd.comp (fst.comp (fst.comp fst)))))) snd)))
      (const [[]]) (const [])
  have named : CodeComputable fun y : ReceiveInput × String =>
      Option.casesOn (motive := fun _ => List Bindings) (y.1.2.1.lookup y.2)
        (y.1.1.readback y.1.2.2.1 y.1.1.depth (.fvar y.2) y.1.2.2.2.2) fun held =>
          if ((y.1.1.sending y.1.2.1 y.1.2.2.1 y.2 [] y.1.1.depth).act held).any (Frame.agrees y.1.2.2.2.2) then [[]]
          else [] :=
    option_casesOn (lookup_computable.comp (pair (fst.comp (snd.comp fst)) snd)) readBack known
  refine (casesOn (pattern := fun x : ReceiveInput => x.2.2.2.1)
    (onBVar := fun x _ => matchPatternReading Frame.agrees (x.1.compareAt x.2.1 x.2.2.1) [] x.1.depth x.2.2.2.1 x.2.2.2.2)
    (onFVar := fun x name => Option.casesOn (motive := fun _ => List Bindings) (x.2.1.lookup name)
        (x.1.readback x.2.2.1 x.1.depth (.fvar name) x.2.2.2.2) fun held =>
          if ((x.1.sending x.2.1 x.2.2.1 name [] x.1.depth).act held).any (Frame.agrees x.2.2.2.2) then [[]] else [])
    (onApply := fun x _ _ => matchPatternReading Frame.agrees (x.1.compareAt x.2.1 x.2.2.1) [] x.1.depth x.2.2.2.1
      x.2.2.2.2)
    (onLambda := fun x _ _ => matchPatternReading Frame.agrees (x.1.compareAt x.2.1 x.2.2.1) [] x.1.depth x.2.2.2.1
      x.2.2.2.2)
    (onMultiLambda := fun x _ _ _ => matchPatternReading Frame.agrees (x.1.compareAt x.2.1 x.2.2.1) [] x.1.depth
      x.2.2.2.1 x.2.2.2.2)
    (onSubst := fun x _ _ => matchPatternReading Frame.agrees (x.1.compareAt x.2.1 x.2.2.1) [] x.1.depth x.2.2.2.1
      x.2.2.2.2)
    (onCollection := fun x _ _ _ => matchPatternReading Frame.agrees (x.1.compareAt x.2.1 x.2.2.1) [] x.1.depth
      x.2.2.2.1 x.2.2.2.2)
    (fst.comp (snd.comp (snd.comp snd))) (general.comp fst) named (general.comp fst) (general.comp fst)
    (general.comp fst) (general.comp fst) (general.comp fst)).of_eq fun x => ?_
  rcases x with ⟨f, bs, port, argument, value⟩
  cases argument with
  | fvar name =>
      simp only [Frame.receive]
      cases bs.lookup name <;> rfl
  | _ => rfl

/-! ## The fields of a returned tuple -/

/-- What reading the fields of a tuple reads: the frame, the bindings so far, the port, the written arguments and the
returned fields. -/
abbrev FieldsInput := Frame × Bindings × ℕ × List Pattern × List Pattern

/-- The fields read when no argument is left. -/
def fieldsBase (x : FieldsInput) : List Bindings :=
  if (x.2.2.2.1.isEmpty && x.2.2.2.2.isEmpty) = true then [[]] else []

/-- The bindings received at the first field. -/
def fieldsFirst (x : FieldsInput) : List Bindings :=
  x.1.receive x.2.1 x.2.2.1 (x.2.2.2.1.headD (.bvar 0)) (x.2.2.2.2.headD (.bvar 0))

/-- The reading of the remaining fields after each binding received at the first. -/
def fieldsCalls (_ : ℕ) (x : FieldsInput) : List FieldsInput :=
  if (x.2.2.2.1.isEmpty || x.2.2.2.2.isEmpty) = true then []
  else (fieldsFirst x).map fun first =>
    (x.1, (mergeBindings x.2.1 first).getD [], x.2.2.1 + 1, x.2.2.2.1.tail, x.2.2.2.2.tail)

/-- The fields read from the bindings received at the first field and the reading of the remaining ones. -/
def fieldsCombine (_ : ℕ) (x : FieldsInput) (results : List (List Bindings)) : List Bindings :=
  if (x.2.2.2.1.isEmpty || x.2.2.2.2.isEmpty) = true then fieldsBase x
  else (List.range (fieldsFirst x).length).flatMap fun index =>
    Option.casesOn (motive := fun _ => List Bindings) (mergeBindings x.2.1 ((fieldsFirst x).getD index [])) []
      fun _ => (results.getD index []).filterMap (mergeBindings ((fieldsFirst x).getD index []))

/-- Reading the fields of a tuple within a fuel. -/
def fieldsRun : ℕ → FieldsInput → List Bindings
  | 0, x => fieldsBase x
  | fuel + 1, x => fieldsCombine fuel x ((fieldsCalls fuel x).map (fieldsRun fuel))

theorem flatMap_range_getD {β δ : Type} (items : List β) (fallback : β) (g : β → List δ) :
    items.flatMap g = (List.range items.length).flatMap fun index => g (items.getD index fallback) := by
  rw [← List.flatMap_map (f := fun index => items.getD index fallback), EngineCoded.map_getD_range]

theorem readFields_eq (f : Frame) : ∀ (arguments : List Pattern) (seed : Bindings) (port : ℕ) (values : List Pattern),
    f.readFields seed port arguments values = fieldsRun arguments.length (f, seed, port, arguments, values)
  | [], seed, port, values => by
      cases values <;> simp [Frame.readFields, fieldsRun, fieldsBase]
  | argument :: arguments, seed, port, [] => by
      simp [Frame.readFields, fieldsRun, fieldsCombine, fieldsBase]
  | argument :: arguments, seed, port, value :: values => by
      rw [List.length_cons]
      simp only [fieldsRun, fieldsCombine, fieldsCalls, List.isEmpty_cons, Bool.or_self, Bool.false_eq_true,
        ↓reduceIte, List.tail_cons, List.map_map, Function.comp_def]
      rw [Frame.readFields, flatMap_range_getD _ [] _]
      simp only [fieldsFirst, List.headD_cons]
      apply List.flatMap_congr
      intro index inside
      have below : index < (f.receive seed port argument value).length := List.mem_range.mp inside
      rw [List.getD_eq_getElem?_getD (l := List.map _ _), List.getElem?_map,
        List.getElem?_eq_getElem below]
      simp only [Option.map_some, Option.getD_some]
      rw [getD_eq_getElem_of_lt _ _ below]
      cases merged : mergeBindings seed (f.receive seed port argument value)[index] with
      | none => rfl
      | some current =>
          simp only [Option.getD_some]
          rw [← readFields_eq f arguments current (port + 1) values]

theorem fieldsBase_computable : CodeComputable fieldsBase :=
  CodeComputable.ite (CodeComputable.and (isEmpty_computable'.comp (fst.comp (snd.comp (snd.comp snd))))
    (isEmpty_computable'.comp (snd.comp (snd.comp (snd.comp snd))))) (const [[]]) (const [])

theorem headD_eq_getD {β : Type} (members : List β) (fallback : β) : members.headD fallback = members.getD 0 fallback := by
  cases members <;> rfl

theorem fieldsFirst_computable : CodeComputable fieldsFirst :=
  (receive_computable'.comp (pair fst (pair (fst.comp snd) (pair (fst.comp (snd.comp snd)) (pair
    (list_getD (.bvar 0) (fst.comp (snd.comp (snd.comp snd))) (const 0))
    (list_getD (.bvar 0) (snd.comp (snd.comp (snd.comp snd))) (const 0))))))).of_eq fun x => by
    simp only [fieldsFirst, headD_eq_getD]

theorem fieldsCalls_computable : CodeComputable₂ fieldsCalls :=
  CodeComputable.ite (CodeComputable.or (isEmpty_computable'.comp (fst.comp (snd.comp (snd.comp (snd.comp snd)))))
      (isEmpty_computable'.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))))
    (const [])
    (list_map (image := fun (y : ℕ × FieldsInput) first =>
        (y.2.1, (mergeBindings y.2.2.1 first).getD [], y.2.2.2.1 + 1, y.2.2.2.2.1.tail, y.2.2.2.2.2.tail))
      (fieldsFirst_computable.comp snd)
      (pair (fst.comp (snd.comp fst)) (pair (option_getD (mergeBindings_computable.comp (pair
        (fst.comp (snd.comp (snd.comp fst))) snd)) (const [])) (pair (nat_add (fst.comp (snd.comp (snd.comp (snd.comp fst))))
          (const 1)) (pair (list_tail (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp fst))))))
            (list_tail (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp fst)))))))))))

theorem fieldsCombine_computable :
    CodeComputable fun x : ℕ × FieldsInput × List (List Bindings) => fieldsCombine x.1 x.2.1 x.2.2 := by
  have input : CodeComputable fun x : ℕ × FieldsInput × List (List Bindings) => x.2.1 := fst.comp snd
  have firsts := fieldsFirst_computable.comp input
  have each : CodeComputable₂ fun (x : ℕ × FieldsInput × List (List Bindings)) (index : ℕ) =>
      Option.casesOn (motive := fun _ => List Bindings) (mergeBindings x.2.1.2.1 ((fieldsFirst x.2.1).getD index [])) []
        fun _ => (x.2.2.getD index []).filterMap (mergeBindings ((fieldsFirst x.2.1).getD index [])) :=
    option_casesOn (mergeBindings_computable.comp (pair (fst.comp (snd.comp (input.comp fst)))
        (list_getD [] (firsts.comp fst) snd))) (const [])
      (list_filterMap (list_getD [] (snd.comp (snd.comp (fst.comp fst))) (snd.comp fst))
        (mergeBindings_computable.comp (pair (list_getD [] (firsts.comp (fst.comp (fst.comp fst)))
          (snd.comp (fst.comp fst))) snd)))
  exact CodeComputable.ite (CodeComputable.or (isEmpty_computable'.comp (fst.comp (snd.comp (snd.comp (snd.comp input)))))
      (isEmpty_computable'.comp (snd.comp (snd.comp (snd.comp (snd.comp input))))))
    (fieldsBase_computable.comp input)
    (list_flatMap (list_range (list_length firsts)) each)

/-- **Reading the fields of a returned tuple is computable on codes in all its data.** -/
theorem readFields_computable' :
    CodeComputable fun x : FieldsInput => x.1.readFields x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 :=
  ((fuel (run := fieldsRun) (base := fieldsBase) (calls := fieldsCalls) (combine := fieldsCombine) (fun _ => rfl)
    (fun _ _ => rfl) fieldsBase_computable fieldsCalls_computable fieldsCombine_computable).comp
    (pair (list_length (fst.comp (snd.comp (snd.comp snd)))) CodeComputable.id)).of_eq fun x =>
    (readFields_eq x.1 x.2.2.2.1 x.2.1 x.2.2.1 x.2.2.2.2).symm

#print axioms expression_computable'
#print axioms finish_computable'
#print axioms instantiate_computable'
#print axioms readFields_computable'

end Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform
