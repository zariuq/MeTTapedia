module

public import Mettapedia.GSLT.Compilation.EvaluationRegisterHygiene
public import Mettapedia.GSLT.Compilation.EvaluationSourceInventory

/-! # No emitted constructor captures a generated rule register

Every actual emitted constructor is either an original grammar row or a
constructor in the chosen control namespace. This covers the full set of
labels tested by rule validation and its nullary subset read by the parser.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering
open Mettapedia.OSLF.MeTTaIL.Syntax
open Control.AuthoredEvaluation (Spec)
open SourceInventory (constructors slots frames constructor_exact)

theorem emitted_constructor_origin {l : LanguageDef.Source} {s : Spec} {keep : Bool} {c : Code}
    (made : emitFor l s keep = .ok c) {g : GrammarRule} (present : g ∈ constructors c) :
    g ∈ l.terms ∨ ∃ suffix, g.label = (layout l).stem ++ suffix := by
  unfold emitFor at made
  cases ps : l.terms.mapM (constructorCode (layout l) s) with
  | error bad => simp [ps,bind,Except.bind] at made
  | ok parts =>
    cases rs : l.rewrites.zipIdx.mapM (fun (r,i) => liftRule (layout l) l r i) with
    | error bad => simp [ps,rs,bind,Except.bind] at made
    | ok roots =>
      simp only [ps,rs,bind,Except.bind,pure,Except.pure,Except.ok.injEq] at made
      subst c
      simp only [constructors,LanguageDef.ModuleSource.StaticInterface.Blocks.blockList,List.flatMap_cons,List.flatMap_nil,
        List.nil_append,List.append_nil,List.mem_append] at present
      rcases present with (old | standard) | frame
      · exact Or.inl old
      · obtain ⟨ty,_,one⟩ := List.mem_flatMap.mp standard
        change g ∈ [_,_,_,_,_] at one
        simp only [List.mem_cons,List.not_mem_nil,or_false] at one
        rcases one with rfl | rfl | rfl | rfl | rfl <;> right
        · exact ⟨"Eval_" ++ ty,by simp [constructorRow,Layout.eval,String.append_assoc]⟩
        · exact ⟨"Apply_" ++ ty,by simp [constructorRow,Layout.ret,String.append_assoc]⟩
        · exact ⟨"Reduce_" ++ ty,by simp [constructorRow,Layout.reduce,String.append_assoc]⟩
        · exact ⟨"Done_" ++ ty,by simp [constructorRow,Layout.done_,String.append_assoc]⟩
        · exact ⟨"Halt_" ++ ty,by simp [constructorRow,Layout.halt,String.append_assoc]⟩
      · obtain ⟨part,member,one⟩ := List.mem_flatMap.mp frame
        obtain ⟨original,_,compiled⟩ := Mettapedia.Data.List.mapM_success_origin _ _ _ ps part member
        rw [constructor_exact compiled] at one
        obtain ⟨⟨p,j⟩,_,rfl⟩ := List.mem_map.mp one
        exact Or.inr ⟨"Frame_" ++ original.label ++ "_" ++ toString j,by
          simp [frameCtor,constructorRow,Layout.frame,String.append_assoc]⟩

private theorem absent {l : LanguageDef.Source} {s : Spec} {keep : Bool} {c : Code}
    (made : emitFor l s keep = .ok c) {name : String} (guest : name ∉ l.terms.map GrammarRule.label)
    (control : ∀ suffix, name ≠ (layout l).stem ++ suffix) : name ∉ (constructors c).map GrammarRule.label := by
  rintro member
  obtain ⟨g,found,rfl⟩ := List.mem_map.mp member
  rcases emitted_constructor_origin made found with old | ⟨suffix,eq⟩
  · exact guest (List.mem_map_of_mem old)
  · exact control suffix eq

theorem emitted_operand_fresh {l : LanguageDef.Source} {s : Spec} {keep : Bool} {c : Code} (made : emitFor l s keep = .ok c)
    {g : GrammarRule} (source : g ∈ l.terms) (i : Fin g.params.length) :
    register (layout l).forbidden g.params.length (argName i) ∉ (constructors c).map GrammarRule.label := by
  apply absent made (operand_avoids_labels source i)
  intro suffix
  apply chosen_avoids_control l _ suffix (c := 'o') _ (by decide)
  simp [argName,String.toList_append]

theorem emitted_continuation_fresh {l : LanguageDef.Source} {s : Spec} {keep : Bool} {c : Code} (made : emitFor l s keep = .ok c)
    (arity : Nat) : register (layout l).forbidden arity "continuation" ∉ (constructors c).map GrammarRule.label :=
  absent made (continuation_avoids_labels l arity) (fun suffix => chosen_avoids_control l _ suffix (c := 'c') rfl (by decide))

theorem emitted_halt_fresh {l : LanguageDef.Source} {s : Spec} {keep : Bool} {c : Code} (made : emitFor l s keep = .ok c) :
    (layout l).haltVariable ∉ (constructors c).map GrammarRule.label :=
  absent made (halt_avoids_labels l) (fun suffix => chosen_avoids_control l _ suffix (c := 'v') rfl (by decide))

theorem emitted_wrapper_fresh {l : LanguageDef.Source} {s : Spec} {keep : Bool} {c : Code} (made : emitFor l s keep = .ok c)
    {r : RewriteRule} (source : r ∈ l.rewrites) :
    (layout l).wrapperName r ∉ (constructors c).map GrammarRule.label := by
  apply absent made (wrapper_avoids_labels source)
  intro suffix
  apply chosen_avoids_control l _ suffix (c := 'c') _ (by decide)
  unfold continuationName
  split <;> simp [String.toList_append]

/-- An original rule identifier already disjoint from the guest constructors
remains disjoint after adding all controls and suspended frames. -/
theorem emitted_preserves_guest_identifier {l : LanguageDef.Source} {s : Spec} {keep : Bool} {c : Code} (made : emitFor l s keep = .ok c)
    {r : RewriteRule} (source : r ∈ l.rewrites) {x : String} (identifier : x ∈ schemaIdentifiers r)
    (original : x ∉ l.terms.map GrammarRule.label) : x ∉ (constructors c).map GrammarRule.label :=
  absent made original (guest_identifier_avoids_control source identifier)

private theorem clean_list (labels : List String) (ps : List Pattern)
    (all : ∀ p ∈ ps, p.nullaryClean labels [] = true) : Pattern.nullaryCleanList labels [] ps = true := by
  induction ps with
  | nil => rfl
  | cons p ps ih => exact Bool.and_eq_true_iff.mpr ⟨all _ List.mem_cons_self,ih (fun q mem => all q (List.mem_cons_of_mem _ mem))⟩

/-- Ordinary module resolution leaves an operand layout alone, for any
visible subset of the actual constructor labels. This applies to both sides
of entry, focus and resume schemas and to any legal argument position. -/
theorem emitted_schema_resolves {l : LanguageDef.Source} {s : Spec} {keep : Bool} {c : Code} (em : emitFor l s keep = .ok c)
    {g : GrammarRule} (source : g ∈ l.terms) (view : Administration.OperandView g.params.length (layout l).forbidden)
    (visible : List String) (known : visible ⊆ (constructors c).map GrammarRule.label) :
    view.schema.resolveNullary visible [] = view.schema := by
  apply Pattern.resolveNullary_eq_self_of_clean
  let n := layout l
  let args := @Administration.operands g.params.length n.forbidden
  let k := Administration.kont n.forbidden g.params.length
  have good (i : Fin g.params.length) : (args i).nullaryClean visible [] = true := by
    have absent : register n.forbidden g.params.length (argName i) ∉ visible := fun h => emitted_operand_fresh em source i (known h)
    simp [args,Administration.operands,Pattern.nullaryClean,absent]
  have cont : k.nullaryClean visible [] = true := by
    have absent : register n.forbidden g.params.length "continuation" ∉ visible := fun h =>
      emitted_continuation_fresh em g.params.length (known h)
    simp [k,Administration.kont,Pattern.nullaryClean,absent]
  have all (p) (inside : p ∈ List.ofFn args) : p.nullaryClean visible [] = true := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp inside
    exact good i
  cases view with
  | whole ctrl head =>
    change Pattern.nullaryCleanList visible [] [.apply head (List.ofFn args),k] = true
    simp [Pattern.nullaryCleanList,Pattern.nullaryClean,clean_list _ _ all,cont]
  | focused ctrl frame pos =>
    have fields : Pattern.nullaryCleanList visible [] ((List.ofFn args).eraseIdx pos ++ [k]) = true := by
      apply clean_list
      intro p inside
      rcases List.mem_append.mp inside with first | last
      · exact all p (List.mem_of_mem_eraseIdx first)
      · exact (List.mem_singleton.mp last) ▸ cont
    change Pattern.nullaryCleanList visible [] [args pos,.apply frame ((List.ofFn args).eraseIdx pos ++ [k])] = true
    simp [Pattern.nullaryCleanList,Pattern.nullaryClean,good,fields]

/-- At the contraction wrapper the module reader resolves exactly the old
guest syntax. The continuation and its declared occurrence addresses survive
even when the guest has recursive premises or an explicit binding declaration. -/
theorem emitted_wrapper_resolves {l : LanguageDef.Source} {s : Spec} {keep : Bool} {c : Code} (em : emitFor l s keep = .ok c)
    {r : RewriteRule} (source : r ∈ l.rewrites) (i : Nat) (sort : String) (visible : List String)
    (known : visible ⊆ (constructors c).map GrammarRule.label) :
    let n := layout l
    let k := n.wrapperName r
    (contractionRule n r i sort k).resolveNullary visible = contractionRule n (r.resolveNullary visible) i sort k := by
  have absent : (layout l).wrapperName r ∉ visible := fun h => emitted_wrapper_fresh em source (known h)
  simp [contractionRule,wrapRule,RewriteRule.resolveNullary,Pattern.resolveNullary,Pattern.resolveNullaryList,absent, Pattern.resolveNullary_append_of_fresh,
    Premise.resolveNullary_append_of_fresh]

theorem emitted_halt_resolves {l : LanguageDef.Source} {s : Spec} {keep : Bool} {c : Code} (em : emitFor l s keep = .ok c)
    (sort : String) (visible : List String) (known : visible ⊆ (constructors c).map GrammarRule.label) :
    (haltRule (layout l) sort).resolveNullary visible = haltRule (layout l) sort := by
  have absent : (layout l).haltVariable ∉ visible := fun h => emitted_halt_fresh em (known h)
  simp [haltRule,value,controlRule,RewriteRule.resolveNullary,Pattern.resolveNullary,Pattern.resolveNullaryList,absent]

#print axioms emitted_schema_resolves
#print axioms emitted_wrapper_resolves
#print axioms emitted_halt_resolves
#print axioms emitted_operand_fresh
#print axioms emitted_continuation_fresh
#print axioms emitted_halt_fresh
#print axioms emitted_wrapper_fresh
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering
