module

public import Mettapedia.GSLT.Compilation.EvaluationSourceEntries

/-! # Continuation keys of arbitrary emitted evaluator programs

The order and multiplicity of the keyed continuation rows are calculated
entirely from the original declarations. A second strict operand of another
sort is recorded at that operand's own continuation sort. The module reader
can be considered separately from this result about the real emitter.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
open Mettapedia.OSLF.MeTTaIL.Syntax
open Control.AuthoredEvaluation (Spec)
open Administration (rawRows)

/-- A statically identifiable continuation constructor in the second
operand. Initialization and contraction carry a continuation metavariable. -/
def returnKey (r : RewriteRule) : Option (String × String) :=
  match r.left with
  | .apply op [_,.apply frame _] => some (op,frame)
  | _ => none

def resumeKeys (n : Layout) (s : Spec) (g : GrammarRule) (ps : List OperandSlot) : List (String × String) :=
  if g.label ∈ s.values then [] else ps.zipIdx.map (fun (p,i) => (n.ret p.sort,n.frame g.label i))

theorem constructor_keys (n : Layout) (s : Spec) (g : GrammarRule) (ps : List OperandSlot) :
    (controlRules n s g ps).filterMap returnKey = resumeKeys n s g ps := by
  by_cases val : g.label ∈ s.values
  · simp [controlRules,val,resumeKeys,returnKey,controlRule]
  · cases ps with
    | nil => simp [controlRules,val,resumeKeys,returnKey,controlRule]
    | cons h t =>
      simp only [controlRules,val,↓reduceIte,List.head?_cons,Id.run_pure,List.filterMap_cons,returnKey,
        controlRule,List.filterMap_map,resumeKeys,packFrame]
      let f := fun x : OperandSlot × Nat => (n.ret x.1.sort,n.frame g.label x.2)
      change (h :: t).zipIdx.filterMap (fun x => some (f x)) = (h :: t).zipIdx.map f
      rw [List.filterMap_eq_map']

def returnKeys (l : LanguageDef.Source) (s : Spec) : List (String × String) :=
  let n := layout l
  l.terms.flatMap (fun g => resumeKeys n s g (slots s g)) ++ l.typeNames.map (fun ty => (n.ret ty,n.halt ty))

/-- The proof counts rows with the same key separately. No assumptions on
guest label encodings or external checks on the target table are used. -/
theorem emitted_return_keys {l : LanguageDef.Source} {s : Spec} {c : Code} (emitted : emitFor l s false = .ok c) :
    (rawRows c).filterMap returnKey = returnKeys l s := by
  rw [emitted_rows emitted]
  let n := layout l
  have wrappers_drop : (l.rewrites.zipIdx.flatMap (wrappers n l)).filterMap returnKey = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro key mem
    obtain ⟨r,ins,record⟩ := List.mem_filterMap.mp mem
    obtain ⟨⟨row,i⟩,_,one⟩ := List.mem_flatMap.mp ins
    obtain ⟨ty,_,rfl⟩ := List.mem_map.mp one
    exact nomatch record
  change ([] ++ (_ ++ _ ++ _)).filterMap returnKey = _
  rw [List.nil_append,List.filterMap_append,List.filterMap_append,wrappers_drop,List.append_nil,List.filterMap_flatMap]
  simp [returnKeys,constructor_keys,List.filterMap_map,Function.comp_def,haltRule,controlRule,returnKey]

protected theorem reduce_ne_ret (n : Layout) (a b : String) : n.reduce a ≠ n.ret b := by
  intro eq
  have rest : "Reduce_" ++ a = "Apply_" ++ b := (String.append_right_inj n.stem).mp (by
    simpa only [Layout.reduce,Layout.ret,String.append_assoc] using eq)
  have different := congrArg (fun s : String => s.toList.head?) rest
  simp at different
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory (reduce_ne_ret)

private theorem select_key (l : LanguageDef.Source) (s : Spec) (r : RewriteRule) (member : r ∈ rows l s false)
    (ty label : String) :
    (Administration.ControlShape.second ((layout l).ret ty) label).admits r.left =
      (returnKey r == some ((layout l).ret ty,label)) := by
  let n := layout l
  simp only [rows,Bool.false_eq_true,↓reduceIte,List.nil_append,List.mem_append] at member
  rcases member with (admin | halt) | wrap
  · obtain ⟨g,_,ins⟩ := List.mem_flatMap.mp admin
    let rs := controlRules n s g (slots s g)
    have partition : rs = rs.take 1 ++ rs.tail := by cases rs <;> rfl
    change r ∈ rs at ins
    rw [partition,List.mem_append] at ins
    rcases ins with first | other
    · obtain ⟨entry,atEntry,args,k,lhs,_⟩ := source_entry (n := n) s g (slots s g)
      change rs.take 1 = [entry] at atEntry
      rw [atEntry,List.mem_singleton] at first
      subst r
      change (Administration.ControlShape.second (n.ret ty) label).admits entry.left = _
      rw [lhs]
      have different := Ne.symm (ret_ne_eval n ty g.category)
      apply Bool.eq_iff_iff.mpr
      cases k <;> simp [returnKey,lhs,Administration.ControlShape.admits,different]
      exact fun h => (different h).elim
    · obtain ⟨inner,x,j,ks,lhs⟩ := source_resumes s g (slots s g) other
      change (Administration.ControlShape.second (n.ret ty) label).admits r.left = (returnKey r == some (n.ret ty,label))
      rw [show returnKey r = some (n.ret inner,n.frame g.label j) by simp [returnKey,lhs],lhs]
      apply Bool.eq_iff_iff.mpr
      simp [Administration.ControlShape.admits,Administration.possibleHead]
  · obtain ⟨t,_,rfl⟩ := List.mem_map.mp halt
    apply Bool.eq_iff_iff.mpr
    simp [returnKey,haltRule,controlRule,Administration.ControlShape.admits,Administration.possibleHead]
  · obtain ⟨⟨row,i⟩,_,one⟩ := List.mem_flatMap.mp wrap
    obtain ⟨other,_,rfl⟩ := List.mem_map.mp one
    simp [returnKey,contractionRule,wrapRule,Administration.ControlShape.admits,reduce_ne_ret]

/-- Every matching continuation candidate is counted by the source key
catalogue, including halt rows and repeated occurrences. -/
theorem return_candidate_count {l : LanguageDef.Source} {s : Spec} {c : Code} (emitted : emitFor l s false = .ok c)
    (ty label : String) :
    ((rawRows c).filter (fun r => (Administration.ControlShape.second ((layout l).ret ty) label).admits r.left)).length =
      (returnKeys l s).count ((layout l).ret ty,label) := by
  rw [←emitted_return_keys emitted,List.count_filterMap,←List.countP_eq_length_filter]
  apply List.countP_congr
  intro r hr
  rw [emitted_rows emitted] at hr
  rw [select_key l s r hr ty label]

theorem frame_ne_halt (n : Layout) (g : String) (i : Nat) (sort : String) : n.frame g i ≠ n.halt sort := by
  intro eq
  have rest : "Frame_" ++ (g ++ ("_" ++ toString i)) = "Halt_" ++ sort := (String.append_right_inj n.stem).mp (by
    simpa only [Layout.frame,Layout.halt,String.append_assoc] using eq)
  have different := congrArg (fun s : String => s.toList.head?) rest
  simp at different

private theorem root_count (l : LanguageDef.Source) (s : Spec) (ty : String) (valid : l.validate = [])
    (member : ty ∈ l.typeNames) : (returnKeys l s).count ((layout l).ret ty,(layout l).halt ty) = 1 := by
  let n := layout l
  let key := (n.ret ty,n.halt ty)
  have separate : key ∉ l.terms.flatMap (fun g => resumeKeys n s g (slots s g)) := by
    rintro hit
    obtain ⟨g,_,ins⟩ := List.mem_flatMap.mp hit
    unfold resumeKeys at ins
    split at ins
    · cases ins
    · obtain ⟨⟨p,j⟩,_,eq⟩ := List.mem_map.mp ins
      exact frame_ne_halt n g.label j ty (congrArg Prod.snd eq)
  have unique : (l.typeNames.map (fun t => (n.ret t,n.halt t))).Nodup := by
    apply (LanguageDef.Source.typeNames_nodup_of_validate_eq_nil l valid).map
    intro x y eq
    simpa only [Layout.ret,String.append_right_inj] using congrArg Prod.fst eq
  have included : key ∈ l.typeNames.map (fun t => (n.ret t,n.halt t)) := List.mem_map_of_mem member
  change ((l.terms.flatMap (fun g => resumeKeys n s g (slots s g))) ++ l.typeNames.map (fun t => (n.ret t,n.halt t))).count key = 1
  rw [List.count_append,List.count_eq_zero.mpr separate,Nat.zero_add,List.count_eq_one_of_mem unique included]

/-- At each declared root sort, precisely the emitted root return row
is selected by the raw evaluator's halt test. This depends on source name
and sort uniqueness, with no check of the target directory. -/
theorem halt_checked {l : LanguageDef.Source} {s : Spec} {c : Code} (emitted : emitFor l s false = .ok c)
    {sort : String} (valid : l.validate = []) (decl : sort ∈ l.typeNames) :
    RootExecution.haltChecked (layout l) {l with «rewrites» := rawRows c} sort = true := by
  let n := layout l
  let q := Administration.ControlShape.second (n.ret sort) (n.halt sort)
  let filtered := (rawRows c).filter (fun r => q.admits r.left)
  have size : filtered.length = 1 := (return_candidate_count emitted sort (n.halt sort)).trans (root_count l s sort valid decl)
  have inside : haltRule n sort ∈ filtered := by
    apply List.mem_filter.mpr
    refine ⟨?_,by simp [q,haltRule,controlRule,Administration.ControlShape.admits,Administration.possibleHead]⟩
    rw [emitted_rows emitted]
    simp only [rows,Bool.false_eq_true,↓reduceIte,List.nil_append,List.mem_append]
    exact Or.inl (Or.inr (List.mem_map_of_mem decl))
  have one : filtered = [haltRule n sort] := by
    cases h : filtered with
    | nil => rw [h] at inside; cases inside
    | cons hd tail =>
      rw [h] at size inside
      cases tail with
      | nil => simpa only [List.mem_singleton] using congrArg (fun r => [r]) (List.mem_singleton.mp inside).symm
      | cons a rest => simp at size
  have sel : q.select? {l with «rewrites» := rawRows c} = some (haltRule n sort) := by
    change (match filtered with | [row] => if row.premises.isEmpty then some row else none | _ => none) = _
    rw [one]; rfl
  change (q.select? _).any _ = true
  rw [sel]; exact beq_self_eq_true _

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
