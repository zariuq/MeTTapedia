module

public import Mettapedia.Languages.MeTTa.HE.RawBindingReconciliationRenaming

/-!
# Renaming the actual raw matcher and merge

Transport is proved for the evaluator's four request shapes at their
actual recursive depth. The limited premises concern the primitive
source comparisons and the selected order of merge visits.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.RawBindingReconciliation

open Spec.Eval.Entry (Value)
open RawBindingScopeExit (Frame Class names renameFrame names_renamed renameFrame_append
  renameFrame_cons renameFrame_nil contains_renamed)
open Mettapedia.Machines.ReadOnlyQuery

variable {p : Equiv.Perm String} {readFirst readSecond : Request → Reply}

private theorem renamed_payload (group : Class) :
    (group.rename p).payload = group.payload.map (Value.rename p) := rfl

private theorem renamed_members (group : Class) : (group.rename p).members = group.members.map p := rfl

private theorem renamed_representative (group : Class) :
    (group.rename p).representative = p group.representative := rfl

private theorem pure_one (frame : Frame) :
    Transports p readFirst readSecond (renameReply p) (.pure (some [frame]))
      (.pure (some [renameFrame p frame])) := Projects.pure _ _

theorem editBody_transports {source target : Profile} (ports : ProfileRenaming p source target)
    (reads : ReadRenaming p readFirst readSecond) (frame : Frame) (request : Edit) :
    Transports p readFirst readSecond (renameReply p) (editBody source frame request)
      (editBody target (renameFrame p frame) (request.rename p)) := by
  cases request with
  | binding name value =>
    simp only [Edit.rename,editBody,classOf_renamed]
    cases found : classOf frame name with
    | none =>
      simpa only [Option.map_none,renameFrame_append,renameFrame_cons,renameFrame_nil,newlyAssigned_renamed] using
        (pure_one (p := p) (readFirst := readFirst) (readSecond := readSecond) (frame ++ [newlyAssigned name value]))
    | some group =>
      simp only [Option.map_some,renamed_payload]
      cases saved : group.payload with
      | none =>
        simpa only [Option.map_none,putValue_renamed] using
          (pure_one (p := p) (readFirst := readFirst) (readSecond := readSecond) (putValue frame name value))
      | some old =>
        simp only [Option.map_some,ports.equality]
        cases comparison : source.sameAtom old value with
        | none => exact Projects.pure _ none
        | some equal =>
          cases equal with
          | true => exact pure_one frame
          | false => exact reconcile_transports reads frame old value
  | equality first second =>
    simp only [Edit.rename,editBody,classOf_renamed]
    cases left : classOf frame first with
    | none =>
      cases right : classOf frame second with
      | none =>
        simpa only [Option.map_none,renameFrame_append,renameFrame_cons,renameFrame_nil,newlyEqual_renamed] using
          (pure_one (p := p) (readFirst := readFirst) (readSecond := readSecond) (frame ++ [newlyEqual first second]))
      | some group =>
        simpa only [Option.map_none,Option.map_some,attach_renamed] using
          (pure_one (p := p) (readFirst := readFirst) (readSecond := readSecond) (attach frame second first))
    | some group =>
      cases right : classOf frame second with
      | none =>
        simpa only [Option.map_none,Option.map_some,attach_renamed] using
          (pure_one (p := p) (readFirst := readFirst) (readSecond := readSecond) (attach frame first second))
      | some other =>
        simp only [Option.map_some,renamed_members,contains_renamed]
        by_cases already : group.members.contains second = true
        · simpa only [ite_eq_left already] using
            (pure_one (p := p) (readFirst := readFirst) (readSecond := readSecond) frame)
        · simp only [ite_eq_right already,renamed_payload]
          cases leftValue : group.payload with
          | none =>
            cases rightValue : other.payload with
            | none =>
              simpa only [Option.map_none,renamed_representative,join_renamed] using
                (pure_one (p := p) (readFirst := readFirst) (readSecond := readSecond)
                  (join frame first other.representative other))
            | some value =>
              simpa only [Option.map_none,Option.map_some,renamed_representative,join_renamed] using
                (pure_one (p := p) (readFirst := readFirst) (readSecond := readSecond)
                  (join frame second group.representative group))
          | some a =>
            cases rightValue : other.payload with
            | none =>
              simpa only [Option.map_none,Option.map_some,renamed_representative,join_renamed] using
                (pure_one (p := p) (readFirst := readFirst) (readSecond := readSecond)
                  (join frame first other.representative other))
            | some b =>
              simp only [Option.map_some,ports.equality]
              cases comparison : source.sameAtom a b with
              | none => exact Projects.pure _ none
              | some equal =>
                cases equal with
                | false => exact reconcile_transports reads frame a b
                | true =>
                  simpa only [renamed_representative,join_renamed] using
                    (pure_one (p := p) (readFirst := readFirst) (readSecond := readSecond)
                      (join frame first other.representative other))

private theorem atoms_transports {source target : Profile} (ports : ProfileRenaming p source target)
    (reads : ReadRenaming p readFirst readSecond) (left right : Value) :
    Transports p readFirst readSecond (renameReply p) (body source (.atoms left right))
      (body target ((Request.atoms left right).rename p)) := by
  have fallback (first second : Value) :
      Transports p readFirst readSecond (renameReply p) (.pure (groundedBody source first second))
        (.pure (groundedBody target (first.rename p) (second.rename p))) := by
    rw [groundedBody_renamed p ports]
    exact Projects.pure _ _
  have assigned (name : String) (value : Value) :
      Transports p readFirst readSecond (renameReply p) (.pure (some [[newlyAssigned name value]]))
        (.pure (some [[newlyAssigned (p name) (value.rename p)]])) := by
    rw [newlyAssigned_renamed]
    exact Projects.pure _ _
  cases left <;> cases right <;>
    simp only [Request.rename,body,Value.rename_symbol,Value.rename_grounded,Value.rename_var,Value.rename_expression,
      AnnotatedRawMatching.structuralBody]
  all_goals try solve | exact Projects.pure _ _
  case symbol.symbol first second =>
    cases first == second <;> exact Projects.pure _ _
  case var.var first second =>
    rw [newlyEqual_renamed]
    exact Projects.pure _ _
  case symbol.var written name =>
    simpa only [Value.rename_symbol] using assigned name (.symbol written)
  case var.symbol name written =>
    simpa only [Value.rename_symbol] using assigned name (.symbol written)
  case var.grounded name token =>
    simpa only [Value.rename_grounded] using assigned name (.grounded token)
  case grounded.var token name =>
    simpa only [Value.rename_grounded] using assigned name (.grounded token)
  case var.expression name status terms =>
    simpa only [Value.rename_expression] using assigned name (.expression status terms)
  case expression.var status terms name =>
    simpa only [Value.rename_expression] using assigned name (.expression status terms)
  case expression.expression firstStatus first secondStatus second =>
    simp only [List.length_map]
    by_cases arity : (first.length == second.length) = true
    · simp only [ite_eq_left arity]
      exact ask_transports reads (.lists first second [[]])
    · simp only [ite_eq_right arity]
      exact Projects.pure _ _
  case symbol.grounded written token =>
    simpa only [Value.rename_symbol,Value.rename_grounded] using fallback (.symbol written) (.grounded token)
  case expression.grounded status terms token =>
    simpa only [Value.rename_expression,Value.rename_grounded] using fallback (.expression status terms) (.grounded token)
  case grounded.symbol token written =>
    simpa only [Value.rename_symbol,Value.rename_grounded] using fallback (.grounded token) (.symbol written)
  case grounded.expression token status terms =>
    simpa only [Value.rename_expression,Value.rename_grounded] using fallback (.grounded token) (.expression status terms)
  case grounded.grounded first second =>
    simpa only [Value.rename_grounded] using fallback (.grounded first) (.grounded second)

private theorem lists_transports (reads : ReadRenaming p readFirst readSecond)
    (source target : Profile) (left right : List Value) (seeds : List Frame) :
    Transports p readFirst readSecond (renameReply p) (body source (.lists left right seeds))
      (body target ((Request.lists left right seeds).rename p)) := by
  cases left <;> cases right <;> simp only [Request.rename,body,List.map_nil,List.map_cons]
  all_goals try solve | exact Projects.pure _ _
  rename_i first later second tail
  apply continue_transports (ask_transports reads (.atoms first second))
  intro sub
  have agenda : Transports p readFirst readSecond (renameReply p)
      (traverseWord sub fun offer => traverseWord seeds fun seed => ask (.merge seed offer))
      (traverseWord (renameWord p sub) fun offer =>
        traverseWord (renameWord p seeds) fun seed => ask (.merge seed offer)) := by
    apply traverse_transports sub (renameFrame p) (renameFrame p)
    intro offer
    apply traverse_transports seeds (renameFrame p) (renameFrame p)
    intro seed
    exact ask_transports reads (.merge seed offer)
  exact continue_transports agenda (fun reached => ask_transports reads (.lists later tail reached))

theorem body_transports {source target : Profile} (ports : ProfileRenaming p source target)
    (reads : ReadRenaming p readFirst readSecond) (request : Request) :
    Transports p readFirst readSecond (renameReply p) (body source request) (body target (request.rename p)) := by
  cases request with
  | atoms left right => exact atoms_transports ports reads left right
  | lists left right seeds => exact lists_transports reads source target left right seeds
  | edit frame changed => exact editBody_transports ports reads frame changed
  | merge left right =>
    simp only [Request.rename,body,names_renamed,List.isEmpty_map]
    split
    · exact pure_one right
    · split
      · exact pure_one left
      · rw [mergeEdits_renamed p ports]
        apply fold_transports _ (Edit.rename p) (renameWord p) [left]
        intro frames changed
        apply traverse_transports frames (renameFrame p) (renameFrame p)
        intro frame
        exact ask_transports reads (.edit frame changed)

theorem evaluate_renamed {source target : Profile} (ports : ProfileRenaming p source target) (depth : Nat) :
    ReadRenaming p (evaluate source depth) (evaluate target depth) := by
  induction depth with
  | zero => intro request; rfl
  | succ depth inductionLaw =>
    intro request
    exact (body_transports ports inductionLaw request).result.symm

theorem covered_renamed {source target : Profile} (ports : ProfileRenaming p source target)
    (depth : Nat) (request : Request) :
    covered target depth (request.rename p) = covered source depth request := by
  induction depth generalizing request with
  | zero => rfl
  | succ depth ih =>
    simp only [covered,depthCovered]
    rw [← (body_transports ports (evaluate_renamed ports depth) request).trace,List.all_map]
    exact List.all_congr rfl (fun event => ih event.1)

theorem queryCovered_renamed {source target : Profile} (ports : ProfileRenaming p source target)
    (depth : Nat) {A B : Type} {transport : A → B} {left : Query A} {right : Query B}
    (corresponds : Transports p (evaluate source depth) (evaluate target depth) transport left right) :
    queryCovered target depth right = queryCovered source depth left := by
  rw [queryCovered,queryCovered,← corresponds.trace,List.all_map]
  exact List.all_congr rfl (fun event => covered_renamed ports depth event.1)

theorem guarded_run_renamed {source target : Profile} (ports : ProfileRenaming p source target)
    (depth : Nat) {A B : Type} {transport : A → B} {left : Query (Option A)} {right : Query (Option B)}
    (corresponds : Transports p (evaluate source depth) (evaluate target depth) (Option.map transport) left right) :
    (if queryCovered target depth right then (run (evaluate target depth) right).answer else none) =
      (if queryCovered source depth left then (run (evaluate source depth) left).answer else none).map transport := by
  rw [queryCovered_renamed ports depth corresponds]
  split
  · exact corresponds.result.symm
  · rfl

theorem checked_merge_word_renamed {source target : Profile} (ports : ProfileRenaming p source target)
    (depth : Nat) (frame : Frame) (left right : Value) :
    Transports p (evaluate source depth) (evaluate target depth) (renameReply p)
      (matchAndMerge frame left right nonLooping)
      (matchAndMerge (renameFrame p frame) (left.rename p) (right.rename p) nonLooping) :=
  matchAndMerge_transports (evaluate_renamed ports depth) frame left right _ _ (nonLooping_renamed p)

#print axioms editBody_transports
#print axioms body_transports
#print axioms evaluate_renamed
#print axioms covered_renamed
#print axioms guarded_run_renamed
#print axioms checked_merge_word_renamed

end Mettapedia.Languages.MeTTa.HE.RawBindingReconciliation
