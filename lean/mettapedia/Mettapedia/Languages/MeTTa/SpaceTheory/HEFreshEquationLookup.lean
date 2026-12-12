module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEEquationWordAlignment
public import Mettapedia.Languages.MeTTa.HE.MatchingCoordinates
public import Mettapedia.Languages.MeTTa.HE.CheckedEquationFrontier

/-! # The finite HE equation lookup under independently chosen fresh names
The raw user space is unchanged. Transport the actual bounded matcher and
coverage check, not just a successful declarative derivation. The selected
principal record matters; the unused presentation returned alongside it
by the matcher is not part of an equation work item. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEFreshEquationLookup
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.HE
open Spec.Eval.Steps (EquationWork)
open Spec.Type.RuntimeRefinement (renameTypeVars)
open Spec.Type.Presentation.BindingTheory (aliasConstraints)
open Spec.Match.Merge (isVariableB)
open Spec.Bindings.ScopeObservation (renameBindings)
open QueryBindingProjection.AliasReadout (unifyReadouts mergeReadouts)
open HEEquationWordAlignment (opened)
open CheckedEquationFrontier (candidate scan scanRow asEquation asEquation_sound)

private theorem alias_renamed (p : Equiv.Perm String) (env : Bindings) :
    aliasConstraints (renameBindings p env) = renameBindings p (aliasConstraints env) := by
  have assigns (xs : List (String × Atom)) :
      ((xs.map (fun x => (p x.1,renameTypeVars p x.2))).filter (fun x => !isVariableB x.2)) =
        (xs.filter (fun x => !isVariableB x.2)).map (fun x => (p x.1,renameTypeVars p x.2)) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rcases x with ⟨n,t⟩; cases t <;> simp [isVariableB] at ih ⊢ <;> rw [ih]
  have pairs (xs : List (String × Atom)) :
      ((xs.map (fun x => (p x.1,renameTypeVars p x.2))).filterMap
        (fun x => match x.2 with | .var y => some (x.1,y) | _ => none)) =
        (xs.filterMap (fun x => match x.2 with | .var y => some (x.1,y) | _ => none)).map
          (fun x => (p x.1,p x.2)) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rcases x with ⟨n,t⟩; cases t <;> simp [ih]
  apply Bindings.mk.injEq .. |>.mpr
  refine ⟨assigns _,?_⟩
  change _ ++ _ = List.map _ (_ ++ _)
  rw [List.map_append]; exact congrArg (_ ++ ·) (pairs _)

private theorem match_word (p : Equiv.Perm String) (q t : Atom) (n : Nat) :
    matchAtoms (renameTypeVars p q) (renameTypeVars p t) n = (matchAtoms q t n).map (renameBindings p) :=
  MatchDepth.eval_match_renamed p n (.atoms q t)

private theorem merge_word (p : Equiv.Perm String) (a b : Bindings) (n : Nat) :
    mergeBindings (renameBindings p a) (renameBindings p b) n = (mergeBindings a b n).map (renameBindings p) :=
  MatchDepth.eval_match_renamed p n (.merge a b)

private theorem coverage (p : Equiv.Perm String) (q t : Atom) (env : Bindings) (n : Nat) :
    unifyMatchesCovered (renameTypeVars p q) (renameTypeVars p t) (renameBindings p env) n =
      unifyMatchesCovered q t env n := by
  have atoms := MatchDepth.match_coverage_renamed p n (.atoms q t)
  have merges (row : Bindings) := MatchDepth.match_coverage_renamed p n (.merge row (aliasConstraints env))
  simp only [MatchRequest.rename] at atoms merges
  simp [unifyMatchesCovered,atoms,match_word,List.all_map,alias_renamed,Function.comp_def,merges]

private def records (q t : Atom) (env : Bindings) (n : Nat) :=
  (matchAtoms q t n).flatMap (fun a => (mergeBindings a (aliasConstraints env) n).filter (fun x => !x.hasLoop))

private theorem observe_records (q t : Atom) (env : Bindings) (n : Nat) :
    (unifyReadouts q t env n).map Prod.fst = records q t env n := by
  simp only [unifyReadouts,records,List.map_flatMap]
  apply List.flatMap_congr; intro a _
  simp only [mergeReadouts,List.map_filterMap]
  induction mergeBindings a (aliasConstraints env) n with
  | nil => rfl
  | cons r rs ih => cases h : r.hasLoop <;> simp [h,ih]

private theorem records_renamed (p : Equiv.Perm String) (q t : Atom) (e : Bindings) (n : Nat) :
    records (renameTypeVars p q) (renameTypeVars p t) (renameBindings p e) n =
      (records q t e n).map (renameBindings p) := by
  simp only [records,match_word,List.flatMap_map,List.map_flatMap,
    alias_renamed,merge_word]
  apply List.flatMap_congr; intro a _
  induction mergeBindings a (aliasConstraints e) n with
  | nil => rfl
  | cons r rs ih => cases h : r.hasLoop <;> simp [binding_loop_renamed,h,ih]

private theorem candidate_records (q : Atom) (e : Bindings) (n pos : Nat) (l r pat body : Atom) :
    candidate q e n pos l r pat body =
      if unifyMatchesCovered q pat e n then
        some ((records q pat e n).head?.toList.map (fun x => (⟨pos,l,r,pat,body,x⟩ : EquationWork)))
      else none := by
  rw [← observe_records]
  unfold candidate
  cases unifyMatchesCovered q pat e n <;> cases unifyReadouts q pat e n <;> rfl

theorem candidate_renamed (p : Equiv.Perm String) (q : Atom) (e : Bindings) (n i : Nat)
    (l r pat body : Atom) :
    candidate (renameTypeVars p q) (renameBindings p e) n i l r
        (renameTypeVars p pat) (renameTypeVars p body) =
      (candidate q e n i l r pat body).map (List.map (opened p)) := by
  rw [candidate_records,candidate_records,coverage,records_renamed]
  cases unifyMatchesCovered q pat e n <;> cases records q pat e n <;> rfl

private theorem traverse {A B C : Type} (xs : List A) (f : A → Option B) (g : A → Option C)
    (h : B → C) (atEach : ∀ a ∈ xs, g a = (f a).map h) :
    xs.mapM g = (xs.mapM f).map (List.map h) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have tail := ih (fun x mem => atEach x (List.mem_cons_of_mem _ mem))
    have head_ := atEach a List.mem_cons_self
    rw [List.mapM_cons,List.mapM_cons,head_,tail]
    cases f a <;> cases xs.mapM f <;> rfl

/-- Agreement is needed only for actual stored declarations. A permutation
of the entire raw table is neither assumed nor performed. -/
theorem scan_renamed (p : Equiv.Perm String) (first second : Nat → Atom → Atom)
    (s : Space) (q : Atom) (e : Bindings) (n : Nat)
    (schemas : ∀ a ∈ s.atoms.zipIdx, ∀ l r, asEquation a.1 = some (l,r) →
      renameTypeVars p (first a.2 l) = second a.2 l ∧ renameTypeVars p (first a.2 r) = second a.2 r) :
    scan second s (renameTypeVars p q) (renameBindings p e) n =
      (scan first s q e n).map (List.map (opened p)) := by
  let f := scanRow first q e n
  let g := scanRow second (renameTypeVars p q) (renameBindings p e) n
  have local_ (a) (mem : a ∈ s.atoms.zipIdx) : g a = (f a).map (List.map (opened p)) := by
    cases parsed : asEquation a.1 with
    | none => simp [g,f,scanRow,parsed]
    | some lr =>
      obtain ⟨l,r⟩ := lr
      obtain ⟨left,right⟩ := schemas a mem l r parsed
      simpa only [g,f,scanRow,parsed,←left,←right] using
        candidate_renamed p q e n a.2 l r (first a.2 l) (first a.2 r)
  change (s.atoms.zipIdx.mapM g).map List.flatten = ((s.atoms.zipIdx.mapM f).map List.flatten).map _
  rw [traverse _ f g _ local_]
  cases s.atoms.zipIdx.mapM f <;> simp [List.map_flatten]

open EquationBatchAllocation (Allocation instanceOf protectedNames allocate)
open HEWorldStepRenaming.TraceExtension (bindingNames assignmentNames bindings_agree atom_fixed)
open Spec.Type.Presentation (encodeModelAtom_vars_eq_typeVars)

private theorem support_bindings (e : Bindings) : EquationScope.bindingNames e = bindingNames e := by
  simp only [EquationScope.bindingNames,bindingNames,encodeModelAtom_vars_eq_typeVars]
  rfl

/-- A single caller-fixing permutation, chosen from the stored schemas,
transports the entire executable lookup at **all** budgets, including a
decline. No comparison result, match, branch count or termination is a
hypothesis. The raw equation occurrence and source syntax are unchanged. -/
theorem independent_allocations (s : Space) (retained : List String) (live : List Atom)
    (q : Atom) (e : Bindings) (a b : Allocation (protectedNames retained live q e)) :
    ∃ p : Equiv.Perm String, (∀ x ∈ protectedNames retained live q e, p x=x) ∧
      ∀ n, scan (fun _ => instanceOf b) s q e n =
        (scan (fun _ => instanceOf a) s q e n).map (List.map (opened p)) := by
  obtain ⟨p,fix,agree⟩ := EquationBatchAllocation.same_batch s a b
  have vis (x) (hx : x ∈ EquationScope.visibleNames live q e) := fix x (List.mem_append_right retained hx)
  have qfix : renameTypeVars p q = q := atom_fixed p q (fun x hx =>
    vis x (by simp [EquationScope.visibleNames,encodeModelAtom_vars_eq_typeVars,hx]))
  have efix : renameBindings p e = e := by
    have same := bindings_agree p (Equiv.refl String) e (fun x hx =>
      vis x (by simp [EquationScope.visibleNames,support_bindings,hx]))
    simpa [show ((Equiv.refl String : Equiv.Perm String) : String → String) = id from rfl] using same
  refine ⟨p,fix,fun n => ?_⟩
  have halves (i : Atom × Nat) (mem : i ∈ s.atoms.zipIdx) (l r : Atom) (h : asEquation i.1 = some (l,r)) :
      renameTypeVars p (instanceOf a l) = instanceOf b l ∧ renameTypeVars p (instanceOf a r) = instanceOf b r := by
    have atomMem : i.1 ∈ s.atoms := by
      have member := List.mem_map_of_mem (f := Prod.fst) mem
      simpa using member
    have raw := asEquation_sound h
    rw [raw] at atomMem
    have whole := agree _ atomMem
    simpa [instanceOf,renameTypeVars] using whole
  simpa only [qfix,efix] using scan_renamed p (fun _ => instanceOf a) (fun _ => instanceOf b) s q e n halves

theorem two_seeds (s : Space) (retained : List String) (live : List Atom) (q : Atom)
    (e : Bindings) (first second : Nat) :
    ∃ p : Equiv.Perm String, (∀ x ∈ protectedNames retained live q e, p x=x) ∧
      ∀ n, CheckedEquationFrontier.query s retained live q e second n =
        (CheckedEquationFrontier.query s retained live q e first n).map (List.map (opened p)) :=
  independent_allocations s retained live q e (allocate s _ first) (allocate s _ second)

end Mettapedia.Languages.MeTTa.SpaceTheory.HEFreshEquationLookup
