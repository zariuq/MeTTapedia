module

public import Mettapedia.OSLF.MeTTaIL.ScopedMatchProjection
public import Mettapedia.OSLF.MeTTaIL.CoreLanguageDef

/-!
# Binder displays and contextual substitution

Taking the nameless representative preserves the forward and inverse actions
of an occurrence. Inverting a spine checks exact reconstruction. If a
substitution fixes a term up to display names then it fixes the term
literally, since it can change only its variable leaves.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.BinderProjection

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep RuleBinding
open Pattern (eraseBinderMetadata)
open Substitution (lowerBVars? lowerBVarsList? freeVars)
open ContextSubstitution (Assignment substitute substitute_comp substituteList_eq_map)

theorem fixed {σ : Assignment} (p : Pattern)
    (h : (substitute σ p).eraseBinderMetadata = p.eraseBinderMetadata) :
    substitute σ p = p := by
  induction p using Pattern.inductionOn generalizing σ with
  | hbvar i =>
    simp only [substitute,eraseBinderMetadata] at h ⊢
    cases he : σ i <;> rw [he] at h <;> simp [eraseBinderMetadata] at h ⊢
    exact h
  | hfvar => rfl
  | hlambda _ _ ih | hmultiLambda _ _ _ ih =>
    simp only [substitute,eraseBinderMetadata] at h ⊢
    congr 1
    exact ih (by simpa only [Pattern.lambda.injEq,Pattern.multiLambda.injEq,true_and] using h)
  | hsubst _ _ body arg =>
    simp only [substitute,eraseBinderMetadata,Pattern.subst.injEq] at h ⊢
    exact ⟨body h.1,arg h.2⟩
  | happly _ _ ih | hcollection _ _ _ ih =>
    simp only [substitute,substituteList_eq_map,eraseBinderMetadata,
      Pattern.eraseBinderMetadataList_eq_map,List.map_map,Pattern.apply.injEq,
      Pattern.collection.injEq,true_and,and_true,List.map_inj_left] at h ⊢
    exact List.map_eq_self_iff.mpr fun x hx => ih x hx (h x hx)

@[simp] theorem reach (p : Pattern) :
    p.eraseBinderMetadata.looseBVarRange = p.looseBVarRange := by
  apply Nat.le_antisymm
  · rw [← Pattern.isWellScopedAt_iff_looseBVarRange_le,eraseBinderMetadata_isWellScopedAt]
    exact Pattern.isWellScopedAt_looseBVarRange _
  · rw [← Pattern.isWellScopedAt_iff_looseBVarRange_le,
      ← eraseBinderMetadata_isWellScopedAt _ p]
    exact Pattern.isWellScopedAt_looseBVarRange _

@[simp] theorem names (p : Pattern) :
    p.eraseBinderMetadata.freeFvarNames = p.freeFvarNames := by
  induction p using Pattern.inductionOn with
  | hbvar | hfvar => rfl
  | hlambda _ _ ih | hmultiLambda _ _ _ ih => exact ih
  | hsubst _ _ h g => simp only [eraseBinderMetadata,Pattern.freeFvarNames,h,g]
  | happly _ _ ih | hcollection _ _ _ ih =>
    simp only [eraseBinderMetadata,Pattern.eraseBinderMetadataList_eq_map,Pattern.freeFvarNames,
      Pattern.freeFvarNamesList_eq_flatMap,List.flatMap_map,List.append_cancel_right_eq]
    have eq := congrArg List.flatten (List.map_congr_left (f := Pattern.freeFvarNames ∘ eraseBinderMetadata)
      (g := Pattern.freeFvarNames) ih)
    exact eq

@[simp] theorem free (p : Pattern) : freeVars p.eraseBinderMetadata = freeVars p := by
  induction p using Pattern.inductionOn with
  | hbvar | hfvar => simp [eraseBinderMetadata,freeVars]
  | hlambda _ _ ih | hmultiLambda _ _ _ ih => simp only [eraseBinderMetadata,freeVars,ih]
  | hsubst _ _ h g => simp only [eraseBinderMetadata,freeVars,h,g]
  | happly _ _ ih | hcollection _ _ _ ih =>
    simp only [eraseBinderMetadata,Pattern.eraseBinderMetadataList_eq_map,freeVars,List.flatMap_map]
    exact congrArg List.flatten (List.map_congr_left ih)

mutual
theorem lower (d n : Nat) : ∀ t : Pattern,
    lowerBVars? d n t.eraseBinderMetadata = (lowerBVars? d n t).map eraseBinderMetadata
  | .bvar i => by
    simp only [eraseBinderMetadata,lowerBVars?]
    split_ifs <;> simp [eraseBinderMetadata]
  | .fvar x => rfl
  | .lambda _ t | .multiLambda _ _ t =>
    by simp only [eraseBinderMetadata,lowerBVars?,lower _ _ t,Option.map_map,Function.comp_def]
  | .subst b v => by
    simp only [eraseBinderMetadata,lowerBVars?,lower _ _ b,lower _ _ v,Option.map_bind,
      Option.bind_map,Option.map_map,Function.comp_def]
  | .apply _ ts | .collection _ ts _ => by
    simp only [eraseBinderMetadata,Pattern.eraseBinderMetadataList_eq_map,lowerBVars?,
      lowerList d n ts,Option.map_map,Function.comp_def]

theorem lowerList (d n : Nat) : ∀ ts : List Pattern,
    lowerBVarsList? d n (ts.map eraseBinderMetadata) =
      (lowerBVarsList? d n ts).map (List.map eraseBinderMetadata)
  | [] => rfl
  | t :: ts => by
    simp only [List.map_cons,lowerBVarsList?,lower d n t,lowerList d n ts,Option.map_bind,
      Option.bind_map,Option.map_map,Function.comp_def]
end

theorem move (d n : Nat) (t : Pattern) :
    moveBVars d n t.eraseBinderMetadata = (moveBVars d n t).map eraseBinderMetadata := by
  unfold moveBVars
  split
  · rw [Option.map_some,eraseBinderMetadata_liftBVars]
  · exact lower _ _ _

def contextual (v : ContextualValue) : ContextualValue :=
  {v with body := v.body.eraseBinderMetadata}

theorem occurrence (d n : Nat) (args : List Pattern) :
    (fun i => (occurrenceAssignment d n args i).eraseBinderMetadata) =
      occurrenceAssignment d n (args.map eraseBinderMetadata) := by
  funext j
  simp only [occurrenceAssignment]
  split
  · exact (List.getD_map args (.bvar 0) (n := j) eraseBinderMetadata).symm
  · rfl

theorem instantiate (v : ContextualValue) (ambient d : Nat) (args : List Pattern) :
    instantiateValue? (contextual v) ambient d (args.map eraseBinderMetadata) =
      (instantiateValue? v ambient d args).map eraseBinderMetadata := by
  unfold instantiateValue?
  simp only [contextual,eraseBinderMetadata_isWellScopedAt,List.length_map,List.all_map,Function.comp_def]
  simp only [← occurrence,← eraseBinderMetadata_substitute,eraseBinderMetadata_isWellScopedAt]
  split_ifs <;> rfl

theorem spine (d : Nat) (args : List Pattern) :
    variableSpine? d (args.map eraseBinderMetadata) = variableSpine? d args := by
  unfold variableSpine?
  rw [List.mapM_map]
  congr 2
  funext t
  cases t <;> simp [eraseBinderMetadata]

private theorem reconstruct (ρ : Assignment) (ds : List TypeExpr) (ambient d : Nat)
    (args : List Pattern) (t : Pattern) :
    let v : ContextualValue := ⟨ds,ambient,substitute ρ t⟩
    ((instantiateValue? v ambient d args).map eraseBinderMetadata == some t.eraseBinderMetadata) =
      (instantiateValue? v ambient d args == some t) := by
  dsimp only
  unfold instantiateValue?
  split_ifs <;> try rfl
  simp only [substitute_comp]
  split <;> try rfl
  rw [Option.map_some]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, beq_iff_eq, Option.some.injEq, Option.some.injEq]
  exact ⟨fixed _,congrArg _⟩

theorem recover (ds : List TypeExpr) (ambient d : Nat) (args : List Pattern) (t : Pattern) :
    recoverValue? ds ambient d (args.map eraseBinderMetadata) t.eraseBinderMetadata =
      (recoverValue? ds ambient d args t).map contextual := by
  have inv (indices : List Nat) :
      (fun i => (recoveryAssignment d ds.length ambient indices i).eraseBinderMetadata) =
        recoveryAssignment d ds.length ambient indices := by
    funext j
    simp only [recoveryAssignment]
    split_ifs <;> rfl
  simp only [recoverValue?,eraseBinderMetadata_isWellScopedAt,spine,Option.bind_eq_bind]
  split
  · rfl
  cases variableSpine? d args with
  | none => rfl
  | some indices =>
    simp only [Option.bind_some]
    split
    · rfl
    let v : ContextualValue :=
      ⟨ds,ambient,substitute (recoveryAssignment d ds.length ambient indices) t⟩
    have result : contextual v =
        ⟨ds,ambient,substitute (recoveryAssignment d ds.length ambient indices) t.eraseBinderMetadata⟩ := by
      simp only [v,contextual,eraseBinderMetadata_substitute,inv]
    rw [← result,instantiate,reconstruct]
    split <;> rfl

#print axioms fixed
#print axioms recover

end Mettapedia.GSLT.Compilation.Correctness.BinderProjection
