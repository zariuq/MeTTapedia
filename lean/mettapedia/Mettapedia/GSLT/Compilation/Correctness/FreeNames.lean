module

public import Mettapedia.GSLT.Compilation.Correctness.NominalHeadRules
public import Mettapedia.GSLT.Compilation.Correctness.ScopedPatterns

/-!
# Changing free names under an open binder

A permutation acts on the free names of a supplied term. It leaves
bound indices, binder labels and the vocabulary of a theory unchanged.
It commutes with moving across a binder, recovering a contextual
value, and applying that value at arbitrary arguments.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FreeNames

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep RuleBinding
open Mettapedia.GSLT.LanguageDef.Pattern (renameFVars)
open Substitution (freeVars lowerBVars? lowerBVarsList? instantiateBVar)
open ContextSubstitution (substitute substitute_single_eq_instantiateBVar single)
open AuthoredStages.HeadRule (rename_lift rename_substitute)

variable (σ : Equiv.Perm String)

theorem injective : Function.Injective (renameFVars σ) := by
  apply Function.LeftInverse.injective (g := renameFVars σ.symm)
  intro x
  rw [LanguageDef.Pattern.renameFVars_comp,show (⇑σ.symm ∘ ⇑σ) = id by ext; simp]
  exact LanguageDef.Pattern.renameFVars_id _

theorem erase (p : Pattern) :
    (renameFVars σ p).eraseBinderMetadata = renameFVars σ p.eraseBinderMetadata := by
  induction p using Pattern.inductionOn with
  | hbvar | hfvar => simp [renameFVars,Pattern.eraseBinderMetadata]
  | hlambda _ _ ih | hmultiLambda _ _ _ ih => simp only [renameFVars,Pattern.eraseBinderMetadata,ih]
  | hsubst _ _ h g => simp only [renameFVars,Pattern.eraseBinderMetadata,h,g]
  | happly _ _ ih | hcollection _ _ _ ih =>
    simp only [renameFVars, Pattern.eraseBinderMetadata, Pattern.eraseBinderMetadataList_eq_map,List.map_map]
    congr 1
    exact List.map_congr_left ih

theorem agrees (s t : Pattern) :
    Frame.agrees (renameFVars σ s) (renameFVars σ t) = Frame.agrees s t := by
  rw [Frame.agrees,erase,erase,(injective σ).beq_eq]
  rfl

theorem names (p : Pattern) : freeVars (renameFVars σ p) = (freeVars p).map σ := by
  induction p using Pattern.inductionOn with
  | hbvar | hfvar => simp [renameFVars,freeVars]
  | hlambda _ _ ih | hmultiLambda _ _ _ ih => simp only [renameFVars,freeVars,ih]
  | hsubst _ _ h g => simp only [renameFVars,freeVars,List.map_append,h,g]
  | happly _ _ ih | hcollection _ _ _ ih =>
    simp only [renameFVars,freeVars,List.flatMap_map,List.map_flatMap]
    exact congrArg List.flatten (List.map_congr_left ih)

mutual
theorem reach : ∀ t : Pattern, (renameFVars σ t).looseBVarRange = t.looseBVarRange
  | .bvar _ | .fvar _ => by simp [renameFVars,Pattern.looseBVarRange]
  | .lambda _ t | .multiLambda _ _ t => by simp only [renameFVars,Pattern.looseBVarRange,reach t]
  | .subst b v => by simp only [renameFVars,Pattern.looseBVarRange,reach b,reach v]
  | .apply _ ts | .collection _ ts _ => by
    simp only [renameFVars,Pattern.looseBVarRange,reachList ts]

theorem reachList : ∀ ts : List Pattern,
    Pattern.looseBVarRangeList (ts.map (renameFVars σ)) = Pattern.looseBVarRangeList ts
  | [] => rfl
  | t :: ts => by simp only [List.map_cons,Pattern.looseBVarRangeList,reach t,reachList ts]
end

theorem scope (n : Nat) (t : Pattern) :
    (renameFVars σ t).isWellScopedAt n = t.isWellScopedAt n := by
  apply Bool.eq_iff_iff.mpr
  rw [Pattern.isWellScopedAt_iff_looseBVarRange_le,reach,Pattern.isWellScopedAt_iff_looseBVarRange_le]

/- Passing out of a binder fails on exactly the same occurrences. -/
mutual
theorem lower (d n : Nat) : ∀ t : Pattern,
    lowerBVars? d n (renameFVars σ t) = (lowerBVars? d n t).map (renameFVars σ)
  | .bvar i => by
    simp only [renameFVars,lowerBVars?]
    split_ifs <;> simp [renameFVars]
  | .fvar x => by simp [renameFVars,lowerBVars?]
  | .lambda _ t | .multiLambda _ _ t => by
    simp only [renameFVars,lowerBVars?,lower _ _ t,Option.map_map,Function.comp_def]
  | .subst b v => by
    simp only [renameFVars,lowerBVars?,lower _ _ b,lower _ _ v,Option.map_bind,
      Option.bind_map,Option.map_map,Function.comp_def]
  | .apply _ ts | .collection _ ts _ => by
    simp only [renameFVars,lowerBVars?,lowerList _ _ ts,Option.map_map,Function.comp_def]

theorem lowerList (d n : Nat) : ∀ ts : List Pattern,
    lowerBVarsList? d n (ts.map (renameFVars σ)) =
      (lowerBVarsList? d n ts).map (List.map (renameFVars σ))
  | [] => rfl
  | t :: ts => by
    simp only [List.map_cons,lowerBVarsList?,lower d n t,lowerList d n ts,Option.map_bind,
      Option.bind_map,Option.map_map,Function.comp_def]
end

theorem move (d n : Nat) (t : Pattern) :
    moveBVars d n (renameFVars σ t) = (moveBVars d n t).map (renameFVars σ) := by
  unfold moveBVars
  split
  · rw [Option.map_some,rename_lift]
  · exact lower _ _ _ _

theorem openAt (v t : Pattern) :
    instantiateBVar (renameFVars σ v) (renameFVars σ t) = renameFVars σ (instantiateBVar v t) := by
  have act : renameFVars σ ∘ single v = single (renameFVars σ v) := by
    funext j
    cases j <;> simp [single,renameFVars]
  rw [← substitute_single_eq_instantiateBVar,← substitute_single_eq_instantiateBVar,rename_substitute,act]

/-- Renaming acts on the body while keeping all dependency slots. -/
def contextual (v : ContextualValue) : ContextualValue :=
  {v with body := renameFVars σ v.body}

theorem occurrence (d n : Nat) (args : List Pattern) :
    renameFVars σ ∘ occurrenceAssignment d n args =
      occurrenceAssignment d n (args.map (renameFVars σ)) := by
  funext j
  simp only [Function.comp_apply,occurrenceAssignment]
  split
  · simpa only [renameFVars] using
      (List.getD_map args (.bvar 0) (n := j) (renameFVars σ)).symm
  · simp only [renameFVars]

theorem instantiate (v : ContextualValue) (ambient d : Nat) (args : List Pattern) :
    instantiateValue? (contextual σ v) ambient d (args.map (renameFVars σ)) =
      (instantiateValue? v ambient d args).map (renameFVars σ) := by
  unfold instantiateValue?
  simp only [contextual,scope,List.length_map,List.all_map,Function.comp_def]
  simp only [← occurrence σ,← rename_substitute,scope]
  split_ifs <;> rfl

theorem spine (d : Nat) (args : List Pattern) :
    variableSpine? d (args.map (renameFVars σ)) = variableSpine? d args := by
  unfold variableSpine?
  rw [List.mapM_map]
  congr 2
  funext t
  cases t <;> simp [renameFVars]

theorem recover (ds : List TypeExpr) (ambient d : Nat) (args : List Pattern) (t : Pattern) :
    recoverValue? ds ambient d (args.map (renameFVars σ)) (renameFVars σ t) =
      (recoverValue? ds ambient d args t).map (contextual σ) := by
  have inv (indices : List Nat) :
      renameFVars σ ∘ recoveryAssignment d ds.length ambient indices =
        recoveryAssignment d ds.length ambient indices := by
    funext j
    simp only [Function.comp_apply,recoveryAssignment]
    split_ifs <;> simp only [renameFVars]
  simp only [recoverValue?,scope,spine,Option.bind_eq_bind]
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
    have result : contextual σ v =
        ⟨ds,ambient,substitute (recoveryAssignment d ds.length ambient indices) (renameFVars σ t)⟩ := by
      simp only [v,contextual,rename_substitute,inv]
    rw [← result,instantiate]
    have same := (Option.map_injective (injective σ)).beq_eq
      (a := instantiateValue? v ambient d args) (b := some t)
    rw [Option.map_some] at same
    rw [same]
    split <;> rfl

theorem extra (d : Nat) (xs : List Pattern) :
    extraScope d (xs.map (renameFVars σ)) = extraScope d xs := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    unfold extraScope at *
    rw [List.map_cons,List.foldr_cons,List.foldr_cons,reach,ih]

#print axioms recover


/-- Recovery reads only a spine of local bound variables. Any other
argument list fails on both sides. -/
theorem recover_at (ds : List TypeExpr) (ambient d : Nat) (args : List Pattern) (t : Pattern) :
    recoverValue? ds ambient d args (renameFVars σ t) =
      (recoverValue? ds ambient d args t).map (contextual σ) := by
  cases h : variableSpine? d args with
  | none =>
    simp only [recoverValue?,scope,h,Option.bind_eq_bind]
    split <;> rfl
  | some indices =>
    have same : args.map (renameFVars σ) = args := by
      rw [(RuleBinding.variableSpine?_arguments h).1]
      simp [List.map_map,Function.comp_def,renameFVars]
    simpa only [same] using recover σ ds ambient d args t

theorem apply_at (ds : List TypeExpr) (d : Nat) (xs : List Pattern) (e : Nat)
    (ys : List Pattern) (k : Nat) (t : Pattern) :
    (Passage.apply ds d xs e (ys.map (renameFVars σ)) k).act (renameFVars σ t) =
      ((Passage.apply ds d xs e ys k).act t).map (renameFVars σ) := by
  simp only [Passage.act,reach,recover_at,Option.bind_eq_bind,Option.bind_map,
    Option.map_bind,Function.comp_def,instantiate]
  rfl

theorem supply (p : Passage) (args : List Pattern) (t : Pattern) :
    (p.supply (args.map (renameFVars σ))).act (renameFVars σ t) =
      ((p.supply args).act t).map (renameFVars σ) := by
  cases p with
  | apply => simp only [Passage.supply,extra,apply_at]
  | _ => cases args <;> simp [Passage.supply,Passage.act,move]

theorem test (t x : Pattern) :
    Guard.independent (renameFVars σ t) (renameFVars σ x) = Guard.independent t x := by
  cases x <;> simp only [renameFVars,Guard.independent,lower,Option.isSome_map,
    Substitution.checkFreshness,Substitution.isFresh,names]
  apply congrArg Bool.not
  apply Bool.eq_iff_iff.mpr
  simp

/-- A permutation changes the values of an assignment. Its keys are
names from the declaration, shared by every use of a slot. -/
def entry (p : String × Pattern) : String × Pattern := (p.1,renameFVars σ p.2)
def values (bs : Bindings) : Bindings := bs.map (entry σ)

theorem find (bs : Bindings) (x : String) :
    (values σ bs).find? (·.1 == x) = (bs.find? (·.1 == x)).map (entry σ) :=
  List.find?_map

theorem lookup (bs : Bindings) (x : String) :
    (values σ bs).lookup x = (bs.lookup x).map (renameFVars σ) := by
  rw [Bindings.lookup,Bindings.lookup,find,Option.map_map,Option.map_map]
  rfl

theorem merge {eq : Pattern → Pattern → Bool}
    (stable : ∀ x y, eq (renameFVars σ x) (renameFVars σ y) = eq x y)
    (a b : Bindings) :
    mergeBindingsWith eq (values σ a) (values σ b) =
      (mergeBindingsWith eq a b).map (values σ) := by
  induction b generalizing a with
  | nil => rfl
  | cons p tail ih =>
    obtain ⟨x,v⟩ := p
    have cons : values σ ((x,v) :: tail) = (x,renameFVars σ v) :: values σ tail := rfl
    simp only [cons,mergeBindingsWith,List.foldlM_cons,find]
    cases hit : a.find? (·.1 == x) with
    | none => exact ih ((x,v)::a)
    | some p =>
      obtain ⟨y,u⟩ := p
      simp only [Option.map_some,entry,stable]
      change ((if eq u v then some (values σ a) else none).bind
          (fun b => mergeBindingsWith eq b (values σ tail))) =
        ((if eq u v then some a else none).bind
          (fun b => mergeBindingsWith eq b tail)).map (values σ)
      split
      · exact ih a
      · rfl

theorem merge_exact (a b : Bindings) :
    mergeBindings (values σ a) (values σ b) =
      (mergeBindings a b).map (values σ) :=
  merge σ (fun _ _ => (injective σ).beq_eq) a b

theorem combine (a b : Bindings) :
    Inputs.schematic.combine (values σ a) (values σ b) =
      (Inputs.schematic.combine a b).map (values σ) :=
  merge σ (agrees σ) a b


theorem gather (xs : List String) (bs : Bindings) :
    Inputs.additions xs (values σ bs) = (Inputs.additions xs bs).map (values σ) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold Inputs.additions at *
    rw [List.mapM_cons,List.mapM_cons,ih,lookup]
    simp only [Option.bind_eq_bind,Option.pure_def,Option.map_bind,Option.bind_map,
      Option.map_some,Option.map_map,Function.comp_def]
    rfl

theorem missing (bs : Bindings) (s : Pattern) :
    Inputs.missing (values σ bs) s = Inputs.missing bs s := by
  simp only [Inputs.missing,lookup,Option.isNone_map]

theorem enter (a : Bindings) (s : Pattern) (b : Bindings) :
    Inputs.schematic.enter? (values σ a) s (values σ b) =
      (Inputs.schematic.enter? a s b).map (values σ) := by
  simp only [Inputs.enter?,missing,gather,Option.bind_eq_bind,Option.bind_map,
    Option.map_bind,Function.comp_def,merge_exact]

theorem resolve (a : Bindings) (s : Pattern) (b c : Bindings) :
    Inputs.schematic.resolve? (values σ a) s (values σ b) (values σ c) =
      (Inputs.schematic.resolve? a s b c).map (values σ) := by
  simp only [Inputs.resolve?,enter,Option.bind_eq_bind,Option.bind_map,
    Option.map_bind,Function.comp_def,combine]

#print axioms supply
#print axioms resolve

end Mettapedia.GSLT.Compilation.Correctness.FreeNames
