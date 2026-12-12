module

public import Mettapedia.GSLT.Compilation.EvaluationScopedSchemaTerms
public import Mettapedia.OSLF.Syntax.ContextualFamilySupport

/-! # The finite list and indexed family actions on object-valued assignments

Both recursive instantiators substitute the same ordinary typed operands at
a metavariable occurrence, including constructed and repeated arguments.
-/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationScopedSchemaTerms
open Mettapedia.OSLF
open Mettapedia.OSLF.Binding
variable {S : Signature} {M : List (MetaArity S)}

abbrev object {Γ : Ctx S} {k : S.Srt} (t : Term S Γ k) : Term (Family S M) Γ k := toFamily (embed t)
abbrev objectArgs {as : List (Ctx S × S.Srt)} {Γ : Ctx S} (xs : Args S as Γ) : Args (Family S M) as Γ :=
  toFamilyArgs (embedArgs xs)

mutual
theorem object_no_metas : ∀ {Γ : Ctx S} {k : S.Srt} (t : Term S Γ k),
    ContextualFamily.support (object (M := M) t) = []
  | _,_,.var _ => rfl
  | _,_,.op _ xs => args_no_metas xs
private theorem args_no_metas : ∀ {as : List (Ctx S × S.Srt)} {Γ : Ctx S} (xs : Args S as Γ),
    ContextualFamily.supportArgs (objectArgs (M := M) xs) = []
  | _,_,.nil => rfl
  | _,_,.cons a as => List.append_eq_nil_iff.mpr ⟨object_no_metas a,args_no_metas as⟩
end

mutual
/-- Empty support characterizes the image of the original object syntax. -/
theorem object_of_no_metas : ∀ {Γ : Ctx S} {k : S.Srt} (t : Term (Family S M) Γ k),
    ContextualFamily.support t = [] → ∃ v : Term S Γ k, object v = t
  | _,_,.var v,_ => ⟨.var v,rfl⟩
  | _,_,.op (.inl h) xs,empty => by
    obtain ⟨vs,rfl⟩ := objects_of_no_metas xs empty
    exact ⟨.op h vs,rfl⟩
  | _,_,.op (.inr (.mk _)) _,empty => nomatch empty
private theorem objects_of_no_metas : ∀ {as : List (Ctx S × S.Srt)} {Γ : Ctx S} (xs : Args (Family S M) as Γ),
    ContextualFamily.supportArgs xs = [] → ∃ vs : Args S as Γ, objectArgs vs = xs
  | _,_,.nil,_ => ⟨.nil,rfl⟩
  | _,_,.cons a as,empty => by
    obtain ⟨head,tail⟩ := List.append_eq_nil_iff.mp (show ContextualFamily.support a ++ ContextualFamily.supportArgs as = [] from empty)
    obtain ⟨v,rfl⟩ := object_of_no_metas a head
    obtain ⟨vs,rfl⟩ := objects_of_no_metas as tail
    exact ⟨.cons v vs,rfl⟩
end

abbrev Bodies (S : Signature) (M : List (MetaArity S)) := (j : Fin M.length) → Term S (M.get j).1 (M.get j).2

def objectAssignment (σ : Bodies S M) : ContextualFamily.Assignment M.get M.get := fun j => object (σ j)

mutual
private theorem object_rename : ∀ {Γ Δ : Ctx S} {k : S.Srt} (ρ : Ren S Γ Δ) (t : Term S Γ k),
    rename (S := Family S M) ρ (object t) = object (rename ρ t)
  | _,_,_,_,.var _ => rfl
  | _,_,_,ρ,.op h xs => congrArg (Term.op (S := Family S M) (.inl h)) (args_rename ρ xs)
private theorem args_rename : ∀ {as : List (Ctx S × S.Srt)} {Γ Δ : Ctx S} (ρ : Ren S Γ Δ) (xs : Args S as Γ),
    renameArgs (S := Family S M) ρ (objectArgs xs) = objectArgs (renameArgs ρ xs)
  | _,_,_,_,.nil => rfl
  | _,_,_,ρ,.cons a as => congrArg₂ Args.cons (object_rename (liftRen ρ _) a) (args_rename ρ as)
end

private def mapSub {Γ Δ : Ctx S} (σ : Sub S Γ Δ) : Sub (Family S M) Γ Δ := fun k v => object (σ k v)

private theorem map_lift {Γ Δ : Ctx S} (σ : Sub S Γ Δ) (bs : Ctx S) :
    liftSub (mapSub (M := M) σ) bs = mapSub (liftSub σ bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    funext k v
    cases v with
    | zero => rfl
    | succ w =>
      change weaken (liftSub (mapSub σ) bs _ w) = object (weaken (liftSub σ bs _ w))
      rw [ih]
      exact object_rename (M := M) (fun _ z => Var.succ (t := b) z) (liftSub σ bs k w)

mutual
private theorem object_bind : ∀ {Γ Δ : Ctx S} {k : S.Srt} (σ : Sub S Γ Δ) (t : Term S Γ k),
    bind (mapSub (M := M) σ) (object t) = object (bind σ t)
  | _,_,_,_,.var _ => rfl
  | _,_,_,σ,.op h xs => congrArg (Term.op (S := Family S M) (.inl h)) (args_bind σ xs)
private theorem args_bind : ∀ {as : List (Ctx S × S.Srt)} {Γ Δ : Ctx S} (σ : Sub S Γ Δ) (xs : Args S as Γ),
    bindArgs (mapSub (M := M) σ) (objectArgs xs) = objectArgs (bindArgs σ xs)
  | _,_,_,_,.nil => rfl
  | _,_,_,σ,.cons a as => by
    change Args.cons (bind (liftSub _ _) _) _ = Args.cons _ _
    rw [map_lift]
    exact congrArg₂ Args.cons (object_bind (liftSub σ _) a) (args_bind σ as)
end

private theorem object_sub : ∀ {bs Γ : Ctx S} (xs : Args S (bs.map (fun k => ([],k))) Γ),
    argsToSub (objectArgs (M := M) xs) = mapSub (argsToSub xs)
  | [],_,.nil => by funext k v; exact nomatch v
  | _::_,_,.cons a as => by
    funext k v
    cases v with
    | zero => rfl
    | succ v => exact congrFun (congrFun (object_sub as) k) v

mutual
/-- Object-valued finite declarations act alike before and after the
conversion into the indexed signature. -/
theorem instantiate_objects (σ : Bodies S M) : ∀ {Γ : Ctx S} {k : S.Srt} (t : Term (withMetas S M) Γ k),
    ContextualFamily.instantiate (objectAssignment σ) (toFamily t) = object (Binding.instantiate σ t)
  | _,_,.var _ => rfl
  | _,_,.op (.inl h) xs => congrArg (Term.op (S := Family S M) (.inl h)) (instantiate_object_args σ xs)
  | _,_,.op (.inr (.mk j)) xs => by
    change bind (argsToSub (ContextualFamily.instantiateArgs (objectAssignment σ) (toFamilyArgs xs))) (object (σ j)) =
      object (bind (argsToSub (Binding.instantiateArgs σ xs)) (σ j))
    rw [instantiate_object_args,object_sub,object_bind]
theorem instantiate_object_args (σ : Bodies S M) : ∀ {as : List (Ctx S × S.Srt)} {Γ : Ctx S} (xs : Args (withMetas S M) as Γ),
    ContextualFamily.instantiateArgs (objectAssignment σ) (toFamilyArgs xs) = objectArgs (Binding.instantiateArgs σ xs)
  | _,_,.nil => rfl
  | _,_,.cons a as => congrArg₂ Args.cons (instantiate_objects σ a) (instantiate_object_args σ as)
end

#print axioms instantiate_objects
end Mettapedia.GSLT.Compilation.EvaluationScopedSchemaTerms
