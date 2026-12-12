module

public import Mettapedia.OSLF.Syntax.ContextualFamily

/-! # Finite rule declarations as an indexed contextual signature

The typed source reader uses a list of metavariable arities and the
addressed matcher uses a family indexed by metavariable identity. A
physical position in the declaration list is that identity. Both maps
retain every binder and every operand, including constructed arguments.
-/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationScopedSchemaTerms
open Mettapedia.OSLF.Binding
variable {S : Signature} {M : List (MetaArity S)}

abbrev Family (S : Signature) (M : List (MetaArity S)) := ContextualFamily.signature S M.get

mutual
def toFamily : {Γ : Ctx S} → {s : S.Srt} → Term (withMetas S M) Γ s → Term (Family S M) Γ s
  | _,_,.var v => .var v
  | _,_,.op (.inl op) xs => .op (.inl op) (toFamilyArgs xs)
  | _,_,.op (.inr (.mk j)) xs => .op (.inr (.mk j)) (toFamilyArgs xs)
def toFamilyArgs : {as : List (List S.Srt × S.Srt)} → {Γ : Ctx S} →
    Args (withMetas S M) as Γ → Args (Family S M) as Γ
  | _,_,.nil => .nil
  | _,_,.cons a as => .cons (toFamily a) (toFamilyArgs as)
end

mutual
def toListSchema : {Γ : Ctx S} → {s : S.Srt} → Term (Family S M) Γ s → Term (withMetas S M) Γ s
  | _,_,.var v => .var v
  | _,_,.op (.inl op) xs => .op (.inl op) (toListArgs xs)
  | _,_,.op (.inr (.mk j)) xs => .op (.inr (.mk j)) (toListArgs xs)
def toListArgs : {as : List (List S.Srt × S.Srt)} → {Γ : Ctx S} →
    Args (Family S M) as Γ → Args (withMetas S M) as Γ
  | _,_,.nil => .nil
  | _,_,.cons a as => .cons (toListSchema a) (toListArgs as)
end

mutual
theorem list_roundtrip : ∀ {Γ : Ctx S} {s : S.Srt} (t : Term (withMetas S M) Γ s), toListSchema (toFamily t) = t
  | _,_,.var _ => rfl
  | _,_,.op (.inl op) xs => congrArg (Term.op (S := withMetas S M) (.inl op)) (list_args_roundtrip xs)
  | _,_,.op (.inr (.mk j)) xs => congrArg (Term.op (S := withMetas S M) (.inr (.mk j))) (list_args_roundtrip xs)
theorem list_args_roundtrip : ∀ {as : List (List S.Srt × S.Srt)} {Γ : Ctx S} (xs : Args (withMetas S M) as Γ),
    toListArgs (toFamilyArgs xs) = xs
  | _,_,.nil => rfl
  | _,_,.cons a as => by simp only [toFamilyArgs,toListArgs,list_roundtrip a,list_args_roundtrip as]
end

mutual
theorem family_roundtrip : ∀ {Γ : Ctx S} {s : S.Srt} (t : Term (Family S M) Γ s), toFamily (toListSchema t) = t
  | _,_,.var _ => rfl
  | _,_,.op (.inl op) xs => congrArg (Term.op (S := Family S M) (.inl op)) (family_args_roundtrip xs)
  | _,_,.op (.inr (.mk j)) xs => congrArg (Term.op (S := Family S M) (.inr (.mk j))) (family_args_roundtrip xs)
theorem family_args_roundtrip : ∀ {as : List (List S.Srt × S.Srt)} {Γ : Ctx S} (xs : Args (Family S M) as Γ),
    toFamilyArgs (toListArgs xs) = xs
  | _,_,.nil => rfl
  | _,_,.cons a as => by simp only [toListArgs,toFamilyArgs,family_roundtrip a,family_args_roundtrip as]
end

end Mettapedia.GSLT.Compilation.EvaluationScopedSchemaTerms
