module

public import Mettapedia.OSLF.Syntax.OpenAssignment

/-!
# Ambient-independent assignments

An assignment whose values depend only on their declared parameters
can be used over any ambient telescope. Its action is the old
instantiation followed by the valuation of the schema variables.
Over the empty ambient telescope this operation is an equivalence.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.ContextualFamily.OpenAssignment

open ContextualAssignment (joinSub weakenSub joinSub_prefix)

variable {S : Signature} {V W : Type} {d : V → MetaArity S} {e : W → MetaArity S}
  (a : Assignment d e) {Γ : Ctx S}

def ofClosed (Γ : Ctx S) : OpenAssignment d e Γ :=
  fun i => rename (fun _ x => injPrefix (S := signature S e) (d i).1 x) (a i)

def close (v : OpenAssignment d e []) : Assignment d e :=
  fun i => unScope (S := signature S e) (d i).1 (v i)

private theorem prefix_equiv (bs : Ctx S) :
    (∀ {s : S.Srt} (x : Var bs s), unScopeVar bs (injPrefix (Γ := []) bs x) = x) ∧
    (∀ {s : S.Srt} (x : Var (bs ++ []) s), injPrefix (Γ := []) bs (unScopeVar bs x) = x) := by
  induction bs with
  | nil => constructor <;> intro _ x <;> cases x
  | cons _ bs ih =>
    constructor <;> intro _ x <;> cases x
    · rfl
    · exact congrArg Var.succ (ih.1 _)
    · rfl
    · exact congrArg Var.succ (ih.2 _)

theorem close_ofClosed : close (ofClosed a []) = a := by
  funext i
  simp only [ofClosed,close,unScope,rename_comp,(prefix_equiv (S := signature S e) (d i).1).1,rename_id]

theorem ofClosed_close (v : OpenAssignment d e []) : ofClosed (close v) [] = v := by
  funext i
  simp only [ofClosed,close,unScope,rename_comp,(prefix_equiv (S := signature S e) (d i).1).2,rename_id]

mutual
theorem act_ofClosed :
    ∀ {Ξ Δ : Ctx S} {s : S.Srt}
      (ρ : Sub (signature S e) Γ Δ) (σ : Sub (signature S e) Ξ Δ)
      (x : Term (signature S d) Ξ s),
      act (ofClosed a Γ) ρ σ x = bind σ (instantiate a x)
  | _,_,_,_,_,.var _ => rfl
  | _,_,_,ρ,σ,.op (.inl op) xs => by
    simp only [act,instantiate,bind,actArgs_ofClosed ρ σ xs]
  | _,_,_,ρ,σ,.op (.inr (.mk i)) xs => by
    simp only [act,instantiate,actArgs_ofClosed ρ σ xs,ofClosed,bind_rename,joinSub_prefix,
      bind_comp]
    congr 1
    funext s k
    exact argsToSub_bindArgs σ _ _ s k

theorem actArgs_ofClosed :
    ∀ {as : List (MetaArity S)} {Ξ Δ : Ctx S}
      (ρ : Sub (signature S e) Γ Δ) (σ : Sub (signature S e) Ξ Δ)
      (xs : Args (signature S d) as Ξ),
      actArgs (ofClosed a Γ) ρ σ xs = bindArgs σ (instantiateArgs a xs)
  | _,_,_,_,_,.nil => rfl
  | _,_,_,ρ,σ,.cons (bs := bs) x xs => by
    simp only [actArgs,instantiateArgs,bindArgs,
      act_ofClosed (weakenSub (S := signature S e) bs ρ) (liftSub σ bs) x,
      actArgs_ofClosed ρ σ xs]
end

end Mettapedia.OSLF.Binding.ContextualFamily.OpenAssignment
