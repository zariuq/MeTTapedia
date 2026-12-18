module

public import Mettapedia.OSLF.Syntax.ContextualFamily
public import Mettapedia.OSLF.Syntax.ContextualMetavariableAssignment

/-!
# Open assignments between contextual families

The parameters of each unknown are local to it. Its value may also
depend on the caller's context, which all the values share. A schema
can have an arbitrary family of unknowns and the reply can contain
unknowns declared in another family.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.ContextualFamily

variable {S : Signature} {V W : Type}

abbrev OpenAssignment (d : V → MetaArity S) (e : W → MetaArity S) (Γ : Ctx S) :=
  (i : V) → Term (signature S e) ((d i).1 ++ Γ) (d i).2

namespace OpenAssignment

open ContextualAssignment (joinSub weakenSub weakenSub_nil weakenSub_cons bind_weakenSub
  bind_joinSub)

variable {d : V → MetaArity S} {e : W → MetaArity S} {Γ : Ctx S}
  (a : OpenAssignment d e Γ)

mutual
def act : {Ξ Δ : Ctx S} → {s : S.Srt} →
    Sub (signature S e) Γ Δ → Sub (signature S e) Ξ Δ →
    Term (signature S d) Ξ s → Term (signature S e) Δ s
  | _,_,_,_,σ,.var x => σ _ x
  | _,_,_,ρ,σ,.op (.inl op) xs => .op (.inl op) (actArgs ρ σ xs)
  | _,_,_,ρ,σ,.op (.inr (.mk i)) xs => bind (joinSub (argsToSub (actArgs ρ σ xs)) ρ) (a i)

def actArgs : {as : List (MetaArity S)} → {Ξ Δ : Ctx S} →
    Sub (signature S e) Γ Δ → Sub (signature S e) Ξ Δ →
    Args (signature S d) as Ξ → Args (signature S e) as Δ
  | _,_,_,_,_,.nil => .nil
  | _,_,_,ρ,σ,.cons (bs := bs) x xs =>
    .cons (act (weakenSub (S := signature S e) bs ρ) (liftSub σ bs) x) (actArgs ρ σ xs)
end

mutual
/-- Substitution in a reply transports both environments. -/
theorem bind_act :
    ∀ {Ξ Δ Θ : Ctx S} {s : S.Srt}
      (ρ : Sub (signature S e) Γ Δ) (σ : Sub (signature S e) Ξ Δ)
      (τ : Sub (signature S e) Δ Θ) (x : Term (signature S d) Ξ s),
      bind τ (act a ρ σ x) =
        act a (fun s i => bind τ (ρ s i)) (fun s i => bind τ (σ s i)) x
  | _,_,_,_,_,_,_,.var _ => rfl
  | _,_,_,_,ρ,σ,τ,.op (.inl op) xs => by
    simp only [act,bind,bindArgs_actArgs ρ σ τ xs]
  | _,_,_,_,ρ,σ,τ,.op (.inr (.mk i)) xs => by
    simp only [act,bind_comp]
    rw [bind_joinSub τ _ _ ρ, ← bindArgs_actArgs ρ σ τ xs]
    exact congrArg (fun args => bind (joinSub args (fun s i => bind τ (ρ s i))) (a i))
      (funext fun s => funext fun v => (argsToSub_bindArgs τ _ _ s v).symm)

theorem bindArgs_actArgs :
    ∀ {as : List (MetaArity S)} {Ξ Δ Θ : Ctx S}
      (ρ : Sub (signature S e) Γ Δ) (σ : Sub (signature S e) Ξ Δ)
      (τ : Sub (signature S e) Δ Θ) (xs : Args (signature S d) as Ξ),
      bindArgs τ (actArgs a ρ σ xs) =
        actArgs a (fun s i => bind τ (ρ s i)) (fun s i => bind τ (σ s i)) xs
  | _,_,_,_,_,_,_,.nil => rfl
  | _,_,_,_,ρ,σ,τ,.cons (bs := bs) x xs => by
    simp only [actArgs,bindArgs,bind_act (weakenSub (S := signature S e) bs ρ)
      (liftSub σ bs) (liftSub τ bs) x,bindArgs_actArgs ρ σ τ xs]
    rw [bind_weakenSub τ ρ bs,liftSub_comp σ τ bs]
end

theorem rename_act {Ξ Δ Θ : Ctx S} {s : S.Srt}
    (ρ : Sub (signature S e) Γ Δ) (σ : Sub (signature S e) Ξ Δ)
    (τ : Ren (signature S e) Δ Θ) (x : Term (signature S d) Ξ s) :
    rename τ (act a ρ σ x) =
      act a (fun s i => rename τ (ρ s i)) (fun s i => rename τ (σ s i)) x := by
  simpa only [bind_var_eq_rename] using bind_act a ρ σ (fun s i => .var (τ s i)) x

mutual
/-- Renaming a schema changes only its local environment. -/
theorem act_rename :
    ∀ {Ξ Δ Θ : Ctx S} {s : S.Srt}
      (ρ : Sub (signature S e) Γ Δ) (σ : Sub (signature S e) Θ Δ)
      (τ : Ren (signature S d) Ξ Θ) (x : Term (signature S d) Ξ s),
      act a ρ σ (rename τ x) = act a ρ (fun s i => σ s (τ s i)) x
  | _,_,_,_,_,_,_,.var _ => rfl
  | _,_,_,_,ρ,σ,τ,.op (.inl op) xs => by
    simp only [act,rename,actArgs_renameArgs ρ σ τ xs]
  | _,_,_,_,ρ,σ,τ,.op (.inr (.mk i)) xs => by
    simp only [act,rename,actArgs_renameArgs ρ σ τ xs]

theorem actArgs_renameArgs :
    ∀ {as : List (MetaArity S)} {Ξ Δ Θ : Ctx S}
      (ρ : Sub (signature S e) Γ Δ) (σ : Sub (signature S e) Θ Δ)
      (τ : Ren (signature S d) Ξ Θ) (xs : Args (signature S d) as Ξ),
      actArgs a ρ σ (renameArgs τ xs) = actArgs a ρ (fun s i => σ s (τ s i)) xs
  | _,_,_,_,_,_,_,.nil => rfl
  | _,_,_,_,ρ,σ,τ,.cons (bs := bs) x xs => by
    simp only [actArgs,renameArgs,act_rename (weakenSub (S := signature S e) bs ρ)
      (liftSub σ bs) (liftRen τ bs) x,actArgs_renameArgs ρ σ τ xs]
    rw [liftSub_liftRen (S := signature S e) τ σ bs]
end

theorem act_lift {Ξ Δ Θ : Ctx S} (ρ : Sub (signature S e) Γ Δ)
    (σ : Sub (signature S e) Θ Δ) (τ : Sub (signature S d) Ξ Θ) :
    ∀ (bs : Ctx S) (s : S.Srt) (v : Var (bs ++ Ξ) s),
      act a (weakenSub (S := signature S e) bs ρ) (liftSub σ bs) (liftSub τ bs s v) =
        liftSub (fun s v => act a ρ σ (τ s v)) bs s v
  | [],_,_ => by simp only [weakenSub_nil,liftSub]
  | b::bs,s,v => by
    cases v with
    | zero => rfl
    | succ w =>
      simp only [liftSub,weaken,act_rename,weakenSub_cons,← act_lift ρ σ τ bs s w]
      exact (rename_act a (weakenSub (S := signature S e) bs ρ) (liftSub σ bs)
        (fun _ i => Var.succ (t := b) i) (liftSub τ bs s w)).symm

mutual
/-- Ordinary substitution before reading a schema can be absorbed into
the valuation of its local variables. -/
theorem act_bind :
    ∀ {Ξ Δ Θ : Ctx S} {s : S.Srt}
      (ρ : Sub (signature S e) Γ Δ) (σ : Sub (signature S e) Θ Δ)
      (τ : Sub (signature S d) Ξ Θ) (x : Term (signature S d) Ξ s),
      act a ρ σ (bind τ x) = act a ρ (fun s i => act a ρ σ (τ s i)) x
  | _,_,_,_,_,_,_,.var _ => rfl
  | _,_,_,_,ρ,σ,τ,.op (.inl op) xs => by
    simp only [act,bind,actArgs_bindArgs ρ σ τ xs]
  | _,_,_,_,ρ,σ,τ,.op (.inr (.mk i)) xs => by
    simp only [act,bind,actArgs_bindArgs ρ σ τ xs]

theorem actArgs_bindArgs :
    ∀ {as : List (MetaArity S)} {Ξ Δ Θ : Ctx S}
      (ρ : Sub (signature S e) Γ Δ) (σ : Sub (signature S e) Θ Δ)
      (τ : Sub (signature S d) Ξ Θ) (xs : Args (signature S d) as Ξ),
      actArgs a ρ σ (bindArgs τ xs) = actArgs a ρ (fun s i => act a ρ σ (τ s i)) xs
  | _,_,_,_,_,_,_,.nil => rfl
  | _,_,_,_,ρ,σ,τ,.cons (bs := bs) x xs => by
    simp only [actArgs,bindArgs,act_bind (weakenSub (S := signature S e) bs ρ)
      (liftSub σ bs) (liftSub τ bs) x,actArgs_bindArgs ρ σ τ xs,act_lift]
end

#print axioms bind_act
#print axioms act_bind

end OpenAssignment
end Mettapedia.OSLF.Binding.ContextualFamily
