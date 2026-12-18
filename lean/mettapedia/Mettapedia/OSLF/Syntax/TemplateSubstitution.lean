module

public import Mettapedia.OSLF.Syntax.OpenAssignment
public import Mettapedia.OSLF.Syntax.DerivedSignatureMorphism

/-!
# Interchanging template filling and open substitution

A template sees the original signature and the formal slots of one
operator. Substituting for caller unknowns can therefore be done in
the arguments before filling the template, including under binders.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.ContextualFamily.OpenAssignment

open ContextualAssignment (joinSub weakenSub weakenSub_nil weakenSub_comp
  joinSub_liftSub joinSub_ambient)
open DerivedSigMor (relabel relabelArgs fill fillArgs slots emptySub emptySub_unique)

variable {S : Signature} {V W : Type} {d : V → MetaArity S} {e : W → MetaArity S}
  {Γ : Ctx S} (a : OpenAssignment d e Γ)

theorem arguments {Ξ Δ : Ctx S} (ρ : Sub (signature S e) Γ Δ) (σ : Sub (signature S e) Ξ Δ) :
    ∀ (bs : Ctx S) (xs : Args (signature S d) (bs.map (fun b => ([],b))) Ξ)
      (s : S.Srt) (i : Var bs s),
      argsToSub (actArgs a ρ σ xs) s i = act a ρ σ (argsToSub xs s i)
  | [],.nil,_,i => nomatch i
  | _::_,.cons _ _,_,.zero => by simp only [actArgs,argsToSub,weakenSub_nil,liftSub]
  | _::bs,.cons _ xs,s,.succ i => arguments ρ σ bs xs s i

theorem join {Ξ Δ Θ : Ctx S} (ρ : Sub (signature S e) Γ Δ) (σ : Sub (signature S e) Ξ Δ) :
    ∀ (bs : Ctx S) (p : Sub (signature S d) bs Ξ) (q : Sub (signature S d) Θ Ξ),
      (fun s i => act a ρ σ (joinSub p q s i)) =
        joinSub (fun s i => act a ρ σ (p s i)) (fun s i => act a ρ σ (q s i))
  | [],_,_ => rfl
  | _::bs,p,q => by
    funext s i
    cases i with
    | zero => rfl
    | succ i => exact congrFun (congrFun (join ρ σ bs (fun _ x => p _ (.succ x)) q) s) i

theorem weaken_act {Ξ Δ : Ctx S} {s : S.Srt} (ρ : Sub (signature S e) Γ Δ)
    (σ : Sub (signature S e) Ξ Δ) (bs : Ctx S) (x : Term (signature S d) Ξ s) :
    act a (weakenSub (S := signature S e) bs ρ) (liftSub σ bs)
        (rename (fun _ i => weakenVar (S := signature S d) bs i) x) =
      rename (fun _ i => weakenVar (S := signature S e) bs i) (act a ρ σ x) := by
  rw [act_rename,rename_act]
  refine congrArg (fun sub => act a _ sub x) ?_
  funext s i
  rw [DerivedSigMor.weakenVar_signature d,← DerivedSigMor.weakenVar_signature e]
  exact ContextualAssignment.liftSub_weakenVar σ bs s i

theorem join_weaken {Ξ Δ : Ctx S} (ρ : Sub (signature S e) Γ Δ) (bs : Ctx S)
    (p : Sub (signature S e) bs Ξ) (q : Sub (signature S e) Δ Ξ) :
    (fun s i => bind (joinSub p q) (weakenSub (S := signature S e) bs ρ s i)) =
      (fun s i => bind q (ρ s i)) := by
  funext s i
  simp only [weakenSub,bind_rename,joinSub_ambient]

/-- View each argument in its own local context, sharing a single
ambient environment across the whole tuple. -/
def applySlots {M : List (MetaArity S)} {Ξ Δ : Ctx S}
    (ρ : Sub (signature S e) Γ Δ) (σ : Sub (signature S e) Ξ Δ)
    (v : ContextualAssignment (signature S d) M Ξ) :
    ContextualAssignment (signature S e) M Δ :=
  fun i => act a (weakenSub (S := signature S e) (M.get i).1 ρ) (liftSub σ (M.get i).1) (v i)

theorem slot {Ξ Δ : Ctx S} (ρ : Sub (signature S e) Γ Δ) (σ : Sub (signature S e) Ξ Δ) :
    ∀ {M : List (MetaArity S)} (xs : Args (signature S d) M Ξ) (i : Fin M.length),
      applySlots a ρ σ (slots xs) i = slots (actArgs a ρ σ xs) i
  | [],.nil,i => Fin.elim0 i
  | _::_,.cons _ _,⟨0,_⟩ => rfl
  | _::_,.cons _ xs,⟨_+1,h⟩ => slot ρ σ xs ⟨_,Nat.lt_of_succ_lt_succ h⟩

variable {M : List (MetaArity S)} {Θ Ω : Ctx S} (v : ContextualAssignment (signature S d) M Θ)
  (ρ₀ : Sub (signature S e) Γ Ω) (σ₀ : Sub (signature S e) Θ Ω)

private theorem substitute {Ξ Δ : Ctx S} (i : Fin M.length)
    (ρ : Sub (signature S e) Γ Δ) (σ : Sub (signature S e) Ξ Δ)
    (p : Sub (signature S d) (M.get i).1 Ξ) (q : Sub (signature S d) Θ Ξ)
    (u : Sub (signature S e) Ω Δ)
    (ambient : (fun s i => bind u (ρ₀ s i)) = ρ)
    (localEnv : (fun s i => bind u (σ₀ s i)) = fun s i => act a ρ σ (q s i)) :
    act a ρ σ (bind (joinSub p q) (v i)) =
      bind (joinSub (fun s j => act a ρ σ (p s j)) u) (applySlots a ρ₀ σ₀ v i) := by
  unfold applySlots
  let newArgs := fun s i => act a ρ σ (p s i)
  let bs := (M.get i).1
  rw [act_bind,join a ρ σ _ p q,
    bind_act a (weakenSub (S := signature S e) bs ρ₀) (liftSub σ₀ bs)
      (joinSub newArgs u) (v i),
    join_weaken ρ₀ bs newArgs u,joinSub_liftSub σ₀ bs newArgs u,ambient,localEnv]

private theorem under {Ξ Δ : Ctx S}
    (ρ : Sub (signature S e) Γ Δ) (σ : Sub (signature S e) Ξ Δ)
    (q : Sub (signature S d) Θ Ξ) (u : Sub (signature S e) Ω Δ)
    (localEnv : (fun s i => bind u (σ₀ s i)) = fun s i => act a ρ σ (q s i))
    (bs : Ctx S) :
    (fun s i => bind (weakenSub (S := signature S e) bs u) (σ₀ s i)) =
      fun s i => act a (weakenSub (S := signature S e) bs ρ)
        (liftSub σ bs) (weakenSub (S := signature S d) bs q s i) := by
  rw [weakenSub_comp σ₀ u bs,localEnv]
  funext s i
  exact (weaken_act a ρ σ bs (q s i)).symm

mutual

/-- Interchange in contexts. The template's ambient variables and the
caller's ambient variables travel through the same map to the result. -/
theorem interchange :
    ∀ {Ξ Δ Φ : Ctx S} {s : S.Srt}
      (ρ : Sub (signature S e) Γ Δ) (σ : Sub (signature S e) Ξ Δ)
      (q : Sub (signature S d) Θ Ξ) (u : Sub (signature S e) Ω Δ)
      (_ : (fun s i => bind u (ρ₀ s i)) = ρ)
      (_ : (fun s i => bind u (σ₀ s i)) = fun s i => act a ρ σ (q s i))
      (τ : Sub (signature S d) Φ Ξ) (t : Term (withMetas S M) Φ s),
      act a ρ σ (ContextualAssignment.instantiate v q τ (relabel d t)) =
        ContextualAssignment.instantiate (applySlots a ρ₀ σ₀ v)
          u (fun s i => act a ρ σ (τ s i)) (relabel e t)
  | _,_,_,_,_,_,_,_,_,_,_,.var _ => rfl
  | _,_,_,_,ρ,σ,q,u,amb,loc,τ,.op (.inl op) xs =>
    congrArg (Term.op (S := signature S e) (.inl op)) (interchangeArgs ρ σ q u amb loc τ xs)
  | _,_,_,_,ρ,σ,q,u,amb,loc,τ,.op (.inr (.mk i)) xs => by
    let ys := ContextualAssignment.instantiateArgs v q τ (relabelArgs d xs)
    refine (substitute a v ρ₀ σ₀ i ρ σ (argsToSub ys) q u amb loc).trans ?_
    have eq := interchangeArgs ρ σ q u amb loc τ xs
    refine congrArg (fun args => bind (joinSub args u) (applySlots a ρ₀ σ₀ v i)) ?_
    funext s j
    rw [← arguments a ρ σ _ ys s j]
    exact congrArg (fun zs => argsToSub (S := signature S e) zs s j) eq

theorem interchangeArgs :
    ∀ {Ξ Δ Φ : Ctx S} {as : List (MetaArity S)}
      (ρ : Sub (signature S e) Γ Δ) (σ : Sub (signature S e) Ξ Δ)
      (q : Sub (signature S d) Θ Ξ) (u : Sub (signature S e) Ω Δ)
      (_ : (fun s i => bind u (ρ₀ s i)) = ρ)
      (_ : (fun s i => bind u (σ₀ s i)) = fun s i => act a ρ σ (q s i))
      (τ : Sub (signature S d) Φ Ξ) (xs : Args (withMetas S M) as Φ),
      actArgs a ρ σ (ContextualAssignment.instantiateArgs v q τ (relabelArgs d xs)) =
        ContextualAssignment.instantiateArgs (applySlots a ρ₀ σ₀ v)
          u (fun s i => act a ρ σ (τ s i)) (relabelArgs e xs)
  | _,_,_,_,_,_,_,_,_,_,_,.nil => rfl
  | _,_,_,_,ρ,σ,q,u,amb,loc,τ,.cons (bs := bs) x xs => by
    refine congrArg₂ Args.cons ?_ (interchangeArgs ρ σ q u amb loc τ xs)
    refine (interchange (weakenSub (S := signature S e) bs ρ) (liftSub σ bs)
      (weakenSub (S := signature S d) bs q) (weakenSub (S := signature S e) bs u)
      (by rw [weakenSub_comp ρ₀ u bs,amb])
      (under a σ₀ ρ σ q u loc bs) (liftSub τ bs) x).trans ?_
    exact congrArg (fun val => ContextualAssignment.instantiate (applySlots a ρ₀ σ₀ v)
      (weakenSub (S := signature S e) bs u) val (relabel e x))
      (funext fun s => funext fun i => act_lift a ρ σ τ bs s i)
end

theorem act_fill {s : S.Srt} (t : Term (withMetas S M) [] s) :
    act a ρ₀ σ₀ (fill v (relabel d t)) = fill (applySlots a ρ₀ σ₀ v) (relabel e t) := by
  refine (interchange a v ρ₀ σ₀ ρ₀ σ₀ (fun _ i => .var i) (fun _ i => .var i)
    (by simp only [bind_id]) (by simp only [bind_id,act]) emptySub t).trans ?_
  exact congrArg (fun val => ContextualAssignment.instantiate (applySlots a ρ₀ σ₀ v)
    (fun _ i => .var i) val (relabel e t)) (emptySub_unique _)

theorem act_fillArgs {as : List (MetaArity S)} (xs : Args (withMetas S M) as []) :
    actArgs a ρ₀ σ₀ (fillArgs v (relabelArgs d xs)) =
      fillArgs (applySlots a ρ₀ σ₀ v) (relabelArgs e xs) := by
  refine (interchangeArgs a v ρ₀ σ₀ ρ₀ σ₀ (fun _ i => .var i) (fun _ i => .var i)
    (by simp only [bind_id]) (by simp only [bind_id,act]) emptySub xs).trans ?_
  exact congrArg (fun val => ContextualAssignment.instantiateArgs (applySlots a ρ₀ σ₀ v)
    (fun _ i => .var i) val (relabelArgs e xs)) (emptySub_unique _)

#print axioms act_fill
#print axioms act_fillArgs

end Mettapedia.OSLF.Binding.ContextualFamily.OpenAssignment
