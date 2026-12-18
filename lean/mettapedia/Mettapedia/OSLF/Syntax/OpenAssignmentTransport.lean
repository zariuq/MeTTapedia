module

public import Mettapedia.OSLF.Syntax.TemplateSubstitution

/-!
# Transport of open assignments by derived signature morphisms

The three context maps are independent. Operators may become arbitrary
templates. Metavariables keep their identities and receive the images
of their own parameter lists.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.DerivedSigMor

open ContextualAssignment (joinSub weakenSub)
open ContextualFamily (OpenAssignment signature)
open ContextualFamily.OpenAssignment (act actArgs)

variable {S T : Signature} {V W : Type} {d : V → MetaArity S} {e : W → MetaArity S}
  (F : DerivedSigMor S T)
  {Γ : Ctx S} {Γ' : Ctx T} (μ : VarMap F.sortMap Γ Γ') (a : OpenAssignment d e Γ)

/-- Each body has its own dependency prefix. -/
def mapOpen : OpenAssignment (F.mapDeclaration d) (F.mapDeclaration e) Γ' :=
  fun i => F.mapTerm e (liftVarMap F.sortMap μ (d i).1) (a i)

private theorem lift_weaken {Δ : Ctx S} {Δ' : Ctx T} (ν : VarMap F.sortMap Δ Δ') :
    ∀ (bs : Ctx S) {s : S.Srt} (i : Var Δ s),
    liftVarMap F.sortMap ν bs s (weakenVar (S := S) bs i) =
      weakenVar (S := T) (bs.map F.sortMap) (ν s i)
  | [],_,_ => rfl
  | _::bs,_,i => congrArg Var.succ (lift_weaken ν bs i)

private theorem weaken_compat {Δ : Ctx S} {Δ' : Ctx T} (ν : VarMap F.sortMap Δ Δ')
    (ρ : Sub (signature S e) Γ Δ) (ρ' : Sub (signature T (F.mapDeclaration e)) Γ' Δ')
    (compat : ∀ s i, ρ' (F.sortMap s) (μ s i) = F.mapTerm e ν (ρ s i))
    (bs : Ctx S) (s : S.Srt) (i : Var Γ s) :
    weakenSub (S := signature T (F.mapDeclaration e)) (bs.map F.sortMap) ρ'
        (F.sortMap s) (μ s i) =
      F.mapTerm e (liftVarMap F.sortMap ν bs) (weakenSub (S := signature S e) bs ρ s i) := by
  unfold weakenSub
  rw [compat,rename_mapTerm,mapTerm_rename]
  refine congrArg (fun u => F.mapTerm e u (ρ s i)) ?_
  funext t x
  rw [weakenVar_signature,weakenVar_signature,lift_weaken]

private theorem join_compat {Δ : Ctx S} {Δ' : Ctx T} (ν : VarMap F.sortMap Δ Δ')
    (ρ : Sub (signature S e) Γ Δ) (ρ' : Sub (signature T (F.mapDeclaration e)) Γ' Δ')
    (compat : ∀ s i, ρ' (F.sortMap s) (μ s i) = F.mapTerm e ν (ρ s i)) :
    ∀ (bs : Ctx S) (σ : Sub (signature S e) bs Δ)
      (σ' : Sub (signature T (F.mapDeclaration e)) (bs.map F.sortMap) Δ')
      (_ : ∀ s i, σ' (F.sortMap s) (mapVar F.sortMap s i) = F.mapTerm e ν (σ s i))
      (s : S.Srt) (i : Var (bs ++ Γ) s),
      joinSub σ' ρ' (F.sortMap s) (liftVarMap F.sortMap μ bs s i) =
        F.mapTerm e ν (joinSub σ ρ s i)
  | [],_,_,_,s,i => compat s i
  | b::bs,_,_,ok,_,.zero => ok b (Var.zero (Γ := bs))
  | _::bs,σ,σ',ok,s,.succ i =>
    join_compat ν ρ ρ' compat bs (fun _ x => σ _ (.succ x)) (fun _ x => σ' _ (.succ x))
      (fun _ x => ok _ (.succ x)) s i

private theorem cast_args {P : Signature} {V W : Type} {d : V → MetaArity P}
    {e : W → MetaArity P} {Γ Ξ Δ : Ctx P} (a : OpenAssignment d e Γ)
    (ρ : Sub (signature P e) Γ Δ) (σ : Sub (signature P e) Ξ Δ)
    {as bs : List (MetaArity P)} (eq : as = bs) (xs : Args (signature P d) as Ξ) :
    actArgs a ρ σ (castArgsArity (T := signature P d) eq xs) =
      castArgsArity (T := signature P e) eq (actArgs a ρ σ xs) := by
  subst eq
  rfl

mutual
/-- Transporting a filled occurrence equals filling the transported
occurrence. No injectivity of the sort interpretation is used. -/
theorem act_mapTerm :
    ∀ {Ξ : Ctx S} {Ξ' : Ctx T} (ξ : VarMap F.sortMap Ξ Ξ')
      {Δ : Ctx S} {Δ' : Ctx T} (ν : VarMap F.sortMap Δ Δ')
      (ρ : Sub (signature S e) Γ Δ) (ρ' : Sub (signature T (F.mapDeclaration e)) Γ' Δ')
      (σ : Sub (signature S e) Ξ Δ) (σ' : Sub (signature T (F.mapDeclaration e)) Ξ' Δ')
      (_ : ∀ s i, ρ' (F.sortMap s) (μ s i) = F.mapTerm e ν (ρ s i))
      (_ : ∀ s i, σ' (F.sortMap s) (ξ s i) = F.mapTerm e ν (σ s i))
      {s : S.Srt} (x : Term (signature S d) Ξ s),
      act (F.mapOpen μ a) ρ' σ' (F.mapTerm d ξ x) =
        F.mapTerm e ν (act a ρ σ x)
  | _,_,_,_,_,_,_,_,_,_,_,ok,_,.var i => ok _ i
  | _,_,ξ,_,_,ν,ρ,ρ',σ,σ',p,q,_,.op (.inl op) xs => by
    simp only [mapTerm,act]
    rw [OpenAssignment.act_fill, ← actArgs_mapArgs ξ ν ρ ρ' σ σ' p q xs]
    exact congrArg (fun vals => fill vals (relabel (F.mapDeclaration e) (F.template op)))
      (funext fun i => OpenAssignment.slot (F.mapOpen μ a) ρ' σ' _ i)
  | _,_,ξ,_,_,ν,ρ,ρ',σ,σ',p,q,_,.op (.inr (.mk i)) xs => by
    simp only [mapTerm,act]
    rw [cast_args,actArgs_mapArgs ξ ν ρ ρ' σ σ' p q xs]
    exact (F.mapTerm_bind e (liftVarMap F.sortMap μ (d i).1) ν _ _
      (join_compat F μ ν ρ ρ' p _ _ _ (F.argsToSub_mapArgs e ν (actArgs a ρ σ xs))) (a i)).symm

theorem actArgs_mapArgs :
    ∀ {Ξ : Ctx S} {Ξ' : Ctx T} (ξ : VarMap F.sortMap Ξ Ξ')
      {Δ : Ctx S} {Δ' : Ctx T} (ν : VarMap F.sortMap Δ Δ')
      (ρ : Sub (signature S e) Γ Δ) (ρ' : Sub (signature T (F.mapDeclaration e)) Γ' Δ')
      (σ : Sub (signature S e) Ξ Δ) (σ' : Sub (signature T (F.mapDeclaration e)) Ξ' Δ')
      (_ : ∀ s i, ρ' (F.sortMap s) (μ s i) = F.mapTerm e ν (ρ s i))
      (_ : ∀ s i, σ' (F.sortMap s) (ξ s i) = F.mapTerm e ν (σ s i))
      {as : List (MetaArity S)} (xs : Args (signature S d) as Ξ),
      actArgs (F.mapOpen μ a) ρ' σ' (F.mapArgs d ξ xs) =
        F.mapArgs e ν (actArgs a ρ σ xs)
  | _,_,_,_,_,_,_,_,_,_,_,_,_,.nil => rfl
  | _,_,ξ,_,_,ν,ρ,ρ',σ,σ',p,q,_,.cons (bs := bs) x xs =>
    congrArg₂ Args.cons
      (act_mapTerm (liftVarMap F.sortMap ξ bs) (liftVarMap F.sortMap ν bs)
        (weakenSub (S := signature S e) bs ρ)
        (weakenSub (S := signature T (F.mapDeclaration e)) (bs.map F.sortMap) ρ')
        (liftSub σ bs) (liftSub σ' (bs.map F.sortMap))
        (weaken_compat F μ ν ρ ρ' p bs) (F.liftSub_compat e ξ ν σ σ' q bs) x)
      (actArgs_mapArgs ξ ν ρ ρ' σ σ' p q xs)
end

#print axioms act_mapTerm
#print axioms actArgs_mapArgs

end Mettapedia.OSLF.Binding.DerivedSigMor
