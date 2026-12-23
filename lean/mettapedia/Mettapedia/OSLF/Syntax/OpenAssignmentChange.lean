module

public import Mettapedia.GSLT.Compilation.Correctness.FamilyReadings
public import Mettapedia.OSLF.Syntax.OpenAssignment
public import Mettapedia.OSLF.Syntax.DerivedSignatureMorphismStrict

/-!
# Values of unknowns, moved and read elsewhere

How a term of an inference is read once sorts and values are supplied: when the values are moved along a
substitution of the caller's context, when there are further unknowns, and when the variables of the term
are renamed first.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.ContextualFamily.OpenAssignment

open ContextualAssignment (joinSub weakenSub weakenSub_comp weakenSub_nil joinSub_liftSub)

section
variable {S : Signature} {V W : Type} {d : V → MetaArity S} {e : W → MetaArity S}

/-! ## Values after a substitution of the caller's context -/

/-- The same values after a substitution of the caller's context. -/
def push {Γ Δ : Ctx S} (δ : Sub (signature S e) Γ Δ) (a : OpenAssignment d e Γ) : OpenAssignment d e Δ :=
  fun i => bind (liftSub δ (d i).1) (a i)

mutual
theorem act_push {Γ Δ : Ctx S} (δ : Sub (signature S e) Γ Δ) (a : OpenAssignment d e Γ) :
    ∀ {Ξ Θ : Ctx S} {s : S.Srt} (ρ : Sub (signature S e) Δ Θ) (κ : Sub (signature S e) Ξ Θ)
      (x : Term (signature S d) Ξ s),
      act (push δ a) ρ κ x = act a (fun s v => bind ρ (δ s v)) κ x
  | _, _, _, _, _, .var _ => rfl
  | _, _, _, ρ, κ, .op (.inl o) xs => congrArg (Term.op (S := signature S e) (.inl o)) (actArgs_push δ a ρ κ xs)
  | _, _, _, ρ, κ, .op (.inr (.mk i)) xs => by
      simp only [act, push]
      rw [actArgs_push δ a ρ κ xs, bind_comp, joinSub_liftSub]

theorem actArgs_push {Γ Δ : Ctx S} (δ : Sub (signature S e) Γ Δ) (a : OpenAssignment d e Γ) :
    ∀ {as : List (MetaArity S)} {Ξ Θ : Ctx S} (ρ : Sub (signature S e) Δ Θ) (κ : Sub (signature S e) Ξ Θ)
      (xs : Args (signature S d) as Ξ),
      actArgs (push δ a) ρ κ xs = actArgs a (fun s v => bind ρ (δ s v)) κ xs
  | _, _, _, _, _, .nil => rfl
  | _, _, _, ρ, κ, .cons (bs := bs) x xs => by
      simp only [actArgs]
      rw [act_push δ a _ _ x, actArgs_push δ a ρ κ xs, weakenSub_comp]
end
end

/-! ## Further unknowns -/

section
variable {S : Signature} {V W X : Type} {e : W → MetaArity S} {l : X → MetaArity S} (f : V → W)

mutual
/-- A term over some of the unknowns, read over all of them. -/
def along : {Ξ : Ctx S} → {s : S.Srt} → Term (signature S fun i => e (f i)) Ξ s → Term (signature S e) Ξ s
  | _, _, .var v => .var v
  | _, _, .op (.inl o) xs => .op (.inl o) (alongArgs xs)
  | _, _, .op (.inr (.mk i)) xs => .op (.inr (.mk (f i))) (alongArgs xs)

def alongArgs : {as : List (MetaArity S)} → {Ξ : Ctx S} → Args (signature S fun i => e (f i)) as Ξ →
    Args (signature S e) as Ξ
  | _, _, .nil => .nil
  | _, _, .cons x xs => .cons (along x) (alongArgs xs)
end

mutual
theorem act_along {Γ : Ctx S} (a : OpenAssignment e l Γ) :
    ∀ {Ξ Θ : Ctx S} {s : S.Srt} (ρ : Sub (signature S l) Γ Θ) (κ : Sub (signature S l) Ξ Θ)
      (x : Term (signature S fun i => e (f i)) Ξ s),
      act a ρ κ (along f x) = act (d := fun i => e (f i)) (fun i => a (f i)) ρ κ x
  | _, _, _, _, _, .var _ => rfl
  | _, _, _, ρ, κ, .op (.inl o) xs => congrArg (Term.op (S := signature S l) (.inl o)) (actArgs_along a ρ κ xs)
  | _, _, _, ρ, κ, .op (.inr (.mk i)) xs =>
      congrArg (fun ys => bind (joinSub (argsToSub ys) ρ) (a (f i))) (actArgs_along a ρ κ xs)

theorem actArgs_along {Γ : Ctx S} (a : OpenAssignment e l Γ) :
    ∀ {as : List (MetaArity S)} {Ξ Θ : Ctx S} (ρ : Sub (signature S l) Γ Θ) (κ : Sub (signature S l) Ξ Θ)
      (xs : Args (signature S fun i => e (f i)) as Ξ),
      actArgs a ρ κ (alongArgs f xs) = actArgs (d := fun i => e (f i)) (fun i => a (f i)) ρ κ xs
  | _, _, _, _, _, .nil => rfl
  | _, _, _, ρ, κ, .cons (bs := bs) x xs =>
      congrArg₂ Args.cons (act_along a (weakenSub (S := signature S l) bs ρ) (liftSub κ bs) x)
        (actArgs_along a ρ κ xs)
end

theorem alongArgs_cast {as bs : List (MetaArity S)} (h : as = bs) {Ξ : Ctx S}
    (xs : Args (signature S fun i => e (f i)) as Ξ) :
    alongArgs f (castArgsArity (T := signature S fun i => e (f i)) h xs) =
      castArgsArity (T := signature S e) h (alongArgs f xs) := by
  subst h; rfl
end

/-! ## Terms whose sorts were changed -/

section
variable {S T : Signature} {V W X : Type} {d : V → MetaArity S} {l : X → MetaArity T} (F : SigMor S T)

theorem actArgs_cast {e : W → MetaArity T} {Γ Ξ Δ : Ctx T} (a : OpenAssignment e l Γ)
    (ρ : Sub (signature T l) Γ Δ) (κ : Sub (signature T l) Ξ Δ)
    {as bs : List (MetaArity T)} (h : as = bs) (xs : Args (signature T e) as Ξ) :
    actArgs a ρ κ (castArgsArity (T := signature T e) h xs) =
      castArgsArity (T := signature T l) h (actArgs a ρ κ xs) := by
  subst h; rfl

theorem liftSub_agree {U : Signature} {A : Type} {Ξ : List A} {Ξ₁ Ξ₂ Δ : Ctx U} (g : A → U.Srt)
    {ν₁ : VarMap g Ξ Ξ₁} {ν₂ : VarMap g Ξ Ξ₂} {κ₁ : Sub U Ξ₁ Δ} {κ₂ : Sub U Ξ₂ Δ}
    (same : ∀ s v, κ₁ _ (ν₁ s v) = κ₂ _ (ν₂ s v)) :
    ∀ (bs : List A) (s : A) (v : Var (bs ++ Ξ) s),
      liftSub κ₁ (bs.map g) _ (liftVarMap g ν₁ bs s v) = liftSub κ₂ (bs.map g) _ (liftVarMap g ν₂ bs s v)
  | [], s, v => same s v
  | _ :: _, _, .zero => rfl
  | _ :: bs, s, .succ v => congrArg weaken (liftSub_agree g same bs s v)

mutual
/-- What a changed term becomes depends on its variables only through their values. -/
theorem act_agree {Γ : Ctx T} (a : OpenAssignment (F.toDerived.mapDeclaration d) l Γ) :
    ∀ {Ξ : Ctx S} {Ξ₁ Ξ₂ Δ : Ctx T} (ρ : Sub (signature T l) Γ Δ)
      (ν₁ : VarMap F.sortMap Ξ Ξ₁) (ν₂ : VarMap F.sortMap Ξ Ξ₂)
      (κ₁ : Sub (signature T l) Ξ₁ Δ) (κ₂ : Sub (signature T l) Ξ₂ Δ)
      (_ : ∀ s v, κ₁ _ (ν₁ s v) = κ₂ _ (ν₂ s v)) {s : S.Srt} (t : Term (signature S d) Ξ s),
      act a ρ κ₁ (mapTerm (F.withFamily d) ν₁ t) = act a ρ κ₂ (mapTerm (F.withFamily d) ν₂ t)
  | _, _, _, _, _, _, _, _, _, same, _, .var v => same _ v
  | _, _, _, _, ρ, ν₁, ν₂, κ₁, κ₂, same, _, .op (.inl o) xs => by
      refine congrArg (Term.op (S := signature T l) (.inl (F.opMap o))) ?_
      exact (actArgs_cast a ρ κ₁ _ _).trans ((congrArg _ (actArgs_agree a ρ ν₁ ν₂ κ₁ κ₂ same xs)).trans
        (actArgs_cast a ρ κ₂ _ _).symm)
  | _, _, _, _, ρ, ν₁, ν₂, κ₁, κ₂, same, _, .op (.inr (.mk i)) xs => by
      refine congrArg (fun ys => bind (joinSub (argsToSub ys) ρ) (a i)) ?_
      exact (actArgs_cast a ρ κ₁ _ _).trans ((congrArg _ (actArgs_agree a ρ ν₁ ν₂ κ₁ κ₂ same xs)).trans
        (actArgs_cast a ρ κ₂ _ _).symm)

theorem actArgs_agree {Γ : Ctx T} (a : OpenAssignment (F.toDerived.mapDeclaration d) l Γ) :
    ∀ {Ξ : Ctx S} {Ξ₁ Ξ₂ Δ : Ctx T} (ρ : Sub (signature T l) Γ Δ)
      (ν₁ : VarMap F.sortMap Ξ Ξ₁) (ν₂ : VarMap F.sortMap Ξ Ξ₂)
      (κ₁ : Sub (signature T l) Ξ₁ Δ) (κ₂ : Sub (signature T l) Ξ₂ Δ)
      (_ : ∀ s v, κ₁ _ (ν₁ s v) = κ₂ _ (ν₂ s v)) {as : List (MetaArity S)} (xs : Args (signature S d) as Ξ),
      actArgs a ρ κ₁ (mapArgs (F.withFamily d) ν₁ xs) = actArgs a ρ κ₂ (mapArgs (F.withFamily d) ν₂ xs)
  | _, _, _, _, _, _, _, _, _, _, _, .nil => rfl
  | _, _, _, _, ρ, ν₁, ν₂, κ₁, κ₂, same, _, .cons (bs := bs) x xs =>
      congrArg₂ Args.cons
        (act_agree a (weakenSub (S := signature T l) (bs.map F.sortMap) ρ) (liftVarMap F.sortMap ν₁ bs)
          (liftVarMap F.sortMap ν₂ bs) (liftSub κ₁ (bs.map F.sortMap)) (liftSub κ₂ (bs.map F.sortMap))
          (liftSub_agree (U := signature T l) F.sortMap same bs) x)
        (actArgs_agree a ρ ν₁ ν₂ κ₁ κ₂ same xs)
end

variable {e : W → MetaArity S} (f : V → W)

mutual
/-- Changing the sorts and reading over further unknowns can be done in either order. -/
theorem mapTerm_along : ∀ {Ξ : Ctx S} {Δ : Ctx T} (ν : VarMap F.sortMap Ξ Δ) {s : S.Srt}
    (t : Term (signature S fun i => e (f i)) Ξ s),
    mapTerm (F.withFamily e) ν (along f t) =
      along (e := F.toDerived.mapDeclaration e) f (mapTerm (F.withFamily fun i => e (f i)) ν t)
  | _, _, _, _, .var _ => rfl
  | _, _, ν, _, .op (.inl o) xs => by
      refine congrArg (Term.op (S := signature T (F.toDerived.mapDeclaration e)) (.inl (F.opMap o))) ?_
      exact (congrArg _ (mapArgs_along ν xs)).trans
        (alongArgs_cast (e := F.toDerived.mapDeclaration e) f (F.carriesArity o).symm _).symm
  | _, _, ν, _, .op (.inr (.mk i)) xs => by
      refine congrArg (Term.op (S := signature T (F.toDerived.mapDeclaration e)) (.inr (.mk (f i)))) ?_
      exact (congrArg _ (mapArgs_along ν xs)).trans
        (alongArgs_cast (e := F.toDerived.mapDeclaration e) f (mapFlatArity F.sortMap (e (f i)).1) _).symm

theorem mapArgs_along : ∀ {Ξ : Ctx S} {Δ : Ctx T} (ν : VarMap F.sortMap Ξ Δ) {as : List (MetaArity S)}
    (xs : Args (signature S fun i => e (f i)) as Ξ),
    mapArgs (F.withFamily e) ν (alongArgs f xs) =
      alongArgs (e := F.toDerived.mapDeclaration e) f (mapArgs (F.withFamily fun i => e (f i)) ν xs)
  | _, _, _, _, .nil => rfl
  | _, _, ν, _, .cons (bs := bs) x xs =>
      congrArg₂ Args.cons (mapTerm_along (liftVarMap F.sortMap ν bs) x) (mapArgs_along ν xs)
end

/-- The variables of a context, as arguments, once their sorts are changed. -/
theorem argsToSub_variables : ∀ (bs : Ctx S) {Δ : Ctx T} (ν : VarMap F.sortMap bs Δ)
    (g : Ren T (bs.map F.sortMap) Δ) (_ : ∀ s v, g _ (mapVar F.sortMap s v) = ν s v)
    (s : T.Srt) (v : Var (bs.map F.sortMap) s),
    argsToSub (castArgsArity (T := signature T (F.toDerived.mapDeclaration d)) (mapFlatArity F.sortMap bs)
      (mapArgs (F.withFamily d) ν (selfArgs (T := signature S d) bs))) s v =
        .var (S := signature T (F.toDerived.mapDeclaration d)) (g s v)
  | [], _, _, _, _, _, v => nomatch v
  | b :: bs, Δ, ν, g, same, s, v => by
      have rest := argsToSub_variables bs (fun s v => ν s (.succ v)) (fun s v => g s (.succ v))
        fun s v => same s (.succ v)
      have shape : castArgsArity (T := signature T (F.toDerived.mapDeclaration d))
          (mapFlatArity F.sortMap (b :: bs))
          (mapArgs (F.withFamily d) ν (selfArgs (T := signature S d) (b :: bs))) =
          Args.cons (S := signature T (F.toDerived.mapDeclaration d)) (bs := [])
            (.var (ν b .zero))
            (castArgsArity (T := signature T (F.toDerived.mapDeclaration d)) (mapFlatArity F.sortMap bs)
              (mapArgs (F.withFamily d) (fun s v => ν s (.succ v)) (selfArgs (T := signature S d) bs))) := by
        rw [← mapArgs_rename (F.withFamily d) ν (fun _ v => .succ v)]
        exact castArgsArity_cons (T := signature T (F.toDerived.mapDeclaration d)) (bs := []) rfl
          (mapFlatArity F.sortMap bs) _ _
      rw [shape]
      cases v with
      | zero => exact congrArg Term.var (same b .zero).symm
      | succ v => exact rest s v
end

end Mettapedia.OSLF.Binding.ContextualFamily.OpenAssignment
