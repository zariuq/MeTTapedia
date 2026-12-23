module

public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.PageEquality

/-!
# Terms that can be unfolded

`Layout.Same`: two terms are equal on the page, in every longer context, and have the same values. This is a
congruence (`Layout.same_congruence`). A term is `Unfolded` if it is the same as a normal term, and an operation
`Unfolds` if it gives such a term when its arguments are such terms. Primitive operations do.

`Layout.unfolded_fill`: if all operations of a clause's term unfold, and what is supplied for its unknowns is normal,
then the instance is the same as a normal term.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
open Mettapedia.Languages.MM0.Kernel hiding Theory
open Mettapedia.Languages.MM0.Kernel.Preterm
open Mettapedia.Languages.MM0.GSLTPresentation
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualAssignment (joinSub weakenSub)
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open GuardedPremises (Query Facts)
open FamilyFormation (equation equations Equality)

/-! ## Renaming what is supplied -/

section
variable {S : Signature} {A B : Type} {d : A → MetaArity S} {e : B → MetaArity S} {Γ Γ' : Ctx S}
  (a : OpenAssignment d e Γ) (ρ : Ren S Γ Γ')

theorem joinSub_liftRen {T : Signature} {Γ Γ' Δ : Ctx T} (ρ : Ren T Γ Γ') (τ : Sub T Γ' Δ) : ∀ (bs : List T.Srt)
    (xs : Sub T bs Δ) (s : T.Srt) (v : Var (bs ++ Γ) s),
      joinSub xs τ s (liftRen ρ bs s v) = joinSub xs (fun s v => τ s (ρ s v)) s v
  | [], _, _, _ => rfl
  | _ :: _, _, _, .zero => rfl
  | _ :: bs, _, s, .succ v => joinSub_liftRen ρ τ bs _ s v

mutual
/-- Renaming the variables of what is supplied, or giving the renamed variables. -/
theorem act_ambient : ∀ {Ξ Δ : Ctx S} {s : S.Srt} (τ : Sub (ContextualFamily.signature S e) Γ' Δ)
    (σ : Sub (ContextualFamily.signature S e) Ξ Δ) (x : Term (ContextualFamily.signature S d) Ξ s),
    OpenAssignment.act (fun i => rename (S := ContextualFamily.signature S e) (liftRen ρ (d i).1) (a i)) τ σ x =
      OpenAssignment.act a (fun s v => τ s (ρ s v)) σ x
  | _, _, _, _, _, .var _ => rfl
  | _, _, _, τ, σ, .op (.inl o) xs => congrArg (Term.op (S := ContextualFamily.signature S e) (.inl o))
    (actArgs_ambient τ σ xs)
  | _, _, _, τ, σ, .op (.inr (.mk i)) xs => by
    refine (bind_rename (S := ContextualFamily.signature S e) _ _ (a i)).trans ?_
    rw [actArgs_ambient τ σ xs]
    exact congrArg (fun σ => bind (S := ContextualFamily.signature S e) σ (a i)) (funext fun s => funext fun v =>
      joinSub_liftRen (T := ContextualFamily.signature S e) ρ τ (d i).1 _ s v)

theorem actArgs_ambient : ∀ {as : List (MetaArity S)} {Ξ Δ : Ctx S} (τ : Sub (ContextualFamily.signature S e) Γ' Δ)
    (σ : Sub (ContextualFamily.signature S e) Ξ Δ) (xs : Args (ContextualFamily.signature S d) as Ξ),
    OpenAssignment.actArgs (fun i => rename (S := ContextualFamily.signature S e) (liftRen ρ (d i).1) (a i)) τ σ xs =
      OpenAssignment.actArgs a (fun s v => τ s (ρ s v)) σ xs
  | _, _, _, _, _, .nil => rfl
  | _, _, _, τ, σ, .cons (bs := bs) x xs => congrArg₂ Args.cons
    (act_ambient (weakenSub (S := ContextualFamily.signature S e) bs τ) (liftSub σ bs) x) (actArgs_ambient τ σ xs)
end
end

/-! ## Arguments -/

section
variable {S : Signature} {P : {Γ : List S.Srt} → {s : S.Srt} → Term S Γ s → Prop}

theorem each_cast {as bs : List (List S.Srt × S.Srt)} (h : as = bs) {Γ : List S.Srt} (xs : Args S as Γ) :
    EachArgument P (castArgsArity (T := S) h xs) ↔ EachArgument P xs := by subst h; exact Iff.rfl

theorem each_argsToSub {Γ : List S.Srt} : ∀ {bs : List S.Srt} (xs : Args S (bs.map fun b => ([], b)) Γ),
    EachArgument P xs → ∀ s v, P (argsToSub xs s v)
  | [], .nil, _, _, v => nomatch v
  | _ :: _, .cons _ _, each, _, .zero => each.1
  | _ :: _, .cons _ xs, each, s, .succ v => each_argsToSub xs each.2 s v

theorem each_joinSub {Γ Δ : List S.Srt} {τ : Sub S Γ Δ} (old : ∀ s v, P (τ s v)) : ∀ {bs : List S.Srt}
    {xs : Sub S bs Δ}, (∀ s v, P (xs s v)) → ∀ s v, P (joinSub xs τ s v)
  | [], _, _, s, v => old s v
  | _ :: _, _, new, _, .zero => new _ .zero
  | _ :: _, _, new, s, .succ v => each_joinSub old (fun s v => new s (.succ v)) s v

/-- Related arguments have a property that holds of the second ones. -/
theorem pair_exists {R : {Γ : Ctx S} → {s : S.Srt} → Term S Γ s → Term S Γ s → Prop} :
    ∀ {as : List (List S.Srt × S.Srt)} {Γ : Ctx S} (xs : Args S as Γ),
      EachArgument (fun t => ∃ u, R t u ∧ P u) xs → ∃ ys, EachPair R xs ys ∧ EachArgument P ys
  | _, _, .nil, _ => ⟨.nil, trivial, trivial⟩
  | _, _, .cons _ xs, each => by
    obtain ⟨y, related, good⟩ := each.1
    obtain ⟨ys, all, goods⟩ := pair_exists xs each.2
    exact ⟨.cons y ys, ⟨related, all⟩, good, goods⟩
end

/-! ## Equal on the page, with equal values -/

section
variable {H : Sorts} {V W : Type} {signature : TermSignature} (defs : List (Nat × Definition.Body))
  {cs : List (Scheme H Constructor)} (L : Layout signature cs V) {e : W → List Nat × Nat}
  (D : Query Judged (L.names e) → Prop)

/-- **Two terms are equal on the page**, in every longer context, and have the same values. -/
structure Layout.Same {Ω : List (Ty H V)} {a : Ty H V} (p q : Tm (L.names e) Ω a) : Prop where
  derived : ∀ {Ω' : List (Ty H V)} (ρ : Ren (ParametricSource.ParameterTerms (Terms cs) (L.names e)) Ω Ω')
    (hs : Facts Judged (L.names e) Ω'), D ⟨Ω', hs, equation (js := coreJudgments)
      (rename (S := ParametricSource.ParameterTerms (Terms cs) (L.names e)) ρ p)
      (rename (S := ParametricSource.ParameterTerms (Terms cs) (L.names e)) ρ q)⟩
  equal : ∀ (names : Names W) ν,
    value (withNames (d := (L.names e).arity) (L.algebra (symbolValue signature defs)) names) p ν =
      value (withNames (d := (L.names e).arity) (L.algebra (symbolValue signature defs)) names) q ν

variable {defs L D}

theorem Layout.Same.here {Ω : List (Ty H V)} {a : Ty H V} {p q : Tm (L.names e) Ω a} (h : L.Same defs D p q)
    (hs : Facts Judged (L.names e) Ω) : D ⟨Ω, hs, equation (js := coreJudgments) p q⟩ := by
  have := h.derived (fun _ v => v) hs
  rwa [rename_id, rename_id] at this

theorem Layout.same_places {Ω : List (Ty H V)} : ∀ {as : List (List (Ty H V) × Ty H V)}
    (xs ys : Args (ParametricSource.ParameterTerms (Terms cs) (L.names e)) as Ω),
    EachPair (S := ParametricSource.ParameterTerms (Terms cs) (L.names e)) (L.Same defs D) xs ys →
    (∀ {Ω' : List (Ty H V)} (ρ : Ren (ParametricSource.ParameterTerms (Terms cs) (L.names e)) Ω Ω')
      (hs : Facts Judged (L.names e) Ω'), ∀ q ∈ equations (js := coreJudgments) hs (renameArgs ρ xs) (renameArgs ρ ys),
        D q) ∧ ∀ (names : Names W) ν,
      values (withNames (d := (L.names e).arity) (L.algebra (symbolValue signature defs)) names) xs ν =
        values (withNames (d := (L.names e).arity) (L.algebra (symbolValue signature defs)) names) ys ν
  | _, .nil, .nil, _ => ⟨fun _ _ _ h => by simp [renameArgs, equations] at h, fun _ _ => rfl⟩
  | _, .cons x xs, .cons y ys, pairs => by
    have first : L.Same defs D x y := pairs.1
    obtain ⟨derived, equal⟩ := Layout.same_places xs ys pairs.2
    refine ⟨fun ρ hs q h => ?_, fun names ν => congrArg₂ List.cons (funext fun vs => first.equal names _)
      (equal names ν)⟩
    simp only [renameArgs, equations, List.mem_cons] at h
    rcases h with rfl | h
    · exact first.derived (liftRen ρ _) _
    · exact derived ρ hs q h

theorem Layout.same_congruence (equality : Equality (js := coreJudgments) D) :
    Congruence (S := ParametricSource.ParameterTerms (Terms cs) (L.names e)) (L.Same defs D) where
  refl _ := ⟨fun _ hs => equality.refl hs _, fun _ _ => rfl⟩
  symm h := ⟨fun ρ hs => equality.symm (h.derived ρ hs), fun names ν => (h.equal names ν).symm⟩
  trans h k := ⟨fun ρ hs => equality.trans (h.derived ρ hs) (k.derived ρ hs),
    fun names ν => (h.equal names ν).trans (k.equal names ν)⟩
  renamed := fun {_ _} ρ {_ t u} h => ⟨fun ρ' hs => by
      rw [rename_comp, rename_comp]
      exact h.derived _ hs,
    fun names ν => (value_rename _ ρ t ν).trans ((h.equal names _).trans (value_rename _ ρ u ν).symm)⟩
  operation := fun {_ _} o {xs ys} pairs => ⟨fun ρ hs => equality.congr o ((L.same_places xs ys pairs).1 ρ hs),
    fun names ν => congrArg (withNames (d := (L.names e).arity)
      (L.algebra (symbolValue signature defs)) names o) ((L.same_places xs ys pairs).2 names ν)⟩

variable (defs L D) in
/-- The definitions in the term can be unfolded on the page. -/
def Layout.Unfolded {Ω : List (Ty H V)} {a : Ty H V} (p : Tm (L.names e) Ω a) : Prop :=
  ∃ q, L.Same defs D p q ∧ L.Normal defs q

variable (equality : Equality (js := coreJudgments) D) {Ω Ω' : List (Ty H V)}
include equality

theorem Layout.unfolded_normal {a : Ty H V} {p : Tm (L.names e) Ω a} (h : L.Normal defs p) : L.Unfolded defs D p :=
  ⟨p, (L.same_congruence equality).refl p, h⟩

theorem Layout.unfolded_same {a : Ty H V} {p q : Tm (L.names e) Ω a} (same : L.Same defs D p q)
    (h : L.Unfolded defs D q) : L.Unfolded defs D p :=
  h.elim fun r hr => ⟨r, (L.same_congruence equality).trans same hr.1, hr.2⟩

theorem Layout.unfolded_bind {a : Ty H V} {p : Tm (L.names e) Ω a} (hp : L.Normal defs p)
    {σ : Sub (ParametricSource.ParameterTerms (Terms cs) (L.names e)) Ω Ω'} (each : ∀ a v, L.Unfolded defs D (σ a v)) :
    L.Unfolded defs D (bind σ p) := by
  choose τ hτ using each
  exact ⟨bind τ p, (L.same_congruence equality).bind (fun a v => (hτ a v).1) p, L.normal_bind hp fun a v => (hτ a v).2⟩

theorem Layout.unfolded_rename {a : Ty H V} {p : Tm (L.names e) Ω a} (hp : L.Unfolded defs D p)
    (ρ : Ren (ParametricSource.ParameterTerms (Terms cs) (L.names e)) Ω Ω') : L.Unfolded defs D (rename ρ p) :=
  hp.elim fun q hq => ⟨rename ρ q, (L.same_congruence equality).renamed ρ hq.1, L.normal_rename hq.2 ρ⟩

omit equality in
variable (defs L D) in
/-- The operation can be unfolded at all arguments that can be unfolded. -/
def Layout.Unfolds (f : Nat) : Prop := ∀ {s : Nat} (o : Operation signature s), o.symbol = f → ∀ {Ω : List (Ty H V)}
  (xs : Args (ParametricSource.ParameterTerms (Terms cs) (L.names e))
    ((ParametricSource.ParameterTerms (Terms cs) (L.names e)).arity (.inl (L.map.opMap o))) Ω),
  EachArgument (S := ParametricSource.ParameterTerms (Terms cs) (L.names e)) (L.Unfolded defs D) xs →
    L.Unfolded defs D (.op (.inl (L.map.opMap o)) xs)

theorem Layout.unfolds_primitive {f : Nat} (none : defs.lookup f = none) : L.Unfolds defs D f := by
  rintro s o rfl Ω xs each
  obtain ⟨ys, pairs, normal⟩ := pair_exists (S := ParametricSource.ParameterTerms (Terms cs) (L.names e)) xs each
  exact ⟨_, (L.same_congruence equality).operation _ pairs, L.normal_table o none ys normal⟩

omit equality in
theorem each_actArgs_cast {A B : Type} {S : Signature} {d : A → MetaArity S} {e : B → MetaArity S} {Γ Ξ Δ : Ctx S}
    {P : {Γ : List S.Srt} → {s : S.Srt} → Term (ContextualFamily.signature S e) Γ s → Prop}
    (a : OpenAssignment d e Γ) (ρ : Sub (ContextualFamily.signature S e) Γ Δ)
    (σ : Sub (ContextualFamily.signature S e) Ξ Δ) {as bs : List (List S.Srt × S.Srt)} (h : as = bs)
    (xs : Args (ContextualFamily.signature S d) as Ξ) :
    EachArgument (S := ContextualFamily.signature S e) P
        (OpenAssignment.actArgs a ρ σ (castArgsArity (T := ContextualFamily.signature S d) h xs)) ↔
      EachArgument (S := ContextualFamily.signature S e) P (OpenAssignment.actArgs a ρ σ xs) := by
  subst h
  exact Iff.rfl

theorem Layout.unfolded_lift {Ω Δ : List (Ty H V)} {σ : Sub (ParametricSource.ParameterTerms (Terms cs) (L.names e)) Ω Δ}
    (each : ∀ a v, L.Unfolded defs D (σ a v)) : ∀ (bs : List (Ty H V)) (a : Ty H V) (v : Var (bs ++ Ω) a),
      L.Unfolded defs D (liftSub (S := ParametricSource.ParameterTerms (Terms cs) (L.names e)) σ bs a v)
  | [], a, v => each a v
  | _ :: _, _, .zero => L.unfolded_normal equality (L.normal_variable _)
  | _ :: bs, a, .succ v => L.unfolded_rename equality (Layout.unfolded_lift each bs a v) _

mutual
/-- **A term of a clause can be unfolded**, with normal terms for its unknowns, if its operations can. -/
theorem Layout.unfolded_act {arguments : Context} (θ : Supply L arguments (L.names e) Ω)
    (normal : ∀ i, L.Normal defs (θ i)) : ∀ {Γ : List Nat} {s : Nat} (t : TableTerm signature (unknowns arguments) Γ s),
      UsesOnly (L.Unfolds defs D) t → ∀ {Ξ Δ : List (Ty H V)} (κ : VarMap L.map.sortMap Γ Ξ)
        (ρ : Sub (ParametricSource.ParameterTerms (Terms cs) (L.names e)) Ω Δ)
        (σ : Sub (ParametricSource.ParameterTerms (Terms cs) (L.names e)) Ξ Δ), (∀ a v, L.Unfolded defs D (ρ a v)) →
          (∀ a v, L.Unfolded defs D (σ a v)) → L.Unfolded defs D (OpenAssignment.act θ ρ σ (L.embed κ t))
  | _, _, .var v, _, _, _, κ, _, _, _, hσ => hσ _ (κ _ v)
  | _, _, .op (.inl o) xs, uses, _, _, κ, ρ, σ, hρ, hσ => uses.1 o rfl _
    ((each_actArgs_cast θ ρ σ _ _).mpr (Layout.unfolded_actArgs θ normal xs uses.2 κ ρ σ hρ hσ))
  | _, _, .op (.inr (.mk i)) xs, uses, _, _, κ, ρ, σ, hρ, hσ => L.unfolded_bind equality (normal i)
    (each_joinSub (S := ParametricSource.ParameterTerms (Terms cs) (L.names e)) hρ
      (each_argsToSub (S := ParametricSource.ParameterTerms (Terms cs) (L.names e)) _
        ((each_actArgs_cast θ ρ σ _ _).mpr (Layout.unfolded_actArgs θ normal xs uses κ ρ σ hρ hσ))))

theorem Layout.unfolded_actArgs {arguments : Context} (θ : Supply L arguments (L.names e) Ω)
    (normal : ∀ i, L.Normal defs (θ i)) : ∀ {as : List (List Nat × Nat)} {Γ : List Nat}
      (xs : Args (ContextualFamily.signature (tableSignature signature) (unknowns arguments)) as Γ),
      ArgumentsUseOnly (L.Unfolds defs D) xs → ∀ {Ξ Δ : List (Ty H V)} (κ : VarMap L.map.sortMap Γ Ξ)
        (ρ : Sub (ParametricSource.ParameterTerms (Terms cs) (L.names e)) Ω Δ)
        (σ : Sub (ParametricSource.ParameterTerms (Terms cs) (L.names e)) Ξ Δ), (∀ a v, L.Unfolded defs D (ρ a v)) →
          (∀ a v, L.Unfolded defs D (σ a v)) →
            EachArgument (S := ParametricSource.ParameterTerms (Terms cs) (L.names e)) (L.Unfolded defs D)
              (OpenAssignment.actArgs θ ρ σ (mapArgs (L.map.withFamily (unknowns arguments)) κ xs))
  | _, _, .nil, _, _, _, _, _, _, _, _ => trivial
  | _, _, .cons (bs := bs) x xs, uses, _, _, κ, ρ, σ, hρ, hσ =>
    ⟨Layout.unfolded_act θ normal x uses.1 (liftVarMap L.map.sortMap κ bs) _ _
      (fun a v => L.unfolded_rename equality (hρ a v) _) (L.unfolded_lift equality hσ _),
      Layout.unfolded_actArgs θ normal xs uses.2 κ ρ σ hρ hσ⟩
end

theorem Layout.unfolded_fill {arguments : Context} (θ : Supply L arguments (L.names e) Ω)
    (normal : ∀ i, L.Normal defs (θ i)) (ρ : (a : Ty H V) → Var Ω a → Var Ω' a) {Γ : List Nat}
    (κ : VarMap L.map.sortMap Γ Ω') {s : Nat} (t : TableTerm signature (unknowns arguments) Γ s)
    (uses : UsesOnly (L.Unfolds defs D) t) : L.Unfolded defs D (L.fill θ ρ κ t) :=
  L.unfolded_act equality θ normal t uses κ _ _ (fun _ _ => L.unfolded_normal equality (L.normal_variable _))
    fun _ _ => L.unfolded_normal equality (L.normal_variable _)
end

end Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
