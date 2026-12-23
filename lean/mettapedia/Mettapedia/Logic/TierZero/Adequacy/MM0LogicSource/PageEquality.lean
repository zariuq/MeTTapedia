module

public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Clauses
public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.ClauseValues

/-!
# Congruences and normal terms

A `Congruence` is an equivalence of terms that the operations and renaming respect. It is respected by substitution
too (`Congruence.bind`). The equality of a page is one.

A term of a page is `Normal` if it is the page's form of a term over primitive operations. Substituting normal terms
in a normal term gives a normal term (`Layout.normal_bind`).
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
open Mettapedia.OSLF.Binding.ContextualAssignment (joinSub)
open GuardedPremises (Query Facts)
open FamilyFormation (equation equations Equality)

/-! ## Congruences on terms -/

section
variable {S : Signature}

/-- Corresponding arguments are related. -/
def EachPair (R : {Γ : Ctx S} → {s : S.Srt} → Term S Γ s → Term S Γ s → Prop) :
    {as : List (List S.Srt × S.Srt)} → {Γ : Ctx S} → Args S as Γ → Args S as Γ → Prop
  | _, _, .nil, .nil => True
  | _, _, .cons x xs, .cons y ys => R x y ∧ EachPair R xs ys

/-- An equivalence that is respected by operations, below their binders, and by renaming. -/
structure Congruence (R : {Γ : Ctx S} → {s : S.Srt} → Term S Γ s → Term S Γ s → Prop) : Prop where
  refl : ∀ {Γ : Ctx S} {s : S.Srt} (t : Term S Γ s), R t t
  symm : ∀ {Γ : Ctx S} {s : S.Srt} {t u : Term S Γ s}, R t u → R u t
  trans : ∀ {Γ : Ctx S} {s : S.Srt} {t u v : Term S Γ s}, R t u → R u v → R t v
  renamed : ∀ {Γ Δ : Ctx S} (ρ : Ren S Γ Δ) {s : S.Srt} {t u : Term S Γ s}, R t u → R (rename ρ t) (rename ρ u)
  operation : ∀ {Γ : Ctx S} {s : S.Srt} (o : S.Op s) {xs ys : Args S (S.arity o) Γ}, EachPair R xs ys →
    R (.op o xs) (.op o ys)

variable {R : {Γ : Ctx S} → {s : S.Srt} → Term S Γ s → Term S Γ s → Prop}

theorem Congruence.lift (c : Congruence R) {Γ Δ : Ctx S} {σ τ : Sub S Γ Δ} (each : ∀ s v, R (σ s v) (τ s v)) :
    ∀ (bs : List S.Srt) (s : S.Srt) (v : Var (bs ++ Γ) s), R (liftSub σ bs s v) (liftSub τ bs s v)
  | [], s, v => each s v
  | _ :: _, _, .zero => c.refl _
  | _ :: bs, s, .succ v => c.renamed _ (c.lift each bs s v)

/-- **Substituting related terms gives related terms.** -/
theorem Congruence.bind (c : Congruence R) : ∀ {Γ Δ : Ctx S} {σ τ : Sub S Γ Δ}, (∀ s v, R (σ s v) (τ s v)) →
    ∀ {s : S.Srt} (t : Term S Γ s), R (Mettapedia.OSLF.Binding.bind σ t) (Mettapedia.OSLF.Binding.bind τ t) := by
  intro Γ Δ σ τ each s t
  revert Δ
  refine termInduction (S := S) (P := fun {Γ s} t => ∀ {Δ : Ctx S} {σ τ : Sub S Γ Δ}, (∀ s v, R (σ s v) (τ s v)) →
    R (Mettapedia.OSLF.Binding.bind σ t) (Mettapedia.OSLF.Binding.bind τ t)) (fun v _ _ _ each => each _ v)
    (fun {Γ s} o xs all Δ σ τ each => c.operation o ?_) t
  have below : ∀ {as : List (List S.Srt × S.Srt)} (xs : Args S as Γ), EachArgument (S := S)
      (fun {Γ s} t => ∀ {Δ : Ctx S} {σ τ : Sub S Γ Δ}, (∀ s v, R (σ s v) (τ s v)) →
        R (Mettapedia.OSLF.Binding.bind σ t) (Mettapedia.OSLF.Binding.bind τ t)) xs →
      EachPair R (bindArgs σ xs) (bindArgs τ xs) := by
    intro as xs
    induction as with
    | nil => cases xs; exact fun _ => trivial
    | cons a as ih =>
      cases xs with
      | cons x xs => exact fun all => ⟨all.1 (c.lift each _), ih xs all.2⟩
  exact below xs all
end

/-! ## Normal terms of a page -/

section
variable {H : Sorts} {V W : Type} {signature : TermSignature} {defs : List (Nat × Definition.Body)}
  {cs : List (Scheme H Constructor)} (L : Layout signature cs V) {e : W → List Nat × Nat}
  {Γ : List Nat} {Ω Ω' : List (Ty H V)}

/-- A primitive operation as an operation of the table. -/
def toTable {s : Nat} (o : Operation (primitives signature defs) s) : Operation signature s :=
  ⟨o.symbol, o.declaration, (primitives_iff.mp o.known).2, o.result⟩

variable (defs) in
/-- The primitive operations on the page. -/
def Layout.primitive : SigMor (tableSignature (primitives signature defs)) (Constructor.signature (Terms cs) V) where
  sortMap := L.map.sortMap
  opMap o := L.map.opMap (toTable o)
  carriesArity o := L.map.carriesArity (toTable o)

/-- A term over primitive operations, written on the page. -/
def Layout.normal (μ : VarMap L.map.sortMap Γ Ω) {s : Nat} (n : TableTerm (primitives signature defs) e Γ s) :
    Tm (L.names e) Ω (L.srt s) := mapTerm ((L.primitive defs).withFamily e) μ n

variable (defs) in
/-- The term is written over primitive operations, if its sort is one of the table. -/
def Layout.Normal {a : Ty H V} (p : Tm (L.names e) Ω a) : Prop :=
  ∀ (s : Nat) (same : a = L.srt s) (Γ : List Nat) (μ : VarMap L.map.sortMap Γ Ω), L.Reaches μ →
    ∃ n : TableTerm (primitives signature defs) e Γ s, L.normal μ n = same ▸ p

theorem Layout.normal_other {a : Ty H V} (other : ∀ s, a ≠ L.srt s) (p : Tm (L.names e) Ω a) : L.Normal defs p :=
  fun s same => absurd same (other s)

theorem Layout.normal_variable {a : Ty H V} (v : Var Ω a) : L.Normal defs (e := e) (.var v) := by
  rintro s rfl Γ μ reach
  obtain ⟨v', rfl⟩ := reach s v
  exact ⟨.var v', rfl⟩

/-- Normal terms for the variables of a normal term give a normal term. -/
theorem Layout.normal_bind {a : Ty H V} {p : Tm (L.names e) Ω a} (hp : L.Normal defs p)
    {σ : Sub (ParametricSource.ParameterTerms (Terms cs) (L.names e)) Ω Ω'} (hσ : ∀ a v, L.Normal defs (σ a v)) :
    L.Normal defs (bind σ p) := by
  rintro s rfl Γ' μ' reach'
  obtain ⟨Γ, μ, reach⟩ := L.reached Ω
  obtain ⟨n, rfl⟩ := hp s rfl Γ μ reach
  choose τ hτ using fun (r : Nat) (v : Var Γ r) => hσ _ (μ r v) r rfl Γ' μ' reach'
  exact ⟨bind (S := ContextualFamily.signature (tableSignature (primitives signature defs)) e) τ n,
    mapTerm_bind ((L.primitive defs).withFamily e) μ μ' τ σ (fun r v => (hτ r v).symm) n⟩

theorem Layout.normal_rename {a : Ty H V} {p : Tm (L.names e) Ω a} (hp : L.Normal defs p)
    (ρ : Ren (ParametricSource.ParameterTerms (Terms cs) (L.names e)) Ω Ω') : L.Normal defs (rename ρ p) := by
  rw [← bind_var_eq_rename]
  exact L.normal_bind hp fun _ v => L.normal_variable _

theorem Layout.normal_arguments : ∀ {as : List (List (Ty H V) × Ty H V)} {Ω : List (Ty H V)}
    (xs : Args (ParametricSource.ParameterTerms (Terms cs) (L.names e)) as Ω),
    EachArgument (S := ParametricSource.ParameterTerms (Terms cs) (L.names e)) (L.Normal defs) xs →
    ∀ (as' : List (List Nat × Nat)) (same : mapArities L.map.sortMap as' = as),
      ∀ (Γ : List Nat) (μ : VarMap L.map.sortMap Γ Ω), L.Reaches μ →
      ∃ ns : Args (ContextualFamily.signature (tableSignature (primitives signature defs)) e) as' Γ,
        castArgsArity (T := ParametricSource.ParameterTerms (Terms cs) (L.names e)) same
          (mapArgs ((L.primitive defs).withFamily e) μ ns) = xs
  | _, _, .nil, _, [], _, _, _, _ => ⟨.nil, rfl⟩
  | _, _, .nil, _, _ :: _, h, _, _, _ => by simp [mapArities] at h
  | _, _, .cons _ _, _, [], h, _, _, _ => by simp [mapArities] at h
  | _, _, .cons (bs := bs) (s := c) x xs, each, (bs', c') :: as', h, Γ, μ, reach => by
    have parts := h
    simp only [mapArities, mapArity, List.map_cons, List.cons.injEq, Prod.mk.injEq] at parts
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := parts
    obtain ⟨n, hn⟩ := each.1 c' rfl (bs' ++ Γ) (liftVarMap L.map.sortMap μ bs') (reach.under bs')
    obtain ⟨ns, hns⟩ := Layout.normal_arguments xs each.2 as' rfl Γ μ reach
    exact ⟨.cons n ns, congrArg₂ Args.cons hn hns⟩

/-- An operation that is primitive, applied to normal terms. -/
theorem Layout.normal_table {s : Nat} (o : Operation signature s) (none : defs.lookup o.symbol = none)
    (xs : Args (ParametricSource.ParameterTerms (Terms cs) (L.names e))
      ((ParametricSource.ParameterTerms (Terms cs) (L.names e)).arity (.inl (L.map.opMap o))) Ω)
    (each : EachArgument (S := ParametricSource.ParameterTerms (Terms cs) (L.names e)) (L.Normal defs) xs) :
    L.Normal defs (e := e) (.op (.inl (L.map.opMap o)) xs) := by
  intro s' same Γ μ reach
  obtain rfl := L.sorts same
  let o' : Operation (primitives signature defs) s := ⟨o.symbol, o.declaration, primitives_iff.mpr ⟨none, o.known⟩, o.result⟩
  obtain ⟨ns, hns⟩ := L.normal_arguments xs each _ (L.map.carriesArity o).symm Γ μ reach
  exact ⟨.op (.inl o') ns, congrArg (Term.op (S := ParametricSource.ParameterTerms (Terms cs) (L.names e))
    (.inl (L.map.opMap o))) hns⟩

/-- A name applied to normal terms. -/
theorem Layout.normal_name (i : W) (xs : Args (ParametricSource.ParameterTerms (Terms cs) (L.names e))
      ((ParametricSource.ParameterTerms (Terms cs) (L.names e)).arity (.inr (.mk i))) Ω)
    (each : EachArgument (S := ParametricSource.ParameterTerms (Terms cs) (L.names e)) (L.Normal defs) xs) :
    L.Normal defs (e := e) (.op (.inr (.mk i)) xs) := by
  intro s same Γ μ reach
  obtain rfl : (e i).2 = s := L.sorts same
  have flat : mapArities L.map.sortMap ((e i).1.map fun b => (([] : List Nat), b)) =
      ((L.names e).arity i).1.map (fun b => (([] : List (Ty H V)), b)) := by
    simp [Layout.names, mapArities, mapArity]
  obtain ⟨ns, hns⟩ := L.normal_arguments xs each _ flat Γ μ reach
  exact ⟨.op (.inr (.mk i)) ns, congrArg (Term.op (S := ParametricSource.ParameterTerms (Terms cs) (L.names e))
    (.inr (.mk i))) hns⟩
end

end Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
