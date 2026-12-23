module

public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Unfolding

/-!
# Terms with equal values are equal on the page

If a page has the definitions of a table, then every operation can be unfolded (`unfolds_all`), and so can
every term of the table (`unfolded_embed`) and every term of a clause with terms for its unknowns
(`unfolded_instance`). Two terms that can be unfolded and have the same values are equal on the page
(`same_of_values`): both are the same as normal terms, and normal terms with the same values are equal.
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
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts)
open FamilyFormation (equation Equality)

variable {H : Sorts} {V W : Type} {signature : TermSignature} {defs : List (Nat × Definition.Body)}
  {cs : List (Scheme H Constructor)} {L : Layout signature cs V} {e : W → List Nat × Nat}
  {D : Query Judged (L.names e) → Prop} {Ω Ω' : List (Ty H V)}

/-! ## Renaming the two sides of a definition -/

/-- What is supplied, with its variables renamed. -/
abbrev Supply.renamed {arguments : Context} {B : Frame (Constructor.signature (Terms cs) V)}
    (θ : Supply L arguments B Ω) (ρ : Ren (ParametricSource.ParameterTerms (Terms cs) B) Ω Ω') :
    Supply L arguments B Ω' :=
  fun i => rename (S := ParametricSource.ParameterTerms (Terms cs) B) (liftRen ρ _) (θ i)

theorem Layout.arguments_rename {B : Frame (Constructor.signature (Terms cs) V)} (arguments : Context)
    (ρ : Ren (ParametricSource.ParameterTerms (Terms cs) B) Ω Ω') : ∀ (us : List Nat)
      (θ : (i : Fin us.length) → Tm B ((nameArity arguments us i).1.map L.map.sortMap ++ Ω)
        (L.srt (nameArity arguments us i).2)),
      renameArgs (S := ParametricSource.ParameterTerms (Terms cs) B) ρ (L.arguments arguments us θ) =
        L.arguments arguments us fun i =>
          rename (S := ParametricSource.ParameterTerms (Terms cs) B) (liftRen ρ _) (θ i)
  | [], _ => rfl
  | _ :: us, θ => congrArg (Args.cons _) (Layout.arguments_rename arguments ρ us fun i => θ i.succ)

theorem Layout.applied_rename {B : Frame (Constructor.signature (Terms cs) V)} {s : Nat} (o : Operation signature s)
    (θ : Supply L o.declaration.arguments B Ω) (ρ : Ren (ParametricSource.ParameterTerms (Terms cs) B) Ω Ω') :
    rename (S := ParametricSource.ParameterTerms (Terms cs) B) ρ (L.applied o θ) = L.applied o (θ.renamed ρ) := by
  refine congrArg (Term.op (S := ParametricSource.ParameterTerms (Terms cs) B) (.inl (L.map.opMap o))) ?_
  rw [renameArgs_castArgsArity (T := ParametricSource.ParameterTerms (Terms cs) B)]
  exact congrArg _ (L.arguments_rename _ ρ _ θ)

theorem Layout.fill_rename {B : Frame (Constructor.signature (Terms cs) V)} {arguments : Context}
    (θ : Supply L arguments B Ω) (ρ : Ren (ParametricSource.ParameterTerms (Terms cs) B) Ω Ω') {s : Nat}
    (t : TableTerm signature (unknowns arguments) [] s) :
    rename (S := ParametricSource.ParameterTerms (Terms cs) B) ρ (L.fill θ (fun _ v => v) noVariables t) =
      L.fill (θ.renamed ρ) (fun _ v => v) noVariables t := by
  refine (OpenAssignment.rename_act θ _ _ ρ _).trans ?_
  refine Eq.trans ?_ (act_ambient θ ρ _ _ _).symm
  have embedded : L.embed (Ω := Ω') noVariables t =
      rename (S := ParametricSource.ParameterTerms (Terms cs) (L.names (unknowns arguments))) ρ
        (L.embed (Ω := Ω) noVariables t) :=
    (congrArg (fun κ => L.embed κ t) (funext fun _ => funext fun v => (nomatch v))).trans
      (rename_mapTerm (L.map.withFamily (unknowns arguments)) noVariables ρ t).symm
  rw [embedded, OpenAssignment.act_rename]
  rfl

/-! ## The definitions of a table -/

variable (defs L D) in
/-- The set of sequents is closed under equality and under the definitions of the table. -/
structure Defines (P : Specification signature) : Prop where
  equality : Equality (js := coreJudgments) D
  definition : ∀ c ∈ P.definitions, ∀ {Ω : List (Ty H V)} (hs : Facts Judged (L.names e) Ω)
    (θ : Supply L c.declaration.arguments (L.names e) Ω), D ⟨Ω, hs, equation (js := coreJudgments)
      (L.applied ⟨c.symbol, c.declaration, c.known, rfl⟩ θ) (L.fill θ (fun _ v => v) noVariables c.right)⟩
  states : ∀ c ∈ P.definitions, c.States defs
  every : ∀ f body, defs.lookup f = some body → ∃ c ∈ P.definitions, c.symbol = f
  defined : Defined signature defs

variable {P : Specification signature} (defines : Defines defs L D P)
include defines

theorem Defines.same {c : DefinitionClause signature} (mem : c ∈ P.definitions)
    (θ : Supply L c.declaration.arguments (L.names e) Ω) :
    L.Same defs D (L.applied ⟨c.symbol, c.declaration, c.known, rfl⟩ θ) (L.fill θ (fun _ v => v) noVariables c.right) where
  derived ρ hs := by
    rw [L.applied_rename, L.fill_rename]
    exact defines.definition c mem hs _
  equal names ν := definition_value L defines.defined (defines.states c mem) names θ ν

omit defines in
/-- Arguments of an operation as what is supplied for its regular variables. -/
theorem Layout.supply_exists {Q : {Ω : List (Ty H V)} → {a : Ty H V} → Tm (L.names e) Ω a → Prop} (arguments : Context) :
    ∀ (us : List Nat) (xs : Args (ParametricSource.ParameterTerms (Terms cs) (L.names e))
        (mapArities L.map.sortMap (us.map (argumentArity arguments))) Ω),
      EachArgument (S := ParametricSource.ParameterTerms (Terms cs) (L.names e)) Q xs →
      ∃ θ : (i : Fin us.length) → Tm (L.names e) ((nameArity arguments us i).1.map L.map.sortMap ++ Ω)
          (L.srt (nameArity arguments us i).2), L.arguments arguments us θ = xs ∧ ∀ i, Q (θ i)
  | [], .nil, _ => ⟨fun i => i.elim0, rfl, fun i => i.elim0⟩
  | _ :: us, .cons x xs, each => by
    obtain ⟨θ, eq, all⟩ := Layout.supply_exists arguments us xs each.2
    exact ⟨fun | ⟨0, _⟩ => x | ⟨i + 1, h⟩ => θ ⟨i, Nat.lt_of_succ_lt_succ h⟩, congrArg (Args.cons x) eq,
      fun | ⟨0, _⟩ => each.1 | ⟨i + 1, h⟩ => all ⟨i, Nat.lt_of_succ_lt_succ h⟩⟩

/-- **Every operation can be unfolded.** -/
theorem Defines.unfolds_all : ∀ f, L.Unfolds defs D f := by
  refine layered_induction defines.defined.layered fun f given => ?_
  cases found : defs.lookup f with
  | none => exact L.unfolds_primitive defines.equality found
  | some body =>
    rintro s o symbol Ω xs each
    obtain ⟨c, mem, rfl⟩ := defines.every f body found
    obtain ⟨body', found', _, uses⟩ := defines.states c mem
    obtain rfl : body = body' := Option.some.inj (found.symm.trans found')
    obtain ⟨g, d, known, rfl⟩ := o
    obtain rfl : g = c.symbol := symbol
    obtain rfl : d = c.declaration := Option.some.inj (known.symm.trans c.known)
    obtain ⟨ys, pairs, normal⟩ := pair_exists (S := ParametricSource.ParameterTerms (Terms cs) (L.names e)) xs each
    refine L.unfolded_same defines.equality ((L.same_congruence defines.equality).operation _ pairs) ?_
    let ys' := castArgsArity (T := ParametricSource.ParameterTerms (Terms cs) (L.names e))
      (L.map.carriesArity ⟨c.symbol, c.declaration, known, rfl⟩) ys
    obtain ⟨θ, eq, all⟩ := L.supply_exists (Q := L.Normal defs) c.declaration.arguments _ ys' ((each_cast _ _).mpr normal)
    have applied : L.applied ⟨c.symbol, c.declaration, c.known, rfl⟩ θ =
        .op (.inl (L.map.opMap ⟨c.symbol, c.declaration, known, rfl⟩)) ys := by
      refine congrArg (Term.op (S := ParametricSource.ParameterTerms (Terms cs) (L.names e)) _) ?_
      rw [eq]
      exact (castArgsArity_trans _ _ ys).trans (castArgsArity_self _ ys)
    rw [← applied]
    exact L.unfolded_same defines.equality (defines.same mem θ) (L.unfolded_fill defines.equality θ all _ _ c.right
      (uses _ (fun g none => L.unfolds_primitive defines.equality none) (given body found)))

/-! ## Terms that can be unfolded -/

omit defines in
theorem usesOnly_all {W : Type} {e : W → List Nat × Nat} {P : Nat → Prop} (all : ∀ f, P f) : ∀ {Γ : List Nat} {s : Nat}
    (t : TableTerm signature e Γ s), UsesOnly P t := by
  intro Γ s t
  have places : ∀ {Γ : List Nat} {as : List (List Nat × Nat)}
      (xs : Args (ContextualFamily.signature (tableSignature signature) e) as Γ),
      EachArgument (S := ContextualFamily.signature (tableSignature signature) e) (fun t => UsesOnly P t) xs →
        ArgumentsUseOnly P xs := by
    intro Γ as
    induction as with
    | nil => exact fun xs _ => match xs with | .nil => trivial
    | cons a as ih => exact fun xs each => match xs, each with | .cons _ xs, each => ⟨each.1, ih xs each.2⟩
  refine termInduction (S := ContextualFamily.signature (tableSignature signature) e) (P := fun t => UsesOnly P t)
    (fun _ => trivial) (fun {_ _} o xs each => ?_) t
  match o, xs, each with
  | .inl o, xs, each => exact ⟨all _, places xs each⟩
  | .inr _, xs, each => exact places xs each

/-- **A term of a clause, with terms for its unknowns, can be unfolded.** -/
theorem Defines.unfolded_instance {arguments : Context} (θ : Supply L arguments (L.names e) Ω)
    (normal : ∀ i, L.Normal defs (θ i)) (ρ : (a : Ty H V) → Var Ω a → Var Ω' a) {Γ : List Nat}
    (κ : VarMap L.map.sortMap Γ Ω') {s : Nat} (t : TableTerm signature (unknowns arguments) Γ s) :
    L.Unfolded defs D (L.fill θ ρ κ t) :=
  L.unfolded_fill defines.equality θ normal ρ κ t (usesOnly_all defines.unfolds_all t)

omit defines in
theorem Layout.each_embed {Q : {Ω : List (Ty H V)} → {a : Ty H V} → Tm (L.names e) Ω a → Prop} :
    ∀ {as : List (List Nat × Nat)} {Γ : List Nat}
      (xs : Args (ContextualFamily.signature (tableSignature signature) e) as Γ),
      EachArgument (S := ContextualFamily.signature (tableSignature signature) e)
        (fun {Γ s} t => ∀ {Ω : List (Ty H V)} (κ : VarMap L.map.sortMap Γ Ω), Q (L.embed (s := s) κ t)) xs →
      ∀ {Ω : List (Ty H V)} (κ : VarMap L.map.sortMap Γ Ω),
        EachArgument (S := ParametricSource.ParameterTerms (Terms cs) (L.names e)) Q
          (mapArgs (L.map.withFamily e) κ xs)
  | _, _, .nil, _, _, _ => trivial
  | _, _, .cons (bs := bs) _ xs, each, _, κ =>
    ⟨each.1 (liftVarMap L.map.sortMap κ bs), Layout.each_embed xs each.2 κ⟩

/-- **A term of the table can be unfolded.** -/
theorem Defines.unfolded_embed {Γ : List Nat} {s : Nat} (t : TableTerm signature e Γ s) {Ω : List (Ty H V)}
    (κ : VarMap L.map.sortMap Γ Ω) : L.Unfolded defs D (L.embed κ t) := by
  revert Ω
  refine termInduction (S := ContextualFamily.signature (tableSignature signature) e)
    (P := fun {Γ s} t => ∀ {Ω : List (Ty H V)} (κ : VarMap L.map.sortMap Γ Ω), L.Unfolded defs D (L.embed (s := s) κ t))
    (fun v _ κ => L.unfolded_normal defines.equality (L.normal_variable (κ _ v))) (fun {_ _} o xs each _ κ => ?_) t
  match o, xs, each with
  | .inl o, xs, each => exact defines.unfolds_all _ o rfl _ ((each_cast _ _).mpr (L.each_embed xs each κ))
  | .inr (.mk i), xs, each =>
    obtain ⟨ys, pairs, normal⟩ := pair_exists (S := ParametricSource.ParameterTerms (Terms cs) (L.names e)) _
      ((each_cast (S := ParametricSource.ParameterTerms (Terms cs) (L.names e))
        ((L.map.withFamily e).carriesArity (.inr (.mk i))).symm _).mpr (L.each_embed xs each κ))
    exact ⟨_, (L.same_congruence defines.equality).operation (.inr (.mk i)) pairs, L.normal_name i ys normal⟩

/-! ## Equal values -/

omit defines in
/-- The variables of a page at sorts of the table, with values for them. -/
theorem Layout.canonical (L : Layout signature cs V) : ∀ Ω : List (Ty H V), ∃ (Γ : List Nat) (μ : VarMap L.map.sortMap Γ Ω),
    L.Reaches μ ∧ ∀ ν₀ : Valuation Γ, ∃ ν : Valuation Ω, ∀ s v, ν (L.srt s) (μ s v) = ν₀ s v
  | [] => ⟨[], fun _ v => (nomatch v), fun _ v => (nomatch v), fun _ => ⟨fun _ v => (nomatch v), fun _ v => (nomatch v)⟩⟩
  | a :: Ω => by
    obtain ⟨Γ, μ, reach, values⟩ := Layout.canonical L Ω
    by_cases table : ∃ s, a = L.srt s
    · obtain ⟨s, rfl⟩ := table
      refine ⟨[s] ++ Γ, liftVarMap L.map.sortMap μ [s], reach.under [s], fun ν₀ => ?_⟩
      obtain ⟨ν, hν⟩ := values fun s v => ν₀ s (.succ v)
      refine ⟨MM0LogicSource.under [L.srt s] (fun _ => ν₀ s .zero) ν, fun s' v => ?_⟩
      cases v with
      | zero => rfl
      | succ v => exact hν s' v
    · refine ⟨Γ, _, reach.skip fun s same => table ⟨s, same⟩, fun ν₀ => ?_⟩
      obtain ⟨ν, hν⟩ := values ν₀
      exact ⟨MM0LogicSource.under [a] (fun _ => junk) ν, hν⟩

omit defines in
theorem levels_exist : ∀ Γ : List Nat, ∃ (ν : Valuation Γ) (n : Nat), Levels ν n
  | [] => ⟨fun _ v => (nomatch v), 0, fun _ v => (nomatch v), fun _ v => (nomatch v), fun _ v => (nomatch v),
      fun _ v => (nomatch v)⟩
  | b :: Γ => by
    obtain ⟨ν, n, levels⟩ := levels_exist Γ
    refine ⟨under [b] (fun _ => level n) ν, _, levels.under [b] fun j hj => ?_⟩
    obtain rfl : j = 0 := by simpa using hj
    rfl

omit defines in
theorem Layout.value_normal (names : Names W) {Γ : List Nat} (μ : VarMap L.map.sortMap Γ Ω) {s : Nat}
    (n : TableTerm (primitives signature defs) e Γ s) (ν : Valuation Ω) :
    value (withNames (d := (L.names e).arity) (L.algebra (symbolValue signature defs)) names) (L.normal μ n) ν =
      value (withNames (tableAlgebra (symbolValue signature defs)) names) n fun s v => ν (L.srt s) (μ s v) :=
  value_mapTerm ((L.primitive defs).withFamily e) (fun {s} o gs => match s, o with
    | _, .inl o => L.algebra_image (symbolValue signature defs) (toTable o) gs
    | _, .inr (.mk _) => rfl) μ n ν

/-- **Two terms with the same values are equal on the page**, if their definitions can be unfolded. -/
theorem Defines.same_of_values {code : W → Nat} (apart : ∀ i j, code i = code j → i = j) {s : Nat}
    {p q : Tm (L.names e) Ω (L.srt s)} (hp : L.Unfolded defs D p) (hq : L.Unfolded defs D q)
    (same : ∀ (names : Names W) ν,
      value (withNames (d := (L.names e).arity) (L.algebra (symbolValue signature defs)) names) p ν =
        value (withNames (d := (L.names e).arity) (L.algebra (symbolValue signature defs)) names) q ν) :
    L.Same defs D p q := by
  obtain ⟨p', hpp, hp'⟩ := hp
  obtain ⟨q', hqq, hq'⟩ := hq
  obtain ⟨Γ, μ, reach, values⟩ := L.canonical Ω
  obtain ⟨n, hn⟩ := hp' s rfl Γ μ reach
  obtain ⟨n', hn'⟩ := hq' s rfl Γ μ reach
  have hn : L.normal μ n = p' := hn
  have hn' : L.normal μ n' = q' := hn'
  subst hn hn'
  obtain ⟨ν₀, k, levels⟩ := levels_exist Γ
  obtain ⟨ν, hν⟩ := values ν₀
  have equal := ((hpp.equal (distinctNames code) ν).symm.trans (same _ ν)).trans (hqq.equal (distinctNames code) ν)
  rw [L.value_normal, L.value_normal, show (fun s v => ν (L.srt s) (μ s v)) = ν₀ from funext fun s => funext (hν s)] at equal
  obtain rfl : n = n' := value_injective apart n n' rfl levels (congrFun equal k)
  exact (L.same_congruence defines.equality).trans hpp ((L.same_congruence defines.equality).symm hqq)

end Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
