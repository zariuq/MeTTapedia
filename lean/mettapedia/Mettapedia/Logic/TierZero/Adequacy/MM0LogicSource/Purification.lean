module

public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Operations
public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Injectivity

/-!
# Terms of a page as terms over primitive operations

What is supplied for an unknown of a page is an arbitrary term of the page. It can use defined operations and
the substitutions that every page has. `Layout.purified` gives a term with the same value over the primitive
terms of the table, for every term of the page at a sort of the table.

`termInduction` is induction over terms: a property of all terms holds if it holds of variables and passes from
the arguments of an operation to the result.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
open Mettapedia.Languages.MM0.Kernel
open Mettapedia.Languages.MM0.GSLTPresentation
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualAssignment (joinSub)

/-! ## Induction over terms -/

section
variable {S : Signature} (P : {Γ : List S.Srt} → {s : S.Srt} → Term S Γ s → Prop)

/-- Every argument of a list has a property. -/
def EachArgument : {as : List (List S.Srt × S.Srt)} → {Γ : List S.Srt} → Args S as Γ → Prop
  | _, _, .nil => True
  | _, _, .cons x xs => P x ∧ EachArgument xs

variable {P}

mutual
theorem termInduction (leaf : ∀ {Γ : List S.Srt} {s : S.Srt} (v : Var Γ s), P (.var v))
    (operation : ∀ {Γ : List S.Srt} {s : S.Srt} (o : S.Op s) (xs : Args S (S.arity o) Γ),
      EachArgument P xs → P (.op o xs)) : ∀ {Γ : List S.Srt} {s : S.Srt} (t : Term S Γ s), P t
  | _, _, .var v => leaf v
  | _, _, .op o xs => operation o xs (argumentsInduction leaf operation xs)

theorem argumentsInduction (leaf : ∀ {Γ : List S.Srt} {s : S.Srt} (v : Var Γ s), P (.var v))
    (operation : ∀ {Γ : List S.Srt} {s : S.Srt} (o : S.Op s) (xs : Args S (S.arity o) Γ),
      EachArgument P xs → P (.op o xs)) :
    ∀ {as : List (List S.Srt × S.Srt)} {Γ : List S.Srt} (xs : Args S as Γ), EachArgument P xs
  | _, _, .nil => trivial
  | _, _, .cons x xs => ⟨termInduction leaf operation x, argumentsInduction leaf operation xs⟩
end

/-- The argument at a place, with its values. -/
theorem argument_at {Γ : List S.Srt} : ∀ {as : List (List S.Srt × S.Srt)} (xs : Args S as Γ)
    {j : Nat} {a : List S.Srt × S.Srt}, as[j]? = some a → ∃ t : Term S (a.1 ++ Γ) a.2, ∀ (A : Algebra S) ν,
      (values A xs ν).getD j (fun _ => junk) = fun vs => value A t (under a.1 vs ν)
  | _, .nil, _, _, h => by simp at h
  | _, .cons x _, 0, _, h => by cases h; exact ⟨x, fun _ _ => rfl⟩
  | _, .cons _ xs, _ + 1, _, h => argument_at xs (by simpa using h)
end

/-! ## Operations of the table at terms -/

section
variable {W : Type} {e : W → List Nat × Nat} {signature : TermSignature} {defs : List (Nat × Definition.Body)}
  {Γ : List Nat}

/-- A term over the variables on which an argument may depend is an argument that can be represented. -/
theorem goodClosure_term {arguments : Context} {u s : Nat} {deps : Finset Nat}
    (known : arguments[u]? = some (.regular s deps))
    (t : TableTerm (primitives signature defs) e ((scopeOf arguments u).map (sortAt arguments) ++ Γ) s) :
    GoodClosure e signature defs arguments u s Γ fun names ν M =>
      value (withNames (tableAlgebra (symbolValue signature defs)) names) t
        (under _ (fun j => lookup ((scopeOf arguments u).getD j 0) M) ν) := by
  intro Δ ρ M good inside
  have hu := (mem_regularPositions_iff _ _).mpr ⟨s, deps, known⟩
  obtain ⟨xs, hxs⟩ := name_arguments_exist (e := e) (signature := primitives signature defs) (Γ := Δ)
    (sortAt arguments) (tableAlgebra (symbolValue signature defs)) (scopeOf arguments u)
    (fun y names ν => lookup y (M.map fun p => (p.1, p.2 names ν))) fun y hy =>
      good.at (bound_of_scope hy) (inside y (scopeOf_eq_needs hu ▸ hy))
  refine ⟨bind (joinSub (argsToSub xs) fun s v => .var (ρ s v)) t, fun names ν => ?_⟩
  refine (value_bind _ _ t ν).trans (congrArg (value _ t) ?_)
  refine Eq.trans (funext fun s => funext fun v => value_joinSub _ _ ν _ xs s v) ?_
  rw [hxs names ν]
  refine under_congr _ _ fun j hj => ?_
  have hj' : j < (scopeOf arguments u).length := by simpa using hj
  simp [List.getD_eq_getElem?_getD, hj']

/-- **An operation of the table at terms over primitive operations** has the value of such a term. -/
theorem represented_operation (defined : Defined signature defs) {s : Nat} (o : Operation signature s)
    (xs : Args (ContextualFamily.signature (tableSignature (primitives signature defs)) e)
      ((regularPositions o.declaration.arguments).map (argumentArity o.declaration.arguments)) Γ) :
    Represented e signature defs Γ s fun names ν => tableAlgebra (symbolValue signature defs) o
      (values (withNames (tableAlgebra (symbolValue signature defs)) names) xs ν) := by
  obtain ⟨f, d, known, rfl⟩ := o
  refine goodSymbols (e := e) defined f d known Γ (fun names ν => argumentClosures d.arguments
    (values (withNames (tableAlgebra (symbolValue signature defs)) names) xs ν)) fun u b at_u => ?_
  cases b with
  | bound s =>
    have outside : u ∉ regularPositions d.arguments := fun h => by
      obtain ⟨_, _, h⟩ := (mem_regularPositions_iff _ _).mp h
      exact absurd (at_u.symm.trans h) (by simp)
    intro Δ ρ M good inside
    obtain ⟨t, ht⟩ := good.at at_u (inside u (by simp [needs_bound at_u]))
    exact ⟨t, fun names ν => (ht names ν).trans (congrFun (ite_eq_right outside).symm _)⟩
  | regular s deps =>
    have hu := (mem_regularPositions_iff _ _).mpr ⟨s, deps, at_u⟩
    have place : ((regularPositions d.arguments).map (argumentArity d.arguments))[
        (regularPositions d.arguments).idxOf u]? = some (argumentArity d.arguments u) := by
      rw [List.getElem?_map, List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hu), List.getElem_idxOf]
      rfl
    obtain ⟨t, ht⟩ := argument_at xs place
    obtain rfl : sortAt d.arguments u = s := sortAt_of at_u
    intro Δ ρ M good inside
    obtain ⟨t', ht'⟩ := goodClosure_term at_u t Δ ρ M good inside
    refine ⟨t', fun names ν => (ht' names ν).trans ?_⟩
    simp only [argumentClosures, ite_eq_left hu, ht]
    rfl
end

/-! ## Terms of a page -/

/-- A variable behind a new one is the new one or an old one. -/
theorem var_cases {Srt : Type} {Γ : List Srt} {b a : Srt} (v : Var (b :: Γ) a) :
    (∃ h : b = a, v = h ▸ Var.zero) ∨ ∃ w : Var Γ a, v = .succ w := by
  cases v with
  | zero => exact .inl ⟨rfl, rfl⟩
  | succ w => exact .inr ⟨w, rfl⟩

section
variable {H : Sorts} {V W : Type} {signature : TermSignature} {defs : List (Nat × Definition.Body)}
  {cs : List (Scheme H Constructor)} (L : Layout signature cs V) {e : W → List Nat × Nat}
  {Γ : List Nat} {Ω : List (Ty H V)}

/-- Every variable of the page at a sort of the table is the image of a variable. -/
def Layout.Reaches (μ : VarMap L.map.sortMap Γ Ω) : Prop := ∀ s (v : Var Ω (L.srt s)), ∃ v', μ s v' = v

variable {L} in
theorem Layout.Reaches.under {μ : VarMap L.map.sortMap Γ Ω} (h : L.Reaches μ) :
    ∀ bs : List Nat, L.Reaches (liftVarMap L.map.sortMap μ bs)
  | [] => h
  | b :: bs => fun s v => by
    rcases var_cases (show Var (L.srt b :: (bs.map L.map.sortMap ++ Ω)) (L.srt s) from v) with ⟨same, eq⟩ | ⟨w, eq⟩
    · obtain rfl := L.sorts same
      exact ⟨.zero, eq.symm⟩
    · obtain ⟨w', hw⟩ := h.under bs s w
      exact ⟨.succ w', (congrArg Var.succ hw).trans eq.symm⟩

variable {L} in
/-- A variable at another sort does not matter. -/
theorem Layout.Reaches.skip {μ : VarMap L.map.sortMap Γ Ω} (h : L.Reaches μ) {a : Ty H V}
    (other : ∀ s, a ≠ L.srt s) : L.Reaches (Ω := a :: Ω) fun s v => .succ (μ s v) := fun s v => by
  rcases var_cases v with ⟨same, _⟩ | ⟨w, eq⟩
  · exact absurd same (other s)
  · obtain ⟨w', hw⟩ := h s w
    exact ⟨w', (congrArg Var.succ hw).trans eq.symm⟩

/-- The variables of a page at sorts of the table form a context of the table. -/
theorem Layout.reached : ∀ Ω : List (Ty H V), ∃ (Γ : List Nat) (μ : VarMap L.map.sortMap Γ Ω), L.Reaches μ
  | [] => ⟨[], fun _ v => (nomatch v), fun _ v => (nomatch v)⟩
  | a :: Ω => by
    obtain ⟨Γ, μ, h⟩ := Layout.reached Ω
    by_cases table : ∃ s, a = L.srt s
    · obtain ⟨s, rfl⟩ := table
      exact ⟨[s] ++ Γ, liftVarMap L.map.sortMap μ [s], h.under [s]⟩
    · exact ⟨Γ, _, h.skip fun s same => table ⟨s, same⟩⟩

variable (defs) in
/-- A term of the page has the value of a term over primitive operations, if its sort is one of the table. -/
def Layout.Pure {Ω : List (Ty H V)} {a : Ty H V} (p : Tm (L.names e) Ω a) : Prop :=
  ∀ (s : Nat), a = L.srt s → ∀ (Γ : List Nat) (μ : VarMap L.map.sortMap Γ Ω), L.Reaches μ →
    ∃ t : TableTerm (primitives signature defs) e Γ s, ∀ (names : Names W) ν,
      value (withNames (tableAlgebra (symbolValue signature defs)) names) t (fun s v => ν (L.srt s) (μ s v)) =
        value (withNames (d := (L.names e).arity) (L.algebra (symbolValue signature defs)) names) p ν

theorem Layout.pure_arguments : ∀ {as : List (List (Ty H V) × Ty H V)} {Ω : List (Ty H V)}
    (xs : Args (ParametricSource.ParameterTerms (Terms cs) (L.names e)) as Ω),
    EachArgument (S := ParametricSource.ParameterTerms (Terms cs) (L.names e)) (L.Pure defs) xs →
    ∀ as' : List (List Nat × Nat), as = mapArities L.map.sortMap as' →
      ∀ (Γ : List Nat) (μ : VarMap L.map.sortMap Γ Ω), L.Reaches μ →
      ∃ xs' : Args (ContextualFamily.signature (tableSignature (primitives signature defs)) e) as' Γ,
        ∀ (names : Names W) ν,
          values (withNames (tableAlgebra (symbolValue signature defs)) names) xs'
              (fun s v => ν (L.srt s) (μ s v)) =
            values (withNames (d := (L.names e).arity) (L.algebra (symbolValue signature defs)) names) xs ν
  | _, _, .nil, _, [], _, _, _, _ => ⟨.nil, fun _ _ => rfl⟩
  | _, _, .nil, _, _ :: _, h, _, _, _ => by simp [mapArities] at h
  | _, _, .cons _ _, _, [], h, _, _, _ => by simp [mapArities] at h
  | _, _, .cons (bs := bs) (s := c) x xs, each, (bs', c') :: as', h, Γ, μ, reach => by
    simp only [mapArities, mapArity, List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rest⟩ := h
    obtain ⟨x', hx⟩ := each.1 c' rfl (bs' ++ Γ) (liftVarMap L.map.sortMap μ bs') (reach.under bs')
    obtain ⟨xs', hxs⟩ := Layout.pure_arguments xs each.2 as' rest Γ μ reach
    refine ⟨.cons x' xs', fun names ν => congrArg₂ List.cons (funext fun vs => ?_) (hxs names ν)⟩
    refine Eq.trans (congrArg (value _ x') ?_) (hx names (MM0LogicSource.under _ vs ν))
    funext s v
    exact (under_liftVarMap L.map.sortMap μ ν bs' vs s v).symm

theorem Layout.pure_variable {a : Ty H V} (v : Var Ω a) : L.Pure defs (e := e) (.var v) := by
  rintro s rfl Γ μ reach
  obtain ⟨v', rfl⟩ := reach s v
  exact ⟨.var v', fun _ _ => rfl⟩

theorem Layout.pure_table (defined : Defined signature defs) {s : Nat} (o : Operation signature s)
    (xs : Args (ParametricSource.ParameterTerms (Terms cs) (L.names e))
      ((ParametricSource.ParameterTerms (Terms cs) (L.names e)).arity (.inl (L.map.opMap o))) Ω)
    (each : EachArgument (S := ParametricSource.ParameterTerms (Terms cs) (L.names e)) (L.Pure defs) xs) :
    L.Pure defs (e := e) (.op (.inl (L.map.opMap o)) xs) := by
  intro s' same Γ μ reach
  obtain rfl := L.sorts same
  obtain ⟨xs', hxs⟩ := L.pure_arguments xs each _ (L.map.carriesArity o) Γ μ reach
  obtain ⟨t, ht⟩ := represented_operation defined o xs'
  exact ⟨t, fun names ν => (ht names _).trans
    ((congrArg (tableAlgebra (symbolValue signature defs) o) (hxs names ν)).trans
      (L.algebra_image (symbolValue signature defs) o _).symm)⟩

theorem Layout.pure_substitution {a b : Ty H V}
    (o : (Constructor.signature (Terms cs) V).Op b)
    (other : ¬ ∃ s, ∃ o' : Operation signature s, (L.map.opMap o').1 = o.1)
    (g : Tm (L.names e) (a :: Ω) b) (x : Tm (L.names e) Ω a) (hg : L.Pure defs g) (hx : L.Pure defs x) :
    ∀ (s : Nat), b = L.srt s → ∀ (Γ : List Nat) (μ : VarMap L.map.sortMap Γ Ω), L.Reaches μ →
    ∃ t : TableTerm (primitives signature defs) e Γ s, ∀ (names : Names W) ν,
      value (withNames (tableAlgebra (symbolValue signature defs)) names) t (fun s v => ν (L.srt s) (μ s v)) =
        L.algebra (symbolValue signature defs) o
          (values (withNames (d := (L.names e).arity) (L.algebra (symbolValue signature defs)) names)
            (Args.cons (bs := [a]) g (.cons (bs := []) x .nil)) ν) := by
  intro s same Γ μ reach
  have read := fun (names : Names W) (ν : Valuation Ω) => L.algebra_other (symbolValue signature defs) o other
    (fun vs => value (withNames (d := (L.names e).arity) (L.algebra (symbolValue signature defs)) names) g
      (MM0LogicSource.under [a] vs ν))
    (fun vs => value (withNames (d := (L.names e).arity) (L.algebra (symbolValue signature defs)) names) x
      (MM0LogicSource.under [] vs ν))
  by_cases table : ∃ s', a = L.srt s'
  · obtain ⟨s', rfl⟩ := table
    obtain ⟨tx, htx⟩ := hx s' rfl Γ μ reach
    obtain ⟨tg, htg⟩ := hg s same ([s'] ++ Γ) (liftVarMap L.map.sortMap μ [s']) (reach.under [s'])
    refine ⟨inst (S := ContextualFamily.signature (tableSignature (primitives signature defs)) e) tg tx,
      fun names ν => ?_⟩
    refine (value_bind _ _ tg _).trans (Eq.trans ?_ (read names ν).symm)
    refine Eq.trans (congrArg (value _ tg) ?_) (htg names _)
    funext r v
    cases v with
    | zero => exact htx names ν
    | succ v => rfl
  · obtain ⟨tg, htg⟩ := hg s same Γ _ (reach.skip fun s' h => table ⟨s', h⟩)
    exact ⟨tg, fun names ν => (htg names (MM0LogicSource.under [a] _ ν)).trans (read names ν).symm⟩

/-- **Every term of the page at a sort of the table has the value of a term over primitive operations.** -/
theorem Layout.purified (defined : Defined signature defs) {Ω : List (Ty H V)} {a : Ty H V}
    (p : Tm (L.names e) Ω a) : L.Pure defs p := by
  refine termInduction (S := ParametricSource.ParameterTerms (Terms cs) (L.names e)) (P := L.Pure defs)
    (fun v => L.pure_variable v) (fun {Ω a} o xs each => ?_) p
  match a, o, xs, each with
  | _, .inl o, xs, each =>
    intro s same
    subst same
    rcases L.complete o with ⟨o', rfl⟩ | ⟨a, b, found⟩
    · exact L.pure_table defined o' xs each s rfl
    · by_cases image : ∃ s, ∃ o' : Operation signature s, (L.map.opMap o').1 = o.1
      · obtain ⟨s', o', eq⟩ := image
        obtain rfl : s' = s := L.sorts ((L.map.opMap o').2.symm.trans ((congrArg _ eq).trans o.2))
        obtain rfl : L.map.opMap o' = o := Subtype.ext eq
        exact L.pure_table defined o' xs each s' rfl
      · obtain ⟨o, result⟩ := o
        subst found
        have same : b = L.srt s := result
        subst same
        match xs, each with
        | .cons g (.cons x .nil), ⟨hg, hx, _⟩ =>
          exact L.pure_substitution ⟨_, result⟩ image g x hg hx s rfl
  | _, .inr (.mk i), xs, each =>
    intro s same Γ μ reach
    obtain rfl : (e i).2 = s := L.sorts same
    have flat : ((L.names e).arity i).1.map (fun b => (([] : List (Ty H V)), b)) =
        mapArities L.map.sortMap ((e i).1.map fun b => (([] : List Nat), b)) := by
      simp [Layout.names, mapArities, mapArity]
    obtain ⟨xs', hxs⟩ := L.pure_arguments xs each _ flat Γ μ reach
    refine ⟨.op (.inr (.mk i)) xs', fun names ν => ?_⟩
    have left : value (withNames (tableAlgebra (symbolValue signature defs)) names) (.op (.inr (.mk i)) xs')
        (fun s v => ν (L.srt s) (μ s v)) = names i ((values (withNames (tableAlgebra (symbolValue signature defs)) names)
          xs' fun s v => ν (L.srt s) (μ s v)).map fun g => g fun _ => junk) := rfl
    have right : value (withNames (d := (L.names e).arity) (L.algebra (symbolValue signature defs)) names)
        (.op (.inr (.mk i)) xs) ν = names i ((values (withNames (d := (L.names e).arity)
          (L.algebra (symbolValue signature defs)) names) xs ν).map fun g => g fun _ => junk) := rfl
    rw [left, right, hxs names ν]
end

end Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
