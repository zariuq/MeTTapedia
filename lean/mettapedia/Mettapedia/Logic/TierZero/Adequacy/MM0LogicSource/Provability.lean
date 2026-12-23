module

public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Renaming
public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Printing

/-!
# Provability in MM0 up to the names of bound variables

`Proves` is the relation of the kernel of MM0 (hypotheses, theorems under admissible substitutions, conversion
by definitions) with one more step: renaming of bound variables in an expression without defined terms. The
kernel has no such step; a specification has to prove its instances. `Provable` allows dummy variables, as MM0
does: further bound variables of sorts that are neither strict nor free.

* `unfolded`: every typed expression converts, with dummy variables, to one without defined terms.
* `Proves.same_value`: an expression with the same value as a provable one is provable.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
open Mettapedia.Languages.MM0.Kernel
open Mettapedia.Languages.MM0.Kernel.Preterm
  (applyArgs HasType FitsBinder HasVar SymbolsWithin Substitutes symbolsWithin_applyArgs)
open Mettapedia.Languages.MM0.GSLTPresentation
  (boundPositions regularPositions boundDeps mem_boundPositions_iff mem_regularPositions_iff mem_boundDeps_iff)
open Mettapedia.Languages.MM0.GSLTCompleteness (AlphaEqUnder AlphaEq DummyAllowedVal)

/-! ## Larger contexts -/

/-- The variables that a regular variable depends on are variables of the context. -/
def Inside (ctx : Context) : Prop :=
  ∀ (x s : Nat) (deps : Finset Nat), ctx[x]? = some (.regular s deps) → ∀ d ∈ deps, d < ctx.length

section
variable {allowed : Nat → Prop} {ctx ctx' : Context} {signature : TermSignature} {definitions : Definition.Signature}

theorem Extended.inside (h : Extended allowed ctx ctx') (inside : Inside ctx) : Inside ctx' :=
  fun x s deps known d hd => Nat.lt_of_lt_of_le (inside x s deps (h.regular known) d hd) h.length_le

theorem Extended.boundDeps (h : Extended allowed ctx ctx') {deps : Finset Nat} (below : ∀ d ∈ deps, d < ctx.length) :
    boundDeps ctx' deps = Mettapedia.Languages.MM0.GSLTPresentation.boundDeps ctx deps := by
  obtain ⟨ds, _, rfl⟩ := h
  exact boundDeps_append below

theorem Extended.converts (h : Extended allowed ctx ctx') {l r : Preterm} {s : Nat}
    (conversion : Converts signature definitions ctx l r s) : Converts signature definitions ctx' l r s := by
  obtain ⟨ds, _, rfl⟩ := h
  obtain ⟨witness, checks⟩ := conversion.certificate_exists
  exact (checks.weakenContext _).derives

theorem Extended.fits (h : Extended allowed ctx ctx') {a : Preterm} {b : Binder}
    (fits : FitsBinder signature ctx a b) : FitsBinder signature ctx' a b := by
  cases fits with
  | bound known => exact .bound (h.at known)
  | regular typed => exact .regular (h.typed typed)

theorem Extended.allFit (h : Extended allowed ctx ctx') {as : List Preterm} {bs : Context}
    (fits : List.Forall₂ (FitsBinder signature ctx) as bs) : List.Forall₂ (FitsBinder signature ctx') as bs :=
  fits.imp fun _ _ => h.fits

theorem Extended.alpha (h : Extended allowed ctx ctx') (inside : Inside ctx) {T : Theory} {ρ : List (Nat × Nat)}
    {e e' : Preterm} (alpha : AlphaEqUnder T ctx ρ e e') : AlphaEqUnder T ctx' ρ e e' := by
  induction alpha with
  | bvar hi hj related => exact .bvar (h.at hi) (h.at hj) related
  | rvar hi related => exact .rvar (h.at hi) fun d hd => related d (h.boundDeps (inside _ _ _ hi) ▸ hd)
  | term known len len' bound _ ih =>
    exact .term known len len' (fun p s hp => by
      obtain ⟨x, x', hx, hx', bx, bx'⟩ := bound p s hp
      exact ⟨x, x', hx, hx', h.at bx, h.at bx'⟩) ih

/-- A dummy variable of the larger context does not occur in what is typed in the smaller one. -/
theorem not_hasVar_outside (inside : Inside ctx) {e : Preterm} {s : Nat} (typed : HasType signature ctx e [] s) {z : Nat}
    (outside : ctx.length ≤ z) : ¬ HasVar ctx z e := by
  refine typed_induction (motive := fun e _ => ¬ HasVar ctx z e) (fun x b known occurs => ?_)
    (fun f d as _ fits ih occurs => ?_) typed
  · cases occurs with
    | bound found => exact absurd (List.getElem?_eq_some_iff.mp found).1 (by omega)
    | regular found member => exact absurd (inside _ _ _ found _ member) (by omega)
  · rcases (Preterm.hasVar_applyArgs_iff _ _ _ _).mp occurs with impossible | ⟨a, ha, occurs⟩
    · cases impossible
    · obtain ⟨u, hu⟩ := List.mem_iff_getElem?.mp ha
      obtain ⟨b, hb, fit⟩ := forall₂_left fits hu
      cases fit with
      | bound found =>
        cases occurs with
        | bound _ => exact absurd (List.getElem?_eq_some_iff.mp found).1 (by omega)
        | regular other _ => simp [found] at other
      | regular _ => exact ih u a _ _ hu hb occurs

/-- New variables at the end of the context are fresh dummy variables. -/
theorem fresh_dummies (inside : Inside ctx) : ∀ (sorts : List Nat) (ctx' : Context) (as : List Preterm) (n : Nat),
    (∀ j (h : j < sorts.length), ctx'[n + j]? = some (.bound sorts[j])) →
    (∀ a ∈ as, (∃ support, Preterm.Supports ctx' a support) ∧ ∀ z, n ≤ z → ¬ HasVar ctx' z a) →
      Definition.FreshDummies ctx' as sorts (List.range' n sorts.length)
  | [], _, as, _, _, _ => .nil as
  | s :: sorts, ctx', as, n, at_end, fresh => by
    have here : ctx'[n]? = some (.bound s) := at_end 0 (by simp)
    refine .cons here (fun a ha => ⟨(fresh a ha).1, (fresh a ha).2 n (Nat.le_refl _)⟩) ?_
    refine fresh_dummies inside sorts ctx' _ (n + 1) (fun j hj => ?_) fun a ha => ?_
    · have := at_end (j + 1) (by simpa using hj)
      rw [show n + 1 + j = n + (j + 1) by omega, this]
      rfl
    · rcases List.mem_append.mp ha with ha | ha
      · exact ⟨(fresh a ha).1, fun z hz => (fresh a ha).2 z (by omega)⟩
      · obtain rfl := List.mem_singleton.mp ha
        refine ⟨⟨_, .bound here⟩, fun z hz occurs => ?_⟩
        cases occurs with
        | bound _ => omega
        | regular other _ => simp [here] at other
end

/-! ## Expressions without defined terms -/

section
variable {signature : TermSignature} {defs : List (Nat × Definition.Body)} {allowed : Nat → Prop}

/-- In every context, the applications of `f` to arguments without defined terms convert to expressions without
defined terms. -/
def Unfoldable (signature : TermSignature) (defs : List (Nat × Definition.Body)) (allowed : Nat → Prop) (f : Nat) :
    Prop := ∀ d, signature f = some d → ∀ ctx, Inside ctx → ∀ as,
  List.Forall₂ (FitsBinder signature ctx) as d.arguments → (∀ a ∈ as, DefinitionFree defs a) →
    ∃ ctx', Extended allowed ctx ctx' ∧ ∃ n,
      Converts signature (fun i => defs.lookup i) ctx' (applyArgs (.term f) as) n d.resultSort ∧ DefinitionFree defs n

theorem Unfoldable.primitive {f : Nat} (none : defs.lookup f = none) : Unfoldable signature defs allowed f :=
  fun _ known ctx _ as fits free => ⟨ctx, .refl _, applyArgs (.term f) as,
    .refl (HasType.applyArgs (.term known) fits), (symbolsWithin_applyArgs _ _ _).mpr ⟨none, free⟩⟩

/-- Arguments are unfolded one after the other. -/
theorem unfold_arguments {ctx : Context} {as : List Preterm} {bs : Context}
    (fits : List.Forall₂ (FitsBinder signature ctx) as bs)
    (each : ∀ (u : Nat) (a : Preterm) (s : Nat) (deps : Finset Nat), as[u]? = some a → bs[u]? = some (.regular s deps) →
      ∀ c, Extended allowed ctx c → ∃ c', Extended allowed c c' ∧ ∃ n,
        Converts signature (fun i => defs.lookup i) c' a n s ∧ DefinitionFree defs n) :
    ∀ c, Extended allowed ctx c → ∃ c', Extended allowed c c' ∧ ∃ as',
      ConvertsArgs signature (fun i => defs.lookup i) c' as as' bs ∧ ∀ a ∈ as', DefinitionFree defs a := by
  induction fits with
  | nil => exact fun c _ => ⟨c, .refl _, [], .nil, by simp⟩
  | @cons a b as bs fit fits ih =>
    intro c ext
    have first : ∃ c', Extended allowed c c' ∧ ∃ n, FitsBinder signature c' a b ∧ FitsBinder signature c' n b ∧
        Converts signature (fun i => defs.lookup i) c' a n b.sort ∧ DefinitionFree defs n := by
      cases fit with
      | @bound x s known =>
        exact ⟨c, .refl _, .var x, .bound (ext.at known), .bound (ext.at known), .refl (.var (ext.at known)), trivial⟩
      | @regular _ s deps typed =>
        obtain ⟨c', ext', n, conversion, free⟩ := each 0 a s deps rfl rfl c ext
        exact ⟨c', ext', n, .regular ((ext.trans ext').typed typed), .regular conversion.typed.2, conversion, free⟩
    obtain ⟨c₁, ext₁, n, fit₁, fit₂, conversion, free⟩ := first
    obtain ⟨c₂, ext₂, as', conversions, frees⟩ := ih (fun u => each (u + 1)) c₁ (ext.trans ext₁)
    exact ⟨c₂, ext₁.trans ext₂, n :: as', .cons (ext₂.fits fit₁) (ext₂.fits fit₂) (ext₂.converts conversion) conversions,
      fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ free) (frees e)⟩

theorem convertsArgs_right {ctx : Context} {as as' : List Preterm} {bs : Context}
    (h : ConvertsArgs signature (fun i => defs.lookup i) ctx as as' bs) :
    List.Forall₂ (FitsBinder signature ctx) as' bs := by
  induction bs generalizing as as' with
  | nil => cases h; exact .nil
  | cons b bs ih => cases h with | cons _ fit _ rest => exact .cons fit (ih rest)

/-- An expression is unfolded if its terms can be. -/
theorem unfold_expression {ctx : Context} (inside : Inside ctx) {e : Preterm} {s : Nat}
    (typed : HasType signature ctx e [] s) (symbols : SymbolsWithin (Unfoldable signature defs allowed) e) :
    ∃ ctx', Extended allowed ctx ctx' ∧ ∃ n,
      Converts signature (fun i => defs.lookup i) ctx' e n s ∧ DefinitionFree defs n := by
  refine typed_induction (motive := fun e s => SymbolsWithin (Unfoldable signature defs allowed) e →
    ∀ c, Extended allowed ctx c → ∃ c', Extended allowed c c' ∧ ∃ n,
      Converts signature (fun i => defs.lookup i) c' e n s ∧ DefinitionFree defs n) (fun x b known _ c ext => ?_)
    (fun f d as known fits ih symbols c ext => ?_) typed symbols ctx (.refl _)
  · exact ⟨c, .refl _, .var x, .refl (.var (ext.at known)), trivial⟩
  · obtain ⟨good, each⟩ := (symbolsWithin_applyArgs _ _ _).mp symbols
    obtain ⟨c₁, ext₁, as', conversions, free⟩ := unfold_arguments fits (fun u a s deps ha hb c ext =>
      ih u a s deps ha hb (each a (List.mem_of_getElem? ha)) c ext) c ext
    obtain ⟨c₂, ext₂, n, conversion, free⟩ := good d known c₁ ((ext.trans ext₁).inside inside) as'
      (convertsArgs_right conversions) free
    exact ⟨c₂, ext₁.trans ext₂, n, .trans (ext₂.converts (.congruence known conversions)) conversion, free⟩

theorem symbolsWithin_substitutes {P : Nat → Prop} {σ : Substitution} {e e' : Preterm} (h : Substitutes σ e e')
    (within : SymbolsWithin P e) (images : ∀ u v, σ u = some v → SymbolsWithin P v) : SymbolsWithin P e' := by
  induction h with
  | var found => exact images _ _ found
  | term => exact within
  | app _ _ hg ha => exact ⟨hg within.1, ha within.2⟩

theorem symbolsWithin_images {P : Nat → Prop} {as : List Preterm} (each : ∀ a ∈ as, SymbolsWithin P a)
    (images : List Nat) (u : Nat) (v : Preterm)
    (h : Substitution.ofList (Definition.substitutionValues as images) u = some v) : SymbolsWithin P v := by
  rcases List.mem_append.mp (List.mem_of_getElem? h) with member | member
  · exact each v member
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
    trivial

/-- Every term of the table can be unfolded. -/
theorem all_unfoldable (defined : Defined signature defs)
    (dummies : ∀ f body, defs.lookup f = some body → ∀ s ∈ body.dummies, allowed s) :
    ∀ f, Unfoldable signature defs allowed f := by
  refine layered_induction defined.layered fun f given => ?_
  cases found : defs.lookup f with
  | none => exact .primitive found
  | some body =>
    intro d known ctx inside as fits free
    obtain ⟨d', known', typed, _⟩ := defined.body found
    obtain rfl := Option.some.inj (known.symm.trans known')
    have ext : Extended allowed ctx (ctx ++ body.dummies.map .bound) := .of_sorts (dummies f body found)
    have fresh : Definition.FreshDummies (ctx ++ body.dummies.map .bound) as body.dummies
        (List.range' ctx.length body.dummies.length) := by
      refine fresh_dummies inside _ _ _ _ (fun j hj => ?_) fun a ha => ?_
      · rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.getElem?_map,
          List.getElem?_eq_getElem hj]
        rfl
      · obtain ⟨u, hu⟩ := List.mem_iff_getElem?.mp ha
        obtain ⟨b, _, fit⟩ := forall₂_left fits hu
        have typed_a : ∃ s, HasType signature ctx a [] s := by
          cases fit with
          | bound known => exact ⟨_, .var known⟩
          | regular typed => exact ⟨_, typed⟩
        obtain ⟨s, typed_a⟩ := typed_a
        exact ⟨(ext.typed typed_a).support_exists, fun z hz occurs =>
          not_hasVar_outside inside typed_a hz ((ext.hasVar_iff typed_a z).mp occurs)⟩
    obtain ⟨result, unfolded, typed_result⟩ := Definition.unfold_typed_total (definitions := fun i => defs.lookup i)
      known found (ext.allFit fits) fresh typed
    have unfolded := (Definition.unfold_eq_some_iff _ _ _ _ _ _ _).mp unfolded
    have symbols : SymbolsWithin (Unfoldable signature defs allowed) result := by
      cases unfolded with
      | intro _ found' _ _ substituted =>
        obtain rfl := Option.some.inj (found.symm.trans found')
        exact symbolsWithin_substitutes substituted (given body found)
          (symbolsWithin_images (fun a ha => (free a ha).mono fun _ h => .primitive h) _)
    obtain ⟨ctx', ext', n, conversion, free'⟩ := unfold_expression (ext.inside inside) typed_result symbols
    exact ⟨ctx', ext.trans ext', n, .trans (ext'.converts (.unfold known unfolded typed_result)) conversion, free'⟩

/-- **Every typed expression converts to one without defined terms**, with dummy variables. -/
theorem unfolded (defined : Defined signature defs)
    (dummies : ∀ f body, defs.lookup f = some body → ∀ s ∈ body.dummies, allowed s) {ctx : Context}
    (inside : Inside ctx) {e : Preterm} {s : Nat} (typed : HasType signature ctx e [] s) :
    ∃ ctx', Extended allowed ctx ctx' ∧ ∃ n,
      Converts signature (fun i => defs.lookup i) ctx' e n s ∧ DefinitionFree defs n :=
  unfold_expression inside typed (symbolsWithin_all (all_unfoldable defined dummies) e)
end

/-! ## The names of a context in a larger one -/

section
variable {allowed : Nat → Prop} {ctx ctx' : Context}

theorem Extended.regularPositions_iff (h : Extended allowed ctx ctx') (x : Nat) :
    x ∈ regularPositions ctx' ↔ x ∈ regularPositions ctx := by
  rw [mem_regularPositions_iff, mem_regularPositions_iff]
  exact ⟨fun ⟨s, deps, known⟩ => ⟨s, deps, h.regular known⟩, fun ⟨s, deps, known⟩ => ⟨s, deps, h.at known⟩⟩

/-- Dummy variables do not change what the names of a context stand for. -/
theorem Extended.reading (h : Extended allowed ctx ctx') (inside : Inside ctx) {us : List Nat}
    (names : Names (Fin us.length)) :
    MM0LogicSource.reading ctx' us names = MM0LogicSource.reading ctx us names := by
  funext x
  by_cases regular : x ∈ us ∧ x ∈ regularPositions ctx
  · obtain ⟨s, deps, known⟩ := (mem_regularPositions_iff _ _).mp regular.2
    funext L
    rw [reading_regular names regular.1 regular.2,
      reading_regular names regular.1 ((h.regularPositions_iff x).mpr regular.2), scopeOf_regular known,
      scopeOf_regular (h.at known), h.boundDeps (inside x s deps known)]
  · have here : MM0LogicSource.reading ctx us names x = lookup x := dite_eq_right regular
    exact (dite_eq_right fun other => regular ⟨other.1, (h.regularPositions_iff x).mp other.2⟩).trans here.symm
end

/-! ## Provability -/

/-- **Provability in MM0 up to the names of bound variables**: the steps of the kernel, and renaming of bound
variables in an expression without defined terms. -/
inductive Proves (T : Theory) (ctx : Context) (hyps : List Preterm) : Preterm → Prop
  | hypothesis {e : Preterm} : e ∈ hyps → Proves T ctx hyps e
  | theoremApp {index : Nat} {decl : TheoremDecl} {as : List Preterm} {inst : TheoremInstance} :
      T.theoremSignature index = some decl → TheoremDecl.Instantiates T.termSignature ctx decl as inst →
      (∀ h ∈ inst.hypotheses, Proves T ctx hyps h) → Proves T ctx hyps inst.conclusion
  | conversion {l r : Preterm} {s : Nat} : Converts T.termSignature T.definitionSignature ctx l r s →
      Proves T ctx hyps l → Proves T ctx hyps r
  | alpha {e e' : Preterm} : AlphaEq T ctx e e' → DefinitionFree T.definitions e →
      DefinitionFree T.definitions e' → Proves T ctx hyps e → Proves T ctx hyps e'

/-- Provability with dummy variables: further bound variables whose sorts are neither strict nor free. -/
def Provable (T : Theory) (ctx : Context) (hyps : List Preterm) (e : Preterm) : Prop :=
  ∃ ds : List Nat, (∀ s ∈ ds, DummyAllowedVal T s) ∧ Proves T (ctx ++ ds.map .bound) hyps e

section
variable {T : Theory} {ctx ctx' : Context} {hyps : List Preterm} {e e' : Preterm}

/-- Whatever the kernel derives is provable. -/
theorem Proves.of_derives
    (h : Derives T.termSignature T.definitionSignature T.theoremSignature ctx hyps e) : Proves T ctx hyps e := by
  induction h using Derives.rec (motive_2 := fun es _ => ∀ e ∈ es, Proves T ctx hyps e) with
  | hypothesis member => exact .hypothesis member
  | theoremApp known instantiates _ ih => exact .theoremApp known instantiates ih
  | conversion converts _ ih => exact .conversion converts ih
  | nil => rename_i member; cases member
  | cons _ _ first rest =>
    rename_i member
    rcases List.mem_cons.mp member with rfl | member
    exacts [first, rest _ member]

theorem Proves.extended {allowed : Nat → Prop} (ext : Extended allowed ctx ctx') (inside : Inside ctx)
    (h : Proves T ctx hyps e) : Proves T ctx' hyps e := by
  induction h with
  | hypothesis member => exact .hypothesis member
  | theoremApp known instantiates _ ih =>
    obtain ⟨ds, _, rfl⟩ := ext
    exact .theoremApp known (instantiates.weakenContext _) ih
  | conversion converts _ ih => exact .conversion (ext.converts converts) ih
  | alpha related free free' _ ih => exact .alpha (ext.alpha inside related) free free' ih

/-- What the checker guarantees for the definitions of a table. -/
structure Sound (T : Theory) : Prop where
  defined : Defined T.termSignature T.definitions
  dummies : ∀ f body, T.definitions.lookup f = some body → ∀ s ∈ body.dummies, DummyAllowedVal T s

/-- **An expression with the same value as a provable one is provable**, with further dummy variables. The
values are taken with different names for the regular variables of the context `ctx₀`. -/
theorem Proves.same_value (sound : Sound T) {ctx₀ : Context} (inside : Inside ctx₀)
    (ext : Extended (DummyAllowedVal T) ctx₀ ctx) {s : Nat} (typed : HasType T.termSignature ctx e [] s)
    (typed' : HasType T.termSignature ctx e' [] s)
    (same : eval (symbolValue T.termSignature T.definitions) (plainReading ctx₀ (regularPositions ctx₀)) e [] [] =
      eval (symbolValue T.termSignature T.definitions) (plainReading ctx₀ (regularPositions ctx₀)) e' [] [])
    (h : Proves T ctx hyps e) : ∃ ctx', Extended (DummyAllowedVal T) ctx ctx' ∧ Proves T ctx' hyps e' := by
  obtain ⟨ctx₁, ext₁, m, conversion, free⟩ := unfolded sound.defined sound.dummies (ext.inside inside) typed
  obtain ⟨ctx₂, ext₂, m', conversion', free'⟩ := unfolded sound.defined sound.dummies
    ((ext.trans ext₁).inside inside) (ext₁.typed typed')
  have conversion := ext₂.converts conversion
  have all := (ext.trans ext₁).trans ext₂
  have faithful : Faithful ctx₂ (plainReading ctx₀ (regularPositions ctx₀)) := all.faithful _ fun _ h => h
  have values := (converts_eval sound.defined faithful conversion [] .nil).symm.trans
    ((congrArg (fun v => v) same).trans (converts_eval sound.defined faithful conversion' [] .nil))
  have alpha : AlphaEq T ctx₂ m m' := by
    refine alpha_of_eval (us := regularPositions ctx₀) (fun x hx => (all.regularPositions_iff x).mp hx)
      conversion.typed.2 free conversion'.typed.2 free' (ls := []) (n := 0) rfl .nil (by simp) ?_
    rw [plainReading, all.reading inside]
    exact congrFun values 0
  exact ⟨ctx₂, ext₁.trans ext₂, .conversion (.symm conversion') (.alpha alpha free free'
    (.conversion conversion (h.extended (ext₁.trans ext₂) (ext.inside inside))))⟩
end

end Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
