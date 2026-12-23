module

public import Mettapedia.Languages.Lean.Spec.SafeFragment

/-!
# What a judgment needs from its environment

A view of an environment shows every constant's statement and may hide its value.

* **A judgment depends only on what it was shown** (`TypedDefEq.ofView`). What is derivable from a
  view is derivable from every environment that shows at least as much: hidden values may be
  anything, and constants may be added. So a verdict reached without unfolding a value survives
  every change of that value.
* **A checked proof can be forgotten** (`typedDefEq_hideProofs_iff`). In an admitted environment,
  hiding the proof of every theorem changes no judgment. Where a derivation unfolds a theorem,
  proof irrelevance gives the same equation from the statement alone. A checker may therefore
  release a proof as soon as it has passed. The theorem asks that instantiating universe levels
  keeps projections typed (`ProjGuardStable`). That holds in the core and under the strict
  projection policy (`typedDefEq_hideProofs_iff_core`, `typedDefEq_hideProofs_iff_strict`), but not
  for every polymorphic projection under `semEqZero`.
* **Theorems can be checked in any order** (`TypedEnvExt.addTheorems`). If each theorem of a list
  checks against the statements of those before it, with their proofs hidden, then the list is
  admitted. No check waits for another.
* **Elimination does not read a proof** (`TypedDefEq.app_proof`). An application whose argument is
  a proof computes as it does on any other proof of the same proposition. The K-rule is the case of
  a constructor without fields. For accessibility, `Acc.intro x fun y r => Acc.inv h r` stands for
  every proof `h` of `Acc r x`, so `Acc.rec` computes without unfolding the theorem that proves it.

Hiding the value of a definition does lose judgments (`ConLecheModel.EnvironmentViewsControls`).

These are statements about the declarative judgment, which is closed under transitivity. They do
not say that a particular conversion algorithm finds the derivations.

## Literature

That the result of a computation depends only on the part of its input that it read is the use
principle of computability theory. For caches it is due to Acar, Blelloch and Harper (*Selective
memoization*, POPL 2003); *Build systems à la carte* (Mokhov, Mitchell and Peyton Jones, ICFP 2018)
calls the recorded reads a verifying trace. Views with hidden values are the semantic counterpart of
controlled unfolding (Gratzer, Sterling, Angiuli, Coquand and Birkedal, *Controlling unfolding in
type theory*). Definitional proof irrelevance is studied by Werner (*On the strength of
proof-irrelevant type theories*, LMCS 2008) and by Gilbert, Cockx, Sozeau and Tabareau (*Definitional
proof-irrelevance without K*, POPL 2019); Carneiro (*The type theory of Lean*, 2019) explains why
accessibility makes Lean's judgment undecidable. Checking proofs apart from statements is how
Isabelle and Coq process documents in parallel (Wenzel, ITP 2013; Barras, Tankink and Tassi, ITP
2015).
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

open Lean4Lean

variable {ext : Bool} {pg : ProjGuardPolicy} {policy : AxiomPolicy} {E V : Env}
  {eqs eqs' : Equation → Prop} {U : Nat} {safety : DefinitionSafety} {Γ : List LocalDecl}
  {a b A : Expr}

/-! ## 1. Views -/

/-- `shown` records at most what `ci` does: the same constant, or the statement of `ci` only. -/
inductive ConstInfo.ShownOf : ConstInfo → ConstInfo → Prop
  | all (ci : ConstInfo) : ShownOf ci ci
  | statement {ci : ConstInfo} (name : Name) (isUnsafe : Bool)
      (allowed : ∀ s, constAllowed s (.axiomInfo name ci.uvars ci.type isUnsafe) →
        constAllowed s ci) :
      ShownOf (.axiomInfo name ci.uvars ci.type isUnsafe) ci

/-- `V` is a view of `E`: every constant of `V` is one of `E`, shown in full or by its statement. -/
def Env.View (V E : Env) : Prop :=
  ∀ {c : Name} {shown : ConstInfo}, V.lookup c = some shown →
    ∃ ci, E.lookup c = some ci ∧ shown.ShownOf ci

theorem Env.View.refl (E : Env) : E.View E := fun h => ⟨_, h, .all _⟩

theorem Env.View.of_le (h : V.LE E) : V.View E := fun hc => ⟨_, h.lookup hc, .all _⟩

/-- A constant that a view shows as more than a statement is shown in full. -/
theorem Env.View.lookup_full (h : V.View E) {c : Name} {shown : ConstInfo}
    (found : V.lookup c = some shown) (full : ∀ n U ty u, shown ≠ .axiomInfo n U ty u) :
    E.lookup c = some shown := by
  obtain ⟨ci, hc, s⟩ := h found
  cases s with
  | all => exact hc
  | statement => exact absurd rfl (full _ _ _ _)

/-- **A judgment depends only on what it was shown.** -/
theorem TypedDefEq.ofView (h : V.View E) (heqs : ∀ df, eqs df → eqs' df)
    (H : TypedDefEq ext pg V eqs U safety Γ a b A) :
    TypedDefEq ext pg E eqs' U safety Γ a b A := by
  induction H with
  | bvar h => exact .bvar h
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF h1 h2 h3 => exact .sortDF h1 h2 h3
  | constDF h1 h2 h3 h4 h5 h6 h7 =>
    obtain ⟨ci, hc, s⟩ := h h1
    cases s with
    | all => exact .constDF hc h2 h3 h4 h5 h6 h7
    | statement _ _ allowed => exact .constDF (ci := ci) hc (allowed _ h2) h3 h4 h5 h6 h7
  | appDF _ _ ihf iha => exact .appDF ihf iha
  | lamDF _ _ ihA ihb => exact .lamDF ihA ihb
  | forallEDF _ _ ihA ihB => exact .forallEDF ihA ihB
  | defeqDF _ _ ihAB ihe => exact .defeqDF ihAB ihe
  | beta _ _ ihe iha => exact .beta ihe iha
  | eta _ ihe => exact .eta ihe
  | proofIrrel _ _ _ ihp ih1 ih2 => exact .proofIrrel ihp ih1 ih2
  | delta h1 h2 h3 h4 h5 h6 h7 =>
    exact .delta (h.lookup_full h1 (by rintro _ _ _ _ rfl; cases h3)) h2 h3 h4 h5 h6 h7
  | extra h1 h2 h3 h4 h5 h6 h7 => exact .extra (heqs _ h1) h2 h3 h4 h5 h6 h7
  | bvarZeta h1 h2 => exact .bvarZeta h1 h2
  | letDF h _ _ _ ihA ihv ihb => exact .letDF h ihA ihv ihb
  | zeta h _ _ ihv ihb => exact .zeta h ihv ihb
  | natLitDF hx hn _ ih => exact .natLitDF hx (h.lookup_full hn nofun) ih
  | strLitDF hx hs _ ih =>
    obtain ⟨shown, h1, h2⟩ := hs
    obtain ⟨ci, hc, s⟩ := h h1
    cases s with
    | all => exact .strLitDF hx ⟨_, hc, h2⟩ ih
    | statement _ _ allowed => exact .strLitDF hx ⟨_, hc, allowed _ h2⟩ ih
  | projDF hext hl hlc hΓT hΔC hi hparams hindices hls1 hls2 hlsScope hctorScope _ _
      hrTys hstepDoms hstepBodies hr0 hsteps hrnext _ hfinal _ hallowed
      ihsort ihs ihdep ihfield =>
    exact .projDF hext (h.lookup_full hl nofun) (h.lookup_full hlc nofun) hΓT hΔC hi hparams
      hindices hls1 hls2 hlsScope hctorScope ihsort ihs hrTys hstepDoms hstepBodies hr0 hsteps
      hrnext ihdep hfinal ihfield hallowed
  | projBeta hext hl hlc hΓT hΔC hls hi hargs hval haTys haDoms haBodies ha0 hasteps hanext
      _ _ _ ihargs ih1 ih2 =>
    exact .projBeta hext (h.lookup_full hl nofun) (h.lookup_full hlc nofun) hΓT hΔC hls hi hargs
      hval haTys haDoms haBodies ha0 hasteps hanext ihargs ih1 ih2
  | structEta hext hl hlc hΓT hΔC hls hparams _ _ ihe ihs =>
    exact .structEta hext (h.lookup_full hl nofun) (h.lookup_full hlc nofun) hΓT hΔC hls hparams
      ihe ihs

/-! ## 2. Hiding the proofs of theorems -/

/-- A theorem shown by its statement; every other constant in full. -/
def ConstInfo.hideProof : ConstInfo → ConstInfo
  | .thmInfo n U ty _ => .axiomInfo n U ty false
  | ci => ci

/-- `E` with the proof of every theorem hidden. -/
def Env.hideProofs (E : Env) : Env :=
  { E with lookup := fun n => (E.lookup n).map ConstInfo.hideProof }

theorem Env.lookup_hideProofs {c : Name} {ci : ConstInfo} (h : E.lookup c = some ci) :
    E.hideProofs.lookup c = some ci.hideProof := by
  simp [Env.hideProofs, h]

theorem ConstInfo.hideProof_shownOf (ci : ConstInfo) : ci.hideProof.ShownOf ci := by
  cases ci with
  | thmInfo n U ty val =>
    exact .statement (ci := .thmInfo n U ty val) n false fun _ allowed => allowed
  | _ => exact .all _

theorem Env.hideProofs_view (E : Env) : E.hideProofs.View E := by
  intro c shown h
  simp only [Env.hideProofs, Option.map_eq_some_iff] at h
  obtain ⟨ci, hc, rfl⟩ := h
  exact ⟨ci, hc, ci.hideProof_shownOf⟩

theorem Env.LE.hideProofs (h : V.LE E) : V.hideProofs.LE E.hideProofs where
  lookup := by
    intro c shown hc
    simp only [Env.hideProofs, Option.map_eq_some_iff] at hc ⊢
    obtain ⟨ci, hc, rfl⟩ := hc
    exact ⟨ci, h.lookup hc, rfl⟩
  quotInit := h.quotInit

theorem EnvClosed.hideProofs (h : EnvClosed E eqs) : EnvClosed E.hideProofs eqs where
  type_closed := by
    intro c shown hc
    simp only [Env.hideProofs, Option.map_eq_some_iff] at hc
    obtain ⟨ci, hc, rfl⟩ := hc
    have := h.type_closed hc
    cases ci <;> exact this
  value_closed := by
    intro c shown val hc hv
    simp only [Env.hideProofs, Option.map_eq_some_iff] at hc
    obtain ⟨ci, hc, rfl⟩ := hc
    cases ci with
    | thmInfo => cases hv
    | _ => exact h.value_closed hc hv
  eqn_closed := h.eqn_closed

/-- Every theorem of `E` is a proposition with its proof, and both are typed while the proofs of all
theorems are hidden. -/
def Env.ProofsCheck (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqs : Equation → Prop) : Prop :=
  ∀ {c n : Name} {U : Nat} {ty val : Expr}, E.lookup c = some (.thmInfo n U ty val) →
    ∃ u : VLevel, u ≈ .zero ∧ TypedHasType ext pg E.hideProofs eqs U .safe [] ty (.sort u) ∧
      TypedHasType ext pg E.hideProofs eqs U .safe [] val ty

/-- **Hiding proofs keeps every judgment.** The equation that unfolds a theorem is an equation
between two proofs of its statement. -/
theorem TypedDefEq.hideProofs (closed : EnvClosed E eqs)
    (stable : ∀ us, ext = true → ProjGuardStable pg us) (proofs : E.ProofsCheck ext pg eqs)
    (H : TypedDefEq ext pg E eqs U safety Γ a b A) :
    TypedDefEq ext pg E.hideProofs eqs U safety Γ a b A := by
  have closed' := closed.hideProofs
  induction H with
  | bvar h => exact .bvar h
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF h1 h2 h3 => exact .sortDF h1 h2 h3
  | @constDF _ _ ci _ _ h1 h2 h3 h4 h5 h6 h7 =>
    have found := Env.lookup_hideProofs h1
    cases ci with
    | thmInfo n U' ty _ => exact .constDF (ci := .axiomInfo n U' ty false) found h2 h3 h4 h5 h6 h7
    | _ => exact .constDF found h2 h3 h4 h5 h6 h7
  | appDF _ _ ihf iha => exact .appDF ihf iha
  | lamDF _ _ ihA ihb => exact .lamDF ihA ihb
  | forallEDF _ _ ihA ihB => exact .forallEDF ihA ihB
  | defeqDF _ _ ihAB ihe => exact .defeqDF ihAB ihe
  | beta _ _ ihe iha => exact .beta ihe iha
  | eta _ ihe => exact .eta ihe
  | proofIrrel _ _ _ ihp ih1 ih2 => exact .proofIrrel ihp ih1 ih2
  | @delta Γ _ ci val ls h1 h2 h3 h4 h5 h6 h7 =>
    have found := Env.lookup_hideProofs h1
    cases ci with
    | thmInfo n U' ty v =>
      cases h3
      obtain ⟨u, hu, hty, hval⟩ := proofs h1
      have hP := ((hty.instL h6 (stable ls)).safeMono safety).weak0 closed' Γ
      have hV := ((hval.instL h6 (stable ls)).safeMono safety).weak0 closed' Γ
      have hC : TypedHasType ext pg E.hideProofs eqs U safety Γ _ _ :=
        .constDF (ci := .axiomInfo n U' ty false) found h2 h4 h6 h6 h7 (forall₂_equiv_refl ls)
      exact .proofIrrel (.defeqDF (.sortDF (VLevel.WF.inst h6) trivial (VLevel.inst_congr_l hu)) hP)
        hC hV
    | _ => exact .delta found h2 h3 h4 h5 h6 h7
  | extra h1 h2 h3 h4 h5 h6 h7 => exact .extra h1 h2 h3 h4 h5 h6 h7
  | bvarZeta h1 h2 => exact .bvarZeta h1 h2
  | letDF h _ _ _ ihA ihv ihb => exact .letDF h ihA ihv ihb
  | zeta h _ _ ihv ihb => exact .zeta h ihv ihb
  | natLitDF hx hn _ ih => exact .natLitDF hx (Env.lookup_hideProofs hn) ih
  | strLitDF hx hs _ ih =>
    obtain ⟨ci, h1, h2⟩ := hs
    have found := Env.lookup_hideProofs h1
    cases ci <;> exact .strLitDF hx ⟨_, found, h2⟩ ih
  | projDF hext hl hlc hΓT hΔC hi hparams hindices hls1 hls2 hlsScope hctorScope _ _
      hrTys hstepDoms hstepBodies hr0 hsteps hrnext _ hfinal _ hallowed
      ihsort ihs ihdep ihfield =>
    exact .projDF hext (Env.lookup_hideProofs hl) (Env.lookup_hideProofs hlc) hΓT hΔC hi hparams
      hindices hls1 hls2 hlsScope hctorScope ihsort ihs hrTys hstepDoms hstepBodies hr0 hsteps
      hrnext ihdep hfinal ihfield hallowed
  | projBeta hext hl hlc hΓT hΔC hls hi hargs hval haTys haDoms haBodies ha0 hasteps hanext
      _ _ _ ihargs ih1 ih2 =>
    exact .projBeta hext (Env.lookup_hideProofs hl) (Env.lookup_hideProofs hlc) hΓT hΔC hls hi
      hargs hval haTys haDoms haBodies ha0 hasteps hanext ihargs ih1 ih2
  | structEta hext hl hlc hΓT hΔC hls hparams _ _ ihe ihs =>
    exact .structEta hext (Env.lookup_hideProofs hl) (Env.lookup_hideProofs hlc) hΓT hΔC hls
      hparams ihe ihs

/-- A theorem found after a declaration was there before, or is the declaration. -/
theorem TypedDeclStep.lookup_theorem {E E' : Env} (h : TypedDeclStep ext pg policy (E, eqs) (E', eqs'))
    {c n : Name} {ty val : Expr} (found : E'.lookup c = some (.thmInfo n U ty val)) :
    E.lookup c = some (.thmInfo n U ty val) ∨
      ∃ u : VLevel, u ≈ .zero ∧ TypedHasType ext pg E eqs U .safe [] ty (.sort u) ∧
        TypedHasType ext pg E eqs U .safe [] val ty := by
  cases h with
  | addAxiom => exact .inl ((Env.lookup_extend_cases found).resolve_left nofun)
  | addDef => exact .inl ((Env.lookup_extend_cases found).resolve_left nofun)
  | addOpaque => exact .inl ((Env.lookup_extend_cases found).resolve_left nofun)
  | addThm _ _ _ _ u _ _ _ _ hty hprop hval =>
    rcases Env.lookup_extend_cases found with new | old
    · cases new; exact .inr ⟨u, hprop, hty, hval⟩
    · exact .inl old
  | addMutual =>
    refine .inl ((Env.lookup_foldl_extend found).resolve_left fun ⟨member, _⟩ => ?_)
    obtain ⟨_, _, same⟩ := List.mem_map.mp member
    cases same
  | addQuot =>
    refine .inl ((Env.lookup_foldl_extend (added := quotInfos) found).resolve_left fun ⟨member, _⟩ => ?_)
    simp [quotInfos] at member
  | addInductive isUnsafe decl =>
    refine .inl ((Env.lookup_foldl_extend found).resolve_left fun ⟨member, _⟩ => ?_)
    cases Block.blockInfos_noDelta decl isUnsafe _ member

/-- In an admitted environment every proof was checked, and it checks with all proofs hidden. -/
theorem TypedEnvExt.proofsCheck (stable : ∀ us, ext = true → ProjGuardStable pg us)
    {st : Env × (Equation → Prop)} (h : TypedEnvExt ext pg policy (Env.empty, fun _ => False) st) :
    st.1.ProofsCheck ext pg st.2 := by
  generalize hs : ((Env.empty, fun _ => False) : Env × (Equation → Prop)) = start at h
  induction h with
  | refl => subst hs; intro _ _ _ _ _ found; cases found
  | @step s₂ s₃ earlier last ih =>
    obtain ⟨E, eqs⟩ := s₂
    obtain ⟨E', eqs'⟩ := s₃
    subst hs
    have before : E.ProofsCheck ext pg eqs := ih
    intro c n U ty val found
    have keep : ∀ {e T : Expr}, TypedHasType ext pg E.hideProofs eqs U .safe [] e T →
        TypedHasType ext pg E'.hideProofs eqs' U .safe [] e T := fun H =>
      TypedDefEq.ofView (Env.View.of_le last.le.hideProofs) (fun _ => last.eqs_mono) H
    rcases last.lookup_theorem found with old | ⟨u, hu, hty, hval⟩
    · obtain ⟨u, hu, hty, hval⟩ := before old
      exact ⟨u, hu, keep hty, keep hval⟩
    · have closed := earlier.envClosed_of_empty
      exact ⟨u, hu, keep (hty.hideProofs closed stable before),
        keep (hval.hideProofs closed stable before)⟩

/-- **A checked proof can be forgotten.** In an admitted environment, hiding the proof of every
theorem changes no judgment. -/
theorem typedDefEq_hideProofs_iff (stable : ∀ us, ext = true → ProjGuardStable pg us)
    (admitted : TypedEnvExt ext pg policy (Env.empty, fun _ => False) (E, eqs)) :
    TypedDefEq ext pg E.hideProofs eqs U safety Γ a b A ↔ TypedDefEq ext pg E eqs U safety Γ a b A :=
  ⟨TypedDefEq.ofView E.hideProofs_view fun _ h => h,
    TypedDefEq.hideProofs admitted.envClosed_of_empty stable (admitted.proofsCheck stable)⟩

theorem typedDefEq_hideProofs_iff_core
    (admitted : TypedEnvExt false pg policy (Env.empty, fun _ => False) (E, eqs)) :
    TypedDefEq false pg E.hideProofs eqs U safety Γ a b A ↔
      TypedDefEq false pg E eqs U safety Γ a b A :=
  typedDefEq_hideProofs_iff (fun _ h => by cases h) admitted

theorem typedDefEq_hideProofs_iff_strict
    (admitted : TypedEnvExt ext .strictNeverZero policy (Env.empty, fun _ => False) (E, eqs)) :
    TypedDefEq ext .strictNeverZero E.hideProofs eqs U safety Γ a b A ↔
      TypedDefEq ext .strictNeverZero E eqs U safety Γ a b A :=
  typedDefEq_hideProofs_iff (fun us _ => projGuardStable_strict us) admitted

/-- **The judgments of an admitted environment do not depend on which proofs its theorems have.** -/
theorem typedDefEq_iff_of_hideProofs_eq {policy' : AxiomPolicy} {E' : Env}
    (stable : ∀ us, ext = true → ProjGuardStable pg us)
    (admitted : TypedEnvExt ext pg policy (Env.empty, fun _ => False) (E, eqs))
    (admitted' : TypedEnvExt ext pg policy' (Env.empty, fun _ => False) (E', eqs))
    (same : E.hideProofs = E'.hideProofs) :
    TypedDefEq ext pg E eqs U safety Γ a b A ↔ TypedDefEq ext pg E' eqs U safety Γ a b A := by
  rw [← typedDefEq_hideProofs_iff stable admitted, same, typedDefEq_hideProofs_iff stable admitted']

/-! ## 3. Checking theorems apart from one another -/

theorem TypedEnvExt.trans {s₁ s₂ s₃ : Env × (Equation → Prop)} (h₁ : TypedEnvExt ext pg policy s₁ s₂)
    (h₂ : TypedEnvExt ext pg policy s₂ s₃) : TypedEnvExt ext pg policy s₁ s₃ := by
  induction h₂ with
  | refl => exact h₁
  | step _ last ih => exact .step ih last

/-- A theorem to be checked: its name, universe parameters, statement and proof. -/
structure Claim where
  name : Name
  uvars : Nat
  statement : Expr
  proof : Expr

namespace Claim

/-- The claim as an environment shows it when its proof is hidden. -/
def shown (t : Claim) : ConstInfo := .axiomInfo t.name t.uvars t.statement false

/-- The claim as a declared theorem. -/
def declared (t : Claim) : ConstInfo := .thmInfo t.name t.uvars t.statement t.proof

/-- The check of one claim against what `V` shows. -/
structure Checks (ext : Bool) (pg : ProjGuardPolicy) (V : Env) (eqs : Equation → Prop) (t : Claim) :
    Prop where
  notQuot : isQuotFamily t.name = false
  scopeStatement : t.statement.LevelWF t.uvars
  scopeProof : t.proof.LevelWF t.uvars
  typed : ∃ u : VLevel, u ≈ .zero ∧
    TypedHasType ext pg V eqs t.uvars .safe [] t.statement (.sort u) ∧
      TypedHasType ext pg V eqs t.uvars .safe [] t.proof t.statement

/-- Each claim of the list checks against `V` and the statements of the claims before it. -/
def AllCheck (ext : Bool) (pg : ProjGuardPolicy) (eqs : Equation → Prop) : Env → List Claim → Prop
  | _, [] => True
  | V, t :: rest => t.Checks ext pg V eqs ∧ AllCheck ext pg eqs (V.extend t.shown) rest

end Claim

theorem Env.View.extend_claim (h : V.View E) (t : Claim) :
    (V.extend t.shown).View (E.extend t.declared) := by
  intro c shown found
  rw [Env.lookup_extend] at found
  rw [Env.lookup_extend]
  change (if c = t.name then _ else _) = _ at found
  change ∃ ci, (if c = t.name then _ else _) = _ ∧ _
  split at found
  · next here =>
    cases found
    exact ⟨t.declared, ite_eq_left here, t.declared.hideProof_shownOf⟩
  · next other =>
    obtain ⟨ci, hc, s⟩ := h found
    exact ⟨ci, (ite_eq_right other).trans hc, s⟩

/-- **Theorems can be checked in any order.** Each check sees only the statements of the theorems
before it, so no check waits for the proof in another; together they admit the list. -/
theorem TypedEnvExt.addTheorems : ∀ {claims : List Claim} {V E : Env}, V.View E →
    Claim.AllCheck ext pg eqs V claims → (∀ t ∈ claims, E.lookup t.name = none) →
    (claims.map Claim.name).Nodup →
    TypedEnvExt ext pg policy (E, eqs) ((claims.map Claim.declared).foldl Env.extend E, eqs)
  | [], _, _, _, _, _, _ => .refl _
  | t :: rest, V, E, view, checks, fresh, distinct => by
    obtain ⟨⟨notQuot, scopeS, scopeP, u, hu, hty, hval⟩, later⟩ := checks
    obtain ⟨notIn, distinct⟩ := List.nodup_cons.mp distinct
    have first : TypedDeclStep ext pg policy (E, eqs) (E.extend t.declared, eqs) :=
      .addThm t.name t.uvars t.statement t.proof u (fresh t List.mem_cons_self) notQuot scopeS scopeP
        (hty.ofView view fun _ h => h) hu (hval.ofView view fun _ h => h)
    have others := TypedEnvExt.addTheorems (view.extend_claim t) later
      (fun s hs => by
        have other : s.name ≠ t.name := fun same => notIn (same ▸ List.mem_map_of_mem hs)
        rw [Env.lookup_extend]
        exact (ite_eq_right other).trans (fresh s (List.mem_cons_of_mem _ hs))) distinct
    exact TypedEnvExt.trans (.step (.refl _) first) others

/-! ## 4. Elimination does not read a proof -/

/-- **An application to a proof computes as on any other proof of the proposition.** If `f c`
computes to `r`, so does `f h`, for every proof `h` of the same proposition `P`. -/
theorem TypedDefEq.app_proof {f P B h c r : Expr}
    (prop : TypedHasType ext pg E eqs U safety Γ P (.sort .zero))
    (hf : TypedHasType ext pg E eqs U safety Γ f (.forallE P B))
    (hh : TypedHasType ext pg E eqs U safety Γ h P) (hc : TypedHasType ext pg E eqs U safety Γ c P)
    (computes : TypedDefEq ext pg E eqs U safety Γ (.app f c) r (B.inst c)) :
    TypedDefEq ext pg E eqs U safety Γ (.app f h) r (B.inst c) :=
  (TypedDefEq.appDF hf (.proofIrrel prop hc hh)).symm.trans computes

end Mettapedia.Languages.Lean.Spec
