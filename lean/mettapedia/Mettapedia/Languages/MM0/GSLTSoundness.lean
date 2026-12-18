module

public import Mettapedia.Languages.MM0.GSLTPresentation

/-!
# General Soundness: Literal MM0 Derivability → Native-Binder GSLT Presentation

For every MM0 table `T` passing `tableWF T = true` (definition-free, well-formed sorts,
terms with no return dependencies, and well-formed axioms), we prove:

1. `readTerm_eq_some_iff`: the computable reader `readTerm` matches `ReadsTerm` exactly.
2. `ReadsTerm.congr_env` and `ReadsTerm.strengthen`: environment congruence and intrinsic
   GSLT context strengthening from MM0 disjointness (`¬ HasVar`).
3. `ReadsTerm.instantiate_substitute`: MM0 admissible simultaneous substitution commutes
   with GSLT contextual metavariable instantiation (`ContextualFamily.instantiate`).
4. `ReadsTerm.of_hasType`: every saturated well-typed MM0 preterm reads as a unique
   native-binder GSLT term in `(ctxBoundData, ctxRegularFrame)`.
5. **`derives_sound` / `derives_with_dummies_sound` (Theorem (i))**: literal
   `Kernel.Derives` in `T` (with or without non-strict, non-free dummy variables)
   implies `Presentation.Holds` in `withHypotheses (mm0Presentation T) hypsJ`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.GSLTPresentation

open Mettapedia.OSLF.Binding (Signature Ctx Var Term Args MetaArity Ren Sub
  rename renameArgs weaken weakenVar liftRen liftSub argsToSub
  rename_id rename_comp bind_id bind_rename rename_bind bind_comp sameVar sameVar_self)
open Mettapedia.OSLF.Binding.ContextualFamily (signature Assignment generator
  instantiate instantiateArgs instantiate_rename instantiate_generator instantiate_identity
  instantiate_comp argsToSub_instantiateArgs Judgment Operator)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.GSLT.Compilation.Hosting.Premises (ContextualInference)
open Mettapedia.GSLT.Compilation.Correctness (Presentation)
open Mettapedia.Languages.MM0.Kernel

/-! ## Helper lemmas on `OSLF.Binding` variables, renamings, and `spine` -/

theorem sameVar_eq {S : Signature} {Γ : Ctx S} :
    ∀ {s₁ s₂ : S.Srt} {v₁ : Var Γ s₁} {v₂ : Var Γ s₂},
      sameVar v₁ v₂ = true → s₁ = s₂ ∧ HEq v₁ v₂ := by
  intro s₁ s₂ v₁ v₂ h
  induction v₁ with
  | zero =>
      cases v₂ with
      | zero => exact ⟨rfl, HEq.rfl⟩
      | succ _ => simp [sameVar] at h
  | succ w₁ ih =>
      cases v₂ with
      | zero => simp [sameVar] at h
      | succ w₂ =>
          simp only [sameVar] at h
          obtain ⟨rfl, heq⟩ := ih h
          cases heq
          exact ⟨rfl, HEq.rfl⟩

theorem sameVar_symm {S : Signature} {Γ : Ctx S} :
    ∀ {s₁ s₂ : S.Srt} (v₁ : Var Γ s₁) (v₂ : Var Γ s₂),
      sameVar v₁ v₂ = sameVar v₂ v₁ := by
  intro s₁ s₂ v₁
  induction v₁ with
  | zero => intro v₂; cases v₂ <;> rfl
  | succ w₁ ih => intro v₂; cases v₂ with | zero => rfl | succ w₂ => exact ih w₂

/-- Substituting variables via a renaming equals `rename`. -/
theorem bind_of_ren {S : Signature} {Γ Δ : Ctx S} (r : Ren S Γ Δ) :
    ∀ {s : S.Srt} (t : Term S Γ s),
      OSLF.Binding.bind (fun s' v => Term.var (r s' v)) t = rename r t := by
  intro s t
  have := bind_rename (S := S) r (fun _ v => Term.var v) t
  rw [bind_id] at this
  exact this.symm

theorem spineAux_eq_applyArgs (e : Preterm) (acc : List Preterm) :
    Preterm.applyArgs (spineAux e acc).1 (spineAux e acc).2 = Preterm.applyArgs e acc := by
  induction e generalizing acc with
  | var _ => rfl
  | term _ => rfl
  | app f a ihf _ =>
      simp only [spineAux, ihf]
      rfl

theorem spine_eq_applyArgs (e : Preterm) :
    Preterm.applyArgs (spine e).1 (spine e).2 = e :=
  spineAux_eq_applyArgs e []

theorem spine_eq_var_iff (e : Preterm) (i : Nat) :
    spine e = (.var i, []) ↔ e = .var i := by
  constructor
  · intro h
    have := spine_eq_applyArgs e
    rw [h] at this
    exact this.symm
  · rintro rfl; rfl

theorem spine_eq_term_iff (e : Preterm) (tid : Nat) (args : List Preterm) :
    spine e = (.term tid, args) ↔ e = Preterm.applyArgs (.term tid) args := by
  constructor
  · intro h
    have := spine_eq_applyArgs e
    rw [h] at this
    exact this.symm
  · rintro rfl
    exact spine_applyArgs_term tid args

theorem pretermSize_applyArgs (h : Preterm) (args : List Preterm) :
    pretermSize (Preterm.applyArgs h args) =
      pretermSize h + args.foldr (fun a acc => pretermSize a + acc + 1) 0 := by
  induction args generalizing h with
  | nil => simp [Preterm.applyArgs]
  | cons a rest ih =>
      simp only [Preterm.applyArgs, ih, pretermSize, List.foldr_cons]
      omega

theorem occurs_applyArgs_arg {i : Nat} {fn : Preterm} {args : List Preterm} {a : Preterm}
    (hmem : a ∈ args) (hoc : Preterm.Occurs i a) :
    Preterm.Occurs i (Preterm.applyArgs fn args) := by
  induction args generalizing fn with
  | nil => cases hmem
  | cons b rest ih =>
      rcases List.mem_cons.mp hmem with rfl | hrest
      · clear ih hmem
        suffices ∀ (g : Preterm), Preterm.Occurs i g → Preterm.Occurs i (Preterm.applyArgs g rest) from
          this (.app fn a) (.argument hoc)
        induction rest with
        | nil => intro g hg; exact hg
        | cons c cs ihc => intro g hg; exact ihc (Preterm.app g c) (Preterm.Occurs.function hg)
      · exact ih hrest

/-- Fuel required by `readArgsFuel` for a regular-argument list. -/
def argsFuel (rs : List (Finset Nat × Preterm)) : Nat :=
  rs.foldr (fun p acc => 2 * pretermSize p.2 + acc + 2) 1

theorem collectRegularArgs_argsFuel_le (td : TermDecl) :
    ∀ {bs : Context} {args : List Preterm} {rs : List (Finset Nat × Preterm)},
      collectRegularArgs td bs args = some rs →
      argsFuel rs ≤ 2 * args.foldr (fun a acc => pretermSize a + acc + 1) 0 + 1 := by
  intro bs
  induction bs with
  | nil =>
      intro args rs h
      cases args with
      | nil => cases h; simp [argsFuel]
      | cons _ _ => cases h
  | cons b bs ih =>
      intro args rs h
      cases args with
      | nil => cases b <;> cases h
      | cons a args =>
          cases b with
          | bound _ =>
              have := ih h
              simp only [List.foldr_cons]
              omega
          | regular _ _ =>
              simp only [collectRegularArgs, Bind.bind, Option.bind] at h
              cases hr : collectRegularArgs td bs args with
              | none => simp [hr] at h
              | some rest =>
                  simp only [hr, Option.some.injEq] at h
                  subst rs
                  have := ih hr
                  simp only [argsFuel, List.foldr_cons] at this ⊢
                  omega

/-! ## Determinism and exact fuel equivalence (`readTerm_eq_some_iff`) -/

theorem ReadsTerm.deterministic {T : Theory} {B : Frame (mm0Sig T)} {regMap : RegMap T B}
    {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ} {e : Preterm}
    {s₁ s₂ : MM0Sort T}
    {t₁ : Term (signature (mm0Sig T) B.arity) Γ s₁}
    {t₂ : Term (signature (mm0Sig T) B.arity) Γ s₂}
    (h₁ : ReadsTerm regMap env e s₁ t₁) (h₂ : ReadsTerm regMap env e s₂ t₂) :
    s₁ = s₂ ∧ HEq t₁ t₂ := by
  induction h₁ using ReadsTerm.rec
      (motive_2 := fun {Γ} env td bargs as rs gargs₁ _ =>
        ∀ {gargs₂ : Args (signature (mm0Sig T) B.arity) as Γ},
          ReadsArgs regMap env td bargs as rs gargs₂ → gargs₁ = gargs₂)
      generalizing s₂ with
  | @bvar Γ env i s₁ v₁ hv₁ =>
      generalize he : Preterm.var i = e' at h₂
      cases h₂ with
      | bvar hv₂ =>
          cases he
          have h := Option.some.inj (hv₁.symm.trans hv₂)
          cases h
          exact ⟨rfl, HEq.rfl⟩
      | rvar hnone _ _ => cases he; rw [hv₁] at hnone; cases hnone
      | term op _ _ _ =>
          have := (spine_eq_term_iff (.var i) op.id _).mpr he
          simp [spine_var] at this
  | @rvar Γ env i name depIdxs vargs hnone₁ hreg₁ hargs₁ =>
      generalize he : Preterm.var i = e' at h₂
      cases h₂ with
      | bvar hv₂ => cases he; rw [hnone₁] at hv₂; cases hv₂
      | rvar _ hreg₂ hargs₂ =>
          cases he
          have hr := Option.some.inj (hreg₁.symm.trans hreg₂)
          cases hr
          have ha := Option.some.inj (hargs₁.symm.trans hargs₂)
          subst ha
          exact ⟨rfl, HEq.rfl⟩
      | term op _ _ _ =>
          have := (spine_eq_term_iff (.var i) op.id _).mpr he
          simp [spine_var] at this
  | @term Γ env s₁ op₁ args₁ bargs₁ rargs₁ gargs₁ hb₁ hr₁ _ ih =>
      generalize he : Preterm.applyArgs (.term op₁.id) args₁ = e' at h₂
      cases h₂ with
      | bvar _ =>
          have := (spine_eq_term_iff (.var _) op₁.id args₁).mpr he.symm
          simp [spine_var] at this
      | rvar _ _ _ =>
          have := (spine_eq_term_iff (.var _) op₁.id args₁).mpr he.symm
          simp [spine_var] at this
      | @term _ _ s₂ op₂ args₂ bargs₂ rargs₂ gargs₂ hb₂ hr₂ hargs₂ =>
          have hsp := (spine_applyArgs_term op₁.id args₁).symm.trans
            ((congrArg spine he).trans (spine_applyArgs_term op₂.id args₂))
          simp only [Prod.mk.injEq, Preterm.term.injEq] at hsp
          rcases hsp with ⟨hid, rfl⟩
          have hd : op₁.decl = op₂.decl := Option.some.inj (op₁.found.symm.trans (hid ▸ op₂.found))
          have hs : s₁ = s₂ := Subtype.ext (op₁.retSort.symm.trans ((congrArg TermDecl.resultSort hd).trans op₂.retSort))
          subst hs
          have hop : op₁ = op₂ := MM0Op.ext hid
          subst hop
          have hbe : bargs₁ = bargs₂ := Option.some.inj (hb₁.symm.trans hb₂)
          subst hbe
          have hre : rargs₁ = rargs₂ := Option.some.inj (hr₁.symm.trans hr₂)
          subst hre
          have hge := ih hargs₂
          subst hge
          exact ⟨rfl, HEq.rfl⟩
  | nil =>
      rename_i h₂
      cases h₂
      rfl
  | @cons Γ env td bargs bs s as' deps arg rs' xs₁ t₁ rest₁ hbl₁ _ _ ihHead ihTail =>
      rename_i h₂
      cases h₂ with
      | @cons _ _ _ _ _ _ _ _ _ _ xs₂ t₂ rest₂ hbl₂ hhead₂ htail₂ =>
          have hxs : xs₁ = xs₂ := Option.some.inj (hbl₁.symm.trans hbl₂)
          subst hxs
          have ht := eq_of_heq (ihHead hhead₂).2
          subst ht
          have hr := ihTail htail₂
          subst hr
          rfl

theorem ReadsTerm.eval_fuel {T : Theory} {B : Frame (mm0Sig T)} {regMap : RegMap T B}
    {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ} {e : Preterm} {s : MM0Sort T}
    {t : Term (signature (mm0Sig T) B.arity) Γ s}
    (h : ReadsTerm regMap env e s t) :
    ∀ fuel, 2 * pretermSize e + 1 ≤ fuel → readTermFuel regMap fuel env e = some ⟨s, t⟩ := by
  induction h using ReadsTerm.rec
      (motive_2 := fun {Γ} env td bargs as rs gargs _ =>
        ∀ fuel, argsFuel rs ≤ fuel → readArgsFuel regMap fuel env td bargs as rs = some gargs) with
  | bvar hv =>
      intro fuel hf
      cases fuel with
      | zero => omega
      | succ k => simp [readTermFuel, spine_var, hv]
  | rvar hnone hreg hargs =>
      intro fuel hf
      cases fuel with
      | zero => omega
      | succ k => simp [readTermFuel, spine_var, hnone, hreg, hargs]
  | @term Γ env s op args bargs rargs gargs hb hr _ ih =>
      intro fuel hf
      cases fuel with
      | zero => omega
      | succ k =>
          have hsz := pretermSize_applyArgs (.term op.id) args
          have hbound := collectRegularArgs_argsFuel_le op.decl hr
          have hk : argsFuel rargs ≤ k := by
            simp only [pretermSize] at hsz
            omega
          have hret : mkSort? T op.decl.resultSort = some s := by
            rw [op.retSort]
            exact mkSort?_of_isSome s.property
          have hargsEq := ih k hk
          simp only [readTermFuel, spine_applyArgs_term]
          split
          · rename_i htd; rw [op.found] at htd; cases htd
          · rename_i td htd
            have htdEq : td = op.decl := Option.some.inj (htd.symm.trans op.found)
            subst htdEq
            split
            · rename_i retSort ar hret' har'
              have hsEq : retSort = s := Option.some.inj (hret'.symm.trans hret)
              have harEq : ar = op.arity := Option.some.inj (har'.symm.trans op.arityOk)
              subst hsEq; subst harEq
              simp only [hb, hr, hargsEq, Bind.bind, Option.bind]
            · rename_i hfail
              exact False.elim (hfail s op.arity hret op.arityOk)
  | nil =>
      rename_i fuel _
      cases fuel <;> rfl
  | @cons Γ env td bargs bs s as' deps arg rs' xs t rest hbl _ _ ihHead ihTail =>
      rename_i fuel hf
      cases fuel with
      | zero => simp [argsFuel] at hf
      | succ k =>
          simp only [argsFuel, List.foldr_cons] at hf
          have hheadEq := ihHead k (by omega)
          have htailEq := ihTail k (by simp only [argsFuel]; omega)
          simp only [readArgsFuel]
          split
          · rename_i hbl'; rw [hbl] at hbl'; cases hbl'
          · rename_i xs' hbl'
            have hxsEq : xs' = xs := Option.some.inj (hbl'.symm.trans hbl)
            subst hxsEq
            simp [hheadEq, htailEq]

mutual

theorem readTermFuel_sound {T : Theory} {B : Frame (mm0Sig T)} {regMap : RegMap T B} :
    ∀ (fuel : Nat) {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ} {e : Preterm}
      {s : MM0Sort T} {t : Term (signature (mm0Sig T) B.arity) Γ s},
      readTermFuel regMap fuel env e = some ⟨s, t⟩ →
      ReadsTerm regMap env e s t
  | 0, _, _, _, _, _, h => by cases h
  | fuel + 1, Γ, env, e, s, t, h => by
      unfold readTermFuel at h
      cases hsp : spine e with
      | mk hd args =>
          rw [hsp] at h
          cases hd with
          | var i =>
              cases args with
              | cons _ _ => cases h
              | nil =>
                  have he : e = .var i := (spine_eq_var_iff e i).mp hsp
                  subst he
                  dsimp only at h
                  cases hev : env i with
                  | some sv =>
                      rw [hev] at h
                      rcases sv with ⟨s', v⟩
                      cases h
                      exact .bvar hev
                  | none =>
                      rw [hev] at h
                      cases hrg : regMap i with
                      | none => rw [hrg] at h; cases h
                      | some p =>
                          rw [hrg] at h
                          rcases p with ⟨name, depIdxs⟩
                          simp only [Bind.bind, Option.bind] at h
                          cases hva : lookupVarArgs (S := mm0Sig T) (decl := B.arity) env (B.arity name).1 depIdxs with
                          | none => rw [hva] at h; cases h
                          | some vargs =>
                              rw [hva] at h
                              cases h
                              exact .rvar hev hrg hva
          | app _ _ => cases h
          | term tid =>
              have he : e = Preterm.applyArgs (.term tid) args := (spine_eq_term_iff e tid args).mp hsp
              subst he
              dsimp only at h
              split at h
              · cases h
              · rename_i td htd
                split at h
                · rename_i retSort ar hret har
                  split at h
                  · rename_i bargs rargs hb hr
                    simp only [Bind.bind, Option.bind] at h
                    cases hga : readArgsFuel regMap fuel env td bargs ar rargs with
                    | none => rw [hga] at h; cases h
                    | some gargs =>
                        rw [hga] at h
                        cases h
                        exact .term ⟨tid, td, htd, (mkSort?_eq_some hret).symm, ar, har⟩
                          hb hr (readArgsFuel_sound fuel hga)
                  · cases h
                · cases h

theorem readArgsFuel_sound {T : Theory} {B : Frame (mm0Sig T)} {regMap : RegMap T B} :
    ∀ (fuel : Nat) {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ}
      {td : TermDecl} {bargs : List (Nat × Nat × MM0Sort T)}
      {as : List (List (MM0Sort T) × MM0Sort T)} {rs : List (Finset Nat × Preterm)}
      {gargs : Args (signature (mm0Sig T) B.arity) as Γ},
      readArgsFuel regMap fuel env td bargs as rs = some gargs →
      ReadsArgs regMap env td bargs as rs gargs
  | fuel, _, _, _, _, [], [], gargs, h => by
      cases fuel <;> (simp only [readArgsFuel] at h; cases h; exact .nil)
  | 0, _, _, _, _, _ :: _, _ :: _, _, h => by cases h
  | fuel, _, _, _, _, [], _ :: _, _, h => by cases fuel <;> cases h
  | fuel, _, _, _, _, _ :: _, [], _, h => by cases fuel <;> cases h
  | fuel + 1, Γ, env, td, bargs, (bs, s) :: as', (deps, arg) :: rs', gargs, h => by
      unfold readArgsFuel at h
      split at h
      · cases h
      · rename_i xs hbl
        cases hhd : readTermFuel regMap fuel (VarEnv.extend xs env) arg with
        | none => rw [hhd] at h; cases h
        | some st =>
            rw [hhd] at h
            rcases st with ⟨s', t⟩
            by_cases hs : s' = s
            · subst hs
              simp only [↓reduceDIte] at h
              cases htl : readArgsFuel regMap fuel env td bargs as' rs' with
              | none => rw [htl] at h; cases h
              | some rest =>
                  rw [htl] at h
                  cases h
                  exact .cons hbl (readTermFuel_sound fuel hhd) (readArgsFuel_sound fuel htl)
            · simp [hs] at h

end

/-- **Exact equivalence between computable `readTerm` and declarative `ReadsTerm`.** -/
theorem readTerm_eq_some_iff {T : Theory} {B : Frame (mm0Sig T)} (regMap : RegMap T B)
    {Γ : Ctx (mm0Sig T)} (env : VarEnv (mm0Sig T) Γ) (e : Preterm)
    (s : MM0Sort T) (t : Term (signature (mm0Sig T) B.arity) Γ s) :
    readTerm regMap env e = some ⟨s, t⟩ ↔ ReadsTerm regMap env e s t :=
  ⟨readTermFuel_sound _, fun h => h.eval_fuel _ (by omega)⟩

theorem readTermAt_eq_some_iff {T : Theory} {B : Frame (mm0Sig T)} (regMap : RegMap T B)
    {Γ : Ctx (mm0Sig T)} (env : VarEnv (mm0Sig T) Γ) (s : MM0Sort T) (e : Preterm)
    (t : Term (signature (mm0Sig T) B.arity) Γ s) :
    readTermAt regMap env s e = some t ↔ ReadsTerm regMap env e s t := by
  unfold readTermAt
  constructor
  · intro h
    cases hr : readTerm regMap env e with
    | none => simp [hr] at h
    | some st =>
        rcases st with ⟨s', t'⟩
        simp only [hr, Bind.bind, Option.bind] at h
        by_cases hs : s' = s
        · subst hs
          simp only [↓reduceDIte, Option.some.injEq] at h
          subst h
          exact (readTerm_eq_some_iff regMap env e s' t').mp hr
        · simp [hs] at h
  · intro h
    rw [(readTerm_eq_some_iff regMap env e s t).mpr h]
    simp

theorem readJudgment_eq_some_iff {T : Theory} {B : Frame (mm0Sig T)} (regMap : RegMap T B)
    {Γ : Ctx (mm0Sig T)} (env : VarEnv (mm0Sig T) Γ) (hHead : MM0Head T) (e : Preterm)
    (j : Judgment (mm0JudgeArity T) B) :
    readJudgment regMap env hHead e = some j ↔
      ∃ t : Term (signature (mm0Sig T) B.arity) Γ hHead.val,
        ReadsTerm regMap env e hHead.val t ∧ j = ⟨hHead, Γ, .cons t .nil⟩ := by
  unfold readJudgment
  constructor
  · intro h
    cases hr : readTermAt regMap env hHead.val e with
    | none => simp [hr] at h
    | some t =>
        simp only [hr, Bind.bind, Option.bind, Option.some.injEq] at h
        exact ⟨t, (readTermAt_eq_some_iff regMap env hHead.val e t).mp hr, h.symm⟩
  · rintro ⟨t, hr, rfl⟩
    rw [(readTermAt_eq_some_iff regMap env hHead.val e t).mpr hr]
    rfl

/-! ## Strengthening and environment congruence (`ReadsTerm.strengthen`, `congr_env`) -/

theorem lookupVarArgs_strengthen {S : Signature} {V : Type} {decl : V → MetaArity S}
    {Γ_sub Γ : Ctx S} [DecidableEq S.Srt] (r : Ren S Γ_sub Γ)
    (env_sub : VarEnv S Γ_sub) (env : VarEnv S Γ) :
    ∀ (bs : List S.Srt) (is : List Nat)
      (args : Args (signature S decl) (bs.map fun s => ([], s)) Γ),
      lookupVarArgs (S := S) (decl := decl) env bs is = some args →
      (∀ i ∈ is, env i = VarEnv.mapRen r env_sub i) →
      ∃ args_sub,
        lookupVarArgs (S := S) (decl := decl) env_sub bs is = some args_sub ∧
        renameArgs (S := signature S decl) r args_sub = args := by
  intro bs
  induction bs with
  | nil =>
      intro is args h _
      cases is with
      | nil => cases h; exact ⟨.nil, rfl, rfl⟩
      | cons _ _ => cases h
  | cons s bs ih =>
      intro is args h hmatch
      cases is with
      | nil => cases h
      | cons i is =>
          simp only [lookupVarArgs, Bind.bind, Option.bind] at h
          have hi := hmatch i List.mem_cons_self
          rw [hi] at h
          cases hsub : env_sub i with
          | none => simp [VarEnv.mapRen, hsub] at h
          | some sv =>
              rcases sv with ⟨s', v⟩
              simp only [VarEnv.mapRen, hsub, Option.map_some] at h
              by_cases hs : s' = s
              · subst hs
                simp only [↓reduceDIte] at h
                cases hrest : lookupVarArgs (S := S) (decl := decl) env bs is with
                | none => rw [hrest] at h; cases h
                | some rest =>
                    rw [hrest] at h
                    cases h
                    obtain ⟨rest_sub, hrest_sub, hren_rest⟩ :=
                      ih is rest hrest (fun j hj => hmatch j (List.mem_cons_of_mem _ hj))
                    refine ⟨.cons (.var v) rest_sub, ?_, ?_⟩
                    · simp [lookupVarArgs, hsub, hrest_sub]
                    · simp [renameArgs, rename, liftRen, hren_rest]
              · simp [hs] at h

/-- **Strengthening of `ReadsTerm`**: if `env` agrees with `VarEnv.mapRen r env_sub` on every
MM0 index that occurs in `e` (directly or as a dependency of a regular variable in `e`),
then `ReadsTerm` factors through `rename r`. -/
theorem ReadsTerm.strengthen {T : Theory} {B : Frame (mm0Sig T)} {regMap : RegMap T B}
    {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ} {e : Preterm} {s : MM0Sort T}
    {t : Term (signature (mm0Sig T) B.arity) Γ s}
    (h : ReadsTerm regMap env e s t) :
    ∀ {Γ_sub : Ctx (mm0Sig T)} (r : Ren (mm0Sig T) Γ_sub Γ) (env_sub : VarEnv (mm0Sig T) Γ_sub),
      (∀ i, Preterm.Occurs i e →
        (env i = VarEnv.mapRen r env_sub i) ∧
        (∀ name depIdxs, env i = none → regMap i = some ⟨name, depIdxs⟩ →
          ∀ d ∈ depIdxs, env d = VarEnv.mapRen r env_sub d)) →
      ∃ t_sub, ReadsTerm regMap env_sub e s t_sub ∧
        rename (S := signature (mm0Sig T) B.arity) r t_sub = t := by
  induction h using ReadsTerm.rec
      (motive_2 := fun {Γ} env td bargs as rs gargs _ =>
        ∀ {Γ_sub : Ctx (mm0Sig T)} (r : Ren (mm0Sig T) Γ_sub Γ) (env_sub : VarEnv (mm0Sig T) Γ_sub),
          (∀ p ∈ rs, ∀ i, Preterm.Occurs i p.2 →
            (env i = VarEnv.mapRen r env_sub i) ∧
            (∀ name depIdxs, env i = none → regMap i = some ⟨name, depIdxs⟩ →
              ∀ d ∈ depIdxs, env d = VarEnv.mapRen r env_sub d)) →
          ∃ gargs_sub, ReadsArgs regMap env_sub td bargs as rs gargs_sub ∧
            renameArgs (S := signature (mm0Sig T) B.arity) r gargs_sub = gargs) with
  | @bvar Γ env i s v hv =>
      intro Γ_sub r env_sub hmatch
      have h0 := (hmatch i .var).1
      rw [hv] at h0
      cases hsub : env_sub i with
      | none => simp [VarEnv.mapRen, hsub] at h0
      | some sv =>
          rcases sv with ⟨s', v'⟩
          simp only [VarEnv.mapRen, hsub, Option.map_some, Option.some.injEq] at h0
          cases h0
          exact ⟨.var v', .bvar hsub, rfl⟩
  | @rvar Γ env i name depIdxs vargs hnone hreg hargs =>
      intro Γ_sub r env_sub hmatch
      have h0 := hmatch i .var
      have hsubNone : env_sub i = none := by
        have := h0.1
        rw [hnone] at this
        cases hs : env_sub i with
        | none => rfl
        | some _ => simp [VarEnv.mapRen, hs] at this
      obtain ⟨vargs_sub, hv_sub, hren_v⟩ :=
        lookupVarArgs_strengthen r env_sub _ _ _ _ hargs (h0.2 _ _ hnone hreg)
      exact ⟨.op (.inr (.mk _)) vargs_sub, .rvar hsubNone hreg hv_sub, by simp [rename, hren_v]⟩
  | @term Γ env s op args bargs rargs gargs hb hr _ ih =>
      intro Γ_sub r env_sub hmatch
      have hsubMatch : ∀ p ∈ rargs, ∀ i, Preterm.Occurs i p.2 →
          (env i = VarEnv.mapRen r env_sub i) ∧
          (∀ name depIdxs, env i = none → regMap i = some ⟨name, depIdxs⟩ →
            ∀ d ∈ depIdxs, env d = VarEnv.mapRen r env_sub d) := by
        intro p hp i hi
        exact hmatch i (occurs_applyArgs_arg (collectRegularArgs_mem op.decl hr p hp) hi)
      obtain ⟨gargs_sub, hga_sub, hren_g⟩ := ih r env_sub hsubMatch
      exact ⟨.op (.inl op) gargs_sub, .term op hb hr hga_sub,
        congrArg (Term.op (S := signature (mm0Sig T) B.arity) (.inl op)) hren_g⟩
  | nil =>
      exact ⟨.nil, .nil, rfl⟩
  | @cons Γ env td bargs bs s as' deps arg rs' xs t rest hbl _ _ ihHead ihTail =>
      rename_i Γ_sub r env_sub hmatch
      have hrenExt : VarEnv.mapRen (S := mm0Sig T) (liftRen r (xs.map Prod.snd))
          (VarEnv.extend xs env_sub) = VarEnv.extend xs (VarEnv.mapRen r env_sub) :=
        VarEnv.mapRen_extend (S := mm0Sig T) r env_sub xs
      have hExtEq : ∀ k, env k = VarEnv.mapRen r env_sub k →
          VarEnv.extend xs env k =
            VarEnv.mapRen (S := mm0Sig T) (liftRen r (xs.map Prod.snd)) (VarEnv.extend xs env_sub) k := by
        intro k hk
        rw [hrenExt]
        suffices ∀ (ys : List (Nat × MM0Sort T)),
            VarEnv.extend ys env k = VarEnv.extend ys (VarEnv.mapRen r env_sub) k from this xs
        intro ys
        induction ys with
        | nil => exact hk
        | cons x xs' ihx =>
            rcases x with ⟨xn, xsrt⟩
            simp only [VarEnv.extend, VarEnv.cons]
            split
            · rfl
            · rw [ihx]
      have hheadMatch : ∀ i, Preterm.Occurs i arg →
          (VarEnv.extend xs env i =
            VarEnv.mapRen (S := mm0Sig T) (liftRen r (xs.map Prod.snd)) (VarEnv.extend xs env_sub) i) ∧
          (∀ name depIdxs, VarEnv.extend xs env i = none → regMap i = some ⟨name, depIdxs⟩ →
            ∀ d ∈ depIdxs, VarEnv.extend xs env d =
              VarEnv.mapRen (S := mm0Sig T) (liftRen r (xs.map Prod.snd)) (VarEnv.extend xs env_sub) d) := by
        intro i hi
        have hm := hmatch (deps, arg) List.mem_cons_self i hi
        refine ⟨hExtEq i hm.1, ?_⟩
        intro name depIdxs hextNone hreg d hd
        have henvNone : env i = none := by
          suffices ∀ (ys : List (Nat × MM0Sort T)), VarEnv.extend ys env i = none → env i = none from
            this xs hextNone
          intro ys
          induction ys with
          | nil => exact id
          | cons x xs' ihx =>
              intro h0
              rcases x with ⟨xn, xsrt⟩
              simp only [VarEnv.extend, VarEnv.cons] at h0
              split at h0
              · cases h0
              · cases hex : VarEnv.extend xs' env i with
                | none => exact ihx hex
                | some _ => simp [hex] at h0
        exact hExtEq d (hm.2 name depIdxs henvNone hreg d hd)
      obtain ⟨t_sub, ht_sub, hren_t⟩ := ihHead (liftRen r (xs.map Prod.snd)) (VarEnv.extend xs env_sub) hheadMatch
      obtain ⟨rest_sub, hrest_sub, hren_rest⟩ :=
        ihTail r env_sub (fun p hp => hmatch p (List.mem_cons_of_mem _ hp))
      have hsnd : xs.map Prod.snd = bs := buildBinderList_map_snd bargs hbl
      have hcast :
          rename (S := signature (mm0Sig T) B.arity) (liftRen r bs) (hsnd ▸ t_sub) = hsnd ▸ t := by
        subst hsnd; exact hren_t
      refine ⟨.cons (hsnd ▸ t_sub) rest_sub, .cons hbl ht_sub hrest_sub, ?_⟩
      change Args.cons (rename (S := signature (mm0Sig T) B.arity) (liftRen r bs) (hsnd ▸ t_sub))
          (renameArgs (S := signature (mm0Sig T) B.arity) r rest_sub) =
        Args.cons (hsnd ▸ t) rest
      rw [hcast, hren_rest]

/-- **Environment congruence for `ReadsTerm`**: if `env₁` and `env₂` agree on every
MM0 index occurring in `e` and every dependency of every regular variable occurring in `e`,
then `ReadsTerm` transfers unchanged. -/
theorem ReadsTerm.congr_env {T : Theory} {B : Frame (mm0Sig T)} {regMap : RegMap T B}
    {Γ : Ctx (mm0Sig T)} {env₁ env₂ : VarEnv (mm0Sig T) Γ} {e : Preterm} {s : MM0Sort T}
    {t : Term (signature (mm0Sig T) B.arity) Γ s}
    (h : ReadsTerm regMap env₁ e s t)
    (hagree : ∀ i, Preterm.Occurs i e →
      env₁ i = env₂ i ∧
      (∀ name depIdxs, env₁ i = none → regMap i = some ⟨name, depIdxs⟩ →
        ∀ d ∈ depIdxs, env₁ d = env₂ d)) :
    ReadsTerm regMap env₂ e s t := by
  have hmatch : ∀ i, Preterm.Occurs i e →
      env₁ i = VarEnv.mapRen (fun _ v => v) env₂ i ∧
      (∀ name depIdxs, env₁ i = none → regMap i = some ⟨name, depIdxs⟩ →
        ∀ d ∈ depIdxs, env₁ d = VarEnv.mapRen (fun _ v => v) env₂ d) := by
    rw [VarEnv.mapRen_id]
    exact hagree
  obtain ⟨t', ht', hren⟩ := h.strengthen (fun _ v => v) env₂ hmatch
  have hid : t' = t := (rename_id (S := signature (mm0Sig T) B.arity) t').symm.trans hren
  subst hid
  exact ht'

/-! ## Substitution commutation (`ReadsTerm.instantiate_substitute`) -/

/-- Build a renaming from `bs` into `Γ` directly from a successful `lookupVarArgs`. -/
def lookupVarArgsRen {S : Signature} {V : Type} {decl : V → MetaArity S} {Γ : Ctx S}
    [DecidableEq S.Srt] {env : VarEnv S Γ} :
    ∀ {bs : List S.Srt} {is : List Nat}
      {args : Args (signature S decl) (bs.map fun s => ([], s)) Γ},
      lookupVarArgs (S := S) (decl := decl) env bs is = some args →
      Ren S bs Γ
  | [], _, _, _, _, v => nomatch v
  | s :: bs, i :: is, args, h, s', v =>
      match he : env i with
      | none => False.elim (by simp [lookupVarArgs, he] at h)
      | some ⟨s₀, w⟩ =>
          if hs : s₀ = s then
            match v with
            | .zero => hs ▸ w
            | .succ v' =>
                match hrest : lookupVarArgs (S := S) (decl := decl) env bs is with
                | none => False.elim (by simp [lookupVarArgs, he, hrest] at h)
                | some rest => lookupVarArgsRen hrest s' v'
          else False.elim (by simp [lookupVarArgs, he, hs] at h)
  | _ :: _, [], _, h, _, _ => False.elim (by cases h)

theorem argsToSub_lookupVarArgs {S : Signature} {V : Type} {decl : V → MetaArity S} {Γ : Ctx S}
    [DecidableEq S.Srt] {env : VarEnv S Γ} :
    ∀ {bs : List S.Srt} {is : List Nat}
      {args : Args (signature S decl) (bs.map fun s => ([], s)) Γ}
      (h : lookupVarArgs (S := S) (decl := decl) env bs is = some args)
      (s' : S.Srt) (v : Var bs s'),
      argsToSub args s' v = Term.var (S := signature S decl) (lookupVarArgsRen h s' v) := by
  intro bs
  induction bs with
  | nil => intro _ _ _ _ v; exact nomatch v
  | cons s bs ih =>
      intro is args h s' v
      cases is with
      | nil => cases h
      | cons i is =>
          simp only [lookupVarArgs, Bind.bind, Option.bind] at h
          cases he : env i with
          | none => simp [he] at h
          | some sv =>
              rcases sv with ⟨s₀, w⟩
              simp only [he] at h
              by_cases hs : s₀ = s
              · subst hs
                simp only [↓reduceDIte] at h
                cases hrest : lookupVarArgs (S := S) (decl := decl) env bs is with
                | none => rw [hrest] at h; cases h
                | some rest =>
                    rw [hrest] at h
                    cases h
                    cases v with
                    | zero =>
                        unfold lookupVarArgsRen
                        split
                        · rename_i he'; rw [he] at he'; cases he'
                        · rename_i s₁ w₁ he'
                          have h1 : (⟨s₁, w₁⟩ : Σ s : S.Srt, Var Γ s) = ⟨s', w⟩ :=
                            Option.some.inj (he'.symm.trans he)
                          cases h1
                          simp [argsToSub]
                    | succ v' =>
                        unfold lookupVarArgsRen
                        split
                        · rename_i he'; rw [he] at he'; cases he'
                        · rename_i s₁ w₁ he'
                          have h1 : (⟨s₁, w₁⟩ : Σ s : S.Srt, Var Γ s) = ⟨s₀, w⟩ :=
                            Option.some.inj (he'.symm.trans he)
                          cases h1
                          simp only [↓reduceDIte]
                          split
                          · rename_i hr'; rw [hrest] at hr'; cases hr'
                          · rename_i rest' hr'
                            have h2 : rest' = rest := Option.some.inj (hr'.symm.trans hrest)
                            subst h2
                            exact ih hr' s' v'
              · simp [hs] at h

theorem lookupVarArgsRen_spec {S : Signature} {V : Type} {decl : V → MetaArity S} {Γ : Ctx S}
    [DecidableEq S.Srt] {env : VarEnv S Γ} :
    ∀ {bs : List S.Srt} {is : List Nat}
      {args : Args (signature S decl) (bs.map fun s => ([], s)) Γ}
      (h : lookupVarArgs (S := S) (decl := decl) env bs is = some args)
      (k : Nat) (idx : Nat) (s' : S.Srt) (v : Var bs s'),
      is[k]? = some idx →
      (ctxVars bs)[k]? = some ⟨s', v⟩ →
      env idx = some ⟨s', lookupVarArgsRen h s' v⟩ := by
  intro bs
  induction bs with
  | nil => intro _ _ _ _ _ _ v; exact nomatch v
  | cons s bs ih =>
      intro is args h k idx s' v his hcv
      cases is with
      | nil => cases h
      | cons i is =>
          simp only [lookupVarArgs, Bind.bind, Option.bind] at h
          cases he : env i with
          | none => simp [he] at h
          | some sv =>
              rcases sv with ⟨s₀, w⟩
              simp only [he] at h
              by_cases hs : s₀ = s
              · subst hs
                simp only [↓reduceDIte] at h
                cases hrest : lookupVarArgs (S := S) (decl := decl) env bs is with
                | none => rw [hrest] at h; cases h
                | some rest =>
                    rw [hrest] at h
                    cases h
                    cases k with
                    | zero =>
                        simp only [List.getElem?_cons_zero, Option.some.injEq] at his
                        subst idx
                        simp only [ctxVars, List.getElem?_cons_zero, Option.some.injEq] at hcv
                        cases hcv
                        unfold lookupVarArgsRen
                        split
                        · rename_i he'; rw [he] at he'; cases he'
                        · rename_i s₁ w₁ he'
                          have h1 : (⟨s₁, w₁⟩ : Σ s : S.Srt, Var Γ s) = ⟨s', w⟩ :=
                            Option.some.inj (he'.symm.trans he)
                          cases h1
                          simp [he]
                    | succ k' =>
                        simp only [List.getElem?_cons_succ] at his
                        simp only [ctxVars, List.getElem?_cons_succ, List.getElem?_map] at hcv
                        cases hc : (ctxVars bs)[k']? with
                        | none => simp [hc] at hcv
                        | some sw =>
                            rcases sw with ⟨s'', v'⟩
                            simp only [hc, Option.map_some, Option.some.injEq] at hcv
                            cases hcv
                            unfold lookupVarArgsRen
                            split
                            · rename_i he'; rw [he] at he'; cases he'
                            · rename_i s₁ w₁ he'
                              have h1 : (⟨s₁, w₁⟩ : Σ s : S.Srt, Var Γ s) = ⟨s₀, w⟩ :=
                                Option.some.inj (he'.symm.trans he)
                              cases h1
                              simp only [↓reduceDIte]
                              split
                              · rename_i hr'; rw [hrest] at hr'; cases hr'
                              · rename_i rest' hr'
                                have h2 : rest' = rest := Option.some.inj (hr'.symm.trans hrest)
                                subst h2
                                exact ih hr' k' idx s' v' his hc
              · simp [hs] at h

theorem collectBoundArgs_subst {T : Theory} (sub : Substitution) :
    ∀ (pos : Nat) (bs : Context) (args args' : List Preterm)
      (bargs : List (Nat × Nat × MM0Sort T)),
      collectBoundArgs T pos bs args = some bargs →
      List.Forall₂ (Preterm.Substitutes sub) args args' →
      (∀ k x s, bargs.lookup k = some (x, s) → ∃ y, sub x = some (.var y)) →
      ∃ bargs',
        collectBoundArgs T pos bs args' = some bargs' ∧
        (∀ k x s, bargs.lookup k = some (x, s) →
          ∃ y, sub x = some (.var y) ∧ bargs'.lookup k = some (y, s)) := by
  intro pos bs
  induction bs generalizing pos with
  | nil =>
      intro args args' bargs hb hsub _
      cases args with
      | cons _ _ => cases hb
      | nil =>
          cases hsub
          cases hb
          exact ⟨[], rfl, fun _ _ _ h => by cases h⟩
  | cons b bs ih =>
      intro args args' bargs hb hsub hvar
      cases args with
      | nil => cases b <;> cases hb
      | cons a args =>
          cases hsub with
          | cons ha hrest =>
              cases b with
              | regular _ _ => exact ih (pos + 1) args _ bargs hb hrest hvar
              | bound s =>
                  cases a with
                  | term _ => cases hb
                  | app _ _ => cases hb
                  | var x =>
                      simp only [collectBoundArgs, Bind.bind, Option.bind] at hb
                      cases hms : mkSort? T s with
                      | none => simp [hms] at hb
                      | some ms =>
                          simp only [hms] at hb
                          cases hbr : collectBoundArgs T (pos + 1) bs args with
                          | none => simp [hbr] at hb
                          | some rest =>
                              simp only [hbr, Option.some.injEq] at hb
                              subst bargs
                              have hlt : ∀ k p, rest.lookup k = some p → pos < k := by
                                clear hvar hms hrest ha ih
                                suffices ∀ (p0 : Nat) (cs : Context) (as : List Preterm)
                                    (out : List (Nat × Nat × MM0Sort T)),
                                    collectBoundArgs T p0 cs as = some out →
                                    ∀ k q, out.lookup k = some q → p0 ≤ k from
                                  fun k p hk => this (pos + 1) bs args rest hbr k p hk
                                intro p0 cs
                                induction cs generalizing p0 with
                                | nil => intro as out h; cases as <;> cases h; intro _ _ hk; cases hk
                                | cons c cs ihc =>
                                    intro as out h
                                    cases as with
                                    | nil => cases c <;> cases h
                                    | cons a0 as0 =>
                                        cases c with
                                        | regular _ _ =>
                                            intro k q hk
                                            have := ihc (p0 + 1) as0 out h k q hk; omega
                                        | bound s0 =>
                                            cases a0 with
                                            | term _ => cases h
                                            | app _ _ => cases h
                                            | var x0 =>
                                                simp only [collectBoundArgs, Bind.bind, Option.bind] at h
                                                cases hm0 : mkSort? T s0 with
                                                | none => simp [hm0] at h
                                                | some ms0 =>
                                                    simp only [hm0] at h
                                                    cases hr0 : collectBoundArgs T (p0 + 1) cs as0 with
                                                    | none => simp [hr0] at h
                                                    | some r0 =>
                                                        simp only [hr0, Option.some.injEq] at h
                                                        subst out
                                                        intro k q hk
                                                        simp only [List.lookup_cons] at hk
                                                        by_cases hkp : (k == p0) = true
                                                        · have := eq_of_beq hkp; omega
                                                        · simp only [hkp] at hk
                                                          have := ihc (p0 + 1) as0 r0 hr0 k q hk; omega
                              obtain ⟨y, hxy⟩ := hvar pos x ms (by simp)
                              cases ha with
                              | var hsx =>
                                  have hye : _ = Preterm.var y := Option.some.inj (hsx.symm.trans hxy)
                                  subst hye
                                  have hvarRest : ∀ k x' s', rest.lookup k = some (x', s') →
                                      ∃ y', sub x' = some (.var y') := by
                                    intro k x' s' hk
                                    have hne : (k == pos) = false := beq_false_of_ne (by have := hlt k _ hk; omega)
                                    exact hvar k x' s' (by simp [List.lookup_cons, hne, hk])
                                  obtain ⟨rest', hbr', hlook'⟩ := ih (pos + 1) args _ rest hbr hrest hvarRest
                                  refine ⟨(pos, y, ms) :: rest', ?_, ?_⟩
                                  · simp [collectBoundArgs, hms, hbr']
                                  · intro k x' s' hk
                                    simp only [List.lookup_cons] at hk ⊢
                                    by_cases hkp : (k == pos) = true
                                    · simp only [hkp, Option.some.injEq, Prod.mk.injEq] at hk ⊢
                                      rcases hk with ⟨rfl, rfl⟩
                                      exact ⟨y, hxy, rfl, rfl⟩
                                    · simp only [hkp] at hk ⊢
                                      exact hlook' k x' s' hk

theorem collectBoundArgs_occurs {T : Theory} :
    ∀ (pos : Nat) (bs : Context) (args : List Preterm)
      (bargs : List (Nat × Nat × MM0Sort T)),
      collectBoundArgs T pos bs args = some bargs →
      ∀ k x s, bargs.lookup k = some (x, s) → Preterm.var x ∈ args := by
  intro pos bs
  induction bs generalizing pos with
  | nil =>
      intro args bargs h
      cases args with
      | cons _ _ => cases h
      | nil => cases h; intro _ _ _ hk; cases hk
  | cons b bs ih =>
      intro args bargs h
      cases args with
      | nil => cases b <;> cases h
      | cons a args =>
          cases b with
          | regular _ _ =>
              intro k x s hk
              exact List.mem_cons_of_mem _ (ih (pos + 1) args bargs h k x s hk)
          | bound s0 =>
              cases a with
              | term _ => cases h
              | app _ _ => cases h
              | var x0 =>
                  simp only [collectBoundArgs, Bind.bind, Option.bind] at h
                  cases hms : mkSort? T s0 with
                  | none => simp [hms] at h
                  | some ms =>
                      simp only [hms] at h
                      cases hbr : collectBoundArgs T (pos + 1) bs args with
                      | none => simp [hbr] at h
                      | some rest =>
                          simp only [hbr, Option.some.injEq] at h
                          subst bargs
                          intro k x s hk
                          simp only [List.lookup_cons] at hk
                          by_cases hkp : (k == pos) = true
                          · simp only [hkp, Option.some.injEq, Prod.mk.injEq] at hk
                            rcases hk with ⟨rfl, rfl⟩
                            exact List.mem_cons_self
                          · simp only [hkp] at hk
                            exact List.mem_cons_of_mem _ (ih (pos + 1) args rest hbr k x s hk)

theorem collectRegularArgs_subst (td : TermDecl) (sub : Substitution) :
    ∀ (bs : Context) (args args' : List Preterm) (rargs : List (Finset Nat × Preterm)),
      collectRegularArgs td bs args = some rargs →
      List.Forall₂ (Preterm.Substitutes sub) args args' →
      ∃ rargs',
        collectRegularArgs td bs args' = some rargs' ∧
        List.Forall₂ (fun p p' => p.1 = p'.1 ∧ Preterm.Substitutes sub p.2 p'.2) rargs rargs' := by
  intro bs
  induction bs with
  | nil =>
      intro args args' rargs hr hsub
      cases args with
      | cons _ _ => cases hr
      | nil =>
          cases hsub; cases hr
          exact ⟨[], rfl, .nil⟩
  | cons b bs ih =>
      intro args args' rargs hr hsub
      cases args with
      | nil => cases b <;> cases hr
      | cons a args =>
          cases hsub with
          | @cons _ a' _ args' ha hrest =>
              cases b with
              | bound _ => exact ih args args' rargs hr hrest
              | regular _ deps =>
                  simp only [collectRegularArgs, Bind.bind, Option.bind] at hr
                  cases hrr : collectRegularArgs td bs args with
                  | none => simp [hrr] at hr
                  | some rest =>
                      simp only [hrr, Option.some.injEq] at hr
                      subst rargs
                      obtain ⟨rest', hrr', hfa⟩ := ih args args' rest hrr hrest
                      exact ⟨(deps, a') :: rest', by simp [collectRegularArgs, hrr'],
                        .cons ⟨rfl, ha⟩ hfa⟩

theorem buildBinderList_subst {T : Theory} (sub : Substitution)
    {bargs bargs' : List (Nat × Nat × MM0Sort T)}
    (hb : ∀ k x s, bargs.lookup k = some (x, s) →
      ∃ y, sub x = some (.var y) ∧ bargs'.lookup k = some (y, s)) :
    ∀ (bs : List (MM0Sort T)) (ks : List Nat) (xs : List (Nat × MM0Sort T)),
      buildBinderList bargs bs ks = some xs →
      ∃ xs',
        buildBinderList bargs' bs ks = some xs' ∧
        List.Forall₂ (fun p p' => p.2 = p'.2 ∧ sub p.1 = some (.var p'.1)) xs xs' := by
  intro bs
  induction bs with
  | nil =>
      intro ks xs h
      cases ks with
      | nil => cases h; exact ⟨[], rfl, .nil⟩
      | cons _ _ => cases h
  | cons s bs ih =>
      intro ks xs h
      cases ks with
      | nil => cases h
      | cons k ks =>
          simp only [buildBinderList, Bind.bind, Option.bind] at h
          cases hl : bargs.lookup k with
          | none => simp [hl] at h
          | some p =>
              rcases p with ⟨x, s'⟩
              simp only [hl] at h
              by_cases hs : s' = s
              · subst hs
                simp only [↓reduceIte] at h
                cases hrest : buildBinderList bargs bs ks with
                | none => simp [hrest] at h
                | some rest =>
                    simp only [hrest, Option.some.injEq] at h
                    subst xs
                    obtain ⟨y, hxy, hly⟩ := hb k x s' hl
                    obtain ⟨rest', hrest', hfa⟩ := ih ks rest hrest
                    refine ⟨(y, s') :: rest', ?_, .cons ⟨rfl, hxy⟩ hfa⟩
                    simp [buildBinderList, hly, hrest']
              · simp [hs] at h

/-- Map connecting formal indices in `envF` to target indices in `envB` (both bound formals
through `sub` and untouched ambient indices above `formalLen`). -/
structure SubstEnvRel {T : Theory} {F B : Frame (mm0Sig T)}
    (regMapF : RegMap T F) (regMapB : RegMap T B)
    (σ : Assignment F.arity B.arity) (sub : Substitution)
    (formalLen : Nat) (boundImg : Nat → Option Nat)
    {Γ : Ctx (mm0Sig T)} (envF envB : VarEnv (mm0Sig T) Γ) : Prop where
  /-- Bound formals (`u < formalLen`) map via `sub` to `boundImg u` injectively. -/
  bound_sub : ∀ u y, boundImg u = some y → u < formalLen ∧ sub u = some (.var y)
  bound_inj : ∀ u₁ u₂ y, boundImg u₁ = some y → boundImg u₂ = some y → u₁ = u₂
  /-- On `i < formalLen`, `envF i = some sv` implies `boundImg i = some y` and `envB y = some sv`. -/
  env_bound : ∀ i sv, i < formalLen → envF i = some sv →
    ∃ y, boundImg i = some y ∧ envB y = some sv
  /-- For every regular formal `j < formalLen` with `regMapF j = some ⟨k, depIdxs⟩`:
  `sub j = some a_j`, and there is a local `env_k` reading `a_j` as `σ k` whose variables
  all come from `depIdxs` in exact correspondence with `envF`/`envB`. -/
  reg_ok : ∀ j k depIdxs, j < formalLen → regMapF j = some ⟨k, depIdxs⟩ →
    ∃ (a_j : Preterm) (env_k : VarEnv (mm0Sig T) (F.arity k).1),
      sub j = some a_j ∧
      ReadsTerm regMapB env_k a_j (F.arity k).2 (σ k) ∧
      (∀ y, Preterm.Occurs y a_j →
        (∀ sv, env_k y = some sv →
          ∃ (p : Nat) (d : Nat), depIdxs[p]? = some d ∧ (ctxVars (F.arity k).1)[p]? = some sv ∧
            ((∃ u, d = u ∧ boundImg u = some y) ∨
             (formalLen ≤ d ∧ (∀ u, boundImg u ≠ some y) ∧ envF d = envB y))) ∧
        (env_k y = none → envB y = none ∧ (∀ u, boundImg u ≠ some y) ∧
          ∀ name' depIdxs', regMapB y = some ⟨name', depIdxs'⟩ →
            ∀ d' ∈ depIdxs', ∃ sv, env_k d' = some sv ∧
              ∃ (p : Nat) (d : Nat), depIdxs[p]? = some d ∧ (ctxVars (F.arity k).1)[p]? = some sv ∧
                ((∃ u, d = u ∧ boundImg u = some d') ∨
                 (formalLen ≤ d ∧ (∀ u, boundImg u ≠ some d') ∧ envF d = envB d'))))

theorem forall₂_map_snd {α : Type} {P : Nat × α → Nat × α → Prop}
    {xs xs' : List (Nat × α)}
    (h : List.Forall₂ P xs xs') (hsnd : ∀ p p', P p p' → p.2 = p'.2) :
    xs'.map Prod.snd = xs.map Prod.snd := by
  induction h with
  | nil => rfl
  | cons hp _ ih => simp [hsnd _ _ hp, ih]

theorem SubstEnvRel.extend {T : Theory} {F B : Frame (mm0Sig T)}
    {regMapF : RegMap T F} {regMapB : RegMap T B}
    {σ : Assignment F.arity B.arity} {sub : Substitution}
    {formalLen : Nat} {boundImg : Nat → Option Nat}
    {Γ : Ctx (mm0Sig T)} {envF envB : VarEnv (mm0Sig T) Γ}
    (rel : SubstEnvRel regMapF regMapB σ sub formalLen boundImg envF envB)
    {xs xs' : List (Nat × MM0Sort T)}
    (hxs : List.Forall₂ (fun p p' => p.2 = p'.2 ∧ boundImg p.1 = some p'.1) xs xs') :
    SubstEnvRel regMapF regMapB σ sub formalLen boundImg
      (VarEnv.extend (S := mm0Sig T) xs envF)
      ((forall₂_map_snd hxs (fun _ _ h => h.1) :
          (xs'.map Prod.snd : Ctx (mm0Sig T)) = (xs.map Prod.snd : Ctx (mm0Sig T))) ▸
        VarEnv.extend (S := mm0Sig T) xs' envB) := by
  induction hxs with
  | nil => exact rel
  | @cons p p' ps ps' hp hrest ih =>
      rcases p with ⟨x, sx⟩
      rcases p' with ⟨y, sy⟩
      rcases hp with ⟨hsy, hxy⟩
      dsimp only at hsy hxy
      subst hsy
      have hmapRest : (ps'.map Prod.snd : Ctx (mm0Sig T)) = (ps.map Prod.snd : Ctx (mm0Sig T)) :=
        forall₂_map_snd hrest (fun _ _ h => h.1)
      have hcastCons :
          ∀ {Δ₁ Δ₂ : Ctx (mm0Sig T)} (heq : Δ₁ = Δ₂) (e1 : VarEnv (mm0Sig T) (Δ₁ ++ Γ)),
            (congrArg (fun d : Ctx (mm0Sig T) => (sx : (mm0Sig T).Srt) :: d) heq ▸
              VarEnv.cons (S := mm0Sig T) y sx e1 :
              VarEnv (mm0Sig T) (((sx : (mm0Sig T).Srt) :: Δ₂ : Ctx (mm0Sig T)) ++ Γ)) =
            VarEnv.cons (S := mm0Sig T) y sx (heq ▸ e1) := by
        intro Δ₁ Δ₂ heq e1; subst heq; rfl
      have hconsMap : (((y, sx) :: ps').map Prod.snd : Ctx (mm0Sig T)) =
          (((x, sx) :: ps).map Prod.snd : Ctx (mm0Sig T)) :=
        congrArg (fun d : Ctx (mm0Sig T) => (sx : (mm0Sig T).Srt) :: d) hmapRest
      have hgoalEq :
          (hconsMap ▸ VarEnv.extend (S := mm0Sig T) ((y, sx) :: ps') envB :
            VarEnv (mm0Sig T) ((((x, sx) :: ps).map Prod.snd : Ctx (mm0Sig T)) ++ Γ)) =
          VarEnv.cons (S := mm0Sig T) y sx (hmapRest ▸ VarEnv.extend (S := mm0Sig T) ps' envB) :=
        hcastCons hmapRest (VarEnv.extend (S := mm0Sig T) ps' envB)
      suffices SubstEnvRel regMapF regMapB σ sub formalLen boundImg
          (VarEnv.cons (S := mm0Sig T) x sx (VarEnv.extend (S := mm0Sig T) ps envF))
          (VarEnv.cons (S := mm0Sig T) y sx (hmapRest ▸ VarEnv.extend (S := mm0Sig T) ps' envB)) by
        exact hgoalEq.symm ▸ this
      refine ⟨ih.bound_sub, ih.bound_inj, ?_, ?_⟩
      · intro i sv hilt hi
        simp only [VarEnv.cons] at hi
        by_cases hix : i = x
        · subst hix
          simp only [↓reduceIte, Option.some.injEq] at hi
          subst hi
          exact ⟨y, hxy, by simp [VarEnv.cons]⟩
        · simp only [hix, ↓reduceIte] at hi
          cases hex : VarEnv.extend ps envF i with
          | none => simp [hex] at hi
          | some sv0 =>
              rcases sv0 with ⟨s0, v0⟩
              simp only [hex, Option.map_some, Option.some.injEq] at hi
              subst hi
              obtain ⟨y', hiy', hby'⟩ := ih.env_bound i ⟨s0, v0⟩ hilt hex
              have hne : y' ≠ y := fun h => hix (ih.bound_inj i x y (h ▸ hiy') hxy)
              exact ⟨y', hiy', by simp [VarEnv.cons, hne, hby']⟩
      · intro j k depIdxs hjlt hreg
        obtain ⟨a_j, env_k, hsubJ, hreadJ, hocc⟩ := ih.reg_ok j k depIdxs hjlt hreg
        refine ⟨a_j, env_k, hsubJ, hreadJ, ?_⟩
        intro z hz
        have h1 := hocc z hz
        refine ⟨?_, ?_⟩
        · intro sv hky
          obtain ⟨p0, d0, hdp, hcv, hdisj⟩ := h1.1 sv hky
          refine ⟨p0, d0, hdp, hcv, ?_⟩
          rcases hdisj with ⟨u, hdu, hbu⟩ | ⟨hge, hnotImg, heqEnv⟩
          · exact Or.inl ⟨u, hdu, hbu⟩
          · right
            have hneX : d0 ≠ x := by have := (ih.bound_sub x y hxy).1; omega
            have hneY : z ≠ y := fun h => hnotImg x (h ▸ hxy)
            exact ⟨hge, hnotImg, by simp [VarEnv.cons, hneX, hneY, heqEnv]⟩
        · intro hnone
          obtain ⟨hBnone, hnotImgZ, hdeps⟩ := h1.2 hnone
          have hneY : z ≠ y := fun h => hnotImgZ x (h ▸ hxy)
          refine ⟨by simp [VarEnv.cons, hneY, hBnone], hnotImgZ, ?_⟩
          intro name' depIdxs' hregB d' hd'
          obtain ⟨sv, hkd', p0, d0, hdp, hcv, hdisj⟩ := hdeps name' depIdxs' hregB d' hd'
          refine ⟨sv, hkd', p0, d0, hdp, hcv, ?_⟩
          rcases hdisj with ⟨u, hdu, hbu⟩ | ⟨hge, hnotImg, heqEnv⟩
          · exact Or.inl ⟨u, hdu, hbu⟩
          · right
            have hneX : d0 ≠ x := by have := (ih.bound_sub x y hxy).1; omega
            have hneY' : d' ≠ y := fun h => hnotImg x (h ▸ hxy)
            exact ⟨hge, hnotImg, by simp [VarEnv.cons, hneX, hneY', heqEnv]⟩

theorem buildBinderList_boundImg {T : Theory} (boundImg : Nat → Option Nat)
    {bargs bargs' : List (Nat × Nat × MM0Sort T)}
    (hb : ∀ k x s, bargs.lookup k = some (x, s) →
      ∃ y, boundImg x = some y ∧ bargs'.lookup k = some (y, s)) :
    ∀ (bs : List (MM0Sort T)) (ks : List Nat) (xs : List (Nat × MM0Sort T)),
      buildBinderList bargs bs ks = some xs →
      ∃ xs',
        buildBinderList bargs' bs ks = some xs' ∧
        List.Forall₂ (fun p p' => p.2 = p'.2 ∧ boundImg p.1 = some p'.1) xs xs' := by
  intro bs
  induction bs with
  | nil =>
      intro ks xs h
      cases ks with
      | nil => cases h; exact ⟨[], rfl, .nil⟩
      | cons _ _ => cases h
  | cons s bs ih =>
      intro ks xs h
      cases ks with
      | nil => cases h
      | cons k ks =>
          simp only [buildBinderList, Bind.bind, Option.bind] at h
          cases hl : bargs.lookup k with
          | none => simp [hl] at h
          | some p =>
              rcases p with ⟨x, s'⟩
              simp only [hl] at h
              by_cases hs : s' = s
              · subst hs
                simp only [↓reduceIte] at h
                cases hrest : buildBinderList bargs bs ks with
                | none => simp [hrest] at h
                | some rest =>
                    simp only [hrest, Option.some.injEq] at h
                    subst xs
                    obtain ⟨y, hxy, hly⟩ := hb k x s' hl
                    obtain ⟨rest', hrest', hfa⟩ := ih ks rest hrest
                    refine ⟨(y, s') :: rest', ?_, .cons ⟨rfl, hxy⟩ hfa⟩
                    simp [buildBinderList, hly, hrest']
              · simp [hs] at h

theorem collectBoundArgs_fits {T : Theory} {formal : Context} :
    ∀ (pos : Nat) (bs : Context) (args : List Preterm) (bargs : List (Nat × Nat × MM0Sort T)),
      collectBoundArgs T pos bs args = some bargs →
      List.Forall₂ (Preterm.FitsBinder T.termSignature formal) args bs →
      ∀ k x sx, bargs.lookup k = some (x, sx) → formal[x]? = some (.bound sx.val) := by
  intro pos bs
  induction bs generalizing pos with
  | nil =>
      intro args bargs h _
      cases args with
      | cons _ _ => cases h
      | nil => cases h; intro _ _ _ hk; cases hk
  | cons b bs ih =>
      intro args bargs h hfits
      cases hfits with
      | cons ha hrest =>
          cases b with
          | regular _ _ => exact ih (pos + 1) _ bargs h hrest
          | bound s0 =>
              cases ha with
              | bound hlook =>
                  simp only [collectBoundArgs, Bind.bind, Option.bind] at h
                  cases hms : mkSort? T s0 with
                  | none => rw [hms] at h; cases h
                  | some ms =>
                      rw [hms] at h
                      cases hbr : collectBoundArgs T (pos + 1) bs _ with
                      | none => rw [hbr] at h; cases h
                      | some rest =>
                          rw [hbr] at h
                          cases h
                          intro k x sx hk
                          simp only [List.lookup_cons] at hk
                          by_cases hkp : (k == pos) = true
                          · simp only [hkp, Option.some.injEq, Prod.mk.injEq] at hk
                            rcases hk with ⟨rfl, rfl⟩
                            rw [mkSort?_eq_some hms]
                            exact hlook
                          · simp only [hkp] at hk
                            exact ih (pos + 1) _ rest hbr hrest k x sx hk

theorem collectRegularArgs_fits {T : Theory} {formal : Context} (td : TermDecl) :
    ∀ (bs : Context) (args : List Preterm) (rargs : List (Finset Nat × Preterm)),
      collectRegularArgs td bs args = some rargs →
      List.Forall₂ (Preterm.FitsBinder T.termSignature formal) args bs →
      ∀ p ∈ rargs, ∃ s0, Preterm.HasType T.termSignature formal p.2 [] s0 := by
  intro bs
  induction bs with
  | nil =>
      intro args rargs h _
      cases args with
      | cons _ _ => cases h
      | nil => cases h; intro _ hp; cases hp
  | cons b bs ih =>
      intro args rargs h hfits
      cases hfits with
      | cons ha hrest =>
          cases b with
          | bound _ => exact ih _ rargs h hrest
          | regular s0 deps =>
              cases ha with
              | regular htype =>
                  simp only [collectRegularArgs, Bind.bind, Option.bind] at h
                  cases hr : collectRegularArgs td bs _ with
                  | none => rw [hr] at h; cases h
                  | some rest =>
                      rw [hr] at h
                      cases h
                      intro p hp
                      rcases List.mem_cons.mp hp with rfl | hmem
                      · exact ⟨s0, htype⟩
                      · exact ih _ rest hr hrest p hmem

theorem ReadsTerm.cast_prefix {T : Theory} {B : Frame (mm0Sig T)} {regMap : RegMap T B}
    {Δ₁ Δ₂ Γ : Ctx (mm0Sig T)} (hΔ : Δ₁ = Δ₂)
    {env : VarEnv (mm0Sig T) (Δ₁ ++ Γ)} {e : Preterm} {s : MM0Sort T}
    {t : Term (signature (mm0Sig T) B.arity) (Δ₁ ++ Γ) s}
    (h : ReadsTerm regMap env e s t) :
    ReadsTerm regMap (hΔ ▸ env) e s (hΔ ▸ t) := by
  subst hΔ; exact h

theorem cast_instantiate {S : Signature} {V W : Type} {decl : V → MetaArity S}
    {decl' : W → MetaArity S} (σ : Assignment decl decl')
    {Γ Δ₁ Δ₂ Δ₃ : Ctx S} {s : S.Srt}
    (h1 : Δ₁ = Δ₃) (h2 : Δ₂ = Δ₃) (h12 : Δ₂ = Δ₁)
    (t : Term (signature S decl) (Δ₁ ++ Γ) s) :
    (h2 ▸ (h12.symm ▸ instantiate σ t) : Term (signature S decl') (Δ₃ ++ Γ) s) =
    instantiate σ (h1 ▸ t) := by
  subst h1; subst h12; rfl

theorem cast_varEnv_prefix_symm {S : Signature} {Δ₁ Δ₂ Γ : Ctx S} (h : Δ₁ = Δ₂)
    (env : VarEnv S (Δ₁ ++ Γ)) :
    (h.symm ▸ (h ▸ env) : VarEnv S (Δ₁ ++ Γ)) = env := by
  subst h; rfl

/-- **Main Substitution Commutation Theorem**:
for any well-typed formal preterm `e` in `formal`, simultaneous MM0 substitution
under `SubstEnvRel` commutes with GSLT `ContextualFamily.instantiate σ`. -/
theorem ReadsTerm.instantiate_substitute {T : Theory} {F B : Frame (mm0Sig T)}
    {regMapF : RegMap T F} {regMapB : RegMap T B}
    (σ : Assignment F.arity B.arity) (sub : Substitution)
    (formal : Context) (boundImg : Nat → Option Nat)
    (hboundFormal : ∀ u s0, formal[u]? = some (.bound s0) → ∃ y, boundImg u = some y)
    {Γ : Ctx (mm0Sig T)} {envF envB : VarEnv (mm0Sig T) Γ}
    {e e' : Preterm} {s : MM0Sort T}
    {t : Term (signature (mm0Sig T) F.arity) Γ s}
    (hread : ReadsTerm regMapF envF e s t) :
    (∃ s0, Preterm.HasType T.termSignature formal e [] s0) →
    Preterm.Substitutes sub e e' →
    SubstEnvRel regMapF regMapB σ sub formal.length boundImg envF envB →
    ReadsTerm regMapB envB e' s (instantiate σ t) := by
  intro htype hsub hrel
  induction hread using ReadsTerm.rec
      (motive_2 := fun {Γ} envF td bargs as rs gargs _ =>
        ∀ {envB : VarEnv (mm0Sig T) Γ} {bargs' : List (Nat × Nat × MM0Sort T)}
          {rs' : List (Finset Nat × Preterm)},
          (∀ p ∈ rs, ∃ s0, Preterm.HasType T.termSignature formal p.2 [] s0) →
          (∀ k x s, bargs.lookup k = some (x, s) →
            ∃ y, boundImg x = some y ∧ bargs'.lookup k = some (y, s)) →
          List.Forall₂ (fun p p' => p.1 = p'.1 ∧ Preterm.Substitutes sub p.2 p'.2) rs rs' →
          SubstEnvRel regMapF regMapB σ sub formal.length boundImg envF envB →
          ReadsArgs regMapB envB td bargs' as rs' (instantiateArgs σ gargs))
      generalizing e' with
  | @bvar Γ envF i s v hv =>
      obtain ⟨_, ht⟩ := htype
      have hvb : i < formal.length := ht.varsBelow
      obtain ⟨y, hbi, hby⟩ := hrel.env_bound i ⟨s, v⟩ hvb hv
      have hsy := (hrel.bound_sub i y hbi).2
      cases hsub with
      | var hl =>
          have heq : e' = .var y := Option.some.inj (hl.symm.trans hsy)
          subst heq
          exact .bvar hby
  | @rvar Γ envF i name depIdxs vargs hnone hreg hva =>
      obtain ⟨_, ht⟩ := htype
      have hvb : i < formal.length := ht.varsBelow
      obtain ⟨a_i, env_k, hsubI, hreadI, hocc⟩ := hrel.reg_ok i name depIdxs hvb hreg
      cases hsub with
      | var hl =>
          have heq : e' = a_i := Option.some.inj (hl.symm.trans hsubI)
          subst heq
          have hren := hreadI.rename_env (lookupVarArgsRen (S := mm0Sig T) (decl := F.arity) hva)
          have hinst : instantiate σ (.op (.inr (.mk name)) vargs) =
              rename (S := signature (mm0Sig T) B.arity)
                (lookupVarArgsRen (S := mm0Sig T) (decl := F.arity) hva) (σ name) := by
            simp only [instantiate]
            have hsubEq : argsToSub (instantiateArgs σ vargs) =
                fun s' v => Term.var (S := signature (mm0Sig T) B.arity)
                  (lookupVarArgsRen (S := mm0Sig T) (decl := F.arity) hva s' v) := by
              funext s' v
              rw [argsToSub_instantiateArgs, argsToSub_lookupVarArgs hva]
              rfl
            rw [hsubEq]
            exact bind_of_ren (S := signature (mm0Sig T) B.arity)
              (lookupVarArgsRen (S := mm0Sig T) (decl := F.arity) hva) (σ name)
          rw [hinst]
          apply hren.congr_env
          intro y hy
          have h1 := hocc y hy
          have hmatchAt : ∀ z sv, env_k z = some sv →
              (∃ (p : Nat) (d : Nat), depIdxs[p]? = some d ∧ (ctxVars (F.arity name).1)[p]? = some sv ∧
                ((∃ u, d = u ∧ boundImg u = some z) ∨
                 (formal.length ≤ d ∧ (∀ u, boundImg u ≠ some z) ∧ envF d = envB z))) →
              VarEnv.mapRen (lookupVarArgsRen (S := mm0Sig T) (decl := F.arity) hva) env_k z = envB z := by
            intro z sv hkz ⟨p, d, hdp, hcv, hdisj⟩
            rcases sv with ⟨s', v⟩
            have hrenD := lookupVarArgsRen_spec hva p d s' v hdp hcv
            simp only [VarEnv.mapRen, hkz, Option.map_some]
            rcases hdisj with ⟨u, hdu, hbu⟩ | ⟨_, _, heqEnv⟩
            · subst hdu
              have hilt : d < formal.length := (hrel.bound_sub d z hbu).1
              obtain ⟨z', hbu', hbz'⟩ := hrel.env_bound d
                ⟨s', lookupVarArgsRen (S := mm0Sig T) (decl := F.arity) hva s' v⟩ hilt hrenD
              have hzz : z' = z := Option.some.inj (hbu'.symm.trans hbu)
              subst hzz
              exact hbz'.symm
            · rw [← heqEnv, hrenD]
          refine ⟨?_, ?_⟩
          · cases hky : env_k y with
            | some sv => exact hmatchAt y sv hky (h1.1 sv hky)
            | none => simp [VarEnv.mapRen, hky, (h1.2 hky).1]
          · intro name' depIdxs' hrenNone hregB d' hd'
            have hky : env_k y = none := by
              cases h0 : env_k y with
              | none => rfl
              | some _ => simp [VarEnv.mapRen, h0] at hrenNone
            obtain ⟨sv, hkd', hex⟩ := (h1.2 hky).2.2 name' depIdxs' hregB d' hd'
            exact hmatchAt d' sv hkd' hex
  | @term Γ envF s op args bargs rargs gargs hb hr _ ih =>
      obtain ⟨_, ht⟩ := htype
      obtain ⟨consumed, hfn, hfits⟩ := (Preterm.HasType.applyArgs_iff _ _ _ _ _ _).mp ht
      rw [List.append_nil] at hfn
      cases hfn with
      | term hsig =>
          have hdecl : op.decl = _ := Option.some.inj (op.found.symm.trans hsig)
          subst hdecl
          obtain ⟨hd', args', rfl, hhdSub, hargsSub⟩ :=
            (Preterm.substitutes_applyArgs_iff sub (.term op.id) args e').mp hsub
          cases hhdSub
          have hvarBound : ∀ k x sx, bargs.lookup k = some (x, sx) →
              ∃ y, boundImg x = some y ∧ sub x = some (.var y) := by
            intro k x sx hk
            have hbx := collectBoundArgs_fits 0 op.decl.arguments args bargs hb hfits k x sx hk
            obtain ⟨y, hbi⟩ := hboundFormal x sx.val hbx
            exact ⟨y, hbi, (hrel.bound_sub x y hbi).2⟩
          obtain ⟨bargs', hb', hblook⟩ :=
            collectBoundArgs_subst sub 0 op.decl.arguments args args' bargs hb hargsSub
              (fun k x sx hk => let ⟨y, _, hsy⟩ := hvarBound k x sx hk; ⟨y, hsy⟩)
          obtain ⟨rargs', hr', hfa⟩ :=
            collectRegularArgs_subst op.decl sub op.decl.arguments args args' rargs hr hargsSub
          have hblookImg : ∀ k x sx, bargs.lookup k = some (x, sx) →
              ∃ y, boundImg x = some y ∧ bargs'.lookup k = some (y, sx) := by
            intro k x sx hk
            obtain ⟨y, hbi, hsy⟩ := hvarBound k x sx hk
            obtain ⟨y', hsy', hlk'⟩ := hblook k x sx hk
            have hyy : Preterm.var y = Preterm.var y' := Option.some.inj (hsy.symm.trans hsy')
            cases hyy
            exact ⟨y, hbi, hlk'⟩
          have ihArgs := ih (collectRegularArgs_fits op.decl op.decl.arguments args rargs hr hfits)
            hblookImg hfa hrel
          exact .term op hb' hr' ihArgs
  | nil =>
      rename_i hfa _
      cases hfa
      exact .nil
  | @cons Γ envF td bargs bs s as' deps arg rs' xs t rest hbl _ _ ihHead ihTail =>
      rename_i envB bargs' rs'' htypeList hblook hfa hrel
      cases hfa with
      | @cons _ p' _ rs''' hp hfaTail =>
          rcases p' with ⟨deps', arg'⟩
          rcases hp with ⟨hdepsEq, hargSub⟩
          dsimp only at hdepsEq hargSub
          subst hdepsEq
          obtain ⟨xs', hbl', hxsFa⟩ :=
            buildBinderList_boundImg boundImg hblook bs (boundDeps td.arguments deps) xs hbl
          have hrelExt := hrel.extend hxsFa
          have hmap : (xs'.map Prod.snd : Ctx (mm0Sig T)) = (xs.map Prod.snd : Ctx (mm0Sig T)) :=
            forall₂_map_snd hxsFa (fun _ _ h => h.1)
          have hhead' := ihHead (htypeList (deps, arg) List.mem_cons_self) hargSub hrelExt
          have hhead'' : ReadsTerm regMapB (VarEnv.extend xs' envB) arg' s
              (hmap.symm ▸ instantiate σ t) := by
            have hcasted := hhead'.cast_prefix hmap.symm
            rw [cast_varEnv_prefix_symm hmap (VarEnv.extend (S := mm0Sig T) xs' envB)] at hcasted
            exact hcasted
          have htail' := ihTail (fun p hp => htypeList p (List.mem_cons_of_mem _ hp))
            hblook hfaTail hrel
          have hsnd : (xs.map Prod.snd : Ctx (mm0Sig T)) = bs := buildBinderList_map_snd bargs hbl
          have hsnd' : (xs'.map Prod.snd : Ctx (mm0Sig T)) = bs := buildBinderList_map_snd bargs' hbl'
          have hcons := ReadsArgs.cons hbl' hhead'' htail'
          have htermEq :
              (hsnd' ▸ (hmap.symm ▸ instantiate σ t) :
                Term (signature (mm0Sig T) B.arity) (List.append bs Γ) s) =
              instantiate σ (hsnd ▸ t) :=
            cast_instantiate σ hsnd hsnd' hmap t
          change ReadsArgs regMapB envB td bargs' ((bs, s) :: as') ((deps, arg') :: rs''')
            (.cons (instantiate σ (hsnd ▸ t)) (instantiateArgs σ rest))
          rw [← htermEq]
          exact hcons

/-! ## Well-formed MM0 tables and contexts -/

theorem tableWF_defFree {T : Theory} (hwf : tableWF T = true) :
    ∀ sym, T.definitionSignature sym = none := by
  unfold tableWF at hwf
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hwf
  intro sym
  simp [Theory.definitionSignature, hwf.1.1.1.1.1]

theorem list_lookup_mem {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {k : α} {v : β}
    (h : l.lookup k = some v) : (k, v) ∈ l := by
  induction l with
  | nil => cases h
  | cons hd tl ih =>
      rcases hd with ⟨a, b⟩
      simp only [List.lookup_cons] at h
      by_cases hk : (k == a) = true
      · simp only [hk, Option.some.injEq] at h
        have hka : k = a := eq_of_beq hk
        subst hka; subst h
        exact List.mem_cons_self
      · simp only [hk] at h
        exact List.mem_cons_of_mem _ (ih h)

theorem tableWF_term {T : Theory} (hwf : tableWF T = true) {id : Nat} {td : TermDecl}
    (hfound : T.termSignature id = some td) :
    TermDecl.Admissible T.sortSignature td ∧ td.dependencies = ∅ := by
  unfold tableWF at hwf
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
  have hmem : (id, td) ∈ T.terms := list_lookup_mem hfound
  have hcheck := hwf.1.2 (id, td) hmem
  exact ⟨(TermDecl.check_iff T.sortSignature td).mp hcheck.1, hcheck.2⟩

theorem tableWF_thm {T : Theory} (hwf : tableWF T = true) {id : Nat} {ax : TheoremDecl}
    (hfound : T.theoremSignature id = some ax) :
    TheoremDecl.Admissible T.sortSignature T.termSignature ax := by
  unfold tableWF at hwf
  simp only [Bool.and_eq_true, List.all_eq_true] at hwf
  have hmem : (id, ax) ∈ T.theorems := list_lookup_mem hfound
  exact (TheoremDecl.check_iff T.sortSignature T.termSignature ax).mp (hwf.2 (id, ax) hmem)

theorem extension_getElem? {sorts : SortSignature} :
    ∀ {init rem : Context}, Context.Extension sorts init rem →
      ∀ {i : Nat} {b : Binder}, (init ++ rem)[i]? = some b →
        (i < init.length → init[i]? = some b) ∧
        (init.length ≤ i →
          (∃ info, sorts b.sort = some info) ∧
          (∀ s deps, b = .regular s deps →
            ∀ d ∈ deps, d < i ∧ ∃ bs, (init ++ rem)[d]? = some (.bound bs))) := by
  intro init rem hext
  induction hext with
  | nil init =>
      intro i b hi
      rw [List.append_nil] at hi
      have hlt : i < init.length := (List.getElem?_eq_some_iff.mp hi).1
      exact ⟨fun _ => hi, fun hge => by omega⟩
  | @cons init hd tl hadm hrest ih =>
      intro i b hi
      have hi' : ((init ++ [hd]) ++ tl)[i]? = some b := by
        simpa [List.append_assoc] using hi
      obtain ⟨hlt1, hge1⟩ := ih hi'
      refine ⟨fun hilt => ?_, fun hige => ?_⟩
      · have h1 := hlt1 (by simp; omega)
        simpa [List.getElem?_append_left hilt] using h1
      · by_cases heq : i = init.length
        · subst heq
          have h1 : (init ++ [hd])[init.length]? = some b := hlt1 (by simp)
          have hhd : hd = b := by simpa [List.getElem?_append_right] using h1
          subst hhd
          cases hadm with
          | bound hinfo _ =>
              exact ⟨⟨_, hinfo⟩, fun _ _ h => by cases h⟩
          | regular hinfo hdeps =>
              refine ⟨⟨_, hinfo⟩, fun s deps hreg d hd' => ?_⟩
              cases hreg
              obtain ⟨bs, hbs⟩ := hdeps d hd'
              have hdlt : d < init.length := (List.getElem?_eq_some_iff.mp hbs).1
              exact ⟨hdlt, bs, by simpa [List.getElem?_append_left hdlt] using hbs⟩
        · have hge2 : (init ++ [hd]).length ≤ i := by simp; omega
          obtain ⟨hs, hr⟩ := hge1 hge2
          refine ⟨hs, fun s deps hreg d hd' => ?_⟩
          obtain ⟨hdlt, bs, hbs⟩ := hr s deps hreg d hd'
          exact ⟨hdlt, bs, by simpa [List.append_assoc] using hbs⟩

theorem context_wf_getElem? {sorts : SortSignature} {ctx : Context}
    (hwf : Context.WellFormed sorts ctx) {i : Nat} {b : Binder} (hi : ctx[i]? = some b) :
    (∃ info, sorts b.sort = some info) ∧
    (∀ s deps, b = .regular s deps →
      ∀ d ∈ deps, d < i ∧ ∃ bs, ctx[d]? = some (.bound bs)) :=
  (extension_getElem? hwf (by simpa using hi)).2 (Nat.zero_le _)

theorem context_wf_append_bound {sorts : SortSignature} {ctx : Context}
    (hwf : Context.WellFormed sorts ctx) {s : Nat} {info : SortInfo}
    (hinfo : sorts s = some info) (hns : info.strict = false) :
    Context.WellFormed sorts (ctx ++ [.bound s]) := by
  unfold Context.WellFormed at hwf ⊢
  rw [Context.extension_append_iff]
  exact ⟨hwf, .cons (.bound hinfo hns) (.nil _)⟩

theorem context_wf_append_dummies {T : Theory} {ctx : Context}
    (hwf : Context.WellFormed T.sortSignature ctx) :
    ∀ {dummies : List Nat},
      (∀ d ∈ dummies, ∃ info, T.sortSignature d = some info ∧ info.strict = false ∧ info.free = false) →
      Context.WellFormed T.sortSignature (ctx ++ dummies.map Binder.bound) := by
  intro dummies hdum
  induction dummies generalizing ctx with
  | nil => simpa using hwf
  | cons d ds ih =>
      obtain ⟨info, hinfo, hns, _⟩ := hdum d List.mem_cons_self
      have h1 := context_wf_append_bound hwf hinfo hns
      have h2 := ih h1 (fun x hx => hdum x (List.mem_cons_of_mem _ hx))
      simpa [List.append_assoc] using h2

/-! ## Position lists, `ctxVars`, and `listVarRen` / `findInListVar` -/

theorem mem_boundPositions_iff (ctx : Context) (i : Nat) :
    i ∈ boundPositions ctx ↔ ∃ s, ctx[i]? = some (.bound s) := by
  simp only [boundPositions, List.mem_filter, List.mem_range, Context.isBound_iff]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨s, hs⟩; exact ⟨(List.getElem?_eq_some_iff.mp hs).1, s, hs⟩

theorem mem_regularPositions_iff (ctx : Context) (i : Nat) :
    i ∈ regularPositions ctx ↔ ∃ s deps, ctx[i]? = some (.regular s deps) := by
  simp only [regularPositions, List.mem_filter, List.mem_range, Bool.not_eq_true']
  constructor
  · rintro ⟨hlt, hnb⟩
    cases hi : ctx[i]? with
    | none => exact False.elim ((List.getElem?_eq_none_iff.mp hi).not_gt hlt)
    | some b =>
        cases b with
        | bound s => simp [Context.isBound, hi] at hnb
        | regular s deps => exact ⟨s, deps, rfl⟩
  · rintro ⟨s, deps, hi⟩
    exact ⟨(List.getElem?_eq_some_iff.mp hi).1, by simp [Context.isBound, hi]⟩

theorem mem_boundDeps_iff (ctx : Context) (deps : Finset Nat) (i : Nat) :
    i ∈ boundDeps ctx deps ↔ (∃ s, ctx[i]? = some (.bound s)) ∧ i ∈ deps := by
  simp [boundDeps, mem_boundPositions_iff]

theorem boundPositions_nodup (ctx : Context) : (boundPositions ctx).Nodup :=
  (List.nodup_range).filter _

theorem regularPositions_nodup (ctx : Context) : (regularPositions ctx).Nodup :=
  (List.nodup_range).filter _

theorem boundPositions_append_bound (ctx : Context) (s : Nat) :
    boundPositions (ctx ++ [.bound s]) = boundPositions ctx ++ [ctx.length] := by
  unfold boundPositions
  rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append]
  have h1 : (List.range ctx.length).filter (Context.isBound (ctx ++ [.bound s])) =
      (List.range ctx.length).filter (Context.isBound ctx) := by
    apply List.filter_congr
    intro i hi
    have hilt : i < ctx.length := List.mem_range.mp hi
    simp [Context.isBound, List.getElem?_append_left hilt]
  have h2 : ([ctx.length]).filter (Context.isBound (ctx ++ [.bound s])) = [ctx.length] := by
    simp [Context.isBound]
  rw [h1, h2]

theorem regularPositions_append_bound (ctx : Context) (s : Nat) :
    regularPositions (ctx ++ [.bound s]) = regularPositions ctx := by
  unfold regularPositions
  rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append]
  have h1 : (List.range ctx.length).filter (fun i => !Context.isBound (ctx ++ [.bound s]) i) =
      (List.range ctx.length).filter (fun i => !Context.isBound ctx i) := by
    apply List.filter_congr
    intro i hi
    have hilt : i < ctx.length := List.mem_range.mp hi
    simp [Context.isBound, List.getElem?_append_left hilt]
  have h2 : ([ctx.length]).filter (fun i => !Context.isBound (ctx ++ [.bound s]) i) = [] := by
    simp [Context.isBound]
  rw [h1, h2, List.append_nil]

theorem boundDeps_append_bound {ctx : Context} {deps : Finset Nat}
    (hbelow : ∀ d ∈ deps, d < ctx.length) (s : Nat) :
    boundDeps (ctx ++ [.bound s]) deps = boundDeps ctx deps := by
  unfold boundDeps
  rw [boundPositions_append_bound, List.filter_append]
  have hnot : ctx.length ∉ deps := fun h => Nat.lt_irrefl _ (hbelow _ h)
  simp [hnot]

theorem positionsSorts?_cons (T : Theory) (ctx : Context) (i : Nat) (ps : List Nat) :
    positionsSorts? T ctx (i :: ps) =
      ((ctx[i]?).bind fun b => mkSort? T b.sort).bind fun ms =>
        (positionsSorts? T ctx ps).map (ms :: ·) := by
  unfold positionsSorts?
  rw [List.mapM_cons]
  cases ctx[i]?.bind (fun b => mkSort? T b.sort) with
  | none => rfl
  | some ms =>
      cases List.mapM (fun j => ctx[j]?.bind fun b => mkSort? T b.sort) ps <;> rfl

theorem positionsSorts?_of_forall {T : Theory} {ctx : Context} {ps : List Nat}
    (h : ∀ i ∈ ps, ∃ b, ctx[i]? = some b ∧ (T.sortSignature b.sort).isSome = true) :
    ∃ bs, positionsSorts? T ctx ps = some bs ∧
      List.Forall₂ (fun i (ms : MM0Sort T) => ∃ b, ctx[i]? = some b ∧ ms.val = b.sort) ps bs := by
  induction ps with
  | nil => exact ⟨[], rfl, .nil⟩
  | cons i ps ih =>
      obtain ⟨b, hb, hs⟩ := h i List.mem_cons_self
      obtain ⟨bs, hbs, hfa⟩ := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
      refine ⟨⟨b.sort, hs⟩ :: bs, ?_, .cons ⟨b, hb, rfl⟩ hfa⟩
      rw [positionsSorts?_cons, hb, Option.bind_some, mkSort?_of_isSome hs, Option.bind_some, hbs]
      rfl

theorem positionsSorts?_append_bound {T : Theory} {ctx : Context} {ps : List Nat}
    (hbelow : ∀ i ∈ ps, i < ctx.length) (s : Nat) :
    positionsSorts? T (ctx ++ [.bound s]) ps = positionsSorts? T ctx ps := by
  induction ps with
  | nil => rfl
  | cons i ps ih =>
      have hilt : i < ctx.length := hbelow i List.mem_cons_self
      have hrest := ih (fun j hj => hbelow j (List.mem_cons_of_mem _ hj))
      rw [positionsSorts?_cons, positionsSorts?_cons, List.getElem?_append_left hilt, hrest]

def termArityStep (T : Theory) (td : TermDecl) (b : Binder)
    (acc : Option (List (List (MM0Sort T) × MM0Sort T))) :
    Option (List (List (MM0Sort T) × MM0Sort T)) :=
  match b with
  | .bound _ => acc
  | .regular s deps => do
      let bs' ← positionsSorts? T td.arguments (boundDeps td.arguments deps)
      let ms ← mkSort? T s
      let rest ← acc
      pure ((bs', ms) :: rest)

theorem termArity?_of_admissible {T : Theory} {td : TermDecl}
    (hadm : TermDecl.Admissible T.sortSignature td) :
    ∃ ar, termArity? T td = some ar := by
  suffices ∀ (bs : Context),
      (∀ b ∈ bs, (T.sortSignature b.sort).isSome = true ∧
        (∀ s deps, b = .regular s deps → ∀ d ∈ deps, ∃ bs0, td.arguments[d]? = some (.bound bs0))) →
      ∃ ar, bs.foldr (termArityStep T td) (some []) = some ar by
    exact this td.arguments (by
      intro b hb
      obtain ⟨i, hilt, rfl⟩ := List.mem_iff_getElem.mp hb
      have hi : td.arguments[i]? = some td.arguments[i] := List.getElem?_eq_getElem hilt
      obtain ⟨⟨info, hinfo⟩, hdeps⟩ := context_wf_getElem? hadm.context hi
      exact ⟨by simp [hinfo], fun s deps hreg d hd => let ⟨_, bs0, hbs0⟩ := hdeps s deps hreg d hd; ⟨bs0, hbs0⟩⟩)
  intro bs hbs
  induction bs with
  | nil => exact ⟨[], rfl⟩
  | cons b bs ih =>
      obtain ⟨hs, hdeps⟩ := hbs b List.mem_cons_self
      obtain ⟨ar, har⟩ := ih (fun c hc => hbs c (List.mem_cons_of_mem _ hc))
      cases b with
      | bound _ => exact ⟨ar, har⟩
      | regular s deps =>
          have hps : ∀ i ∈ boundDeps td.arguments deps,
              ∃ b', td.arguments[i]? = some b' ∧ (T.sortSignature b'.sort).isSome = true := by
            intro i hi
            obtain ⟨⟨bs0, hbs0⟩, _⟩ := (mem_boundDeps_iff td.arguments deps i).mp hi
            obtain ⟨⟨info, hinfo⟩, _⟩ := context_wf_getElem? hadm.context hbs0
            exact ⟨.bound bs0, hbs0, by simp [hinfo]⟩
          obtain ⟨bs', hbs', _⟩ := positionsSorts?_of_forall hps
          have hmk : mkSort? T s = some ⟨s, hs⟩ := mkSort?_of_isSome hs
          refine ⟨(bs', ⟨s, hs⟩) :: ar, ?_⟩
          simp only [List.foldr_cons, termArityStep, hbs', hmk, har]
          rfl

theorem ctxVars_length {S : Signature} (Γ : Ctx S) : (ctxVars Γ).length = Γ.length := by
  induction Γ with
  | nil => rfl
  | cons _ _ ih => simp [ctxVars, ih]

theorem mem_ctxVars {S : Signature} {Γ : Ctx S} {s : S.Srt} (v : Var Γ s) :
    (⟨s, v⟩ : Σ s' : S.Srt, Var Γ s') ∈ ctxVars Γ := by
  induction v with
  | zero => simp [ctxVars]
  | succ w ih =>
      simp only [ctxVars, List.mem_cons, List.mem_map]
      exact Or.inr ⟨⟨_, w⟩, ih, rfl⟩

theorem mem_ctxVars_zipIdx {S : Signature} {Γ : Ctx S} {s : S.Srt} (v : Var Γ s) :
    ∃ pos, (ctxVars Γ)[pos]? = some ⟨s, v⟩ ∧ ((⟨s, v⟩ : Σ s' : S.Srt, Var Γ s'), pos) ∈ (ctxVars Γ).zipIdx := by
  obtain ⟨pos, hlt, hget⟩ := List.mem_iff_getElem.mp (mem_ctxVars v)
  have hget? : (ctxVars Γ)[pos]? = some ⟨s, v⟩ := by simp [List.getElem?_eq_getElem hlt, hget]
  refine ⟨pos, hget?, ?_⟩
  rw [List.mem_zipIdx_iff_getElem?]
  simpa using hget?

/-- Renaming from a list of `(variable, pos)` entries in `Γ` back into `Γ`. -/
def listVarRen {S : Signature} {Γ : Ctx S} :
    (L : List ((Σ s : S.Srt, Var Γ s) × Nat)) → Ren S (L.map fun p => p.1.1) Γ
  | [], _, v => nomatch v
  | (⟨_, w⟩, _) :: rest, s', v =>
      match v with
      | .zero => w
      | .succ v' => listVarRen rest s' v'

/-- Locate a variable of `Γ` inside `L` as a variable in `L.map (·.1.1)`. -/
def findInListVar {S : Signature} {Γ : Ctx S} :
    (L : List ((Σ s : S.Srt, Var Γ s) × Nat)) → (Σ s : S.Srt, Var Γ s) →
    Option (Σ s : S.Srt, Var (L.map fun p => p.1.1) s)
  | [], _ => none
  | (⟨s0, w⟩, _) :: rest, sv =>
      if sameVar w sv.2 then some ⟨s0, .zero⟩
      else (findInListVar rest sv).map fun ⟨s', v'⟩ => ⟨s', .succ v'⟩

theorem findInListVar_mem {S : Signature} {Γ : Ctx S}
    {L : List ((Σ s : S.Srt, Var Γ s) × Nat)} {sv : Σ s : S.Srt, Var Γ s} {pos : Nat}
    (hmem : (sv, pos) ∈ L) :
    ∃ sv', findInListVar L sv = some sv' := by
  induction L with
  | nil => cases hmem
  | cons hd tl ih =>
      rcases hd with ⟨⟨s0, w⟩, pos0⟩
      simp only [findInListVar]
      by_cases hsame : sameVar w sv.2 = true
      · exact ⟨⟨s0, .zero⟩, by simp [hsame]⟩
      · rcases List.mem_cons.mp hmem with heq | htl
        · rcases Prod.mk.inj heq with ⟨hsv, _⟩
          cases hsv
          simp [sameVar_self] at hsame
        · obtain ⟨sv', hsv'⟩ := ih htl
          rcases sv' with ⟨s', v'⟩
          exact ⟨⟨s', .succ v'⟩, by simp [hsame, hsv']⟩

theorem listVarRen_findInListVar {S : Signature} {Γ : Ctx S} :
    ∀ (L : List ((Σ s : S.Srt, Var Γ s) × Nat)) (sv : Σ s : S.Srt, Var Γ s)
      (s' : S.Srt) (v' : Var (L.map fun p => p.1.1) s'),
      findInListVar L sv = some ⟨s', v'⟩ →
      (⟨s', listVarRen L s' v'⟩ : Σ s : S.Srt, Var Γ s) = sv := by
  intro L
  induction L with
  | nil => intro _ _ _ h; cases h
  | cons hd tl ih =>
      intro sv s' v' h
      rcases hd with ⟨⟨s0, w⟩, pos0⟩
      simp only [findInListVar] at h
      by_cases hsame : sameVar w sv.2 = true
      · simp only [hsame, ↓reduceIte, Option.some.injEq] at h
        cases h
        rcases sv with ⟨s1, w1⟩
        obtain ⟨rfl, heq⟩ := sameVar_eq hsame
        cases heq
        rfl
      · simp only [hsame, Bool.false_eq_true, ↓reduceIte] at h
        cases hf : findInListVar tl sv with
        | none => simp [hf] at h
        | some sw =>
            rcases sw with ⟨s1, v1⟩
            simp only [hf, Option.map_some, Option.some.injEq] at h
            cases h
            exact ih sv s' v1 hf

theorem findInListVar_idx {S : Signature} {Γ : Ctx S} :
    ∀ (L : List ((Σ s : S.Srt, Var Γ s) × Nat)) (sv : Σ s : S.Srt, Var Γ s)
      (sv' : Σ s : S.Srt, Var (L.map fun p => p.1.1) s),
      findInListVar L sv = some sv' →
      ∃ (p : Nat) (pos : Nat),
        L[p]? = some (sv, pos) ∧ (ctxVars (L.map fun q => q.1.1))[p]? = some sv' := by
  intro L
  induction L with
  | nil => intro _ _ h; cases h
  | cons hd tl ih =>
      intro sv sv' h
      rcases hd with ⟨⟨s0, w⟩, pos0⟩
      simp only [findInListVar] at h
      by_cases hsame : sameVar w sv.2 = true
      · simp only [hsame, ↓reduceIte, Option.some.injEq] at h
        subst h
        rcases sv with ⟨s1, w1⟩
        obtain ⟨rfl, heq⟩ := sameVar_eq hsame
        cases heq
        exact ⟨0, pos0, rfl, rfl⟩
      · simp only [hsame, Bool.false_eq_true, ↓reduceIte] at h
        cases hf : findInListVar tl sv with
        | none => simp [hf] at h
        | some sw =>
            rcases sw with ⟨s1, v1⟩
            simp only [hf, Option.map_some, Option.some.injEq] at h
            subst h
            obtain ⟨p, pos, hlp, hcv⟩ := ih sv ⟨s1, v1⟩ hf
            refine ⟨p + 1, pos, hlp, ?_⟩
            change ((ctxVars (tl.map fun q => q.1.1)).map
              (fun x : Σ s' : S.Srt, Var (tl.map fun q => q.1.1) s' =>
                (⟨x.1, Var.succ (t := s0) x.2⟩ : Σ s' : S.Srt, Var (s0 :: tl.map fun q => q.1.1) s')))[p]? =
              some (⟨s1, Var.succ (t := s0) v1⟩ : Σ s' : S.Srt, Var (s0 :: tl.map fun q => q.1.1) s')
            rw [List.getElem?_map, hcv]
            rfl

/-! ## Target context reading (`CtxReading`) and dummy-context extensions -/

/-- Compatibility of `(Γ, env, B, regMap)` with an MM0 context `ctx`. -/
structure CtxReading (T : Theory) (ctx : Context) (Γ : Ctx (mm0Sig T))
    (env : VarEnv (mm0Sig T) Γ) (B : Frame (mm0Sig T)) (regMap : RegMap T B) : Prop where
  bound_some : ∀ i s, ctx[i]? = some (.bound s) →
    ∃ (ms : MM0Sort T) (v : Var Γ ms), ms.val = s ∧ env i = some ⟨ms, v⟩
  env_some_bound : ∀ i ms v, env i = some ⟨ms, v⟩ → ctx[i]? = some (.bound ms.val)
  reg_none : ∀ j s deps, ctx[j]? = some (.regular s deps) → env j = none
  env_inj : ∀ i₁ i₂ s₁ s₂ v₁ v₂,
    env i₁ = some ⟨s₁, v₁⟩ → env i₂ = some ⟨s₂, v₂⟩ → sameVar v₁ v₂ = true → i₁ = i₂
  env_surj : ∀ (s : MM0Sort T) (v : Var Γ s), ∃ i, env i = some ⟨s, v⟩
  reg_some : ∀ j s deps, ctx[j]? = some (.regular s deps) →
    ∃ (k : B.Names) (depIdxs : List Nat),
      regMap j = some ⟨k, depIdxs⟩ ∧ (B.arity k).2.val = s ∧
      depIdxs = boundDeps ctx deps ∧
      List.Forall₂ (fun s' d => ∃ v, env d = some ⟨s', v⟩) (B.arity k).1 depIdxs
  reg_some_ctx : ∀ j k depIdxs, regMap j = some ⟨k, depIdxs⟩ →
    ∃ s deps, ctx[j]? = some (.regular s deps) ∧ (B.arity k).2.val = s ∧
      depIdxs = boundDeps ctx deps

theorem ctxBoundDataGo_of_wf {T : Theory} {ctx : Context}
    (hwf : Context.WellFormed T.sortSignature ctx) :
    ∀ (ps : List Nat), ps.Nodup → (∀ i ∈ ps, ∃ s, ctx[i]? = some (.bound s)) →
      ∃ Γ env, ctxBoundDataGo T ctx ps = some ⟨Γ, env⟩ ∧
        (∀ i, i ∈ ps → ∃ ms v, ctx[i]? = some (.bound ms.val) ∧ env i = some ⟨ms, v⟩) ∧
        (∀ i, i ∉ ps → env i = none) ∧
        (∀ i₁ i₂ s₁ s₂ v₁ v₂, env i₁ = some ⟨s₁, v₁⟩ → env i₂ = some ⟨s₂, v₂⟩ →
          sameVar v₁ v₂ = true → i₁ = i₂) ∧
        (∀ s v, ∃ i, env i = some ⟨s, v⟩) := by
  intro ps
  induction ps with
  | nil =>
      intro _ _
      exact ⟨[], VarEnv.empty, rfl, (fun _ h => by cases h), (fun _ _ => rfl),
        (fun _ _ _ _ _ _ h _ _ => by cases h), (fun _ v => nomatch v)⟩
  | cons i ps ih =>
      intro hnd hall
      obtain ⟨hni, hndRest⟩ := List.nodup_cons.mp hnd
      obtain ⟨s, hs⟩ := hall i List.mem_cons_self
      obtain ⟨⟨info, hinfo⟩, _⟩ := context_wf_getElem? hwf hs
      have hsok : (T.sortSignature s).isSome = true := by simp [Binder.sort] at hinfo; simp [hinfo]
      let ms : MM0Sort T := ⟨s, hsok⟩
      obtain ⟨Γ, env, hgo, hmem, hnmem, hinj, hsurj⟩ :=
        ih hndRest (fun j hj => hall j (List.mem_cons_of_mem _ hj))
      refine ⟨ms :: Γ, VarEnv.cons i ms env, ?_, ?_, ?_, ?_, ?_⟩
      · simp [ctxBoundDataGo, hs, Binder.sort, mkSort?_of_isSome hsok, hgo, ms]
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | htl
        · exact ⟨ms, .zero, hs, by simp [VarEnv.cons]⟩
        · have hne : j ≠ i := fun h => hni (h ▸ htl)
          obtain ⟨ms', v', hctx', henv'⟩ := hmem j htl
          exact ⟨ms', .succ v', hctx', by simp [VarEnv.cons, hne, henv']⟩
      · intro j hj
        have hne : j ≠ i := fun h => hj (h ▸ List.mem_cons_self)
        have hnot : j ∉ ps := fun h => hj (List.mem_cons_of_mem _ h)
        simp [VarEnv.cons, hne, hnmem j hnot]
      · intro i₁ i₂ s₁ s₂ v₁ v₂ h₁ h₂ hsame
        simp only [VarEnv.cons] at h₁ h₂
        by_cases hi₁ : i₁ = i <;> by_cases hi₂ : i₂ = i
        · exact hi₁.trans hi₂.symm
        · subst hi₁
          simp only [↓reduceIte, Option.some.injEq] at h₁
          cases h₁
          simp only [hi₂, ↓reduceIte] at h₂
          cases he2 : env i₂ with
          | none => simp [he2] at h₂
          | some sv2 =>
              rcases sv2 with ⟨s2', v2'⟩
              simp only [he2, Option.map_some, Option.some.injEq] at h₂
              cases h₂
              simp [sameVar] at hsame
        · subst hi₂
          simp only [↓reduceIte, Option.some.injEq] at h₂
          cases h₂
          simp only [hi₁, ↓reduceIte] at h₁
          cases he1 : env i₁ with
          | none => simp [he1] at h₁
          | some sv1 =>
              rcases sv1 with ⟨s1', v1'⟩
              simp only [he1, Option.map_some, Option.some.injEq] at h₁
              cases h₁
              simp [sameVar] at hsame
        · simp only [hi₁, hi₂, ↓reduceIte] at h₁ h₂
          cases he1 : env i₁ with
          | none => simp [he1] at h₁
          | some sv1 =>
              cases he2 : env i₂ with
              | none => simp [he2] at h₂
              | some sv2 =>
                  rcases sv1 with ⟨s1', v1'⟩
                  rcases sv2 with ⟨s2', v2'⟩
                  simp only [he1, Option.map_some, Option.some.injEq] at h₁
                  simp only [he2, Option.map_some, Option.some.injEq] at h₂
                  cases h₁; cases h₂
                  exact hinj i₁ i₂ _ _ v1' v2' he1 he2 hsame
      · intro s' v'
        cases v' with
        | zero => exact ⟨i, by simp [VarEnv.cons]⟩
        | succ w =>
            obtain ⟨j, hj⟩ := hsurj s' w
            have hne : j ≠ i := by
              intro h; subst h
              have := hnmem j hni
              rw [this] at hj; cases hj
            exact ⟨j, by simp [VarEnv.cons, hne, hj]⟩

def regEntryFn (T : Theory) (ctx : Context) (j : Nat) :
    Option (Nat × MetaArity (mm0Sig T) × List Nat) := do
  let b : Binder ← ctx[j]?
  match b with
  | Binder.bound _ => none
  | Binder.regular s deps => do
      let ms ← mkSort? T s
      let depIdxs := boundDeps ctx deps
      let bs ← positionsSorts? T ctx depIdxs
      pure (j, (bs, ms), depIdxs)

theorem mapM_regular_entries_of_wf {T : Theory} {ctx : Context}
    (hwf : Context.WellFormed T.sortSignature ctx) :
    ∀ (ps : List Nat),
      (∀ j ∈ ps, ∃ s deps, ctx[j]? = some (.regular s deps)) →
      ∃ entries : List (Nat × MetaArity (mm0Sig T) × List Nat),
        ps.mapM (regEntryFn T ctx) = some entries ∧
        entries.map Prod.fst = ps ∧
        ∀ e ∈ entries,
          ∃ s deps, ctx[e.1]? = some (.regular s deps) ∧
            e.2.1.2.val = s ∧ e.2.2 = boundDeps ctx deps ∧
            positionsSorts? T ctx e.2.2 = some e.2.1.1 := by
  intro ps
  induction ps with
  | nil => intro _; exact ⟨[], rfl, rfl, fun _ h => by cases h⟩
  | cons j ps ih =>
      intro hall
      obtain ⟨s, deps, hj⟩ := hall j List.mem_cons_self
      obtain ⟨⟨info, hinfo⟩, hdeps⟩ := context_wf_getElem? hwf hj
      have hsok : (T.sortSignature s).isSome = true := by simp [Binder.sort] at hinfo; simp [hinfo]
      have hps : ∀ i ∈ boundDeps ctx deps,
          ∃ b', ctx[i]? = some b' ∧ (T.sortSignature b'.sort).isSome = true := by
        intro i hi
        obtain ⟨⟨bs0, hbs0⟩, _⟩ := (mem_boundDeps_iff ctx deps i).mp hi
        obtain ⟨⟨info', hinfo'⟩, _⟩ := context_wf_getElem? hwf hbs0
        exact ⟨.bound bs0, hbs0, by simp [hinfo']⟩
      obtain ⟨bs, hbs, _⟩ := positionsSorts?_of_forall hps
      obtain ⟨rest, hrest, hfst, hspec⟩ := ih (fun k hk => hall k (List.mem_cons_of_mem _ hk))
      have hhd : regEntryFn T ctx j = some (j, (bs, ⟨s, hsok⟩), boundDeps ctx deps) := by
        simp only [regEntryFn, hj, Bind.bind, Option.bind, mkSort?_of_isSome hsok, hbs]
        rfl
      refine ⟨(j, (bs, ⟨s, hsok⟩), boundDeps ctx deps) :: rest, ?_, by simp [hfst], ?_⟩
      · rw [List.mapM_cons, hhd, hrest]; rfl
      · intro e he
        rcases List.mem_cons.mp he with rfl | htl
        · exact ⟨s, deps, hj, rfl, rfl, hbs⟩
        · exact hspec e htl

theorem findFinIdx?_eq_some_of_nodup {α : Type} {l : List (Nat × α)}
    {j : Nat} (hmem : j ∈ l.map Prod.fst) :
    ∃ (k : Fin l.length), l.findFinIdx? (fun e => e.1 == j) = some k ∧ (l.get k).1 = j := by
  cases h : l.findFinIdx? (fun e => e.1 == j) with
  | none =>
      have hall := List.findFinIdx?_eq_none_iff.mp h
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
      have := hall e he
      simp at this
  | some k =>
      have hsat : (l[k.val].1 == j) = true := List.findFinIdx?_eq_some_iff.mp h |>.1
      exact ⟨k, rfl, by simpa using eq_of_beq hsat⟩

theorem ctxReading_of_wf {T : Theory} {ctx : Context}
    (hwf : Context.WellFormed T.sortSignature ctx) :
    ∃ (Γ : Ctx (mm0Sig T)) (env : VarEnv (mm0Sig T) Γ)
      (B : Frame (mm0Sig T)) (regMap : RegMap T B),
      ctxBoundData T ctx = some ⟨Γ, env⟩ ∧
      ctxRegularFrame T ctx = some ⟨B, regMap⟩ ∧
      CtxReading T ctx Γ env B regMap := by
  have hbpNd : (boundPositions ctx).reverse.Nodup := List.nodup_reverse.mpr (boundPositions_nodup ctx)
  have hbpAll : ∀ i ∈ (boundPositions ctx).reverse, ∃ s, ctx[i]? = some (.bound s) := by
    intro i hi
    exact (mem_boundPositions_iff ctx i).mp (List.mem_reverse.mp hi)
  obtain ⟨Γ, env, hbound, hmem, hnmem, hinj, hsurj⟩ := ctxBoundDataGo_of_wf hwf _ hbpNd hbpAll
  have hrpAll : ∀ j ∈ regularPositions ctx, ∃ s deps, ctx[j]? = some (.regular s deps) := by
    intro j hj
    exact (mem_regularPositions_iff ctx j).mp hj
  obtain ⟨entries, hentries, hfst, hspec⟩ := mapM_regular_entries_of_wf hwf _ hrpAll
  let B : Frame (mm0Sig T) := ⟨Fin entries.length, fun k => (entries.get k).2.1⟩
  let regMap : RegMap T B := fun j =>
    match entries.findFinIdx? (fun e => e.1 == j) with
    | none => none
    | some k => some ⟨k, (entries.get k).2.2⟩
  have hregFrame : ctxRegularFrame T ctx = some ⟨B, regMap⟩ := by
    unfold ctxRegularFrame
    change (match (regularPositions ctx).mapM (regEntryFn T ctx) with | none => none | some entries => _) = _
    rw [hentries]
    rfl
  have hbd : ∀ i s, ctx[i]? = some (.bound s) →
      ∃ (ms : MM0Sort T) (v : Var Γ ms), ms.val = s ∧ env i = some ⟨ms, v⟩ := by
    intro i s hi
    have hmemI : i ∈ (boundPositions ctx).reverse :=
      List.mem_reverse.mpr ((mem_boundPositions_iff ctx i).mpr ⟨s, hi⟩)
    obtain ⟨ms, v, hctx', henv'⟩ := hmem i hmemI
    have hEq : Binder.bound ms.val = Binder.bound s := Option.some.inj (hctx'.symm.trans hi)
    cases hEq
    exact ⟨ms, v, rfl, henv'⟩
  have henvBound : ∀ i ms v, env i = some ⟨ms, v⟩ → ctx[i]? = some (.bound ms.val) := by
    intro i ms v hv
    by_cases hmemI : i ∈ (boundPositions ctx).reverse
    · obtain ⟨ms', v', hctx', henv'⟩ := hmem i hmemI
      have h1 : (⟨ms, v⟩ : Σ s : MM0Sort T, Var Γ s) = ⟨ms', v'⟩ :=
        Option.some.inj (hv.symm.trans henv')
      cases h1
      exact hctx'
    · rw [hnmem i hmemI] at hv; cases hv
  have hregNone : ∀ j s deps, ctx[j]? = some (.regular s deps) → env j = none := by
    intro j s deps hj
    apply hnmem
    intro hmemJ
    obtain ⟨s', hs'⟩ := hbpAll j hmemJ
    rw [hj] at hs'; cases hs'
  have hpsForall : ∀ (ps : List Nat) (bs : List (MM0Sort T)),
      positionsSorts? T ctx ps = some bs →
      (∀ d ∈ ps, ∃ s0, ctx[d]? = some (.bound s0)) →
      List.Forall₂ (fun s' d => ∃ v, env d = some ⟨s', v⟩) bs ps := by
    intro ps
    induction ps with
    | nil =>
        intro bs hbs _
        cases hbs; exact .nil
    | cons d ps ih =>
        intro bs hbs hall
        obtain ⟨s0, hs0⟩ := hall d List.mem_cons_self
        obtain ⟨ms, v, hms, hv⟩ := hbd d s0 hs0
        rw [positionsSorts?_cons, hs0, Option.bind_some] at hbs
        have hmk : mkSort? T (Binder.bound s0).sort = some ms := by
          change mkSort? T s0 = some ms
          rw [← hms]; exact mkSort?_of_isSome ms.property
        rw [hmk, Option.bind_some] at hbs
        cases hrest : positionsSorts? T ctx ps with
        | none => rw [hrest] at hbs; cases hbs
        | some rest =>
            rw [hrest] at hbs
            cases hbs
            exact .cons ⟨v, hv⟩ (ih rest hrest (fun d' hd' => hall d' (List.mem_cons_of_mem _ hd')))
  refine ⟨Γ, env, B, regMap, hbound, hregFrame,
    hbd, henvBound, hregNone, hinj, hsurj, ?_, ?_⟩
  · intro j s deps hj
    have hjMem : j ∈ entries.map Prod.fst := by
      rw [hfst]; exact (mem_regularPositions_iff ctx j).mpr ⟨s, deps, hj⟩
    obtain ⟨k, hk, hgk⟩ := findFinIdx?_eq_some_of_nodup hjMem
    obtain ⟨s', deps', hj', hs', hdeps', hpos⟩ := hspec (entries.get k) (List.get_mem entries k)
    rw [hgk] at hj'
    have hEq : Binder.regular s' deps' = Binder.regular s deps := Option.some.inj (hj'.symm.trans hj)
    cases hEq
    refine ⟨k, (entries.get k).2.2, by simp [regMap, hk], hs', hdeps', ?_⟩
    apply hpsForall _ _ hpos
    intro d hd
    rw [hdeps'] at hd
    exact ((mem_boundDeps_iff ctx deps d).mp hd).1
  · intro j k depIdxs hreg
    simp only [regMap] at hreg
    cases hf : entries.findFinIdx? (fun e => e.1 == j) with
    | none => simp [hf] at hreg
    | some k' =>
        simp only [hf, Option.some.injEq] at hreg
        cases hreg
        have hsat : (entries[k.val].1 == j) = true := (List.findFinIdx?_eq_some_iff.mp hf).1
        have hkj : (entries.get k).1 = j := by simpa using eq_of_beq hsat
        obtain ⟨s, deps, hj, hs, hdeps, _⟩ := hspec (entries.get k) (List.get_mem entries k)
        rw [hkj] at hj
        exact ⟨s, deps, hj, hs, hdeps⟩

/-! ## Appending dummy bound variables preserves `ctxRegularFrame` and weakens `ReadsTerm` -/

theorem ctxBoundData_append_bound {T : Theory} {ctx : Context}
    {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ}
    (hbd : ctxBoundData T ctx = some ⟨Γ, env⟩)
    {s : Nat} (ms : MM0Sort T) (hms : ms.val = s) :
    ctxBoundData T (ctx ++ [.bound s]) = some ⟨ms :: Γ, VarEnv.cons ctx.length ms env⟩ := by
  unfold ctxBoundData at hbd ⊢
  rw [boundPositions_append_bound, List.reverse_append, List.reverse_singleton, List.singleton_append]
  have hrest : ctxBoundDataGo T (ctx ++ [.bound s]) (boundPositions ctx).reverse = some ⟨Γ, env⟩ := by
    suffices ∀ (ps : List Nat), (∀ i ∈ ps, i < ctx.length) →
        ctxBoundDataGo T (ctx ++ [.bound s]) ps = ctxBoundDataGo T ctx ps by
      rw [this (boundPositions ctx).reverse (fun i hi => by
        obtain ⟨_, hs'⟩ := (mem_boundPositions_iff ctx i).mp (List.mem_reverse.mp hi)
        exact (List.getElem?_eq_some_iff.mp hs').1)]
      exact hbd
    intro ps
    induction ps with
    | nil => intro _; rfl
    | cons i ps ih =>
        intro hall
        have hilt : i < ctx.length := hall i List.mem_cons_self
        have htail := ih (fun j hj => hall j (List.mem_cons_of_mem _ hj))
        simp only [ctxBoundDataGo, List.getElem?_append_left hilt]
        rw [htail]
  have hmk : mkSort? T s = some ms := by rw [← hms]; exact mkSort?_of_isSome ms.property
  simp [ctxBoundDataGo, Binder.sort, hmk, hrest]

theorem ctxRegularFrame_append_bound {T : Theory} {ctx : Context}
    (hwf : Context.WellFormed T.sortSignature ctx) (s : Nat) :
    ctxRegularFrame T (ctx ++ [.bound s]) = ctxRegularFrame T ctx := by
  unfold ctxRegularFrame
  rw [regularPositions_append_bound]
  have hmap :
      (regularPositions ctx).mapM (regEntryFn T (ctx ++ [.bound s])) =
      (regularPositions ctx).mapM (regEntryFn T ctx) := by
    suffices ∀ (ps : List Nat), (∀ j ∈ ps, ∃ s0 deps, ctx[j]? = some (.regular s0 deps)) →
        ps.mapM (regEntryFn T (ctx ++ [.bound s])) = ps.mapM (regEntryFn T ctx) by
      exact this (regularPositions ctx) (fun j hj => (mem_regularPositions_iff ctx j).mp hj)
    intro ps
    induction ps with
    | nil => intro _; rfl
    | cons j ps ih =>
        intro hall
        obtain ⟨s0, deps, hj⟩ := hall j List.mem_cons_self
        have hjlt : j < ctx.length := (List.getElem?_eq_some_iff.mp hj).1
        have hdepsBelow : ∀ d ∈ deps, d < ctx.length := by
          intro d hd
          have hlt := ((context_wf_getElem? hwf hj).2 s0 deps rfl d hd).1
          omega
        have hbdEq : boundDeps (ctx ++ [.bound s]) deps = boundDeps ctx deps :=
          boundDeps_append_bound hdepsBelow s
        have hpsBelow : ∀ d ∈ boundDeps ctx deps, d < ctx.length := by
          intro d hd
          exact hdepsBelow d ((mem_boundDeps_iff ctx deps d).mp hd).2
        have hposEq : positionsSorts? T (ctx ++ [.bound s]) (boundDeps ctx deps) =
            positionsSorts? T ctx (boundDeps ctx deps) :=
          positionsSorts?_append_bound hpsBelow s
        have hhd : regEntryFn T (ctx ++ [.bound s]) j = regEntryFn T ctx j := by
          unfold regEntryFn
          rw [List.getElem?_append_left hjlt, hj]
          simp only [Bind.bind, Option.bind, hbdEq, hposEq]
        rw [List.mapM_cons, List.mapM_cons, hhd, ih (fun k hk => hall k (List.mem_cons_of_mem _ hk))]
  change (match (regularPositions ctx).mapM (regEntryFn T (ctx ++ [.bound s])) with
    | none => none | some entries => _) =
    (match (regularPositions ctx).mapM (regEntryFn T ctx) with
    | none => none | some entries => _)
  rw [hmap]

theorem varsBelow_occurs {n : Nat} :
    ∀ {e : Preterm}, Preterm.VarsBelow n e → ∀ {i : Nat}, Preterm.Occurs i e → i < n
  | .var _, hvb, _, .var => hvb
  | .app _ _, hvb, _, .function h => varsBelow_occurs hvb.1 h
  | .app _ _, hvb, _, .argument h => varsBelow_occurs hvb.2 h

theorem ReadsTerm.append_bound {T : Theory} {ctx : Context}
    {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ}
    {B : Frame (mm0Sig T)} {regMap : RegMap T B}
    (hcr : CtxReading T ctx Γ env B regMap)
    {e : Preterm} {s : MM0Sort T} {t : Term (signature (mm0Sig T) B.arity) Γ s}
    (hvb : Preterm.VarsBelow ctx.length e)
    (hread : ReadsTerm regMap env e s t) (ms : MM0Sort T) :
    ReadsTerm regMap (VarEnv.cons ctx.length ms env) e s (weaken t) := by
  have hren := hread.rename_env (Δ := ms :: Γ) (fun _ v => Var.succ v)
  apply hren.congr_env
  intro i hi
  have hilt : i < ctx.length := varsBelow_occurs hvb hi
  have hne : i ≠ ctx.length := by omega
  refine ⟨by simp [VarEnv.mapRen, VarEnv.cons, hne], ?_⟩
  intro name depIdxs _ hreg d hd
  obtain ⟨s0, deps, hctx, _, hdepsEq⟩ := hcr.reg_some_ctx i name depIdxs hreg
  rw [hdepsEq] at hd
  obtain ⟨⟨_, hdctx⟩, _⟩ := (mem_boundDeps_iff ctx deps d).mp hd
  have hdlt : d < ctx.length := (List.getElem?_eq_some_iff.mp hdctx).1
  have hdne : d ≠ ctx.length := by omega
  simp [VarEnv.mapRen, VarEnv.cons, hdne]

/-! ## Every saturated well-typed MM0 preterm reads as a GSLT term -/

theorem lookupVarArgs_of_forall₂ {S : Signature} {V : Type} {decl : V → MetaArity S} {Γ : Ctx S}
    [DecidableEq S.Srt] {env : VarEnv S Γ} :
    ∀ {bs : List S.Srt} {ds : List Nat},
      List.Forall₂ (fun s d => ∃ v, env d = some ⟨s, v⟩) bs ds →
      ∃ vargs, lookupVarArgs (S := S) (decl := decl) env bs ds = some vargs := by
  intro bs
  induction bs with
  | nil =>
      intro ds hfa
      cases hfa
      exact ⟨.nil, rfl⟩
  | cons s bs ih =>
      intro ds hfa
      cases hfa with
      | @cons _ d _ ds' hd hrest =>
          obtain ⟨v, hv⟩ := hd
          obtain ⟨rest, hrest'⟩ := ih hrest
          exact ⟨.cons (.var v) rest, by simp [lookupVarArgs, hv, hrest']⟩

theorem collectBoundArgs_of_fits {T : Theory} {ctx : Context}
    (hwf : ∀ b ∈ ctx, (T.sortSignature b.sort).isSome = true) :
    ∀ (pos : Nat) (bs : Context) (args : List Preterm),
      List.Forall₂ (Preterm.FitsBinder T.termSignature ctx) args bs →
      ∃ bargs, collectBoundArgs T pos bs args = some bargs ∧
        ∀ k x ms, bargs.lookup k = some (x, ms) →
          ctx[x]? = some (.bound ms.val) ∧ bs[k - pos]? = some (.bound ms.val) ∧ pos ≤ k := by
  intro pos bs
  induction bs generalizing pos with
  | nil =>
      intro args hfits
      cases hfits
      exact ⟨[], rfl, fun _ _ _ h => by cases h⟩
  | cons b bs ih =>
      intro args hfits
      cases hfits with
      | @cons a _ args' _ ha hrest =>
          cases b with
          | regular _ _ =>
              obtain ⟨bargs, hb, hspec⟩ := ih (pos + 1) args' hrest
              refine ⟨bargs, hb, fun k x ms hk => ?_⟩
              obtain ⟨hx, hbs, hge⟩ := hspec k x ms hk
              have hsub : k - pos = (k - (pos + 1)) + 1 := by omega
              exact ⟨hx, by simpa [hsub] using hbs, by omega⟩
          | bound s =>
              cases ha with
              | @bound x _ hctx =>
                  have hsok : (T.sortSignature s).isSome = true :=
                    hwf (.bound s) (List.mem_of_getElem? hctx)
                  obtain ⟨rest, hbr, hspec⟩ := ih (pos + 1) args' hrest
                  refine ⟨(pos, x, ⟨s, hsok⟩) :: rest, by simp [collectBoundArgs, mkSort?_of_isSome hsok, hbr], ?_⟩
                  intro k x' ms hk
                  simp only [List.lookup_cons] at hk
                  by_cases hkp : (k == pos) = true
                  · simp only [hkp, Option.some.injEq, Prod.mk.injEq] at hk
                    rcases hk with ⟨rfl, rfl⟩
                    have hkeq : k = pos := eq_of_beq hkp
                    subst hkeq
                    exact ⟨hctx, by simp, Nat.le_refl _⟩
                  · simp only [hkp] at hk
                    obtain ⟨hx', hbs', hge⟩ := hspec k x' ms hk
                    have hsub : k - pos = (k - (pos + 1)) + 1 := by omega
                    exact ⟨hx', by simpa [hsub] using hbs', by omega⟩

theorem collectBoundArgs_lookup_bound {T : Theory} :
    ∀ (pos : Nat) (bs : Context) (args : List Preterm) (bargs : List (Nat × Nat × MM0Sort T)),
      collectBoundArgs T pos bs args = some bargs →
      ∀ k s, bs[k]? = some (.bound s) →
        ∃ x ms, ms.val = s ∧ bargs.lookup (pos + k) = some (x, ms) := by
  intro pos bs
  induction bs generalizing pos with
  | nil => intro _ _ _ _ _ hk; cases hk
  | cons b bs ih =>
      intro args bargs hb k s hk
      cases args with
      | nil => cases b <;> cases hb
      | cons a args =>
          cases b with
          | regular _ _ =>
              cases k with
              | zero => cases hk
              | succ k' =>
                  have h1 := ih (pos + 1) args bargs hb k' s hk
                  simpa [Nat.add_assoc, Nat.add_comm 1] using h1
          | bound s0 =>
              cases a with
              | term _ => cases hb
              | app _ _ => cases hb
              | var x0 =>
                  simp only [collectBoundArgs, Bind.bind, Option.bind] at hb
                  cases hms : mkSort? T s0 with
                  | none => simp [hms] at hb
                  | some ms0 =>
                      simp only [hms] at hb
                      cases hbr : collectBoundArgs T (pos + 1) bs args with
                      | none => simp [hbr] at hb
                      | some rest =>
                          simp only [hbr, Option.some.injEq] at hb
                          subst bargs
                          cases k with
                          | zero =>
                              simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
                              cases hk
                              exact ⟨x0, ms0, mkSort?_eq_some hms, by simp⟩
                          | succ k' =>
                              obtain ⟨x', ms', hms', hlk'⟩ := ih (pos + 1) args rest hbr k' s hk
                              have hne : (pos + (k' + 1) == pos) = false := beq_false_of_ne (by omega)
                              refine ⟨x', ms', hms', ?_⟩
                              simp only [List.lookup_cons, hne]
                              simpa [Nat.add_assoc, Nat.add_comm 1] using hlk'

theorem collectRegularArgs_of_fits {T : Theory} {ctx : Context} (td : TermDecl) :
    ∀ (bs : Context) (args : List Preterm),
      List.Forall₂ (Preterm.FitsBinder T.termSignature ctx) args bs →
      ∃ rargs, collectRegularArgs td bs args = some rargs ∧
        ∀ ar, bs.foldr (termArityStep T td) (some []) = some ar →
        List.Forall₂ (fun (a : List (MM0Sort T) × MM0Sort T) (p : Finset Nat × Preterm) =>
          positionsSorts? T td.arguments (boundDeps td.arguments p.1) = some a.1 ∧
          Preterm.HasType T.termSignature ctx p.2 [] a.2.val) ar rargs := by
  intro bs
  induction bs with
  | nil =>
      intro args hfits
      cases hfits
      exact ⟨[], rfl, fun ar har => by cases har; exact .nil⟩
  | cons b bs ih =>
      intro args hfits
      cases hfits with
      | @cons a _ args' _ ha hrest =>
          obtain ⟨rargs, hr, hspec⟩ := ih args' hrest
          cases b with
          | bound _ => exact ⟨rargs, hr, hspec⟩
          | regular s deps =>
              cases ha with
              | regular htype =>
                  refine ⟨(deps, a) :: rargs, by simp [collectRegularArgs, hr], ?_⟩
                  intro ar har
                  simp only [List.foldr_cons, termArityStep] at har
                  cases hpos : positionsSorts? T td.arguments (boundDeps td.arguments deps) with
                  | none => rw [hpos] at har; cases har
                  | some bs' =>
                      rw [hpos] at har
                      cases hms : mkSort? T s with
                      | none => rw [hms] at har; cases har
                      | some ms =>
                          rw [hms] at har
                          cases hfold : bs.foldr (termArityStep T td) (some []) with
                          | none => rw [hfold] at har; cases har
                          | some arRest =>
                              rw [hfold] at har
                              cases har
                              exact .cons ⟨hpos, (mkSort?_eq_some hms).symm ▸ htype⟩
                                (hspec arRest hfold)

theorem buildBinderList_of_positionsSorts? {T : Theory} {td : TermDecl}
    {args : List Preterm} {bargs : List (Nat × Nat × MM0Sort T)}
    (hb : collectBoundArgs T 0 td.arguments args = some bargs) :
    ∀ (ks : List Nat) (bs : List (MM0Sort T)),
      positionsSorts? T td.arguments ks = some bs →
      (∀ k ∈ ks, ∃ s, td.arguments[k]? = some (.bound s)) →
      ∃ xs, buildBinderList bargs bs ks = some xs ∧
        ∀ p ∈ xs, ∃ k, bargs.lookup k = some p := by
  intro ks
  induction ks with
  | nil =>
      intro bs hpos _
      cases hpos
      exact ⟨[], rfl, fun _ h => by cases h⟩
  | cons k ks ih =>
      intro bs hpos hall
      obtain ⟨s, hs⟩ := hall k List.mem_cons_self
      obtain ⟨x, ms, hms, hlk⟩ := collectBoundArgs_lookup_bound 0 td.arguments args bargs hb k s hs
      simp only [Nat.zero_add] at hlk
      rw [positionsSorts?_cons, hs, Option.bind_some] at hpos
      have hmk : mkSort? T (Binder.bound s).sort = some ms := by
        change mkSort? T s = some ms
        rw [← hms]; exact mkSort?_of_isSome ms.property
      rw [hmk, Option.bind_some] at hpos
      cases hrest : positionsSorts? T td.arguments ks with
      | none => rw [hrest] at hpos; cases hpos
      | some bsRest =>
          rw [hrest] at hpos
          cases hpos
          obtain ⟨xsRest, hblRest, hmemRest⟩ := ih bsRest hrest (fun j hj => hall j (List.mem_cons_of_mem _ hj))
          refine ⟨(x, ms) :: xsRest, by simp [buildBinderList, hlk, hblRest], ?_⟩
          intro p hp
          rcases List.mem_cons.mp hp with rfl | htl
          · exact ⟨k, hlk⟩
          · exact hmemRest p htl

/-- Generalized reading existence theorem: works uniformly for both target contexts
(`CtxReading`) and axiom formal contexts (`axiomRule?`). -/
theorem ReadsTerm.of_hasType_gen {T : Theory} (hwf : tableWF T = true)
    {ctx : Context} (hctxSorts : ∀ b ∈ ctx, (T.sortSignature b.sort).isSome = true)
    {B : Frame (mm0Sig T)} {regMap : RegMap T B} :
    ∀ (n : Nat) {e : Preterm}, pretermSize e ≤ n →
    ∀ {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ} {s : Nat},
      (∀ i s0, ctx[i]? = some (.bound s0) → ∃ ms v, ms.val = s0 ∧ env i = some ⟨ms, v⟩) →
      (∀ i ms v, env i = some ⟨ms, v⟩ → ∀ s0, ctx[i]? = some (.bound s0) → ms.val = s0) →
      (∀ j s0 deps, ctx[j]? = some (.regular s0 deps) → env j = none) →
      (∀ j s0 deps, ctx[j]? = some (.regular s0 deps) →
        ∃ (k : B.Names) (depIdxs : List Nat),
          regMap j = some ⟨k, depIdxs⟩ ∧ (B.arity k).2.val = s0 ∧
          List.Forall₂ (fun s' d => ∃ v, env d = some ⟨s', v⟩) (B.arity k).1 depIdxs) →
      Preterm.HasType T.termSignature ctx e [] s →
      ∃ (ms : MM0Sort T) (t : Term (signature (mm0Sig T) B.arity) Γ ms),
        ms.val = s ∧ ReadsTerm regMap env e ms t := by
  intro n
  induction n with
  | zero =>
      intro e he
      cases e <;> simp [pretermSize] at he
  | succ n ih =>
      intro e hsz Γ env s hbd hbdSort hregNone hregOk htype
      have hspEq := spine_eq_applyArgs e
      cases hsp : spine e with
      | mk hd args =>
          rw [hsp] at hspEq
          rw [← hspEq] at htype
          obtain ⟨consumed, hfn, hfits⟩ := (Preterm.HasType.applyArgs_iff _ _ _ _ _ _).mp htype
          rw [List.append_nil] at hfn
          cases hd with
          | app _ _ =>
              have : ∀ (e0 : Preterm) (acc : List Preterm), ¬ ∃ f a, (spineAux e0 acc).1 = .app f a := by
                intro e0
                induction e0 with
                | var _ => intro _ ⟨_, _, h⟩; cases h
                | term _ => intro _ ⟨_, _, h⟩; cases h
                | app f a ihf _ => intro acc; exact ihf (a :: acc)
              exact False.elim (this e [] ⟨_, _, congrArg Prod.fst hsp⟩)
          | var i =>
              cases hfn with
              | @var _ b hctx =>
                  cases hfits
                  rw [← hspEq]
                  cases b with
                  | bound s0 =>
                      obtain ⟨ms, v, hms, hv⟩ := hbd i s0 hctx
                      exact ⟨ms, .var v, hms, .bvar hv⟩
                  | regular s0 deps =>
                      obtain ⟨k, depIdxs, hreg, hret, hdeps⟩ := hregOk i s0 deps hctx
                      obtain ⟨vargs, hva⟩ := lookupVarArgs_of_forall₂ (S := mm0Sig T) (decl := B.arity) hdeps
                      exact ⟨(B.arity k).2, .op (.inr (.mk k)) vargs, hret,
                        .rvar (hregNone i s0 deps hctx) hreg hva⟩
          | term tid =>
              cases hfn with
              | @term _ td hsig =>
                  have hadm : TermDecl.Admissible T.sortSignature td := (tableWF_term hwf hsig).1
                  obtain ⟨info, hinfo, _⟩ := hadm.result
                  have hretOk : (T.sortSignature td.resultSort).isSome = true := by simp [hinfo]
                  obtain ⟨ar, har⟩ := termArity?_of_admissible hadm
                  let ms : MM0Sort T := ⟨td.resultSort, hretOk⟩
                  let op : MM0Op T ms := ⟨tid, td, hsig, rfl, ar, har⟩
                  obtain ⟨bargs, hb, hbfits⟩ := collectBoundArgs_of_fits hctxSorts 0 td.arguments args hfits
                  obtain ⟨rargs, hr, hrspec⟩ := collectRegularArgs_of_fits td td.arguments args hfits
                  have hrfa := hrspec ar har
                  have hszArgs : ∀ p ∈ rargs, pretermSize p.2 ≤ n := by
                    intro p hp
                    have hmem : p.2 ∈ args := collectRegularArgs_mem td hr p hp
                    have hlt : pretermSize p.2 < pretermSize e := by
                      apply spine_arg_pretermSize_lt e p.2
                      rw [hsp]; exact hmem
                    omega
                  have hbuildArgs :
                      ∀ (as' : List (List (MM0Sort T) × MM0Sort T)) (rs' : List (Finset Nat × Preterm)),
                        List.Forall₂ (fun (a : List (MM0Sort T) × MM0Sort T) (p : Finset Nat × Preterm) =>
                          positionsSorts? T td.arguments (boundDeps td.arguments p.1) = some a.1 ∧
                          Preterm.HasType T.termSignature ctx p.2 [] a.2.val) as' rs' →
                        (∀ p ∈ rs', pretermSize p.2 ≤ n) →
                        ∃ gargs, ReadsArgs regMap env td bargs as' rs' gargs := by
                    intro as' rs' hfa
                    induction hfa with
                    | nil => intro _; exact ⟨.nil, .nil⟩
                    | @cons a p asRest rsRest hap hrestFA ihArgs =>
                        intro hszList
                        rcases a with ⟨bs0, s0⟩
                        rcases p with ⟨deps0, arg0⟩
                        obtain ⟨hpos0, htype0⟩ := hap
                        obtain ⟨xs, hbl, hxsMem⟩ := buildBinderList_of_positionsSorts? hb
                          (boundDeps td.arguments deps0) bs0 hpos0
                          (fun k hk => ((mem_boundDeps_iff td.arguments deps0 k).mp hk).1)
                        have hxsBound : ∀ q ∈ xs, ctx[q.1]? = some (.bound q.2.val) := by
                          intro q hq
                          obtain ⟨k, hlk⟩ := hxsMem q hq
                          exact (hbfits k q.1 q.2 hlk).1
                        have hExtCompat :
                            ∀ (ys : List (Nat × MM0Sort T)),
                              (∀ q ∈ ys, ctx[q.1]? = some (.bound q.2.val)) →
                              (∀ i s1, ctx[i]? = some (.bound s1) →
                                ∃ ms1 v1, ms1.val = s1 ∧ VarEnv.extend ys env i = some ⟨ms1, v1⟩) ∧
                              (∀ i ms1 v1, VarEnv.extend ys env i = some ⟨ms1, v1⟩ →
                                ∀ s1, ctx[i]? = some (.bound s1) → ms1.val = s1) ∧
                              (∀ j s1 deps1, ctx[j]? = some (.regular s1 deps1) →
                                VarEnv.extend ys env j = none) ∧
                              (∀ j s1 deps1, ctx[j]? = some (.regular s1 deps1) →
                                ∃ (k : B.Names) (depIdxs : List Nat),
                                  regMap j = some ⟨k, depIdxs⟩ ∧ (B.arity k).2.val = s1 ∧
                                  List.Forall₂ (fun s' d => ∃ v, VarEnv.extend ys env d = some ⟨s', v⟩)
                                    (B.arity k).1 depIdxs) := by
                          intro ys
                          induction ys with
                          | nil => intro _; exact ⟨hbd, hbdSort, hregNone, hregOk⟩
                          | cons q qs ihYs =>
                              intro hqs
                              obtain ⟨ih1, ih2, ih3, ih4⟩ := ihYs (fun r hr => hqs r (List.mem_cons_of_mem _ hr))
                              rcases q with ⟨x0, sx0⟩
                              have hx0 : ctx[x0]? = some (.bound sx0.val) := hqs (x0, sx0) List.mem_cons_self
                              refine ⟨?_, ?_, ?_, ?_⟩
                              · intro i s1 hi
                                by_cases hix : i = x0
                                · subst hix
                                  have hEq : Binder.bound sx0.val = Binder.bound s1 :=
                                    Option.some.inj (hx0.symm.trans hi)
                                  cases hEq
                                  exact ⟨sx0, .zero, rfl, by simp [VarEnv.extend, VarEnv.cons]⟩
                                · obtain ⟨ms1, v1, hms1, hv1⟩ := ih1 i s1 hi
                                  exact ⟨ms1, .succ v1, hms1, by simp [VarEnv.extend, VarEnv.cons, hix, hv1]⟩
                              · intro i ms1 v1 hv1 s1 hi
                                simp only [VarEnv.extend, VarEnv.cons] at hv1
                                by_cases hix : i = x0
                                · subst hix
                                  simp only [↓reduceIte, Option.some.injEq] at hv1
                                  cases hv1
                                  have hEq : Binder.bound sx0.val = Binder.bound s1 :=
                                    Option.some.inj (hx0.symm.trans hi)
                                  cases hEq; rfl
                                · simp only [hix, ↓reduceIte] at hv1
                                  cases he : VarEnv.extend qs env i with
                                  | none => simp [he] at hv1
                                  | some sv =>
                                      rcases sv with ⟨ms2, v2⟩
                                      simp only [he, Option.map_some, Option.some.injEq] at hv1
                                      cases hv1
                                      exact ih2 i ms1 v2 he s1 hi
                              · intro j s1 deps1 hj
                                have hne : j ≠ x0 := by intro h; subst h; rw [hx0] at hj; cases hj
                                simp [VarEnv.extend, VarEnv.cons, hne, ih3 j s1 deps1 hj]
                              · intro j s1 deps1 hj
                                obtain ⟨k, depIdxs, hreg, hret, hfaD⟩ := ih4 j s1 deps1 hj
                                refine ⟨k, depIdxs, hreg, hret, ?_⟩
                                apply hfaD.imp
                                intro s' d ⟨v, hv⟩
                                by_cases hdx : d = x0
                                · subst hdx
                                  have hEq : s'.val = sx0.val := ih2 d s' v hv sx0.val hx0
                                  have hss : sx0 = s' := Subtype.ext hEq.symm
                                  subst hss
                                  exact ⟨.zero, by simp [VarEnv.extend, VarEnv.cons]⟩
                                · exact ⟨.succ v, by simp [VarEnv.extend, VarEnv.cons, hdx, hv]⟩
                        obtain ⟨e1, e2, e3, e4⟩ := hExtCompat xs hxsBound
                        obtain ⟨ms0, t0, hms0, hread0⟩ :=
                          ih (hszList (deps0, arg0) List.mem_cons_self) e1 e2 e3 e4 htype0
                        have hs0Eq : ms0 = s0 := Subtype.ext hms0
                        subst hs0Eq
                        obtain ⟨restG, hrestG⟩ := ihArgs (fun q hq => hszList q (List.mem_cons_of_mem _ hq))
                        exact ⟨.cons (buildBinderList_map_snd bargs hbl ▸ t0) restG,
                          .cons hbl hread0 hrestG⟩
                  obtain ⟨gargs, hgargs⟩ := hbuildArgs ar rargs hrfa hszArgs
                  rw [← hspEq]
                  exact ⟨ms, .op (.inl op) gargs, rfl, .term op hb hr hgargs⟩

theorem ReadsTerm.of_hasType {T : Theory} (hwf : tableWF T = true)
    {ctx : Context} (hctxWf : Context.WellFormed T.sortSignature ctx)
    {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ}
    {B : Frame (mm0Sig T)} {regMap : RegMap T B}
    (hcr : CtxReading T ctx Γ env B regMap)
    {e : Preterm} {s : Nat} (htype : Preterm.HasType T.termSignature ctx e [] s) :
    ∃ (ms : MM0Sort T) (t : Term (signature (mm0Sig T) B.arity) Γ ms),
      ms.val = s ∧ ReadsTerm regMap env e ms t := by
  have hctxSorts : ∀ b ∈ ctx, (T.sortSignature b.sort).isSome = true := by
    intro b hb
    obtain ⟨i, hilt, rfl⟩ := List.mem_iff_getElem.mp hb
    obtain ⟨⟨info, hinfo⟩, _⟩ := context_wf_getElem? hctxWf (List.getElem?_eq_getElem hilt)
    simp [hinfo]
  exact ReadsTerm.of_hasType_gen hwf hctxSorts (pretermSize e) (Nat.le_refl _)
    hcr.bound_some
    (fun i ms v hv s0 hi => by
      have h1 := hcr.env_some_bound i ms v hv
      have hEq : Binder.bound ms.val = Binder.bound s0 := Option.some.inj (h1.symm.trans hi)
      cases hEq; rfl)
    hcr.reg_none
    (fun j s0 deps hj => let ⟨k, ds, hr, hret, _, hfa⟩ := hcr.reg_some j s0 deps hj; ⟨k, ds, hr, hret, hfa⟩)
    htype

theorem readJudgment_of_isStatement {T : Theory} (hwf : tableWF T = true)
    {ctx : Context} (hctxWf : Context.WellFormed T.sortSignature ctx)
    {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ}
    {B : Frame (mm0Sig T)} {regMap : RegMap T B}
    (hcr : CtxReading T ctx Γ env B regMap)
    {e : Preterm} (hstmt : Preterm.IsStatement T.sortSignature T.termSignature ctx e) :
    ∃ (hd : MM0Head T) (t : Term (signature (mm0Sig T) B.arity) Γ hd.val),
      ReadsTerm regMap env e hd.val t ∧
      readJudgment regMap env hd e = some ⟨hd, Γ, .cons t .nil⟩ := by
  obtain ⟨s, info, htype, hinfo, hprov⟩ := hstmt
  obtain ⟨ms, t, hms, hread⟩ := ReadsTerm.of_hasType hwf hctxWf hcr htype
  let hd : MM0Head T := ⟨ms, ⟨info, hms.symm ▸ hinfo, hprov⟩⟩
  refine ⟨hd, t, hread, ?_⟩
  exact (readJudgment_eq_some_iff regMap env hd e _).mpr ⟨t, hread, rfl⟩

/-! ## Axiom instantiation soundness (`axiomRule?_of_admissible`) -/

theorem hasVar_of_occurs_regular {ctx : Context} {y d s : Nat} {deps : Finset Nat} {e : Preterm}
    (hoc : Preterm.Occurs y e) (hreg : ctx[y]? = some (.regular s deps)) (hd : d ∈ deps) :
    Preterm.HasVar ctx d e := by
  induction hoc with
  | var => exact .regular hreg hd
  | function _ ih => exact .function ih
  | argument _ ih => exact .argument ih

theorem lookup_filterMap_of_nodup {α : Type} (f : Nat → Option α) :
    ∀ {l : List Nat}, l.Nodup →
      ∀ u, (l.filterMap fun k => (f k).map (k, ·)).lookup u = if u ∈ l then f u else none
  | [], _, u => rfl
  | a :: l, hnd, u => by
      obtain ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
      have ih := lookup_filterMap_of_nodup f hnd' u
      cases hfa : f a with
      | none =>
          simp only [List.filterMap_cons, hfa, Option.map_none, List.mem_cons]
          by_cases hua : u = a
          · subst hua; simp [hna, ih, hfa]
          · simp [hua, ih]
      | some v =>
          simp only [List.filterMap_cons, hfa, Option.map_some, List.lookup_cons, List.mem_cons]
          by_cases hua : u = a
          · subst hua; simp [hfa]
          · have hbeq : (u == a) = false := beq_false_of_ne hua
            simp [hbeq, hua, ih]

theorem nodup_fst_filterMap {α : Type} (f : Nat → Option α) :
    ∀ {l : List Nat}, l.Nodup →
      ((l.filterMap fun k => (f k).map (k, ·)).map Prod.fst).Nodup
  | [], _ => .nil
  | a :: l, hnd => by
      obtain ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
      have ih := nodup_fst_filterMap f hnd'
      cases hfa : f a with
      | none => simpa [List.filterMap_cons, hfa] using ih
      | some v =>
          simp only [List.filterMap_cons, hfa, Option.map_some, List.map_cons, List.nodup_cons]
          refine ⟨?_, ih⟩
          intro hmem
          obtain ⟨p, hp, hpa⟩ := List.mem_map.mp hmem
          obtain ⟨k, hk, hfk⟩ := List.mem_filterMap.mp hp
          cases hfk' : f k with
          | none => simp [hfk'] at hfk
          | some w =>
              simp only [hfk', Option.map_some, Option.some.injEq] at hfk
              subst hfk
              dsimp only at hpa
              subst hpa
              exact hna hk

theorem lookup_of_mem_nodup {α : Type} {l : List (Nat × α)} (hnd : (l.map Prod.fst).Nodup)
    {k : Nat} {v : α} (hmem : (k, v) ∈ l) : l.lookup k = some v := by
  induction l with
  | nil => cases hmem
  | cons hd tl ih =>
      rcases hd with ⟨a, b⟩
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hmem with heq | htl
      · cases heq; simp
      · have hne : k ≠ a := fun h => hnd.1 (List.mem_map.mpr ⟨(k, v), htl, h⟩)
        have hbeq : (k == a) = false := beq_false_of_ne hne
        simp only [List.lookup_cons, hbeq]
        exact ih hnd.2 htl

def axRegEntryFn (T : Theory) (ax : TheoremDecl) (Γ : Ctx (mm0Sig T))
    (bMap : List (Nat × Σ s : MM0Sort T, Var Γ s)) (j : Nat) :
    Option (Nat × List ((Σ s : MM0Sort T, Var Γ s) × Nat) × MM0Sort T) := do
  let b : Binder ← ax.arguments[j]?
  match b with
  | Binder.bound _ => none
  | Binder.regular s deps => do
      let ms ← mkSort? T s
      let forbid : List (Σ s : (mm0Sig T).Srt, Var Γ s) :=
        (boundPositions ax.arguments).filterMap fun u =>
          if u ∈ deps then none else bMap.lookup u
      let allowed := allowedVarsIdx (S := mm0Sig T) forbid
      pure (j, allowed, ms)

theorem mapM_axRegEntries_of_wf {T : Theory} {ax : TheoremDecl}
    (hwf : Context.WellFormed T.sortSignature ax.arguments)
    {Γ : Ctx (mm0Sig T)} (bMap : List (Nat × Σ s : MM0Sort T, Var Γ s)) :
    ∀ (ps : List Nat),
      (∀ j ∈ ps, ∃ s deps, ax.arguments[j]? = some (.regular s deps)) →
      ∃ regEntries : List (Nat × List ((Σ s : MM0Sort T, Var Γ s) × Nat) × MM0Sort T),
        ps.mapM (axRegEntryFn T ax Γ bMap) = some regEntries ∧
        regEntries.map Prod.fst = ps ∧
        ∀ e ∈ regEntries,
          ∃ s deps, ax.arguments[e.1]? = some (.regular s deps) ∧
            e.2.2.val = s ∧
            e.2.1 = allowedVarsIdx (S := mm0Sig T)
              ((boundPositions ax.arguments).filterMap fun u =>
                if u ∈ deps then none else bMap.lookup u) := by
  intro ps
  induction ps with
  | nil => intro _; exact ⟨[], rfl, rfl, fun _ h => by cases h⟩
  | cons j ps ih =>
      intro hall
      obtain ⟨s, deps, hj⟩ := hall j List.mem_cons_self
      obtain ⟨⟨info, hinfo⟩, _⟩ := context_wf_getElem? hwf hj
      have hsok : (T.sortSignature s).isSome = true := by simp [Binder.sort] at hinfo; simp [hinfo]
      let forbid : List (Σ s : (mm0Sig T).Srt, Var Γ s) :=
        (boundPositions ax.arguments).filterMap fun u =>
          if u ∈ deps then none else bMap.lookup u
      let allowed := allowedVarsIdx (S := mm0Sig T) forbid
      have hhd : axRegEntryFn T ax Γ bMap j = some (j, allowed, ⟨s, hsok⟩) := by
        simp only [axRegEntryFn, hj, Bind.bind, Option.bind, mkSort?_of_isSome hsok]
        rfl
      obtain ⟨rest, hrest, hfst, hspec⟩ := ih (fun k hk => hall k (List.mem_cons_of_mem _ hk))
      refine ⟨(j, allowed, ⟨s, hsok⟩) :: rest, ?_, by simp [hfst], ?_⟩
      · rw [List.mapM_cons, hhd, hrest]; rfl
      · intro e he
        rcases List.mem_cons.mp he with rfl | htl
        · exact ⟨s, deps, hj, rfl, rfl⟩
        · exact hspec e htl

theorem forall₂_getElem? {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) (i : Nat) {b : β} (hi : l₂[i]? = some b) :
    ∃ a, l₁[i]? = some a ∧ R a b := by
  induction h generalizing i with
  | nil => simp at hi
  | cons hab hrest ih =>
      cases i with
      | zero => simp at hi; subst hi; exact ⟨_, rfl, hab⟩
      | succ i' => exact ih i' hi

/-- **Key Theorem-Application Lemma**: every admissible MM0 theorem instantiation in a
well-formed table `T` is realized by an `MM0Site.axiomSite` of `mm0Presentation T` and an
explicit contextual assignment `σ`. -/
theorem axiomRule?_of_admissible {T : Theory} (hwf : tableWF T = true)
    {id : Nat} {ax : TheoremDecl} (hfound : T.theoremSignature id = some ax)
    {target : Context} (htargetWf : Context.WellFormed T.sortSignature target)
    {Γ : Ctx (mm0Sig T)} {envB : VarEnv (mm0Sig T) Γ}
    {B : Frame (mm0Sig T)} {regMapB : RegMap T B}
    (hcr : CtxReading T target Γ envB B regMapB)
    {args : List Preterm} {inst : TheoremInstance}
    (hinst : TheoremDecl.Instantiates T.termSignature target ax args inst) :
    ∃ (assign : BoundAssign T ax Γ) (hHead : MM0Head T)
      (ok : (axiomRule? T ax Γ assign.bMap hHead).isSome = true)
      (σ : Assignment ((axiomRule? T ax Γ assign.bMap hHead).get ok).frame.arity B.arity),
      (∃ tC, ReadsTerm regMapB envB inst.conclusion hHead.val tC ∧
        ((axiomRule? T ax Γ assign.bMap hHead).get ok).conclusion.instantiate σ =
          ⟨hHead, Γ, .cons tC .nil⟩) ∧
      List.Forall₂
        (fun (premJ : Judgment (mm0JudgeArity T) ((axiomRule? T ax Γ assign.bMap hHead).get ok).frame)
             (h' : Preterm) =>
          ∃ (t : Term (signature (mm0Sig T) B.arity) Γ premJ.head.val),
            ReadsTerm regMapB envB h' premJ.head.val t ∧
            premJ.instantiate σ = ⟨premJ.head, Γ, .cons t .nil⟩)
        ((axiomRule? T ax Γ assign.bMap hHead).get ok).premises
        inst.hypotheses := by
  have haxAdm : TheoremDecl.Admissible T.sortSignature T.termSignature ax := tableWF_thm hwf hfound
  let sub : Substitution := Substitution.ofList args
  -- 1. Build `boundImg` and `bMap` for bound formals of `ax`.
  let boundImg : Nat → Option Nat := fun u =>
    if u ∈ boundPositions ax.arguments then
      match args[u]? with
      | some (.var y) => some y
      | _ => none
    else none
  let bMapFn : Nat → Option (Σ s : MM0Sort T, Var Γ s) := fun u =>
    (boundImg u).bind envB
  let bMap : List (Nat × Σ s : MM0Sort T, Var Γ s) :=
    (boundPositions ax.arguments).filterMap fun u => (bMapFn u).map (u, ·)
  have hboundImg_spec : ∀ u s, ax.arguments[u]? = some (.bound s) →
      ∃ y ms v, boundImg u = some y ∧ args[u]? = some (.var y) ∧
        target[y]? = some (.bound s) ∧ ms.val = s ∧ envB y = some ⟨ms, v⟩ := by
    intro u s hu
    obtain ⟨a, ha, hfits⟩ := forall₂_getElem? hinst.admissible.typed u hu
    cases hfits with
    | @bound y _ hy =>
        obtain ⟨ms, v, hms, hv⟩ := hcr.bound_some y s hy
        have huMem : u ∈ boundPositions ax.arguments := (mem_boundPositions_iff ax.arguments u).mpr ⟨s, hu⟩
        exact ⟨y, ms, v, by simp [boundImg, huMem, ha], ha, hy, hms, hv⟩
  have hboundImg_rev : ∀ u y, boundImg u = some y →
      u ∈ boundPositions ax.arguments ∧ args[u]? = some (.var y) ∧
      ∃ s, ax.arguments[u]? = some (.bound s) ∧ target[y]? = some (.bound s) := by
    intro u y hbi
    simp only [boundImg] at hbi
    split at hbi
    · rename_i huMem
      obtain ⟨s, hu⟩ := (mem_boundPositions_iff ax.arguments u).mp huMem
      obtain ⟨y', _, _, _, ha, hy, _, _⟩ := hboundImg_spec u s hu
      rw [ha] at hbi
      cases hbi
      exact ⟨huMem, ha, s, hu, hy⟩
    · cases hbi
  have hboundImg_inj : ∀ u₁ u₂ y, boundImg u₁ = some y → boundImg u₂ = some y → u₁ = u₂ := by
    intro u₁ u₂ y h₁ h₂
    obtain ⟨_, ha₁, s₁, hu₁, hy₁⟩ := hboundImg_rev u₁ y h₁
    obtain ⟨_, ha₂, s₂, hu₂, _⟩ := hboundImg_rev u₂ y h₂
    by_contra hne
    have hnotHas : ¬ Preterm.HasVar ax.arguments u₁ (.var u₂) := by
      rw [Preterm.hasVar_var_iff]
      rintro (⟨_, hu2', heq⟩ | ⟨_, _, hu2', _⟩)
      · exact hne heq
      · rw [hu₂] at hu2'; cases hu2'
    have hnotTarget := hinst.admissible.preserves_independence hu₁ hu₂ hnotHas ha₁ ha₂
    exact hnotTarget (Preterm.HasVar.bound hy₁)
  have hbMap_lookup : ∀ u, bMap.lookup u = if u ∈ boundPositions ax.arguments then bMapFn u else none :=
    lookup_filterMap_of_nodup bMapFn (boundPositions_nodup ax.arguments)
  have hbMap_nodup : (bMap.map Prod.fst).Nodup :=
    nodup_fst_filterMap bMapFn (boundPositions_nodup ax.arguments)
  let assign : BoundAssign T ax Γ := {
    bMap := bMap
    nodup := hbMap_nodup
    onlyBound := fun u hu => by
      rw [hbMap_lookup u] at hu
      split at hu
      · assumption
      · cases hu
    covers := fun u huMem => by
      obtain ⟨s, hu⟩ := (mem_boundPositions_iff ax.arguments u).mp huMem
      obtain ⟨y, ms, v, hbi, _, _, hms, hv⟩ := hboundImg_spec u s hu
      exact ⟨ms, v, by simp only [hbMap_lookup, huMem, ↓reduceIte, bMapFn, hbi]; exact hv,
        by simp [hu, Binder.sort, hms]⟩
    inj := fun u₁ u₂ s₁ s₂ v₁ v₂ hl₁ hl₂ hsame => by
      rw [hbMap_lookup u₁] at hl₁
      rw [hbMap_lookup u₂] at hl₂
      split at hl₁
      · split at hl₂
        · rename_i hu₁ hu₂
          simp only [bMapFn] at hl₁ hl₂
          cases hbi₁ : boundImg u₁ with
          | none => rw [hbi₁] at hl₁; cases hl₁
          | some y₁ =>
              cases hbi₂ : boundImg u₂ with
              | none => rw [hbi₂] at hl₂; cases hl₂
              | some y₂ =>
                  rw [hbi₁] at hl₁
                  rw [hbi₂] at hl₂
                  have hyEq : y₁ = y₂ := hcr.env_inj y₁ y₂ s₁ s₂ v₁ v₂ hl₁ hl₂ hsame
                  subst hyEq
                  exact hboundImg_inj u₁ u₂ y₁ hbi₁ hbi₂
        · cases hl₂
      · cases hl₁
  }
  -- 2. Extract `hHead` from `ax.conclusion` and unpack `axiomRule?` data.
  obtain ⟨conclSort, conclInfo, hconclType, hconclInfo, hconclProv⟩ := haxAdm.conclusion
  have hconclSortOk : (T.sortSignature conclSort).isSome = true := by simp [hconclInfo]
  let hHead : MM0Head T := ⟨⟨conclSort, hconclSortOk⟩, ⟨conclInfo, hconclInfo, hconclProv⟩⟩
  obtain ⟨regEntries, hregEntries, hregFst, hregSpec⟩ :=
    mapM_axRegEntries_of_wf haxAdm.context assign.bMap (regularPositions ax.arguments)
      (fun j hj => (mem_regularPositions_iff ax.arguments j).mp hj)
  let F : Frame (mm0Sig T) :=
    ⟨Fin regEntries.length,
     fun k => ((regEntries.get k).2.1.map fun p => p.1.1, (regEntries.get k).2.2)⟩
  let env0 : VarEnv (mm0Sig T) Γ := fun i =>
    if i < ax.arguments.length then
      assign.bMap.lookup i
    else
      (ctxVars Γ)[i - ax.arguments.length]?
  let regMapF : RegMap T F := fun j =>
    match regEntries.findFinIdx? (fun e => e.1 == j) with
    | none => none
    | some k =>
        let allowed := (regEntries.get k).2.1
        let depIdxs := allowed.map fun (v, pos) =>
          match assign.bMap.find? (fun p => sameVar p.2.2 v.2) with
          | some (u, _) => u
          | none => ax.arguments.length + pos
        some ⟨k, depIdxs⟩
  -- 3. Verify `ReadsTerm.of_hasType_gen` hypotheses for `(ax.arguments, env0, F, regMapF)`.
  have haxSorts : ∀ b ∈ ax.arguments, (T.sortSignature b.sort).isSome = true := by
    intro b hb
    obtain ⟨i, hilt, rfl⟩ := List.mem_iff_getElem.mp hb
    obtain ⟨⟨info, hinfo⟩, _⟩ := context_wf_getElem? haxAdm.context (List.getElem?_eq_getElem hilt)
    simp [hinfo]
  have hF_bd : ∀ i s0, ax.arguments[i]? = some (.bound s0) →
      ∃ ms v, ms.val = s0 ∧ env0 i = some ⟨ms, v⟩ := by
    intro i s0 hi
    have hilt : i < ax.arguments.length := (List.getElem?_eq_some_iff.mp hi).1
    have hmem : i ∈ boundPositions ax.arguments := (mem_boundPositions_iff ax.arguments i).mpr ⟨s0, hi⟩
    obtain ⟨ms, v, hlk, hs⟩ := assign.covers i hmem
    simp only [hi, Option.map_some, Binder.sort, Option.some.injEq] at hs
    exact ⟨ms, v, hs.symm, by simp only [env0, hilt, ↓reduceIte]; exact hlk⟩
  have hF_bdSort : ∀ i ms v, env0 i = some ⟨ms, v⟩ →
      ∀ s0, ax.arguments[i]? = some (.bound s0) → ms.val = s0 := by
    intro i ms v hv s0 hi
    obtain ⟨ms', v', hms', hv'⟩ := hF_bd i s0 hi
    have h1 : (⟨ms, v⟩ : Σ s : MM0Sort T, Var Γ s) = ⟨ms', v'⟩ := Option.some.inj (hv.symm.trans hv')
    cases h1; exact hms'
  have hF_regNone : ∀ j s0 deps, ax.arguments[j]? = some (.regular s0 deps) → env0 j = none := by
    intro j s0 deps hj
    have hjlt : j < ax.arguments.length := (List.getElem?_eq_some_iff.mp hj).1
    simp only [env0, hjlt, ↓reduceIte]
    cases hlk : assign.bMap.lookup j with
    | none => exact hlk
    | some sv =>
        have hmem := assign.onlyBound j (by simp [hlk])
        obtain ⟨s', hs'⟩ := (mem_boundPositions_iff ax.arguments j).mp hmem
        rw [hj] at hs'; cases hs'
  have hF_regOk : ∀ j s0 deps, ax.arguments[j]? = some (.regular s0 deps) →
      ∃ (k : F.Names) (depIdxs : List Nat),
        regMapF j = some ⟨k, depIdxs⟩ ∧ (F.arity k).2.val = s0 ∧
        List.Forall₂ (fun s' d => ∃ v, env0 d = some ⟨s', v⟩) (F.arity k).1 depIdxs := by
    intro j s0 deps hj
    have hjMem : j ∈ regEntries.map Prod.fst := by
      rw [hregFst]; exact (mem_regularPositions_iff ax.arguments j).mpr ⟨s0, deps, hj⟩
    obtain ⟨k, hk, hgk⟩ := findFinIdx?_eq_some_of_nodup hjMem
    obtain ⟨s', deps', hj', hs', hallow⟩ := hregSpec (regEntries.get k) (List.get_mem regEntries k)
    rw [hgk] at hj'
    have hEq : Binder.regular s' deps' = Binder.regular s0 deps := Option.some.inj (hj'.symm.trans hj)
    cases hEq
    refine ⟨k, (regEntries.get k).2.1.map (fun (v, pos) =>
        match assign.bMap.find? (fun p => sameVar p.2.2 v.2) with
        | some (u, _) => u
        | none => ax.arguments.length + pos), by simp [regMapF, hk], hs', ?_⟩
    change List.Forall₂ (fun s' d => ∃ v, env0 d = some ⟨s', v⟩)
      ((regEntries.get k).2.1.map fun p => p.1.1)
      ((regEntries.get k).2.1.map fun (v, pos) =>
        match assign.bMap.find? (fun p => sameVar p.2.2 v.2) with
        | some (u, _) => u
        | none => ax.arguments.length + pos)
    have hallAllowed : ∀ p ∈ (regEntries.get k).2.1, (ctxVars Γ)[p.2]? = some p.1 := by
      intro p hp
      rw [hallow] at hp
      have hzip := (List.mem_filter.mp hp).1
      exact List.mem_zipIdx_iff_getElem?.mp hzip
    generalize (regEntries.get k).2.1 = L at hallAllowed ⊢
    induction L with
    | nil => exact .nil
    | cons p ps ihL =>
        rcases p with ⟨⟨s1, w1⟩, pos1⟩
        refine .cons ?_ (ihL (fun q hq => hallAllowed q (List.mem_cons_of_mem _ hq)))
        cases hfind : assign.bMap.find? (fun q => sameVar q.2.2 w1) with
        | none =>
            have hcv := hallAllowed (⟨s1, w1⟩, pos1) List.mem_cons_self
            refine ⟨w1, ?_⟩
            simp only [env0, hfind, Nat.not_lt.mpr (Nat.le_add_right ax.arguments.length pos1),
              ↓reduceIte, Nat.add_sub_cancel_left]
            exact hcv
        | some qu =>
            rcases qu with ⟨u, ⟨su, vu⟩⟩
            have hsame : sameVar vu w1 = true :=
              List.find?_some (p := fun q : Nat × (Σ s : MM0Sort T, Var Γ s) => sameVar q.2.2 w1) hfind
            have hmemU : (u, ⟨su, vu⟩) ∈ assign.bMap := List.mem_of_find?_eq_some hfind
            have hlkU : assign.bMap.lookup u = some ⟨su, vu⟩ := lookup_of_mem_nodup assign.nodup hmemU
            have huBound : u ∈ boundPositions ax.arguments := assign.onlyBound u (by simp [hlkU])
            obtain ⟨_, huCtx⟩ := (mem_boundPositions_iff ax.arguments u).mp huBound
            have hult : u < ax.arguments.length := (List.getElem?_eq_some_iff.mp huCtx).1
            obtain ⟨rfl, heq⟩ := sameVar_eq hsame
            cases heq
            exact ⟨vu, by simp only [env0, hfind, hult, ↓reduceIte]; exact hlkU⟩
  -- 4. Read `ax.conclusion` and `ax.hypotheses` to witness `axiomRule? = some rule`.
  obtain ⟨msC, tC, hmsC, hreadC⟩ := ReadsTerm.of_hasType_gen hwf haxSorts (pretermSize ax.conclusion)
    (Nat.le_refl _) hF_bd hF_bdSort hF_regNone hF_regOk hconclType
  have hmsCEq : msC = hHead.val := Subtype.ext hmsC
  subst hmsCEq
  have hreadJConcl : readJudgment regMapF env0 hHead ax.conclusion = some ⟨hHead, Γ, .cons tC .nil⟩ :=
    (readJudgment_eq_some_iff regMapF env0 hHead ax.conclusion _).mpr ⟨tC, hreadC, rfl⟩
  let premFn : Preterm → Option (Judgment (mm0JudgeArity T) F) := fun h => do
    let ⟨s, t⟩ ← readTerm regMapF env0 h
    match hss : T.sortSignature s.val with
    | none => none
    | some info =>
        if hp : info.provable = true then
          some (⟨⟨s, ⟨info, hss, hp⟩⟩, Γ, .cons t .nil⟩ : Judgment (mm0JudgeArity T) F)
        else none
  have hreadHyps :
      ∀ (hs : List Preterm),
        (∀ h ∈ hs, Preterm.IsStatement T.sortSignature T.termSignature ax.arguments h) →
        ∃ prems : List (Judgment (mm0JudgeArity T) F),
          hs.mapM premFn = some prems ∧
          List.Forall₂
            (fun (premJ : Judgment (mm0JudgeArity T) F) (h : Preterm) =>
              ∃ (t : Term (signature (mm0Sig T) F.arity) Γ premJ.head.val),
                premJ = ⟨premJ.head, Γ, .cons t .nil⟩ ∧ ReadsTerm regMapF env0 h premJ.head.val t)
            prems hs := by
    intro hs
    induction hs with
    | nil => intro _; exact ⟨[], rfl, .nil⟩
    | cons h hs ih =>
        intro hall
        obtain ⟨s0, info0, ht0, hinfo0, hprov0⟩ := hall h List.mem_cons_self
        obtain ⟨ms0, t0, hms0, hread0⟩ := ReadsTerm.of_hasType_gen hwf haxSorts (pretermSize h)
          (Nat.le_refl _) hF_bd hF_bdSort hF_regNone hF_regOk ht0
        have hrt0 : readTerm regMapF env0 h = some ⟨ms0, t0⟩ :=
          (readTerm_eq_some_iff regMapF env0 h ms0 t0).mpr hread0
        have hinfoMs : T.sortSignature ms0.val = some info0 := hms0.symm ▸ hinfo0
        obtain ⟨rest, hrest, hfaRest⟩ := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
        let p0 : Judgment (mm0JudgeArity T) F := ⟨⟨ms0, ⟨info0, hinfoMs, hprov0⟩⟩, Γ, .cons t0 .nil⟩
        refine ⟨p0 :: rest, ?_, .cons ⟨t0, rfl, hread0⟩ hfaRest⟩
        rw [List.mapM_cons]
        have hstep : premFn h = some p0 := by
          simp only [premFn, hrt0, Bind.bind, Option.bind]
          split
          · rename_i hn; rw [hinfoMs] at hn; cases hn
          · rename_i info' hi'
            have heq : info' = info0 := Option.some.inj (hi'.symm.trans hinfoMs)
            subst heq
            simp only [hprov0, ↓reduceDIte]
            rfl
        rw [hstep, hrest]
        rfl
  obtain ⟨premsF, hpremsMap, hpremsFA⟩ := hreadHyps ax.hypotheses haxAdm.hypotheses
  let rule : ContextualInference (mm0JudgeArity T) := ⟨F, premsF, ⟨hHead, Γ, .cons tC .nil⟩⟩
  have hruleEq : axiomRule? T ax Γ assign.bMap hHead = some rule := by
    unfold axiomRule?
    change (match (regularPositions ax.arguments).mapM (axRegEntryFn T ax Γ assign.bMap) with
      | none => none | some regEntries => _) = some rule
    rw [hregEntries]
    dsimp only
    change (match (do
        let concl ← readJudgment regMapF env0 hHead ax.conclusion
        let prems ← ax.hypotheses.mapM premFn
        pure (concl, prems)) with
      | none => none
      | some (concl, prems) => some ⟨F, prems, concl⟩) = some rule
    rw [hreadJConcl, hpremsMap]
    rfl
  have ok : (axiomRule? T ax Γ assign.bMap hHead).isSome = true := by simp [hruleEq]
  have hgetEq : (axiomRule? T ax Γ assign.bMap hHead).get ok = rule := by simp [hruleEq]
  -- 5. Build contextual assignment `σ : Assignment F.arity B.arity` via `ReadsTerm.strengthen`.
  have hsigmaEx :
      ∀ (k : F.Names),
        ∃ (t_k : Term (signature (mm0Sig T) B.arity) (F.arity k).1 (F.arity k).2)
          (a_k : Preterm),
          let j := (regEntries.get k).1
          let allowed := (regEntries.get k).2.1
          let env_k : VarEnv (mm0Sig T) (F.arity k).1 :=
            fun y => (envB y).bind (findInListVar (S := mm0Sig T) allowed)
          sub j = some a_k ∧
          ReadsTerm regMapB env_k a_k (F.arity k).2 t_k ∧
          (∀ y, Preterm.Occurs y a_k →
            (∀ sv, env_k y = some sv →
              ∃ (p : Nat) (d : Nat),
                ((allowed.map fun (v, pos) =>
                  match assign.bMap.find? (fun q => sameVar q.2.2 v.2) with
                  | some (u, _) => u
                  | none => ax.arguments.length + pos)[p]? = some d) ∧
                (ctxVars (F.arity k).1)[p]? = some sv ∧
                ((∃ u, d = u ∧ boundImg u = some y) ∨
                 (ax.arguments.length ≤ d ∧ (∀ u, boundImg u ≠ some y) ∧ env0 d = envB y))) ∧
            (env_k y = none → envB y = none ∧ (∀ u, boundImg u ≠ some y) ∧
              ∀ name' depIdxs', regMapB y = some ⟨name', depIdxs'⟩ →
                ∀ d' ∈ depIdxs', ∃ sv, env_k d' = some sv ∧
                  ∃ (p : Nat) (d : Nat),
                    ((allowed.map fun (v, pos) =>
                      match assign.bMap.find? (fun q => sameVar q.2.2 v.2) with
                      | some (u, _) => u
                      | none => ax.arguments.length + pos)[p]? = some d) ∧
                    (ctxVars (F.arity k).1)[p]? = some sv ∧
                    ((∃ u, d = u ∧ boundImg u = some d') ∨
                     (ax.arguments.length ≤ d ∧ (∀ u, boundImg u ≠ some d') ∧ env0 d = envB d')))) := by
    intro k
    let j := (regEntries.get k).1
    let allowed := (regEntries.get k).2.1
    let env_k : VarEnv (mm0Sig T) (F.arity k).1 :=
      fun y => (envB y).bind (findInListVar (S := mm0Sig T) allowed)
    obtain ⟨s, deps, hj, hs, hallow⟩ := hregSpec (regEntries.get k) (List.get_mem regEntries k)
    obtain ⟨a_k, ha_k, hfits_k⟩ := forall₂_getElem? hinst.admissible.typed j hj
    cases hfits_k with
    | regular htype_k =>
        obtain ⟨ms_k, t_full, hms_k, hread_full⟩ := ReadsTerm.of_hasType hwf htargetWf hcr htype_k
        have hmsEq : ms_k = (F.arity k).2 := Subtype.ext (hms_k.trans hs.symm)
        subst hmsEq
        -- Every bound variable `z` with `HasVar target z a_k` lies in `allowed`.
        have hhasVar_allowed : ∀ z, Preterm.HasVar target z a_k →
            ∃ sv_z pos_z, envB z = some sv_z ∧ (sv_z, pos_z) ∈ allowed := by
          intro z hz
          -- First show `target[z]? = some (.bound _)`
          have hzBound : ∃ sz, target[z]? = some (.bound sz) := by
            obtain ⟨supp, hsupp⟩ := htype_k.support_exists
            have hzMem : z ∈ supp := (hsupp.mem_iff_hasVar z).mpr hz
            clear ha_k htype_k hread_full hz
            induction hsupp with
            | @bound idx sb hctx =>
                have : z = idx := Finset.mem_singleton.mp hzMem
                subst this; exact ⟨sb, hctx⟩
            | @regular idx sr ds hctx =>
                exact ((context_wf_getElem? htargetWf hctx).2 sr ds rfl z hzMem).2
            | term => simp at hzMem
            | app _ _ ih1 ih2 =>
                rcases Finset.mem_union.mp hzMem with h1 | h2
                · exact ih1 h1
                · exact ih2 h2
          obtain ⟨sz, hzCtx⟩ := hzBound
          obtain ⟨ms_z, v_z, _, hv_z⟩ := hcr.bound_some z sz hzCtx
          obtain ⟨pos_z, _, hzip_z⟩ := mem_ctxVars_zipIdx v_z
          refine ⟨⟨ms_z, v_z⟩, pos_z, hv_z, ?_⟩
          show (⟨ms_z, v_z⟩, pos_z) ∈ allowed
          change (⟨ms_z, v_z⟩, pos_z) ∈ (regEntries.get k).2.1
          rw [hallow, allowedVarsIdx]
          apply List.mem_filter.mpr
          refine ⟨hzip_z, ?_⟩
          simp only [Bool.not_eq_true', List.any_eq_false]
          intro f hf
          obtain ⟨u, huMem, hfu⟩ := List.mem_filterMap.mp hf
          by_cases hud : u ∈ deps
          · simp [hud] at hfu
          · simp only [hud, ↓reduceIte] at hfu
            change bMap.lookup u = some f at hfu
            rw [hbMap_lookup u] at hfu
            simp only [huMem, ↓reduceIte, bMapFn] at hfu
            cases hbi : boundImg u with
            | none => rw [hbi] at hfu; cases hfu
            | some y_u =>
                rw [hbi] at hfu
                change envB y_u = some f at hfu
                by_contra hsame
                rcases f with ⟨sf, vf⟩
                have hzy : y_u = z := hcr.env_inj y_u z sf ms_z vf v_z hfu hv_z hsame
                subst hzy
                obtain ⟨_, hau, su, huCtx, _⟩ := hboundImg_rev u y_u hbi
                have hnotDep : ¬ Preterm.HasVar ax.arguments u (.var j) := by
                  rw [Preterm.hasVar_var_iff]
                  rintro (⟨_, hj', _⟩ | ⟨_, ds', hj', hmem'⟩)
                  · rw [hj] at hj'; cases hj'
                  · have hEq : Binder.regular s deps = Binder.regular _ ds' :=
                      Option.some.inj (hj.symm.trans hj')
                    cases hEq; exact hud hmem'
                exact hinst.admissible.preserves_independence huCtx hj hnotDep hau ha_k hz
        -- Strengthen `hread_full` along `listVarRen allowed` and `env_k`.
        have hrenMatch : ∀ y, Preterm.Occurs y a_k →
            envB y = VarEnv.mapRen (listVarRen (S := mm0Sig T) allowed) env_k y ∧
            (∀ name' depIdxs', envB y = none → regMapB y = some ⟨name', depIdxs'⟩ →
              ∀ d' ∈ depIdxs', envB d' = VarEnv.mapRen (listVarRen (S := mm0Sig T) allowed) env_k d') := by
          intro y hy
          have hmatchOne : ∀ z, Preterm.HasVar target z a_k →
              envB z = VarEnv.mapRen (listVarRen (S := mm0Sig T) allowed) env_k z := by
            intro z hz
            obtain ⟨sv_z, pos_z, hv_z, hall_z⟩ := hhasVar_allowed z hz
            obtain ⟨⟨s', v'⟩, hfind⟩ := findInListVar_mem (S := mm0Sig T) hall_z
            have hren := listVarRen_findInListVar (S := mm0Sig T) allowed sv_z s' v' hfind
            simp only [VarEnv.mapRen, env_k, hv_z]
            change some sv_z = Option.map _ (findInListVar (S := mm0Sig T) allowed sv_z)
            rw [hfind]
            exact congrArg some hren.symm
          refine ⟨?_, ?_⟩
          · cases hby : envB y with
            | none => simp only [VarEnv.mapRen, env_k, hby]; rfl
            | some sv =>
                rcases sv with ⟨ms_y, v_y⟩
                have hyCtx := hcr.env_some_bound y ms_y v_y hby
                have hres := hmatchOne y (Preterm.Occurs.hasVar_of_bound hy hyCtx)
                simpa [hby] using hres
          · intro name' depIdxs' _ hregB d' hd'
            obtain ⟨sr, dsr, hyCtx, _, hdepsEq⟩ := hcr.reg_some_ctx y name' depIdxs' hregB
            rw [hdepsEq] at hd'
            have hdMem : d' ∈ dsr := ((mem_boundDeps_iff target dsr d').mp hd').2
            exact hmatchOne d' (hasVar_of_occurs_regular hy hyCtx hdMem)
        obtain ⟨t_k, hread_k, _⟩ := hread_full.strengthen (listVarRen (S := mm0Sig T) allowed) env_k hrenMatch
        -- Helper showing any `env_k z = some sv` maps cleanly into `depIdxs`.
        have hindexSpec : ∀ z sv, env_k z = some sv →
            ∃ (p : Nat) (d : Nat),
              ((allowed.map fun (v, pos) =>
                match assign.bMap.find? (fun q => sameVar q.2.2 v.2) with
                | some (u, _) => u
                | none => ax.arguments.length + pos)[p]? = some d) ∧
              (ctxVars (F.arity k).1)[p]? = some sv ∧
              ((∃ u, d = u ∧ boundImg u = some z) ∨
               (ax.arguments.length ≤ d ∧ (∀ u, boundImg u ≠ some z) ∧ env0 d = envB z)) := by
          intro z sv hkz
          simp only [env_k] at hkz
          cases hbz : envB z with
          | none => rw [hbz] at hkz; cases hkz
          | some svB =>
              rw [hbz] at hkz
              change findInListVar (S := mm0Sig T) allowed svB = some sv at hkz
              obtain ⟨p, pos, hlp, hcv⟩ := findInListVar_idx (S := mm0Sig T) allowed svB sv hkz
              have hcvMem : (svB, pos) ∈ allowed := List.mem_of_getElem? hlp
              have hzipMem : (svB, pos) ∈ (ctxVars Γ).zipIdx := by
                change (svB, pos) ∈ (regEntries.get k).2.1 at hcvMem
                rw [hallow] at hcvMem
                exact (List.mem_filter.mp hcvMem).1
              have hctxPos : (ctxVars Γ)[pos]? = some svB := List.mem_zipIdx_iff_getElem?.mp hzipMem
              cases hfind : assign.bMap.find? (fun q => sameVar q.2.2 svB.2) with
              | some qu =>
                  rcases qu with ⟨u, sv_u⟩
                  refine ⟨p, u, ?_, hcv, Or.inl ⟨u, rfl, ?_⟩⟩
                  · rw [List.getElem?_map]
                    exact (congrArg (Option.map _) hlp).trans (by dsimp only [Option.map]; rw [hfind])
                  · have hsame : sameVar sv_u.2 svB.2 = true :=
                      List.find?_some (p := fun q : Nat × (Σ s : MM0Sort T, Var Γ s) => sameVar q.2.2 svB.2) hfind
                    have hmemU : (u, sv_u) ∈ assign.bMap := List.mem_of_find?_eq_some hfind
                    have hlkU : assign.bMap.lookup u = some sv_u := lookup_of_mem_nodup assign.nodup hmemU
                    change bMap.lookup u = some sv_u at hlkU
                    rw [hbMap_lookup u] at hlkU
                    split at hlkU
                    · simp only [bMapFn] at hlkU
                      cases hbi : boundImg u with
                      | none => rw [hbi] at hlkU; cases hlkU
                      | some y_u =>
                          rw [hbi] at hlkU
                          change envB y_u = some sv_u at hlkU
                          have hyEq : y_u = z := hcr.env_inj y_u z sv_u.1 svB.1 sv_u.2 svB.2 hlkU hbz hsame
                          subst hyEq; rfl
                    · cases hlkU
              | none =>
                  refine ⟨p, ax.arguments.length + pos, ?_, hcv, Or.inr ⟨Nat.le_add_right _ _, ?_, ?_⟩⟩
                  · rw [List.getElem?_map]
                    exact (congrArg (Option.map _) hlp).trans (by dsimp only [Option.map]; rw [hfind])
                  · intro u hbi
                    obtain ⟨huMem, _, _, _, _⟩ := hboundImg_rev u z hbi
                    have hlkU : assign.bMap.lookup u = some svB := by
                      change bMap.lookup u = some svB
                      simp only [hbMap_lookup, huMem, ↓reduceIte, bMapFn, hbi]
                      exact hbz
                    have hmemU : (u, svB) ∈ assign.bMap := list_lookup_mem hlkU
                    have hfalse := List.find?_eq_none.mp hfind (u, svB) hmemU
                    simp [sameVar_self] at hfalse
                  · simp only [env0, Nat.not_lt.mpr (Nat.le_add_right ax.arguments.length pos),
                      ↓reduceIte, Nat.add_sub_cancel_left]
                    exact hctxPos
        refine ⟨t_k, a_k, ha_k, hread_k, fun y hy => ⟨hindexSpec y, fun hnone => ?_⟩⟩
        have hbyNone : envB y = none := by
          cases hby : envB y with
          | none => rfl
          | some sv =>
              rcases sv with ⟨ms_y, v_y⟩
              have hyCtx := hcr.env_some_bound y ms_y v_y hby
              obtain ⟨sv_y, pos_y, hby', hall_y⟩ := hhasVar_allowed y (Preterm.Occurs.hasVar_of_bound hy hyCtx)
              obtain ⟨sv', hfind⟩ := findInListVar_mem (S := mm0Sig T) hall_y
              simp only [hby'] at hnone
              change findInListVar (S := mm0Sig T) allowed sv_y = none at hnone
              rw [hfind] at hnone; cases hnone
        have hnotImgY : ∀ u, boundImg u ≠ some y := by
          intro u hbi
          obtain ⟨_, _, _, _, hyCtx⟩ := hboundImg_rev u y hbi
          obtain ⟨_, _, _, hv⟩ := hcr.bound_some y _ hyCtx
          rw [hbyNone] at hv; cases hv
        refine ⟨hbyNone, hnotImgY, fun name' depIdxs' hregB d' hd' => ?_⟩
        obtain ⟨sr, dsr, hyCtx, _, hdepsEq⟩ := hcr.reg_some_ctx y name' depIdxs' hregB
        rw [hdepsEq] at hd'
        have hdMem : d' ∈ dsr := ((mem_boundDeps_iff target dsr d').mp hd').2
        obtain ⟨sv_d, pos_d, hbd', hall_d⟩ := hhasVar_allowed d' (hasVar_of_occurs_regular hy hyCtx hdMem)
        obtain ⟨sv', hfind⟩ := findInListVar_mem (S := mm0Sig T) hall_d
        have hkd' : env_k d' = some sv' := by
          simp only [env_k, hbd']
          exact hfind
        exact ⟨sv', hkd', hindexSpec d' sv' hkd'⟩
  choose σ aArr hsubArr hreadArr hoccArr using hsigmaEx
  -- 6. Verify `SubstEnvRel` and apply `ReadsTerm.instantiate_substitute`.
  have hrel : SubstEnvRel regMapF regMapB σ sub ax.arguments.length boundImg env0 envB := {
    bound_sub := fun u y hbi => by
      obtain ⟨huMem, ha, _, hu, _⟩ := hboundImg_rev u y hbi
      exact ⟨(List.getElem?_eq_some_iff.mp hu).1, ha⟩
    bound_inj := hboundImg_inj
    env_bound := fun i sv hilt hi => by
      simp only [env0, hilt, ↓reduceIte] at hi
      change bMap.lookup i = some sv at hi
      rw [hbMap_lookup i] at hi
      split at hi
      · simp only [bMapFn] at hi
        cases hbi : boundImg i with
        | none => rw [hbi] at hi; cases hi
        | some y =>
            rw [hbi] at hi
            exact ⟨y, rfl, hi⟩
      · cases hi
    reg_ok := fun j k depIdxs hjlt hreg => by
      simp only [regMapF] at hreg
      cases hf : regEntries.findFinIdx? (fun e => e.1 == j) with
      | none => simp [hf] at hreg
      | some k' =>
          simp only [hf, Option.some.injEq] at hreg
          cases hreg
          have hsat : (regEntries[k.val].1 == j) = true := (List.findFinIdx?_eq_some_iff.mp hf).1
          have hkj : (regEntries.get k).1 = j := by simpa using eq_of_beq hsat
          let env_k : VarEnv (mm0Sig T) (F.arity k).1 :=
            fun y => (envB y).bind (findInListVar (S := mm0Sig T) (regEntries.get k).2.1)
          exact ⟨aArr k, env_k, hkj ▸ hsubArr k, hreadArr k, hoccArr k⟩
  }
  have hboundFormal : ∀ u s0, ax.arguments[u]? = some (.bound s0) → ∃ y, boundImg u = some y := by
    intro u s0 hu
    obtain ⟨y, _, _, hbi, _, _, _, _⟩ := hboundImg_spec u s0 hu
    exact ⟨y, hbi⟩
  have hreadConclInst :
      ReadsTerm regMapB envB inst.conclusion hHead.val (instantiate σ tC) :=
    hreadC.instantiate_substitute σ sub ax.arguments boundImg hboundFormal
      ⟨conclSort, hconclType⟩ hinst.conclusion hrel
  -- Package result at `(axiomRule? ...).get ok = rule`.
  refine ⟨assign, hHead, ok, hgetEq.symm ▸ σ, ?_, ?_⟩
  · refine ⟨instantiate σ tC, hreadConclInst, ?_⟩
    have : ∀ (r : ContextualInference (mm0JudgeArity T)) (hr : r = rule),
        r.conclusion.instantiate (hr.symm ▸ σ) = rule.conclusion.instantiate σ := by
      intro r hr; subst hr; rfl
    rw [this _ hgetEq]
    rfl
  · have hcastFA : ∀ (r : ContextualInference (mm0JudgeArity T)) (hr : r = rule),
        List.Forall₂
          (fun (premJ : Judgment (mm0JudgeArity T) rule.frame) (h' : Preterm) =>
            ∃ t, ReadsTerm regMapB envB h' premJ.head.val t ∧ premJ.instantiate σ = ⟨premJ.head, Γ, .cons t .nil⟩)
          rule.premises inst.hypotheses →
        List.Forall₂
          (fun (premJ : Judgment (mm0JudgeArity T) r.frame) (h' : Preterm) =>
            ∃ t, ReadsTerm regMapB envB h' premJ.head.val t ∧
              premJ.instantiate (hr.symm ▸ σ) = ⟨premJ.head, Γ, .cons t .nil⟩)
          r.premises inst.hypotheses := by
      intro r hr h; subst hr; exact h
    apply hcastFA _ hgetEq
    have hbuildFA :
        ∀ (pF : List (Judgment (mm0JudgeArity T) F)) (hs hs' : List Preterm),
          List.Forall₂
            (fun (premJ : Judgment (mm0JudgeArity T) F) (h : Preterm) =>
              ∃ (t : Term (signature (mm0Sig T) F.arity) Γ premJ.head.val),
                premJ = ⟨premJ.head, Γ, .cons t .nil⟩ ∧ ReadsTerm regMapF env0 h premJ.head.val t)
            pF hs →
          List.Forall₂ (Preterm.Substitutes sub) hs hs' →
          (∀ h ∈ hs, Preterm.IsStatement T.sortSignature T.termSignature ax.arguments h) →
          List.Forall₂
            (fun (premJ : Judgment (mm0JudgeArity T) F) (h' : Preterm) =>
              ∃ t, ReadsTerm regMapB envB h' premJ.head.val t ∧
                premJ.instantiate σ = ⟨premJ.head, Γ, .cons t .nil⟩)
            pF hs' := by
      intro pF hs hs' h1 h2 hall
      induction h1 generalizing hs' with
      | nil => cases h2; exact .nil
      | @cons pJ h pFR hsR hp h1Rest ih =>
          cases h2 with
          | @cons _ h' _ hsR' hsubH h2Rest =>
              obtain ⟨tH, hpEq, hreadH⟩ := hp
              obtain ⟨sH, _, htypeH, _, _⟩ := hall h List.mem_cons_self
              have hreadH' := hreadH.instantiate_substitute σ sub ax.arguments boundImg hboundFormal
                ⟨sH, htypeH⟩ hsubH hrel
              refine .cons ⟨instantiate σ tH, hreadH', ?_⟩
                (ih hsR' h2Rest (fun x hx => hall x (List.mem_cons_of_mem _ hx)))
              have hinstOfEq : ∀ (j : Judgment (mm0JudgeArity T) F)
                  (t0 : Term (signature (mm0Sig T) F.arity) Γ j.head.val),
                  j = ⟨j.head, Γ, .cons t0 .nil⟩ →
                  j.instantiate σ = ⟨j.head, Γ, .cons (instantiate σ t0) .nil⟩ := by
                intro j t0 hj0; rcases j with ⟨hd0, ctx0, args0⟩; dsimp only at t0 hj0; cases hj0; rfl
              exact hinstOfEq pJ tH hpEq
    exact hbuildFA premsF ax.hypotheses inst.hypotheses hpremsFA hinst.hypotheses haxAdm.hypotheses

/-! ## General Soundness Theorems (`derives_sound`, `derives_with_dummies_sound`) -/

theorem ctxReading_append_bound {T : Theory} {ctx : Context}
    (hwf : Context.WellFormed T.sortSignature ctx)
    {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ}
    {B : Frame (mm0Sig T)} {regMap : RegMap T B}
    (hcr : CtxReading T ctx Γ env B regMap)
    {s : Nat} (ms : MM0Sort T) (hms : ms.val = s) :
    CtxReading T (ctx ++ [.bound s]) (ms :: Γ) (VarEnv.cons ctx.length ms env) B regMap where
  bound_some := fun i s0 hi => by
    by_cases hilt : i < ctx.length
    · rw [List.getElem?_append_left hilt] at hi
      obtain ⟨ms0, v0, hms0, hv0⟩ := hcr.bound_some i s0 hi
      have hne : i ≠ ctx.length := by omega
      exact ⟨ms0, .succ v0, hms0, by simp [VarEnv.cons, hne, hv0]⟩
    · have heq : i = ctx.length := by
        have hlt := (List.getElem?_eq_some_iff.mp hi).1
        rw [List.length_append, List.length_singleton] at hlt
        omega
      subst heq
      simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, Option.some.injEq] at hi
      cases hi
      exact ⟨ms, .zero, hms, by simp [VarEnv.cons]⟩
  env_some_bound := fun i ms0 v0 hv => by
    simp only [VarEnv.cons] at hv
    by_cases heq : i = ctx.length
    · subst heq
      simp only [↓reduceIte, Option.some.injEq] at hv
      cases hv
      simp [hms]
    · simp only [heq, ↓reduceIte] at hv
      cases he : env i with
      | none => simp [he] at hv
      | some sv =>
          rcases sv with ⟨ms1, v1⟩
          simp only [he, Option.map_some, Option.some.injEq] at hv
          cases hv
          have hctx := hcr.env_some_bound i ms0 v1 he
          have hilt : i < ctx.length := (List.getElem?_eq_some_iff.mp hctx).1
          simpa [List.getElem?_append_left hilt] using hctx
  reg_none := fun j s0 deps hj => by
    have hjlt : j < ctx.length := by
      have hlt := (List.getElem?_eq_some_iff.mp hj).1
      rw [List.length_append, List.length_singleton] at hlt
      by_contra hge
      have heq : j = ctx.length := by omega
      subst heq; simp at hj
    rw [List.getElem?_append_left hjlt] at hj
    have hne : j ≠ ctx.length := by omega
    simp [VarEnv.cons, hne, hcr.reg_none j s0 deps hj]
  env_inj := fun i₁ i₂ s₁ s₂ v₁ v₂ h₁ h₂ hsame => by
    simp only [VarEnv.cons] at h₁ h₂
    by_cases hi₁ : i₁ = ctx.length <;> by_cases hi₂ : i₂ = ctx.length
    · exact hi₁.trans hi₂.symm
    · subst hi₁
      simp only [↓reduceIte, Option.some.injEq] at h₁
      cases h₁
      simp only [hi₂, ↓reduceIte] at h₂
      cases he2 : env i₂ with
      | none => simp [he2] at h₂
      | some sv2 =>
          rcases sv2 with ⟨s2', v2'⟩
          simp only [he2, Option.map_some, Option.some.injEq] at h₂
          cases h₂; simp [sameVar] at hsame
    · subst hi₂
      simp only [↓reduceIte, Option.some.injEq] at h₂
      cases h₂
      simp only [hi₁, ↓reduceIte] at h₁
      cases he1 : env i₁ with
      | none => simp [he1] at h₁
      | some sv1 =>
          rcases sv1 with ⟨s1', v1'⟩
          simp only [he1, Option.map_some, Option.some.injEq] at h₁
          cases h₁; simp [sameVar] at hsame
    · simp only [hi₁, hi₂, ↓reduceIte] at h₁ h₂
      cases he1 : env i₁ with
      | none => simp [he1] at h₁
      | some sv1 =>
          cases he2 : env i₂ with
          | none => simp [he2] at h₂
          | some sv2 =>
              rcases sv1 with ⟨s1', v1'⟩
              rcases sv2 with ⟨s2', v2'⟩
              simp only [he1, Option.map_some, Option.some.injEq] at h₁
              simp only [he2, Option.map_some, Option.some.injEq] at h₂
              cases h₁; cases h₂
              exact hcr.env_inj i₁ i₂ _ _ v1' v2' he1 he2 hsame
  env_surj := fun s0 v0 => by
    cases v0 with
    | zero => exact ⟨ctx.length, by simp [VarEnv.cons]⟩
    | succ w =>
        obtain ⟨i, hi⟩ := hcr.env_surj s0 w
        have hilt : i < ctx.length := (List.getElem?_eq_some_iff.mp (hcr.env_some_bound i s0 w hi)).1
        have hne : i ≠ ctx.length := by omega
        exact ⟨i, by simp [VarEnv.cons, hne, hi]⟩
  reg_some := fun j s0 deps hj => by
    have hjlt : j < ctx.length := by
      have hlt := (List.getElem?_eq_some_iff.mp hj).1
      rw [List.length_append, List.length_singleton] at hlt
      by_contra hge
      have heq : j = ctx.length := by omega
      subst heq; simp at hj
    rw [List.getElem?_append_left hjlt] at hj
    obtain ⟨k, depIdxs, hreg, hret, hdepsEq, hfa⟩ := hcr.reg_some j s0 deps hj
    have hdepsBelow : ∀ d ∈ deps, d < ctx.length := by
      intro d hd
      have hlt := ((context_wf_getElem? hwf hj).2 s0 deps rfl d hd).1
      omega
    refine ⟨k, depIdxs, hreg, hret, hdepsEq.trans (boundDeps_append_bound hdepsBelow s).symm, ?_⟩
    apply hfa.imp
    intro s' d ⟨v, hv⟩
    have hdlt : d < ctx.length := (List.getElem?_eq_some_iff.mp (hcr.env_some_bound d s' v hv)).1
    have hdne : d ≠ ctx.length := by omega
    exact ⟨.succ v, by simp [VarEnv.cons, hdne, hv]⟩
  reg_some_ctx := fun j k depIdxs hreg => by
    obtain ⟨s0, deps, hj, hret, hdepsEq⟩ := hcr.reg_some_ctx j k depIdxs hreg
    have hjlt : j < ctx.length := (List.getElem?_eq_some_iff.mp hj).1
    have hdepsBelow : ∀ d ∈ deps, d < ctx.length := by
      intro d hd
      have hlt := ((context_wf_getElem? hwf hj).2 s0 deps rfl d hd).1
      omega
    exact ⟨s0, deps, by simpa [List.getElem?_append_left hjlt] using hj, hret,
      hdepsEq.trans (boundDeps_append_bound hdepsBelow s).symm⟩

theorem ctxReading_append_dummies {T : Theory} {ctx : Context}
    (hwf : Context.WellFormed T.sortSignature ctx)
    {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ}
    {B : Frame (mm0Sig T)} {regMap : RegMap T B}
    (hcr : CtxReading T ctx Γ env B regMap) :
    ∀ (dummies : List Nat),
      (∀ d ∈ dummies, ∃ info, T.sortSignature d = some info ∧ info.strict = false ∧ info.free = false) →
      ∃ (Δ : Ctx (mm0Sig T)) (env' : VarEnv (mm0Sig T) (Δ ++ Γ)),
        (∀ s ∈ Δ, DummyAllowed T s) ∧
        Context.WellFormed T.sortSignature (ctx ++ dummies.map Binder.bound) ∧
        CtxReading T (ctx ++ dummies.map Binder.bound) (Δ ++ Γ) env' B regMap ∧
        (∀ e s t, Preterm.VarsBelow ctx.length e → ReadsTerm regMap env e s t →
          ReadsTerm regMap env' e s
            (rename (S := signature (mm0Sig T) B.arity) (weakenBy Δ) t)) := by
  intro dummies
  induction dummies using List.reverseRecOn with
  | nil =>
      intro _
      refine ⟨[], env, (fun _ h => by cases h), by simpa using hwf, by simpa using hcr, ?_⟩
      intro e s t _ hread
      have hid : rename (S := signature (mm0Sig T) B.arity) (weakenBy (S := mm0Sig T) []) t = t :=
        rename_id (S := signature (mm0Sig T) B.arity) t
      exact hid.symm ▸ hread
  | append_singleton ds d ih =>
      intro hdum
      obtain ⟨Δ, env', hallow, hwfDs, hcrDs, hweakDs⟩ :=
        ih (fun x hx => hdum x (List.mem_append_left _ hx))
      obtain ⟨info, hinfo, hns, hnf⟩ := hdum d (List.mem_append_right _ List.mem_cons_self)
      have hdOk : (T.sortSignature d).isSome = true := by simp [hinfo]
      let ms : MM0Sort T := ⟨d, hdOk⟩
      have hmsAllow : DummyAllowed T ms := ⟨info, hinfo, hns, hnf⟩
      have hctxEq : ctx ++ (ds ++ [d]).map Binder.bound =
          (ctx ++ ds.map Binder.bound) ++ [Binder.bound d] := by
        simp [List.map_append, List.append_assoc]
      have hwfNext : Context.WellFormed T.sortSignature ((ctx ++ ds.map Binder.bound) ++ [.bound d]) :=
        context_wf_append_bound hwfDs hinfo hns
      have hcrNext := ctxReading_append_bound hwfDs hcrDs ms rfl
      refine ⟨(ms : (mm0Sig T).Srt) :: Δ,
        VarEnv.cons (S := mm0Sig T) (ctx ++ ds.map Binder.bound).length ms env', ?_,
        hctxEq ▸ hwfNext, hctxEq ▸ hcrNext, ?_⟩
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | htl
        · exact hmsAllow
        · exact hallow s htl
      · intro e s t hvb hread
        have hreadDs := hweakDs e s t hvb hread
        have hvbDs : Preterm.VarsBelow (ctx ++ ds.map Binder.bound).length e := by
          have hle : ctx.length ≤ (ctx ++ ds.map Binder.bound).length := by simp
          clear hreadDs hread hweakDs hcrNext hwfNext hctxEq hmsAllow hcrDs hwfDs hallow hdum
          induction e with
          | var i => exact Nat.lt_of_lt_of_le hvb hle
          | term _ => trivial
          | app f a ihf iha => exact ⟨ihf hvb.1, iha hvb.2⟩
        have hreadNext := hreadDs.append_bound hcrDs hvbDs ms
        have hrenEq :
            weaken (S := signature (mm0Sig T) B.arity)
              (rename (S := signature (mm0Sig T) B.arity) (weakenBy Δ) t) =
            rename (S := signature (mm0Sig T) B.arity) (weakenBy ((ms : (mm0Sig T).Srt) :: Δ)) t := by
          have hcomp := rename_comp (S := signature (mm0Sig T) B.arity)
            (weakenBy (S := mm0Sig T) Δ) (fun _ v => Var.succ (t := (ms : (mm0Sig T).Srt)) v) t
          exact hcomp
        rw [hrenEq] at hreadNext
        exact hreadNext

theorem weakenBy_sig {S : Signature} {B : Frame S} (Δ : Ctx S) {Γ : Ctx S} (s : S.Srt) (v : Var Γ s) :
    weakenBy (S := signature S B.arity) Δ s v = weakenBy (S := S) Δ s v := by
  induction Δ with
  | nil => rfl
  | cons _ _ ih => exact congrArg Var.succ ih

theorem weakenJudgment_freeze_of_eq {T : Theory} {B : Frame (mm0Sig T)}
    (Δ : Ctx (mm0Sig T)) {Γ : Ctx (mm0Sig T)} {j : Judgment (mm0JudgeArity T) B}
    {tH : Term (signature (mm0Sig T) B.arity) Γ j.head.val}
    (hjEq : j = ⟨j.head, Γ, Args.cons (bs := []) tH Args.nil⟩) :
    weakenJudgment (S := signature (mm0Sig T) B.arity) Δ (freezeJudgment j) =
      freezeJudgment ⟨j.head, Δ ++ Γ,
        Args.cons (bs := []) (rename (S := signature (mm0Sig T) B.arity) (weakenBy Δ) tH) Args.nil⟩ := by
  rcases j with ⟨hd, ctxJ, argsJ⟩
  dsimp only at tH hjEq
  cases hjEq
  simp only [weakenJudgment, freezeJudgment, freezeArgs, renameArgs, liftRen]
  have hrenEq : (fun s' (v : Var Γ s') => weakenBy (S := signature (mm0Sig T) B.arity) (Γ := Γ) Δ s' v) =
      weakenBy (S := mm0Sig T) (Γ := Γ) Δ :=
    funext fun s' => funext fun v => weakenBy_sig (Γ := Γ) Δ s' v
  have hfr : rename (S := signature (signature (mm0Sig T) B.arity)
      (emptyFrame (signature (mm0Sig T) B.arity)).arity)
      (fun s' v => weakenBy (S := signature (mm0Sig T) B.arity) Δ s' v) (freezeTerm tH) =
      freezeTerm (rename (S := signature (mm0Sig T) B.arity) (weakenBy (S := mm0Sig T) Δ) tH) := by
    rw [hrenEq]
    exact (freezeTerm_rename (B := B) (weakenBy (S := mm0Sig T) Δ) tH).symm
  exact congrArg (fun x => Judgment.mk (S := signature (mm0Sig T) B.arity)
    (arity := mm0JudgeArity T) (F := emptyFrame (signature (mm0Sig T) B.arity))
    hd (Δ ++ Γ) (Args.cons (bs := []) x Args.nil)) hfr

theorem withHypotheses_inl_rule {S : Signature} {Head : Type} {arity : Head → List (MetaArity S)}
    (G : Presentation arity) (B : Frame S) (hyps : List (Judgment arity B))
    (site : G.Site) (σ : Assignment (G.rule site).frame.arity B.arity)
    (hprem : ∀ p ∈ (G.rule site).premises,
      (withHypotheses G B hyps).Holds (B := emptyFrame (signature S B.arity))
        (freezeJudgment (p.instantiate σ))) :
    (withHypotheses G B hyps).Holds (B := emptyFrame (signature S B.arity))
      (freezeJudgment ((G.rule site).conclusion.instantiate σ)) := by
  have hconcl :
      freezeJudgment ((G.rule site).conclusion.instantiate σ) =
        ((withHypotheses G B hyps).rule (.inl site)).conclusion.instantiate
          (fun k => freezeTerm (σ k)) :=
    (instantiate_liftRuleJudgment (B := B) σ (G.rule site).conclusion).symm
  rw [hconcl]
  refine Presentation.Holds.rule (G := withHypotheses G B hyps) (.inl site)
    (fun k => freezeTerm (σ k)) fun prem hprem' => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hprem'
  have hpeq := instantiate_liftRuleJudgment (B := B) σ p
  exact hpeq.symm ▸ hprem p hp

/-- Core induction: a literal MM0 derivation at `ctx' = ctx ++ dummies.map .bound` is
derived in `withHypotheses (mm0Presentation T) B hypsJ` at weakened context `Δ ++ Γ`. -/
theorem derives_sound_at_dummies {T : Theory} (hwf : tableWF T = true)
    {Γ : Ctx (mm0Sig T)}
    {B : Frame (mm0Sig T)} {regMap : RegMap T B}
    {Δ : Ctx (mm0Sig T)} {ctx' : Context} {env' : VarEnv (mm0Sig T) (Δ ++ Γ)}
    (hctx'Wf : Context.WellFormed T.sortSignature ctx')
    (hcr' : CtxReading T ctx' (Δ ++ Γ) env' B regMap)
    {hyps : List Preterm} {hypsJ : List (Judgment (mm0JudgeArity T) B)}
    (hhypsFA : List.Forall₂
      (fun (h : Preterm) (j : Judgment (mm0JudgeArity T) B) =>
        ∃ t, j = ⟨j.head, Γ, .cons t .nil⟩ ∧
          ReadsTerm regMap env' h j.head.val
            (rename (S := signature (mm0Sig T) B.arity) (weakenBy Δ) t))
      hyps hypsJ)
    {concl : Preterm}
    (hder : Kernel.Derives T.termSignature T.definitionSignature T.theoremSignature ctx' hyps concl) :
    ∀ (hd : MM0Head T) (t : Term (signature (mm0Sig T) B.arity) (Δ ++ Γ) hd.val),
      ReadsTerm regMap env' concl hd.val t →
      (withHypotheses (mm0Presentation T) B hypsJ).Holds (B := emptyFrame (signature (mm0Sig T) B.arity))
        (freezeJudgment ⟨hd, Δ ++ Γ, .cons t .nil⟩) := by
  induction hder using Kernel.Derives.rec
      (motive_2 := fun es _ =>
        ∀ e ∈ es, ∀ (hd : MM0Head T) (t : Term (signature (mm0Sig T) B.arity) (Δ ++ Γ) hd.val),
          ReadsTerm regMap env' e hd.val t →
          (withHypotheses (mm0Presentation T) B hypsJ).Holds (B := emptyFrame (signature (mm0Sig T) B.arity))
            (freezeJudgment ⟨hd, Δ ++ Γ, .cons t .nil⟩)) with
  | @hypothesis e hmem =>
      intro hd t hread
      obtain ⟨idx, hilt, hget⟩ := List.mem_iff_getElem.mp hmem
      have hlen : hyps.length = hypsJ.length := hhypsFA.length_eq
      have hpair := (List.forall₂_iff_get.mp hhypsFA).2 idx hilt (hlen ▸ hilt)
      simp only [List.get_eq_getElem, hget] at hpair
      obtain ⟨tH, hjEq, hreadH⟩ := hpair
      obtain ⟨hsEq, htHeq⟩ := hreadH.deterministic hread
      have hhdEq : (hypsJ[idx]'(hlen ▸ hilt)).head = hd := Subtype.ext hsEq
      let finIdx : Fin hypsJ.length := ⟨idx, hlen ▸ hilt⟩
      have hhyp := withHypotheses_hyp (mm0Presentation T) B hypsJ finIdx Δ
      have hJeq : weakenJudgment (S := signature (mm0Sig T) B.arity) Δ (freezeJudgment (hypsJ.get finIdx)) =
          freezeJudgment ⟨hd, Δ ++ Γ, Args.cons (bs := []) t Args.nil⟩ := by
        have hgetFin : hypsJ.get finIdx = hypsJ[idx]'(hlen ▸ hilt) := rfl
        rw [hgetFin]
        have hw := weakenJudgment_freeze_of_eq Δ hjEq
        cases hhdEq
        have htEq : rename (S := signature (mm0Sig T) B.arity) (weakenBy Δ) tH = t := eq_of_heq htHeq
        rw [hw, htEq]
      rw [← hJeq]
      exact hhyp
  | @theoremApp idx ax args inst hfound hinst _ ih =>
      intro hd t hread
      obtain ⟨assign, hHead, ok, σ, ⟨tC, hreadC, hconclEq⟩, hpremsFA⟩ :=
        axiomRule?_of_admissible hwf hfound hctx'Wf hcr' hinst
      obtain ⟨hsEq, htHeq⟩ := hreadC.deterministic hread
      have hhdEq : hHead = hd := Subtype.ext hsEq
      cases hhdEq
      have htEq : tC = t := eq_of_heq htHeq
      subst htEq
      let site : MM0Site T := .axiomSite idx ax hfound (Δ ++ Γ) assign hd ok
      rw [← hconclEq]
      refine withHypotheses_inl_rule (mm0Presentation T) B hypsJ site σ fun p hp => ?_
      obtain ⟨k, hlt, hgetP⟩ := List.mem_iff_getElem.mp hp
      have hlen : ((mm0Presentation T).rule site).premises.length = inst.hypotheses.length :=
        hpremsFA.length_eq
      have hpair := (List.forall₂_iff_get.mp hpremsFA).2 k hlt (hlen ▸ hlt)
      simp only [List.get_eq_getElem] at hpair
      obtain ⟨tP, hreadP, hpInst⟩ := hpair
      subst hgetP
      exact (congrArg freezeJudgment hpInst).symm ▸
        ih (inst.hypotheses[k]'(hlen ▸ hlt)) (List.getElem_mem _) _ tP hreadP
  | @conversion left right sort hconv _ ih =>
      intro hd t hread
      have hlr : left = right := hconv.eq_of_no_definitions (tableWF_defFree hwf)
      subst hlr
      exact ih hd t hread
  | nil =>
      rename_i hm _ _ _
      cases hm
  | cons _ _ ihHead ihTail =>
      rename_i e hm hd t hread
      rcases List.mem_cons.mp hm with rfl | htl
      · exact ihHead hd t hread
      · exact ihTail e htl hd t hread

/-- Peel off dummy variables `Δ` one by one using `MM0Site.dummySite`. -/
theorem holds_elim_dummies {T : Theory} {B : Frame (mm0Sig T)}
    {hypsJ : List (Judgment (mm0JudgeArity T) B)} :
    ∀ {Δ : Ctx (mm0Sig T)} {Γ : Ctx (mm0Sig T)}
      (_hallow : ∀ s ∈ Δ, DummyAllowed T s)
      (hd : MM0Head T) (t : Term (signature (mm0Sig T) B.arity) Γ hd.val),
      (withHypotheses (mm0Presentation T) B hypsJ).Holds (B := emptyFrame (signature (mm0Sig T) B.arity))
        (freezeJudgment ⟨hd, Δ ++ Γ, Args.cons (bs := []) (rename (S := signature (mm0Sig T) B.arity) (weakenBy Δ) t) Args.nil⟩) →
      (withHypotheses (mm0Presentation T) B hypsJ).Holds (B := emptyFrame (signature (mm0Sig T) B.arity))
        (freezeJudgment ⟨hd, Γ, Args.cons (bs := []) t Args.nil⟩)
  | [], _, _, _, t, h => by
      have hid : rename (S := signature (mm0Sig T) B.arity) (weakenBy (S := mm0Sig T) []) t = t :=
        rename_id (S := signature (mm0Sig T) B.arity) t
      exact hid ▸ h
  | s :: Δ, Γ, hallow, hd, t, h => by
      have hsAllow : DummyAllowed T s := hallow s List.mem_cons_self
      have hrestAllow : ∀ s' ∈ Δ, DummyAllowed T s' := fun s' hs' => hallow s' (List.mem_cons_of_mem _ hs')
      apply holds_elim_dummies hrestAllow hd t
      let tΔ : Term (signature (mm0Sig T) B.arity) (Δ ++ Γ) hd.val :=
        rename (S := signature (mm0Sig T) B.arity) (weakenBy Δ) t
      let site : MM0Site T := .dummySite (Δ ++ Γ) s hsAllow hd
      let σ : Assignment ((mm0Presentation T).rule site).frame.arity B.arity := fun () => tΔ
      have h1 : ((mm0Presentation T).rule site).conclusion.instantiate σ =
          ⟨hd, Δ ++ Γ, Args.cons (bs := []) tΔ Args.nil⟩ := by
        simp only [mm0Presentation, site, dummyRule, Judgment.instantiate, instantiateArgs,
          instantiate_generator, σ]
      rw [← h1]
      refine withHypotheses_inl_rule (mm0Presentation T) B hypsJ site σ fun p hp => ?_
      change p ∈ (dummyRule T (Δ ++ Γ) s hd).premises at hp
      have hpEq := List.mem_singleton.mp hp
      subst hpEq
      let g : Term (signature (mm0Sig T) (dummyRule T (Δ ++ Γ) s hd).frame.arity) (Δ ++ Γ) hd.val :=
        generator (S := mm0Sig T) (fun (_ : Unit) => ((Δ ++ Γ : Ctx (mm0Sig T)), (hd.val : (mm0Sig T).Srt))) ()
      let wg := weaken (S := signature (mm0Sig T) (dummyRule T (Δ ++ Γ) s hd).frame.arity) (t := s) g
      have hwk : instantiate (S := mm0Sig T) (source := (dummyRule T (Δ ++ Γ) s hd).frame.arity)
          (target := B.arity) σ wg =
          rename (S := signature (mm0Sig T) B.arity) (weakenBy (s :: Δ)) t := by
        have h1' : instantiate (S := mm0Sig T) (source := (dummyRule T (Δ ++ Γ) s hd).frame.arity)
            (target := B.arity) σ wg =
            rename (S := signature (mm0Sig T) B.arity) (fun _ v => Var.succ (t := s) v)
              (instantiate (S := mm0Sig T) (source := (dummyRule T (Δ ++ Γ) s hd).frame.arity)
                (target := B.arity) σ g) :=
          instantiate_rename σ (fun _ v => Var.succ (t := s) v) g
        have h2' : instantiate (S := mm0Sig T) (source := (dummyRule T (Δ ++ Γ) s hd).frame.arity)
            (target := B.arity) σ g = tΔ :=
          instantiate_generator (S := mm0Sig T) (source := (dummyRule T (Δ ++ Γ) s hd).frame.arity)
            (target := B.arity) σ ()
        have h3' : rename (S := signature (mm0Sig T) B.arity) (fun _ v => Var.succ (t := s) v) tΔ =
            rename (S := signature (mm0Sig T) B.arity) (weakenBy (s :: Δ)) t :=
          rename_comp (S := signature (mm0Sig T) B.arity)
            (weakenBy (S := mm0Sig T) Δ) (fun _ v => Var.succ (t := s) v) t
        exact h1'.trans ((congrArg (rename (S := signature (mm0Sig T) B.arity)
          (fun _ v => Var.succ (t := s) v)) h2').trans h3')
      have hpInst :
          (Judgment.mk (arity := mm0JudgeArity T) (F := (dummyRule T (Δ ++ Γ) s hd).frame)
            hd (s :: (Δ ++ Γ)) (Args.cons (bs := []) wg Args.nil)).instantiate σ =
          ⟨hd, (s :: Δ) ++ Γ,
            Args.cons (bs := []) (rename (S := signature (mm0Sig T) B.arity) (weakenBy (s :: Δ)) t) Args.nil⟩ :=
        congrArg (fun x => Judgment.mk (arity := mm0JudgeArity T) (F := B)
          hd ((s :: Δ) ++ Γ) (Args.cons (bs := []) x Args.nil)) hwk
      exact (congrArg freezeJudgment hpInst).symm ▸ h

/-- **Theorem (i) — General Soundness with Dummy Variables**:
for any well-formed definition-free MM0 table `T` (`tableWF T = true`), any well-formed
target context `ctx` with GSLT reading `(Γ, env, B, regMap)`, any non-strict, non-free
dummy sorts `dummies`, any local hypotheses `hyps` reading as `hypsJ`, and any conclusion
`concl` reading as `⟨hd, Γ, .cons t .nil⟩`:
literal `Kernel.Derives` in `ctx ++ dummies.map .bound` implies `Presentation.Holds` in
`withHypotheses (mm0Presentation T) B hypsJ`. -/
theorem derives_with_dummies_sound {T : Theory} (hwf : tableWF T = true)
    {ctx : Context} (hctxWf : Context.WellFormed T.sortSignature ctx)
    {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ}
    {B : Frame (mm0Sig T)} {regMap : RegMap T B}
    (hcr : CtxReading T ctx Γ env B regMap)
    {dummies : List Nat}
    (hdum : ∀ d ∈ dummies, ∃ info, T.sortSignature d = some info ∧ info.strict = false ∧ info.free = false)
    {hyps : List Preterm} {hypsJ : List (Judgment (mm0JudgeArity T) B)}
    (hhypsBelow : ∀ h ∈ hyps, Preterm.VarsBelow ctx.length h)
    (hhypsFA : List.Forall₂
      (fun (h : Preterm) (j : Judgment (mm0JudgeArity T) B) =>
        ∃ t, j = ⟨j.head, Γ, .cons t .nil⟩ ∧ ReadsTerm regMap env h j.head.val t)
      hyps hypsJ)
    {concl : Preterm} (hconclBelow : Preterm.VarsBelow ctx.length concl)
    {hd : MM0Head T} {t : Term (signature (mm0Sig T) B.arity) Γ hd.val}
    (hreadConcl : ReadsTerm regMap env concl hd.val t)
    (hder : Kernel.Derives T.termSignature T.definitionSignature T.theoremSignature
      (ctx ++ dummies.map Binder.bound) hyps concl) :
    (withHypotheses (mm0Presentation T) B hypsJ).Holds (B := emptyFrame (signature (mm0Sig T) B.arity))
      (freezeJudgment ⟨hd, Γ, .cons t .nil⟩) := by
  obtain ⟨Δ, env', hallow, hwf', hcr', hweak⟩ := ctxReading_append_dummies hctxWf hcr dummies hdum
  have hhypsFA' : List.Forall₂
      (fun (h : Preterm) (j : Judgment (mm0JudgeArity T) B) =>
        ∃ tH, j = ⟨j.head, Γ, .cons tH .nil⟩ ∧
          ReadsTerm regMap env' h j.head.val
            (rename (S := signature (mm0Sig T) B.arity) (weakenBy Δ) tH))
      hyps hypsJ := by
    refine List.forall₂_iff_get.mpr ⟨hhypsFA.length_eq, fun i h1 h2 => ?_⟩
    have hpair := (List.forall₂_iff_get.mp hhypsFA).2 i h1 h2
    obtain ⟨tH, hjEq, hreadH⟩ := hpair
    exact ⟨tH, hjEq, hweak _ _ tH (hhypsBelow _ (List.getElem_mem h1)) hreadH⟩
  have hreadConcl' := hweak concl hd.val t hconclBelow hreadConcl
  have hholdsΔ := derives_sound_at_dummies hwf hwf' hcr' hhypsFA' hder hd _ hreadConcl'
  exact holds_elim_dummies hallow hd t hholdsΔ

/-- **General Soundness (no dummies)**: direct specialization of `derives_with_dummies_sound`
to `dummies = []`. -/
theorem derives_sound {T : Theory} (hwf : tableWF T = true)
    {ctx : Context} (hctxWf : Context.WellFormed T.sortSignature ctx)
    {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ}
    {B : Frame (mm0Sig T)} {regMap : RegMap T B}
    (hcr : CtxReading T ctx Γ env B regMap)
    {hyps : List Preterm} {hypsJ : List (Judgment (mm0JudgeArity T) B)}
    (hhypsBelow : ∀ h ∈ hyps, Preterm.VarsBelow ctx.length h)
    (hhypsFA : List.Forall₂
      (fun (h : Preterm) (j : Judgment (mm0JudgeArity T) B) =>
        ∃ t, j = ⟨j.head, Γ, .cons t .nil⟩ ∧ ReadsTerm regMap env h j.head.val t)
      hyps hypsJ)
    {concl : Preterm} (hconclBelow : Preterm.VarsBelow ctx.length concl)
    {hd : MM0Head T} {t : Term (signature (mm0Sig T) B.arity) Γ hd.val}
    (hreadConcl : ReadsTerm regMap env concl hd.val t)
    (hder : Kernel.Derives T.termSignature T.definitionSignature T.theoremSignature ctx hyps concl) :
    (withHypotheses (mm0Presentation T) B hypsJ).Holds (B := emptyFrame (signature (mm0Sig T) B.arity))
      (freezeJudgment ⟨hd, Γ, .cons t .nil⟩) :=
  derives_with_dummies_sound hwf hctxWf hcr (dummies := []) (fun _ h => by cases h)
    hhypsBelow hhypsFA hconclBelow hreadConcl (by simpa using hder)

/-- **General Soundness (hypothesis-free)**: lands directly in `(mm0Presentation T).Holds`
over ambient frame `B` via `withHypotheses_nil_iff`. -/
theorem derives_nil_sound {T : Theory} (hwf : tableWF T = true)
    {ctx : Context} (hctxWf : Context.WellFormed T.sortSignature ctx)
    {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ}
    {B : Frame (mm0Sig T)} {regMap : RegMap T B}
    (hcr : CtxReading T ctx Γ env B regMap)
    {dummies : List Nat}
    (hdum : ∀ d ∈ dummies, ∃ info, T.sortSignature d = some info ∧ info.strict = false ∧ info.free = false)
    {concl : Preterm} (hconclBelow : Preterm.VarsBelow ctx.length concl)
    {hd : MM0Head T} {t : Term (signature (mm0Sig T) B.arity) Γ hd.val}
    (hreadConcl : ReadsTerm regMap env concl hd.val t)
    (hder : Kernel.Derives T.termSignature T.definitionSignature T.theoremSignature
      (ctx ++ dummies.map Binder.bound) [] concl) :
    (mm0Presentation T).Holds (B := B) ⟨hd, Γ, .cons t .nil⟩ :=
  (withHypotheses_nil_iff (mm0Presentation T) B ⟨hd, Γ, .cons t .nil⟩).mp
    (derives_with_dummies_sound hwf hctxWf hcr hdum (fun _ h => by cases h) .nil
      hconclBelow hreadConcl hder)

end Mettapedia.Languages.MM0.GSLTPresentation
