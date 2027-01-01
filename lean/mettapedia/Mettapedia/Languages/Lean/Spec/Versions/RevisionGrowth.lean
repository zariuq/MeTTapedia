module

public import Mettapedia.Languages.Lean.Spec.Versions.ProjectionExclusion

/-!
# Conversion under fresh extensions

A step preserves the current observations and permissions, including
the source of every allowed computation. Thus positive typed results
may be reused under the same local context and universe parameters.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision

open Lean4Lean
open _root_.Lean (Name DefinitionSafety)
open Theory

variable {t u w : Theory} {Γ : List LocalDecl} {U : Nat} {s : DefinitionSafety}
    {x y T : Expr} {n : Name} {df : Equation}

/-- A fresh extension keeps all of the earlier permissions. -/
structure Grows (t u : Theory) : Prop where
  revision : t.revision = u.revision
  projection : t.earlierGuard = u.earlierGuard
  names : t.env.LE u.env
  features : ∀ ⦃n f⦄, t.index n = some f → u.index n = some f
  equations : ∀ ⦃o df⦄, t.registered o df → u.registered o df

namespace Grows

theorem refl (t : Theory) : Grows t t :=
  ⟨rfl,rfl,Env.LE.refl _,fun _ _ h => h,fun _ _ h => h⟩

theorem trans (a : Grows t u) (b : Grows u w) : Grows t w :=
  ⟨a.revision.trans b.revision,a.projection.trans b.projection,a.names.trans b.names,
   fun _ _ h => b.features (a.features h),fun _ _ h => b.equations (a.equations h)⟩

theorem visible (more : Grows t u) : t.visible.LE u.visible := by
  rw [Theory.visible,Theory.visible,more.revision]
  cases u.revision with
  | v436 => exact more.names
  | v438 => exact more.names.hideProofs

theorem guard (more : Grows t u) : t.guard = u.guard := by
  simp only [Theory.guard,more.revision,more.projection]

theorem field (more : Grows t u) {a b : VLevel} (h : t.fieldGuard a b) : u.fieldGuard a b := by
  unfold fieldGuard at h ⊢
  rwa [more.revision,more.projection] at h

theorem keep (more : Grows t u) {f : Features → Bool} (h : t.allow f n) : u.allow f n := by
  simp only [allow,Bool.or_eq_true,beq_iff_eq,Option.any_eq_true] at h ⊢
  rcases h with old | ⟨a,prior,yes⟩
  · exact .inl (more.revision.symm.trans old)
  · exact .inr ⟨a,more.features prior,yes⟩

theorem enabled (more : Grows t u) {o : Origin} (h : t.enabled df o) : u.enabled df o := by
  unfold Theory.enabled at h ⊢
  rw [more.revision] at h
  cases o with
  | legacy => exact h
  | quotient => exact ⟨h.1,h.2.1.mono more.names,h.2.2⟩
  | recursor => exact ⟨h.1,more.keep h.2⟩

theorem laws (more : Grows t u) (h : t.equations df) : u.equations df :=
  let ⟨o,seen,permitted⟩ := h
  ⟨o,more.equations seen,more.enabled permitted⟩

theorem allowed (more : Grows t u) {e : Expr} (yes : t.permitted e) : u.permitted e := by
  induction e with
  | app _ _ f a | forallE _ _ f a =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp yes
    exact Bool.and_eq_true_iff.mpr ⟨f l,a r⟩
  | lam _ _ _ b => exact b yes
  | letE _ _ _ _ v b =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp yes
    exact Bool.and_eq_true_iff.mpr ⟨v l,b r⟩
  | proj _ _ _ ih =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp yes
    exact Bool.and_eq_true_iff.mpr ⟨more.keep l,ih r⟩
  | _ => rfl

end Grows

/-- A view may hide definitions or show fewer names. It must retain
the permissions and enabled equations of every observation it permits.
The relation only moves positive judgments. Exposing a new body can
change a normal form or turn a failed comparison into a success. -/
structure Provides (t u : Theory) : Prop where
  revision : t.revision = u.revision
  guard : t.guard = u.guard
  visible : t.visible.View u.visible
  project : ∀ ⦃n⦄, t.allow Features.projections n → u.allow Features.projections n
  eta : ∀ ⦃n⦄, t.allow Features.eta n → u.allow Features.eta n
  laws : ∀ ⦃df⦄, t.equations df → u.equations df

theorem Grows.provides (more : Grows t u) : Provides t u :=
  ⟨more.revision, more.guard, Env.View.of_le more.visible, fun _ => more.keep,
    fun _ => more.keep, fun _ => more.laws⟩

theorem Provides.field (more : Provides t u) {a b : VLevel}
    (h : t.fieldGuard a b) : u.fieldGuard a b := by
  have guard := more.guard
  unfold Theory.guard at guard
  unfold Theory.fieldGuard at h ⊢
  rw [more.revision] at guard h
  generalize u.revision = r at guard h ⊢
  cases r with
  | v438 => exact h
  | v436 =>
    change t.earlierGuard = u.earlierGuard at guard
    rwa [guard] at h

theorem Derives.ofView (more : Provides t u)
    (proof : Derives t U s Γ x y T) : Derives u U s Γ x y T := by
  induction proof with
  | bvar h => exact .bvar h
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF h1 h2 h3 => exact .sortDF h1 h2 h3
  | constDF h1 h2 h3 h4 h5 h6 h7 =>
    obtain ⟨ci, read, shown⟩ := more.visible h1
    cases shown with
    | all => exact .constDF read h2 h3 h4 h5 h6 h7
    | statement _ _ allowed => exact .constDF (ci := ci) read (allowed _ h2) h3 h4 h5 h6 h7
  | appDF _ _ ihf iha => exact .appDF ihf iha
  | lamDF _ _ ihA ihb => exact .lamDF ihA ihb
  | forallEDF _ _ ihA ihB => exact .forallEDF ihA ihB
  | defeqDF _ _ ihAB ihe => exact .defeqDF ihAB ihe
  | beta _ _ ihe iha => exact .beta ihe iha
  | eta _ ihe => exact .eta ihe
  | proofIrrel _ _ _ ihp ih1 ih2 => exact .proofIrrel ihp ih1 ih2
  | delta h1 h2 h3 h4 h5 h6 h7 =>
    exact .delta (Env.View.lookup_full more.visible h1 (by rintro _ _ _ _ rfl; cases h3)) h2 h3 h4 h5 h6 h7
  | extra h1 h2 h3 h4 h5 h6 h7 => exact .extra (more.laws h1) h2 h3 h4 h5 h6 h7
  | bvarZeta h2 => exact .bvarZeta h2
  | letDF _ _ _ ihA ihv ihb => exact .letDF ihA ihv ihb
  | zeta _ _ ihv ihb => exact .zeta ihv ihb
  | natLitDF hn _ ih => exact .natLitDF (Env.View.lookup_full more.visible hn (by intro _ _ _ _; nofun)) ih
  | strLitDF rev hs _ ih =>
    obtain ⟨ci, read, allowed⟩ := hs
    obtain ⟨full, seen, shown⟩ := more.visible read
    apply Derives.strLitDF (more.revision.symm.trans rev) _ ih
    refine ⟨full, seen, ?_⟩
    cases shown with
    | all => exact allowed
    | statement _ _ use => exact use _ allowed
  | projDF grant hl hlc hΓT _ hΔC hi hparams hindices hls1 hls2 hlsScope hctorScope _ _
      hrTys hstepDoms hstepBodies hr0 hsteps hrnext _ hfinal _ hallowed
      ihT ihsort ihs ihdep ihfield =>
    have family := Env.View.lookup_full more.visible hl (by intro _ _ _ _; nofun)
    have ctor := Env.View.lookup_full more.visible hlc (by intro _ _ _ _; nofun)
    exact .projDF (more.project grant) family ctor hΓT ihT hΔC
      hi hparams hindices hls1 hls2 hlsScope hctorScope ihsort ihs hrTys hstepDoms hstepBodies hr0
      hsteps hrnext (by rw [← more.guard]; exact ihdep) hfinal ihfield (more.field hallowed)
  | projBeta grant hl hlc hΔC hls hi hargs hval haTys haDoms haBodies ha0 hasteps hanext
      _ _ _ ihargs ih1 ih2 =>
    have family := Env.View.lookup_full more.visible hl (by intro _ _ _ _; nofun)
    have ctor := Env.View.lookup_full more.visible hlc (by intro _ _ _ _; nofun)
    exact .projBeta (more.project grant) family ctor hΔC hls hi
      hargs hval haTys haDoms haBodies ha0 hasteps hanext ihargs ih1 ih2
  | structEta grant hl hlc hΔC hls hparams _ _ ihe ihs =>
    have family := Env.View.lookup_full more.visible hl (by intro _ _ _ _; nofun)
    have ctor := Env.View.lookup_full more.visible hlc (by intro _ _ _ _; nofun)
    exact .structEta (more.eta grant) family ctor hΔC hls
      hparams ihe ihs
  | unique rev _ _ _ lhs rhs generic =>
    exact .unique (more.revision.symm.trans rev) lhs rhs generic

theorem Derives.weakenTheory (more : Grows t u)
    (proof : Derives t U s Γ x y T) : Derives u U s Γ x y T :=
  proof.ofView more.provides

end Mettapedia.Languages.Lean.Spec.Revision
