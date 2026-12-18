module

public import Mettapedia.Languages.Lean.Spec.TypedDefEq

/-!
# Invariants of Lean's typed definitional equality

Properties every derivation of `Spec.TypedDefEq` has, each proved by one induction over all of
its constructors.

* **Monotonicity in the environment** (`TypedDefEq.envMono`): a derivation stays a derivation in
  a larger environment with more equations.
* **Projections** (`noProj_of_typedDefEq`): if no single-constructor inductive type of the
  environment can be projected from (its constructor has a different number of universe
  parameters), no derivable judgment mentions a projection. Equations read through lean4lean are
  projection-free (`envSim_eqs_noProj`), so the kernel's structure eta, stated with projections,
  is no equation: it is the constructor `structEta`.
* **Safety is checked where constants are typed** (`termConsts_of_typedDefEq`): if the
  constants allowed at the declaration's safety, their unfoldings and the sides of the allowed
  equations keep to a set of names at term positions (outside the domains of `λ`s and the types
  of `let`s), so do both sides of every derivable judgment, over a context whose `let` values do.
  Types are not tracked: a type position may mention any constant. Decided for the names other
  than one (`typePosOnly_of_typedDefEq`): in a safe declaration an unsafe structure is never
  typed nor projected, while in an unsafe declaration it is (`SafetyControl`). Safety is not
  re-checked in unfoldings nor at projections, as in Lean's kernel: an unsafe structure reached
  through a safe definition is projected (`UnsafeViaDef.projected`).
* **Formation is not checked under binders of unfoldings** (`zOk_of_typedDefEq`): an undeclared
  constant that occurs in the environment, its equations and the context only as a binder domain
  occurs only there in every derivable judgment; in particular it is never a type.
* **Structure eta and projections, controls** (`EtaControl`): a pair `x` is its constructor
  applied to its two projections (`EtaControl.eta_pair`), and a projection of a constructor
  application is its field (`EtaControl.projBeta_pair`); the record premise of `structEta` holds
  for the pair and fails for a type with two constructors, an indexed family and a recursive type
  (`EtaControl.structEta_records`).
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

open Lean4Lean Expr

/-! ## 1. Monotonicity in the environment -/

/-- **`TypedDefEq` is monotone in the environment and in the equations.** -/
theorem TypedDefEq.envMono {ext : Bool} {pg : ProjGuardPolicy} {E E' : Env}
    {eqs eqs' : Equation → Prop} {U : Nat} {safety : DefinitionSafety}
    (hlk : ∀ {c ci}, E.lookup c = some ci → E'.lookup c = some ci)
    (heqs : ∀ df, eqs df → eqs' df)
    {Γ : List LocalDecl} {e₁ e₂ A : Expr}
    (H : TypedDefEq ext pg E eqs U safety Γ e₁ e₂ A) :
    TypedDefEq ext pg E' eqs' U safety Γ e₁ e₂ A := by
  induction H with
  | bvar h => exact .bvar h
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF h1 h2 h3 => exact .sortDF h1 h2 h3
  | constDF h1 h2 h3 h4 h5 h6 h7 => exact .constDF (hlk h1) h2 h3 h4 h5 h6 h7
  | appDF _ _ ihf iha => exact .appDF ihf iha
  | lamDF _ _ ihA ihb => exact .lamDF ihA ihb
  | forallEDF _ _ ihA ihB => exact .forallEDF ihA ihB
  | defeqDF _ _ ihAB ihe => exact .defeqDF ihAB ihe
  | beta _ _ ihe iha => exact .beta ihe iha
  | eta _ ihe => exact .eta ihe
  | proofIrrel _ _ _ ihp ih1 ih2 => exact .proofIrrel ihp ih1 ih2
  | delta h1 h2 h3 h4 h5 h6 h7 => exact .delta (hlk h1) h2 h3 h4 h5 h6 h7
  | extra h1 h2 h3 h4 h5 h6 h7 => exact .extra (heqs _ h1) h2 h3 h4 h5 h6 h7
  | bvarZeta h1 h2 => exact .bvarZeta h1 h2
  | letDF h _ _ _ ihA ihv ihb => exact .letDF h ihA ihv ihb
  | zeta h _ _ ihv ihb => exact .zeta h ihv ihb
  | natLitDF h hn _ ih => exact .natLitDF h (hlk hn) ih
  | strLitDF h hs _ ih =>
      obtain ⟨ci, h1, h2⟩ := hs
      exact .strLitDF h ⟨ci, hlk h1, h2⟩ ih
  | projDF hext hl hlc hΓT hΔC hi hparams hindices hls1 hls2 hlsScope hctorScope _ _
      hrTys hstepDoms hstepBodies hr0 hsteps hrnext _ hfinal _ hallowed
      ihsort ihs ihdep ihfield =>
      exact .projDF hext (hlk hl) (hlk hlc) hΓT hΔC hi hparams hindices hls1 hls2 hlsScope
        hctorScope ihsort ihs hrTys hstepDoms hstepBodies hr0 hsteps
        hrnext ihdep hfinal ihfield hallowed
  | projBeta hext hl hlc hΓT hΔC hls hi hargs hval haTys haDoms haBodies ha0 hasteps hanext
      _ _ _ ihargs ih1 ih2 =>
      exact .projBeta hext (hlk hl) (hlk hlc) hΓT hΔC hls hi hargs hval haTys haDoms haBodies ha0
        hasteps hanext ihargs ih1 ih2
  | structEta hext hl hlc hΓT hΔC hls hparams _ _ ihe ihs =>
      exact .structEta hext (hlk hl) (hlk hlc) hΓT hΔC hls hparams ihe ihs

/-- Monotonicity along `Env.LE`. -/
theorem TypedDefEq.mono {ext : Bool} {pg : ProjGuardPolicy} {E E' : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety} (hle : E.LE E')
    {Γ : List LocalDecl} {e₁ e₂ A : Expr} (H : TypedDefEq ext pg E eqs U safety Γ e₁ e₂ A) :
    TypedDefEq ext pg E' eqs U safety Γ e₁ e₂ A :=
  H.envMono hle.lookup (fun _ h => h)

/-! ## 2. Projections -/

/-- No projection occurs in the term. -/
def Expr.noProj : Expr → Bool
  | .proj _ _ _ => false
  | .app f a => f.noProj && a.noProj
  | .lam t b | .forallE t b => t.noProj && b.noProj
  | .letE t v b => t.noProj && v.noProj && b.noProj
  | _ => true

theorem Expr.noProj_liftN : ∀ (e : Expr) (n c : Nat), (e.liftN n c).noProj = e.noProj
  | .bvar i, n, c => by rw [liftN_bvar]; rfl
  | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ | .proj _ _ _, _, _ => rfl
  | .app f a, n, c => by simp [Expr.liftN, Expr.noProj, noProj_liftN f, noProj_liftN a]
  | .lam t b, n, c => by simp [Expr.liftN, Expr.noProj, noProj_liftN t, noProj_liftN b]
  | .forallE t b, n, c => by simp [Expr.liftN, Expr.noProj, noProj_liftN t, noProj_liftN b]
  | .letE t v b, n, c => by
      simp [Expr.liftN, Expr.noProj, noProj_liftN t, noProj_liftN v, noProj_liftN b]

theorem Expr.noProj_inst {u : Expr} (hu : u.noProj = true) :
    ∀ (e : Expr) (c : Nat), e.noProj = true → (e.inst u c).noProj = true
  | .bvar i, c, _ => by
      rw [inst_bvar]
      split
      · rfl
      · split
        · rw [noProj_liftN]; exact hu
        · rfl
  | .sort _, _, h | .const _ _, _, h | .lit _, _, h => h
  | .app f a, c, h => by
      simp only [noProj, Bool.and_eq_true] at h
      simp [Expr.inst, noProj, noProj_inst hu f c h.1, noProj_inst hu a c h.2]
  | .lam t b, c, h => by
      simp only [noProj, Bool.and_eq_true] at h
      simp [Expr.inst, noProj, noProj_inst hu t c h.1, noProj_inst hu b (c + 1) h.2]
  | .forallE t b, c, h => by
      simp only [noProj, Bool.and_eq_true] at h
      simp [Expr.inst, noProj, noProj_inst hu t c h.1, noProj_inst hu b (c + 1) h.2]
  | .letE t v b, c, h => by
      simp only [noProj, Bool.and_eq_true] at h
      simp [Expr.inst, noProj, noProj_inst hu t c h.1.1, noProj_inst hu v c h.1.2,
        noProj_inst hu b (c + 1) h.2]
  | .proj _ _ _, _, h => by simp [noProj] at h

theorem Expr.noProj_instL (ls : List VLevel) : ∀ e : Expr, (e.instL ls).noProj = e.noProj
  | .bvar _ | .sort _ | .const _ _ | .lit _ | .proj _ _ _ => rfl
  | .app f a => by simp [Expr.instL, noProj, noProj_instL ls f, noProj_instL ls a]
  | .lam t b => by simp [Expr.instL, noProj, noProj_instL ls t, noProj_instL ls b]
  | .forallE t b => by simp [Expr.instL, noProj, noProj_instL ls t, noProj_instL ls b]
  | .letE t v b => by
      simp [Expr.instL, noProj, noProj_instL ls t, noProj_instL ls v, noProj_instL ls b]

theorem noProj_natLitToConstructor (n : Nat) : (natLitToConstructor n).noProj = true := by
  cases n <;> rfl

theorem noProj_strLitToConstructor (s : String) : (strLitToConstructor s).noProj = true := by
  have h : ∀ cs : List Char, (charListToConstructor cs).noProj = true := by
    intro cs
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      simp only [charListToConstructor, List.foldr_cons] at ih ⊢
      simp only [Expr.noProj, ih]; rfl
  simp only [strLitToConstructor, Expr.noProj, h]; rfl

/-- No projection occurs in the local declaration. -/
def LocalDecl.noProj : LocalDecl → Bool
  | .cdecl t => t.noProj
  | .ldecl t v => t.noProj && v.noProj

theorem lookupTy_noProj {Γ : List LocalDecl} {i : Nat} {A : Expr} (h : LocalTyLookup Γ i A) :
    Γ.all LocalDecl.noProj = true → A.noProj = true := by
  induction h with
  | zeroC =>
      intro hΓ; simp only [List.all_cons, LocalDecl.noProj, Bool.and_eq_true] at hΓ
      rw [Expr.noProj_liftN]; exact hΓ.1
  | zeroL =>
      intro hΓ; simp only [List.all_cons, LocalDecl.noProj, Bool.and_eq_true] at hΓ
      rw [Expr.noProj_liftN]; exact hΓ.1.1
  | succ _ ih =>
      intro hΓ; simp only [List.all_cons, Bool.and_eq_true] at hΓ
      rw [Expr.noProj_liftN]; exact ih hΓ.2

theorem lookupVal_noProj {Γ : List LocalDecl} {i : Nat} {v A : Expr}
    (h : LocalValLookup Γ i v A) :
    Γ.all LocalDecl.noProj = true → v.noProj = true ∧ A.noProj = true := by
  induction h with
  | zero =>
      intro hΓ; simp only [List.all_cons, LocalDecl.noProj, Bool.and_eq_true] at hΓ
      rw [Expr.noProj_liftN, Expr.noProj_liftN]; exact ⟨hΓ.1.2, hΓ.1.1⟩
  | succ _ ih =>
      intro hΓ; simp only [List.all_cons, Bool.and_eq_true] at hΓ
      rw [Expr.noProj_liftN, Expr.noProj_liftN]; exact ih hΓ.2

/-- No signature or unfolding of the environment mentions a projection, and no
single-constructor inductive type of it can be projected from: where the declared types of the
type former and of its constructor are literal telescopes of the records' lengths, the
constructor has a different number of universe parameters. -/
structure NoProjEnv (E : Env) : Prop where
  type : ∀ {c ci}, E.lookup c = some ci → ci.type.noProj = true
  value : ∀ {c ci v}, E.lookup c = some ci → ci.deltaValue? = some v → v.noProj = true
  noStruct : ∀ {tn indU nP nI nN allNms ctorNm isRec isRefl uInd ctorU nF uCtor}
      {ΓT ΔC : List Expr} {lT : VLevel} {BC : Expr},
    E.lookup tn = some (.inductInfo tn indU (Expr.forallTel ΓT (.sort lT)) nP nI nN allNms
      [ctorNm] isRec isRefl uInd) →
    E.lookup ctorNm = some (.ctorInfo ctorNm ctorU (Expr.forallTel ΔC BC) tn 0 nP nF uCtor) →
    ΓT.length = nP + nI → ΔC.length = nP + nF →
    indU ≠ ctorU

/-- **The projection invariant.** Without equations, if no single-constructor inductive type can
be projected from, no derivable judgment in a context without projections mentions a
projection. -/
theorem noProj_of_typedDefEq {E : Env} {safety : DefinitionSafety} (hE : NoProjEnv E)
    {ext : Bool} {pg : ProjGuardPolicy} {U : Nat} {Γ : List LocalDecl} {e₁ e₂ A : Expr}
    (H : TypedDefEq ext pg E (fun _ => False) U safety Γ e₁ e₂ A) :
    Γ.all LocalDecl.noProj = true → e₁.noProj = true ∧ e₂.noProj = true ∧ A.noProj = true := by
  induction H with
  | bvar hl => intro hΓ; exact ⟨rfl, rfl, lookupTy_noProj hl hΓ⟩
  | symm _ ih => intro hΓ; obtain ⟨a, b, c⟩ := ih hΓ; exact ⟨b, a, c⟩
  | trans _ _ ih1 ih2 => intro hΓ; exact ⟨(ih1 hΓ).1, (ih2 hΓ).2.1, (ih1 hΓ).2.2⟩
  | sortDF => intro _; exact ⟨rfl, rfl, rfl⟩
  | constDF hc =>
      intro _
      exact ⟨rfl, rfl, by rw [Expr.noProj_instL]; exact hE.type hc⟩
  | appDF _ _ ihf iha =>
      intro hΓ
      obtain ⟨hf, hf', hfa⟩ := ihf hΓ
      obtain ⟨ha, ha', _⟩ := iha hΓ
      simp only [Expr.noProj, Bool.and_eq_true] at hfa
      exact ⟨by simp [Expr.noProj, hf, ha], by simp [Expr.noProj, hf', ha'],
        Expr.noProj_inst ha _ 0 hfa.2⟩
  | lamDF _ _ ihA ihb =>
      intro hΓ
      obtain ⟨hA, hA', _⟩ := ihA hΓ
      obtain ⟨hb, hb', hB⟩ := ihb (by simp [List.all_cons, LocalDecl.noProj, hA, hΓ])
      exact ⟨by simp [Expr.noProj, hA, hb], by simp [Expr.noProj, hA', hb'],
        by simp [Expr.noProj, hA, hB]⟩
  | forallEDF _ _ ihA ihb =>
      intro hΓ
      obtain ⟨hA, hA', _⟩ := ihA hΓ
      obtain ⟨hb, hb', _⟩ := ihb (by simp [List.all_cons, LocalDecl.noProj, hA, hΓ])
      exact ⟨by simp [Expr.noProj, hA, hb], by simp [Expr.noProj, hA', hb'], rfl⟩
  | defeqDF _ _ ihAB ihe => intro hΓ; exact ⟨(ihe hΓ).1, (ihe hΓ).2.1, (ihAB hΓ).2.1⟩
  | beta _ _ ihe iha =>
      intro hΓ
      obtain ⟨ha, _, hA⟩ := iha hΓ
      obtain ⟨he, _, hB⟩ := ihe (by simp [List.all_cons, LocalDecl.noProj, hA, hΓ])
      exact ⟨by simp [Expr.noProj, hA, he, ha], Expr.noProj_inst ha _ 0 he,
        Expr.noProj_inst ha _ 0 hB⟩
  | eta _ ih =>
      intro hΓ
      obtain ⟨he, _, hP⟩ := ih hΓ
      simp only [Expr.noProj, Bool.and_eq_true] at hP
      exact ⟨by simp [Expr.noProj, Expr.noProj_liftN, hP.1, he], he,
        by simp [Expr.noProj, hP.1, hP.2]⟩
  | proofIrrel _ _ _ _ ih1 ih2 => intro hΓ; exact ⟨(ih1 hΓ).1, (ih2 hΓ).1, (ih1 hΓ).2.2⟩
  | delta hc _ hdv =>
      intro _
      exact ⟨rfl, by rw [Expr.noProj_instL]; exact hE.value hc hdv,
        by rw [Expr.noProj_instL]; exact hE.type hc⟩
  | extra hdf => exact hdf.elim
  | bvarZeta _ hl => intro hΓ; exact ⟨rfl, (lookupVal_noProj hl hΓ).1, (lookupVal_noProj hl hΓ).2⟩
  | letDF _ _ _ _ ihA ihv ihb =>
      intro hΓ
      obtain ⟨hA, hA', _⟩ := ihA hΓ
      obtain ⟨hv, hv', _⟩ := ihv hΓ
      obtain ⟨hb, hb', hB⟩ := ihb (by simp [List.all_cons, LocalDecl.noProj, hA, hv, hΓ])
      exact ⟨by simp [Expr.noProj, hA, hv, hb], by simp [Expr.noProj, hA', hv', hb'],
        Expr.noProj_inst hv _ 0 hB⟩
  | zeta _ _ _ ihv ihb =>
      intro hΓ
      obtain ⟨hv, _, hA⟩ := ihv hΓ
      obtain ⟨hb, _, hB⟩ := ihb (by simp [List.all_cons, LocalDecl.noProj, hA, hv, hΓ])
      exact ⟨by simp [Expr.noProj, hA, hv, hb], Expr.noProj_inst hv _ 0 hb,
        Expr.noProj_inst hv _ 0 hB⟩
  | @natLitDF _ n _ _ _ _ => intro _; exact ⟨rfl, noProj_natLitToConstructor n, rfl⟩
  | @strLitDF _ s _ _ _ _ => intro _; exact ⟨rfl, noProj_strLitToConstructor s, rfl⟩
  | projDF _ hl hlc hΓT hΔC _ _ _ hls1 hls2 =>
      exact (hE.noStruct hl hlc hΓT hΔC (hls1.symm.trans hls2)).elim
  | projBeta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih1 _ =>
      intro hΓ
      have := (ih1 hΓ).1
      simp [Expr.noProj] at this
  | structEta _ _ _ _ _ _ _ _ _ ihe ihs =>
      intro hΓ
      exact ⟨(ihe hΓ).1, (ihs hΓ).1, (ihe hΓ).2.2⟩

/-- lean4lean's terms have no projections. -/
theorem noProj_of_toV {e : Expr} {v : VExpr} (h : toV e = some v) : e.noProj = true := by
  rw [eq_ofV_of_toV h]
  clear h
  induction v with
  | bvar | sort | const => rfl
  | app f a ihf iha | lam f a ihf iha | forallE f a ihf iha => simp [ofV, Expr.noProj, ihf, iha]

/-- **Equations read through lean4lean have no projections.** Under the environment simulation,
every equation of `eqs` is projection-free; the kernel's structure eta, `e ≡ S.mk e.1 … e.n`, is
not one of them, which is why it is the constructor `structEta`. -/
theorem envSim_eqs_noProj {E : Env} {eqs : Equation → Prop} {safety : DefinitionSafety}
    {venv : VEnv} (h : EnvSim E eqs safety venv) {df : Equation} (hdf : eqs df)
    (hal : eqAllowed safety df) :
    df.lhs.noProj = true ∧ df.rhs.noProj = true ∧ df.type.noProj = true := by
  obtain ⟨_, _, _, h1, h2, h3, _⟩ := h.extra_sim hdf hal
  exact ⟨noProj_of_toV h1, noProj_of_toV h2, noProj_of_toV h3⟩

/-! ## 3. Safety is checked where constants are typed -/

/-- **The constants of `e` at term positions satisfy `P`**: every constant of `e` and the
structure of every projection, outside the domains of `λ`s and the types of `let`s, the positions
into which the rules move a type without typing it (`beta`, `eta`, `zeta`). -/
def Expr.TermConsts (P : Name → Prop) : Expr → Prop
  | .const c _ => P c
  | .app f a => f.TermConsts P ∧ a.TermConsts P
  | .lam _ b => b.TermConsts P
  | .forallE A b => A.TermConsts P ∧ b.TermConsts P
  | .letE _ v b => v.TermConsts P ∧ b.TermConsts P
  | .proj tn _ s => P tn ∧ s.TermConsts P
  | .bvar _ | .sort _ | .lit _ => True

namespace Expr

variable {P Q : Name → Prop}

theorem TermConsts.mono (hPQ : ∀ c, P c → Q c) {e : Expr} (h : e.TermConsts P) :
    e.TermConsts Q := by
  induction e with
  | const => exact hPQ _ h
  | app _ _ ihf iha => exact ⟨ihf h.1, iha h.2⟩
  | lam _ _ _ ihb => exact ihb h
  | forallE _ _ ihA ihb => exact ⟨ihA h.1, ihb h.2⟩
  | letE _ _ _ _ ihv ihb => exact ⟨ihv h.1, ihb h.2⟩
  | proj _ _ _ ihs => exact ⟨hPQ _ h.1, ihs h.2⟩
  | bvar | sort | lit => trivial

theorem termConsts_liftN (e : Expr) (n k : Nat) :
    (e.liftN n k).TermConsts P ↔ e.TermConsts P := by
  induction e generalizing k with
  | bvar => exact Iff.rfl
  | app _ _ ihf iha => exact and_congr (ihf k) (iha k)
  | lam _ _ _ ihb => exact ihb (k + 1)
  | forallE _ _ ihA ihb => exact and_congr (ihA k) (ihb (k + 1))
  | letE _ _ _ _ ihv ihb => exact and_congr (ihv k) (ihb (k + 1))
  | proj _ _ _ ihs => exact and_congr Iff.rfl (ihs k)
  | sort | const | lit => exact Iff.rfl

theorem termConsts_instL (ls : List VLevel) (e : Expr) :
    (e.instL ls).TermConsts P ↔ e.TermConsts P := by
  induction e with
  | app _ _ ihf iha => exact and_congr ihf iha
  | lam _ _ _ ihb => exact ihb
  | forallE _ _ ihA ihb => exact and_congr ihA ihb
  | letE _ _ _ _ ihv ihb => exact and_congr ihv ihb
  | proj _ _ _ ihs => exact and_congr Iff.rfl ihs
  | bvar | sort | const | lit => exact Iff.rfl

theorem TermConsts.inst {u : Expr} (hu : u.TermConsts P) :
    ∀ (e : Expr) (k : Nat), e.TermConsts P → (e.inst u k).TermConsts P := by
  intro e
  induction e with
  | bvar i =>
    intro k _
    rw [inst_bvar]
    split
    · trivial
    · split
      · exact (termConsts_liftN u k 0).2 hu
      · trivial
  | app _ _ ihf iha => intro k h; exact ⟨ihf k h.1, iha k h.2⟩
  | lam _ _ _ ihb => intro k h; exact ihb (k + 1) h
  | forallE _ _ ihA ihb => intro k h; exact ⟨ihA k h.1, ihb (k + 1) h.2⟩
  | letE _ _ _ _ ihv ihb => intro k h; exact ⟨ihv k h.1, ihb (k + 1) h.2⟩
  | proj _ _ _ ihs => intro k h; exact ⟨h.1, ihs k h.2⟩
  | sort | const | lit => intro _ h; exact h

theorem termConsts_appN {f : Expr} {args : List Expr} :
    (f.appN args).TermConsts P ↔ f.TermConsts P ∧ ∀ a ∈ args, a.TermConsts P := by
  induction args generalizing f with
  | nil => simp [appN]
  | cons a as ih =>
    rw [appN, ih, List.forall_mem_cons]
    exact and_assoc

end Expr

/-- A `let` value of the context has its term-position constants in `P`. -/
def LocalDecl.TermConsts (P : Name → Prop) : LocalDecl → Prop
  | .cdecl _ => True
  | .ldecl _ v => v.TermConsts P

theorem lookupVal_termConsts {P : Name → Prop} {Γ : List LocalDecl} {i : Nat} {v A : Expr}
    (h : LocalValLookup Γ i v A) : (∀ d ∈ Γ, d.TermConsts P) → v.TermConsts P := by
  induction h with
  | zero => intro hΓ; exact (Expr.termConsts_liftN _ _ _).2 (hΓ _ List.mem_cons_self)
  | succ _ ih =>
    intro hΓ
    exact (Expr.termConsts_liftN _ _ _).2 (ih fun d hd => hΓ d (List.mem_cons_of_mem _ hd))

/-- **An environment whose allowed part keeps to `P` at term positions**: every constant allowed
at `safety` satisfies `P`, and the unfoldings of the allowed constants and both sides of the
allowed equations have their term-position constants in `P`. -/
structure TermConstsEnv (P : Name → Prop) (E : Env) (eqs : Equation → Prop)
    (safety : DefinitionSafety) : Prop where
  allowed : ∀ {c ci}, E.lookup c = some ci → constAllowed safety ci → P c
  value : ∀ {c ci v}, E.lookup c = some ci → constAllowed safety ci → ci.deltaValue? = some v →
    v.TermConsts P
  eqn : ∀ {df}, eqs df → eqAllowed safety df → df.lhs.TermConsts P ∧ df.rhs.TermConsts P

/-- **The safety invariant: safety is checked where constants are typed.** In an environment whose
allowed part keeps to `P` at term positions, over a context whose `let` values do, both sides of
every derivable judgment keep to `P` at term positions. A constant reaches a term position only
through `constDF` and `delta`, which ask it to be allowed, or through an allowed unfolding or
equation. Types are not tracked: the type of a judgment, and its terms at type positions, may
mention any constant. -/
theorem termConsts_of_typedDefEq {P : Name → Prop} {E : Env} {eqs : Equation → Prop}
    {safety : DefinitionSafety} (hE : TermConstsEnv P E eqs safety) {ext : Bool}
    {pg : ProjGuardPolicy} {U : Nat} {Γ : List LocalDecl} {e₁ e₂ A : Expr}
    (H : TypedDefEq ext pg E eqs U safety Γ e₁ e₂ A) :
    (∀ d ∈ Γ, d.TermConsts P) → e₁.TermConsts P ∧ e₂.TermConsts P := by
  induction H with
  | bvar => intro _; exact ⟨trivial, trivial⟩
  | symm _ ih => intro hΓ; exact ⟨(ih hΓ).2, (ih hΓ).1⟩
  | trans _ _ ih1 ih2 => intro hΓ; exact ⟨(ih1 hΓ).1, (ih2 hΓ).2⟩
  | sortDF => intro _; exact ⟨trivial, trivial⟩
  | constDF hc hall => intro _; exact ⟨hE.allowed hc hall, hE.allowed hc hall⟩
  | appDF _ _ ihf iha =>
      intro hΓ
      exact ⟨⟨(ihf hΓ).1, (iha hΓ).1⟩, ⟨(ihf hΓ).2, (iha hΓ).2⟩⟩
  | lamDF _ _ _ ihb =>
      intro hΓ
      have hb := ihb (List.forall_mem_cons.2 ⟨trivial, hΓ⟩)
      exact ⟨hb.1, hb.2⟩
  | forallEDF _ _ ihA ihb =>
      intro hΓ
      have hb := ihb (List.forall_mem_cons.2 ⟨trivial, hΓ⟩)
      exact ⟨⟨(ihA hΓ).1, hb.1⟩, ⟨(ihA hΓ).2, hb.2⟩⟩
  | defeqDF _ _ _ ihe => intro hΓ; exact ihe hΓ
  | beta _ _ ihe iha =>
      intro hΓ
      have he := (ihe (List.forall_mem_cons.2 ⟨trivial, hΓ⟩)).1
      have ha := (iha hΓ).1
      exact ⟨⟨he, ha⟩, Expr.TermConsts.inst ha _ 0 he⟩
  | eta _ ih =>
      intro hΓ
      have he := (ih hΓ).1
      exact ⟨⟨(Expr.termConsts_liftN _ _ _).2 he, trivial⟩, he⟩
  | proofIrrel _ _ _ _ ih1 ih2 => intro hΓ; exact ⟨(ih1 hΓ).1, (ih2 hΓ).1⟩
  | delta hc hall hdv =>
      intro _
      exact ⟨hE.allowed hc hall, (Expr.termConsts_instL _ _).2 (hE.value hc hall hdv)⟩
  | extra hdf hal =>
      intro _
      have h := hE.eqn hdf hal
      exact ⟨(Expr.termConsts_instL _ _).2 h.1, (Expr.termConsts_instL _ _).2 h.2⟩
  | bvarZeta _ hl => intro hΓ; exact ⟨trivial, lookupVal_termConsts hl hΓ⟩
  | letDF _ _ _ _ _ ihv ihb =>
      intro hΓ
      have hv := ihv hΓ
      have hb := ihb (List.forall_mem_cons.2 ⟨hv.1, hΓ⟩)
      exact ⟨⟨hv.1, hb.1⟩, ⟨hv.2, hb.2⟩⟩
  | zeta _ _ _ ihv ihb =>
      intro hΓ
      have hv := (ihv hΓ).1
      have hb := (ihb (List.forall_mem_cons.2 ⟨hv, hΓ⟩)).1
      exact ⟨⟨hv, hb⟩, Expr.TermConsts.inst hv _ 0 hb⟩
  | natLitDF _ _ _ ih => intro hΓ; exact ⟨trivial, (ih hΓ).1⟩
  | strLitDF _ _ _ ih => intro hΓ; exact ⟨trivial, (ih hΓ).1⟩
  | projDF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihsort ihs _ _ =>
      intro hΓ
      have hn := (Expr.termConsts_appN.1 (ihsort hΓ).1).1
      exact ⟨⟨hn, (ihs hΓ).1⟩, ⟨hn, (ihs hΓ).2⟩⟩
  | projBeta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 =>
      intro hΓ; exact ⟨(ih1 hΓ).1, (ih2 hΓ).1⟩
  | structEta _ _ _ _ _ _ _ _ _ ihe ihs => intro hΓ; exact ⟨(ihe hΓ).1, (ihs hΓ).1⟩

/-- `bad` occurs at no term position of the term, decided. -/
def Expr.typePosOnly (bad : Name) : Expr → Bool
  | .const c _ => c != bad
  | .app f a => f.typePosOnly bad && a.typePosOnly bad
  | .lam _ b => b.typePosOnly bad
  | .forallE t b => t.typePosOnly bad && b.typePosOnly bad
  | .letE _ v b => v.typePosOnly bad && b.typePosOnly bad
  | .proj tn _ s => tn != bad && s.typePosOnly bad
  | _ => true

theorem Expr.typePosOnly_iff (bad : Name) (e : Expr) :
    e.typePosOnly bad = true ↔ e.TermConsts (· ≠ bad) := by
  induction e with
  | const => simp [typePosOnly, TermConsts]
  | app _ _ ihf iha => rw [typePosOnly, Bool.and_eq_true, ihf, iha]; exact Iff.rfl
  | lam _ _ _ ihb => rw [typePosOnly, ihb]; exact Iff.rfl
  | forallE _ _ ihA ihb => rw [typePosOnly, Bool.and_eq_true, ihA, ihb]; exact Iff.rfl
  | letE _ _ _ _ ihv ihb => rw [typePosOnly, Bool.and_eq_true, ihv, ihb]; exact Iff.rfl
  | proj _ _ _ ihs => rw [typePosOnly, Bool.and_eq_true, bne_iff_ne, ihs]; exact Iff.rfl
  | bvar | sort | lit => simp [typePosOnly, TermConsts]

/-- A `let` value of the context mentions `bad` only in type positions. -/
def LocalDecl.typePosOnly (bad : Name) : LocalDecl → Bool
  | .cdecl _ => true
  | .ldecl _ v => v.typePosOnly bad

/-- **The safety invariant for one name, decided**: if no constant allowed at the checking
safety is `bad` and no allowed unfolding mentions `bad` at a term position, then without
equations the terms of every derivable judgment mention `bad` only in type positions and project
nothing out of it. So `bad` is never typed, and no structure whose type is headed by `bad` is
projected; the types of the judgment and of the context may mention `bad` freely. -/
theorem typePosOnly_of_typedDefEq {bad : Name} {E : Env} {safety : DefinitionSafety}
    (hE : TermConstsEnv (· ≠ bad) E (fun _ => False) safety) {ext : Bool} {pg : ProjGuardPolicy}
    {U : Nat} {Γ : List LocalDecl} {e₁ e₂ A : Expr}
    (H : TypedDefEq ext pg E (fun _ => False) U safety Γ e₁ e₂ A) :
    Γ.all (LocalDecl.typePosOnly bad) = true →
      e₁.typePosOnly bad = true ∧ e₂.typePosOnly bad = true := by
  intro hΓ
  have h := termConsts_of_typedDefEq hE H fun d hd => by
    have hd' := List.all_eq_true.1 hΓ d hd
    cases d with
    | cdecl => trivial
    | ldecl _ v => exact (Expr.typePosOnly_iff bad v).1 hd'
  exact ⟨(Expr.typePosOnly_iff bad e₁).2 h.1, (Expr.typePosOnly_iff bad e₂).2 h.2⟩

/-! ### Control: safety is enforced where Lean's kernel enforces it

`U : Type` is an unsafe structure with the unsafe constructor `U.mk : Prop → U`. In a safe
declaration nothing is projected out of `U`, whatever the subject and its type, and `U` itself is
typed at no sort: a structure type headed by `U` is typed only through the constant `U`, whose
`constDF` asks it to be allowed. In an unsafe declaration the same projection is typed. -/

namespace SafetyControl

def kU : Name := `U
def kUmk : Name := `U.mk

def uInfo : ConstInfo := .inductInfo kU 0 (.sort (.succ .zero)) 0 0 0 [kU] [kUmk] false false true
def mkTy : Expr := .forallE (.sort .zero) (.const kU [])
def umkInfo : ConstInfo := .ctorInfo kUmk 0 mkTy kU 0 0 1 true

/-- The unsafe structure `U` and its unsafe constructor. -/
def env : Env := (Env.empty.extend uInfo).extend umkInfo

theorem env_U : env.lookup kU = some uInfo := by
  simp [env, Env.extend, uInfo, umkInfo, ConstInfo.name, kU, kUmk]
theorem env_Umk : env.lookup kUmk = some umkInfo := by
  simp [env, Env.extend, uInfo, umkInfo, ConstInfo.name, kU, kUmk]

theorem env_lookup {c : Name} {ci : ConstInfo} (h : env.lookup c = some ci) :
    (c = kU ∧ ci = uInfo) ∨ (c = kUmk ∧ ci = umkInfo) := by
  by_cases h1 : c = kUmk
  · subst h1; rw [env_Umk] at h; cases h; exact .inr ⟨rfl, rfl⟩
  · by_cases h2 : c = kU
    · subst h2; rw [env_U] at h; cases h; exact .inl ⟨rfl, rfl⟩
    · simp [env, Env.extend, Env.empty, uInfo, umkInfo, ConstInfo.name, h1, h2] at h

/-- In a safe declaration no allowed constant is `U`. -/
theorem typePosOnlyEnv : TermConstsEnv (· ≠ kU) env (fun _ => False) .safe where
  allowed := by
    intro c ci h hall
    rcases env_lookup h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (hall.1 rfl) nofun
    · exact absurd (hall.1 rfl) nofun
  value := by
    intro c ci v h _ hv
    rcases env_lookup h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> cases hv
  eqn h := h.elim

/-- **Refused in a safe declaration.** In any context whose `let` values do not mention `U` (its
hypotheses may have any type, `s : U` included), no projection out of `U` is typed, and `U` is
typed at no sort. In particular the value of a safe definition `D := U` is not typed. -/
theorem refused_safe (ext : Bool) (pg : ProjGuardPolicy) (U : Nat) {Γ : List LocalDecl}
    (hΓ : Γ.all (LocalDecl.typePosOnly kU) = true) (i : Nat) (s A T : Expr) :
    ¬ TypedHasType ext pg env (fun _ => False) U .safe Γ (.proj kU i s) A ∧
    ¬ TypedHasType ext pg env (fun _ => False) U .safe Γ (.const kU []) T := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := (typePosOnly_of_typedDefEq typePosOnlyEnv h hΓ).1
    simp [Expr.typePosOnly] at this
  · have := (typePosOnly_of_typedDefEq typePosOnlyEnv h hΓ).1
    simp [Expr.typePosOnly] at this

/-- `U : Type` in an unsafe declaration. -/
theorem typeU_unsafe (pg : ProjGuardPolicy) (Γ : List LocalDecl) :
    TypedHasType true pg env (fun _ => False) 0 .unsafe Γ (.const kU []) (.sort (.succ .zero)) :=
  .constDF (ls := []) (ls' := []) env_U ⟨fun _ => rfl, fun h => by cases h⟩ (by decide)
    (fun _ h => by cases h) (fun _ h => by cases h) rfl .nil

theorem succ_zero_allowed (pg : ProjGuardPolicy) : projStructNeverProp pg (.succ .zero) := by
  cases pg
  · exact fun ls => by simp [VLevel.eval]
  · intro h; have := VLevel.equiv_def.mp h []; simp [VLevel.eval] at this

/-- **Typed in an unsafe declaration.** With `s : U`, `s.1 : Prop`: the refusal above is the safety
of the constant `U`, and nothing else. -/
theorem typed_unsafe (pg : ProjGuardPolicy) :
    TypedHasType true pg env (fun _ => False) 0 .unsafe [.cdecl (.const kU [])]
      (.proj kU 0 (.bvar 0)) (.sort .zero) :=
  TypedDefEq.projDF (ls := []) (params := []) (indices := [])
    (ΓT := []) (lT := .succ .zero) (ΔC := [.sort .zero]) (BC := .const kU [])
    (fieldLvl := .succ .zero) (rTys := [mkTy]) (stepDoms := []) (stepBodies := [])
    (finalBody := .const kU [])
    rfl env_U env_Umk rfl rfl (by decide) rfl rfl rfl rfl (fun _ h => by cases h) (by decide)
    (typeU_unsafe pg _) (.bvar .zeroC) rfl rfl rfl rfl (fun k => k.elim0) (fun k => k.elim0)
    (fun k => k.elim0) rfl (.sortDF trivial trivial rfl) (Or.inl (succ_zero_allowed pg))

end SafetyControl

/-! ### Control: safety is not re-checked at projections nor in unfoldings

`U : Type` is an unsafe structure with the unsafe constructor `U.mk : Prop → U`, and `D1 := U`
is a safe definition. In a safe declaration with `s : D1`, `U : Type` is derived by unfolding
`D1`, and `projDF` types `s.1 : Prop` without re-checking the safety of `U`, as Lean's kernel does
(its projection inference reads the structure without a safety check). Such an environment is not
well formed: the safe definition `D1 := U` is refused at admission, since its value is typed only
by `constDF`, which asks `U` to be allowed (`SafetyControl`). The structure's records are literal
telescopes, as `projDF` asks: a constructor whose declared type only unfolds to one has no
projection (`ProjectionControls`). -/

namespace UnsafeViaDef

def kU : Name := `U
def kUmk : Name := `U.mk
def kD1 : Name := `D1

def uInfo : ConstInfo := .inductInfo kU 0 (.sort (.succ .zero)) 0 0 0 [kU] [kUmk] false false true
def mkTy : Expr := .forallE (.sort .zero) (.const kU [])
def umkInfo : ConstInfo := .ctorInfo kUmk 0 mkTy kU 0 0 1 true
def d1Info : ConstInfo := .defnInfo kD1 0 (.sort (.succ .zero)) (.const kU []) .safe

def env : Env := ((Env.empty.extend uInfo).extend umkInfo).extend d1Info

theorem env_U : env.lookup kU = some uInfo := by
  simp [env, Env.extend, uInfo, umkInfo, d1Info, ConstInfo.name, kU, kUmk, kD1]
theorem env_Umk : env.lookup kUmk = some umkInfo := by
  simp [env, Env.extend, uInfo, umkInfo, d1Info, ConstInfo.name, kU, kUmk, kD1]
theorem env_D1 : env.lookup kD1 = some d1Info := by
  simp [env, Env.extend, uInfo, umkInfo, d1Info, ConstInfo.name, kU, kUmk, kD1]

/-- The context `s : D1`. -/
def Γs : List LocalDecl := [.cdecl (.const kD1 [])]

/-- **Projected in a safe declaration.** Neither `U` nor `U.mk` is allowed under safe checking,
yet `U : Type` (by unfolding `D1`), `s : U`, and `s.1 : Prop`. -/
theorem projected (pg : ProjGuardPolicy) :
    ¬ constAllowed .safe uInfo ∧ ¬ constAllowed .safe umkInfo ∧
    TypedHasType true pg env (fun _ => False) 0 .safe Γs (.const kU []) (.sort (.succ .zero)) ∧
    TypedHasType true pg env (fun _ => False) 0 .safe Γs (.proj kU 0 (.bvar 0)) (.sort .zero) := by
  have hD1 : TypedDefEq true pg env (fun _ => False) 0 .safe Γs (.const kD1 []) (.const kU [])
      (.sort (.succ .zero)) :=
    TypedDefEq.delta (ls := []) env_D1 ⟨fun h => (by cases h), fun h => (by cases h)⟩ rfl
      (by decide) (by decide) (fun _ h => by cases h) rfl
  have hs : TypedHasType true pg env (fun _ => False) 0 .safe Γs (.bvar 0) (.const kD1 []) :=
    .bvar .zeroC
  have hU : TypedHasType true pg env (fun _ => False) 0 .safe Γs (.const kU [])
      (.sort (.succ .zero)) := .trans (.symm hD1) hD1
  refine ⟨fun h => absurd (h.1 rfl) nofun, fun h => absurd (h.1 rfl) nofun, hU, ?_⟩
  exact TypedDefEq.projDF (ls := []) (params := []) (indices := [])
    (ΓT := []) (lT := .succ .zero) (ΔC := [.sort .zero]) (BC := .const kU [])
    (fieldLvl := .succ .zero) (rTys := [mkTy]) (stepDoms := []) (stepBodies := [])
    (finalBody := .const kU [])
    rfl env_U env_Umk rfl rfl (by decide) rfl rfl rfl rfl (fun _ h => by cases h) (by decide) hU
    (.defeqDF hD1 hs) rfl rfl rfl rfl (fun k => k.elim0) (fun k => k.elim0)
    (fun k => k.elim0) rfl (.sortDF trivial trivial rfl)
    (Or.inl (SafetyControl.succ_zero_allowed pg))

end UnsafeViaDef

/-! ## 4. Formation is not checked under the binders of unfoldings

If the constant `z` is undeclared and occurs in the environment and the context only as the
domain of a binder, no derivable judgment has `z` anywhere else: no rule takes the domain of a
binder out of it. In particular `z` is never the type of a term. -/

/-- The term is the constant `z`. -/
def Expr.isConstAt (z : Name) : Expr → Bool
  | .const c _ => c == z
  | _ => false

/-- `z` occurs in the term only as the domain of a binder. -/
def Expr.zOk (z : Name) : Expr → Bool
  | .const c _ => c != z
  | .app f a => f.zOk z && a.zOk z
  | .lam t b | .forallE t b => (t.isConstAt z || t.zOk z) && b.zOk z
  | .letE t v b => t.zOk z && v.zOk z && b.zOk z
  | .proj _ _ s => s.zOk z
  | _ => true

theorem Expr.isConstAt_eq {z : Name} {t : Expr} (h : t.isConstAt z = true) :
    ∃ ls, t = .const z ls := by
  cases t <;> simp_all [isConstAt]

theorem Expr.isConstAt_liftN (z : Name) : ∀ (e : Expr) (n c : Nat),
    (e.liftN n c).isConstAt z = e.isConstAt z
  | .bvar i, n, c => by rw [liftN_bvar]; rfl
  | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ | .app _ _, _, _ | .lam _ _, _, _
  | .forallE _ _, _, _ | .letE _ _ _, _, _ | .proj _ _ _, _, _ => rfl

theorem Expr.zOk_liftN (z : Name) : ∀ (e : Expr) (n c : Nat), (e.liftN n c).zOk z = e.zOk z
  | .bvar i, n, c => by rw [liftN_bvar]; rfl
  | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => rfl
  | .app f a, n, c => by simp [Expr.liftN, zOk, zOk_liftN z f, zOk_liftN z a]
  | .lam t b, n, c => by simp [Expr.liftN, zOk, zOk_liftN z t, zOk_liftN z b, isConstAt_liftN]
  | .forallE t b, n, c => by
      simp [Expr.liftN, zOk, zOk_liftN z t, zOk_liftN z b, isConstAt_liftN]
  | .letE t v b, n, c => by simp [Expr.liftN, zOk, zOk_liftN z t, zOk_liftN z v, zOk_liftN z b]
  | .proj _ _ s, n, c => by simp [Expr.liftN, zOk, zOk_liftN z s]

/-- Instantiating a binder of a term by a term, both with `z` only as a domain. -/
theorem Expr.zOk_inst {z : Name} {u : Expr} (hu : u.zOk z = true) :
    ∀ (e : Expr) (c : Nat), e.zOk z = true → (e.inst u c).zOk z = true
  | .bvar i, c, _ => by
      rw [inst_bvar]
      split
      · rfl
      · split
        · rw [zOk_liftN]; exact hu
        · rfl
  | .sort _, _, h | .const _ _, _, h | .lit _, _, h => h
  | .app f a, c, h => by
      simp only [zOk, Bool.and_eq_true] at h
      simp [Expr.inst, zOk, zOk_inst hu f c h.1, zOk_inst hu a c h.2]
  | .lam t b, c, h => by
      simp only [zOk, Bool.and_eq_true, Bool.or_eq_true] at h
      have e2 := zOk_inst hu b (c + 1) h.2
      simp only [Expr.inst, zOk, e2, Bool.and_true, Bool.or_eq_true]
      rcases h.1 with h1 | h1
      · obtain ⟨ls, rfl⟩ := isConstAt_eq h1
        exact .inl (by simp [Expr.inst, isConstAt])
      · exact .inr (zOk_inst hu t c h1)
  | .forallE t b, c, h => by
      simp only [zOk, Bool.and_eq_true, Bool.or_eq_true] at h
      have e2 := zOk_inst hu b (c + 1) h.2
      simp only [Expr.inst, zOk, e2, Bool.and_true, Bool.or_eq_true]
      rcases h.1 with h1 | h1
      · obtain ⟨ls, rfl⟩ := isConstAt_eq h1
        exact .inl (by simp [Expr.inst, isConstAt])
      · exact .inr (zOk_inst hu t c h1)
  | .letE t v b, c, h => by
      simp only [zOk, Bool.and_eq_true] at h
      simp [Expr.inst, zOk, zOk_inst hu t c h.1.1, zOk_inst hu v c h.1.2, zOk_inst hu b (c + 1) h.2]
  | .proj _ _ s, c, h => by
      simp only [zOk] at h
      simp [Expr.inst, zOk, zOk_inst hu s c h]

theorem Expr.isConstAt_instL (z : Name) (ls : List VLevel) :
    ∀ e : Expr, (e.instL ls).isConstAt z = e.isConstAt z
  | .bvar _ | .sort _ | .const _ _ | .lit _ | .app _ _ | .lam _ _ | .forallE _ _ | .letE _ _ _
  | .proj _ _ _ => rfl

theorem Expr.zOk_instL (z : Name) (ls : List VLevel) : ∀ e : Expr, (e.instL ls).zOk z = e.zOk z
  | .bvar _ | .sort _ | .const _ _ | .lit _ => rfl
  | .app f a => by simp [Expr.instL, zOk, zOk_instL z ls f, zOk_instL z ls a]
  | .lam t b => by simp [Expr.instL, zOk, zOk_instL z ls t, zOk_instL z ls b, isConstAt_instL]
  | .forallE t b => by
      simp [Expr.instL, zOk, zOk_instL z ls t, zOk_instL z ls b, isConstAt_instL]
  | .letE t v b => by simp [Expr.instL, zOk, zOk_instL z ls t, zOk_instL z ls v, zOk_instL z ls b]
  | .proj _ _ s => by simp [Expr.instL, zOk, zOk_instL z ls s]

/-- `z` occurs in the local declaration only as the domain of a binder. -/
def LocalDecl.zOk (z : Name) : LocalDecl → Bool
  | .cdecl t => t.zOk z
  | .ldecl t v => t.zOk z && v.zOk z

theorem lookupTy_zOk {z : Name} {Γ : List LocalDecl} {i : Nat} {A : Expr}
    (h : LocalTyLookup Γ i A) : Γ.all (LocalDecl.zOk z) = true → A.zOk z = true := by
  induction h with
  | zeroC =>
      intro hΓ; simp only [List.all_cons, LocalDecl.zOk, Bool.and_eq_true] at hΓ
      rw [Expr.zOk_liftN]; exact hΓ.1
  | zeroL =>
      intro hΓ; simp only [List.all_cons, LocalDecl.zOk, Bool.and_eq_true] at hΓ
      rw [Expr.zOk_liftN]; exact hΓ.1.1
  | succ _ ih =>
      intro hΓ; simp only [List.all_cons, Bool.and_eq_true] at hΓ
      rw [Expr.zOk_liftN]; exact ih hΓ.2

theorem lookupVal_zOk {z : Name} {Γ : List LocalDecl} {i : Nat} {v A : Expr}
    (h : LocalValLookup Γ i v A) :
    Γ.all (LocalDecl.zOk z) = true → v.zOk z = true ∧ A.zOk z = true := by
  induction h with
  | zero =>
      intro hΓ; simp only [List.all_cons, LocalDecl.zOk, Bool.and_eq_true] at hΓ
      rw [Expr.zOk_liftN, Expr.zOk_liftN]; exact ⟨hΓ.1.2, hΓ.1.1⟩
  | succ _ ih =>
      intro hΓ; simp only [List.all_cons, Bool.and_eq_true] at hΓ
      rw [Expr.zOk_liftN, Expr.zOk_liftN]; exact ih hΓ.2

/-- The environment declares neither `z` nor anything that mentions `z` other than as a binder
domain, and the literal expansions do not mention `z`. -/
structure ZOkEnv (z : Name) (E : Env) : Prop where
  decl : ∀ {c ci}, E.lookup c = some ci → c ≠ z
  type : ∀ {c ci}, E.lookup c = some ci → ci.type.zOk z = true
  value : ∀ {c ci v}, E.lookup c = some ci → ci.deltaValue? = some v → v.zOk z = true
  natLit : ∀ n, (natLitToConstructor n).zOk z = true ∧ (Expr.const natName []).zOk z = true
  strLit : ∀ s, (strLitToConstructor s).zOk z = true ∧ (Expr.const stringName []).zOk z = true

/-- **The binder-domain invariant.** With equations that do not mention `z`, in a context where
`z` occurs only as a binder domain, every derivable judgment has `z` only as a binder domain. -/
theorem zOk_of_typedDefEq {z : Name} {E : Env} (hE : ZOkEnv z E) {eqs : Equation → Prop}
    (heqs : ∀ {df : Equation}, eqs df →
      df.lhs.zOk z = true ∧ df.rhs.zOk z = true ∧ df.type.zOk z = true) {ext : Bool}
    {pg : ProjGuardPolicy} {U : Nat} {safety : DefinitionSafety} {Γ : List LocalDecl}
    {e₁ e₂ A : Expr} (H : TypedDefEq ext pg E eqs U safety Γ e₁ e₂ A) :
    Γ.all (LocalDecl.zOk z) = true → e₁.zOk z = true ∧ e₂.zOk z = true ∧ A.zOk z = true := by
  induction H with
  | bvar hl => intro hΓ; exact ⟨rfl, rfl, lookupTy_zOk hl hΓ⟩
  | symm _ ih => intro hΓ; obtain ⟨a, b, c⟩ := ih hΓ; exact ⟨b, a, c⟩
  | trans _ _ ih1 ih2 => intro hΓ; exact ⟨(ih1 hΓ).1, (ih2 hΓ).2.1, (ih1 hΓ).2.2⟩
  | sortDF => intro _; exact ⟨rfl, rfl, rfl⟩
  | constDF hc =>
      intro _
      have hne := hE.decl hc
      refine ⟨by simp [Expr.zOk, hne], by simp [Expr.zOk, hne], ?_⟩
      rw [Expr.zOk_instL]; exact hE.type hc
  | appDF _ _ ihf iha =>
      intro hΓ
      obtain ⟨hf, hf', hfa⟩ := ihf hΓ
      obtain ⟨ha, ha', _⟩ := iha hΓ
      simp only [Expr.zOk, Bool.and_eq_true] at hfa
      exact ⟨by simp [Expr.zOk, hf, ha], by simp [Expr.zOk, hf', ha'], Expr.zOk_inst ha _ 0 hfa.2⟩
  | lamDF _ _ ihA ihb =>
      intro hΓ
      obtain ⟨hA, hA', _⟩ := ihA hΓ
      obtain ⟨hb, hb', hB⟩ := ihb (by simp [List.all_cons, LocalDecl.zOk, hA, hΓ])
      exact ⟨by simp [Expr.zOk, hA, hb], by simp [Expr.zOk, hA', hb'], by simp [Expr.zOk, hA, hB]⟩
  | forallEDF _ _ ihA ihb =>
      intro hΓ
      obtain ⟨hA, hA', _⟩ := ihA hΓ
      obtain ⟨hb, hb', _⟩ := ihb (by simp [List.all_cons, LocalDecl.zOk, hA, hΓ])
      exact ⟨by simp [Expr.zOk, hA, hb], by simp [Expr.zOk, hA', hb'], rfl⟩
  | defeqDF _ _ ihAB ihe => intro hΓ; exact ⟨(ihe hΓ).1, (ihe hΓ).2.1, (ihAB hΓ).2.1⟩
  | beta _ _ ihe iha =>
      intro hΓ
      obtain ⟨ha, _, hA⟩ := iha hΓ
      obtain ⟨he, _, hB⟩ := ihe (by simp [List.all_cons, LocalDecl.zOk, hA, hΓ])
      exact ⟨by simp [Expr.zOk, hA, he, ha], Expr.zOk_inst ha _ 0 he, Expr.zOk_inst ha _ 0 hB⟩
  | eta _ ih =>
      intro hΓ
      obtain ⟨he, _, hP⟩ := ih hΓ
      simp only [Expr.zOk, Bool.and_eq_true] at hP
      exact ⟨by simp [Expr.zOk, Expr.zOk_liftN, hP.1, he], he, by simp [Expr.zOk, hP.1, hP.2]⟩
  | proofIrrel _ _ _ _ ih1 ih2 => intro hΓ; exact ⟨(ih1 hΓ).1, (ih2 hΓ).1, (ih1 hΓ).2.2⟩
  | delta hc _ hdv =>
      intro _
      have hne := hE.decl hc
      refine ⟨by simp [Expr.zOk, hne], ?_, ?_⟩
      · rw [Expr.zOk_instL]; exact hE.value hc hdv
      · rw [Expr.zOk_instL]; exact hE.type hc
  | extra hdf =>
      intro _
      obtain ⟨h1, h2, h3⟩ := heqs hdf
      exact ⟨by rw [Expr.zOk_instL]; exact h1, by rw [Expr.zOk_instL]; exact h2,
        by rw [Expr.zOk_instL]; exact h3⟩
  | bvarZeta _ hl => intro hΓ; exact ⟨rfl, (lookupVal_zOk hl hΓ).1, (lookupVal_zOk hl hΓ).2⟩
  | letDF _ _ _ _ ihA ihv ihb =>
      intro hΓ
      obtain ⟨hA, hA', _⟩ := ihA hΓ
      obtain ⟨hv, hv', _⟩ := ihv hΓ
      obtain ⟨hb, hb', hB⟩ := ihb (by simp [List.all_cons, LocalDecl.zOk, hA, hv, hΓ])
      exact ⟨by simp [Expr.zOk, hA, hv, hb], by simp [Expr.zOk, hA', hv', hb'],
        Expr.zOk_inst hv _ 0 hB⟩
  | zeta _ _ _ ihv ihb =>
      intro hΓ
      obtain ⟨hv, _, hA⟩ := ihv hΓ
      obtain ⟨hb, _, hB⟩ := ihb (by simp [List.all_cons, LocalDecl.zOk, hA, hv, hΓ])
      exact ⟨by simp [Expr.zOk, hA, hv, hb], Expr.zOk_inst hv _ 0 hb, Expr.zOk_inst hv _ 0 hB⟩
  | @natLitDF _ n _ _ _ _ => intro _; exact ⟨rfl, (hE.natLit n).1, (hE.natLit n).2⟩
  | @strLitDF _ s _ _ _ _ => intro _; exact ⟨rfl, (hE.strLit s).1, (hE.strLit s).2⟩
  | projDF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihs _ ihfield =>
      intro hΓ
      exact ⟨by simpa [Expr.zOk] using (ihs hΓ).1, by simpa [Expr.zOk] using (ihs hΓ).2.1,
        (ihfield hΓ).1⟩
  | projBeta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 =>
      intro hΓ
      exact ⟨(ih1 hΓ).1, (ih2 hΓ).1, (ih2 hΓ).2.2⟩
  | structEta _ _ _ _ _ _ _ _ _ ihe ihs =>
      intro hΓ
      exact ⟨(ihe hΓ).1, (ihs hΓ).1, (ihe hΓ).2.2⟩

/-! ### Control: with `S : Type`, `S.mk : D`, `D := Z → S` and `Z` undeclared, `Z` is never a
type in the context `s : S`, although the unfolding of `D` mentions it as a domain. -/

namespace ZControl

def kS : Name := `S
def kSmk : Name := `S.mk
def kD : Name := `D
def kZ : Name := `Z

def sInfo : ConstInfo := .inductInfo kS 0 (.sort (.succ .zero)) 0 0 0 [kS] [kSmk] false false false
def smkInfo : ConstInfo := .ctorInfo kSmk 0 (.const kD []) kS 0 0 1 false
def dVal : Expr := .forallE (.const kZ []) (.const kS [])
def dInfo : ConstInfo := .defnInfo kD 0 (.sort (.succ .zero)) dVal .safe

def env : Env := ((Env.empty.extend sInfo).extend smkInfo).extend dInfo

theorem env_lookup {c : Name} {ci : ConstInfo} (h : env.lookup c = some ci) :
    ci = sInfo ∨ ci = smkInfo ∨ ci = dInfo := by
  rcases Env.lookup_extend_cases h with rfl | h
  · exact .inr (.inr rfl)
  rcases Env.lookup_extend_cases h with rfl | h
  · exact .inr (.inl rfl)
  rcases Env.lookup_extend_cases h with rfl | h
  · exact .inl rfl
  · cases h

theorem zOkEnv : ZOkEnv kZ env where
  decl := by
    intro c ci h
    have hn : (env.lookup c).isSome := by rw [h]; rfl
    intro hc; subst hc
    simp [env, Env.extend, Env.empty, sInfo, smkInfo, dInfo, ConstInfo.name, kS, kSmk, kD, kZ] at hn
  type := by
    intro c ci h
    rcases env_lookup h with rfl | rfl | rfl <;>
      simp [sInfo, smkInfo, dInfo, ConstInfo.type, Expr.zOk, kS, kD, kZ]
  value := by
    intro c ci v h hv
    rcases env_lookup h with rfl | rfl | rfl <;>
      simp [sInfo, smkInfo, dInfo, ConstInfo.deltaValue?] at hv
    subst hv
    simp [dVal, Expr.zOk, Expr.isConstAt, kS, kZ]
  natLit n := by
    cases n <;> simp [natLitToConstructor, Expr.zOk, kZ, natZeroName, natSuccName, natName]
  strLit s := by
    have h : ∀ cs : List Char, (charListToConstructor cs).zOk kZ = true := by
      intro cs
      induction cs with
      | nil => simp [charListToConstructor, Expr.zOk, kZ, listNilName, charName]
      | cons c cs ih =>
        simp only [charListToConstructor, List.foldr_cons] at ih ⊢
        simp only [Expr.zOk, ih, Bool.and_true]
        simp [kZ, listConsName, charName, charOfNatName]
    simp only [strLitToConstructor, Expr.zOk, h, Bool.and_true]
    simp [kZ, stringOfListName, stringName]

/-- `Z` is typed at no sort in the context `s : S`. -/
theorem z_not_formed (ext : Bool) (pg : ProjGuardPolicy) (U : Nat) (v : VLevel) :
    ¬ TypedHasType ext pg env (fun _ => False) U .safe [.cdecl (.const kS [])] (.const kZ [])
      (.sort v) := by
  intro h
  have := (zOk_of_typedDefEq zOkEnv (fun h => h.elim) h (by simp [LocalDecl.zOk, Expr.zOk, kS, kZ])).1
  simp [Expr.zOk] at this

end ZControl

/-! ## 5. Structure eta: controls -/

namespace EtaControl

def kP : Name := `P2
def kPmk : Name := `P2.mk
def kB : Name := `B
def kIx : Name := `Ix
def kR : Name := `R

/-- `P2.mk : Prop → Prop → P2`. -/
def pmkTy : Expr := .forallE (.sort .zero) (.forallE (.sort .zero) (.const kP []))
def pInfo : ConstInfo := .inductInfo kP 0 (.sort (.succ .zero)) 0 0 0 [kP] [kPmk] false false false
def pmkInfo : ConstInfo := .ctorInfo kPmk 0 pmkTy kP 0 0 2 false
/-- Two constructors. -/
def bInfo : ConstInfo :=
  .inductInfo kB 0 (.sort (.succ .zero)) 0 0 0 [kB] [`B.t, `B.f] false false false
/-- One index. -/
def ixInfo : ConstInfo :=
  .inductInfo kIx 0 (.forallE (.sort .zero) (.sort (.succ .zero))) 0 1 0 [kIx] [`Ix.mk]
    false false false
/-- Recursive. -/
def rInfo : ConstInfo := .inductInfo kR 0 (.sort (.succ .zero)) 0 0 0 [kR] [`R.mk] true false false

def env : Env :=
  ((((Env.empty.extend rInfo).extend ixInfo).extend bInfo).extend pmkInfo).extend pInfo

theorem env_P : env.lookup kP = some pInfo := by
  simp [env, Env.extend, pInfo, ConstInfo.name]
theorem env_Pmk : env.lookup kPmk = some pmkInfo := by
  simp [env, Env.extend, pInfo, pmkInfo, ConstInfo.name, kP, kPmk]
theorem env_B : env.lookup kB = some bInfo := by
  simp [env, Env.extend, pInfo, pmkInfo, bInfo, ConstInfo.name, kP, kPmk, kB]
theorem env_Ix : env.lookup kIx = some ixInfo := by
  simp [env, Env.extend, pInfo, pmkInfo, bInfo, ixInfo, ConstInfo.name, kP, kPmk, kB, kIx]
theorem env_R : env.lookup kR = some rInfo := by
  simp [env, Env.extend, pInfo, pmkInfo, bInfo, ixInfo, rInfo, ConstInfo.name, kP, kPmk, kB, kIx,
      kR]

/-- **The record premise of `structEta`**: an inductive record with one constructor, no index
and the recursive flag off, whose type former and constructor have literal telescopes as their
declared types. It holds for `P2` (`∀ [], Sort 1` and `∀ [Prop, Prop], P2`) and fails for `B`
(two constructors), `Ix` (an index) and `R` (recursive). -/
theorem structEta_records :
    (env.lookup kP = some (.inductInfo kP 0 (Expr.forallTel [] (.sort (.succ .zero))) 0 0 0 [kP]
      [kPmk] false false false) ∧
      env.lookup kPmk = some (.ctorInfo kPmk 0 (Expr.forallTel [.sort .zero, .sort .zero]
        (.const kP [])) kP 0 0 2 false)) ∧
    (∀ U ty nP nN alls c isRefl u,
      env.lookup kB ≠ some (.inductInfo kB U ty nP 0 nN alls [c] false isRefl u)) ∧
    (∀ U ty nP nN alls c isRefl u,
      env.lookup kIx ≠ some (.inductInfo kIx U ty nP 0 nN alls [c] false isRefl u)) ∧
    (∀ U ty nP nN alls c isRefl u,
      env.lookup kR ≠ some (.inductInfo kR U ty nP 0 nN alls [c] false isRefl u)) := by
  refine ⟨⟨env_P, env_Pmk⟩, ?_, ?_, ?_⟩ <;> intro U ty nP nN alls c isRefl u h
  · rw [env_B] at h; simp [bInfo] at h
  · rw [env_Ix] at h; simp [ixInfo] at h
  · rw [env_R] at h; simp [rInfo] at h

/-- The context `x : P2`. -/
def Γx : List LocalDecl := [.cdecl (.const kP [])]

theorem typeP (pg : ProjGuardPolicy) (Γ : List LocalDecl) :
    TypedHasType true pg env (fun _ => False) 0 .safe Γ (.const kP []) (.sort (.succ .zero)) :=
  .constDF (ls := []) (ls' := []) env_P ⟨fun h => (by cases h), fun h => (by cases h)⟩
    (by decide) (fun _ h => by cases h) (fun _ h => by cases h) rfl .nil

theorem typePmk (pg : ProjGuardPolicy) (Γ : List LocalDecl) :
    TypedHasType true pg env (fun _ => False) 0 .safe Γ (.const kPmk []) pmkTy :=
  .constDF (ls := []) (ls' := []) env_Pmk ⟨fun h => (by cases h), fun h => (by cases h)⟩
    (by decide) (fun _ h => by cases h) (fun _ h => by cases h) rfl .nil

theorem typePmkTy (pg : ProjGuardPolicy) {Γ : List LocalDecl} :
    TypedDefEq true pg env (fun _ => False) 0 .safe Γ pmkTy pmkTy
      (.sort (.imax (.succ .zero) (.imax (.succ .zero) (.succ .zero)))) :=
  .forallEDF (.sortDF trivial trivial rfl) (.forallEDF (.sortDF trivial trivial rfl) (typeP pg _))

theorem prop_allowed (pg : ProjGuardPolicy) : projStructNeverProp pg (.succ .zero) :=
  SafetyControl.succ_zero_allowed pg

/-- `x.1 : Prop`. -/
theorem proj0 (pg : ProjGuardPolicy) :
    TypedHasType true pg env (fun _ => False) 0 .safe Γx (.proj kP 0 (.bvar 0)) (.sort .zero) :=
  TypedDefEq.projDF (ls := []) (params := []) (indices := [])
    (ΓT := []) (lT := .succ .zero) (ΔC := [.sort .zero, .sort .zero]) (BC := .const kP [])
    (fieldLvl := .succ .zero) (rTys := [pmkTy]) (stepDoms := []) (stepBodies := [])
    (finalBody := .forallE (.sort .zero) (.const kP []))
    rfl env_P env_Pmk rfl rfl (by decide) rfl rfl rfl rfl (fun _ h => by cases h) (by decide)
    (typeP pg _) (.bvar .zeroC) rfl rfl rfl rfl (fun k => k.elim0) (fun k => k.elim0)
    (fun k => k.elim0) rfl (.sortDF trivial trivial rfl) (Or.inl (prop_allowed pg))

/-- `x.2 : Prop`, past the first field. -/
theorem proj1 (pg : ProjGuardPolicy) :
    TypedHasType true pg env (fun _ => False) 0 .safe Γx (.proj kP 1 (.bvar 0)) (.sort .zero) := by
  refine TypedDefEq.projDF (ls := []) (params := []) (indices := [])
    (ΓT := []) (lT := .succ .zero) (ΔC := [.sort .zero, .sort .zero]) (BC := .const kP [])
    (fieldLvl := .succ .zero) (rTys := [pmkTy, .forallE (.sort .zero) (.const kP [])])
    (stepDoms := [.sort .zero]) (stepBodies := [.forallE (.sort .zero) (.const kP [])])
    (finalBody := .const kP [])
    rfl env_P env_Pmk rfl rfl (by decide) rfl rfl rfl rfl (fun _ h => by cases h) (by decide)
    (typeP pg _) (.bvar .zeroC) rfl rfl rfl rfl ?_ ?_ ?_ rfl (.sortDF trivial trivial rfl)
    (Or.inl (prop_allowed pg))
  · intro ⟨k, hk⟩
    match k, hk with
    | 0, _ => rfl
  · intro ⟨k, hk⟩
    match k, hk with
    | 0, _ => rfl
  · intro _ _ hnp _
    exact absurd (prop_allowed pg) hnp

/-- **Positive control: a pair is its constructor applied to its projections**,
`x ≡ P2.mk x.1 x.2 : P2` in the context `x : P2`, by `structEta`. -/
theorem eta_pair (pg : ProjGuardPolicy) :
    TypedDefEq true pg env (fun _ => False) 0 .safe Γx (.bvar 0)
      (.app (.app (.const kPmk []) (.proj kP 0 (.bvar 0))) (.proj kP 1 (.bvar 0))) (.const kP []) :=
  TypedDefEq.structEta (params := []) (nF := 2) (ls := []) (ΓT := []) (lT := .succ .zero)
    (ΔC := [.sort .zero, .sort .zero]) (BC := .const kP []) rfl env_P env_Pmk rfl rfl rfl rfl
    (.bvar .zeroC)
    (.appDF (A := .sort .zero) (B := .const kP [])
      (.appDF (A := .sort .zero) (B := .forallE (.sort .zero) (.const kP [])) (typePmk pg _)
        (proj0 pg))
      (proj1 pg))

/-- The context `P : Prop, Q : Prop`. -/
def Γpq : List LocalDecl := [.cdecl (.sort .zero), .cdecl (.sort .zero)]

/-- `P2.mk P Q : P2`. -/
theorem pair_typed (pg : ProjGuardPolicy) :
    TypedHasType true pg env (fun _ => False) 0 .safe Γpq
      (.app (.app (.const kPmk []) (.bvar 1)) (.bvar 0)) (.const kP []) :=
  .appDF (A := .sort .zero) (B := .const kP [])
    (.appDF (A := .sort .zero) (B := .forallE (.sort .zero) (.const kP [])) (typePmk pg _)
      (.bvar (.succ .zeroC)))
    (.bvar .zeroC)

/-- **`projBeta`, positive control:** `(P2.mk P Q).1 ≡ P : Prop`. -/
theorem projBeta_pair (pg : ProjGuardPolicy) :
    TypedDefEq true pg env (fun _ => False) 0 .safe Γpq
      (.proj kP 0 (.app (.app (.const kPmk []) (.bvar 1)) (.bvar 0))) (.bvar 1) (.sort .zero) :=
  TypedDefEq.projBeta (args := [.bvar 1, .bvar 0]) (ls := []) (ΓT := []) (lT := .succ .zero)
    (ΔC := [.sort .zero, .sort .zero]) (BC := .const kP [])
    (aTys := [pmkTy, .forallE (.sort .zero) (.const kP []), .const kP []])
    (aDoms := [.sort .zero, .sort .zero])
    (aBodies := [.forallE (.sort .zero) (.const kP []), .const kP []])
    rfl env_P env_Pmk rfl rfl rfl (by decide) rfl rfl rfl rfl rfl rfl
    (fun ⟨k, hk⟩ => match k, hk with
      | 0, _ => rfl
      | 1, _ => rfl
      | k + 2, hk => absurd hk (by omega))
    (fun ⟨k, hk⟩ => match k, hk with
      | 0, _ => rfl
      | 1, _ => rfl
      | k + 2, hk => absurd hk (by omega))
    (fun ⟨k, hk⟩ => match k, hk with
      | 0, _ => .bvar (.succ .zeroC)
      | 1, _ => .bvar .zeroC
      | k + 2, hk => absurd hk (by omega))
    (TypedDefEq.projDF (ls := []) (params := []) (indices := [])
      (ΓT := []) (lT := .succ .zero) (ΔC := [.sort .zero, .sort .zero]) (BC := .const kP [])
      (fieldLvl := .succ .zero) (rTys := [pmkTy]) (stepDoms := []) (stepBodies := [])
      (finalBody := .forallE (.sort .zero) (.const kP []))
      rfl env_P env_Pmk rfl rfl (by decide) rfl rfl rfl rfl (fun _ h => by cases h) (by decide)
      (typeP pg _) (pair_typed pg) rfl rfl rfl rfl (fun k => k.elim0) (fun k => k.elim0)
      (fun k => k.elim0) rfl (.sortDF trivial trivial rfl) (Or.inl (prop_allowed pg)))
    (.bvar (.succ .zeroC))

end EtaControl

end Mettapedia.Languages.Lean.Spec
