module

public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.Soundness

/-!
# Simply typed terms on the page

A simply typed term over the constants of an environment is written on the page once a closed term of the page is given
for each constant (`onPage`). Renaming and substitution on the page are those of the simply typed terms
(`onPage_weaken`, `onPage_instantiate`).

In a set of sequents with the core's inferences and those of equality, convertible terms are written as equal ones
(`converted`). When the set also has the definitions and the known theorems of the environment, it contains what a
simply typed logic of the environment has (`Stores.theory`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric (Constructor)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding (Sub liftSub bind weaken inst bind_var_eq_rename)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.Languages.Megalodon MathdataKernel
open Mettapedia.Logic.HOL (Ctx ClosedTerm weakenCtx Rename Subst instantiate rename_weakenCtx weakenCtx_const
  substConst substConst_weakenCtx)
open Mettapedia.Logic.HOL.EtaConversion (BetaEtaConv)
open GuardedPremises (Query Facts)
open FamilyFormation (Equality equation below forall_one forall_two)

variable {ks : List (Parametric.Scheme H Constructor)} {d : Nat} {environment : Environment}
  {B : Frame (Constructor.signature (Terms ks) (Params d))}

/-! ## Writing a term -/

/-- `forall p, p`. -/
def falsum {Γ : List (Srt d)} : T B Γ prop := All (a := prop) (.var .zero)

theorem bind_falsum {Γ Γ' : List (Srt d)} (σ : Sub (Ops B) Γ Γ') : bind σ (falsum : T B Γ prop) = falsum :=
  bind_All σ _

/-- A closed term of the page for each constant. -/
abbrev Written (B : Frame (Constructor.signature (Terms ks) (Params d))) (environment : Environment) :=
  ∀ a : Simple d, Constant environment a → T B [] (sort a)

/-- **A simply typed term on the page**, with a closed term for each constant. For the constructors of HOL that the page
does not have, which no reading contains, `forall p, p` is written. -/
def onPage (κ : Written B environment) : {Δ : Ctx (Fin d ⊕ Nat)} → {a : Simple d} → STerm environment Δ a →
    T B (Δ.map sort) (sort a)
  | _, _, .var v => .var (pvar v)
  | Δ, a, .const c => inContext (Δ.map sort) (κ a c)
  | _, _, .app s r => Ap (onPage κ s) (onPage κ r)
  | _, _, .lam s => Lam (onPage κ s)
  | _, _, .imp r s => Imp (onPage κ r) (onPage κ s)
  | _, _, .all s => All (onPage κ s)
  | _, _, .top | _, _, .bot | _, _, .and _ _ | _, _, .or _ _ | _, _, .not _ | _, _, .eq _ _ | _, _, .ex _ =>
      falsum

section
variable (κ : Written B environment) {Δ : Ctx (Fin d ⊕ Nat)} {a b : Simple d}

theorem onPage_rename (s : STerm environment Δ a) : ∀ {Δ' : Ctx (Fin d ⊕ Nat)}
    {r : Sub (Ops B) (Δ.map sort) (Δ'.map sort)} {ρ : Rename (Fin d ⊕ Nat) Δ Δ'},
      (∀ (a : Simple d) (v : HOL.Var Δ a), r (sort a) (pvar v) = .var (pvar (ρ v))) →
        onPage κ (HOL.rename ρ s) = bind r (onPage κ s) := by
  have lift : ∀ {Δ Δ' : Ctx (Fin d ⊕ Nat)} {r : Sub (Ops B) (Δ.map sort) (Δ'.map sort)}
      {ρ : Rename (Fin d ⊕ Nat) Δ Δ'},
      (∀ (a : Simple d) (v : HOL.Var Δ a), r (sort a) (pvar v) = .var (pvar (ρ v))) →
        ∀ (b a : Simple d) (v : HOL.Var (b :: Δ) a),
          liftSub r [sort b] (sort a) (pvar v) = .var (pvar (Rename.lift (σ := b) ρ v)) := by
    intro Δ Δ' r ρ h b a v
    cases v with
    | vz => rfl
    | vs v => exact congrArg (weaken (S := Ops B) (t := sort b)) (h a v)
  induction s with
  | var v => intro _ _ _ h; exact (h _ v).symm
  | const c => intro _ _ _ _; exact (bind_inContext _ _).symm
  | app s r ihs ihr => intro _ _ _ h; exact (congrArg₂ Ap (ihs h) (ihr h)).trans (bind_Ap _ _ _).symm
  | lam s ih => intro _ _ _ h; exact (congrArg Lam (ih (lift h _))).trans (bind_Lam _ _).symm
  | imp r s ihr ihs => intro _ _ _ h; exact (congrArg₂ Imp (ihr h) (ihs h)).trans (bind_Imp _ _ _).symm
  | all s ih => intro _ _ _ h; exact (congrArg All (ih (lift h _))).trans (bind_All _ _).symm
  | top | bot | and | or | not | eq | ex => intro _ _ _ _; exact (bind_falsum _).symm

theorem onPage_weaken (b : Simple d) (s : STerm environment Δ a) :
    onPage κ (HOL.weaken (σ := b) s) = weaken (S := Ops B) (t := sort b) (onPage κ s) :=
  (onPage_rename κ (Δ' := b :: Δ) (r := fun _ v => .var (.succ v)) s fun _ _ => rfl).trans
    (bind_var_eq_rename (S := Ops B) _ _)

/-- A closed term on the page, in a context. -/
theorem onPage_weakenCtx (Δ : Ctx (Fin d ⊕ Nat)) (s : ClosedTerm (Constant environment) a) :
    onPage κ (weakenCtx Δ s) = inContext (Δ.map sort) (onPage κ s) := by
  rw [← rename_weakenCtx (Γ' := []) (Δ' := Δ) (fun {_} v => nomatch v) s]
  exact onPage_rename κ (Δ := []) s fun _ v => nomatch v

theorem onPage_subst (s : STerm environment Δ a) : ∀ {Δ' : Ctx (Fin d ⊕ Nat)}
    {σ : Sub (Ops B) (Δ.map sort) (Δ'.map sort)} {θ : Subst (Constant environment) Δ Δ'},
      (∀ (a : Simple d) (v : HOL.Var Δ a), σ (sort a) (pvar v) = onPage κ (θ v)) →
        onPage κ (HOL.subst θ s) = bind σ (onPage κ s) := by
  have lift : ∀ {Δ Δ' : Ctx (Fin d ⊕ Nat)} {σ : Sub (Ops B) (Δ.map sort) (Δ'.map sort)}
      {θ : Subst (Constant environment) Δ Δ'},
      (∀ (a : Simple d) (v : HOL.Var Δ a), σ (sort a) (pvar v) = onPage κ (θ v)) →
        ∀ (b a : Simple d) (v : HOL.Var (b :: Δ) a),
          liftSub σ [sort b] (sort a) (pvar v) = onPage κ (Subst.lift (σ := b) θ v) := by
    intro Δ Δ' σ θ h b a v
    cases v with
    | vz => rfl
    | vs v => exact (congrArg (weaken (S := Ops B) (t := sort b)) (h a v)).trans (onPage_weaken κ b (θ v)).symm
  induction s with
  | var v => intro _ _ _ h; exact (h _ v).symm
  | const c => intro _ _ _ _; exact (bind_inContext _ _).symm
  | app s r ihs ihr => intro _ _ _ h; exact (congrArg₂ Ap (ihs h) (ihr h)).trans (bind_Ap _ _ _).symm
  | lam s ih => intro _ _ _ h; exact (congrArg Lam (ih (lift h _))).trans (bind_Lam _ _).symm
  | imp r s ihr ihs => intro _ _ _ h; exact (congrArg₂ Imp (ihr h) (ihs h)).trans (bind_Imp _ _ _).symm
  | all s ih => intro _ _ _ h; exact (congrArg All (ih (lift h _))).trans (bind_All _ _).symm
  | top | bot | and | or | not | eq | ex => intro _ _ _ _; exact (bind_falsum _).symm

/-- **An instance of a term on the page.** -/
theorem onPage_instantiate (u : STerm environment Δ b) (s : STerm environment (b :: Δ) a) :
    onPage κ (instantiate u s) = inst (S := Ops B) (onPage κ s) (onPage κ u) :=
  onPage_subst κ (Δ := b :: Δ) s fun a v => by
    cases v with
    | vz => rfl
    | vs v => rfl
end

/-! ## Equality on the page -/

/-- The equation between two terms is in the set, under all hypotheses. -/
def Same (D : Query Judged B → Prop) {Γ : List (Srt d)} {s : Srt d} (t t' : T B Γ s) : Prop :=
  ∀ hs : Facts Judged B Γ, D ⟨Γ, hs, equation (js := judgments) t t'⟩

section
variable {D : Query Judged B → Prop}

namespace Same
variable (equality : Equality (js := judgments) D) {Γ : List (Srt d)} {a b : Srt d}
include equality

theorem refl (t : T B Γ a) : Same D t t := fun hs => equality.refl hs _

theorem symm {t t' : T B Γ a} (h : Same D t t') : Same D t' t := fun hs => equality.symm (h hs)

theorem trans {t t' t'' : T B Γ a} (h : Same D t t') (k : Same D t' t'') : Same D t t'' :=
  fun hs => equality.trans (h hs) (k hs)

theorem ap {f f' : T B Γ (fn a b)} {x x' : T B Γ a} (h : Same D f f') (k : Same D x x') : Same D (Ap f x) (Ap f' x') :=
  fun hs => Ap_equal equality (h hs) (k hs)

theorem lam {t t' : T B (a :: Γ) b} (h : Same D t t') : Same D (Lam t) (Lam t') :=
  fun hs => Lam_equal equality (h (below a hs))

theorem imp {p p' q q' : T B Γ prop} (h : Same D p p') (k : Same D q q') : Same D (Imp p q) (Imp p' q') := fun hs =>
  equality.congr (.inl ⟨.declared ⟨.inl ⟨2, core_lt (by decide)⟩, sortsAt [] [] rfl⟩, rfl⟩)
    (kernel! forall_two.mpr ⟨unweakened (h hs), unweakened (k hs)⟩)

theorem all {p p' : T B (a :: Γ) prop} (h : Same D p p') : Same D (All p) (All p') := fun hs =>
  equality.congr (.inl ⟨.declared ⟨.inl ⟨3, core_lt (by decide)⟩, sortsAt ["A"] [a] rfl⟩, rfl⟩)
    (kernel! forall_one.mpr (h (below a hs)))
end Same

variable (closed : Closed D) (equality : Equality (js := judgments) D) (κ : Written B environment)
  {Δ : Ctx (Fin d ⊕ Nat)} {a : Simple d}
include closed equality

theorem beta_same {s s' : STerm environment Δ a} (step : HOL.ContextualTrinity.BetaStep s s') :
    Same D (onPage κ s) (onPage κ s') := by
  induction step with
  | beta body argument =>
      intro hs
      rw [onPage_instantiate]
      exact closed.beta hs (onPage κ body) (onPage κ argument)
  | appFun _ _ ih => exact .ap equality ih (.refl equality _)
  | appArg _ _ ih => exact .ap equality (.refl equality _) ih
  | lam _ ih => exact .lam equality ih
  | impLeft _ _ ih => exact .imp equality ih (.refl equality _)
  | impRight _ _ ih => exact .imp equality (.refl equality _) ih
  | all _ ih => exact .all equality ih
  | andLeft | andRight | orLeft | orRight | not | eqLeft | eqRight | ex => exact .refl equality _

theorem eta_same {s s' : STerm environment Δ a} (step : HOL.EtaConversion.EtaStep s s') :
    Same D (onPage κ s) (onPage κ s') := by
  induction step with
  | eta function =>
      intro hs
      have same := onPage_weaken κ _ function ▸ closed.eta hs (onPage κ function)
      exact same
  | appFun _ _ ih => exact .ap equality ih (.refl equality _)
  | appArg _ _ ih => exact .ap equality (.refl equality _) ih
  | lam _ ih => exact .lam equality ih
  | impLeft _ _ ih => exact .imp equality ih (.refl equality _)
  | impRight _ _ ih => exact .imp equality (.refl equality _) ih
  | all _ ih => exact .all equality ih
  | andLeft | andRight | orLeft | orRight | not | eqLeft | eqRight | ex => exact .refl equality _

/-- **Convertible terms are written as equal ones.** -/
theorem converted {s s' : STerm environment Δ a} (conv : BetaEtaConv s s') : Same D (onPage κ s) (onPage κ s') := by
  induction conv with
  | rel _ _ step =>
      rcases step with ⟨⟨step⟩⟩ | step
      · exact beta_same closed equality κ step
      · exact eta_same closed equality κ step
  | refl => exact .refl equality _
  | symm _ _ _ ih => exact .symm equality ih
  | trans _ _ _ _ _ one two => exact .trans equality one two
end

/-! ## What the environment stores -/

/-- A set of sequents with the core's inferences and those of equality that also has the definitions and the known
theorems of the environment, as they are written on the page. -/
structure Stores (environment : Environment) (D : Query Judged B → Prop) (κ : Written B environment) : Prop where
  closed : Closed D
  equality : Equality (js := judgments) D
  definition {a : Simple d} (c : Constant environment a) {t : Tm} {r : ClosedTerm (Constant environment) a}
    (Δ : Ctx (Fin d ⊕ Nat)) : c.head.body? environment = some t → Reads environment [] (c.types.map some) t r →
      Same D (onPage κ (.const c : STerm environment Δ a)) (onPage κ (weakenCtx Δ r))
  known {h : Name} {q : Tm} {σ : List (Simple d)} {s : ClosedTerm (Constant environment) .prop}
    (Δ : Ctx (Fin d ⊕ Nat)) (hs : Facts Judged B (Δ.map sort)) :
      environment.lookupKnown? h = some (typeAlls σ.length q) → Reads environment σ [] q s →
        D ⟨Δ.map sort, hs, «theorem» (onPage κ (weakenCtx Δ s))⟩

namespace Stores
variable {D : Query Judged B → Prop} {κ : Written B environment}
  {Δ : Ctx (Fin d ⊕ Nat)} {a : Simple d} (stores : Stores environment D κ)
include stores

/-- When every constant is equal to what replaces it, so is every term. -/
theorem replaced (f : ∀ {b : Simple d}, Constant environment b → ClosedTerm (Constant environment) b)
    (constants : ∀ {b : Simple d} (c : Constant environment b) (Δ : Ctx (Fin d ⊕ Nat)),
      Same D (onPage κ (.const c : STerm environment Δ b)) (onPage κ (weakenCtx Δ (f c))))
    (s : STerm environment Δ a) : Same D (onPage κ s) (onPage κ (substConst f s)) := by
  induction s with
  | var => exact .refl stores.equality _
  | const c => exact constants c _
  | app _ _ one two => exact .ap stores.equality one two
  | lam _ ih => exact .lam stores.equality ih
  | imp _ _ one two => exact .imp stores.equality one two
  | all _ ih => exact .all stores.equality ih
  | top | bot | and | or | not | eq | ex => exact .refl stores.equality _

theorem unfolded (checked : Checked environment) : ∀ (k : Nat) {b : Simple d} (c : Constant environment b)
    (Δ : Ctx (Fin d ⊕ Nat)),
      Same D (onPage κ (.const c : STerm environment Δ b)) (onPage κ (weakenCtx Δ (unfold k c)))
  | 0, b, c, Δ => by rw [unfold, weakenCtx_const]; exact .refl stores.equality _
  | k + 1, b, c, Δ => by
    cases body : c.head.body? environment with
    | none => rw [unfold_none (Constant.definition_none body), weakenCtx_const]; exact .refl stores.equality _
    | some t =>
      obtain ⟨r, reads⟩ := Constant.exists_definition checked c body
      rw [unfold_some (Constant.definition_eq body reads), ← substConst_weakenCtx]
      exact .trans stores.equality (stores.definition c Δ body reads) (stores.replaced (fun {_} c => unfold k c)
        (fun c Δ => unfolded checked k c Δ) (weakenCtx Δ r))

/-- **A term is equal on the page to the term with all defined constants replaced.** -/
theorem expanded (checked : Checked environment) (s : STerm environment Δ a) :
    Same D (onPage κ s) (onPage κ (expand s)) :=
  stores.replaced _ (fun c Δ => stores.unfolded checked _ c Δ) s

/-- **Terms with convertible expansions are equal on the page.** -/
theorem same (checked : Checked environment) {s s' : STerm environment Δ a}
    (conv : BetaEtaConv (expand s) (expand s')) : Same D (onPage κ s) (onPage κ s') :=
  .trans stores.equality (stores.expanded checked s) (.trans stores.equality
    (converted stores.closed stores.equality κ conv) (.symm stores.equality (stores.expanded checked s')))

/-- **The sequents of the page are a simply typed logic of the environment**: those between terms as they are
written. -/
theorem theory (checked : Checked environment) : Theory environment fun Δ hs s =>
    D ⟨Δ.map sort, (hs.map (onPage κ)).map «theorem», «theorem» (onPage κ s)⟩ where
  hypothesis mem := stores.closed.hypothesis (List.mem_map_of_mem (List.mem_map_of_mem mem))
  conversion _ h conv := stores.closed.conversion _ _ _ h (stores.same checked conv _)
  proofLam _ h := stores.closed.proofLam _ _ _ h
  proofApp h h' := stores.closed.proofApp _ _ _ h h'
  termLam {Δ hs a s} h := by
    have same : (hs.map HOL.weaken).map (onPage κ) = (hs.map (onPage κ)).map (weaken (S := Ops B) (t := sort a)) := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun p _ => onPage_weaken κ a p
    refine stores.closed.termLam _ _
      (Eq.mp (congrArg (fun hs => D ⟨sort a :: Δ.map sort, hs, «theorem» (onPage κ s)⟩) ?_) h)
    exact (congrArg (List.map «theorem») same).trans (weaken_theorems [sort a] (hs.map (onPage κ))).symm
  termApp {Δ hs a s r} _ h :=
    (congrArg (fun p => D ⟨Δ.map sort, (hs.map (onPage κ)).map «theorem», «theorem» p⟩)
      (onPage_instantiate κ r s)).mpr (stores.closed.termApp _ _ (onPage κ r) h)
  known {Δ hs _ _ _ s} found reads := stores.known Δ _ found reads
end Stores

end Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
