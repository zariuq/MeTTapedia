module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.PatternTelescopes
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.ContextualSubstitutionEquality
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.InductiveConsequences
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.WrittenTelescope

/-!
# Dependent constructor fields

A nonempty telescope of stored fields determines a closed type in
the preceding library. Its values are nested dependent pairs. Each
new domain is evaluated at the projections of the preceding fields.
All operations commute with substitution in the surrounding context.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.DependentFields

variable {H : Type} {n m k : ℕ} {R : Rules H} {u : H}

def pack : (n : ℕ) → Sub H (n+1) m → Tm H m
  | 0, σ => σ 0
  | n+1, σ => .pair (pack n (tailSub σ)) (σ 0)

def project : (n : ℕ) → Tm H m → Sub H (n+1) m
  | 0, x => fun _ => x
  | n+1, x => consSub (.snd x) (project n (.fst x))

def fibre (A : Tm H (n+1)) : Tm H (m+1) :=
  subst (project n (.var 0)) A

def code : {n : ℕ} → Ctx H (n+1) → Tm H 0
  | 0, .snoc .nil A => A
  | _+1, .snoc Γ A => .sigma (code Γ) (fibre A)

theorem subst_pack (τ : Sub H m k) (σ : Sub H (n+1) m) :
    subst τ (pack n σ) = pack n (subComp τ σ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pack,subst,ih,pack]
    rfl

theorem project_subst (τ : Sub H m k) (x : Tm H m) :
    subComp τ (project n x) = project n (subst τ x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [project,project,← show subst τ (.fst x) = .fst (subst τ x) from rfl,← ih]
    funext j
    refine Fin.cases ?_ (fun _ => ?_) j <;> rfl

theorem open_fibre (A : Tm H (n+1)) (x : Tm H m) :
    inst0 x (fibre A) = subst (project n x) A := by
  rw [inst0,fibre,subst_subComp,project_subst]
  rfl

theorem code_step (Γ : Ctx H (n+1)) (A : Tm H (n+1)) :
    liftClosed (n := m) (code (.snoc Γ A)) = .sigma (liftClosed (code Γ)) (fibre A) := by
  let τ : Sub H 0 m := Fin.elim0
  rw [← subst_closed τ,code,subst,subst_closed]
  unfold fibre
  rw [subst_subComp,project_subst]
  rfl

variable {Γ : Ctx H (n+1)} {Δ : Ctx H m} {x y : Tm H m}
    {σ τ : Sub H (n+1) m}

theorem project_typed (h : Typed R Δ x (liftClosed (code Γ))) :
    SubstMor R Γ Δ (project n x) := by
  induction n generalizing x with
  | zero =>
    cases Γ with
    | snoc prior A =>
      cases prior
      intro i
      have zero : i = 0 := by omega
      rw [zero,Ctx.lookup_snoc_zero,subst_rename_wk,subst_closed]
      exact h
  | succ n ih =>
    cases Γ with
    | snoc Γ A =>
      rw [code_step] at h
      rw [project]
      refine TypedEquality.SubstMor.cons (ih (.fstElim h)) A ?_
      rw [← open_fibre]
      exact .sndElim h

theorem project_equal (h : Typed R Δ x (liftClosed (code Γ)))
    (e : Equal R Δ x y (liftClosed (code Γ))) : SubstEq R Γ Δ (project n x) (project n y) := by
  induction n generalizing x y with
  | zero =>
    cases Γ with
    | snoc prior A =>
      cases prior
      refine ⟨project_typed h,?_⟩
      intro i
      have zero : i = 0 := by omega
      rw [zero,Ctx.lookup_snoc_zero,subst_rename_wk,subst_closed]
      exact e
  | succ n ih =>
    cases Γ with
    | snoc Γ A =>
      rw [code_step] at h e
      rw [project,project]
      apply SubstEq.cons (ih (.fstElim h) (.fstCong e)) A <;> rw [← open_fibre]
      · exact .sndElim h
      · exact .sndCong e

theorem earlier {Γ : Ctx H n} {A : Tm H n} {ρ η : Sub H (n+1) m}
    (h : SubstEq R (.snoc Γ A) Δ ρ η) : SubstEq R Γ Δ (tailSub ρ) (tailSub η) := by
  refine ⟨SubstMor.tail h.1,?_⟩
  intro i
  have eq := h.2 i.succ
  rwa [Ctx.lookup_snoc_succ,subst_rename_wk] at eq

theorem ext (h : Typed R Δ x (liftClosed (code Γ))) (g : Typed R Δ y (liftClosed (code Γ)))
    (e : SubstEq R Γ Δ (project n x) (project n y)) :
    Equal R Δ x y (liftClosed (code Γ)) := by
  induction n generalizing x y with
  | zero =>
    cases Γ with
    | snoc prior A =>
      cases prior
      have eq := e.2 0
      rwa [Ctx.lookup_snoc_zero,subst_rename_wk,subst_closed] at eq
  | succ n ih =>
    cases Γ with
    | snoc Γ A =>
      rw [code_step] at h g ⊢
      refine .etaSigma h g (ih (.fstElim h) (.fstElim g) (earlier e)) ?_
      have eq := e.2 0
      rw [Ctx.lookup_snoc_zero,subst_rename_wk] at eq
      rw [open_fibre]
      exact eq

/-- The selected universe is closed under dependent sums. Its join
can have a different written level from the chosen bound. -/
structure SumLevel (R : Rules H) (u : H) : Prop where
  level : R.isUniverse u
  join : ∃ w, R.join u u w ∧ R.cumulative w u

inductive Small (R : Rules H) (u : H) : {n : ℕ} → Ctx H n → Prop where
  | nil : Small R u .nil
  | snoc {n : ℕ} {Γ : Ctx H n} {A : Tm H n} :
      Small R u Γ → Typed R Γ A (.head u) → Small R u (.snoc Γ A)

theorem Small.formed {Θ : Ctx H k} (h : Small R u Θ) (hu : R.isUniverse u) :
    CtxFormed R Θ := by
  induction h with
  | nil => exact .nil
  | snoc _ ty ih => exact .snoc ih ⟨_,hu,ty⟩

theorem Small.mono {S : Rules H} {Θ : Ctx H k} (sub : RulesSub R S) (h : Small R u Θ) :
    Small S u Θ := by
  induction h with
  | nil => exact .nil
  | snoc _ ty ih => exact .snoc ih (Derivable.mono sub ty)

theorem code_typed (level : SumLevel R u) (small : Small R u Γ) :
    Typed R .nil (code Γ) (.head u) := by
  induction n with
  | zero =>
    cases small with
    | snoc parent ty =>
      cases parent
      exact ty
  | succ n ih =>
    cases small with
    | @snoc _ Θ A prev ty =>
      have arg : Typed R (.snoc .nil (code Θ)) (.var 0) (liftClosed (code Θ)) := by
        have eq : (wk : Ren 0 1) = Fin.elim0 := funext fun i => Fin.elim0 i
        simpa only [liftClosed,← eq,Ctx.lookup_snoc_zero] using
          (Derivable.var (R := R) (Γ := .snoc .nil (code Θ)) 0)
      have body : Typed R (.snoc .nil (code Θ)) (fibre A) (.head u) :=
        ty.substitute (project_typed arg)
      obtain ⟨_,join,cumul⟩ := level.join
      exact .cumul (.sigmaForm (ih prev) level.level body level.level join) cumul

/-- Pairing arguments requires conversion at the instantiated domain.
The second component has the original domain, whereas the sigma rule
asks for it at projections of the already paired prefix. -/
theorem pack_beta (level : SumLevel R u) (small : Small R u Γ) (args : SubstMor R Γ Δ σ) :
    Typed R Δ (pack n σ) (liftClosed (code Γ)) ∧ SubstEq R Γ Δ σ (project n (pack n σ)) := by
  induction n with
  | zero =>
    cases small with
    | snoc parent ty =>
      cases parent
      have same : project 0 (pack 0 σ) = σ := by
        funext i
        have e : i = 0 := by omega
        subst i
        rfl
      rw [same]
      refine ⟨?_,SubstEq.reflexive args⟩
      have head := SubstMor.head args
      rwa [subst_closed] at head
  | succ n ih =>
    have pairType := Typed.liftClosed (Δ := Δ) (code_typed level small)
    cases small with
    | @snoc _ Θ A prev ty =>
      rw [code_step] at pairType ⊢
      obtain ⟨hp,beta⟩ := ih prev (SubstMor.tail args)
      have move : TypeEq R Δ (subst (tailSub σ) A) (inst0 (pack n (tailSub σ)) (fibre A)) := by
        rw [open_fibre]
        exact ⟨u,level.level,ty.functional beta⟩
      have h := Typed.convType (SubstMor.head args) move
      have pair := Derivable.pairIntro pairType level.level hp h
      have first := Derivable.betaFst pairType level.level hp h
      have second := Derivable.betaSnd pairType level.level hp h
      refine ⟨pair,?_⟩
      have back := project_equal hp first.symm
      have fields := beta.transitive (prev.formed level.level) back
      have result := fields.cons A (SubstMor.head args) (Equal.convType second.symm move.symm)
      rw [consSub_tailSub] at result
      exact result

theorem pack_eta (level : SumLevel R u) (small : Small R u Γ)
    (h : Typed R Δ x (liftClosed (code Γ))) :
    Equal R Δ x (pack n (project n x)) (liftClosed (code Γ)) := by
  obtain ⟨ok,eq⟩ := pack_beta level small (project_typed h)
  exact ext h ok eq

/-- Equality of dependent payloads preserves and reflects every field,
including the type at which each later field is compared. -/
theorem pack_iff (level : SumLevel R u) (small : Small R u Γ)
    (a : SubstMor R Γ Δ σ) (b : SubstMor R Γ Δ τ) :
    Equal R Δ (pack n σ) (pack n τ) (liftClosed (code Γ)) ↔ SubstEq R Γ Δ σ τ := by
  obtain ⟨l,le⟩ := pack_beta level small a
  obtain ⟨r,re⟩ := pack_beta level small b
  have wf := small.formed level.level
  constructor
  · intro eq
    exact (le.transitive wf (project_equal l eq)).transitive wf (re.symmetric wf (project_typed r))
  · intro eq
    exact ext l r ((le.symmetric wf (project_typed l)).transitive wf (eq.transitive wf re))

/-! ## Branches with an arbitrary outer context -/

open TelescopeAbstraction (applyClosed)

/-- The older slots are the parameters of the method. The more recent
ones are the actual fields, in their original order. -/
def older (m : ℕ) : (n : ℕ) → Sub H m (m+n)
  | 0 => ids
  | n+1 => fun i => rename wk (older m n i)

def recent (m : ℕ) : (n : ℕ) → Sub H n (m+n)
  | 0 => Fin.elim0
  | n+1 => liftSub (recent m n)

def mix (ρ : Sub H k m) : {n : ℕ} → Sub H n m → Sub H (k+n) m
  | 0, _ => ρ
  | _+1, σ => consSub (σ 0) (mix ρ (tailSub σ))

theorem mix_older {σ : Sub H n m} {ρ : Sub H k m} :
    subComp (mix ρ σ) (older k n) = ρ := by
  induction n with
  | zero => exact subComp_ids_right ρ
  | succ n ih =>
    funext j
    change subst (consSub (σ 0) (mix ρ (tailSub σ))) (rename wk (older k n j)) = _
    rw [subst_consSub_rename_wk]
    exact congrFun (ih (σ := tailSub σ)) j

theorem mix_recent {σ : Sub H n m} {ρ : Sub H k m} :
    subComp (mix ρ σ) (recent k n) = σ := by
  induction n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · rfl
    · change subst (consSub (σ 0) (mix ρ (tailSub σ))) (rename wk (recent k n i)) = _
      rw [subst_consSub_rename_wk]
      exact congrFun (ih (σ := tailSub σ)) i

def products : {n : ℕ} → Ctx H n → Tm H (m+n) → Tm H m
  | _, .nil, B => B
  | _, .snoc Γ A, B => products Γ (.pi (subst (recent m _) A) B)

variable {Ω : Ctx H k} {ρ : Sub H k m} {f : Tm H k}

theorem apply_fields (env : SubstMor R Ω Δ ρ) {n : ℕ} {Θ : Ctx H n}
    {σ τ : Sub H n m} {B : Tm H (k+n)} (args : SubstEq R Θ Δ σ τ)
    (fn : Typed R Ω f (products Θ B)) :
    Typed R Δ (applyClosed Θ σ (subst ρ f)) (subst (mix ρ σ) B) ∧
    Equal R Δ (applyClosed Θ σ (subst ρ f)) (applyClosed Θ τ (subst ρ f)) (subst (mix ρ σ) B) := by
  induction Θ with
  | nil => exact ⟨fn.substitute env,.refl (fn.substitute env)⟩
  | @snoc j Θ A ih =>
    obtain ⟨typed,same⟩ := ih (B := .pi (subst (recent k j) A) B) (earlier args) fn
    simp only [subst,subst_subComp,mix_recent] at typed same
    have e := args.2 0
    rw [Ctx.lookup_snoc_zero,subst_rename_wk] at e
    have first := Derivable.appElim typed (SubstMor.head args.1)
    have last := Derivable.appCong same e
    rw [inst0_subst_liftSub] at first last
    exact ⟨first,last⟩

/-- Curried arguments present exactly the method type obtained by
supplying their dependent tuple to the one-field signature. -/
def curried (Γ : Ctx H (n+1)) (B : Tm H (k+1)) : Tm H k :=
  products Γ (subst (consSub (pack n (recent k (n+1))) (older k (n+1))) B)

theorem under_recent (σ : Sub H k m) (n : ℕ) :
    subComp (liftSubN σ n) (recent k n) = recent m n := by
  induction n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    funext j
    refine Fin.cases rfl (fun i => ?_) j
    change subst (liftSub (liftSubN σ n)) (rename wk (recent k n i)) = rename wk (recent m n i)
    rw [subst_liftSub_wk]
    exact congrArg (rename wk) (congrFun ih i)

theorem under_older (σ : Sub H k m) (n : ℕ) :
    subComp (liftSubN σ n) (older k n) = subComp (older m n) σ := by
  induction n with
  | zero => exact (subComp_ids_right σ).trans (subComp_ids_left σ).symm
  | succ n ih =>
    funext i
    change subst (liftSub (liftSubN σ n)) (rename wk (older k n i)) =
      subst (fun j => rename wk (older m n j)) (σ i)
    rw [subst_liftSub_wk]
    exact (congrArg (rename wk) (congrFun ih i)).trans (rename_subst wk (older m n) (σ i))

theorem subst_products (σ : Sub H k m) (Θ : Ctx H n) (B : Tm H (k+n)) :
    subst σ (products Θ B) = products Θ (subst (liftSubN σ n) B) := by
  induction Θ with
  | nil => rfl
  | @snoc j Θ A ih =>
    rw [products,ih,subst,subst_subComp,under_recent]
    rfl

theorem subst_curried (σ : Sub H k m) (Θ : Ctx H (n+1)) (B : Tm H (k+1)) :
    subst σ (curried Θ B) = curried Θ (subst (liftSub σ) B) := by
  unfold curried
  rw [subst_products,subst_subComp,subst_subComp,subComp_consSub,subst_pack,under_recent,under_older]
  congr 2
  funext j
  refine Fin.cases rfl (fun i => ?_) j
  change subst (older m (n+1)) (σ i) =
    subst (consSub _ (older m (n+1))) (rename wk (σ i))
  rw [subst_consSub_rename_wk]

theorem apply_curried (env : SubstMor R Ω Δ ρ) {B : Tm H (k+1)}
    (args : SubstEq R Γ Δ σ τ) (fn : Typed R Ω f (curried Γ B)) :
    Typed R Δ (applyClosed Γ σ (subst ρ f)) (subst (consSub (pack n σ) ρ) B) ∧
    Equal R Δ (applyClosed Γ σ (subst ρ f)) (applyClosed Γ τ (subst ρ f))
      (subst (consSub (pack n σ) ρ) B) := by
  have result := apply_fields env args (B := subst
    (consSub (pack n (recent k (n+1))) (older k (n+1))) B) fn
  rwa [subst_subComp,subComp_consSub,subst_pack,mix_older,mix_recent] at result

def adaptBody (Γ : Ctx H (n+1)) (f : Tm H m) : Tm H (m+1) :=
  applyClosed Γ (project n (.var 0)) (rename wk f)

def adapt (Γ : Ctx H (n+1)) (f : Tm H m) : Tm H m := .lam (adaptBody Γ f)

theorem adapt_at (Γ : Ctx H (n+1)) (f a : Tm H m) :
    inst0 a (adaptBody Γ f) = applyClosed Γ (project n a) f := by
  unfold inst0 adaptBody
  rw [TelescopeAbstraction.applyClosed_subst]
  change applyClosed Γ (subComp (subst0 a) (project n (.var 0))) (subst (consSub a ids) (rename wk f)) = _
  rw [project_subst,subst_consSub_rename_wk,subst_ids]
  rfl

theorem projection_ok {D : Tm H m} : SubstMor R Δ (.snoc Δ D) projection := by
  intro i
  have h := Derivable.var (R := R) (Γ := .snoc Δ D) i.succ
  rw [Ctx.lookup_snoc_succ,← subst_projection] at h
  exact h

variable {g : Tm H m} {B : Tm H (m+1)}

/-- The domain of the branch may mention the entire constructor.
The eta law transports the result at the reassembled tuple back to
the result at the actual argument of the eliminator. -/
theorem adapt_body (level : SumLevel R u) (small : Small R u Γ)
    (formed : IsType R Δ (.pi (liftClosed (code Γ)) B))
    (ok : Typed R Δ g (curried Γ B)) :
    Typed R (.snoc Δ (liftClosed (code Γ))) (adaptBody Γ g) B := by
  let D : Tm H m := liftClosed (code Γ)
  have projectD : SubstMor R Δ (.snoc Δ D) projection := projection_ok
  have var : Typed R (.snoc Δ D) (.var 0) (liftClosed (code Γ)) := by
    have d := Derivable.var (R := R) (Γ := .snoc Δ D) 0
    rw [Ctx.lookup_snoc_zero,← subst_projection] at d
    unfold D at d
    rwa [subst_liftClosed] at d
  have args := project_typed var
  have checked := (apply_curried projectD (SubstEq.reflexive args) ok).1
  rw [subst_projection] at checked
  have eta := pack_eta level small var
  have hvar : Typed R (.snoc Δ D) (.var 0) (subst projection D) := by
    unfold D
    rw [subst_liftClosed]
    exact var
  have same := (SubstEq.reflexive projectD).cons D hvar
    (second := pack n (project n (.var 0))) (by
      change Equal _ _ _ _ (subst projection (liftClosed (code Γ)))
      rw [subst_liftClosed]
      exact eta)
  rw [show consSub (.var 0) (projection : Sub H m (m+1)) = ids from consSub_eta ids] at same
  obtain ⟨v,hv,domain⟩ := formed.pi_parts.2
  have move := domain.functional same
  rw [subst_ids] at move
  exact .conv checked move.symm hv

theorem adapt_typed (level : SumLevel R u) (small : Small R u Γ)
    (formed : IsType R Δ (.pi (liftClosed (code Γ)) B))
    (ok : Typed R Δ g (curried Γ B)) :
    Typed R Δ (adapt Γ g) (.pi (liftClosed (code Γ)) B) := by
  obtain ⟨_,hu,ty⟩ := formed
  exact .lamIntro ty hu (adapt_body level small ⟨_,hu,ty⟩ ok)

/-- A curried branch supplied with the caller's fields agrees, at
the dependent result type, with the branch on their single package. -/
theorem adapt_beta (level : SumLevel R u) (small : Small R u Γ)
    (formed : IsType R Δ (.pi (liftClosed (code Γ)) B))
    (ok : Typed R Δ g (curried Γ B)) (args : SubstMor R Γ Δ σ) :
    Equal R Δ (.app (adapt Γ g) (pack n σ)) (applyClosed Γ σ g) (inst0 (pack n σ) B) := by
  obtain ⟨packed,same⟩ := pack_beta level small args
  have body := adapt_body level small formed ok
  obtain ⟨_,hu,ty⟩ := formed
  have step := Derivable.betaPi ty hu body packed
  rw [adapt_at] at step
  have transport := (apply_curried (SubstMor.identity Δ) same ok).2
  rw [subst_ids] at transport
  exact .trans step transport.symm

/-! ## The other fields and recursive hypotheses -/

variable {T c : DeclName} {p a b : Tm H m}

private theorem under_fields {fs : List (Field H)} {xs : List (Tm H m)}
    (args : List.Forall₂ (fun f x => Typed R Δ x (liftClosed (Field.type T f))) fs xs)
    {done children : List (Tm H m)}
    (eq : Equal R Δ a b (caseFields T c fs p done children)) :
    Equal R Δ (appSpine a xs) (appSpine b xs)
      (caseHyps p (children ++ recArgs fs xs) (appSpine (.const c) (done ++ xs))) := by
  induction args generalizing done children a b with
  | nil => simpa [caseFields,recArgs] using eq
  | @cons f x fs xs ty _ ih =>
    cases f with
    | recursive =>
      rw [caseFields] at eq
      have call := Derivable.appCong eq (.refl ty)
      rw [inst0_caseFields T c fs x p done children [.var 0] [x] rfl] at call
      simpa only [appSpine,List.foldl_cons,recArgs,List.append_assoc,List.singleton_append] using ih call
    | closed A =>
      rw [caseFields] at eq
      have call := Derivable.appCong eq (.refl ty)
      have rule := inst0_caseFields T c fs x p done children [] [] rfl
      rw [List.append_nil,List.append_nil] at rule
      rw [rule] at call
      simpa only [appSpine,List.foldl_cons,recArgs,List.append_assoc,List.singleton_append] using ih call

private theorem under_hypotheses {xs hs : List (Tm H m)}
    (args : List.Forall₂ (fun x h => Typed R Δ h (.app p x)) xs hs)
    {v : Tm H m} (eq : Equal R Δ a b (caseHyps p xs v)) :
    Equal R Δ (appSpine a hs) (appSpine b hs) (.app p v) := by
  induction args generalizing a b with
  | nil => rwa [caseHyps_nil] at eq
  | cons ty _ ih =>
    rw [caseHyps_cons] at eq
    have call := Derivable.appCong eq (.refl ty)
    rw [inst0_caseHyps] at call
    exact ih call

def branchBody (T c : DeclName) (fs : List (Field H)) (p : Tm H m) : Tm H (m+1) :=
  caseFields T c fs (rename wk p) [.var 0] []

def branchType (T c : DeclName) (Γ : Ctx H (n+1)) (fs : List (Field H)) (p : Tm H m) :=
  curried Γ (branchBody T c fs p)

/-- The constructor takes all the original fields. The method receives
these in order and then the recursive hypotheses in order, even when
the result type depends on the entire constructor value. -/
theorem branch_beta (level : SumLevel R u) (small : Small R u Γ)
    {fs : List (Field H)} {xs hs : List (Tm H m)}
    (formed : IsType R Δ (caseType T c (.closed (code Γ) :: fs) p))
    (ok : Typed R Δ g (branchType T c Γ fs p)) (args : SubstMor R Γ Δ σ)
    (tail : List.Forall₂ (fun f x => Typed R Δ x (liftClosed (Field.type T f))) fs xs)
    (hyps : List.Forall₂ (fun x h => Typed R Δ h (.app p x)) (recArgs fs xs) hs) :
    Equal R Δ (appSpine (adapt Γ g) (pack n σ :: xs ++ hs))
      (appSpine g (telescopeArgs Γ σ ++ xs ++ hs))
      (.app p (appSpine (.const c) (pack n σ :: xs))) := by
  have head := adapt_beta level small (B := branchBody T c fs p) formed ok args
  unfold branchBody at head
  have specialize := inst0_caseFields T c fs (pack n σ) p [] [] [] [] rfl
  simp only [List.map_nil,List.nil_append] at specialize
  rw [specialize,applyClosed_eq_appSpine] at head
  have applied := under_fields tail head
  rw [List.nil_append] at applied
  have last := under_hypotheses hyps applied
  rw [appSpine_append,appSpine_append,appSpine_append g]
  exact last

/-! ## First-class constructors -/

open UniverseLevel (LevelOrder)

variable {L : Type} [LevelOrder L]

def over (Δ : Ctx H m) : {n : ℕ} → Ctx H n → Ctx H (m+n)
  | _, .nil => Δ
  | _, .snoc Γ A => .snoc (over Δ Γ) (subst (recent m _) A)

def lambdas : {n : ℕ} → Ctx H n → Tm H (m+n) → Tm H m
  | _, .nil, t => t
  | _, .snoc Γ _, t => lambdas Γ (.lam t)

theorem older_typed (Δ : Ctx H m) (Θ : Ctx H n) : SubstMor R Δ (over Δ Θ) (older m n) := by
  induction Θ with
  | nil => exact SubstMor.identity _
  | snoc Θ A ih =>
    intro i
    have lifted := Typed.weaken (ih i) (extension := subst (recent m _) A)
    rw [rename_subst] at lifted
    exact lifted

theorem recent_typed (Δ : Ctx H m) (Θ : Ctx H n) : SubstMor R Θ (over Δ Θ) (recent m n) := by
  induction Θ with
  | nil => exact fun i => Fin.elim0 i
  | snoc _ A ih => exact TypedEquality.SubstMor.lift ih A

theorem over_formed {Θ : Ctx H n} (front : CtxFormed R Δ) (wf : CtxFormed R Θ) :
    CtxFormed R (over Δ Θ) := by
  induction wf with
  | nil => exact front
  | @snoc _ Θ _ _ dom ih =>
    obtain ⟨v,hv,ty⟩ := dom
    exact .snoc ih ⟨_,hv,ty.substitute (recent_typed Δ Θ)⟩

theorem abstract_fields (levels : LevelModel R L) {Θ : Ctx H n} (wf : CtxFormed R Θ)
    {t A : Tm H (m+n)} (ty : IsType R (over Δ Θ) A)
    (value : Typed R (over Δ Θ) t A) :
    IsType R Δ (products Θ A) ∧ Typed R Δ (lambdas Θ t) (products Θ A) := by
  induction wf with
  | nil => exact ⟨ty,value⟩
  | @snoc _ Θ _ _ dom ih =>
    obtain ⟨v,hv,d⟩ := dom
    obtain ⟨w,hw,q⟩ := ty
    obtain ⟨_,join⟩ := levels.join_exists hv hw
    have h := Derivable.piForm (d.substitute (recent_typed Δ Θ)) hv q hw join
    exact ih ⟨_,(levels.join_level join).1,h⟩ (.lamIntro h (levels.join_level join).1 value)

theorem mix_typed (env : SubstMor R Ω Δ ρ) {Θ : Ctx H n} {σ : Sub H n m}
    (args : SubstMor R Θ Δ σ) : SubstMor R (over Ω Θ) Δ (mix ρ σ) := by
  induction Θ with
  | nil => exact env
  | @snoc j Θ A ih =>
    refine TypedEquality.SubstMor.cons (ih (SubstMor.tail args)) (subst (recent k j) A) ?_
    rw [subst_subComp,mix_recent]
    exact SubstMor.head args

theorem apply_lambdas (levels : LevelModel R L) (env : SubstMor R Ω Δ ρ)
    {Θ : Ctx H n} (wf : CtxFormed R Θ)
    {t A : Tm H (k+n)} (ty : IsType R (over Ω Θ) A)
    (value : Typed R (over Ω Θ) t A) {σ : Sub H n m} (args : SubstMor R Θ Δ σ) :
    Equal R Δ (applyClosed Θ σ (subst ρ (lambdas Θ t))) (subst (mix ρ σ) t)
      (subst (mix ρ σ) A) := by
  induction wf with
  | nil => exact .refl (value.substitute env)
  | @snoc j Θ D prev dom ih =>
    obtain ⟨v,hv,d⟩ := dom
    obtain ⟨w,hw,q⟩ := ty
    obtain ⟨_,join⟩ := levels.join_exists hv hw
    have h := Derivable.piForm (d.substitute (recent_typed Ω Θ)) hv q hw join
    have first := ih ⟨_,(levels.join_level join).1,h⟩
      (.lamIntro h (levels.join_level join).1 value) (SubstMor.tail args)
    have henv : SubstMor R (over Ω Θ) Δ (mix ρ (tailSub σ)) := by
      exact mix_typed env (SubstMor.tail args)
    have last := SubstMor.head args
    have last' : Typed R Δ (σ 0) (subst (mix ρ (tailSub σ)) (subst (recent k j) D)) := by
      rwa [subst_subComp,mix_recent]
    have beta := Derivable.betaPi (Typed.substitute h henv) (levels.join_level join).1
      (value.substitute (TypedEquality.SubstMor.lift henv _)) last'
    have move := Derivable.appCong first (.refl last')
    rw [inst0_subst_liftSub] at move
    rw [inst0_subst_liftSub,inst0_subst_liftSub] at beta
    exact .trans move beta

def curryBody (n : ℕ) (g : Tm H m) : Tm H (m+(n+1)) :=
  .app (subst (older m (n+1)) g) (pack n (recent m (n+1)))

def curry (Γ : Ctx H (n+1)) (g : Tm H m) : Tm H m := lambdas Γ (curryBody n g)

def returnType (n : ℕ) (B : Tm H (m+1)) : Tm H (m+(n+1)) :=
  subst (consSub (pack n (recent m (n+1))) (older m (n+1))) B

theorem products_formed (levels : LevelModel R L) {Θ : Ctx H n} (wf : CtxFormed R Θ)
    {A : Tm H (m+n)} (ty : IsType R (over Δ Θ) A) :
    IsType R Δ (products Θ A) := by
  induction wf with
  | nil => exact ty
  | @snoc _ Θ _ _ dom ih =>
    obtain ⟨v,hv,d⟩ := dom
    obtain ⟨w,hw,q⟩ := ty
    obtain ⟨_,join⟩ := levels.join_exists hv hw
    exact ih ⟨_,(levels.join_level join).1,
      .piForm (d.substitute (recent_typed Δ Θ)) hv q hw join⟩

theorem returnType_formed (level : SumLevel R u) (small : Small R u Γ)
    (formed : IsType R Δ (.pi (liftClosed (code Γ)) B)) :
    IsType R (over Δ Γ) (returnType n B) := by
  have fields := (pack_beta level small (recent_typed Δ Γ)).1
  obtain ⟨v,hv,ty⟩ := formed.pi_parts.2
  have sub := TypedEquality.SubstMor.cons (older_typed (R := R) Δ Γ) (liftClosed (code Γ))
    (term := pack n (recent m (n+1))) (by rw [subst_liftClosed]; exact fields)
  exact ⟨_,hv,ty.substitute sub⟩

theorem curried_formed (levels : LevelModel R L) (level : SumLevel R u) (small : Small R u Γ)
    (formed : IsType R Δ (.pi (liftClosed (code Γ)) B)) : IsType R Δ (curried Γ B) :=
  products_formed levels (small.formed level.level) (returnType_formed level small formed)

theorem curry_body (level : SumLevel R u) (small : Small R u Γ)
    (formed : IsType R Δ (.pi (liftClosed (code Γ)) B))
    (ok : Typed R Δ g (.pi (liftClosed (code Γ)) B)) :
    IsType R (over Δ Γ) (returnType n B) ∧ Typed R (over Δ Γ) (curryBody n g) (returnType n B) := by
  have base := older_typed (R := R) Δ Γ
  have fields := (pack_beta level small (recent_typed Δ Γ)).1
  have fn := ok.substitute base
  rw [subst,subst_liftClosed] at fn
  have app := Derivable.appElim fn fields
  rw [inst0_subst_liftSub] at app
  exact ⟨returnType_formed level small formed,app⟩

theorem curry_typed (levels : LevelModel R L) (level : SumLevel R u) (small : Small R u Γ)
    (formed : IsType R Δ (.pi (liftClosed (code Γ)) B))
    (ok : Typed R Δ g (.pi (liftClosed (code Γ)) B)) :
    IsType R Δ (curried Γ B) ∧ Typed R Δ (curry Γ g) (curried Γ B) := by
  obtain ⟨ty,value⟩ := curry_body level small formed ok
  exact abstract_fields levels (small.formed level.level) ty value

/-- Currying recovers the first-class declaration, including its type
after each partial application. Saturating it constructs the tuple. -/
theorem curry_beta (levels : LevelModel R L) (level : SumLevel R u) (small : Small R u Γ)
    {B : Tm H (k+1)} (formed : IsType R Ω (.pi (liftClosed (code Γ)) B))
    (ok : Typed R Ω f (.pi (liftClosed (code Γ)) B)) (env : SubstMor R Ω Δ ρ)
    (args : SubstMor R Γ Δ σ) :
    Equal R Δ (appSpine (subst ρ (curry Γ f)) (telescopeArgs Γ σ)) (.app (subst ρ f) (pack n σ))
      (subst (consSub (pack n σ) ρ) B) := by
  obtain ⟨ty,value⟩ := curry_body level small formed ok
  have run := apply_lambdas levels env
    (small.formed level.level) ty value args
  simp only [curryBody,returnType,subst,subst_subComp,mix_older,
    subst_pack,mix_recent,subComp_consSub,applyClosed_eq_appSpine] at run
  exact run

/-- Arrow notation for the part of a constructor following its
dependent prefix. These fields are independent or direct children. -/
def suffix (T : DeclName) : {m : ℕ} → List (Field H) → Tm H m
  | _, [] => .const T
  | _, f :: fs => .pi (liftClosed (f.type T)) (suffix T fs)

theorem subst_suffix (ρ : Sub H m k) (fs : List (Field H)) :
    subst ρ (suffix T fs) = suffix T fs := by
  induction fs generalizing m k with
  | nil => rfl
  | cons f fs ih => rw [suffix,subst,subst_liftClosed,ih,suffix]

theorem suffix_eq {fs : List (Field H)} :
    ∀ (done all : List (Field H)), done.length = n → all = done ++ fs →
      TelescopeAbstraction.closeType (ofEntries (ctorEntry T all) n) (suffix T fs) = ctorType T all := by
  induction fs generalizing n with
  | nil =>
    intro done all hn eq
    rw [List.append_nil] at eq
    subst all
    subst n
    rfl
  | cons f fs ih =>
    intro done all hn eq
    have entry : ctorEntry T all n = liftClosed (f.type T) := by
      rw [eq,← hn,ctorEntry_eq (by simp)]
      simp
    rw [suffix,← entry]
    exact ih (n := n+1) (done ++ [f]) all (by simp [hn]) (by simp [eq])

theorem suffix_type (fs : List (Field H)) :
    (suffix T fs : Tm H m) = liftClosed (ctorType T fs) := by
  have eq : (suffix T fs : Tm H 0) = ctorType T fs := suffix_eq (T := T) (n := 0) [] fs rfl rfl
  rw [← eq,← subst_closed (Fin.elim0 : Sub H 0 m),subst_suffix]

theorem ctor_cons (f : Field H) (fs : List (Field H)) :
    liftClosed (n := m) (ctorType T (f :: fs)) =
      .pi (liftClosed (f.type T)) (liftClosed (ctorType T fs)) := by
  rw [← suffix_type,suffix,suffix_type]

theorem products_closed (Θ : Ctx H n) (X : Tm H n) :
    products (m := 0) Θ (subst (recent 0 n) X) = TelescopeAbstraction.closeType Θ X := by
  induction Θ with
  | nil => rw [products,subst_closed,TelescopeAbstraction.liftClosed_zero]; rfl
  | @snoc j Θ A ih => exact ih (.pi A X)

theorem curried_closed (Γ : Ctx H (n+1)) (C : Tm H 0) :
    curried (k := 0) Γ (liftClosed C) =
      TelescopeAbstraction.closeType Γ (liftClosed C) := by
  unfold curried
  rw [subst_liftClosed,← products_closed,subst_liftClosed]

theorem apply_suffix {fs : List (Field H)} {xs : List (Tm H m)}
    (args : List.Forall₂ (fun f x => Typed R Δ x (liftClosed (Field.type T f))) fs xs)
    (eq : Equal R Δ a b (liftClosed (ctorType T fs))) :
    Equal R Δ (appSpine a xs) (appSpine b xs) (.const T) := by
  induction args generalizing a b with
  | nil => exact eq
  | cons ty _ ih =>
    rw [ctor_cons] at eq
    have moved := Derivable.appCong eq (.refl ty)
    rw [inst0,subst_liftClosed] at moved
    exact ih moved

/-- The constructor called at its original arity agrees with the
constructor on the packed payload followed by all remaining fields. -/
theorem constructor_beta (levels : LevelModel R L) (level : SumLevel R u)
    (small : Small R u Γ) {fs : List (Field H)} {xs : List (Tm H m)}
    (declared : R.constantType c = some (ctorType T (.closed (code Γ) :: fs)))
    (formed : DeclaredTypesFormed R) (args : SubstMor R Γ Δ σ)
    (tail : List.Forall₂ (fun f x => Typed R Δ x (liftClosed (Field.type T f))) fs xs) :
    Equal R Δ (appSpine (liftClosed (curry Γ (.const c))) (telescopeArgs Γ σ ++ xs))
      (appSpine (.const c) (pack n σ :: xs)) (.const T) := by
  obtain ⟨_,hu,ty⟩ := formed declared
  have fn : Typed R .nil (.const c) (liftClosed (ctorType T (.closed (code Γ) :: fs))) :=
    .const declared ty hu
  have good : IsType R .nil (liftClosed (ctorType T (.closed (code Γ) :: fs))) :=
    ⟨_,hu,Typed.liftClosed ty⟩
  rw [ctor_cons] at fn good
  have eq := curry_beta levels level small good fn
    (ρ := Fin.elim0) (fun i => Fin.elim0 i) args
  rw [subst_closed,subst_liftClosed] at eq
  rw [appSpine_append]
  exact apply_suffix tail eq

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.DependentFields
