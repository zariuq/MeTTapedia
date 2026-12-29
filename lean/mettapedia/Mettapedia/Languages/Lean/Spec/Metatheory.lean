module

public import Mettapedia.Languages.Lean.Spec.TypedDefEq

/-!
# Structural metatheory of Lean's typed definitional equality

Weakening, universe-level instantiation and substitution for `Spec.TypedDefEq`, for both values
of `ext` and all of its constructors, by induction on derivations, following lean4lean's
`IsDefEq.weakN`, `IsDefEq.instL` and `IsDefEq.instN`; and closedness of derivable judgments.

* **Weakening** (`TypedDefEq.weakN`; `weak`, `weak0`): inserting declarations below the first `k`
  entries of the context (`LiftCtx`, lean4lean's `Ctx.LiftN`), with the de Bruijn lift.
* **Level instantiation** (`TypedDefEq.instL`): substituting the universe parameters by levels
  scoped at `U'`. `projDF`'s guard must be preserved (`ProjGuardStable`). It always is under
  `strictNeverZero`, the guard of lean4lean's checker, stricter than the kernel (`instL_strict`),
  and the core judgment has no projections (`instL_core`). Under `semEqZero`, the kernel's guard,
  it is not in every environment (`MetatheoryControl.projGuardStable_semEqZero_fails`,
  `MetatheoryControl.proj_poly`): a guard read as "not always zero" is not closed under
  substitution. The control's structure, `S.{u} : Sort u` with a field in `Prop`, is one the
  kernel's inductive check refuses (a field's sort must be at most the structure's unless the
  structure is a proposition); stability over admitted environments is not settled here.
* **Substitution** (`TypedDefEq.instN`; `inst_cdecl`, `inst_ldecl`): a term `e₀ : A` for a
  hypothesis `cdecl A`, and a term `e₀ ≡ v : A` for a `let` variable `ldecl A v`, at any depth
  (`InstCtx`, lean4lean's `Ctx.InstN`).
* **Environment hypothesis** (`EnvClosed`): stored signatures, values and equations are closed.
  Weakening and substitution need it; `TypedDefEq.closedN` (every derivable judgment is closed
  over its context) and `EnvClosed.extend` discharge it at admission.
* **Projections and structure eta** (`projDF_transport`, `projBeta_transport`,
  `structEta_transport`): one lemma each rebuilds the constructor after any operation that
  commutes with the term constructors and with instantiation, leaves `projDF`'s dependence test
  unchanged, preserves its guard and commutes with the instantiation of the structure's declared
  sort; the literal walks go through the operation, and the three operations instantiate them.
  The dependence test is exactly stable above the field binder
  (`Expr.hasLooseBVar_liftN_lt`, `Expr.hasLooseBVar_inst_lt`, `Expr.hasLooseBVar_instL`), and only
  there (`MetatheoryControl.hasLooseBVar_lift_at_field`,
  `MetatheoryControl.hasLooseBVar_inst_at_field`).
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

open Lean4Lean Expr

/-! ## 1. Local declarations under the three operations -/

namespace LocalDecl

/-- Lift a local declaration. -/
def liftN (n k : Nat) : LocalDecl → LocalDecl
  | .cdecl A => .cdecl (A.liftN n k)
  | .ldecl A v => .ldecl (A.liftN n k) (v.liftN n k)

/-- Instantiate the bound variable `k` of a local declaration by `e₀`. -/
def inst (e₀ : Expr) (k : Nat) : LocalDecl → LocalDecl
  | .cdecl A => .cdecl (A.inst e₀ k)
  | .ldecl A v => .ldecl (A.inst e₀ k) (v.inst e₀ k)

/-- Instantiate the universe parameters of a local declaration. -/
def instL (us : List VLevel) : LocalDecl → LocalDecl
  | .cdecl A => .cdecl (A.instL us)
  | .ldecl A v => .ldecl (A.instL us) (v.instL us)

end LocalDecl

/-- `LiftCtx n k Γ Γ'`: `Γ'` is `Γ` with `n` declarations inserted below its first `k` entries,
which are lifted accordingly (lean4lean's `Ctx.LiftN`). The inserted declarations are
arbitrary. -/
inductive LiftCtx (n : Nat) : Nat → List LocalDecl → List LocalDecl → Prop where
  | zero {Γ : List LocalDecl} (As : List LocalDecl) (h : As.length = n) : LiftCtx n 0 Γ (As ++ Γ)
  | succ {k : Nat} {Γ Γ' : List LocalDecl} {d : LocalDecl} :
      LiftCtx n k Γ Γ' → LiftCtx n (k + 1) (d :: Γ) (d.liftN n k :: Γ')

theorem LiftCtx.one {Γ : List LocalDecl} {d : LocalDecl} : LiftCtx 1 0 Γ (d :: Γ) :=
  .zero [d] rfl

/-- `InstCtx Γ₀ d₀ e₀ k Γ₁ Γ`: `Γ₁` has the declaration `d₀` at depth `k` above `Γ₀`, and `Γ` is
`Γ₁` with that declaration removed and `e₀` substituted for it in the `k` entries above
(lean4lean's `Ctx.InstN`). -/
inductive InstCtx (Γ₀ : List LocalDecl) (d₀ : LocalDecl) (e₀ : Expr) :
    Nat → List LocalDecl → List LocalDecl → Prop where
  | zero : InstCtx Γ₀ d₀ e₀ 0 (d₀ :: Γ₀) Γ₀
  | succ {k : Nat} {Γ₁ Γ : List LocalDecl} {d : LocalDecl} :
      InstCtx Γ₀ d₀ e₀ k Γ₁ Γ → InstCtx Γ₀ d₀ e₀ (k + 1) (d :: Γ₁) (d.inst e₀ k :: Γ)

/-- A lookup below declarations inserted on top. -/
theorem LocalTyLookup.prepend {Γ : List LocalDecl} {i : Nat} {A : Expr} (H : LocalTyLookup Γ i A) :
    ∀ As : List LocalDecl, LocalTyLookup (As ++ Γ) (i + As.length) (A.liftN As.length)
  | [] => by simpa [liftN_zero] using H
  | d :: As => by
    have := (LocalTyLookup.prepend H As).succ (d := d)
    simp only [Expr.lift] at this
    rw [liftN_liftN_merge A As.length 1 0 0 (Nat.le_refl _) (Nat.zero_le _)] at this
    simpa [Nat.add_assoc] using this

theorem LocalValLookup.prepend {Γ : List LocalDecl} {i : Nat} {val A : Expr}
    (H : LocalValLookup Γ i val A) :
    ∀ As : List LocalDecl,
      LocalValLookup (As ++ Γ) (i + As.length) (val.liftN As.length) (A.liftN As.length)
  | [] => by simpa [liftN_zero] using H
  | d :: As => by
    have := (LocalValLookup.prepend H As).succ (d := d)
    simp only [Expr.lift] at this
    rw [liftN_liftN_merge A As.length 1 0 0 (Nat.le_refl _) (Nat.zero_le _),
      liftN_liftN_merge val As.length 1 0 0 (Nat.le_refl _) (Nat.zero_le _)] at this
    simpa [Nat.add_assoc] using this

theorem LocalTyLookup.weakN {n k : Nat} {Γ Γ' : List LocalDecl} (W : LiftCtx n k Γ Γ') :
    ∀ {i : Nat} {A : Expr}, LocalTyLookup Γ i A → LocalTyLookup Γ' (liftVar n i k) (A.liftN n k)
        := by
  induction W with
  | zero As h =>
    intro i A H
    subst h
    rw [liftVar_base']
    exact LocalTyLookup.prepend H As
  | @succ k Γ Γ' d W ih =>
    intro i A H
    cases H with
    | @zeroC ty _ =>
      rw [liftN_liftN_comm ty 1 n 0 k (Nat.zero_le _), liftVar_zero]
      exact .zeroC
    | @zeroL ty val _ =>
      rw [liftN_liftN_comm ty 1 n 0 k (Nat.zero_le _), liftVar_zero]
      exact .zeroL
    | @succ _ _ i ty H =>
      rw [liftN_liftN_comm ty 1 n 0 k (Nat.zero_le _), liftVar_succ]
      exact (ih H).succ

theorem LocalValLookup.weakN {n k : Nat} {Γ Γ' : List LocalDecl} (W : LiftCtx n k Γ Γ') :
    ∀ {i : Nat} {val A : Expr}, LocalValLookup Γ i val A →
      LocalValLookup Γ' (liftVar n i k) (val.liftN n k) (A.liftN n k) := by
  induction W with
  | zero As h =>
    intro i val A H
    subst h
    rw [liftVar_base']
    exact LocalValLookup.prepend H As
  | @succ k Γ Γ' d W ih =>
    intro i val A H
    cases H with
    | @zero ty v _ =>
      rw [liftN_liftN_comm ty 1 n 0 k (Nat.zero_le _), liftN_liftN_comm v 1 n 0 k (Nat.zero_le _),
        liftVar_zero]
      exact .zero
    | @succ _ _ i v ty H =>
      rw [liftN_liftN_comm ty 1 n 0 k (Nat.zero_le _), liftN_liftN_comm v 1 n 0 k (Nat.zero_le _),
        liftVar_succ]
      exact (ih H).succ

theorem LocalTyLookup.instL (us : List VLevel) {Γ : List LocalDecl} {i : Nat} {A : Expr}
    (H : LocalTyLookup Γ i A) :
    LocalTyLookup (Γ.map (LocalDecl.instL us)) i (A.instL us) := by
  induction H with
  | zeroC => rw [instL_liftN]; exact .zeroC
  | zeroL => rw [instL_liftN]; exact .zeroL
  | succ _ ih => rw [instL_liftN]; exact ih.succ

theorem LocalValLookup.instL (us : List VLevel) {Γ : List LocalDecl} {i : Nat} {val A : Expr}
    (H : LocalValLookup Γ i val A) :
    LocalValLookup (Γ.map (LocalDecl.instL us)) i (val.instL us) (A.instL us) := by
  induction H with
  | zero => rw [instL_liftN, instL_liftN]; exact .zero
  | succ _ ih => rw [instL_liftN, instL_liftN]; exact ih.succ

/-! ## 2. Environment hypotheses -/

/-- Stored signatures, values and equations have no loose bound variables. Weakening and
substitution need this; level instantiation needs nothing beyond the scope premises that the
constructors carry. Admission discharges it from `TypedDefEq.closedN`, since every admitted
declaration is typed in the empty context. -/
structure EnvClosed (E : Env) (eqs : Equation → Prop) : Prop where
  type_closed : ∀ {c : Name} {ci : ConstInfo}, E.lookup c = some ci → ci.type.ClosedN 0
  value_closed : ∀ {c : Name} {ci : ConstInfo} {val : Expr},
    E.lookup c = some ci → ci.deltaValue? = some val → val.ClosedN 0
  eqn_closed : ∀ {df : Equation}, eqs df → df.lhs.ClosedN 0 ∧ df.rhs.ClosedN 0 ∧ df.type.ClosedN 0

/-- The telescope a closed type stands for is closed. -/
theorem Expr.ArityForm.closed {T : Expr} {uvars n : Nat} {Δ : List Expr} {l : VLevel}
    (h : T.ArityForm uvars n Δ l) (closed : T.ClosedN 0) :
    (Expr.forallTel Δ (.sort l)).ClosedN 0 := by
  rcases h.form with rfl | ⟨-, shown, -⟩
  · exact closed
  · exact shown

/-! ## 3. `projDF`, `projBeta` and `structEta` under a structural operation

`projDF_transport` rebuilds a `projDF` derivation after an operation `f` on terms (`fb` under the
field binder) and `g` on levels, from the transported recursive premises. Its hypotheses are
exactly what the constructor's premises need to be stable: `f` commutes with the term
constructors and with instantiation, `fb` leaves the dependence test unchanged, and `g` keeps
levels in scope, keeps `0` equivalent to `0`, preserves `projStructNeverProp pg` (the projection
guard) and commutes with the instantiation of the structure's declared sort; `f` leaves the
declared types alone, and so the telescope the type former's type stands for. The records'
telescopes are untouched; the literal steps of the walk go through `f` because `f` commutes with
products and instantiation. `projBeta_transport` does the same for the walk of the constructor's
type over its arguments, and `structEta_transport` for structure eta. -/

theorem projDF_transport {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {U U' : Nat} {safety : DefinitionSafety} {Γ' : List LocalDecl}
    (f fb : Expr → Expr) (g : VLevel → VLevel)
    (hf_sort : ∀ l, f (.sort l) = .sort (g l))
    (hf_const : ∀ c ls, f (.const c ls) = .const c (ls.map g))
    (hf_app : ∀ x y, f (.app x y) = .app (f x) (f y))
    (hf_forallE : ∀ A B, f (.forallE A B) = .forallE (f A) (fb B))
    (hf_proj : ∀ tn j s, f (.proj tn j s) = .proj tn j (f s))
    (hf_inst : ∀ B a, f (B.inst a) = (fb B).inst (f a))
    (hfb_dep : ∀ B, (fb B).hasLooseBVar 0 = B.hasLooseBVar 0)
    (hfbz : fb (.sort .zero) = .sort .zero)
    (hg_zero : g .zero = .zero)
    (hg_scope : ∀ l, l.WF U → (g l).WF U')
    (hg_guard : ∀ l, projStructNeverProp pg l → projStructNeverProp pg (g l))
    (hg_semZero : ∀ l, l ≈ .zero → g l ≈ .zero)
    {tn : Name} {indU : Nat} {nP nI nN : Nat} {allNms : List Name}
    {isRec isRefl uInd : Bool}
    {ctorNm : Name} {ctorU : Nat} {nF : Nat} {uCtor : Bool} {i : Nat}
    {T : Expr} {ΓT ΔC : List Expr} {lT vT : VLevel} {BC : Expr}
    {ls : List VLevel} {params indices : List Expr} {s₁ s₂ : Expr} {fieldLvl : VLevel}
    {fieldTy : Expr} {rTys stepDoms stepBodies : List Expr} {finalBody : Expr}
    (hformer : f (T.instL ls) = T.instL (ls.map g))
    (htel : f ((Expr.forallTel ΓT (.sort lT)).instL ls) =
      (Expr.forallTel ΓT (.sort lT)).instL (ls.map g))
    (hctor : f ((Expr.forallTel ΔC BC).instL ls) = (Expr.forallTel ΔC BC).instL (ls.map g))
    (hsortL : g (lT.inst ls) = lT.inst (ls.map g))
    (hext : ext = true)
    (hlk : E.lookup tn = some (.inductInfo tn indU T nP nI nN allNms [ctorNm] isRec isRefl uInd))
    (hlkc : E.lookup ctorNm = some (.ctorInfo ctorNm ctorU (Expr.forallTel ΔC BC) tn 0 nP nF uCtor))
    (hΓT : T.ArityForm indU (nP + nI) ΓT lT)
    (hhidden : T.arity? (nP + nI) = none → TypedDefEq ext pg E eqs U' safety Γ' (f (T.instL ls))
      (f ((Expr.forallTel ΓT (.sort lT)).instL ls)) (f (.sort vT)))
    (hΔC : ΔC.length = nP + nF)
    (hi : i < nF) (hparams : params.length = nP) (hindices : indices.length = nI)
    (hls1 : ls.length = indU) (hls2 : ls.length = ctorU) (hlsScope : ∀ l ∈ ls, l.WF U)
    (hctorScope : (Expr.forallTel ΔC BC).LevelWF ctorU)
    (hsort : TypedDefEq ext pg E eqs U' safety Γ'
      (f ((Expr.const tn ls).appN (params ++ indices)))
      (f ((Expr.const tn ls).appN (params ++ indices))) (f (.sort (lT.inst ls))))
    (hs : TypedDefEq ext pg E eqs U' safety Γ' (f s₁) (f s₂)
      (f ((Expr.const tn ls).appN (params ++ indices))))
    (hrTys : rTys.length = nP + i + 1)
    (hstepDoms : stepDoms.length = nP + i) (hstepBodies : stepBodies.length = nP + i)
    (hr0 : rTys[0]? = some ((Expr.forallTel ΔC BC).instL ls))
    (hsteps : ∀ k : Fin (nP + i),
      rTys[k.val]? = some (.forallE (stepDoms.getD k.val (.sort .zero))
        (stepBodies.getD k.val (.sort .zero))))
    (hrnext : ∀ k : Fin (nP + i),
      rTys[k.val + 1]? = some ((stepBodies.getD k.val (.sort .zero)).inst
        ((params ++ (List.range i).map (fun j => Expr.proj tn j s₁)).getD k.val (.sort .zero))))
    (hdep : ∀ k : Fin (nP + i),
      nP ≤ k.val → ¬ projStructNeverProp pg (lT.inst ls) →
      (stepBodies.getD k.val (.sort .zero)).hasLooseBVar 0 = true →
      TypedDefEq ext pg E eqs U' safety Γ'
        (f (stepDoms.getD k.val (.sort .zero))) (f (stepDoms.getD k.val (.sort .zero)))
        (f (.sort .zero)))
    (hfinal : rTys[nP + i]? = some (.forallE fieldTy finalBody))
    (hfield : TypedDefEq ext pg E eqs U' safety Γ' (f fieldTy) (f fieldTy) (f (.sort fieldLvl)))
    (hallowed : projFieldAllowed pg (lT.inst ls) fieldLvl) :
    TypedDefEq ext pg E eqs U' safety Γ' (.proj tn i (f s₁)) (.proj tn i (f s₂)) (f fieldTy) := by
  have hfz : f (.sort .zero) = .sort .zero := by rw [hf_sort, hg_zero]
  have hmk : f ((Expr.const tn ls).appN (params ++ indices)) =
      (Expr.const tn (ls.map g)).appN (params.map f ++ indices.map f) := by
    rw [appN_hom f hf_app, hf_const, List.map_append]
  rw [hmk, hf_sort, hsortL] at hsort
  rw [hmk] at hs
  rw [hf_sort] at hfield
  refine TypedDefEq.projDF (ls := ls.map g) (params := params.map f) (indices := indices.map f)
    (ΓT := ΓT) (lT := lT) (vT := g vT) (ΔC := ΔC) (BC := BC)
    (rTys := rTys.map f) (stepDoms := stepDoms.map f) (stepBodies := stepBodies.map fb)
    (fieldLvl := g fieldLvl) (finalBody := fb finalBody)
    hext hlk hlkc hΓT (fun hidden => by rw [← hformer, ← htel, ← hf_sort]; exact hhidden hidden)
    hΔC hi (by simpa using hparams) (by simpa using hindices)
    (by simpa using hls1) (by simpa using hls2) ?_ hctorScope hsort hs (by simpa using hrTys)
    (by simpa using hstepDoms) (by simpa using hstepBodies)
    ?_ ?_ ?_ ?_ ?_ hfield ?_
  · intro l hl
    obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
    exact hg_scope l' (hlsScope l' hl')
  · rw [List.getElem?_map, hr0, Option.map_some, hctor]
  · intro k
    rw [List.getElem?_map, hsteps k, Option.map_some, hf_forallE,
      getD_map_fix f stepDoms _ hfz, getD_map_fix fb stepBodies _ hfbz]
  · intro k
    rw [List.getElem?_map, hrnext k, Option.map_some, hf_inst, getD_map_fix fb stepBodies _ hfbz,
      ← projArgs_map f tn params i s₁ (fun j => hf_proj tn j s₁), getD_map_fix f _ _ hfz]
  · intro k hk hnp htest
    rw [getD_map_fix fb stepBodies _ hfbz, hfb_dep] at htest
    rw [getD_map_fix f stepDoms _ hfz]
    have := hdep k hk (fun h => hnp (by rw [← hsortL]; exact hg_guard _ h)) htest
    rwa [hfz] at this
  · rw [List.getElem?_map, hfinal, Option.map_some, hf_forallE]
  · rw [← hsortL]
    rcases hallowed with h | h
    · exact Or.inl (hg_guard _ h)
    · exact Or.inr (hg_semZero _ h)

/-- `projBeta_transport` rebuilds a `projBeta` derivation after an operation `f` on terms (`fb`
under a binder) and `g` on levels: the literal walk of the constructor's type over its arguments
goes through `f` as `projDF`'s walk does, and the recursive premises are the transported ones. -/
theorem projBeta_transport {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U' : Nat} {safety : DefinitionSafety} {Γ' : List LocalDecl}
    (f fb : Expr → Expr) (g : VLevel → VLevel)
    (hf_sort : ∀ l, f (.sort l) = .sort (g l))
    (hf_const : ∀ c ls, f (.const c ls) = .const c (ls.map g))
    (hf_app : ∀ x y, f (.app x y) = .app (f x) (f y))
    (hf_forallE : ∀ A B, f (.forallE A B) = .forallE (f A) (fb B))
    (hf_proj : ∀ tn j s, f (.proj tn j s) = .proj tn j (f s))
    (hf_inst : ∀ B a, f (B.inst a) = (fb B).inst (f a))
    (hfbz : fb (.sort .zero) = .sort .zero)
    (hg_zero : g .zero = .zero)
    {tn : Name} {indU nP nI nN : Nat} {allNms : List Name} {isRec isRefl uInd : Bool}
    {ctorNm : Name} {ctorU nF : Nat} {uCtor : Bool} {i : Nat} {ls : List VLevel}
    {args : List Expr} {fieldTy val : Expr}
    {T : Expr} {ΔC : List Expr} {BC : Expr} {aTys aDoms aBodies : List Expr}
    (hctor : f ((Expr.forallTel ΔC BC).instL ls) = (Expr.forallTel ΔC BC).instL (ls.map g))
    (hext : ext = true)
    (hlk : E.lookup tn = some (.inductInfo tn indU T nP nI nN allNms [ctorNm] isRec isRefl uInd))
    (hlkc : E.lookup ctorNm = some (.ctorInfo ctorNm ctorU (Expr.forallTel ΔC BC) tn 0 nP nF uCtor))
    (hΔC : ΔC.length = nP + nF) (hls : ls.length = ctorU)
    (hi : i < nF) (hargs : args.length = nP + nF) (hval : args[nP + i]? = some val)
    (haTys : aTys.length = nP + nF + 1) (haDoms : aDoms.length = nP + nF)
    (haBodies : aBodies.length = nP + nF)
    (ha0 : aTys[0]? = some ((Expr.forallTel ΔC BC).instL ls))
    (hasteps : ∀ k : Fin (nP + nF),
      aTys[k.val]? = some (.forallE (aDoms.getD k.val (.sort .zero))
        (aBodies.getD k.val (.sort .zero))))
    (hanext : ∀ k : Fin (nP + nF),
      aTys[k.val + 1]? = some ((aBodies.getD k.val (.sort .zero)).inst
        (args.getD k.val (.sort .zero))))
    (hatyped : ∀ k : Fin (nP + nF),
      TypedDefEq ext pg E eqs U' safety Γ'
        (f (args.getD k.val (.sort .zero))) (f (args.getD k.val (.sort .zero)))
        (f (aDoms.getD k.val (.sort .zero))))
    (hproj : TypedDefEq ext pg E eqs U' safety Γ'
      (f (.proj tn i ((Expr.const ctorNm ls).appN args)))
      (f (.proj tn i ((Expr.const ctorNm ls).appN args))) (f fieldTy))
    (hfield : TypedDefEq ext pg E eqs U' safety Γ' (f val) (f val) (f fieldTy)) :
    TypedDefEq ext pg E eqs U' safety Γ'
      (f (.proj tn i ((Expr.const ctorNm ls).appN args))) (f val) (f fieldTy) := by
  have hfz : f (.sort .zero) = .sort .zero := by rw [hf_sort, hg_zero]
  have hmk : f (.proj tn i ((Expr.const ctorNm ls).appN args)) =
      .proj tn i ((Expr.const ctorNm (ls.map g)).appN (args.map f)) := by
    rw [hf_proj, appN_hom f hf_app, hf_const]
  rw [hmk] at hproj ⊢
  refine TypedDefEq.projBeta (ls := ls.map g) (args := args.map f) (ΔC := ΔC) (BC := BC)
    (aTys := aTys.map f) (aDoms := aDoms.map f) (aBodies := aBodies.map fb)
    hext hlk hlkc hΔC (by simpa using hls) hi (by simpa using hargs)
    (by rw [List.getElem?_map, hval]; rfl) (by simpa using haTys) (by simpa using haDoms)
    (by simpa using haBodies) ?_ ?_ ?_ ?_ hproj hfield
  · rw [List.getElem?_map, ha0, Option.map_some, hctor]
  · intro k
    rw [List.getElem?_map, hasteps k, Option.map_some, hf_forallE,
      getD_map_fix f aDoms _ hfz, getD_map_fix fb aBodies _ hfbz]
  · intro k
    rw [List.getElem?_map, hanext k, Option.map_some, hf_inst, getD_map_fix fb aBodies _ hfbz,
      getD_map_fix f args _ hfz]
  · intro k
    rw [getD_map_fix f args _ hfz, getD_map_fix f aDoms _ hfz]
    exact hatyped k

/-- `structEta_transport` rebuilds a `structEta` derivation after an operation `f` on terms and
`g` on levels that commutes with constants, applications and projections: the type applied to
the parameters and the constructor applied to the parameters and to the projections of `e` go to
the same forms at `ls.map g`, `params.map f` and `f e`. -/
theorem structEta_transport {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U' : Nat} {safety : DefinitionSafety} {Γ' : List LocalDecl}
    (f : Expr → Expr) (g : VLevel → VLevel)
    (hf_const : ∀ c ls, f (.const c ls) = .const c (ls.map g))
    (hf_app : ∀ x y, f (.app x y) = .app (f x) (f y))
    (hf_proj : ∀ tn j s, f (.proj tn j s) = .proj tn j (f s))
    {tn : Name} {indU : Nat} {nP nN : Nat} {allNms : List Name}
    {isRefl uInd : Bool} {ctorNm : Name} {ctorU : Nat} {nF : Nat}
    {uCtor : Bool} {ls : List VLevel} {params : List Expr} {e : Expr}
    {T : Expr} {ΔC : List Expr} {BC : Expr}
    (hext : ext = true)
    (hlk : E.lookup tn = some (.inductInfo tn indU T nP 0 nN allNms [ctorNm] false isRefl uInd))
    (hlkc : E.lookup ctorNm = some (.ctorInfo ctorNm ctorU (Expr.forallTel ΔC BC) tn 0 nP nF uCtor))
    (hΔC : ΔC.length = nP + nF) (hls : ls.length = indU)
    (hparams : params.length = nP)
    (he : TypedDefEq ext pg E eqs U' safety Γ' (f e) (f e) (f ((Expr.const tn ls).appN params)))
    (hs : TypedDefEq ext pg E eqs U' safety Γ'
      (f ((Expr.const ctorNm ls).appN
        (params ++ (List.range nF).map (fun j => Expr.proj tn j e))))
      (f ((Expr.const ctorNm ls).appN
        (params ++ (List.range nF).map (fun j => Expr.proj tn j e))))
      (f ((Expr.const tn ls).appN params))) :
    TypedDefEq ext pg E eqs U' safety Γ' (f e)
      (f ((Expr.const ctorNm ls).appN
        (params ++ (List.range nF).map (fun j => Expr.proj tn j e))))
      (f ((Expr.const tn ls).appN params)) := by
  have hT : f ((Expr.const tn ls).appN params) = (Expr.const tn (ls.map g)).appN (params.map f)
      := by
    rw [appN_hom f hf_app, hf_const]
  have hR : f ((Expr.const ctorNm ls).appN
        (params ++ (List.range nF).map (fun j => Expr.proj tn j e))) =
      (Expr.const ctorNm (ls.map g)).appN
        (params.map f ++ (List.range nF).map (fun j => Expr.proj tn j (f e))) := by
    rw [appN_hom f hf_app, hf_const, projArgs_map f tn params nF e (fun j => hf_proj tn j e)]
  rw [hT, hR] at hs ⊢
  rw [hT] at he
  exact TypedDefEq.structEta hext hlk hlkc hΔC (by rw [List.length_map]; exact hls)
    (by rw [List.length_map]; exact hparams) he hs

/-! ## 4. Weakening -/

/-- **Weakening.** Inserting declarations into the context, with the de Bruijn lift, preserves
derivations, for both values of `ext` and every projection policy. -/
theorem TypedDefEq.weakN {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {U : Nat} {safety : DefinitionSafety} (henv : EnvClosed E eqs) {n : Nat}
    {Γ : List LocalDecl} {e₁ e₂ A : Expr} (H : TypedDefEq ext pg E eqs U safety Γ e₁ e₂ A) :
    ∀ {k : Nat} {Γ' : List LocalDecl}, LiftCtx n k Γ Γ' →
      TypedDefEq ext pg E eqs U safety Γ' (e₁.liftN n k) (e₂.liftN n k) (A.liftN n k) := by
  induction H with
  | bvar hl => intro k Γ' W; exact .bvar (LocalTyLookup.weakN W hl)
  | symm _ ih => intro k Γ' W; exact .symm (ih W)
  | trans _ _ ih1 ih2 => intro k Γ' W; exact .trans (ih1 W) (ih2 W)
  | sortDF h1 h2 h3 => intro k Γ' W; exact .sortDF h1 h2 h3
  | constDF hc hall hsc hls hls' hlen hsem =>
    intro k Γ' W
    rw [((henv.type_closed hc).instL _).liftN_eq (Nat.zero_le k)]
    exact .constDF hc hall hsc hls hls' hlen hsem
  | appDF _ _ ihf iha =>
    intro k Γ' W
    rw [liftN_inst_zero]
    exact .appDF (ihf W) (iha W)
  | lamDF _ _ ihA ihb => intro k Γ' W; exact .lamDF (ihA W) (ihb W.succ)
  | forallEDF _ _ ihA ihb => intro k Γ' W; exact .forallEDF (ihA W) (ihb W.succ)
  | defeqDF _ _ ih1 ih2 => intro k Γ' W; exact .defeqDF (ih1 W) (ih2 W)
  | beta _ _ ihe iha =>
    intro k Γ' W
    rw [liftN_inst_zero, liftN_inst_zero]
    exact .beta (ihe W.succ) (iha W)
  | @eta Γ A B e _ ih =>
    intro k Γ' W
    have h := TypedDefEq.eta (ih W)
    have hbody : (Expr.lam A (.app e.lift (.bvar 0))).liftN n k =
        .lam (A.liftN n k) (.app (e.liftN n k).lift (.bvar 0)) := by
      show Expr.lam (A.liftN n k)
        (.app ((e.liftN 1 0).liftN n (k + 1)) ((Expr.bvar 0).liftN n (k + 1))) = _
      rw [liftN_bvar_lt (Nat.succ_pos k), liftN_liftN_comm e 1 n 0 k (Nat.zero_le _)]
    rw [hbody]
    exact h
  | proofIrrel _ _ _ ih1 ih2 ih3 => intro k Γ' W; exact .proofIrrel (ih1 W) (ih2 W) (ih3 W)
  | delta hc hall hdv hst hsv hls hlen =>
    intro k Γ' W
    rw [((henv.type_closed hc).instL _).liftN_eq (Nat.zero_le k),
      ((henv.value_closed hc hdv).instL _).liftN_eq (Nat.zero_le k)]
    exact .delta hc hall hdv hst hsv hls hlen
  | extra hdf hal hsl hsr hst hls hlen =>
    intro k Γ' W
    obtain ⟨h1, h2, h3⟩ := henv.eqn_closed hdf
    rw [(h1.instL _).liftN_eq (Nat.zero_le k), (h2.instL _).liftN_eq (Nat.zero_le k),
      (h3.instL _).liftN_eq (Nat.zero_le k)]
    exact .extra hdf hal hsl hsr hst hls hlen
  | bvarZeta hext hl => intro k Γ' W; exact .bvarZeta hext (LocalValLookup.weakN W hl)
  | letDF hext _ _ _ ihA ihv ihb =>
    intro k Γ' W
    rw [liftN_inst_zero]
    exact .letDF hext (ihA W) (ihv W) (ihb W.succ)
  | zeta hext _ _ ihv ihb =>
    intro k Γ' W
    rw [liftN_inst_zero, liftN_inst_zero]
    exact .zeta hext (ihv W) (ihb W.succ)
  | natLitDF hext hnat _ ih =>
    intro k Γ' W
    have h := ih W
    rw [(natLitToConstructor_closed _ 0).liftN_eq (Nat.zero_le k)] at h ⊢
    exact .natLitDF hext hnat h
  | strLitDF hext hstr _ ih =>
    intro k Γ' W
    have h := ih W
    rw [(strLitToConstructor_closed _ 0).liftN_eq (Nat.zero_le k)] at h ⊢
    exact .strLitDF hext hstr h
  | projDF hext hlk hlkc hΓT _ hΔC hi hparams hindices hls1 hls2 hlsScope hctorScope _ _
      hrTys hstepDoms hstepBodies hr0 hsteps hrnext _ hfinal _ hallowed
      ihT ihsort ihs ihdep ihfield =>
    intro k Γ' W
    exact projDF_transport (fun e => e.liftN n k) (fun e => e.liftN n (k + 1)) id
      (fun _ => rfl) (fun _ _ => by simp [Expr.liftN]) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ _ => rfl) (fun B a => liftN_inst_zero B a n k)
      (fun B => hasLooseBVar_liftN_lt B (Nat.succ_pos k) n)
      rfl rfl (fun _ h => h) (fun _ h => h) (fun _ h => h)
      (by rw [List.map_id]; exact ((henv.type_closed hlk).instL _).liftN_eq (Nat.zero_le k))
      (by
        rw [List.map_id]
        exact ((hΓT.closed (henv.type_closed hlk)).instL _).liftN_eq (Nat.zero_le k))
      (by rw [List.map_id]; exact ((henv.type_closed hlkc).instL _).liftN_eq (Nat.zero_le k))
      (by rw [List.map_id]; rfl)
      hext hlk hlkc hΓT (fun hidden => ihT hidden W) hΔC hi hparams hindices hls1 hls2
      hlsScope hctorScope (ihsort W) (ihs W)
      hrTys hstepDoms hstepBodies hr0 hsteps hrnext
      (fun j hj hnp htest => ihdep j hj hnp htest W) hfinal (ihfield W) hallowed
  | projBeta hext hlk hlkc hΔC hls hi hargs hval haTys haDoms haBodies ha0 hasteps hanext
      _ _ _ ihargs ih1 ih2 =>
    intro k Γ' W
    exact projBeta_transport (fun e => e.liftN n k) (fun e => e.liftN n (k + 1)) id
      (fun _ => rfl) (fun _ _ => by simp [Expr.liftN]) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ _ => rfl) (fun B a => liftN_inst_zero B a n k) rfl rfl
      (by rw [List.map_id]; exact ((henv.type_closed hlkc).instL _).liftN_eq (Nat.zero_le k))
      hext hlk hlkc hΔC hls hi hargs hval haTys haDoms haBodies ha0 hasteps hanext
      (fun j => ihargs j W) (ih1 W) (ih2 W)
  | structEta hext hlk hlkc hΔC hls hparams _ _ ihe ihs =>
    intro k Γ' W
    exact structEta_transport (fun e => e.liftN n k) id (fun _ _ => by simp [Expr.liftN])
      (fun _ _ => rfl) (fun _ _ _ => rfl) hext hlk hlkc hΔC hls hparams (ihe W) (ihs W)

/-- Weakening by one declaration. -/
theorem TypedDefEq.weak {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {U : Nat} {safety : DefinitionSafety} (henv : EnvClosed E eqs) {Γ : List LocalDecl}
    {e₁ e₂ A : Expr} (d : LocalDecl) (H : TypedDefEq ext pg E eqs U safety Γ e₁ e₂ A) :
    TypedDefEq ext pg E eqs U safety (d :: Γ) e₁.lift e₂.lift A.lift :=
  TypedDefEq.weakN henv H LiftCtx.one

/-! ## 5. Universe-level instantiation -/

/-- `projDF`'s guard `projStructNeverProp pg` is preserved by the level instantiation `us`. -/
def ProjGuardStable (pg : ProjGuardPolicy) (us : List VLevel) : Prop :=
  ∀ l, projStructNeverProp pg l → projStructNeverProp pg (l.inst us)

/-- Under `strictNeverZero` the guard is preserved by every level instantiation: a level nonzero
under every assignment stays so. -/
theorem projGuardStable_strict (us : List VLevel) : ProjGuardStable .strictNeverZero us :=
  fun _ h ls => by rw [VLevel.eval_inst]; exact h _

/-- **Level instantiation.** Instantiating the universe parameters by levels scoped at `U'`
preserves derivations. `projDF` needs its guard preserved (`ProjGuardStable`); every other
constructor is stable outright. See `TypedDefEq.instL_core` and `TypedDefEq.instL_strict` for the
unconditional cases, and `MetatheoryControl.projGuardStable_semEqZero_fails` for the failure under
`semEqZero`. -/
theorem TypedDefEq.instL {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {U : Nat} {safety : DefinitionSafety} {U' : Nat} {us : List VLevel}
    (hus : ∀ u ∈ us, u.WF U') (hpg : ext = true → ProjGuardStable pg us)
    {Γ : List LocalDecl} {e₁ e₂ A : Expr} (H : TypedDefEq ext pg E eqs U safety Γ e₁ e₂ A) :
    TypedDefEq ext pg E eqs U' safety (Γ.map (LocalDecl.instL us))
      (e₁.instL us) (e₂.instL us) (A.instL us) := by
  have hsc : ∀ {ls : List VLevel}, ∀ l ∈ ls.map (VLevel.inst us), l.WF U' := by
    intro ls l hl
    obtain ⟨l', _, rfl⟩ := List.mem_map.mp hl
    exact VLevel.WF.inst hus
  induction H with
  | bvar hl => exact .bvar (LocalTyLookup.instL us hl)
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF _ _ h3 => exact .sortDF (VLevel.WF.inst hus) (VLevel.WF.inst hus) (VLevel.inst_congr_l
      h3)
  | constDF hc hall hscope _ _ hlen hsem =>
    rw [instL_instL]
    exact .constDF hc hall hscope hsc hsc (by simpa using hlen)
      (by simpa using hsem.imp fun _ _ => VLevel.inst_congr_l)
  | appDF _ _ ihf iha =>
    rw [instL_inst]
    exact .appDF ihf iha
  | lamDF _ _ ihA ihb => exact .lamDF ihA ihb
  | forallEDF _ _ ihA ihb => exact .forallEDF ihA ihb
  | defeqDF _ _ ih1 ih2 => exact .defeqDF ih1 ih2
  | beta _ _ ihe iha =>
    rw [instL_inst, instL_inst]
    exact .beta ihe iha
  | @eta Γ A B e _ ih =>
    have h := TypedDefEq.eta ih
    have hbody : (Expr.lam A (.app e.lift (.bvar 0))).instL us =
        .lam (A.instL us) (.app (e.instL us).lift (.bvar 0)) := by
      show Expr.lam (A.instL us) (.app ((e.liftN 1 0).instL us) (.bvar 0)) = _
      rw [instL_liftN]
    rw [hbody]
    exact h
  | proofIrrel _ _ _ ih1 ih2 ih3 => exact .proofIrrel ih1 ih2 ih3
  | delta hc hall hdv hst hsv _ hlen =>
    rw [instL_instL, instL_instL]
    exact .delta hc hall hdv hst hsv hsc (by simpa using hlen)
  | extra hdf hal hsl hsr hst _ hlen =>
    rw [instL_instL, instL_instL, instL_instL]
    exact .extra hdf hal hsl hsr hst hsc (by simpa using hlen)
  | bvarZeta hext hl => exact .bvarZeta hext (LocalValLookup.instL us hl)
  | letDF hext _ _ _ ihA ihv ihb =>
    rw [instL_inst]
    exact .letDF hext ihA ihv ihb
  | zeta hext _ _ ihv ihb =>
    rw [instL_inst, instL_inst]
    exact .zeta hext ihv ihb
  | natLitDF hext hnat _ ih =>
    rw [instL_natLitToConstructor] at ih ⊢
    exact .natLitDF hext hnat ih
  | strLitDF hext hstr _ ih =>
    rw [instL_strLitToConstructor] at ih ⊢
    exact .strLitDF hext hstr ih
  | projDF hext hlk hlkc hΓT _ hΔC hi hparams hindices hls1 hls2 hlsScope hctorScope _ _
      hrTys hstepDoms hstepBodies hr0 hsteps hrnext _ hfinal _ hallowed
      ihT ihsort ihs ihdep ihfield =>
    exact projDF_transport (·.instL us) (·.instL us) (VLevel.inst us)
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun B a => instL_inst us B a 0) (fun B => hasLooseBVar_instL us B 0)
      rfl rfl (fun _ _ => VLevel.WF.inst hus) (hpg hext)
      (fun _ h => VLevel.inst_congr_l h) (instL_instL _ _ us) (instL_instL _ _ us)
      (instL_instL _ _ us) VLevel.inst_inst
      hext hlk hlkc hΓT ihT hΔC hi hparams hindices hls1 hls2 hlsScope hctorScope ihsort ihs
      hrTys hstepDoms hstepBodies hr0 hsteps hrnext ihdep hfinal ihfield hallowed
  | projBeta hext hlk hlkc hΔC hls hi hargs hval haTys haDoms haBodies ha0 hasteps hanext
      _ _ _ ihargs ih1 ih2 =>
    exact projBeta_transport (·.instL us) (·.instL us) (VLevel.inst us)
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun B a => instL_inst us B a 0) rfl rfl (instL_instL _ _ us)
      hext hlk hlkc hΔC hls hi hargs hval haTys haDoms haBodies ha0 hasteps hanext
      ihargs ih1 ih2
  | structEta hext hlk hlkc hΔC hls hparams _ _ ihe ihs =>
    exact structEta_transport (·.instL us) (VLevel.inst us) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ _ => rfl) hext hlk hlkc hΔC hls hparams ihe ihs

/-- Level instantiation for the core judgment (`ext = false`), which has no projections. -/
theorem TypedDefEq.instL_core {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {U : Nat} {safety : DefinitionSafety} {U' : Nat} {us : List VLevel}
    (hus : ∀ u ∈ us, u.WF U') {Γ : List LocalDecl} {e₁ e₂ A : Expr}
    (H : TypedDefEq false pg E eqs U safety Γ e₁ e₂ A) :
    TypedDefEq false pg E eqs U' safety (Γ.map (LocalDecl.instL us))
      (e₁.instL us) (e₂.instL us) (A.instL us) :=
  TypedDefEq.instL hus (fun h => absurd h (by decide)) H

/-- Level instantiation under the `strictNeverZero` projection policy, for both values of
`ext`. -/
theorem TypedDefEq.instL_strict {ext : Bool} {E : Env} {eqs : Equation → Prop}
    {U : Nat} {safety : DefinitionSafety} {U' : Nat} {us : List VLevel}
    (hus : ∀ u ∈ us, u.WF U') {Γ : List LocalDecl} {e₁ e₂ A : Expr}
    (H : TypedDefEq ext .strictNeverZero E eqs U safety Γ e₁ e₂ A) :
    TypedDefEq ext .strictNeverZero E eqs U' safety (Γ.map (LocalDecl.instL us))
      (e₁.instL us) (e₂.instL us) (A.instL us) :=
  TypedDefEq.instL hus (fun _ => projGuardStable_strict us) H

/-! ## 6. Substitution -/

/-- What the substituted term must satisfy: for `cdecl A`, `e₀ : A`; for `ldecl A v`,
`e₀ ≡ v : A` (in particular `e₀ = v` with `v : A`). -/
def SubstFits (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqs : Equation → Prop)
    (U : Nat) (safety : DefinitionSafety) (Γ₀ : List LocalDecl) (e₀ : Expr) :
    LocalDecl → Prop
  | .cdecl A => TypedDefEq ext pg E eqs U safety Γ₀ e₀ e₀ A
  | .ldecl A v => TypedDefEq ext pg E eqs U safety Γ₀ e₀ v A

theorem SubstFits.hasType {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {U : Nat} {safety : DefinitionSafety} {Γ₀ : List LocalDecl} {e₀ : Expr} :
    ∀ {d₀ : LocalDecl}, SubstFits ext pg E eqs U safety Γ₀ e₀ d₀ →
      TypedDefEq ext pg E eqs U safety Γ₀ e₀ e₀ d₀.type
  | .cdecl _, h => h
  | .ldecl _ _, h => .trans h (.symm h)

theorem instN_bvar {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {U : Nat} {safety : DefinitionSafety} (henv : EnvClosed E eqs) {Γ₀ : List LocalDecl}
    {d₀ : LocalDecl} {e₀ : Expr} (h₀ : SubstFits ext pg E eqs U safety Γ₀ e₀ d₀)
    {k : Nat} {Γ₁ Γ : List LocalDecl} (W : InstCtx Γ₀ d₀ e₀ k Γ₁ Γ) :
    ∀ {i : Nat} {A : Expr}, LocalTyLookup Γ₁ i A →
      TypedDefEq ext pg E eqs U safety Γ ((Expr.bvar i).inst e₀ k)
        ((Expr.bvar i).inst e₀ k) (A.inst e₀ k) := by
  induction W with
  | zero =>
    intro i A H
    cases H with
    | zeroC =>
      rw [inst_bvar_self, liftN_zero, inst_lift_self]
      exact h₀
    | zeroL =>
      rw [inst_bvar_self, liftN_zero, inst_lift_self]
      exact SubstFits.hasType h₀
    | succ H =>
      rw [inst_bvar_succ, inst_lift_self]
      exact .bvar H
  | @succ k Γ₁ Γ d W ih =>
    intro i A H
    cases H with
    | @zeroC ty _ =>
      rw [inst_bvar_lt (Nat.succ_pos k), ← liftN_inst_lo ty e₀ 1 0 k (Nat.zero_le _)]
      exact .bvar .zeroC
    | @zeroL ty v _ =>
      rw [inst_bvar_lt (Nat.succ_pos k), ← liftN_inst_lo ty e₀ 1 0 k (Nat.zero_le _)]
      exact .bvar .zeroL
    | @succ _ _ i ty H =>
      have h := TypedDefEq.weak henv (d.inst e₀ k) (ih H)
      simp only [Expr.lift] at h
      rw [liftN_inst_lo _ e₀ 1 0 k (Nat.zero_le _), liftN_inst_lo ty e₀ 1 0 k (Nat.zero_le _),
        lift_bvar] at h
      exact h

theorem instN_bvarZeta {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {U : Nat} {safety : DefinitionSafety} (henv : EnvClosed E eqs) {Γ₀ : List LocalDecl}
    {d₀ : LocalDecl} {e₀ : Expr} (h₀ : SubstFits ext pg E eqs U safety Γ₀ e₀ d₀)
    (hext : ext = true) {k : Nat} {Γ₁ Γ : List LocalDecl} (W : InstCtx Γ₀ d₀ e₀ k Γ₁ Γ) :
    ∀ {i : Nat} {val A : Expr}, LocalValLookup Γ₁ i val A →
      TypedDefEq ext pg E eqs U safety Γ ((Expr.bvar i).inst e₀ k) (val.inst e₀ k)
        (A.inst e₀ k) := by
  induction W with
  | zero =>
    intro i val A H
    cases H with
    | zero =>
      rw [inst_bvar_self, liftN_zero, inst_lift_self, inst_lift_self]
      exact h₀
    | succ H =>
      rw [inst_bvar_succ, inst_lift_self, inst_lift_self]
      exact .bvarZeta hext H
  | @succ k Γ₁ Γ d W ih =>
    intro i val A H
    cases H with
    | @zero ty v _ =>
      rw [inst_bvar_lt (Nat.succ_pos k), ← liftN_inst_lo ty e₀ 1 0 k (Nat.zero_le _),
        ← liftN_inst_lo v e₀ 1 0 k (Nat.zero_le _)]
      exact .bvarZeta hext .zero
    | @succ _ _ i v ty H =>
      have h := TypedDefEq.weak henv (d.inst e₀ k) (ih H)
      simp only [Expr.lift] at h
      rw [liftN_inst_lo _ e₀ 1 0 k (Nat.zero_le _), liftN_inst_lo v e₀ 1 0 k (Nat.zero_le _),
        liftN_inst_lo ty e₀ 1 0 k (Nat.zero_le _), lift_bvar] at h
      exact h

/-- **Substitution.** Substituting `e₀` for the declaration `d₀` at depth `k` preserves
derivations: for a `cdecl A` any `e₀ : A`, for a `let` declaration `ldecl A v` any
`e₀ ≡ v : A`. For both values of `ext` and every projection policy. -/
theorem TypedDefEq.instN {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {U : Nat} {safety : DefinitionSafety} (henv : EnvClosed E eqs) {Γ₀ : List LocalDecl}
    {d₀ : LocalDecl} {e₀ : Expr} (h₀ : SubstFits ext pg E eqs U safety Γ₀ e₀ d₀)
    {Γ₁ : List LocalDecl} {e₁ e₂ A : Expr} (H : TypedDefEq ext pg E eqs U safety Γ₁ e₁ e₂ A) :
    ∀ {k : Nat} {Γ : List LocalDecl}, InstCtx Γ₀ d₀ e₀ k Γ₁ Γ →
      TypedDefEq ext pg E eqs U safety Γ (e₁.inst e₀ k) (e₂.inst e₀ k) (A.inst e₀ k) := by
  induction H with
  | bvar hl => intro k Γ W; exact instN_bvar henv h₀ W hl
  | symm _ ih => intro k Γ W; exact .symm (ih W)
  | trans _ _ ih1 ih2 => intro k Γ W; exact .trans (ih1 W) (ih2 W)
  | sortDF h1 h2 h3 => intro k Γ W; exact .sortDF h1 h2 h3
  | constDF hc hall hscope hls hls' hlen hsem =>
    intro k Γ W
    rw [((henv.type_closed hc).instL _).inst_eq' e₀ k]
    exact .constDF hc hall hscope hls hls' hlen hsem
  | appDF _ _ ihf iha =>
    intro k Γ W
    rw [inst_inst_zero]
    exact .appDF (ihf W) (iha W)
  | lamDF _ _ ihA ihb => intro k Γ W; exact .lamDF (ihA W) (ihb W.succ)
  | forallEDF _ _ ihA ihb => intro k Γ W; exact .forallEDF (ihA W) (ihb W.succ)
  | defeqDF _ _ ih1 ih2 => intro k Γ W; exact .defeqDF (ih1 W) (ih2 W)
  | beta _ _ ihe iha =>
    intro k Γ W
    rw [inst_inst_zero, inst_inst_zero]
    exact .beta (ihe W.succ) (iha W)
  | @eta Γ₁ A B e _ ih =>
    intro k Γ W
    have h := TypedDefEq.eta (ih W)
    have hbody : (Expr.lam A (.app e.lift (.bvar 0))).inst e₀ k =
        .lam (A.inst e₀ k) (.app (e.inst e₀ k).lift (.bvar 0)) := by
      show Expr.lam (A.inst e₀ k)
        (.app ((e.liftN 1 0).inst e₀ (k + 1)) ((Expr.bvar 0).inst e₀ (k + 1))) = _
      rw [inst_bvar_lt (Nat.succ_pos k), ← liftN_inst_lo e e₀ 1 0 k (Nat.zero_le _)]
    rw [hbody]
    exact h
  | proofIrrel _ _ _ ih1 ih2 ih3 => intro k Γ W; exact .proofIrrel (ih1 W) (ih2 W) (ih3 W)
  | delta hc hall hdv hst hsv hls hlen =>
    intro k Γ W
    rw [((henv.type_closed hc).instL _).inst_eq' e₀ k,
      ((henv.value_closed hc hdv).instL _).inst_eq' e₀ k]
    exact .delta hc hall hdv hst hsv hls hlen
  | extra hdf hal hsl hsr hst hls hlen =>
    intro k Γ W
    obtain ⟨h1, h2, h3⟩ := henv.eqn_closed hdf
    rw [(h1.instL _).inst_eq' e₀ k, (h2.instL _).inst_eq' e₀ k, (h3.instL _).inst_eq' e₀ k]
    exact .extra hdf hal hsl hsr hst hls hlen
  | bvarZeta hext hl => intro k Γ W; exact instN_bvarZeta henv h₀ hext W hl
  | letDF hext _ _ _ ihA ihv ihb =>
    intro k Γ W
    rw [inst_inst_zero]
    exact .letDF hext (ihA W) (ihv W) (ihb W.succ)
  | zeta hext _ _ ihv ihb =>
    intro k Γ W
    rw [inst_inst_zero, inst_inst_zero]
    exact .zeta hext (ihv W) (ihb W.succ)
  | natLitDF hext hnat _ ih =>
    intro k Γ W
    have h := ih W
    rw [(natLitToConstructor_closed _ 0).inst_eq' e₀ k] at h ⊢
    exact .natLitDF hext hnat h
  | strLitDF hext hstr _ ih =>
    intro k Γ W
    have h := ih W
    rw [(strLitToConstructor_closed _ 0).inst_eq' e₀ k] at h ⊢
    exact .strLitDF hext hstr h
  | projDF hext hlk hlkc hΓT _ hΔC hi hparams hindices hls1 hls2 hlsScope hctorScope _ _
      hrTys hstepDoms hstepBodies hr0 hsteps hrnext _ hfinal _ hallowed
      ihT ihsort ihs ihdep ihfield =>
    intro k Γ W
    exact projDF_transport (fun e => e.inst e₀ k) (fun e => e.inst e₀ (k + 1)) id
      (fun _ => rfl) (fun _ _ => by rw [List.map_id]; rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ _ => rfl) (fun B a => inst_inst_zero B a e₀ k)
      (fun B => hasLooseBVar_inst_lt B e₀ (Nat.succ_pos k))
      rfl rfl (fun _ h => h) (fun _ h => h) (fun _ h => h)
      (by rw [List.map_id]; exact ((henv.type_closed hlk).instL _).inst_eq' e₀ k)
      (by
        rw [List.map_id]
        exact ((hΓT.closed (henv.type_closed hlk)).instL _).inst_eq' e₀ k)
      (by rw [List.map_id]; exact ((henv.type_closed hlkc).instL _).inst_eq' e₀ k)
      (by rw [List.map_id]; rfl)
      hext hlk hlkc hΓT (fun hidden => ihT hidden W) hΔC hi hparams hindices hls1 hls2
      hlsScope hctorScope (ihsort W) (ihs W)
      hrTys hstepDoms hstepBodies hr0 hsteps hrnext
      (fun j hj hnp htest => ihdep j hj hnp htest W) hfinal (ihfield W) hallowed
  | projBeta hext hlk hlkc hΔC hls hi hargs hval haTys haDoms haBodies ha0 hasteps hanext
      _ _ _ ihargs ih1 ih2 =>
    intro k Γ W
    exact projBeta_transport (fun e => e.inst e₀ k) (fun e => e.inst e₀ (k + 1)) id
      (fun _ => rfl) (fun _ _ => by rw [List.map_id]; rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ _ => rfl) (fun B a => inst_inst_zero B a e₀ k) rfl rfl
      (by rw [List.map_id]; exact ((henv.type_closed hlkc).instL _).inst_eq' e₀ k)
      hext hlk hlkc hΔC hls hi hargs hval haTys haDoms haBodies ha0 hasteps hanext
      (fun j => ihargs j W) (ih1 W) (ih2 W)
  | structEta hext hlk hlkc hΔC hls hparams _ _ ihe ihs =>
    intro k Γ W
    exact structEta_transport (fun e => e.inst e₀ k) id (fun _ _ => by rw [List.map_id]; rfl)
      (fun _ _ => rfl) (fun _ _ _ => rfl) hext hlk hlkc hΔC hls hparams (ihe W) (ihs W)

/-- Substitution for the outermost hypothesis. -/
theorem TypedDefEq.inst_cdecl {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety} (henv : EnvClosed E eqs)
    {Γ : List LocalDecl} {A₀ a e₁ e₂ B : Expr}
    (H : TypedDefEq ext pg E eqs U safety (.cdecl A₀ :: Γ) e₁ e₂ B)
    (ha : TypedDefEq ext pg E eqs U safety Γ a a A₀) :
    TypedDefEq ext pg E eqs U safety Γ (e₁.inst a) (e₂.inst a) (B.inst a) :=
  TypedDefEq.instN henv (d₀ := .cdecl A₀) ha H .zero

/-- Substitution of the outermost `let` variable by its value (`zeta` inside a derivation). -/
theorem TypedDefEq.inst_ldecl {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety} (henv : EnvClosed E eqs)
    {Γ : List LocalDecl} {A₀ v e₁ e₂ B : Expr}
    (H : TypedDefEq ext pg E eqs U safety (.ldecl A₀ v :: Γ) e₁ e₂ B)
    (hv : TypedDefEq ext pg E eqs U safety Γ v v A₀) :
    TypedDefEq ext pg E eqs U safety Γ (e₁.inst v) (e₂.inst v) (B.inst v) :=
  TypedDefEq.instN henv (d₀ := .ldecl A₀ v) hv H .zero

/-! ## 7. Closedness of derivable judgments

The tool that discharges `EnvClosed` at admission: a declaration typed in the empty context is
closed (lean4lean's `IsDefEq.closedN'`). -/

/-- The type (and value) of a declaration have no loose bound variable beyond the context
below it. -/
def DeclClosed : LocalDecl → Nat → Prop
  | .cdecl A, n => A.ClosedN n
  | .ldecl A v, n => A.ClosedN n ∧ v.ClosedN n

/-- Every declaration of the context is closed over the context below it. -/
def CtxClosed : List LocalDecl → Prop
  | [] => True
  | d :: Γ => CtxClosed Γ ∧ DeclClosed d Γ.length

theorem LocalTyLookup.closed {Γ : List LocalDecl} {i : Nat} {A : Expr}
    (H : LocalTyLookup Γ i A) (hΓ : CtxClosed Γ) : i < Γ.length ∧ A.ClosedN Γ.length := by
  induction H with
  | zeroC => exact ⟨Nat.succ_pos _, hΓ.2.liftN 1 0⟩
  | zeroL => exact ⟨Nat.succ_pos _, hΓ.2.1.liftN 1 0⟩
  | succ _ ih =>
    obtain ⟨h1, h2⟩ := ih hΓ.1
    exact ⟨Nat.succ_lt_succ h1, h2.liftN 1 0⟩

theorem LocalValLookup.closed {Γ : List LocalDecl} {i : Nat} {val A : Expr}
    (H : LocalValLookup Γ i val A) (hΓ : CtxClosed Γ) :
    i < Γ.length ∧ val.ClosedN Γ.length ∧ A.ClosedN Γ.length := by
  induction H with
  | zero => exact ⟨Nat.succ_pos _, hΓ.2.2.liftN 1 0, hΓ.2.1.liftN 1 0⟩
  | succ _ ih =>
    obtain ⟨h1, h2, h3⟩ := ih hΓ.1
    exact ⟨Nat.succ_lt_succ h1, h2.liftN 1 0, h3.liftN 1 0⟩

/-- **Closedness.** Both sides and the type of a derivable judgment are closed over its
context. -/
theorem TypedDefEq.closedN {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety} (henv : EnvClosed E eqs)
    {Γ : List LocalDecl} {e₁ e₂ A : Expr} (H : TypedDefEq ext pg E eqs U safety Γ e₁ e₂ A) :
    CtxClosed Γ → e₁.ClosedN Γ.length ∧ e₂.ClosedN Γ.length ∧ A.ClosedN Γ.length := by
  induction H with
  | bvar hl =>
    intro hΓ
    obtain ⟨h1, h2⟩ := LocalTyLookup.closed hl hΓ
    exact ⟨h1, h1, h2⟩
  | symm _ ih => intro hΓ; obtain ⟨h1, h2, h3⟩ := ih hΓ; exact ⟨h2, h1, h3⟩
  | trans _ _ ih1 ih2 => intro hΓ; exact ⟨(ih1 hΓ).1, (ih2 hΓ).2.1, (ih1 hΓ).2.2⟩
  | sortDF => intro _; exact ⟨trivial, trivial, trivial⟩
  | constDF hc =>
    intro _
    exact ⟨trivial, trivial, ((henv.type_closed hc).instL _).mono (Nat.zero_le _)⟩
  | appDF _ _ ihf iha =>
    intro hΓ
    obtain ⟨hf, hf', _, hB⟩ := ihf hΓ
    obtain ⟨ha, ha', _⟩ := iha hΓ
    exact ⟨⟨hf, ha⟩, ⟨hf', ha'⟩, ClosedN.inst (k := 0) hB ha⟩
  | lamDF _ _ ihA ihb =>
    intro hΓ
    obtain ⟨hA, hA', _⟩ := ihA hΓ
    obtain ⟨hb, hb', hB⟩ := ihb ⟨hΓ, hA⟩
    exact ⟨⟨hA, hb⟩, ⟨hA', hb'⟩, ⟨hA, hB⟩⟩
  | forallEDF _ _ ihA ihb =>
    intro hΓ
    obtain ⟨hA, hA', _⟩ := ihA hΓ
    obtain ⟨hb, hb', _⟩ := ihb ⟨hΓ, hA⟩
    exact ⟨⟨hA, hb⟩, ⟨hA', hb'⟩, trivial⟩
  | defeqDF _ _ ih1 ih2 => intro hΓ; exact ⟨(ih2 hΓ).1, (ih2 hΓ).2.1, (ih1 hΓ).2.1⟩
  | beta _ _ ihe iha =>
    intro hΓ
    obtain ⟨ha, _, hA⟩ := iha hΓ
    obtain ⟨he, _, hB⟩ := ihe ⟨hΓ, hA⟩
    exact ⟨⟨⟨hA, he⟩, ha⟩, ClosedN.inst (k := 0) he ha, ClosedN.inst (k := 0) hB ha⟩
  | eta _ ih =>
    intro hΓ
    obtain ⟨he, _, hA, hB⟩ := ih hΓ
    exact ⟨⟨hA, he.liftN 1 0, Nat.succ_pos _⟩, he, hA, hB⟩
  | proofIrrel _ _ _ _ ih2 ih3 => intro hΓ; exact ⟨(ih2 hΓ).1, (ih3 hΓ).1, (ih2 hΓ).2.2⟩
  | delta hc _ hdv =>
    intro _
    exact ⟨trivial, ((henv.value_closed hc hdv).instL _).mono (Nat.zero_le _),
      ((henv.type_closed hc).instL _).mono (Nat.zero_le _)⟩
  | extra hdf =>
    intro _
    obtain ⟨h1, h2, h3⟩ := henv.eqn_closed hdf
    exact ⟨(h1.instL _).mono (Nat.zero_le _), (h2.instL _).mono (Nat.zero_le _),
      (h3.instL _).mono (Nat.zero_le _)⟩
  | bvarZeta _ hl =>
    intro hΓ
    obtain ⟨h1, h2, h3⟩ := LocalValLookup.closed hl hΓ
    exact ⟨h1, h2, h3⟩
  | letDF _ _ _ _ ihA ihv ihb =>
    intro hΓ
    obtain ⟨hA, hA', _⟩ := ihA hΓ
    obtain ⟨hv, hv', _⟩ := ihv hΓ
    obtain ⟨hb, hb', hB⟩ := ihb ⟨hΓ, hA, hv⟩
    exact ⟨⟨hA, hv, hb⟩, ⟨hA', hv', hb'⟩, ClosedN.inst (k := 0) hB hv⟩
  | zeta _ _ _ ihv ihb =>
    intro hΓ
    obtain ⟨hv, _, hA⟩ := ihv hΓ
    obtain ⟨hb, _, hB⟩ := ihb ⟨hΓ, hA, hv⟩
    exact ⟨⟨hA, hv, hb⟩, ClosedN.inst (k := 0) hb hv, ClosedN.inst (k := 0) hB hv⟩
  | natLitDF => intro _; exact ⟨trivial, natLitToConstructor_closed _ _, trivial⟩
  | strLitDF => intro _; exact ⟨trivial, strLitToConstructor_closed _ _, trivial⟩
  | projDF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihs _ ihfield =>
    intro hΓ
    exact ⟨(ihs hΓ).1, (ihs hΓ).2.1, (ihfield hΓ).1⟩
  | projBeta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 =>
    intro hΓ
    exact ⟨(ih1 hΓ).1, (ih2 hΓ).1, (ih2 hΓ).2.2⟩
  | structEta _ _ _ _ _ _ _ _ ihe ihs =>
    intro hΓ
    exact ⟨(ihe hΓ).1, (ihs hΓ).1, (ihe hΓ).2.2⟩

/-- Weakening from the empty context (lean4lean's `IsDefEq.weak0`). -/
theorem TypedDefEq.weak0 {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {safety : DefinitionSafety} (henv : EnvClosed E eqs)
    {e₁ e₂ A : Expr} (H : TypedDefEq ext pg E eqs U safety [] e₁ e₂ A)
    (Γ : List LocalDecl) : TypedDefEq ext pg E eqs U safety Γ e₁ e₂ A := by
  have h := TypedDefEq.weakN henv H (LiftCtx.zero Γ rfl)
  obtain ⟨h1, h2, h3⟩ := TypedDefEq.closedN henv H trivial
  rwa [List.append_nil, h1.liftN_eq (Nat.le_refl 0), h2.liftN_eq (Nat.le_refl 0),
    h3.liftN_eq (Nat.le_refl 0)] at h

/-- Adding a declaration with closed signature and value keeps the environment closed. -/
theorem EnvClosed.extend {E : Env} {eqs : Equation → Prop} (h : EnvClosed E eqs)
    {ci : ConstInfo} (hty : ci.type.ClosedN 0)
    (hval : ∀ v, ci.deltaValue? = some v → v.ClosedN 0) : EnvClosed (E.extend ci) eqs where
  type_closed := by
    intro c ci' hc
    rcases Env.lookup_extend_cases hc with rfl | hc
    · exact hty
    · exact h.type_closed hc
  value_closed := by
    intro c ci' val hc hv
    rcases Env.lookup_extend_cases hc with rfl | hc
    · exact hval val hv
    · exact h.value_closed hc hv
  eqn_closed := h.eqn_closed

theorem envClosed_empty : EnvClosed Env.empty (fun _ => False) where
  type_closed := fun h => by cases h
  value_closed := fun h => by cases h
  eqn_closed := fun h => h.elim

/-! ## 8. Controls -/

namespace MetatheoryControl

/-! ### Positive: the three operations on concrete derivations, and `let` -/

/-- `fun (α : Sort l) (x : α) => x`. -/
def idVal (l : VLevel) : Expr := .lam (.sort l) (.lam (.bvar 0) (.bvar 0))

/-- `(α : Sort l) → α → α`. -/
def idTy (l : VLevel) : Expr := .forallE (.sort l) (.forallE (.bvar 0) (.bvar 1))

theorem id_poly (pg : ProjGuardPolicy) :
    TypedHasType false pg Env.empty (fun _ => False) 1 .safe [] (idVal (.param 0))
      (idTy (.param 0)) :=
  .lamDF (.sortDF (by decide) (by decide) rfl) (.lamDF (.bvar .zeroC) (.bvar .zeroC))

/-- Level instantiation `u := 0` of the polymorphic identity is the specification's own
`positive_control_prop_id`. -/
theorem id_instL (pg : ProjGuardPolicy) :
    TypedHasType false pg Env.empty (fun _ => False) 0 .safe [] (idVal .zero) (idTy .zero) :=
  TypedDefEq.instL_core (us := [.zero]) (by decide) (id_poly pg)

/-- The inner identity `[α : Prop] ⊢ fun (x : α) => x : α → α`. -/
theorem id_inner (pg : ProjGuardPolicy) :
    TypedHasType false pg Env.empty (fun _ => False) 0 .safe [.cdecl (.sort .zero)]
      (.lam (.bvar 0) (.bvar 0)) (.forallE (.bvar 0) (.bvar 1)) :=
  .lamDF (.bvar .zeroC) (.bvar .zeroC)

/-- Weakening it below a new top declaration shifts `α` to index 1. -/
theorem id_inner_weak (pg : ProjGuardPolicy) (d : LocalDecl) :
    TypedHasType false pg Env.empty (fun _ => False) 0 .safe [d, .cdecl (.sort .zero)]
      (.lam (.bvar 1) (.bvar 0)) (.forallE (.bvar 1) (.bvar 2)) :=
  TypedDefEq.weak envClosed_empty d (id_inner pg)

/-- `(p : Prop) → p` is a proposition. -/
theorem falseExpr_prop (pg : ProjGuardPolicy) :
    TypedHasType false pg Env.empty (fun _ => False) 0 .safe [] falseExpr (.sort .zero) :=
  .defeqDF (A := .sort (.imax (.succ .zero) .zero)) (.sortDF ⟨trivial, trivial⟩ trivial
      VLevel.imax_zero)
    (.forallEDF (.sortDF trivial trivial rfl) (.bvar .zeroC))

/-- Substituting it for `α`. -/
theorem id_inst_cdecl (pg : ProjGuardPolicy) :
    TypedHasType false pg Env.empty (fun _ => False) 0 .safe []
      (.lam falseExpr (.bvar 0)) (.forallE falseExpr falseExpr) :=
  TypedDefEq.inst_cdecl envClosed_empty (id_inner pg) (falseExpr_prop pg)

/-- The same identity under `let α : Prop := (p : Prop) → p`. -/
theorem id_inner_let (pg : ProjGuardPolicy) :
    TypedHasType false pg Env.empty (fun _ => False) 0 .safe [.ldecl (.sort .zero) falseExpr]
      (.lam (.bvar 0) (.bvar 0)) (.forallE (.bvar 0) (.bvar 1)) :=
  .lamDF (.bvar .zeroL) (.bvar .zeroC)

/-- Substituting the `let` value for its variable. -/
theorem id_inst_ldecl (pg : ProjGuardPolicy) :
    TypedHasType false pg Env.empty (fun _ => False) 0 .safe []
      (.lam falseExpr (.bvar 0)) (.forallE falseExpr falseExpr) :=
  TypedDefEq.inst_ldecl envClosed_empty (id_inner_let pg) (falseExpr_prop pg)

/-- The `let` variable unfolds to its value (`bvarZeta`); substituting the value turns the
unfolding into reflexivity. -/
theorem zeta_inst_ldecl (pg : ProjGuardPolicy) :
    TypedDefEq true pg Env.empty (fun _ => False) 0 .safe [] falseExpr falseExpr (.sort .zero) :=
  TypedDefEq.inst_ldecl envClosed_empty (.bvarZeta rfl .zero) (TypedDefEq.toExt (falseExpr_prop pg))

/-- **`let`, positive control:** `let x : Prop := (p : Prop) → p; x` is congruent to itself
(`letDF`) and reduces to its value (`zeta`). -/
theorem let_zeta (pg : ProjGuardPolicy) :
    TypedDefEq true pg Env.empty (fun _ => False) 0 .safe []
      (.letE (.sort .zero) falseExpr (.bvar 0)) (.letE (.sort .zero) falseExpr (.bvar 0))
      (.sort .zero) ∧
    TypedDefEq true pg Env.empty (fun _ => False) 0 .safe []
      (.letE (.sort .zero) falseExpr (.bvar 0)) falseExpr (.sort .zero) :=
  ⟨.letDF rfl (.sortDF (l := .zero) (l' := .zero) trivial trivial rfl) (falseExpr_prop pg).toExt
      (.bvar .zeroL),
    .zeta rfl (falseExpr_prop pg).toExt (.bvar .zeroL)⟩

/-! ### Negative: `projDF` under `semEqZero` is not stable under level instantiation

`S.{u} : Sort u` is a one-field structure `S.mk.{u} : Prop → S.{u}`, and `c.{u} : S.{u}`. Under
`semEqZero` the guard holds for `S.{u}`, since `Sort u` is not always `Prop`, so `c.{u}.1 : Prop`
is derivable. At `u := 0` the structure is a proposition and its field type `Prop` lives in
`Sort 1`, so the guard fails for the instance. Under `strictNeverZero` `c.{u}.1` is refused
already, and the guard is stable. The environment is closed, so it satisfies every hypothesis of
`TypedDefEq.instL` except `ProjGuardStable`. It is not admissible: the kernel's inductive check
refuses a field of sort `Sort 1` in a structure of sort `Sort u`. -/

def kS : Name := `S
def kMk : Name := `S.mk
def kC : Name := `c

/-- `S.mk.{u} : Prop → S.{u}`. -/
def mkTy : Expr := .forallE (.sort .zero) (.const kS [.param 0])
def sInfo : ConstInfo := .inductInfo kS 1 (.sort (.param 0)) 0 0 0 [kS] [kMk] false false false
def mkInfo : ConstInfo := .ctorInfo kMk 1 mkTy kS 0 0 1 false
def cInfo : ConstInfo := .axiomInfo kC 1 (.const kS [.param 0]) false
def wEnv : Env := ((Env.empty.extend sInfo).extend mkInfo).extend cInfo

theorem wEnv_lookup_S : wEnv.lookup kS = some sInfo := by
  simp [wEnv, Env.extend, Env.empty, sInfo, mkInfo, cInfo, ConstInfo.name, kS, kMk, kC]

theorem wEnv_lookup_mk : wEnv.lookup kMk = some mkInfo := by
  simp [wEnv, Env.extend, Env.empty, sInfo, mkInfo, cInfo, ConstInfo.name, kS, kMk, kC]

theorem wEnv_lookup_c : wEnv.lookup kC = some cInfo := by
  simp [wEnv, Env.extend, Env.empty, sInfo, mkInfo, cInfo, ConstInfo.name, kS, kMk, kC]

theorem wEnv_closed : EnvClosed wEnv (fun _ => False) :=
  ((envClosed_empty.extend (ci := sInfo) trivial (fun _ h => by cases h)).extend
    (ci := mkInfo) ⟨trivial, trivial⟩ (fun _ h => by cases h)).extend
    (ci := cInfo) trivial (fun _ h => by cases h)

theorem param_not_zero : ¬ (VLevel.param 0 ≈ VLevel.zero) := by
  intro h
  have := VLevel.equiv_def.mp h [1]
  simp [VLevel.eval] at this

theorem projGuardStable_semEqZero_fails : ¬ ProjGuardStable .semEqZero [.zero] :=
  fun h => h (.param 0) param_not_zero rfl

theorem const_S_sort (Γ : List LocalDecl) :
    TypedDefEq true .semEqZero wEnv (fun _ => False) 1 .safe Γ
      (.const kS [.param 0]) (.const kS [.param 0]) (.sort (.param 0)) :=
  TypedDefEq.constDF wEnv_lookup_S ⟨fun h => (by cases h), fun h => (by cases h)⟩ (by decide)
    (by decide) (by decide) rfl (forall₂_equiv_refl _)

/-- `c.{u}.1 : Prop` under `semEqZero`. -/
theorem proj_poly :
    TypedDefEq true .semEqZero wEnv (fun _ => False) 1 .safe []
      (.proj kS 0 (.const kC [.param 0])) (.proj kS 0 (.const kC [.param 0])) (.sort .zero) :=
  TypedDefEq.projLiteral (ls := [.param 0]) (params := []) (indices := [])
    (ΓT := []) (lT := .param 0) (ΔC := [.sort .zero]) (BC := .const kS [.param 0])
    (fieldLvl := .succ .zero) (rTys := [mkTy]) (stepDoms := []) (stepBodies := [])
    (finalBody := .const kS [.param 0])
    rfl wEnv_lookup_S wEnv_lookup_mk rfl rfl (by decide) rfl rfl rfl rfl (by decide)
    (by decide) (const_S_sort [])
    (TypedDefEq.constDF wEnv_lookup_c ⟨fun h => (by cases h), fun h => (by cases h)⟩ (by decide)
      (by decide) (by decide) rfl (forall₂_equiv_refl _))
    rfl rfl rfl rfl (fun k => k.elim0) (fun k => k.elim0) (fun k => k.elim0) rfl
    (.sortDF trivial trivial rfl)
    (Or.inl param_not_zero)

/-- At `u := 0`, `projDF`'s guard fails for the instance's levels: the structure's sort is
`Sort 0` and its field's sort `Sort 1`. -/
theorem proj_inst_guard_fails :
    ¬ projFieldAllowed .semEqZero ((VLevel.param 0).inst [.zero]) (.succ .zero) := by
  rintro (h | h)
  · exact h rfl
  · have := VLevel.equiv_def.mp h []; simp [VLevel.eval] at this

/-- Under `strictNeverZero` the same guard refuses `c.{u}.1` before any instantiation. -/
theorem proj_poly_guard_strict :
    ¬ projFieldAllowed .strictNeverZero (.param 0) (.succ .zero) := by
  rintro (h | h)
  · exact h [] (by simp [VLevel.eval])
  · have := VLevel.equiv_def.mp h []; simp [VLevel.eval] at this

/-! ### The dependence test is stable only above the field binder

The three operations act on a step body above its field binder (cutoff `k + 1 ≥ 1`), where
`hasLooseBVar_liftN_lt` and `hasLooseBVar_inst_lt` apply. At the field binder itself the test
does change, so the cutoff condition is needed. -/

/-- A lift at cutoff `0` moves the field variable away: the body `x` depends on the field `x`,
its lift does not. -/
theorem hasLooseBVar_lift_at_field :
    (Expr.bvar 0).hasLooseBVar 0 = true ∧ ((Expr.bvar 0).liftN 1 0).hasLooseBVar 0 = false :=
  ⟨rfl, rfl⟩

/-- Instantiating the field variable itself removes the dependence. -/
theorem hasLooseBVar_inst_at_field :
    (Expr.bvar 0).hasLooseBVar 0 = true ∧
      ((Expr.bvar 0).inst (.sort .zero) 0).hasLooseBVar 0 = false :=
  ⟨rfl, rfl⟩

end MetatheoryControl

end Mettapedia.Languages.Lean.Spec
