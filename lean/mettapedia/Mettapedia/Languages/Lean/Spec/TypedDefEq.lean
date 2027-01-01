module

public import Mettapedia.Languages.Lean.Spec.Env
public import Mettapedia.Languages.Lean.Spec.Inductive

/-!
# Lean's typed definitional equality

`TypedDefEq ext pg E eqs U safety Γ e₁ e₂ A` is Lean's definitional equality as one typed
judgment `Γ ⊢ e₁ ≡ e₂ : A`, over `Spec.Expr`, in the environment `E` with the registered closed
equations `eqs`, for a declaration with `U` universe parameters checked at safety `safety`.
Typing is its diagonal (`TypedHasType`).

* **The core** (`ext = false`): lean4lean's thirteen rules of `VEnv.IsDefEq` (Carneiro's
  declarative judgment), with constants and unfoldings of definitions (`delta`) read from `E`
  and equations from `eqs` (`extra`), each allowed at the declaration's safety: recursor
  computation, lean4lean's recursor-based structure
  eta, and the quotient's computation rule, which the quotient's declaration registers
  (`quotEqn`), as the kernel reduces `Quot.lift` on `Quot.mk` in its core weak-head normalization
  once the quotient is initialized. Every core derivation over a context of hypotheses erases to
  lean4lean's judgment (`TypedDefEq.toLean4Lean`).
* **Lean's extensions** (`ext = true`): `let` (`letDF`, `zeta`, `bvarZeta`), literals (`natLitDF`,
  `strLitDF`, for the Prelude's `Nat` and a declared `String`), projections (`projDF`, typed
  along the constructor's telescope as Lean's kernel infers them, under a projection policy `pg`;
  `projBeta`) and structure eta (`structEta`, stated with projections as the kernel states it).
  The K-rule is derived from proof irrelevance (`TypedDefEq.kLike`).
* **Declarations** (`TypedDeclStep`, `TypedEnvExt`): axioms (under a whitelist, the standard
  axioms only with their canonical statements), definitions, theorems, opaque constants, blocks
  of mutual `partial` or `unsafe` definitions, the quotient (one declaration after `Eq`,
  `Env.addQuot` with `quotEqn`), and inductive blocks, which install exactly the records and
  equations they generate once they pass the block check over this judgment (`typedJ`,
  `Block.WF`) and are laid out as the kernel lays them out (`Block.LaidOut`), under a safety and
  axiom policy. Each is checked at the safety the kernel checks it at.
* **Controls**: the polymorphic identity at `Prop`, refused admissions (an axiom outside the
  whitelist, `propext : False` under a whitelist, an unsafe constant in a safe declaration, a
  forged quotient constant, a theorem in `Type`), and projections out of a recursive indexed
  structure and past a field the rest of the telescope does not depend on.
-/

open Lean (DefinitionSafety QuotKind)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

open Lean4Lean

/-- The Prelude's `Nat`: the inductive type the literal rules ask for. -/
def natInductInfo : ConstInfo :=
  .inductInfo natName 0 (.sort (.succ .zero)) 0 0 0 [natName] [natZeroName, natSuccName]
    true false false

/-- The binder types and the final sort of a type that is written as `n` products over a sort. -/
def Expr.arity? (n : Nat) (T : Expr) : Option (List Expr × VLevel) :=
  match T.peelForall n with
  | some (Δ, .sort l) => some (Δ, l)
  | _ => none

theorem Expr.arity?_forallTel (Δ : List Expr) (l : VLevel) :
    (Expr.forallTel Δ (.sort l)).arity? Δ.length = some (Δ, l) := by
  rw [Expr.arity?, Expr.peelForall_forallTel]

/-- **The telescope a type former's declared type stands for**: `n` products with the binder types
`Δ` over `Sort l`, for a type `T` with `uvars` universe parameters. Either `T` is written in this
form, or it is not, and then the telescope is closed and its levels are in scope; that `T` is equal
to it is a premise of the judgment (`TypedDefEq.projDF`). -/
structure Expr.ArityForm (T : Expr) (uvars n : Nat) (Δ : List Expr) (l : VLevel) : Prop where
  length : Δ.length = n
  form : T = Expr.forallTel Δ (.sort l) ∨
    T.arity? n = none ∧ (Expr.forallTel Δ (.sort l)).ClosedN 0 ∧
      (Expr.forallTel Δ (.sort l)).LevelWF uvars

theorem Expr.ArityForm.literal {uvars n : Nat} {Δ : List Expr} {l : VLevel} (h : Δ.length = n) :
    (Expr.forallTel Δ (.sort l)).ArityForm uvars n Δ l :=
  ⟨h, .inl rfl⟩

theorem Expr.arity?_literal {n : Nat} {Δ : List Expr} {l : VLevel} (h : Δ.length = n) :
    (Expr.forallTel Δ (.sort l)).arity? n = some (Δ, l) :=
  h ▸ Expr.arity?_forallTel Δ l

/-- A type written as `n` products over a sort is the telescope it stands for. -/
theorem Expr.ArityForm.eq_of_written {T : Expr} {uvars n : Nat} {Δ : List Expr} {l : VLevel}
    (h : T.ArityForm uvars n Δ l) (written : (T.arity? n).isSome = true) :
    T = Expr.forallTel Δ (.sort l) := by
  rcases h.form with rfl | ⟨none, -⟩
  · rfl
  · rw [none] at written; cases written

/-- A written telescope stands for no other one. -/
theorem Expr.ArityForm.literal_eq {uvars n : Nat} {Δ Δ' : List Expr} {l l' : VLevel}
    (h : (Expr.forallTel Δ (.sort l)).ArityForm uvars n Δ' l') (length : Δ.length = n) :
    Δ = Δ' ∧ l = l' := by
  have found := Expr.arity?_literal (l := l) length
  rw [h.eq_of_written (by rw [found]; rfl), Expr.arity?_literal h.length] at found
  cases found
  exact ⟨rfl, rfl⟩

/-- **Lean's typed definitional equality** `Γ ⊢ e₁ ≡ e₂ : A`. -/
inductive TypedDefEq (ext : Bool) (pg : ProjGuardPolicy)
    (E : Env) (eqs : Equation → Prop) (U : Nat) (safety : DefinitionSafety) :
    List LocalDecl → Expr → Expr → Expr → Prop where
  | bvar {Γ i A} :
      LocalTyLookup Γ i A →
      TypedDefEq ext pg E eqs U safety Γ (.bvar i) (.bvar i) A
  | symm {Γ e₁ e₂ A} :
      TypedDefEq ext pg E eqs U safety Γ e₁ e₂ A →
      TypedDefEq ext pg E eqs U safety Γ e₂ e₁ A
  | trans {Γ e₁ e₂ e₃ A} :
      TypedDefEq ext pg E eqs U safety Γ e₁ e₂ A →
      TypedDefEq ext pg E eqs U safety Γ e₂ e₃ A →
      TypedDefEq ext pg E eqs U safety Γ e₁ e₃ A
  | sortDF {Γ l l'} :
      l.WF U → l'.WF U → l ≈ l' →
      TypedDefEq ext pg E eqs U safety Γ (.sort l) (.sort l') (.sort (.succ l))
  | constDF {Γ c ci ls ls'} :
      E.lookup c = some ci →
      constAllowed safety ci →
      ci.type.LevelWF ci.uvars →
      (∀ l ∈ ls, l.WF U) →
      (∀ l ∈ ls', l.WF U) →
      ls.length = ci.uvars →
      List.Forall₂ (· ≈ ·) ls ls' →
      TypedDefEq ext pg E eqs U safety Γ (.const c ls) (.const c ls') (ci.type.instL ls)
  | appDF {Γ f f' a a' A B} :
      TypedDefEq ext pg E eqs U safety Γ f f' (.forallE A B) →
      TypedDefEq ext pg E eqs U safety Γ a a' A →
      TypedDefEq ext pg E eqs U safety Γ (.app f a) (.app f' a') (B.inst a)
  | lamDF {Γ A A' u body body' B} :
      TypedDefEq ext pg E eqs U safety Γ A A' (.sort u) →
      TypedDefEq ext pg E eqs U safety (.cdecl A :: Γ) body body' B →
      TypedDefEq ext pg E eqs U safety Γ (.lam A body) (.lam A' body') (.forallE A B)
  | forallEDF {Γ A A' u body body' v} :
      TypedDefEq ext pg E eqs U safety Γ A A' (.sort u) →
      TypedDefEq ext pg E eqs U safety (.cdecl A :: Γ) body body' (.sort v) →
      TypedDefEq ext pg E eqs U safety Γ (.forallE A body) (.forallE A' body') (.sort (.imax u v))
  | defeqDF {Γ A B u e₁ e₂} :
      TypedDefEq ext pg E eqs U safety Γ A B (.sort u) →
      TypedDefEq ext pg E eqs U safety Γ e₁ e₂ A →
      TypedDefEq ext pg E eqs U safety Γ e₁ e₂ B
  | beta {Γ A e e' B} :
      TypedDefEq ext pg E eqs U safety (.cdecl A :: Γ) e e B →
      TypedDefEq ext pg E eqs U safety Γ e' e' A →
      TypedDefEq ext pg E eqs U safety Γ (.app (.lam A e) e') (e.inst e') (B.inst e')
  | eta {Γ A B e} :
      TypedDefEq ext pg E eqs U safety Γ e e (.forallE A B) →
      TypedDefEq ext pg E eqs U safety Γ (.lam A (.app e.lift (.bvar 0))) e (.forallE A B)
  | proofIrrel {Γ p h h'} :
      TypedDefEq ext pg E eqs U safety Γ p p (.sort .zero) →
      TypedDefEq ext pg E eqs U safety Γ h h p →
      TypedDefEq ext pg E eqs U safety Γ h' h' p →
      TypedDefEq ext pg E eqs U safety Γ h h' p
  | delta {Γ c ci val ls} :
      E.lookup c = some ci →
      constAllowed safety ci →
      ci.deltaValue? = some val →
      ci.type.LevelWF ci.uvars →
      val.LevelWF ci.uvars →
      (∀ l ∈ ls, l.WF U) →
      ls.length = ci.uvars →
      TypedDefEq ext pg E eqs U safety Γ (.const c ls) (val.instL ls) (ci.type.instL ls)
  | extra {Γ df ls} :
      eqs df →
      eqAllowed safety df →
      df.lhs.LevelWF df.uvars →
      df.rhs.LevelWF df.uvars →
      df.type.LevelWF df.uvars →
      (∀ l ∈ ls, l.WF U) →
      ls.length = df.uvars →
      TypedDefEq ext pg E eqs U safety Γ (df.lhs.instL ls) (df.rhs.instL ls) (df.type.instL ls)
  -- Lean's extensions (`ext = true`)
  | bvarZeta {Γ i val ty} :
      ext = true →
      LocalValLookup Γ i val ty →
      TypedDefEq ext pg E eqs U safety Γ (.bvar i) val ty
  | letDF {Γ A A' u v v' b b' B} :
      ext = true →
      TypedDefEq ext pg E eqs U safety Γ A A' (.sort u) →
      TypedDefEq ext pg E eqs U safety Γ v v' A →
      TypedDefEq ext pg E eqs U safety (.ldecl A v :: Γ) b b' B →
      TypedDefEq ext pg E eqs U safety Γ (.letE A v b) (.letE A' v' b') (B.inst v)
  | zeta {Γ A v b B} :
      ext = true →
      TypedDefEq ext pg E eqs U safety Γ v v A →
      TypedDefEq ext pg E eqs U safety (.ldecl A v :: Γ) b b B →
      TypedDefEq ext pg E eqs U safety Γ (.letE A v b) (b.inst v) (B.inst v)
  | natLitDF {Γ n} :
      ext = true →
      E.lookup natName = some natInductInfo →
      TypedDefEq ext pg E eqs U safety Γ (natLitToConstructor n) (natLitToConstructor n)
        (.const natName []) →
      TypedDefEq ext pg E eqs U safety Γ (.lit (.natVal n)) (natLitToConstructor n)
        (.const natName [])
  | strLitDF {Γ s} :
      ext = true →
      (∃ ci, E.lookup stringName = some ci ∧ constAllowed safety ci) →
      TypedDefEq ext pg E eqs U safety Γ (strLitToConstructor s) (strLitToConstructor s)
        (.const stringName []) →
      TypedDefEq ext pg E eqs U safety Γ (.lit (.strVal s)) (strLitToConstructor s)
        (.const stringName [])
  /-- Projection typing, as the kernel's projection inference: the structure's type is an
  inductive type with exactly one constructor, applied to its parameters and then its indices
  (nested, recursive and mutual types included). The structure's sort is the type former's
  declared sort instantiated at the use's levels (`lT.inst ls`), as the kernel infers it from the
  declared type, never a sort reached by conversion of the structure's type. The declared type `T`
  itself may be a definition that stands for a telescope over a sort: where it is not written in
  this form (`T.arity?`), it is equal to such a telescope at the use's levels. A structure declared
  at a definition of `Type` has its projections, and one declared at a definition of `Prop` is a
  proposition like any other. The constructor's type is instantiated with
  the parameters and walked literally over the fields before `i`, each instantiated with its
  projection, as the kernel's walk reads a declared telescope. Unless the policy rules the
  structure out of `Prop`, the projected field must be a proposition, and so must every earlier
  field on which the rest of the telescope depends (its step body mentions the bound variable
  `0`). Safety is checked where constants are typed, as in Lean's kernel, and is not re-checked at
  projections. The constructor's declared type is literally a telescope: the kernel admits no
  constructor whose type only unfolds to one. -/
  | projDF {Γ tn indU T nP nI nN allNms isRec isRefl uInd ctorNm ctorU nF uCtor
            i ls params indices s₁ s₂ fieldLvl fieldTy}
      {ΓT ΔC : List Expr} {lT vT : VLevel} {BC : Expr}
      {rTys stepDoms stepBodies : List Expr} {finalBody : Expr} :
      ext = true →
      E.lookup tn = some (.inductInfo tn indU T nP nI nN allNms [ctorNm] isRec isRefl uInd) →
      E.lookup ctorNm = some (.ctorInfo ctorNm ctorU (Expr.forallTel ΔC BC) tn 0 nP nF uCtor) →
      T.ArityForm indU (nP + nI) ΓT lT →
      (T.arity? (nP + nI) = none →
        TypedDefEq ext pg E eqs U safety Γ (T.instL ls) ((Expr.forallTel ΓT (.sort lT)).instL ls)
          (.sort vT)) →
      ΔC.length = nP + nF →
      i < nF →
      params.length = nP →
      indices.length = nI →
      ls.length = indU →
      ls.length = ctorU →
      (∀ l ∈ ls, l.WF U) →
      (Expr.forallTel ΔC BC).LevelWF ctorU →
      TypedDefEq ext pg E eqs U safety Γ
        ((Expr.const tn ls).appN (params ++ indices))
        ((Expr.const tn ls).appN (params ++ indices))
        (.sort (lT.inst ls)) →
      TypedDefEq ext pg E eqs U safety Γ s₁ s₂ ((Expr.const tn ls).appN (params ++ indices)) →
      rTys.length = nP + i + 1 →
      stepDoms.length = nP + i →
      stepBodies.length = nP + i →
      rTys[0]? = some ((Expr.forallTel ΔC BC).instL ls) →
      (∀ k : Fin (nP + i),
        rTys[k.val]? = some (.forallE (stepDoms.getD k.val (.sort .zero))
          (stepBodies.getD k.val (.sort .zero)))) →
      (∀ k : Fin (nP + i),
        rTys[k.val + 1]? = some ((stepBodies.getD k.val (.sort .zero)).inst
          ((params ++ (List.range i).map (fun j => Expr.proj tn j s₁)).getD k.val
            (.sort .zero)))) →
      (∀ k : Fin (nP + i),
        nP ≤ k.val → ¬ projStructNeverProp pg (lT.inst ls) →
        (stepBodies.getD k.val (.sort .zero)).hasLooseBVar 0 = true →
        TypedDefEq ext pg E eqs U safety Γ
          (stepDoms.getD k.val (.sort .zero)) (stepDoms.getD k.val (.sort .zero)) (.sort .zero)) →
      rTys[nP + i]? = some (.forallE fieldTy finalBody) →
      TypedDefEq ext pg E eqs U safety Γ fieldTy fieldTy (.sort fieldLvl) →
      projFieldAllowed pg (lT.inst ls) fieldLvl →
      TypedDefEq ext pg E eqs U safety Γ (.proj tn i s₁) (.proj tn i s₂) fieldTy
  /-- A projection of a constructor application is its field, as the kernel's projection
  reduction does on the terms its projection inference accepts: the projection and the field are
  typed at one type, and the constructor's arguments are typed along the constructor's declared
  telescope, walked literally. The type former's declared type `T` plays no part. -/
  | projBeta {Γ tn indU T nP nI nN allNms isRec isRefl uInd ctorNm ctorU nF uCtor
              i ls args fieldTy val}
      {ΔC : List Expr} {BC : Expr} {aTys aDoms aBodies : List Expr} :
      ext = true →
      E.lookup tn = some (.inductInfo tn indU T nP nI nN allNms [ctorNm] isRec isRefl uInd) →
      E.lookup ctorNm = some (.ctorInfo ctorNm ctorU (Expr.forallTel ΔC BC) tn 0 nP nF uCtor) →
      ΔC.length = nP + nF →
      ls.length = ctorU →
      i < nF →
      args.length = nP + nF →
      args[nP + i]? = some val →
      aTys.length = nP + nF + 1 →
      aDoms.length = nP + nF →
      aBodies.length = nP + nF →
      aTys[0]? = some ((Expr.forallTel ΔC BC).instL ls) →
      (∀ k : Fin (nP + nF),
        aTys[k.val]? = some (.forallE (aDoms.getD k.val (.sort .zero))
          (aBodies.getD k.val (.sort .zero)))) →
      (∀ k : Fin (nP + nF),
        aTys[k.val + 1]? = some ((aBodies.getD k.val (.sort .zero)).inst
          (args.getD k.val (.sort .zero)))) →
      (∀ k : Fin (nP + nF),
        TypedDefEq ext pg E eqs U safety Γ
          (args.getD k.val (.sort .zero)) (args.getD k.val (.sort .zero))
          (aDoms.getD k.val (.sort .zero))) →
      TypedDefEq ext pg E eqs U safety Γ
        (.proj tn i ((Expr.const ctorNm ls).appN args))
        (.proj tn i ((Expr.const ctorNm ls).appN args))
        fieldTy →
      TypedDefEq ext pg E eqs U safety Γ val val fieldTy →
      TypedDefEq ext pg E eqs U safety Γ (.proj tn i ((Expr.const ctorNm ls).appN args)) val fieldTy
  /-- Structure eta, as the kernel's definitional equality states it: for an inductive type with
  exactly one constructor, no indices and no recursive occurrence in its block, a term `e` of the
  type applied to its parameters is the constructor applied to those parameters and to the
  projections of `e`: `e ≡ C.{ls} params (e.0) … (e.(n-1)) : T.{ls} params`, where `n` is the
  constructor's number of fields. Both sides are typed by the premises, and the sort of the type
  is not restricted. The type former's declared type `T` plays no part of its own: the projections
  on the right are typed only where it stands for a telescope over a sort (`projDF`). The
  constructor's declared type is literally a telescope. lean4lean's theory has no projections and
  states structure eta
  with projections defined by the recursor, so the correspondence of this rule to lean4lean
  depends on a translation of projections there, which is an open question. -/
  | structEta {Γ tn indU T nP nN allNms isRefl uInd ctorNm ctorU nF uCtor ls params e}
      {ΔC : List Expr} {BC : Expr} :
      ext = true →
      E.lookup tn = some (.inductInfo tn indU T nP 0 nN allNms [ctorNm] false isRefl uInd) →
      E.lookup ctorNm = some (.ctorInfo ctorNm ctorU (Expr.forallTel ΔC BC) tn 0 nP nF uCtor) →
      ΔC.length = nP + nF →
      ls.length = indU →
      params.length = nP →
      TypedDefEq ext pg E eqs U safety Γ e e ((Expr.const tn ls).appN params) →
      TypedDefEq ext pg E eqs U safety Γ
        ((Expr.const ctorNm ls).appN
          (params ++ (List.range nF).map (fun j => Expr.proj tn j e)))
        ((Expr.const ctorNm ls).appN
          (params ++ (List.range nF).map (fun j => Expr.proj tn j e)))
        ((Expr.const tn ls).appN params) →
      TypedDefEq ext pg E eqs U safety Γ e
        ((Expr.const ctorNm ls).appN
          (params ++ (List.range nF).map (fun j => Expr.proj tn j e)))
        ((Expr.const tn ls).appN params)

/-- Typing is the diagonal of `TypedDefEq`. -/
abbrev TypedHasType (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqs : Equation → Prop)
    (U : Nat) (safety : DefinitionSafety) (Γ : List LocalDecl) (e A : Expr) : Prop :=
  TypedDefEq ext pg E eqs U safety Γ e e A

/-- **Projection typing where the type former's declared type is written as a telescope over a
sort**: the form of `TypedDefEq.projDF` in which nothing is asked of that type. -/
theorem TypedDefEq.projLiteral {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {U : Nat} {safety : DefinitionSafety} {Γ : List LocalDecl} {tn : Name} {indU nP nI nN : Nat}
    {allNms : List Name} {isRec isRefl uInd : Bool} {ctorNm : Name} {ctorU nF : Nat} {uCtor : Bool}
    {i : Nat} {ls : List VLevel} {params indices : List Expr} {s₁ s₂ : Expr} {fieldLvl : VLevel}
    {fieldTy : Expr} {ΓT ΔC : List Expr} {lT : VLevel} {BC : Expr}
    {rTys stepDoms stepBodies : List Expr} {finalBody : Expr}
    (hext : ext = true)
    (hl : E.lookup tn = some (.inductInfo tn indU (Expr.forallTel ΓT (.sort lT)) nP nI nN allNms
      [ctorNm] isRec isRefl uInd))
    (hlc : E.lookup ctorNm =
      some (.ctorInfo ctorNm ctorU (Expr.forallTel ΔC BC) tn 0 nP nF uCtor))
    (hΓT : ΓT.length = nP + nI) (hΔC : ΔC.length = nP + nF) (hi : i < nF)
    (hparams : params.length = nP) (hindices : indices.length = nI)
    (hls1 : ls.length = indU) (hls2 : ls.length = ctorU) (hlsScope : ∀ l ∈ ls, l.WF U)
    (hctorScope : (Expr.forallTel ΔC BC).LevelWF ctorU)
    (hsort : TypedHasType ext pg E eqs U safety Γ ((Expr.const tn ls).appN (params ++ indices))
      (.sort (lT.inst ls)))
    (hs : TypedDefEq ext pg E eqs U safety Γ s₁ s₂ ((Expr.const tn ls).appN (params ++ indices)))
    (hrl : rTys.length = nP + i + 1) (hdl : stepDoms.length = nP + i)
    (hbl : stepBodies.length = nP + i)
    (hr0 : rTys[0]? = some ((Expr.forallTel ΔC BC).instL ls))
    (hsteps : ∀ k : Fin (nP + i),
      rTys[k.val]? = some (.forallE (stepDoms.getD k.val (.sort .zero))
        (stepBodies.getD k.val (.sort .zero))))
    (hnext : ∀ k : Fin (nP + i),
      rTys[k.val + 1]? = some ((stepBodies.getD k.val (.sort .zero)).inst
        ((params ++ (List.range i).map (fun j => Expr.proj tn j s₁)).getD k.val (.sort .zero))))
    (hdep : ∀ k : Fin (nP + i),
      nP ≤ k.val → ¬ projStructNeverProp pg (lT.inst ls) →
      (stepBodies.getD k.val (.sort .zero)).hasLooseBVar 0 = true →
      TypedHasType ext pg E eqs U safety Γ (stepDoms.getD k.val (.sort .zero)) (.sort .zero))
    (hfin : rTys[nP + i]? = some (.forallE fieldTy finalBody))
    (hfield : TypedHasType ext pg E eqs U safety Γ fieldTy (.sort fieldLvl))
    (hallowed : projFieldAllowed pg (lT.inst ls) fieldLvl) :
    TypedDefEq ext pg E eqs U safety Γ (.proj tn i s₁) (.proj tn i s₂) fieldTy :=
  .projDF (vT := .zero) hext hl hlc (.literal hΓT)
    (fun h => nomatch (Expr.arity?_literal hΓT).symm.trans h)
    hΔC hi hparams hindices hls1 hls2 hlsScope hctorScope hsort hs hrl hdl hbl hr0 hsteps hnext hdep
    hfin hfield hallowed

/-- **The K-rule, derived**: a proof of a proposition `I ls args` is definitionally equal to a
constructor application of the same type, by proof irrelevance. -/
theorem TypedDefEq.kLike {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {U : Nat} {safety : DefinitionSafety} {Γ : List LocalDecl} {indNm ctorNm : Name}
    {ls : List VLevel} {indArgs : List Expr} {nP : Nat} {major : Expr}
    (hprop : TypedHasType ext pg E eqs U safety Γ ((Expr.const indNm ls).appN indArgs) (.sort
        .zero))
    (hmajor : TypedHasType ext pg E eqs U safety Γ major ((Expr.const indNm ls).appN indArgs))
    (hctor : TypedHasType ext pg E eqs U safety Γ
      ((Expr.const ctorNm ls).appN (indArgs.take nP)) ((Expr.const indNm ls).appN indArgs)) :
    TypedDefEq ext pg E eqs U safety Γ
      major ((Expr.const ctorNm ls).appN (indArgs.take nP)) ((Expr.const indNm ls).appN indArgs) :=
  .proofIrrel hprop hmajor hctor

/-- Core derivations are extended derivations. -/
theorem TypedDefEq.toExt {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop} {U : Nat}
    {safety : DefinitionSafety} {Γ : List LocalDecl} {e₁ e₂ A : Expr}
    (H : TypedDefEq false pg E eqs U safety Γ e₁ e₂ A) :
    TypedDefEq true pg E eqs U safety Γ e₁ e₂ A := by
  induction H with
  | bvar h => exact .bvar h
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF h1 h2 h3 => exact .sortDF h1 h2 h3
  | constDF h1 h2 h3 h4 h5 h6 h7 => exact .constDF h1 h2 h3 h4 h5 h6 h7
  | appDF _ _ ihf iha => exact .appDF ihf iha
  | lamDF _ _ ihA ihb => exact .lamDF ihA ihb
  | forallEDF _ _ ihA ihB => exact .forallEDF ihA ihB
  | defeqDF _ _ ihAB ihe => exact .defeqDF ihAB ihe
  | beta _ _ ihe iha => exact .beta ihe iha
  | eta _ ihe => exact .eta ihe
  | proofIrrel _ _ _ ihp ih1 ih2 => exact .proofIrrel ihp ih1 ih2
  | delta h1 h2 h3 h4 h5 h6 h7 => exact .delta h1 h2 h3 h4 h5 h6 h7
  | extra h1 h2 h3 h4 h5 h6 h7 => exact .extra h1 h2 h3 h4 h5 h6 h7
  | bvarZeta h | letDF h | zeta h | natLitDF h
  | strLitDF h | projDF h | projBeta h | structEta h => cases h

/-! ## The core erases to lean4lean -/

/-- **Erasure.** Every core derivation over a context of hypotheses is lean4lean's
`VEnv.IsDefEq` of the erased terms, in every lean4lean environment that simulates `E`. -/
theorem TypedDefEq.toLean4Lean {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop} {U : Nat}
    {safety : DefinitionSafety} {venv : VEnv} (hsim : EnvSim E eqs safety venv)
    {Γ : List LocalDecl} {e₁ e₂ A : Expr} (H : TypedDefEq false pg E eqs U safety Γ e₁ e₂ A) :
    ∀ {vΓ : List VExpr}, ctxToV Γ = some vΓ →
      ∃ ve₁ ve₂ vA : VExpr, toV e₁ = some ve₁ ∧ toV e₂ = some ve₂ ∧ toV A = some vA ∧
        venv.IsDefEq U vΓ ve₁ ve₂ vA := by
  induction H with
  | bvar hl =>
    intro vΓ hctx
    obtain ⟨vty, hvty, hlk⟩ := hl.toLean4Lean hctx
    exact ⟨_, _, vty, rfl, rfl, hvty, .bvar hlk⟩
  | symm _ ih =>
    intro vΓ hctx
    obtain ⟨v1, v2, vA, h1, h2, hA, hd⟩ := ih hctx
    exact ⟨v2, v1, vA, h2, h1, hA, .symm hd⟩
  | trans _ _ ih1 ih2 =>
    intro vΓ hctx
    obtain ⟨v1, v2, vA, h1, h2, hA, hd1⟩ := ih1 hctx
    obtain ⟨v2', v3, vA', h2', h3, hA', hd2⟩ := ih2 hctx
    rw [h2] at h2'; cases h2'
    rw [hA] at hA'; cases hA'
    exact ⟨v1, v3, vA, h1, h3, hA, .trans hd1 hd2⟩
  | sortDF hl hl' heqv =>
    intro vΓ _
    exact ⟨_, _, _, rfl, rfl, rfl, .sortDF hl hl' heqv⟩
  | @constDF _ c ci ls ls' hc hall _ hls hls' hlen hfa =>
    intro vΓ _
    obtain ⟨vty, hvty, hvc⟩ := hsim.const_sim hc hall
    exact ⟨_, _, _, rfl, rfl, toV_instL hvty ls, .constDF hvc hls hls' hlen hfa⟩
  | @appDF _ _ _ _ _ A B _ _ ihf iha =>
    intro vΓ hctx
    obtain ⟨vf, vf', vpi, hf, hf', hpi, hdf⟩ := ihf hctx
    obtain ⟨va, va', vA, ha, ha', hA, hda⟩ := iha hctx
    obtain ⟨vA', vB, hAt, hBt, rfl⟩ := toV_bind2 hpi
    rw [hA] at hAt; cases hAt
    exact ⟨.app vf va, .app vf' va', vB.inst va,
      by simp [toV, hf, ha], by simp [toV, hf', ha'], toV_inst hBt ha 0, .appDF hdf hda⟩
  | @lamDF Γ' A _ _ _ _ _ _ _ ihA ihb =>
    intro vΓ hctx
    obtain ⟨vA, vA', vs, hA, hA', hs, hdA⟩ := ihA hctx
    simp only [toV, Option.some.injEq] at hs; subst hs
    obtain ⟨vb, vb', vB, hb, hb', hB, hdb⟩ := ihb (ctxToV_cons hA hctx)
    exact ⟨.lam vA vb, .lam vA' vb', .forallE vA vB,
      by simp [toV, hA, hb], by simp [toV, hA', hb'], by simp [toV, hA, hB], .lamDF hdA hdb⟩
  | @forallEDF Γ' A _ _ _ _ _ _ _ ihA ihB =>
    intro vΓ hctx
    obtain ⟨vA, vA', vsu, hA, hA', hsu, hdA⟩ := ihA hctx
    simp only [toV, Option.some.injEq] at hsu; subst hsu
    obtain ⟨vB, vB', vsv, hB, hB', hsv, hdB⟩ := ihB (ctxToV_cons hA hctx)
    simp only [toV, Option.some.injEq] at hsv; subst hsv
    exact ⟨.forallE vA vB, .forallE vA' vB', .sort (.imax _ _),
      by simp [toV, hA, hB], by simp [toV, hA', hB'], rfl, .forallEDF hdA hdB⟩
  | defeqDF _ _ ihAB ihe =>
    intro vΓ hctx
    obtain ⟨vA, vB, vs, hA, hB, hs, hdAB⟩ := ihAB hctx
    simp only [toV, Option.some.injEq] at hs; subst hs
    obtain ⟨v1, v2, vA', h1, h2, hA', hde⟩ := ihe hctx
    rw [hA] at hA'; cases hA'
    exact ⟨v1, v2, vB, h1, h2, hB, .defeqDF hdAB hde⟩
  | @beta Γ' A e e' B _ _ ihe iha =>
    intro vΓ hctx
    obtain ⟨va, va', vA, ha, ha', hA, hda⟩ := iha hctx
    rw [ha] at ha'; cases ha'
    obtain ⟨ve, ve', vB, he, he', hB, hde⟩ := ihe (ctxToV_cons hA hctx)
    rw [he] at he'; cases he'
    exact ⟨.app (.lam vA ve) va, ve.inst va, vB.inst va,
      by simp [toV, hA, he, ha], toV_inst he ha 0, toV_inst hB ha 0, .beta hde hda⟩
  | @eta _ A B e _ ihe =>
    intro vΓ hctx
    obtain ⟨ve, ve', vpi, he, he', hpi, hde⟩ := ihe hctx
    rw [he] at he'; cases he'
    obtain ⟨vA, vB, hAt, hBt, rfl⟩ := toV_bind2 hpi
    exact ⟨.lam vA (.app ve.lift (.bvar 0)), ve, .forallE vA vB,
      by simp [toV, hAt, toV_liftN he 1 0], he, by simp [toV, hAt, hBt], .eta hde⟩
  | proofIrrel _ _ _ ihp ih1 ih2 =>
    intro vΓ hctx
    obtain ⟨vp, vp', vs, hp, hp', hs, hdp⟩ := ihp hctx
    rw [hp] at hp'; cases hp'
    simp only [toV, Option.some.injEq] at hs; subst hs
    obtain ⟨v1, v1', vp1, h1, h1', hp1, hd1⟩ := ih1 hctx
    rw [h1] at h1'; cases h1'
    obtain ⟨v2, v2', vp2, h2, h2', hp2, hd2⟩ := ih2 hctx
    rw [h2] at h2'; cases h2'
    rw [hp] at hp1 hp2; cases hp1; cases hp2
    exact ⟨v1, v2, vp, h1, h2, hp, .proofIrrel hdp hd1 hd2⟩
  | @delta _ c ci val ls hc hall hdv _ _ hls hlen =>
    intro vΓ _
    obtain ⟨vty, vval, hvty, hvval, hvdf⟩ := hsim.delta_sim hc hall hdv
    have hex := VEnv.IsDefEq.extra (Γ := vΓ) (uvars := U) hvdf hls hlen
    have hlhs : (VExpr.const c (VLevel.params ci.uvars)).instL ls = .const c ls := by
      simp only [VExpr.instL]
      rw [VLevel.inst_map_id hlen]
    rw [hlhs] at hex
    exact ⟨_, _, _, rfl, toV_instL hvval ls, toV_instL hvty ls, hex⟩
  | @extra _ df ls hdf hal _ _ _ hls hlen =>
    intro vΓ _
    obtain ⟨vl, vr, vt, hvl, hvr, hvt, hvdf⟩ := hsim.extra_sim hdf hal
    exact ⟨_, _, _, toV_instL hvl ls, toV_instL hvr ls, toV_instL hvt ls,
      .extra hvdf hls hlen⟩
  | bvarZeta h | letDF h | zeta h | natLitDF h
  | strLitDF h | projDF h | projBeta h | structEta h => cases h

/-! ## Declarations -/

/-- lean4lean's context, as a context of hypotheses. -/
def ctxOfV (Γ : List VExpr) : List LocalDecl := Γ.map (fun A => .cdecl (ofV A))

/-- The specification's judgment over a context of hypotheses: the judgment an inductive block is
checked over. -/
def typedJ (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqs : Equation → Prop)
    (safety : DefinitionSafety) : Block.Judgment :=
  fun U Γ e e' A => TypedDefEq ext pg E eqs U safety (Γ.map .cdecl) e e' A

/-- A member of a block of mutual definitions: its name, its type, its value and the universe of
its type. -/
structure MutualDef where
  name : Name
  type : Expr
  value : Expr
  level : VLevel

/-- The records of a block of mutual definitions of safety `s` with `U` universe parameters. -/
def mutualInfos (U : Nat) (s : DefinitionSafety) (defs : List MutualDef) : List ConstInfo :=
  defs.map fun d => .defnInfo d.name U d.type d.value s

/-- Rules available to the syntax-directed introduction of a marked
body. The two declaration systems use their own conversion judgment
and projection permissions. -/
structure BodyRules where
  env : Env
  guard : ProjGuardPolicy
  extended : Bool
  strings : Prop
  projection : Name → Prop
  field : VLevel → VLevel → Prop
  equality : Nat → DefinitionSafety → List LocalDecl → Expr → Expr → Expr → Prop

/-- Under simultaneous definitions delta may be used for a type
comparison. It cannot provide the introduction of the very expression
whose value was just put into the signature for recursive references. -/
inductive Introduced (r : BodyRules) (U : Nat) (safety : DefinitionSafety) :
    List LocalDecl → Expr → Expr → Prop where
  | var {Γ i A} : LocalTyLookup Γ i A → Introduced r U safety Γ (.bvar i) A
  | sort {Γ l} : l.WF U → Introduced r U safety Γ (.sort l) (.sort (.succ l))
  | const {Γ n ci ls} :
      r.env.lookup n = some ci → constAllowed safety ci →
      ci.type.LevelWF ci.uvars → (∀ l ∈ ls, l.WF U) → ls.length = ci.uvars →
      Introduced r U safety Γ (.const n ls) (ci.type.instL ls)
  | app {Γ f a A B} :
      Introduced r U safety Γ f (.forallE A B) →
      Introduced r U safety Γ a A →
      Introduced r U safety Γ (.app f a) (B.inst a)
  | lam {Γ A u b B} :
      Introduced r U safety Γ A (.sort u) →
      Introduced r U safety (.cdecl A :: Γ) b B →
      Introduced r U safety Γ (.lam A b) (.forallE A B)
  | pi {Γ A u b v} :
      Introduced r U safety Γ A (.sort u) →
      Introduced r U safety (.cdecl A :: Γ) b (.sort v) →
      Introduced r U safety Γ (.forallE A b) (.sort (.imax u v))
  | letE {Γ A u v b B} :
      r.extended = true →
      Introduced r U safety Γ A (.sort u) →
      Introduced r U safety Γ v A →
      Introduced r U safety (.ldecl A v :: Γ) b B →
      Introduced r U safety Γ (.letE A v b) (B.inst v)
  | cast {Γ x A B u} :
      Introduced r U safety Γ x A → r.equality U safety Γ A B (.sort u) →
      Introduced r U safety Γ x B
  | nat {Γ n} :
      r.extended = true →
      r.env.lookup natName = some natInductInfo →
      r.equality U safety Γ (natLitToConstructor n) (natLitToConstructor n) (.const natName []) →
      Introduced r U safety Γ (.lit (.natVal n)) (.const natName [])
  | string {Γ text} :
      r.strings →
      (∃ ci, r.env.lookup stringName = some ci ∧ constAllowed safety ci) →
      r.equality U safety Γ (strLitToConstructor text) (strLitToConstructor text) (.const stringName []) →
      Introduced r U safety Γ (.lit (.strVal text)) (.const stringName [])
  | projection {Γ tn indU T nP nI nN allNms isRec isRefl uInd ctorNm ctorU nF uCtor
            i ls params indices s₁ fieldLvl fieldTy}
      {ΓT ΔC : List Expr} {lT vT : VLevel} {BC : Expr}
      {rTys stepDoms stepBodies : List Expr} {finalBody : Expr} :
      r.projection tn →
      r.env.lookup tn =
        some (.inductInfo tn indU T nP nI nN allNms [ctorNm] isRec isRefl uInd) →
      r.env.lookup ctorNm = some (.ctorInfo ctorNm ctorU (Expr.forallTel ΔC BC) tn 0 nP nF uCtor) →
      T.ArityForm indU (nP + nI) ΓT lT →
      (T.arity? (nP + nI) = none →
        r.equality U safety Γ (T.instL ls) ((Expr.forallTel ΓT (.sort lT)).instL ls) (.sort vT)) →
      ΔC.length = nP + nF →
      i < nF →
      params.length = nP →
      indices.length = nI →
      ls.length = indU →
      ls.length = ctorU →
      (∀ l ∈ ls, l.WF U) →
      (Expr.forallTel ΔC BC).LevelWF ctorU →
      r.equality U safety Γ
        ((Expr.const tn ls).appN (params ++ indices))
        ((Expr.const tn ls).appN (params ++ indices))
        (.sort (lT.inst ls)) →
      Introduced r U safety Γ s₁ ((Expr.const tn ls).appN (params ++ indices)) →
      rTys.length = nP + i + 1 →
      stepDoms.length = nP + i →
      stepBodies.length = nP + i →
      rTys[0]? = some ((Expr.forallTel ΔC BC).instL ls) →
      (∀ k : Fin (nP + i),
        rTys[k.val]? = some (.forallE (stepDoms.getD k.val (.sort .zero))
          (stepBodies.getD k.val (.sort .zero)))) →
      (∀ k : Fin (nP + i),
        rTys[k.val + 1]? = some ((stepBodies.getD k.val (.sort .zero)).inst
          ((params ++ (List.range i).map (fun j => Expr.proj tn j s₁)).getD k.val
            (.sort .zero)))) →
      (∀ k : Fin (nP + i),
        nP ≤ k.val → ¬ projStructNeverProp r.guard (lT.inst ls) →
        (stepBodies.getD k.val (.sort .zero)).hasLooseBVar 0 = true →
        r.equality U safety Γ
          (stepDoms.getD k.val (.sort .zero)) (stepDoms.getD k.val (.sort .zero)) (.sort .zero)) →
      rTys[nP + i]? = some (.forallE fieldTy finalBody) →
      r.equality U safety Γ fieldTy fieldTy (.sort fieldLvl) →
      r.field (lT.inst ls) fieldLvl →
      Introduced r U safety Γ (.proj tn i s₁) fieldTy

def BodyRules.earlier (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqs : Equation → Prop) :
    BodyRules :=
  ⟨E,pg,ext,ext = true,fun _ => ext = true,projFieldAllowed pg,TypedDefEq ext pg E eqs⟩

abbrev IntroducedAt (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqs : Equation → Prop)
    (U : Nat) (s : DefinitionSafety) : List LocalDecl → Expr → Expr → Prop :=
  Introduced (.earlier ext pg E eqs) U s

/-- The syntax-directed evidence entails the original typing judgment. -/
theorem IntroducedAt.typed {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl} {x A : Expr}
    (h : IntroducedAt ext pg E eqs U s Γ x A) : TypedHasType ext pg E eqs U s Γ x A := by
  induction h with
  | var found => exact .bvar found
  | sort wf => exact .sortDF wf wf rfl
  | const hit ok wf levels size =>
    exact .constDF hit ok wf levels levels size (forall₂_equiv_refl _)
  | app _ _ f a => exact .appDF f a
  | lam _ _ dom body => exact .lamDF dom body
  | pi _ _ dom body => exact .forallEDF dom body
  | letE on _ _ _ dom value body => exact .letDF on dom value body
  | cast _ equality value => exact .defeqDF equality value
  | nat on hit value =>
    have step := TypedDefEq.natLitDF (ext := ext) (pg := pg) (E := E) (eqs := eqs)
      (U := U) (safety := s) on hit value
    exact .trans step (.symm step)
  | string old hit value =>
    have step := TypedDefEq.strLitDF (ext := ext) (pg := pg) (E := E) (eqs := eqs)
      (U := U) (safety := s) old hit value
    exact .trans step (.symm step)
  | projection grant hl hlc hΓT eq hΔC hi hparams hindices hls1 hls2 hlsScope hctorScope
      sort _ hrTys hstepDoms hstepBodies hr0 hsteps hrnext deps hfinal field hallowed obj =>
    exact .projDF grant hl hlc hΓT eq hΔC hi hparams hindices hls1 hls2 hlsScope hctorScope
      sort obj hrTys hstepDoms hstepBodies hr0 hsteps hrnext deps hfinal field hallowed

/-- One declaration admitted to `(E, eqs)` under the session policy `policy`: its universe
parameters are positions `0 … U-1`, and its type and value are typed in the empty context, at the
safety the kernel checks it at. A definition that is not `unsafe`, a theorem and an opaque
constant are checked as safe declarations, in `E`; an axiom at its own safety. A block of mutual
`partial` or `unsafe` definitions (`addMutual`) has its types checked at its safety in `E` and its
closed values introduced by syntax in `E` extended by the whole block. Members may use one
another and themselves. An `unsafe` definition on its own is a block of one
(`TypedDeclStep.addUnsafeDef`), as the
kernel checks both. Under an axiom whitelist, the standard axioms are admitted only with their
canonical statements (`StdAxiomCanonical`). The quotient is one declaration (`addQuot`), as in the
kernel: once, after `Eq` as the kernel checks it, it installs the four constants with their
canonical types and registers the quotient's computation rule `quotEqn`. The kernel returns the
environment unchanged on a second quotient declaration; here that is the empty extension
(`TypedEnvExt.refl`), and the step itself asks for the quotient uninitialized. An inductive block
`decl` installs exactly the records and equations it generates (`Block.blockInfos`,
`Block.blockEqns`), under fresh, distinct names, once it passes the block check (`Block.WF`) over
the specification's own judgment, in `E` and in `E` extended by the block's type formers. -/
inductive TypedDeclStep (ext : Bool) (pg : ProjGuardPolicy) (policy : AxiomPolicy) :
    (Env × (Equation → Prop)) → (Env × (Equation → Prop)) → Prop where
  | addAxiom {E eqs} (nm : Name) (U : Nat) (ty : Expr) (isUnsafe : Bool) (u : VLevel)
      (hfresh : E.lookup nm = none)
      (hpol : axiomAllowed policy nm isUnsafe)
      (hstd : policy.allowedAxioms.isSome = true → StdAxiomCanonical E nm U ty)
      (hscope : ty.LevelWF U)
      (hty : TypedHasType ext pg E eqs U (if isUnsafe then .unsafe else .safe) [] ty (.sort u)) :
      TypedDeclStep ext pg policy (E, eqs) (E.extend (.axiomInfo nm U ty isUnsafe), eqs)
  | addDef {E eqs} (nm : Name) (U : Nat) (ty val : Expr) (s : DefinitionSafety) (u : VLevel)
      (hfresh : E.lookup nm = none)
      (hnotq : isQuotFamily nm = false)
      (hs : s ≠ .unsafe)
      (hpol : s = .partial → policy.allowPartial = true)
      (hscopeT : ty.LevelWF U)
      (hscopeV : val.LevelWF U)
      (hty : TypedHasType ext pg E eqs U .safe [] ty (.sort u))
      (hval : TypedHasType ext pg E eqs U .safe [] val ty) :
      TypedDeclStep ext pg policy (E, eqs) (E.extend (.defnInfo nm U ty val s), eqs)
  | addThm {E eqs} (nm : Name) (U : Nat) (ty val : Expr) (u : VLevel)
      (hfresh : E.lookup nm = none)
      (hnotq : isQuotFamily nm = false)
      (hscopeT : ty.LevelWF U)
      (hscopeV : val.LevelWF U)
      (hty : TypedHasType ext pg E eqs U .safe [] ty (.sort u))
      (hprop : u ≈ .zero)
      (hval : TypedHasType ext pg E eqs U .safe [] val ty) :
      TypedDeclStep ext pg policy (E, eqs) (E.extend (.thmInfo nm U ty val), eqs)
  | addOpaque {E eqs} (nm : Name) (U : Nat) (ty val : Expr) (isUnsafe : Bool) (u : VLevel)
      (hfresh : E.lookup nm = none)
      (hnotq : isQuotFamily nm = false)
      (hpol : isUnsafe = true → policy.allowUnsafe = true)
      (hscopeT : ty.LevelWF U)
      (hty : TypedHasType ext pg E eqs U .safe [] ty (.sort u))
      (hval : TypedHasType ext pg E eqs U .safe [] val ty) :
      TypedDeclStep ext pg policy (E, eqs) (E.extend (.opaqueInfo nm U ty val isUnsafe), eqs)
  | addMutual {E eqs} (U : Nat) (s : DefinitionSafety) (defs : List MutualDef)
      (hne : defs ≠ [])
      (hs : s ≠ .safe)
      (hpol : (s = .unsafe → policy.allowUnsafe = true) ∧
              (s = .partial → policy.allowPartial = true))
      (hnotq : ∀ ci ∈ mutualInfos U s defs, isQuotFamily ci.name = false)
      (hfresh : ∀ ci ∈ mutualInfos U s defs, E.lookup ci.name = none)
      (hnodup : ((mutualInfos U s defs).map ConstInfo.name).Nodup)
      (hscopeT : ∀ d ∈ defs, d.type.LevelWF U)
      (hscopeV : ∀ d ∈ defs, d.value.LevelWF U)
      (hclosedV : ∀ d ∈ defs, d.value.ClosedN 0)
      (hty : ∀ d ∈ defs, TypedHasType ext pg E eqs U s [] d.type (.sort d.level))
      (hval : ∀ d ∈ defs,
        IntroducedAt ext pg ((mutualInfos U s defs).foldl Env.extend E) eqs U s [] d.value
          d.type) :
      TypedDeclStep ext pg policy (E, eqs) ((mutualInfos U s defs).foldl Env.extend E, eqs)
  | addQuot {E eqs}
      (hinit : E.quotInit = false)
      (heq : EqInstalled E)
      (hfresh : ∀ ci ∈ quotInfos, E.lookup ci.name = none) :
      TypedDeclStep ext pg policy (E, eqs) (E.addQuot, fun df => eqs df ∨ df = quotEqn)
  | addInductive {E eqs} (isUnsafe : Bool) (decl : InductDecl)
      (hpol : isUnsafe = true → policy.allowUnsafe = true)
      (hnotq : ∀ ci ∈ Block.blockInfos decl isUnsafe, isQuotFamily ci.name = false)
      (hfresh : ∀ ci ∈ Block.blockInfos decl isUnsafe, E.lookup ci.name = none)
      (hnodup : ((Block.blockInfos decl isUnsafe).map ConstInfo.name).Nodup)
      (hwf : Block.WF (typedJ ext pg E eqs (if isUnsafe then .unsafe else .safe))
        (Block.InEnvOf E eqs (if isUnsafe then .unsafe else .safe))
        (typedJ ext pg ((Block.typeInfos decl isUnsafe).foldl Env.extend E) eqs
          (if isUnsafe then .unsafe else .safe)) decl isUnsafe)
      (hlaid : Block.LaidOut (Block.InEnvOf E eqs (if isUnsafe then .unsafe else .safe)) decl) :
      TypedDeclStep ext pg policy (E, eqs)
        ((Block.blockInfos decl isUnsafe).foldl Env.extend E,
          fun df => eqs df ∨ df ∈ Block.blockEqns decl isUnsafe)

/-- **An `unsafe` definition on its own**, as the kernel's `add_definition` checks it: its type at
`unsafe` in `E`, its value at `unsafe` in `E` extended by the definition itself. It is a block of
one. -/
theorem TypedDeclStep.addUnsafeDef {ext : Bool} {pg : ProjGuardPolicy} {policy : AxiomPolicy}
    {E : Env} {eqs : Equation → Prop} (nm : Name) (U : Nat) (ty val : Expr) (u : VLevel)
    (hfresh : E.lookup nm = none) (hnotq : isQuotFamily nm = false)
    (hpol : policy.allowUnsafe = true) (hscopeT : ty.LevelWF U) (hscopeV : val.LevelWF U)
    (hclosedV : val.ClosedN 0) (hty : TypedHasType ext pg E eqs U .unsafe [] ty (.sort u))
    (hval : IntroducedAt ext pg (E.extend (.defnInfo nm U ty val .unsafe)) eqs U .unsafe []
      val ty) :
    TypedDeclStep ext pg policy (E, eqs) (E.extend (.defnInfo nm U ty val .unsafe), eqs) :=
  .addMutual U .unsafe [⟨nm, ty, val, u⟩] (List.cons_ne_nil _ _) (fun h => nomatch h)
    ⟨fun _ => hpol, fun h => nomatch h⟩ (by simpa [mutualInfos, ConstInfo.name] using hnotq)
    (by simpa [mutualInfos, ConstInfo.name] using hfresh) (by simp [mutualInfos])
    (by simpa using hscopeT) (by simpa using hscopeV) (by simpa using hclosedV)
    (by simpa using hty)
    (by simpa [mutualInfos] using hval)

/-- A sequence of admitted declarations. -/
inductive TypedEnvExt (ext : Bool) (pg : ProjGuardPolicy) (policy : AxiomPolicy) :
    (Env × (Equation → Prop)) → (Env × (Equation → Prop)) → Prop where
  | refl (st) : TypedEnvExt ext pg policy st st
  | step {s₁ s₂ s₃} :
      TypedEnvExt ext pg policy s₁ s₂ →
      TypedDeclStep ext pg policy s₂ s₃ →
      TypedEnvExt ext pg policy s₁ s₃

/-- Impredicative `False := (p : Prop) → p`. -/
def falseExpr : Expr := .forallE (.sort .zero) (.bvar 0)

theorem toV_falseExpr : toV falseExpr = some (.forallE (.sort .zero) (.bvar 0)) := rfl

/-! ## Controls -/

/-- **Positive control:** the identity on proofs, `fun (p : Prop) (x : p) => x`, is typed in the
empty environment. -/
theorem positive_control_prop_id (pg : ProjGuardPolicy) :
    TypedHasType false pg Env.empty (fun _ => False) 0 .safe []
      (.lam (.sort .zero) (.lam (.bvar 0) (.bvar 0)))
      (.forallE (.sort .zero) (.forallE (.bvar 0) (.bvar 1))) :=
  .lamDF (.sortDF trivial trivial rfl) (.lamDF (.bvar .zeroC) (.bvar .zeroC))

private theorem lookup_foldl_extend_indBlock {added : List ConstInfo} {E : Env}
    (hkind : ∀ ci ∈ added, isInductiveBlockMember ci)
    {nm : Name} {ci : ConstInfo}
    (hE : ∀ c, E.lookup nm = some c → isInductiveBlockMember c)
    (hlk : (added.foldl Env.extend E).lookup nm = some ci) :
    isInductiveBlockMember ci := by
  induction added generalizing E with
  | nil => exact hE ci hlk
  | cons a rest ih =>
    apply ih (fun c hc => hkind c (List.mem_cons_of_mem a hc))
    · intro c hc
      rcases Env.lookup_extend_cases hc with rfl | hprev
      · exact hkind a List.mem_cons_self
      · exact hE c hprev
    · exact hlk

/-- **A new axiom record comes from an axiom's admission**: when a step from `E` produces the
record of an axiom `nm : ty` at a name `E` does not declare, the axiom's policy premises hold. -/
theorem TypedDeclStep.axiom_admitted {ext : Bool} {pg : ProjGuardPolicy} {policy : AxiomPolicy}
    {E E' : Env} {eqs eqs' : Equation → Prop} (h : TypedDeclStep ext pg policy (E, eqs) (E', eqs'))
    {nm : Name} {U : Nat} {ty : Expr} {isUnsafe : Bool} (hfresh : E.lookup nm = none)
    (hlk : E'.lookup nm = some (.axiomInfo nm U ty isUnsafe)) :
    axiomAllowed policy nm isUnsafe ∧
      (policy.allowedAxioms.isSome = true → StdAxiomCanonical E nm U ty) := by
  cases h with
  | addAxiom _ _ _ _ _ _ hpol hstd =>
    rcases Env.lookup_extend_cases hlk with hc | hc
    · cases hc; exact ⟨hpol, hstd⟩
    · rw [hfresh] at hc; cases hc
  | addDef | addThm | addOpaque =>
    rcases Env.lookup_extend_cases hlk with hc | hc
    · cases hc
    · rw [hfresh] at hc; cases hc
  | addMutual =>
    rcases Env.lookup_foldl_extend hlk with ⟨hm, -⟩ | hc
    · simp [mutualInfos] at hm
    · rw [hfresh] at hc; cases hc
  | addQuot =>
    rcases Env.addQuot_lookup_cases hlk with ⟨hm, -⟩ | hc
    · simp [quotInfos] at hm
    · rw [hfresh] at hc; cases hc
  | addInductive isUnsafe decl =>
    exact absurd (lookup_foldl_extend_indBlock (Block.blockInfos_member decl isUnsafe)
      (fun c hc => by rw [hfresh] at hc; cases hc) hlk) (fun h => nomatch h)

/-- **Negative control:** an empty axiom whitelist refuses the axiom `boom : False`. -/
theorem negative_control_empty_whitelist_rejects_axiom (ext : Bool) (pg : ProjGuardPolicy)
    (h : TypedDeclStep ext pg
      { allowUnsafe := false, allowPartial := false, allowedAxioms := some [] }
      (Env.empty, fun _ => False)
      (Env.empty.extend (.axiomInfo `boom 0 falseExpr false), fun _ => False)) :
    False :=
  List.not_mem_nil (h.axiom_admitted rfl (Env.lookup_extend_self _ _)).1.2.2

/-- **Negative control:** under a whitelist, `propext : False` is refused in every environment:
a step never produces the axiom record `propext : False` at the fresh name `propext`. -/
theorem negative_control_forged_propext (ext : Bool) (pg : ProjGuardPolicy) {policy : AxiomPolicy}
    (hwl : policy.allowedAxioms.isSome = true) {E E' : Env} {eqs eqs' : Equation → Prop}
    (hfresh : E.lookup propextName = none) (h : TypedDeclStep ext pg policy (E, eqs) (E', eqs')) :
    E'.lookup propextName ≠ some (.axiomInfo propextName 0 falseExpr false) := fun hlk => by
  have hc := (((h.axiom_admitted hfresh hlk).2 hwl).1 rfl).2.1
  simp [falseExpr, canonicalPropextType] at hc

/-- The forged `propext : False` with the whitelist of the standard axioms. -/
theorem negative_control_forged_propext_std (ext : Bool) (pg : ProjGuardPolicy) {E E' : Env}
    {eqs eqs' : Equation → Prop} (hfresh : E.lookup propextName = none)
    (h : TypedDeclStep ext pg .standard (E, eqs) (E', eqs')) :
    E'.lookup propextName ≠ some (.axiomInfo propextName 0 falseExpr false) :=
  negative_control_forged_propext ext pg rfl hfresh h

/-- **Negative control:** an `unsafe` constant is refused in a `partial` and in a safe
declaration, and a `partial` one in a safe declaration. -/
theorem negative_control_safety_isolation :
    (¬ constAllowed .partial (.axiomInfo `u 0 falseExpr true)) ∧
    (¬ constAllowed .safe (.defnInfo `p 0 falseExpr falseExpr .partial)) ∧
    (¬ constAllowed .safe (.axiomInfo `u 0 falseExpr true)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; cases h.1 rfl
  · intro h; exact h.2 rfl rfl
  · intro h; cases h.1 rfl

/-- **Negative control:** the quotient's constants cannot be admitted as axioms. -/
theorem negative_control_quot_reserved :
    ¬ axiomAllowed {} quotName false ∧
    ¬ axiomAllowed {} quotMkName false ∧
    ¬ axiomAllowed {} quotLiftName false ∧
    ¬ axiomAllowed {} quotIndName false := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (intro h; have hq := h.1;
     simp [isQuotFamily, quotName, quotMkName, quotLiftName, quotIndName] at hq)

/-- **Negative control:** a theorem's type must be a proposition; `Sort 1` is not `Prop`. -/
theorem negative_control_thm_not_in_type : ¬ (VLevel.succ .zero ≈ VLevel.zero) := by
  intro h
  have := VLevel.equiv_def.mp h []
  simp [VLevel.eval] at this

/-! ### Projections: the dependence test and the structures `projDF` covers -/

/-- **Dependence test, negative control:** below a field binder, the body `x₁ x₂` (indices `1`
and `2`) mentions only context variables, so the rest of the telescope does not depend on the
field. Instantiating the binder still changes it, for every argument, because instantiation
lowers every loose index above `0`: a test by instantiation calls it dependent. -/
theorem control_hasLooseBVar_context_only :
    (Expr.app (.bvar 1) (.bvar 2)).hasLooseBVar 0 = false ∧
    ∀ x, (Expr.app (.bvar 1) (.bvar 2)).inst x ≠ .app (.bvar 1) (.bvar 2) := by
  refine ⟨rfl, fun x h => ?_⟩
  have hx : (Expr.app (.bvar 1) (.bvar 2)).inst x = .app (.bvar 0) (.bvar 1) := rfl
  rw [hx] at h
  simp at h

/-- **Dependence test, positive control:** a body that mentions the field (index `0`) depends
on it. -/
theorem control_hasLooseBVar_field : (Expr.app (.bvar 0) (.bvar 1)).hasLooseBVar 0 = true := rfl

namespace ProjControl

def kW : Name := `W
def kWmk : Name := `W.mk
def kS : Name := `S
def kSmk : Name := `S.mk

/-- `W : Prop → Type`. -/
def wTy : Expr := .forallE (.sort .zero) (.sort (.succ .zero))

/-- `W.mk : (p : Prop) → W p → W p`: one constructor, recursive in its second field, with one
index. -/
def wMkTy : Expr :=
  .forallE (.sort .zero) (.forallE (.app (.const kW []) (.bvar 0)) (.app (.const kW []) (.bvar 1)))

/-- `S : Prop → Prop`. -/
def sTy : Expr := .forallE (.sort .zero) (.sort .zero)

/-- `S.mk : (P : Prop) → Type → P → S P`: a proposition with one parameter whose first field is
not a proposition. -/
def sMkTy : Expr :=
  .forallE (.sort .zero)
    (.forallE (.sort (.succ .zero)) (.forallE (.bvar 1) (.app (.const kS []) (.bvar 2))))

def wInfo : ConstInfo := .inductInfo kW 0 wTy 0 1 0 [kW] [kWmk] true false false
def wMkInfo : ConstInfo := .ctorInfo kWmk 0 wMkTy kW 0 0 2 false
def sInfo : ConstInfo := .inductInfo kS 0 sTy 1 0 0 [kS] [kSmk] false false false
def sMkInfo : ConstInfo := .ctorInfo kSmk 0 sMkTy kS 0 1 2 false

def projEnv : Env :=
  (((Env.empty.extend wInfo).extend wMkInfo).extend sInfo).extend sMkInfo

theorem projEnv_W : projEnv.lookup kW = some wInfo := by
  simp [projEnv, Env.extend, Env.empty, wInfo, wMkInfo, sInfo, sMkInfo, ConstInfo.name,
    kW, kWmk, kS, kSmk]

theorem projEnv_Wmk : projEnv.lookup kWmk = some wMkInfo := by
  simp [projEnv, Env.extend, Env.empty, wInfo, wMkInfo, sInfo, sMkInfo, ConstInfo.name,
    kW, kWmk, kS, kSmk]

theorem projEnv_S : projEnv.lookup kS = some sInfo := by
  simp [projEnv, Env.extend, Env.empty, wInfo, wMkInfo, sInfo, sMkInfo, ConstInfo.name,
    kW, kWmk, kS, kSmk]

theorem projEnv_Smk : projEnv.lookup kSmk = some sMkInfo := by
  simp [projEnv, Env.extend, Env.empty, wInfo, wMkInfo, sInfo, sMkInfo, ConstInfo.name,
    kW, kWmk, kS, kSmk]

/-- `W a : Type` for every `a : Prop` that is a local variable. -/
theorem appW_typed (pg : ProjGuardPolicy) {Δ : List LocalDecl} {j : Nat}
    (hj : LocalTyLookup Δ j (.sort .zero)) :
    TypedHasType true pg projEnv (fun _ => False) 0 .safe Δ (.app (.const kW []) (.bvar j))
      (.sort (.succ .zero)) :=
  .appDF (A := .sort .zero) (B := .sort (.succ .zero))
    (.constDF (ls := []) (ls' := []) projEnv_W
      ⟨fun h => (by cases h), fun h => (by cases h)⟩ (by decide)
      (fun _ h => by cases h) (fun _ h => by cases h) rfl .nil)
    (.bvar hj)

/-- `S a : Prop` for every `a : Prop` that is a local variable. -/
theorem appS_typed (pg : ProjGuardPolicy) {Δ : List LocalDecl} {j : Nat}
    (hj : LocalTyLookup Δ j (.sort .zero)) :
    TypedHasType true pg projEnv (fun _ => False) 0 .safe Δ (.app (.const kS []) (.bvar j))
      (.sort .zero) :=
  .appDF (A := .sort .zero) (B := .sort .zero)
    (.constDF (ls := []) (ls' := []) projEnv_S
      ⟨fun h => (by cases h), fun h => (by cases h)⟩ (by decide)
      (fun _ h => by cases h) (fun _ h => by cases h) rfl .nil)
    (.bvar hj)

theorem succ_zero_allowed (pg : ProjGuardPolicy) :
    projStructNeverProp pg (.succ .zero) := by
  cases pg
  · exact fun ls => by simp [VLevel.eval]
  · intro h; have := VLevel.equiv_def.mp h []; simp [VLevel.eval] at this

/-- **Projection from a recursive structure with an index**, derived with `projDF`: in the
context `q : Prop, x : W q`, the first field `x.1 : Prop`. The structure's type `W q` has no
parameter and the index `q`; the constructor is recursive. -/
theorem proj_recursive_indexed (pg : ProjGuardPolicy) :
    TypedHasType true pg projEnv (fun _ => False) 0 .safe
      [.cdecl (.app (.const kW []) (.bvar 0)), .cdecl (.sort .zero)]
      (.proj kW 0 (.bvar 0)) (.sort .zero) := by
  have hq : LocalTyLookup [.cdecl (.app (.const kW []) (.bvar 0)), .cdecl (.sort .zero)] 1
      (.sort .zero) := .succ .zeroC
  exact TypedDefEq.projLiteral (ls := []) (params := []) (indices := [.bvar 1])
    (ΓT := [.sort .zero]) (lT := .succ .zero)
    (ΔC := [.sort .zero, .app (.const kW []) (.bvar 0)]) (BC := .app (.const kW []) (.bvar 1))
    (fieldLvl := .succ .zero) (rTys := [wMkTy]) (stepDoms := []) (stepBodies := [])
    (finalBody := .forallE (.app (.const kW []) (.bvar 0)) (.app (.const kW []) (.bvar 1)))
    rfl projEnv_W projEnv_Wmk rfl rfl (by decide) rfl rfl rfl rfl
    (fun _ h => by cases h) (by decide) (appW_typed pg hq) (.bvar .zeroC) rfl rfl rfl rfl
    (fun k => k.elim0) (fun k => k.elim0) (fun k => k.elim0) rfl (.sortDF trivial trivial rfl)
    (Or.inl (succ_zero_allowed pg))

/-- **Projection past a field the rest of the telescope does not depend on**, derived with
`projDF`: in the context `P : Prop, s : S P`, the second field `s.2 : P`. `S P` may be a
proposition, so a field before the projected one must be a proposition when later fields
depend on it. The skipped field is a type (`x : Type`), and the body after it, `P → S P`,
mentions only context variables (`P`, at index `2` below the field binder): it does not depend
on the field, and no proposition is required. A dependence test by instantiation calls the same
body dependent and would demand `Type : Prop` here. -/
theorem proj_past_context_only_field (pg : ProjGuardPolicy) :
    TypedHasType true pg projEnv (fun _ => False) 0 .safe
      [.cdecl (.app (.const kS []) (.bvar 0)), .cdecl (.sort .zero)]
      (.proj kS 1 (.bvar 0)) (.bvar 1) ∧
    ∀ x, (Expr.forallE (.bvar 2) (.app (.const kS []) (.bvar 3))).inst x ≠
      .forallE (.bvar 2) (.app (.const kS []) (.bvar 3)) := by
  refine ⟨?_, fun x h => ?_⟩
  · have hP : LocalTyLookup [.cdecl (.app (.const kS []) (.bvar 0)), .cdecl (.sort .zero)] 1
        (.sort .zero) := .succ .zeroC
    refine TypedDefEq.projLiteral (ls := []) (params := [.bvar 1]) (indices := [])
      (ΓT := [.sort .zero]) (lT := .zero)
      (ΔC := [.sort .zero, .sort (.succ .zero), .bvar 1]) (BC := .app (.const kS []) (.bvar 2))
      (fieldLvl := .zero)
      (rTys := [sMkTy,
        .forallE (.sort (.succ .zero)) (.forallE (.bvar 2) (.app (.const kS []) (.bvar 3))),
        .forallE (.bvar 1) (.app (.const kS []) (.bvar 2))])
      (stepDoms := [.sort .zero, .sort (.succ .zero)])
      (stepBodies := [.forallE (.sort (.succ .zero))
          (.forallE (.bvar 1) (.app (.const kS []) (.bvar 2))),
        .forallE (.bvar 2) (.app (.const kS []) (.bvar 3))])
      (finalBody := .app (.const kS []) (.bvar 2))
      rfl projEnv_S projEnv_Smk rfl rfl (by decide) rfl rfl rfl rfl
      (fun _ h => by cases h) (by decide) (appS_typed pg hP) (.bvar .zeroC) rfl rfl rfl rfl
      ?_ ?_ ?_ rfl (.bvar hP) (Or.inr rfl)
    · intro ⟨k, hk⟩
      match k, hk with
      | 0, _ => rfl
      | 1, _ => rfl
      | k + 2, hk => exact absurd hk (by omega)
    · intro ⟨k, hk⟩
      match k, hk with
      | 0, _ => rfl
      | 1, _ => rfl
      | k + 2, hk => exact absurd hk (by omega)
    · intro ⟨k, hk⟩ hnP _ hdep
      match k, hk, hnP, hdep with
      | 0, _, hnP, _ => simp at hnP
      | 1, _, _, hdep => simp [Expr.hasLooseBVar] at hdep
      | k + 2, hk, _, _ => exact absurd hk (by omega)
  · have hx : (Expr.forallE (.bvar 2) (.app (.const kS []) (.bvar 3))).inst x =
        .forallE (.bvar 1) (.app (.const kS []) (.bvar 2)) := rfl
    rw [hx] at h
    simp at h

end ProjControl

end Mettapedia.Languages.Lean.Spec
