module

public import Mettapedia.Logic.TierZero.Adequacy.LeanPresExtKernel
public import Mettapedia.Languages.Lean.Spec.Admission

/-!
# The owner's walk for Lean's declarations

The owner of Lean's logic receives declarations. A declaration sends its premises as tier-0
claims, judgments `Γ ⊢ e ≡ e' : A` in the table of an environment: the type of an axiom is a type;
the type of a definition, theorem or opaque is a type and its value has that type
(`LeanDecl.claims`). An inductive block sends the judgments of its block check (`Block.WF`): those
about its parameters and type formers in the current environment (`LeanDecl.claims`), and those
about its constructors in the current environment extended by its type formers
(`LeanDecl.typeClaims`, `LeanDecl.typesEnv`). A block of `partial` or `unsafe` definitions sends
its types' judgments in the current environment and its values' in the current environment
extended by the whole block. A value's own delta law can prove a conversion in this latter
environment. The owner therefore also requires a structural introduction of every body,
with tier-0 evidence for the conversions of types and primitive side conditions
(`BodyClaims`). The remaining checks in `LeanDecl.Checks` cover fresh and distinct names,
the policy (under an axiom whitelist, the standard
axioms' canonical statements), universe parameters in scope, a mutual block's values closed, a
theorem's type a proposition, the quotient declared once and after `Eq`, and an inductive block's
check over the judgments it lists and how the block is laid out (`Block.LaidOut`: the parameters
written in the first type, the added types in whole groups). When every claim is accepted by the
tier-0 kernel and the
checks hold, the owner admits the declaration's rule generators (`LeanDecl.install`).

* `OwnerStep.iff_typedDeclStep`: from a closed environment, the owner's step is the
  specification's admission `TypedDeclStep`.
* `owner_history_iff`: the owner's histories from the empty environment reach exactly the
  environments `TypedEnvExt` reaches.
* `owner_board_iff`: in the environment an owner's history reaches, the kernel accepts exactly the
  judgments `TypedDefEq` of that environment.
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanExt.Owner

open Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.Logic.TierZero.Adequacy.LeanCore
open Mettapedia.Languages.Lean
open Mettapedia.Languages.Lean.Spec hiding Env EnvClosed
open Mettapedia.Languages.Lean.Spec.Block
open Lean4Lean

/-- A tier-0 claim: `Γ ⊢ e ≡ e' : A` at `U` universe parameters and the safety `safety`. -/
structure DeclClaim where
  U : ℕ
  safety : DefinitionSafety
  Γ : List LocalDecl
  e : Expr
  e' : Expr
  A : Expr

/-- The safety a declaration is checked at. -/
abbrev safetyOf (isUnsafe : Bool) : DefinitionSafety := if isUnsafe then .unsafe else .safe

/-- A judgment of an inductive block's check as a claim at the safety `s`. -/
def claimOfBlock (s : DefinitionSafety) (c : Block.Claim) : DeclClaim :=
  ⟨c.1, s, c.2.1.map .cdecl, c.2.2.1, c.2.2.2.1, c.2.2.2.2⟩

/-- A declaration request. An inductive block lists the judgments of its block check: `csE` in the
current environment, `csT` in the current environment extended by its type formers. A block of
mutual definitions lists its members. -/
inductive LeanDecl where
  | axiomD (nm : Name) (U : ℕ) (ty : Expr) (isUnsafe : Bool) (u : VLevel)
  | defD (nm : Name) (U : ℕ) (ty val : Expr) (s : DefinitionSafety) (u : VLevel)
  | thmD (nm : Name) (U : ℕ) (ty val : Expr) (u : VLevel)
  | opaqueD (nm : Name) (U : ℕ) (ty val : Expr) (isUnsafe : Bool) (u : VLevel)
  | quotD
  | inductD (isUnsafe : Bool) (decl : InductDecl) (csE csT : List Block.Claim)
  | mutualD (U : ℕ) (s : DefinitionSafety) (defs : List MutualDef)

/-- **The claims a declaration sends** in the current environment. -/
def LeanDecl.claims : LeanDecl → List DeclClaim
  | .axiomD _ U ty isUnsafe u => [⟨U, safetyOf isUnsafe, [], ty, ty, .sort u⟩]
  | .defD _ U ty val _ u => [⟨U, .safe, [], ty, ty, .sort u⟩, ⟨U, .safe, [], val, val, ty⟩]
  | .thmD _ U ty val u => [⟨U, .safe, [], ty, ty, .sort u⟩, ⟨U, .safe, [], val, val, ty⟩]
  | .opaqueD _ U ty val _ u => [⟨U, .safe, [], ty, ty, .sort u⟩, ⟨U, .safe, [], val, val, ty⟩]
  | .inductD isUnsafe _ csE _ => csE.map (claimOfBlock (safetyOf isUnsafe))
  | .mutualD U s defs => defs.map fun d => ⟨U, s, [], d.type, d.type, .sort d.level⟩
  | .quotD => []

/-- The environment a declaration's second claims are checked in: the current environment extended
by an inductive block's type formers, or by a mutual block's definitions. -/
def LeanDecl.typesEnv (E : Spec.Env) : LeanDecl → Spec.Env
  | .inductD isUnsafe decl _ _ => (typeInfos decl isUnsafe).foldl Spec.Env.extend E
  | .mutualD U s defs => (mutualInfos U s defs).foldl Spec.Env.extend E
  | _ => E

/-- **The claims a declaration sends in `LeanDecl.typesEnv`**: those of an inductive block's
constructors, and the values of a mutual block. -/
def LeanDecl.typeClaims : LeanDecl → List DeclClaim
  | .inductD isUnsafe _ _ csT => csT.map (claimOfBlock (safetyOf isUnsafe))
  | .mutualD U s defs => defs.map fun d => ⟨U, s, [], d.value, d.value, d.type⟩
  | _ => []

open Classical in
/-- **The tier-0 kernel accepts a claim** in the table of an environment, in the claim frame `fr`:
a proof checked by matching each node's rule against its children, from cited terms. -/
def Accepted (ext : Bool) (pg : ProjGuardPolicy) (E : Spec.Env) (eqs : Equation → Prop)
    (fr : Frame) (c : DeclClaim) : Prop :=
  ∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧ ∃ proof root,
    ProofReconstruction.checkImplicit (matcherOf (extTable ext pg E eqs c.U c.safety) fr
      (extTable_determined ext pg E eqs c.U c.safety)) gs proof root (encJX c.Γ c.e c.e' c.A) = true

/-- Each constituent is introduced by its own syntax. The obligations
for recasting a type and for the primitive rules are tier-0 claims
in the temporary signature of the group. -/
def BodyClaims (ext : Bool) (pg : ProjGuardPolicy) (E : Spec.Env) (eqs : Equation → Prop)
    (fr : Frame) (U : Nat) (s : DefinitionSafety) (defs : List MutualDef) : Prop :=
  ∀ d ∈ defs, Introduced {BodyRules.earlier ext pg E eqs with
    equality := fun u mode Γ x y A => Accepted ext pg E eqs fr ⟨u,mode,Γ,x,y,A⟩}
    U s [] d.value d.type

/-- The owner's syntax, policy and name checks, with the structural
introduction required of a simultaneous declaration. -/
def LeanDecl.Checks (ext : Bool) (pg : ProjGuardPolicy) (policy : AxiomPolicy) (fr : Frame)
    (E : Spec.Env) (eqs : Equation → Prop) :
    LeanDecl → Prop
  | .axiomD nm U ty isUnsafe _ => E.lookup nm = none ∧ axiomAllowed policy nm isUnsafe ∧
      (policy.allowedAxioms.isSome = true → StdAxiomCanonical E nm U ty) ∧ ty.LevelWF U
  | .defD nm U ty val s _ => E.lookup nm = none ∧ isQuotFamily nm = false ∧ s ≠ .unsafe ∧
      (s = .partial → policy.allowPartial = true) ∧ ty.LevelWF U ∧ val.LevelWF U
  | .thmD nm U ty val u => E.lookup nm = none ∧ isQuotFamily nm = false ∧ ty.LevelWF U ∧
      val.LevelWF U ∧ u ≈ .zero
  | .opaqueD nm U ty _ isUnsafe _ => E.lookup nm = none ∧ isQuotFamily nm = false ∧
      (isUnsafe = true → policy.allowUnsafe = true) ∧ ty.LevelWF U
  | .quotD => E.quotInit = false ∧ EqInstalled E ∧ ∀ ci ∈ quotInfos, E.lookup ci.name = none
  | .inductD isUnsafe decl csE csT => (isUnsafe = true → policy.allowUnsafe = true) ∧
      (∀ ci ∈ blockInfos decl isUnsafe, isQuotFamily ci.name = false) ∧
      (∀ ci ∈ blockInfos decl isUnsafe, E.lookup ci.name = none) ∧
      ((blockInfos decl isUnsafe).map ConstInfo.name).Nodup ∧
      Block.WF (Block.Judgment.ofList csE) (Block.InEnvOf E eqs (safetyOf isUnsafe))
        (Block.Judgment.ofList csT) decl isUnsafe ∧
      Block.LaidOut (Block.InEnvOf E eqs (safetyOf isUnsafe)) decl
  | .mutualD U s defs => defs ≠ [] ∧ s ≠ .safe ∧
      ((s = .unsafe → policy.allowUnsafe = true) ∧ (s = .partial → policy.allowPartial = true)) ∧
      (∀ ci ∈ mutualInfos U s defs, isQuotFamily ci.name = false) ∧
      (∀ ci ∈ mutualInfos U s defs, E.lookup ci.name = none) ∧
      ((mutualInfos U s defs).map ConstInfo.name).Nodup ∧ (∀ d ∈ defs, d.type.LevelWF U) ∧
      (∀ d ∈ defs, d.value.LevelWF U) ∧ (∀ d ∈ defs, d.value.ClosedN 0) ∧
      BodyClaims ext pg ((mutualInfos U s defs).foldl Spec.Env.extend E) eqs fr U s defs

/-- **The rule generators a declaration installs**: its records, and for the quotient and an
inductive block their equations. -/
def LeanDecl.install (E : Spec.Env) (eqs : Equation → Prop) : LeanDecl → Spec.Env × (Equation → Prop)
  | .axiomD nm U ty isUnsafe _ => (E.extend (.axiomInfo nm U ty isUnsafe), eqs)
  | .defD nm U ty val s _ => (E.extend (.defnInfo nm U ty val s), eqs)
  | .thmD nm U ty val _ => (E.extend (.thmInfo nm U ty val), eqs)
  | .opaqueD nm U ty val isUnsafe _ => (E.extend (.opaqueInfo nm U ty val isUnsafe), eqs)
  | .quotD => (E.addQuot, fun df => eqs df ∨ df = quotEqn)
  | .inductD isUnsafe decl _ _ =>
      ((blockInfos decl isUnsafe).foldl Spec.Env.extend E,
        fun df => eqs df ∨ df ∈ blockEqns decl isUnsafe)
  | .mutualD U s defs => ((mutualInfos U s defs).foldl Spec.Env.extend E, eqs)

variable {ext : Bool} {pg : ProjGuardPolicy} {policy : AxiomPolicy} {fr : Frame}

/-- A claim is accepted exactly when the specification derives it. -/
theorem accepted_iff {E : Spec.Env} {eqs : Equation → Prop} (closed : Spec.EnvClosed E eqs)
    (c : DeclClaim) :
    Accepted ext pg E eqs fr c ↔ TypedDefEq ext pg E eqs c.U c.safety c.Γ c.e c.e' c.A := by
  classical
  exact accepts_iff_typedDefEq (Γ := c.Γ) closed fr (levels_nodup c.Γ.length)
    (levels_length c.Γ.length) c.e c.e' c.A

/-- Closedness makes each of the owner's embedded judgments
equivalent to the corresponding specification judgment. -/
theorem bodyClaims_iff {E : Spec.Env} {eqs : Equation → Prop} {U : Nat}
    {s : DefinitionSafety} {defs : List MutualDef} (closed : Spec.EnvClosed E eqs) :
    BodyClaims ext pg E eqs fr U s defs ↔
      ∀ d ∈ defs, IntroducedAt ext pg E eqs U s [] d.value d.type := by
  have same : (fun u mode Γ x y A => Accepted ext pg E eqs fr ⟨u,mode,Γ,x,y,A⟩) =
      TypedDefEq ext pg E eqs := by
    funext u mode Γ x y A
    exact propext (accepted_iff closed ⟨u,mode,Γ,x,y,A⟩)
  unfold BodyClaims
  rw [same]
  rfl

/-- The claims of an inductive block's check are accepted exactly when they are instances of the
specification's judgment. -/
theorem accepted_block_iff {E : Spec.Env} {eqs : Equation → Prop} (closed : Spec.EnvClosed E eqs)
    (s : DefinitionSafety) (cs : List Block.Claim) :
    (∀ c ∈ cs.map (claimOfBlock s), Accepted ext pg E eqs fr c) ↔
      ∀ c ∈ cs, (typedJ ext pg E eqs s).At c := by
  rw [List.forall_mem_map]
  exact ⟨fun h c hc => (accepted_iff closed _).mp (h c hc),
    fun h c hc => (accepted_iff closed _).mpr (h c hc)⟩

/-- A block's type formers keep a closed environment closed, once its check holds over the
specification's judgment in that environment. -/
theorem typesEnv_closed {E : Spec.Env} {eqs : Equation → Prop} (closed : Spec.EnvClosed E eqs)
    {s : DefinitionSafety} {isUnsafe : Bool} {decl : InductDecl} {inEnv : InductDecl → Prop}
    {JT : Block.Judgment} (h : Block.WF (typedJ ext pg E eqs s) inEnv JT decl isUnsafe) :
    Spec.EnvClosed ((typeInfos decl isUnsafe).foldl Spec.Env.extend E) eqs :=
  closed.foldl_extend (h.typeInfos_closed (typedJ_closed closed) isUnsafe)
    (fun ci hci => blockInfos_noDelta decl isUnsafe ci (typeInfos_sublist decl isUnsafe ci hci))

/-- A block of mutual definitions with closed values, whose types are typed in a closed
environment, keeps it closed. -/
theorem mutualEnv_closed {E : Spec.Env} {eqs : Equation → Prop} (closed : Spec.EnvClosed E eqs)
    {U : ℕ} {s : DefinitionSafety} {defs : List MutualDef}
    (hty : ∀ d ∈ defs, TypedDefEq ext pg E eqs U s [] d.type d.type (.sort d.level))
    (hcl : ∀ d ∈ defs, d.value.ClosedN 0) :
    Spec.EnvClosed ((mutualInfos U s defs).foldl Spec.Env.extend E) eqs := by
  refine closed.foldl_extend_delta (fun ci hci => ?_) (fun ci hci v hv => ?_)
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hci
    exact (closed_of_typed closed (hty d hd)).1
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hci
    cases hv
    exact hcl d hd

/-- One step of the owner: a declaration whose claims are accepted and whose checks hold installs
its rule generators. -/
inductive OwnerStep (ext : Bool) (pg : ProjGuardPolicy) (policy : AxiomPolicy) (fr : Frame) :
    (Spec.Env × (Equation → Prop)) → (Spec.Env × (Equation → Prop)) → Prop where
  | admit {E eqs} (d : LeanDecl) (checks : d.Checks ext pg policy fr E eqs)
      (accepted : ∀ c ∈ d.claims, Accepted ext pg E eqs fr c)
      (acceptedT : ∀ c ∈ d.typeClaims, Accepted ext pg (d.typesEnv E) eqs fr c) :
      OwnerStep ext pg policy fr (E, eqs) (d.install E eqs)

/-- The owner's history. -/
inductive OwnerHistory (ext : Bool) (pg : ProjGuardPolicy) (policy : AxiomPolicy) (fr : Frame) :
    (Spec.Env × (Equation → Prop)) → (Spec.Env × (Equation → Prop)) → Prop where
  | refl (st) : OwnerHistory ext pg policy fr st st
  | step {s₁ s₂ s₃} :
      OwnerHistory ext pg policy fr s₁ s₂ → OwnerStep ext pg policy fr s₂ s₃ →
      OwnerHistory ext pg policy fr s₁ s₃

/-- The owner admits a declaration at a state: its checks hold and its claims are accepted. -/
def Admits (ext : Bool) (pg : ProjGuardPolicy) (policy : AxiomPolicy) (fr : Frame) (d : LeanDecl)
    (st : Spec.Env × (Equation → Prop)) : Prop :=
  d.Checks ext pg policy fr st.1 st.2 ∧ (∀ c ∈ d.claims, Accepted ext pg st.1 st.2 fr c) ∧
    ∀ c ∈ d.typeClaims, Accepted ext pg (d.typesEnv st.1) st.2 fr c

theorem ownerStep_iff_admits {st st' : Spec.Env × (Equation → Prop)} :
    OwnerStep ext pg policy fr st st' ↔ ∃ d, Admits ext pg policy fr d st ∧ st' = d.install st.1 st.2 := by
  constructor
  · rintro ⟨d, checks, acc, accT⟩; exact ⟨d, ⟨checks, acc, accT⟩, rfl⟩
  · rintro ⟨d, ⟨checks, acc, accT⟩, rfl⟩
    obtain ⟨E, eqs⟩ := st
    exact .admit d checks acc accT

/-- **The owner's step is the specification's admission**, from a closed environment. -/
theorem OwnerStep.iff_typedDeclStep {E : Spec.Env} {eqs : Equation → Prop}
    (closed : Spec.EnvClosed E eqs) (st' : Spec.Env × (Equation → Prop)) :
    OwnerStep ext pg policy fr (E, eqs) st' ↔ TypedDeclStep ext pg policy (E, eqs) st' := by
  constructor
  · rintro ⟨d, checks, acc, accT⟩
    have acc' : ∀ c ∈ d.claims, TypedDefEq ext pg E eqs c.U c.safety c.Γ c.e c.e' c.A :=
      fun c hc => (accepted_iff closed c).mp (acc c hc)
    cases d with
    | axiomD nm U ty isUnsafe u =>
      obtain ⟨h1, h2, h3, h4⟩ := checks
      exact .addAxiom nm U ty isUnsafe u h1 h2 h3 h4 (acc' _ (List.mem_cons_self ..))
    | defD nm U ty val s u =>
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := checks
      exact .addDef nm U ty val s u h1 h2 h3 h4 h5 h6
        (acc' ⟨U, .safe, [], ty, ty, .sort u⟩ (by simp [LeanDecl.claims]))
        (acc' ⟨U, .safe, [], val, val, ty⟩ (by simp [LeanDecl.claims]))
    | thmD nm U ty val u =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := checks
      exact .addThm nm U ty val u h1 h2 h3 h4
        (acc' ⟨U, .safe, [], ty, ty, .sort u⟩ (by simp [LeanDecl.claims])) h5
        (acc' ⟨U, .safe, [], val, val, ty⟩ (by simp [LeanDecl.claims]))
    | opaqueD nm U ty val isUnsafe u =>
      obtain ⟨h1, h2, h3, h4⟩ := checks
      exact .addOpaque nm U ty val isUnsafe u h1 h2 h3 h4
        (acc' ⟨U, .safe, [], ty, ty, .sort u⟩ (by simp [LeanDecl.claims]))
        (acc' ⟨U, .safe, [], val, val, ty⟩ (by simp [LeanDecl.claims]))
    | quotD => exact .addQuot checks.1 checks.2.1 checks.2.2
    | inductD isUnsafe decl csE csT =>
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := checks
      have hE := (accepted_block_iff closed (safetyOf isUnsafe) csE).mp acc
      have hW : Block.WF (typedJ ext pg E eqs (safetyOf isUnsafe))
          (Block.InEnvOf E eqs (safetyOf isUnsafe)) (Block.Judgment.ofList csT) decl isUnsafe :=
        h5.mono (Block.of_ofList hE) (fun _ h => h) (fun _ _ _ _ _ h => h)
      have hT := (accepted_block_iff (typesEnv_closed (isUnsafe := isUnsafe) closed hW)
        (safetyOf isUnsafe) csT).mp accT
      exact .addInductive isUnsafe decl h1 h2 h3 h4 (Block.WF.of_claims hE hT h5) h6
    | mutualD U s defs =>
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, introduced⟩ := checks
      have hty : ∀ d ∈ defs, TypedDefEq ext pg E eqs U s [] d.type d.type (.sort d.level) :=
        fun d hd => acc' ⟨U, s, [], d.type, d.type, .sort d.level⟩
          (List.mem_map_of_mem (f := fun d : MutualDef =>
            (⟨U, s, [], d.type, d.type, .sort d.level⟩ : DeclClaim)) hd)
      have hc := mutualEnv_closed closed hty h9
      exact .addMutual U s defs h1 h2 h3 h4 h5 h6 h7 h8 h9 hty
        ((bodyClaims_iff hc).mp introduced)
  · intro h
    have acc : ∀ {d : LeanDecl},
        (∀ c ∈ d.claims, TypedDefEq ext pg E eqs c.U c.safety c.Γ c.e c.e' c.A) →
        ∀ c ∈ d.claims, Accepted ext pg E eqs fr c :=
      fun hd c hc => (accepted_iff closed c).mpr (hd c hc)
    cases h with
    | addAxiom nm U ty isUnsafe u hfresh hpol hstd hscope hty =>
      exact .admit (.axiomD nm U ty isUnsafe u) ⟨hfresh, hpol, hstd, hscope⟩
        (acc (by simp only [LeanDecl.claims, List.mem_singleton]; rintro c rfl; exact hty))
        (fun _ h => nomatch h)
    | addDef nm U ty val s u hfresh hnotq hs hpol hscopeT hscopeV hty hval =>
      exact .admit (.defD nm U ty val s u) ⟨hfresh, hnotq, hs, hpol, hscopeT, hscopeV⟩
        (acc (by simp only [LeanDecl.claims, List.mem_cons, List.mem_nil_iff, or_false];
                 rintro c (rfl | rfl) <;> assumption))
        (fun _ h => nomatch h)
    | addThm nm U ty val u hfresh hnotq hscopeT hscopeV hty hprop hval =>
      exact .admit (.thmD nm U ty val u) ⟨hfresh, hnotq, hscopeT, hscopeV, hprop⟩
        (acc (by simp only [LeanDecl.claims, List.mem_cons, List.mem_nil_iff, or_false];
                 rintro c (rfl | rfl) <;> assumption))
        (fun _ h => nomatch h)
    | addOpaque nm U ty val isUnsafe u hfresh hnotq hpol hscopeT hty hval =>
      exact .admit (.opaqueD nm U ty val isUnsafe u) ⟨hfresh, hnotq, hpol, hscopeT⟩
        (acc (by simp only [LeanDecl.claims, List.mem_cons, List.mem_nil_iff, or_false];
                 rintro c (rfl | rfl) <;> assumption))
        (fun _ h => nomatch h)
    | addQuot hinit heq hfresh =>
      exact .admit .quotD ⟨hinit, heq, hfresh⟩ (fun _ h => nomatch h) (fun _ h => nomatch h)
    | addInductive isUnsafe decl hpol hnotq hfresh hnodup hwf hlaid =>
      obtain ⟨cs, csT, hcs, hcsT, hW⟩ := hwf.finite
      exact .admit (.inductD isUnsafe decl cs csT) ⟨hpol, hnotq, hfresh, hnodup, hW, hlaid⟩
        ((accepted_block_iff closed (safetyOf isUnsafe) cs).mpr hcs)
        ((accepted_block_iff (typesEnv_closed (isUnsafe := isUnsafe) closed hwf)
          (safetyOf isUnsafe) csT).mpr hcsT)
    | addMutual U s defs hne hs hpol hnotq hfresh hnodup hscopeT hscopeV hclosedV hty hval =>
      have hc := mutualEnv_closed closed hty hclosedV
      refine .admit (.mutualD U s defs)
        ⟨hne, hs, hpol, hnotq, hfresh, hnodup, hscopeT, hscopeV, hclosedV,
          (bodyClaims_iff hc).mpr hval⟩ ?_ ?_
      · simp only [LeanDecl.claims, List.forall_mem_map]
        exact fun d hd => (accepted_iff closed ⟨U, s, [], d.type, d.type, .sort d.level⟩).mpr
          (hty d hd)
      · simp only [LeanDecl.typeClaims, LeanDecl.typesEnv, List.forall_mem_map]
        exact fun d hd => (accepted_iff hc ⟨U, s, [], d.value, d.value, d.type⟩).mpr
          (IntroducedAt.typed (hval d hd))

/-- **The owner's histories reach exactly the environments the specification's admission
reaches**, from any closed environment, in particular the empty one. -/
theorem owner_history_iff_of_closed {st : Spec.Env × (Equation → Prop)}
    (closed : Spec.EnvClosed st.1 st.2) (st' : Spec.Env × (Equation → Prop)) :
    OwnerHistory ext pg policy fr st st' ↔ TypedEnvExt ext pg policy st st' := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl _
    | @step s₂ s₃ _ hs ih =>
      have c₂ : Spec.EnvClosed s₂.1 s₂.2 := ih.envClosed closed
      obtain ⟨E₂, eqs₂⟩ := s₂
      exact .step ih ((OwnerStep.iff_typedDeclStep c₂ s₃).mp hs)
  · intro h
    induction h with
    | refl => exact .refl _
    | @step s₂ s₃ h₁ hs ih =>
      have c₂ : Spec.EnvClosed s₂.1 s₂.2 := h₁.envClosed closed
      obtain ⟨E₂, eqs₂⟩ := s₂
      exact .step ih ((OwnerStep.iff_typedDeclStep c₂ s₃).mpr hs)

theorem owner_history_iff (st' : Spec.Env × (Equation → Prop)) :
    OwnerHistory ext pg policy fr (Spec.Env.empty, fun _ => False) st' ↔
      TypedEnvExt ext pg policy (Spec.Env.empty, fun _ => False) st' :=
  owner_history_iff_of_closed (st := (Spec.Env.empty, fun _ => False)) envClosed_empty st'

/-- **The kernel's accepted board in the owner's final environment**: in the environment an
owner's history from the empty environment reaches, the kernel accepts the encoding of
`Γ ⊢ e ≡ e' : A` exactly when the specification derives it in that environment. -/
theorem owner_board_iff {E : Spec.Env} {eqs : Equation → Prop}
    (h : OwnerHistory ext pg policy fr (Spec.Env.empty, fun _ => False) (E, eqs))
    [DecidablePred eqs] {U : ℕ} {safety : DefinitionSafety}
    {ns : List ℕ} {Γ : List LocalDecl} (nodup : ns.Nodup) (len : ns.length = Γ.length)
    (e e' A : Expr) :
    (∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧ ∃ proof root,
      ProofReconstruction.checkImplicit (matcherOf (extTable ext pg E eqs U safety) fr
        (extTable_determined ext pg E eqs U safety)) gs proof root (encEqX ns Γ e e' A) = true) ↔
      TypedDefEq ext pg E eqs U safety Γ e e' A :=
  accepts_iff_typedDefEq ((owner_history_iff _).mp h).envClosed_of_empty fr nodup len e e' A

/-- In the owner's final environment, the claims of every past declaration remain accepted:
checking is incremental. -/
theorem OwnerHistory.accepted_persists {st st' : Spec.Env × (Equation → Prop)}
    (closed : Spec.EnvClosed st.1 st.2) (h : OwnerHistory ext pg policy fr st st') {c : DeclClaim}
    (hc : Accepted ext pg st.1 st.2 fr c) : Accepted ext pg st'.1 st'.2 fr c := by
  have hadm := (owner_history_iff_of_closed closed st').mp h
  rw [accepted_iff closed] at hc
  rw [accepted_iff (hadm.envClosed closed)]
  exact hc.envMono hadm.le.lookup (fun _ => hadm.eqs_mono)

end Mettapedia.Logic.TierZero.Adequacy.LeanExt.Owner
