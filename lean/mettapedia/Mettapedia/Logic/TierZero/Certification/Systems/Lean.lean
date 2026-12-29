module

public import Mettapedia.Languages.Lean.Spec.CheckDecl
public import Mettapedia.Languages.Lean.Spec.Metatheory
public import Mettapedia.Logic.TierZero.Certification.Signature
public import Mettapedia.GSLT.LanguageDef.KernelAuthority

/-!
# Lean 4 on its own terms: the signature of its rules and its checker

Lean's logic is its typed definitional equality `Spec.TypedDefEq ext pg E eqs U safety`, the
judgment `Γ ⊢ e₁ ≡ e₂ : A`, whose diagonal `Γ ⊢ e ≡ e : A` is typing. Its checker is the
specification's conversion checker `Spec.Check.check`, which follows the algorithm of Lean's
kernel, and its certificates are terms. Here the logic is presented as a judgment signature of
its own rules, and the checker is judged against that signature.

## The signature of Lean's rules

`Rules ext pg E eqs U safety ps j` has one case for each constructor of `TypedDefEq`. Its premises
`ps` are the constructor's premises in their order, and its hypotheses are the constructor's side
conditions. `projDF` has a premise about the structure's declared type only where this type is not
written as a telescope over a sort (`unfoldingPremise`). Two constructors have families of
premises: `projDF` asks the binder domain of a
step of the constructor's telescope to be a proposition where a decidable condition holds, listed
for the steps `k < nP + i` that meet it, in order; `projBeta` types each of the constructor's
`nP + nF` arguments at its domain, one premise each, in order. So every rule has finitely many
premises, each a judgment of the same form, and the presentation is `ofRules (Rules …)`, with
signature `signature …`.

* `derives_iff_typedDefEq`: `Derives (Rules …) ⟨Γ, e₁, e₂, A⟩ ↔ TypedDefEq … Γ e₁ e₂ A`, by
  induction over derivations in one direction and over `TypedDefEq` in the other.
* `provable_iff`: provability in `signature …` is `TypedDefEq`.

## The checker on Lean's certificates

* `termChecker`: a claim `(Γ, A)` and a certificate `(e, fuel)`, accepted when the checker checks
  `Γ ⊢ e ≡ e : A` with premises nested at most `fuel` deep. It is sound for inhabitation in the
  signature (`termChecker_sound`): an accepted claim has some `e` with `Γ ⊢ e ≡ e : A` provable.
* `defEqChecker`: a claim `Γ ⊢ e₁ ≡ e₂ : A` and a certificate that is only fuel; it is sound for
  provability (`defEqChecker_sound`).

Both soundness theorems have the hypotheses of `Check.check_sound`: the equations `eqL` the
checker rewrites with are among `eqs`, and each arithmetic operation of `arithL` has its literal
family (`NatOp.Family`) in the logic.

**Fuel.** Answers are monotone in fuel (`Check.run_mono`): an acceptance at some fuel is an
acceptance at every larger fuel (`check_mono`, `termChecker_mono`, `defEqChecker_mono`), and a
refusal with fuel to spare is a refusal at every larger fuel (`check_eq_false_of_isNo`).

**Not proved: completeness.** Nothing here states that a provable judgment, or an inhabited type,
has an accepted certificate: the checker decides the judgment incompletely, with fuel. The two
checkers are sound for the signature's provability; exact authority (`Checker.Authority`) would
also need certificate completeness, which is not proved. In the terms of the tier-0 criterion,
Lean's checker is a de Bruijn checker at tier 1 (below), and on the trust axis it is verified for
soundness alone.

## Declarations

`declChecker` checks one declaration in `(E, eqs)` (`Check.checkDecl`), and that an inductive block
has its parameters written in its first type (`Check.Decl.parametersB`); its meaning is the
admission step `TypedDeclStep` (`declChecker_sound`). `declsChecker` checks a list of declarations
in order (`Check.checkDecls`); its meaning is the sequence of admissions `TypedEnvExt`
(`declsChecker_sound`). The sequence checker admits the first forty declarations of Lean's
`Init.Prelude` in the kernel's order (`Validation.Lean.PreludeReplay.prelude_prefix_admitted`).

## The Poincaré axis: tier 1

A certificate is a term, or only fuel; it records no conversion step. The checker computes the
conversions itself: beta, zeta (`let`), delta (unfolding definitions and theorems), iota
(rewriting by the registered equations: the recursors' computation rules and the quotient's),
function eta, structure eta, proof irrelevance and the literal arithmetic of the `Nat`
operations. Every computed step is an instance of a rule of the signature or of a family
derivable in it (the literal families, by hypothesis), so soundness lands in the signature
itself, not in an extension by computed axioms.

## Controls

* Positive: `fun (p : Prop) (h : p) => h` is accepted at `(p : Prop) → p → (fun (α : Prop) => α) p`
  through a beta step its certificate does not record (`idProp_accepted`, `idProp_inhabits`);
  two hypotheses of one proposition are accepted as definitionally equal, by proof irrelevance
  (`irrel_accepted`, `irrel_provable`); and the theorem `∀ p : Prop, p → p`, proved by that term,
  is admitted from the empty environment (`idThm_accepted`, `idThm_admitted`).
* Negative: the same term is refused at `(p : Prop) → p` (`idProp_false_refused`), and
  `Sort 0 ≡ Sort 1` is refused (`sort_refused`), each with fuel to spare, so at every larger
  fuel. In every closed environment no judgment `[] ⊢ #i ≡ e : A` is provable
  (`bvar_not_provable`, from closedness, `TypedDefEq.closedN`), so the checkers refuse it at every
  fuel (`bvar_refused`, `bvar_term_refused`).
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Certification.Systems.Lean

open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.NatLitArith (NatOp)
open Mettapedia.TypeTheory.JudgmentDerivation (Signature)
open Mettapedia.GSLT.LanguageDef.KernelAuthority (Checker)
open Lean4Lean

/-! ## Judgments and rules -/

/-- A judgment `Γ ⊢ e₁ ≡ e₂ : A` of Lean's typed definitional equality, over a local context
listed innermost first. Typing `Γ ⊢ e : A` is the judgment `Γ ⊢ e ≡ e : A`. -/
structure Judgment where
  ctx : List LocalDecl
  lhs : Expr
  rhs : Expr
  type : Expr

/-- `projDF`'s guard is decided: under `strictNeverZero` by the syntactic test, which is exact
(`levelNeverZero_iff`), under `semEqZero` by lean4lean's decision of level equivalence. -/
@[instance_reducible] def decidableProjStructNeverProp : (pg : ProjGuardPolicy) → (l : VLevel) →
    Decidable (projStructNeverProp pg l)
  | .strictNeverZero, l => decidable_of_iff _ (levelNeverZero_iff l)
  | .semEqZero, l => inferInstanceAs (Decidable (¬ l ≈ .zero))

attribute [local instance] decidableProjStructNeverProp

/-- The premise of `projDF` about the declared type `T` of a structure, at the levels `ls`: where
`T` is not written as `n` products over a sort, it is equal to the telescope `Δ` over `Sort l`. -/
def unfoldingPremise (Γ : List LocalDecl) (T : Expr) (n : Nat) (ls : List VLevel) (Δ : List Expr)
    (l v : VLevel) : List Judgment :=
  match T.arity? n with
  | some _ => []
  | none => [⟨Γ, T.instL ls, (Expr.forallTel Δ (.sort l)).instL ls, .sort v⟩]

theorem mem_unfoldingPremise {Γ : List LocalDecl} {T : Expr} {n : Nat} {ls : List VLevel}
    {Δ : List Expr} {l v : VLevel} {j : Judgment} :
    j ∈ unfoldingPremise Γ T n ls Δ l v ↔ T.arity? n = none ∧
      j = ⟨Γ, T.instL ls, (Expr.forallTel Δ (.sort l)).instL ls, .sort v⟩ := by
  unfold unfoldingPremise
  split
  next written => simp [written]
  next hidden => simp [hidden]

/-- **Lean's typing rules**, one for each constructor of `TypedDefEq`, named after it:
`Rules ext pg E eqs U safety ps j` concludes `j` from the premises `ps`, the constructor's
premises in their order, under the constructor's side conditions. `projDF` lists its domain
premises for the steps `k < nP + i` where its condition holds, and `projBeta` its argument
typings, in order. -/
inductive Rules (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqs : Equation → Prop) (U : Nat)
    (safety : DefinitionSafety) : List Judgment → Judgment → Prop where
  | bvar {Γ i A} :
      LocalTyLookup Γ i A →
      Rules ext pg E eqs U safety [] ⟨Γ, .bvar i, .bvar i, A⟩
  | symm {Γ e₁ e₂ A} :
      Rules ext pg E eqs U safety [⟨Γ, e₁, e₂, A⟩] ⟨Γ, e₂, e₁, A⟩
  | trans {Γ e₁ e₂ e₃ A} :
      Rules ext pg E eqs U safety [⟨Γ, e₁, e₂, A⟩, ⟨Γ, e₂, e₃, A⟩] ⟨Γ, e₁, e₃, A⟩
  | sortDF {Γ} {l l' : VLevel} :
      l.WF U → l'.WF U → l ≈ l' →
      Rules ext pg E eqs U safety [] ⟨Γ, .sort l, .sort l', .sort (.succ l)⟩
  | constDF {Γ c} {ci : ConstInfo} {ls ls' : List VLevel} :
      E.lookup c = some ci →
      constAllowed safety ci →
      ci.type.LevelWF ci.uvars →
      (∀ l ∈ ls, l.WF U) →
      (∀ l ∈ ls', l.WF U) →
      ls.length = ci.uvars →
      List.Forall₂ (· ≈ ·) ls ls' →
      Rules ext pg E eqs U safety [] ⟨Γ, .const c ls, .const c ls', ci.type.instL ls⟩
  | appDF {Γ f f' a a' A B} :
      Rules ext pg E eqs U safety [⟨Γ, f, f', .forallE A B⟩, ⟨Γ, a, a', A⟩]
        ⟨Γ, .app f a, .app f' a', B.inst a⟩
  | lamDF {Γ A A' u body body' B} :
      Rules ext pg E eqs U safety [⟨Γ, A, A', .sort u⟩, ⟨.cdecl A :: Γ, body, body', B⟩]
        ⟨Γ, .lam A body, .lam A' body', .forallE A B⟩
  | forallEDF {Γ A A' u body body' v} :
      Rules ext pg E eqs U safety [⟨Γ, A, A', .sort u⟩, ⟨.cdecl A :: Γ, body, body', .sort v⟩]
        ⟨Γ, .forallE A body, .forallE A' body', .sort (.imax u v)⟩
  | defeqDF {Γ A B u e₁ e₂} :
      Rules ext pg E eqs U safety [⟨Γ, A, B, .sort u⟩, ⟨Γ, e₁, e₂, A⟩] ⟨Γ, e₁, e₂, B⟩
  | beta {Γ A e e' B} :
      Rules ext pg E eqs U safety [⟨.cdecl A :: Γ, e, e, B⟩, ⟨Γ, e', e', A⟩]
        ⟨Γ, .app (.lam A e) e', e.inst e', B.inst e'⟩
  | eta {Γ A B} {e : Expr} :
      Rules ext pg E eqs U safety [⟨Γ, e, e, .forallE A B⟩]
        ⟨Γ, .lam A (.app e.lift (.bvar 0)), e, .forallE A B⟩
  | proofIrrel {Γ p h h'} :
      Rules ext pg E eqs U safety [⟨Γ, p, p, .sort .zero⟩, ⟨Γ, h, h, p⟩, ⟨Γ, h', h', p⟩]
        ⟨Γ, h, h', p⟩
  | delta {Γ c} {ci : ConstInfo} {val : Expr} {ls : List VLevel} :
      E.lookup c = some ci →
      constAllowed safety ci →
      ci.deltaValue? = some val →
      ci.type.LevelWF ci.uvars →
      val.LevelWF ci.uvars →
      (∀ l ∈ ls, l.WF U) →
      ls.length = ci.uvars →
      Rules ext pg E eqs U safety [] ⟨Γ, .const c ls, val.instL ls, ci.type.instL ls⟩
  | extra {Γ} {df : Equation} {ls : List VLevel} :
      eqs df →
      eqAllowed safety df →
      df.lhs.LevelWF df.uvars →
      df.rhs.LevelWF df.uvars →
      df.type.LevelWF df.uvars →
      (∀ l ∈ ls, l.WF U) →
      ls.length = df.uvars →
      Rules ext pg E eqs U safety [] ⟨Γ, df.lhs.instL ls, df.rhs.instL ls, df.type.instL ls⟩
  | bvarZeta {Γ i val ty} :
      ext = true →
      LocalValLookup Γ i val ty →
      Rules ext pg E eqs U safety [] ⟨Γ, .bvar i, val, ty⟩
  | letDF {Γ A A' u v v' b b' B} :
      ext = true →
      Rules ext pg E eqs U safety
        [⟨Γ, A, A', .sort u⟩, ⟨Γ, v, v', A⟩, ⟨.ldecl A v :: Γ, b, b', B⟩]
        ⟨Γ, .letE A v b, .letE A' v' b', B.inst v⟩
  | zeta {Γ A v b B} :
      ext = true →
      Rules ext pg E eqs U safety [⟨Γ, v, v, A⟩, ⟨.ldecl A v :: Γ, b, b, B⟩]
        ⟨Γ, .letE A v b, b.inst v, B.inst v⟩
  | natLitDF {Γ n} :
      ext = true →
      E.lookup natName = some natInductInfo →
      Rules ext pg E eqs U safety
        [⟨Γ, natLitToConstructor n, natLitToConstructor n, .const natName []⟩]
        ⟨Γ, .lit (.natVal n), natLitToConstructor n, .const natName []⟩
  | strLitDF {Γ s} :
      ext = true →
      (∃ ci, E.lookup stringName = some ci ∧ constAllowed safety ci) →
      Rules ext pg E eqs U safety
        [⟨Γ, strLitToConstructor s, strLitToConstructor s, .const stringName []⟩]
        ⟨Γ, .lit (.strVal s), strLitToConstructor s, .const stringName []⟩
  | projDF {Γ tn indU T nP nI nN allNms isRec isRefl uInd ctorNm ctorU nF uCtor
            i ls params indices s₁ s₂ fieldLvl fieldTy}
      {ΓT ΔC : List Expr} {lT vT : VLevel} {BC : Expr}
      {rTys stepDoms stepBodies : List Expr} {finalBody : Expr} :
      ext = true →
      E.lookup tn = some (.inductInfo tn indU T nP nI nN allNms [ctorNm] isRec isRefl uInd) →
      E.lookup ctorNm = some (.ctorInfo ctorNm ctorU (Expr.forallTel ΔC BC) tn 0 nP nF uCtor) →
      T.ArityForm indU (nP + nI) ΓT lT →
      ΔC.length = nP + nF →
      i < nF →
      params.length = nP →
      indices.length = nI →
      ls.length = indU →
      ls.length = ctorU →
      (∀ l ∈ ls, l.WF U) →
      (Expr.forallTel ΔC BC).LevelWF ctorU →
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
      rTys[nP + i]? = some (.forallE fieldTy finalBody) →
      projFieldAllowed pg (lT.inst ls) fieldLvl →
      Rules ext pg E eqs U safety
        (unfoldingPremise Γ T (nP + nI) ls ΓT lT vT ++
          [⟨Γ, (Expr.const tn ls).appN (params ++ indices),
              (Expr.const tn ls).appN (params ++ indices), .sort (lT.inst ls)⟩,
            ⟨Γ, s₁, s₂, (Expr.const tn ls).appN (params ++ indices)⟩] ++
          ((List.finRange (nP + i)).filter fun k =>
              decide (nP ≤ k.val ∧ ¬ projStructNeverProp pg (lT.inst ls) ∧
                (stepBodies.getD k.val (.sort .zero)).hasLooseBVar 0 = true)).map
            (fun k => (⟨Γ, stepDoms.getD k.val (.sort .zero), stepDoms.getD k.val (.sort .zero),
              .sort .zero⟩ : Judgment)) ++
          [⟨Γ, fieldTy, fieldTy, .sort fieldLvl⟩])
        ⟨Γ, .proj tn i s₁, .proj tn i s₂, fieldTy⟩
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
      Rules ext pg E eqs U safety
        (List.ofFn (fun k : Fin (nP + nF) => (⟨Γ, args.getD k.val (.sort .zero),
            args.getD k.val (.sort .zero), aDoms.getD k.val (.sort .zero)⟩ : Judgment)) ++
          [⟨Γ, .proj tn i ((Expr.const ctorNm ls).appN args),
              .proj tn i ((Expr.const ctorNm ls).appN args), fieldTy⟩,
            ⟨Γ, val, val, fieldTy⟩])
        ⟨Γ, .proj tn i ((Expr.const ctorNm ls).appN args), val, fieldTy⟩
  | structEta {Γ tn indU T nP nN allNms isRefl uInd ctorNm ctorU nF uCtor ls params e}
      {ΔC : List Expr} {BC : Expr} :
      ext = true →
      E.lookup tn = some (.inductInfo tn indU T nP 0 nN allNms [ctorNm] false isRefl uInd) →
      E.lookup ctorNm = some (.ctorInfo ctorNm ctorU (Expr.forallTel ΔC BC) tn 0 nP nF uCtor) →
      ΔC.length = nP + nF →
      ls.length = indU →
      params.length = nP →
      Rules ext pg E eqs U safety
        [⟨Γ, e, e, (Expr.const tn ls).appN params⟩,
          ⟨Γ, (Expr.const ctorNm ls).appN
              (params ++ (List.range nF).map (fun j => Expr.proj tn j e)),
            (Expr.const ctorNm ls).appN
              (params ++ (List.range nF).map (fun j => Expr.proj tn j e)),
            (Expr.const tn ls).appN params⟩]
        ⟨Γ, e, (Expr.const ctorNm ls).appN
            (params ++ (List.range nF).map (fun j => Expr.proj tn j e)),
          (Expr.const tn ls).appN params⟩

/-- **The signature of Lean's rules**: the finite presentation of `Rules`. -/
abbrev signature (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqs : Equation → Prop) (U : Nat)
    (safety : DefinitionSafety) : Signature.{0} :=
  (ofRules (Rules ext pg E eqs U safety)).signature

/-! ## Derivability in the rules is `TypedDefEq` -/

section Equivalence

variable {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop} {U : Nat}
  {safety : DefinitionSafety}

/-- Every judgment derivable by the rules holds: induction over derivations, one rule at a
time. -/
theorem typedDefEq_of_derives {j : Judgment}
    (h : Mettapedia.Logic.Derives (Rules ext pg E eqs U safety) j) :
    TypedDefEq ext pg E eqs U safety j.ctx j.lhs j.rhs j.type := by
  induction h with
  | node _ _ r _ ih =>
    cases r with
    | bvar h => exact .bvar h
    | symm => exact .symm (ih _ List.mem_cons_self)
    | trans =>
      have first := ih _ List.mem_cons_self
      have second := ih _ (List.mem_cons_of_mem _ List.mem_cons_self)
      exact .trans first second
    | sortDF h1 h2 h3 => exact .sortDF h1 h2 h3
    | constDF h1 h2 h3 h4 h5 h6 h7 => exact .constDF h1 h2 h3 h4 h5 h6 h7
    | appDF =>
      exact .appDF (ih _ List.mem_cons_self) (ih _ (List.mem_cons_of_mem _ List.mem_cons_self))
    | lamDF =>
      exact .lamDF (ih _ List.mem_cons_self) (ih _ (List.mem_cons_of_mem _ List.mem_cons_self))
    | forallEDF =>
      exact .forallEDF (ih _ List.mem_cons_self)
        (ih _ (List.mem_cons_of_mem _ List.mem_cons_self))
    | defeqDF =>
      exact .defeqDF (ih _ List.mem_cons_self) (ih _ (List.mem_cons_of_mem _ List.mem_cons_self))
    | beta =>
      exact .beta (ih _ List.mem_cons_self) (ih _ (List.mem_cons_of_mem _ List.mem_cons_self))
    | eta => exact .eta (ih _ List.mem_cons_self)
    | proofIrrel =>
      exact .proofIrrel (ih _ List.mem_cons_self)
        (ih _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (ih _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    | delta h1 h2 h3 h4 h5 h6 h7 => exact .delta h1 h2 h3 h4 h5 h6 h7
    | extra h1 h2 h3 h4 h5 h6 h7 => exact .extra h1 h2 h3 h4 h5 h6 h7
    | bvarZeta h1 h2 => exact .bvarZeta h1 h2
    | letDF h =>
      exact .letDF h (ih _ List.mem_cons_self) (ih _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (ih _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    | zeta h =>
      exact .zeta h (ih _ List.mem_cons_self) (ih _ (List.mem_cons_of_mem _ List.mem_cons_self))
    | natLitDF h1 h2 => exact .natLitDF h1 h2 (ih _ List.mem_cons_self)
    | strLitDF h1 h2 => exact .strLitDF h1 h2 (ih _ List.mem_cons_self)
    | projDF h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 =>
      exact .projDF h1 h2 h3 h4
        (fun hidden => ih _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (mem_unfoldingPremise.mpr ⟨hidden, rfl⟩)))))
        h5 h6 h7 h8 h9 h10 h11 h12
        (ih _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          List.mem_cons_self))))
        (ih _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_cons_of_mem _ List.mem_cons_self)))))
        h13 h14 h15 h16 h17 h18
        (fun k hk₁ hk₂ hk₃ => ih _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨List.mem_finRange k,
            decide_eq_true ⟨hk₁, hk₂, hk₃⟩⟩, rfl⟩))))
        h19
        (ih _ (List.mem_append_right _ List.mem_cons_self))
        h20
    | projBeta h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 =>
      exact .projBeta h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
        (fun k => ih _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨k, rfl⟩)))
        (ih _ (List.mem_append_right _ List.mem_cons_self))
        (ih _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    | structEta h1 h2 h3 h4 h5 h6 =>
      exact .structEta h1 h2 h3 h4 h5 h6 (ih _ List.mem_cons_self)
        (ih _ (List.mem_cons_of_mem _ List.mem_cons_self))

/-- Every judgment of `TypedDefEq` is derivable by the rules: induction over `TypedDefEq`, each
constructor read as its rule. -/
theorem derives_of_typedDefEq {Γ : List LocalDecl} {e₁ e₂ A : Expr}
    (h : TypedDefEq ext pg E eqs U safety Γ e₁ e₂ A) :
    Mettapedia.Logic.Derives (Rules ext pg E eqs U safety) ⟨Γ, e₁, e₂, A⟩ := by
  induction h with
  | bvar h => exact .node _ _ (.bvar h) fun _ h => nomatch h
  | symm _ ih => exact .node _ _ .symm (by simpa using ih)
  | @trans _ _ e₂ _ _ _ _ ih₁ ih₂ =>
    exact .node _ _ (.trans (e₂ := e₂)) (by simp [ih₁, ih₂])
  | sortDF h1 h2 h3 => exact .node _ _ (.sortDF h1 h2 h3) fun _ h => nomatch h
  | constDF h1 h2 h3 h4 h5 h6 h7 =>
    exact .node _ _ (.constDF h1 h2 h3 h4 h5 h6 h7) fun _ h => nomatch h
  | @appDF _ _ _ _ _ A _ _ _ ih₁ ih₂ => exact .node _ _ (.appDF (A := A)) (by simp [ih₁, ih₂])
  | @lamDF _ _ _ u _ _ _ _ _ ih₁ ih₂ => exact .node _ _ (.lamDF (u := u)) (by simp [ih₁, ih₂])
  | forallEDF _ _ ih₁ ih₂ => exact .node _ _ .forallEDF (by simp [ih₁, ih₂])
  | @defeqDF _ A _ u _ _ _ _ ih₁ ih₂ =>
    exact .node _ _ (.defeqDF (A := A) (u := u)) (by simp [ih₁, ih₂])
  | beta _ _ ih₁ ih₂ => exact .node _ _ .beta (by simp [ih₁, ih₂])
  | eta _ ih => exact .node _ _ .eta (by simpa using ih)
  | proofIrrel _ _ _ ih₁ ih₂ ih₃ => exact .node _ _ .proofIrrel (by simp [ih₁, ih₂, ih₃])
  | delta h1 h2 h3 h4 h5 h6 h7 =>
    exact .node _ _ (.delta h1 h2 h3 h4 h5 h6 h7) fun _ h => nomatch h
  | extra h1 h2 h3 h4 h5 h6 h7 =>
    exact .node _ _ (.extra h1 h2 h3 h4 h5 h6 h7) fun _ h => nomatch h
  | bvarZeta h1 h2 => exact .node _ _ (.bvarZeta h1 h2) fun _ h => nomatch h
  | @letDF _ _ _ u _ _ _ _ _ h _ _ _ ih₁ ih₂ ih₃ =>
    exact .node _ _ (.letDF (u := u) h) (by simp [ih₁, ih₂, ih₃])
  | zeta h _ _ ih₁ ih₂ => exact .node _ _ (.zeta h) (by simp [ih₁, ih₂])
  | natLitDF h1 h2 _ ih => exact .node _ _ (.natLitDF h1 h2) (by simpa using ih)
  | strLitDF h1 h2 _ ih => exact .node _ _ (.strLitDF h1 h2) (by simpa using ih)
  | @projDF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ vT _ _ _ _ _ h1 h2 h3 h4 _ h5 h6
      h7 h8 h9 h10 h11 h12 _ _ h13 h14 h15 h16 h17 h18 _ h19 _ h20 ihUnfolding ihT ihS ihDoms
      ihField =>
    refine .node _ _ (.projDF (vT := vT) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
      h18 h19 h20) fun p hp => ?_
    rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hp with hp | hp
      · rcases List.mem_append.mp hp with hp | hp
        · obtain ⟨hidden, rfl⟩ := mem_unfoldingPremise.mp hp
          exact ihUnfolding hidden
        · rcases List.mem_cons.mp hp with rfl | hp
          · exact ihT
          · rcases List.mem_singleton.mp hp with rfl
            exact ihS
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
        obtain ⟨hk₁, hk₂, hk₃⟩ := of_decide_eq_true (List.mem_filter.mp hk).2
        exact ihDoms k hk₁ hk₂ hk₃
    · rcases List.mem_singleton.mp hp with rfl
      exact ihField
  | projBeta h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 _ _ _ ihArgs ih₁ ih₂ =>
    refine .node _ _ (.projBeta h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14)
      fun p hp => ?_
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hp
      exact ihArgs k
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact ih₁
      · rcases List.mem_singleton.mp hp with rfl
        exact ih₂
  | structEta h1 h2 h3 h4 h5 h6 _ _ ih₁ ih₂ =>
    exact .node _ _ (.structEta h1 h2 h3 h4 h5 h6) (by simp [ih₁, ih₂])

/-- **The rules derive exactly Lean's typed definitional equality.** -/
theorem derives_iff_typedDefEq {Γ : List LocalDecl} {e₁ e₂ A : Expr} :
    Mettapedia.Logic.Derives (Rules ext pg E eqs U safety) ⟨Γ, e₁, e₂, A⟩ ↔
      TypedDefEq ext pg E eqs U safety Γ e₁ e₂ A :=
  ⟨typedDefEq_of_derives, derives_of_typedDefEq⟩

/-- **Provability in the signature of Lean's rules is Lean's typed definitional equality.** -/
theorem provable_iff {Γ : List LocalDecl} {e₁ e₂ A : Expr} :
    (signature ext pg E eqs U safety).Provable ⟨Γ, e₁, e₂, A⟩ ↔
      TypedDefEq ext pg E eqs U safety Γ e₁ e₂ A :=
  (derives_iff _ _).symm.trans derives_iff_typedDefEq

end Equivalence

/-! ## The checker on Lean's certificates -/

/-- **Lean's checker on Lean's certificates, terms**: the claim `(Γ, A)` with the certificate
`(e, fuel)` is accepted when the checker checks `Γ ⊢ e ≡ e : A`, with the extensions when `ext`,
the equations `eqL`, arithmetic by the operations `arithL`, `U` universe parameters and the
safety `safety`, with premises nested at most `fuel` deep. The certificate records no conversion
step. -/
def termChecker (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (arithL : List NatOp) (U : Nat) (safety : DefinitionSafety) :
    Checker (List LocalDecl × Expr) (Expr × Nat) where
  check claim certificate :=
    Check.check ext pg E eqL arithL U safety certificate.2 claim.1 certificate.1 certificate.1
      claim.2

/-- **The checker on definitional equalities**: the claim `Γ ⊢ e₁ ≡ e₂ : A` with the certificate
`fuel`, which is all a certificate of a conversion is. -/
def defEqChecker (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (arithL : List NatOp) (U : Nat) (safety : DefinitionSafety) : Checker Judgment Nat where
  check j fuel := Check.check ext pg E eqL arithL U safety fuel j.ctx j.lhs j.rhs j.type

section Soundness

variable {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
  {eqL : List Equation} {arithL : List NatOp} {U : Nat} {safety : DefinitionSafety}

/-- **The checker is sound for inhabitation in the signature of Lean's rules**: an accepted claim
`(Γ, A)` has a term `e` with `Γ ⊢ e ≡ e : A` provable, the certificate's term. Completeness is
not proved. -/
theorem termChecker_sound (hL : ∀ df ∈ eqL, eqs df)
    (hA : ∀ op ∈ arithL, op.Family ext pg E eqs U safety) :
    (termChecker ext pg E eqL arithL U safety).Sound
      fun claim => ∃ e, (signature ext pg E eqs U safety).Provable ⟨claim.1, e, e, claim.2⟩ :=
  fun _ certificate accepted =>
    ⟨certificate.1, provable_iff.mpr (Check.check_sound hL hA accepted)⟩

/-- **The checker is sound for definitional equality in the signature of Lean's rules.**
Completeness is not proved. -/
theorem defEqChecker_sound (hL : ∀ df ∈ eqL, eqs df)
    (hA : ∀ op ∈ arithL, op.Family ext pg E eqs U safety) :
    (defEqChecker ext pg E eqL arithL U safety).Sound (signature ext pg E eqs U safety).Provable :=
  fun _ _ accepted => provable_iff.mpr (Check.check_sound hL hA accepted)

end Soundness

/-! ## Fuel -/

section Fuel

variable {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqL : List Equation}
  {arithL : List NatOp} {U : Nat} {safety : DefinitionSafety}

/-- **Acceptance is monotone in fuel** (`Check.run_mono`): a check that succeeds at some fuel
succeeds at every larger fuel. -/
theorem check_mono {fuel fuel' : Nat} (hle : fuel ≤ fuel') {Γ : List LocalDecl} {e₁ e₂ A : Expr}
    (h : Check.check ext pg E eqL arithL U safety fuel Γ e₁ e₂ A = true) :
    Check.check ext pg E eqL arithL U safety fuel' Γ e₁ e₂ A = true := by
  unfold Check.check at h ⊢
  rwa [Check.checkRes_mono hle fun hout => by simp [hout, Check.Res.isOk] at h]

/-- **A refusal with fuel to spare is final**: when the search refuses at `fuel`, rather than
reaching the end of its fuel, the check fails at every larger fuel. -/
theorem check_eq_false_of_isNo {fuel fuel' : Nat} (hle : fuel ≤ fuel') {Γ : List LocalDecl}
    {e₁ e₂ A : Expr}
    (h : (Check.checkRes ext pg E eqL arithL U safety fuel Γ e₁ e₂ A).isNo = true) :
    Check.check ext pg E eqL arithL U safety fuel' Γ e₁ e₂ A = false := by
  unfold Check.check
  rw [Check.checkRes_mono hle fun hout => by simp [hout, Check.Res.isNo] at h]
  revert h
  cases Check.checkRes ext pg E eqL arithL U safety fuel Γ e₁ e₂ A <;>
    simp [Check.Res.isNo, Check.Res.isOk]

theorem termChecker_mono {claim : List LocalDecl × Expr} {e : Expr} {fuel fuel' : Nat}
    (hle : fuel ≤ fuel') (h : (termChecker ext pg E eqL arithL U safety).check claim (e, fuel) = true) :
    (termChecker ext pg E eqL arithL U safety).check claim (e, fuel') = true :=
  check_mono hle h

theorem defEqChecker_mono {j : Judgment} {fuel fuel' : Nat} (hle : fuel ≤ fuel')
    (h : (defEqChecker ext pg E eqL arithL U safety).check j fuel = true) :
    (defEqChecker ext pg E eqL arithL U safety).check j fuel' = true :=
  check_mono hle h

end Fuel

/-! ## Declarations -/

/-- **The checker on declarations**: the declaration `d` in `(E, eqs)`, whose equations the
checker reads as `eqL`, with the certificate `fuel`; the parameters of an inductive block have to
be written in its first type. -/
def declChecker (ext : Bool) (pg : ProjGuardPolicy) (policy : AxiomPolicy) (E : Env)
    (eqL : List Equation) (arithL : List NatOp) : Checker Check.Decl Nat where
  check d fuel := Check.checkDecl ext pg policy E eqL arithL fuel d && d.parametersB

/-- **The checker on sequences of declarations**, from the environment of the records `rcis`
(the newest first) and the quotient flag `q`, with the equations `eqL`: each declaration is
checked in the environment its predecessors built. -/
def declsChecker (ext : Bool) (pg : ProjGuardPolicy) (policy : AxiomPolicy)
    (rcis : List ConstInfo) (q : Bool) (eqL : List Equation) : Checker (List Check.Decl) Nat where
  check ds fuel := Check.checkDecls ext pg policy fuel rcis q eqL ds

section Declarations

variable {ext : Bool} {pg : ProjGuardPolicy} {policy : AxiomPolicy} {E : Env}
  {eqs : Equation → Prop} {eqL : List Equation} {arithL : List NatOp}

/-- **An accepted declaration is admitted**: the step `TypedDeclStep` from `(E, eqs)`. -/
theorem declChecker_sound (hL : ∀ df ∈ eqL, eqs df)
    (hA : ∀ U s, ∀ op ∈ arithL, op.Family ext pg E eqs U s) :
    (declChecker ext pg policy E eqL arithL).Sound
      fun d => TypedDeclStep ext pg policy (E, eqs) (d.env E, d.eqs eqs) :=
  fun _ _ accepted =>
    Check.checkDecl_sound hL hA (Bool.and_eq_true_iff.mp accepted).1 (Bool.and_eq_true_iff.mp accepted).2

/-- **An accepted sequence of declarations is admitted in order**: the sequence `TypedEnvExt`. -/
theorem declsChecker_sound {rcis : List ConstInfo} {q : Bool} (hL : ∀ df ∈ eqL, eqs df) :
    (declsChecker ext pg policy rcis q eqL).Sound
      fun ds => TypedEnvExt ext pg policy (Check.envOf rcis q, eqs)
        (Check.Decl.envs ds (Check.envOf rcis q, eqs)) :=
  fun _ _ accepted => Check.checkDecls_sound hL accepted

end Declarations

/-! ## Controls -/

namespace Controls

/-- `fun (p : Prop) (h : p) => h`. -/
def idProp : Expr := .lam (.sort .zero) (.lam (.bvar 0) (.bvar 0))

/-- `(p : Prop) → p → p`. -/
def idPropTy : Expr := .forallE (.sort .zero) (.forallE (.bvar 0) (.bvar 1))

/-- `(p : Prop) → p → (fun (α : Prop) => α) p`: `idPropTy` up to a beta step. -/
def idPropTyRedex : Expr :=
  .forallE (.sort .zero) (.forallE (.bvar 0) (.app (.lam (.sort .zero) (.bvar 0)) (.bvar 1)))

/-- `p : Prop, h₁ : p, h₂ : p`, innermost first. -/
def ctxPHH : List LocalDecl := [.cdecl (.bvar 1), .cdecl (.bvar 0), .cdecl (.sort .zero)]

theorem nil_eqs (eqs : Equation → Prop) : ∀ df ∈ ([] : List Equation), eqs df :=
  fun _ h => nomatch h

theorem nil_ops {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop} {U : Nat}
    {safety : DefinitionSafety} : ∀ op ∈ ([] : List NatOp), op.Family ext pg E eqs U safety :=
  fun _ h => nomatch h

/-! ### Positive -/

theorem idProp_accepted (pg : ProjGuardPolicy) :
    (termChecker false pg Env.empty [] [] 0 .safe).check ([], idPropTyRedex) (idProp, 8) =
      true := by
  cases pg <;> decide +kernel

/-- **A conversion the certificate does not record**: `(p : Prop) → p → (fun α => α) p` is
inhabited in the signature of Lean's rules, by the checker's acceptance of a term whose type
reaches the claim by a beta step. -/
theorem idProp_inhabits (pg : ProjGuardPolicy) (eqs : Equation → Prop) :
    ∃ e, (signature false pg Env.empty eqs 0 .safe).Provable ⟨[], e, e, idPropTyRedex⟩ :=
  termChecker_sound (nil_eqs eqs) nil_ops _ _ (idProp_accepted pg)

theorem irrel_accepted (pg : ProjGuardPolicy) :
    (defEqChecker false pg Env.empty [] [] 0 .safe).check
      ⟨ctxPHH, .bvar 0, .bvar 1, .bvar 2⟩ 8 = true := by
  cases pg <;> decide +kernel

/-- **Proof irrelevance, computed**: `p : Prop, h₁ h₂ : p ⊢ h₂ ≡ h₁ : p` is provable. -/
theorem irrel_provable (pg : ProjGuardPolicy) (eqs : Equation → Prop) :
    (signature false pg Env.empty eqs 0 .safe).Provable ⟨ctxPHH, .bvar 0, .bvar 1, .bvar 2⟩ :=
  defEqChecker_sound (nil_eqs eqs) nil_ops _ _ (irrel_accepted pg)

theorem idThm_accepted (pg : ProjGuardPolicy) :
    (declsChecker false pg {} [] false []).check [.thmDecl `idThm 0 idPropTy idProp] 8 = true := by
  cases pg <;> decide +kernel

/-- **A declaration admitted**: the theorem `idThm : ∀ p : Prop, p → p`, proved by
`fun p h => h`, from the empty environment. -/
theorem idThm_admitted (pg : ProjGuardPolicy) :
    TypedEnvExt false pg {} (Check.envOf [] false, fun _ => False)
      (Check.Decl.envs [.thmDecl `idThm 0 idPropTy idProp]
        (Check.envOf [] false, fun _ => False)) :=
  declsChecker_sound (nil_eqs _) _ _ (idThm_accepted pg)

/-! ### Negative -/

theorem idProp_false_isNo (pg : ProjGuardPolicy) :
    (Check.checkRes false pg Env.empty [] [] 0 .safe 8 [] idProp idProp falseExpr).isNo =
      true := by
  cases pg <;> decide +kernel

/-- **A wrong claim, refused**: `fun p h => h` is not accepted as a proof of
`(p : Prop) → p`, at fuel `8` and so at every larger fuel. -/
theorem idProp_false_refused (pg : ProjGuardPolicy) {fuel : Nat} (hle : 8 ≤ fuel) :
    (termChecker false pg Env.empty [] [] 0 .safe).check ([], falseExpr) (idProp, fuel) =
      false :=
  check_eq_false_of_isNo hle (idProp_false_isNo pg)

theorem sort_isNo (pg : ProjGuardPolicy) :
    (Check.checkRes false pg Env.empty [] [] 0 .safe 8 [] (.sort .zero) (.sort (.succ .zero))
      (.sort (.succ (.succ .zero)))).isNo = true := by
  cases pg <;> decide +kernel

/-- **`Sort 0 ≢ Sort 1`, refused** at fuel `8` and so at every larger fuel. -/
theorem sort_refused (pg : ProjGuardPolicy) {fuel : Nat} (hle : 8 ≤ fuel) :
    (defEqChecker false pg Env.empty [] [] 0 .safe).check
      ⟨[], .sort .zero, .sort (.succ .zero), .sort (.succ (.succ .zero))⟩ fuel = false :=
  check_eq_false_of_isNo hle (sort_isNo pg)

/-- **A judgment the signature does not prove**: in a closed environment, no judgment
`[] ⊢ #i ≡ e : A` is provable, since every provable judgment is closed over its context
(`TypedDefEq.closedN`). -/
theorem bvar_not_provable {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {U : Nat} {safety : DefinitionSafety} (henv : EnvClosed E eqs) (i : Nat) (e A : Expr) :
    ¬ (signature ext pg E eqs U safety).Provable ⟨[], .bvar i, e, A⟩ := fun h =>
  Nat.not_lt_zero i (TypedDefEq.closedN henv (provable_iff.mp h) trivial).1

/-- The checker on definitional equalities refuses `[] ⊢ #i ≡ e : A` at every fuel, in every
closed environment it is sound for. -/
theorem bvar_refused {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {eqL : List Equation} {arithL : List NatOp} {U : Nat} {safety : DefinitionSafety}
    (henv : EnvClosed E eqs) (hL : ∀ df ∈ eqL, eqs df)
    (hA : ∀ op ∈ arithL, op.Family ext pg E eqs U safety) (i : Nat) (e A : Expr) (fuel : Nat) :
    (defEqChecker ext pg E eqL arithL U safety).check ⟨[], .bvar i, e, A⟩ fuel = false :=
  Bool.eq_false_iff.mpr fun h => bvar_not_provable henv i e A (defEqChecker_sound hL hA _ _ h)

/-- The checker on terms refuses the certificate `#i` for every claim `([], A)`, at every fuel,
in every closed environment it is sound for. -/
theorem bvar_term_refused {ext : Bool} {pg : ProjGuardPolicy} {E : Env}
    {eqs : Equation → Prop} {eqL : List Equation} {arithL : List NatOp} {U : Nat}
    {safety : DefinitionSafety} (henv : EnvClosed E eqs) (hL : ∀ df ∈ eqL, eqs df)
    (hA : ∀ op ∈ arithL, op.Family ext pg E eqs U safety) (i : Nat) (A : Expr) (fuel : Nat) :
    (termChecker ext pg E eqL arithL U safety).check ([], A) (.bvar i, fuel) = false :=
  Bool.eq_false_iff.mpr fun h =>
    bvar_not_provable henv i (.bvar i) A (provable_iff.mpr (Check.check_sound hL hA h))

end Controls

end Mettapedia.Logic.TierZero.Certification.Systems.Lean
