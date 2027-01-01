module

public import Mettapedia.Languages.Lean.Spec.Invariants

/-!
# Structural value introduction after extending a library

A larger library keeps each constant read, together with the original
permission. Transport all type changes and field derivations but keep
the introduction of the actual value at every node.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

open _root_.Lean (DefinitionSafety)

theorem IntroducedAt.envMono {ext : Bool} {pg : ProjGuardPolicy} {E E' : Env}
    {eqs eqs' : Equation → Prop} {U : Nat} {s : DefinitionSafety}
    (keep : ∀ {c ci}, E.lookup c = some ci → E'.lookup c = some ci)
    (laws : ∀ df, eqs df → eqs' df)
    {Γ : List LocalDecl} {x A : Expr}
    (h : IntroducedAt ext pg E eqs U s Γ x A) :
    IntroducedAt ext pg E' eqs' U s Γ x A := by
  induction h with
  | var found => exact .var found
  | sort wf => exact .sort wf
  | const hit ok scope levels count => exact .const (keep hit) ok scope levels count
  | app _ _ f a => exact .app f a
  | lam _ _ dom body => exact .lam dom body
  | pi _ _ dom body => exact .pi dom body
  | letE on _ _ _ dom value body => exact .letE on dom value body
  | cast _ equality a => exact .cast a (TypedDefEq.envMono keep laws equality)
  | nat on hit value => exact .nat on (keep hit) (TypedDefEq.envMono keep laws value)
  | string on found value =>
    obtain ⟨ci,read,ok⟩ := found
    exact .string on ⟨ci,keep read,ok⟩ (TypedDefEq.envMono keep laws value)
  | projection grant hl hlc hΓT eq hΔC hi hparams hindices hls1 hls2 hlsScope hctorScope
      sort _ hrTys hstepDoms hstepBodies hr0 hsteps hrnext deps hfinal field hallowed obj =>
    exact .projection grant (keep hl) (keep hlc) hΓT
      (fun h => TypedDefEq.envMono keep laws (eq h))
      hΔC hi hparams hindices hls1 hls2 hlsScope hctorScope
      (TypedDefEq.envMono keep laws sort) obj hrTys hstepDoms hstepBodies hr0 hsteps hrnext
      (fun k a b c => TypedDefEq.envMono keep laws (deps k a b c)) hfinal
      (TypedDefEq.envMono keep laws field) hallowed

end Mettapedia.Languages.Lean.Spec
