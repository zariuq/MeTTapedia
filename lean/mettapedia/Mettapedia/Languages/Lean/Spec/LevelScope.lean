module

public import Mettapedia.Languages.Lean.Spec.Metatheory

/-!
# Judgments at another number of universe parameters

A derivation at `U` universe parameters is one at every larger number. It is also one at a smaller
number, if its judgment mentions no parameter beyond that: the parameters that only the derivation
mentions are put to zero.

So a judgment that was derived for one declaration can be used for another one, whatever the numbers of
their parameters are.
-/

public section

set_option autoImplicit false

open Lean (DefinitionSafety)
open Lean4Lean (VLevel)

namespace Mettapedia.Languages.Lean.Spec

/-- A judgment at more universe parameters. -/
theorem TypedDefEq.moreLevels {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {U U' : Nat} {safety : DefinitionSafety} {Γ : List LocalDecl} {e₁ e₂ A : Expr} (more : U ≤ U')
    (H : TypedDefEq ext pg E eqs U safety Γ e₁ e₂ A) : TypedDefEq ext pg E eqs U' safety Γ e₁ e₂ A := by
  induction H with
  | bvar h => exact .bvar h
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF h1 h2 h3 => exact .sortDF (h1.mono more) (h2.mono more) h3
  | constDF h1 h2 h3 h4 h5 h6 h7 =>
    exact .constDF h1 h2 h3 (fun l hl => (h4 l hl).mono more) (fun l hl => (h5 l hl).mono more) h6 h7
  | appDF _ _ ihf iha => exact .appDF ihf iha
  | lamDF _ _ ihA ihb => exact .lamDF ihA ihb
  | forallEDF _ _ ihA ihB => exact .forallEDF ihA ihB
  | defeqDF _ _ ihAB ihe => exact .defeqDF ihAB ihe
  | beta _ _ ihe iha => exact .beta ihe iha
  | eta _ ihe => exact .eta ihe
  | proofIrrel _ _ _ ihp ih1 ih2 => exact .proofIrrel ihp ih1 ih2
  | delta h1 h2 h3 h4 h5 h6 h7 =>
    exact .delta h1 h2 h3 h4 h5 (fun l hl => (h6 l hl).mono more) h7
  | extra h1 h2 h3 h4 h5 h6 h7 =>
    exact .extra h1 h2 h3 h4 h5 (fun l hl => (h6 l hl).mono more) h7
  | bvarZeta h1 h2 => exact .bvarZeta h1 h2
  | letDF h _ _ _ ihA ihv ihb => exact .letDF h ihA ihv ihb
  | zeta h _ _ ihv ihb => exact .zeta h ihv ihb
  | natLitDF h hn _ ih => exact .natLitDF h hn ih
  | strLitDF h hs _ ih => exact .strLitDF h hs ih
  | projDF hext hl hlc hΓT hΔC hi hparams hindices hls1 hls2 hlsScope hctorScope _ _
      hrTys hstepDoms hstepBodies hr0 hsteps hrnext _ hfinal _ hallowed
      ihsort ihs ihdep ihfield =>
    exact .projDF hext hl hlc hΓT hΔC hi hparams hindices hls1 hls2
      (fun l hm => (hlsScope l hm).mono more) hctorScope ihsort ihs hrTys hstepDoms hstepBodies hr0
      hsteps hrnext ihdep hfinal ihfield hallowed
  | projBeta hext hl hlc hΓT hΔC hls hi hargs hval haTys haDoms haBodies ha0 hasteps hanext
      _ _ _ ihargs ih1 ih2 =>
    exact .projBeta hext hl hlc hΓT hΔC hls hi hargs hval haTys haDoms haBodies ha0 hasteps hanext
      ihargs ih1 ih2
  | structEta hext hl hlc hΓT hΔC hls hparams _ _ ihe ihs =>
    exact .structEta hext hl hlc hΓT hΔC hls hparams ihe ihs

/-- A judgment at fewer universe parameters, if it and its scope mention no other. -/
theorem TypedDefEq.fewerLevels {ext : Bool} {E : Env} {eqs : Equation → Prop} {U U' : Nat}
    {safety : DefinitionSafety} {Γ : List Expr} {e₁ e₂ A : Expr}
    (mentioned : ∀ e ∈ e₁ :: e₂ :: A :: Γ, e.LevelWF U')
    (H : TypedDefEq ext .strictNeverZero E eqs U safety (Γ.map .cdecl) e₁ e₂ A) :
    TypedDefEq ext .strictNeverZero E eqs U' safety (Γ.map .cdecl) e₁ e₂ A := by
  have same {e : Expr} (he : e ∈ e₁ :: e₂ :: A :: Γ) : e.instL (VLevel.params U') = e :=
    (mentioned e he).instL_params
  have entries : (Γ.map LocalDecl.cdecl).map (LocalDecl.instL (VLevel.params U')) =
      Γ.map LocalDecl.cdecl := by
    rw [List.map_map]
    refine List.map_congr_left fun B hB => ?_
    have := same (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hB)))
    simp only [Function.comp_apply, LocalDecl.instL, this]
  have := TypedDefEq.instL_strict (us := VLevel.params U') (fun _ hl => VLevel.params_wf hl) H
  rwa [entries, same (by simp), same (by simp), same (by simp)] at this

end Mettapedia.Languages.Lean.Spec
