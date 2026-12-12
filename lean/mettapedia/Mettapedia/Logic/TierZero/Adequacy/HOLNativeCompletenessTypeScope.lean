module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompletenessTypeAction
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTypeTermTotal

/-! # Simultaneous type instantiation preserves physical binding

Variable slots and binder declarations must select the very same transformed
type handle. Each traced bound occurrence carries its actual map entry, even
though the independent de Bruijn syntax erases that annotation. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight HOLNativeTermGraph HOLNativeInference Compiler
open HOLNativeInference.TypeInstantiation

private def declared : TermKey → Option Id
  | .const _ ty | .free _ ty | .bound _ ty | .lam ty _ => some ty
  | .app _ _ => none

private theorem typeLive {g : Graph} (h : Healthy g) (older : TypeOrder g) (node : keyAt? g i = some k)
    (touch : declared k = some d) : d < g.types.size := by
  obtain ⟨r,rr,key⟩ := Option.map_eq_some_iff.mp node
  subst k
  have formed := h.rows i r rr
  have live := type_live formed
  cases formed with
  | free | const | bound => simp [declared] at touch; simpa [← touch] using live
  | app => simp [declared] at touch
  | lam dm body ty br arr =>
    change some dm = some d at touch
    cases Option.some.inj touch
    exact lt_trans (older _ _ _ arr _ List.mem_cons_self) live

abbrev ScopeImage (es : Maplets) (g : Graph) := List.Forall₂ fun i j => TyImage es g i j ∧ j < g.types.size

private theorem readScope {pos : Nat} {ctx newCtx : List Id} (s : ScopeImage es g ctx newCtx) (slot : ctx[pos]? = some ty) :
    ∃ j, newCtx[pos]? = some j ∧ TyImage es g ty j ∧ j < g.types.size := by
  induction pos generalizing ctx newCtx with
  | zero =>
    cases s with
    | nil => simp at slot
    | cons h t => simp at slot; subst ty; exact ⟨_,rfl,h⟩
  | succ pos ih =>
    cases s with
    | nil => simp at slot
    | cons h t => exact ih t (by simpa using slot)

theorem traced_readback {src out : Graph} (h : Healthy out) (ordered : TypeOrder out) (e : Extends src out)
    (p : TypeMaplets v src es entries) (tr : TermTrace src es out i j)
    (ctxs : ScopeImage es out before after) (old : Reads v src before i term) :
    Reads v out after j (mapDB (SourceSubstitution.typeAction entries) term) := by
  induction tr generalizing before after term with
  | free row new ty =>
    cases old with
    | free oldKey t =>
      obtain ⟨sameName,sameTy⟩ := TermKey.free.inj (Option.some.inj (row.symm.trans oldKey))
      cases sameTy
      have live := typeLive h ordered new rfl
      exact .free (by simpa [sameName] using new) (typeImage_exact ordered e p ty live t)
    | _ => simp_all
  | const row new ty =>
    cases old with
    | const f oldKey t =>
      obtain ⟨sameC,sameTy⟩ := TermKey.const.inj (Option.some.inj (row.symm.trans oldKey))
      cases sameTy
      have live := typeLive h ordered new rfl
      exact .const f (by simpa [sameC] using new) (typeImage_exact ordered e p ty live t)
    | _ => simp_all
  | bound row new ty =>
    cases old with
    | bound slot key =>
      obtain ⟨rfl,rfl⟩ := TermKey.bound.inj (Option.some.inj (row.symm.trans key))
      obtain ⟨id,s,t,live⟩ := readScope ctxs slot
      have same := typeImage_unique h ordered t ty live (typeLive h ordered new rfl)
      exact .bound (same ▸ s) new
    | _ => simp_all
  | app row new _ _ il ir =>
    cases old with
    | app key f x =>
      obtain ⟨rfl,rfl⟩ := TermKey.app.inj (Option.some.inj (row.symm.trans key))
      exact .app new (il ctxs f) (ir ctxs x)
    | _ => simp_all
  | lam row new ty _ ib =>
    cases old with
    | abs key t b =>
      obtain ⟨rfl,rfl⟩ := TermKey.lam.inj (Option.some.inj (row.symm.trans key))
      have live := typeLive h ordered new rfl
      exact .abs new (typeImage_exact ordered e p ty live t) (ib (.cons ⟨ty,live⟩ ctxs) b)
    | _ => simp_all

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness
