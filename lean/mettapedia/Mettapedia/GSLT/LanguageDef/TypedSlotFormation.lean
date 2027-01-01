module

public import Mettapedia.GSLT.LanguageDef.TypedSlotCoverage

/-!
# Discharging slot conditions at binders and collection endpoints

The enclosing context fixes the local types. At a collection endpoint
the tail name is looked up at its own type, even inside a named carrier.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.TypedSlots.Covers

open Mettapedia.OSLF.MeTTaIL Syntax DerivedContexts
open GeneralTypedSites (contextAddress)
open WellSorted

variable {l : LanguageDef.Source} {δ : FreeTypeContext} {need : Test}
  {path : List ℕ} {Γ : List TypeExpr} {s t : TypeExpr} {p : Pattern}
  {x : String} {k : CollType} {n : ℕ}

theorem free (ok : need x path Γ t none) : Covers l δ need path Γ (.fvar x) t := by
  intro q c Δ u y offset a kind eq selected slot
  cases c <;> cases eq
  cases selected
  cases slot
  simpa only [contextAddress, List.append_nil] using ok

theorem bound : Covers l δ need path Γ (.bvar n) t := by
  intro q c Δ u y offset a kind eq selected slot
  cases c <;> cases eq
  cases slot

theorem remainder (lookup : δ x = some (.collection k t))
    (ok : need x (path ++ [0]) Γ (.collection k t) (some k)) :
    Covers l δ need path Γ (.collection k [] (some x)) s := by
  intro q c Δ u y offset a kind eq selected slot
  cases c <;> try contradiction
  · cases eq
    cases selected
    cases slot with
    | tail atTail =>
      have same := Option.some.inj (atTail.symm.trans lookup)
      cases same
      simpa only [contextAddress,List.append_nil,List.length_nil] using ok
  · simp [OneHoleContext.fill] at eq

theorem lambda {binder : Option String}
    (ok : Covers l δ need (path ++ [0]) (s :: Γ) p t) :
    Covers l δ need path Γ (.lambda binder p) (.arrow s t) := by
  intro q c Δ u y offset a kind eq selected slot
  cases c <;> try contradiction
  · cases eq
    cases slot
  · simp only [OneHoleContext.fill, Pattern.lambda.injEq] at eq
    cases selected with
    | lambda child =>
      simpa only [contextAddress, List.append_assoc, List.cons_append, List.nil_append] using
        ok _ eq.2 child slot

theorem multi {names : List String}
    (ok : Covers l δ need (path ++ [0]) (List.replicate n s ++ Γ) p t) :
    Covers l δ need path Γ (.multiLambda n names p) (.arrow (.multiBinder s) t) := by
  intro q c Δ u y offset a kind eq selected slot
  cases c <;> try contradiction
  · cases eq
    cases slot
  · simp only [OneHoleContext.fill, Pattern.multiLambda.injEq] at eq
    obtain ⟨rfl,rfl,eq⟩ := eq
    cases selected with
    | multiLambda child =>
      simpa only [contextAddress, List.append_assoc, List.cons_append, List.nil_append] using
        ok _ eq child slot

end Mettapedia.GSLT.LanguageDef.TypedSlots.Covers
