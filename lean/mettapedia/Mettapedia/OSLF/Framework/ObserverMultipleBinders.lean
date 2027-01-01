module

public import Mettapedia.OSLF.Framework.ObserverScopedOpening
public import Mettapedia.OSLF.Framework.ObserverBagSteps

/-!
# Instruments for homogeneous multiple binders

The number of bound variables belongs to each occurrence. A finite extension
selects a list of supported widths, independently of display names. At width
n the application request supplies n actual terms. Their order follows the
outside-to-inside order of the declaration, so the final argument eliminates
index zero first. Open arguments are shifted over the remaining binders.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Framework.ObserverExtension.Scoped

open Mettapedia.OSLF.MeTTaIL
open Syntax Match MatchSpec Engine ContextualStep ReflectiveCanonical ReflectiveSubstitution
open ObserverReconstruction

open Substitution

namespace Many

variable {base : BasePremiseEvaluator} {lang : LanguageDef.Source} {cut : CollType}
  {opened bags : List String} {arities : List ℕ}

/-- Multiple binders have their own spelling list, even when it is empty.
The site determines the projection and the sort of the packed value. -/
structure Field where
  site : Site
  names : List String
  deriving DecidableEq

def fieldAt (r : GrammarRule) (i : Fin r.params.length) : Option Field :=
  match r.params.get i with
  | .multiAbstractionNamed names body (.arrow (.multiBinder (.base source)) (.base target)) =>
      some ⟨⟨r.label,r.params.length,i.val,none,body,source,target⟩,names⟩
  | .multiAbstractionNamed names body (.base sort) =>
      some ⟨⟨r.label,r.params.length,i.val,none,body,sort,sort⟩,names⟩
  | _ => none

def fields (lang : LanguageDef.Source) (opened : List String) : List Field :=
  (openedRules lang opened).flatMap fun r =>
    (List.finRange r.params.length).filterMap (fieldAt r)

theorem field_bound {f : Field} (h : f ∈ fields lang opened) :
    f.site.index < f.site.arity := by
  obtain ⟨r,_,occurs⟩ := List.mem_flatMap.mp h
  obtain ⟨i,_,e⟩ := List.mem_filterMap.mp occurs
  unfold fieldAt at e
  split at e <;> cases e <;> exact i.isLt

def bodyKey := "obsArg" ++ toString (0 : ℕ)

def ports (n : ℕ) := (argVars (n + 1)).tail

theorem keys (n : ℕ) : bodyKey :: ports n = argVars (n+1) := by
  simp [bodyKey,ports,argVars,List.range_succ_eq_map]

theorem ports_length (n : ℕ) : (ports n).length = n := by
  have e := congrArg List.length (keys n)
  simpa only [List.length_cons,argVars_length,Nat.succ.injEq] using e

theorem bodyKey_fresh (n : ℕ) : bodyKey ∉ ports n :=
  (List.nodup_cons.mp (show (bodyKey :: ports n).Nodup from
    (keys n).symm ▸ argVars_nodup (n+1))).1

def packer (f : Field) : GrammarRule where
  label := f.site.pack
  category := f.site.sort
  params := [.multiAbstractionNamed f.names f.site.body
    (.arrow (.multiBinder (.base f.site.domain)) (.base f.site.codomain))]
  syntaxPattern := [.terminal f.site.pack]

def label (f : Field) (n : ℕ) := f.site.use ++ "[" ++ toString n ++ "]"

def applicator (f : Field) (n : ℕ) : GrammarRule where
  label := label f n
  category := f.site.codomain
  params := .simple "abstraction" (.base f.site.sort) ::
    (ports n).map (fun key => .simple key (.base f.site.domain))
  syntaxPattern := [.terminal (label f n)]

def syntaxBody : List String → Pattern
  | [] => .fvar bodyKey
  | name :: rest => .subst (syntaxBody rest) (.fvar name)

def instantiate (body : Pattern) : ℕ → List Pattern → Pattern
  | _, [] => body
  | d, v :: vs => instantiateBVar (liftBVars 0 d v) (instantiate body (d+1) vs)

def invoke (f : Field) (n : ℕ) (stored : Pattern) (values : List Pattern) : Pattern :=
  .apply (label f n) (stored :: values)

def application (f : Field) (n : ℕ) : RewriteRule where
  name := "instantiate-many-" ++ f.site.tag ++ "-" ++ toString n
  typeContext := (bodyKey, .base f.site.codomain) ::
    (ports n).map (fun key => (key,.base f.site.domain))
  premises := []
  left := invoke f n (f.site.store (.multiLambda n f.names (.fvar bodyKey)))
    ((ports n).map Pattern.fvar)
  right := syntaxBody (ports n)

def extension (lang : LanguageDef.Source) (cut : CollType) (opened bags : List String)
    (arities : List ℕ) : LanguageDef.Source :=
  let prior := extend lang cut opened bags
  let selected := fields lang opened
  { prior with
    name := prior.name ++ "+Many"
    types := prior.types ++ selected.map (fun field => TypeDecl.plain field.site.sort)
    terms := prior.terms ++ selected.flatMap (fun f =>
      f.site.projector :: packer f :: arities.eraseDups.map (applicator f))
    rewrites := prior.rewrites ++ selected.flatMap (fun f =>
      f.site.projection :: arities.eraseDups.map (application f)) }

theorem rule_mem {f : Field} (h : f ∈ fields lang opened) {n : ℕ} (width : n ∈ arities) :
    application f n ∈ (extension lang cut opened bags arities).rewrites :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨f,h,List.mem_cons_of_mem _
    (List.mem_map.mpr ⟨n,List.mem_eraseDups.mpr width,rfl⟩)⟩)

/-- Exact behavior of a repeated fresh experiment, even on open bodies. -/
theorem append_fresh (body : Pattern) (d : ℕ) (args : List Pattern) (name : String) :
    instantiate body d (args ++ [.fvar name]) =
      instantiate (instantiateBVar (.fvar name) body) d args := by
  induction args generalizing d with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,instantiate,ih]

def probes : ℕ → Pattern → Pattern → List Pattern
  | 0, _, _ => []
  | n+1, p, q =>
    let x := Pattern.fvar (probe p q)
    probes n (instantiateBVar x p) (instantiateBVar x q) ++ [x]

theorem probes_length (n : ℕ) (p q : Pattern) : (probes n p q).length = n := by
  induction n generalizing p q with
  | zero => rfl
  | succ n ih => simp [probes,ih]

theorem fresh_iff (n : ℕ) (p q : Pattern) :
    instantiate p 0 (probes n p q) = instantiate q 0 (probes n p q) ↔ p = q := by
  induction n generalizing p q with
  | zero => rfl
  | succ n ih =>
    rw [probes]
    simp only [append_fresh,ih,fresh_test_iff]

end Many

end Mettapedia.OSLF.Framework.ObserverExtension.Scoped

