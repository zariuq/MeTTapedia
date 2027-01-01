module

public import Mettapedia.OSLF.Framework.ObserverMultipleApplications
public import Mettapedia.OSLF.Framework.ObserverScopedTyping

/-!
# Multiple-binder responses retain their sorts and distinguish open bodies

At any admitted width the joint application protocol reads every level.
The lift in the instantiator gives subject reduction even with ambient
variables in every supplied argument. Dynamic widths that have not been
adjoined are outside the protocol.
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

open Mettapedia.GSLT.LanguageDef.WellSorted

theorem typed (d : ℕ) {body : Pattern} {xs : List Pattern} {free : FreeTypeContext}
    {Γ : List TypeExpr} {domain codomain : TypeExpr}
    (values : ElementsHaveType lang free Γ xs domain)
    (binder : HasType lang free (List.replicate (d + xs.length) domain ++ Γ) body codomain) :
    HasType lang free (List.replicate d domain ++ Γ) (instantiate body d xs) codomain := by
  induction xs generalizing d with
  | nil => exact binder
  | cons x xs ih =>
    cases values with
    | cons val tail =>
      have next : HasType lang free (domain :: (List.replicate d domain ++ Γ))
          (instantiate body (d+1) xs) codomain := by
        have typedTail := ih (d+1) tail (by
          rw [show d+1+xs.length = d+(x::xs).length by simp; omega]
          exact binder)
        rwa [List.replicate_succ,List.cons_append] at typedTail
      have value : HasType lang free (List.replicate d domain ++ Γ)
          (liftBVars 0 d x) domain := by
        simpa only [List.nil_append,List.length_nil,List.length_replicate] using
          HasType.liftBVars_insert (inner := []) (inserted := List.replicate d domain)
            (outer := Γ) val
      exact next.instantiateBVar value

structure Available (lang : LanguageDef.Source) (cut : CollType) (f : Field) (n : ℕ) : Prop where
  opening : Opening lang cut f.site.constructor f.site.arity
  take : Isolated lang f.site.take f.site.projection
  use : Isolated lang (label f n) (application f n)
  bound : f.site.index < f.site.arity

def Applied (base : BasePremiseEvaluator) (lang : LanguageDef.Source) (cut : CollType)
    (f : Field) (n : ℕ) (subject : Pattern) (values : List Pattern) (result : Pattern) :=
  ∃ args, Returns base lang cut f.site.constructor subject args ∧
    ∃ stored, Step base lang (f.site.project args) stored ∧
      Step base lang (invoke f n stored values) result

variable {f : Field} {n : ℕ} {args : List Pattern} {names : List String} {body : Pattern}

theorem applied_iff (ok : Available lang cut f n)
    (len : args.length = f.site.arity)
    (slot : args[f.site.index]? = some (.multiLambda n names body))
    {xs : List Pattern} (len' : xs.length = n) (out : Pattern) :
    Applied base lang cut f n (.apply f.site.constructor args) xs out ↔
      out = instantiate body 0 xs := by
  have readAt : args[f.site.index]'(len.symm ▸ ok.bound) = .multiLambda n names body :=
    Option.some.inj ((List.getElem?_eq_getElem _).symm.trans slot)
  constructor
  · rintro ⟨parts,opening,stored,get,use⟩
    obtain ⟨e,_⟩ := (opening_iff ok.opening _ _).mp opening
    cases e
    rw [Site.projection_iff ok.take ok.bound len,readAt] at get
    subst stored
    exact (application_iff ok.use names body _ len' _).mp use
  · intro e
    refine ⟨args,(opening_iff ok.opening _ _).mpr ⟨rfl,len⟩,
      f.site.store (.multiLambda n names body),?_,
      (application_iff ok.use names body _ len' _).mpr e⟩
    rw [Site.projection_iff ok.take ok.bound len,readAt]

theorem answer_typed {xs : List Pattern} {free : FreeTypeContext}
    {Γ : List TypeExpr} {out : Pattern} (ok : Available lang cut f n)
    (len : args.length = f.site.arity)
    (slot : args[f.site.index]? = some (.multiLambda n names body))
    (len' : xs.length = n)
    (values : ElementsHaveType lang free Γ xs (.base f.site.domain))
    (binder : HasType lang free (List.replicate n (.base f.site.domain) ++ Γ)
      body (.base f.site.codomain))
    (step : Applied base lang cut f n (.apply f.site.constructor args) xs out) :
    HasType lang free Γ out (.base f.site.codomain) := by
  rw [applied_iff ok len slot len'] at step
  subst out
  exact typed 0 values (by rw [Nat.zero_add,len']; exact binder)

theorem reconstruct (ok : Available lang cut f n)
    {other : List Pattern} {otherNames : List String} {q : Pattern}
    (length : args.length = f.site.arity) (length' : other.length = f.site.arity)
    (arg : args[f.site.index]? = some (.multiLambda n names body))
    (arg' : other[f.site.index]? = some (.multiLambda n otherNames q)) :
    (∃ result,
      Applied base lang cut f n (.apply f.site.constructor args) (probes n body q) result ∧
      Applied base lang cut f n (.apply f.site.constructor other) (probes n body q) result) ↔
        body = q := by
  simp only [applied_iff ok length arg (probes_length n body q),
    applied_iff ok length' arg' (probes_length n body q), exists_eq_left, fresh_iff]

end Many

end Mettapedia.OSLF.Framework.ObserverExtension.Scoped

