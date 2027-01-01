module

public import Mettapedia.OSLF.Framework.ObserverRawProjections

/-!
# Detecting and opening actual binders through context moves

The comparison starts with no shape assumption on the matching term. A
successful use of the packed term forces a binder of the right kind and
width. One can then choose a challenge fresh for both bodies. The terms
related by the next bisimulation clause are the *actual application
results*, before any re-closing.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Framework.ObserverExtension.Scoped

open Mettapedia.OSLF.MeTTaIL
open Syntax Match MatchSpec Engine ContextualStep ReflectiveCanonical ReflectiveSubstitution
open ObserverReconstruction

open Substitution

namespace Mixed

variable {base : BasePremiseEvaluator} {lang : LanguageDef.Source} {cut : CollType}
  {p q : Pattern} {xs ys : List Pattern}

namespace Raw

open CanonicalBags DerivedContexts

local infix:50 " ≃ₛ " => structural.r

variable {s : Site} {f : Many.Field} {n : ℕ} {out : Pattern}

theorem first_match {c : String} {b : Bindings}
    (m : MatchRel (.apply c (p :: xs)) (.apply c (q :: ys)) b) :
    ∃ b', MatchRel p q b' := by
  cases matchRel_apply_args m with
  | cons h => exact ⟨_,h⟩

theorem unary_source (clear : Isolated lang s.use s.application)
    {v : Pattern} (step : Step base lang (s.invoke (s.store p) v) out) :
    ∃ a t, p = .lambda a t := by
  obtain ⟨b,h,_⟩ := (isolated_iff clear rfl _ _).mp step
  obtain ⟨_,first⟩ := first_match (matchPattern_iff_matchRel.mp h)
  obtain ⟨_,actual⟩ := first_match first
  cases actual
  exact ⟨_,_,rfl⟩

theorem many_source (clear : Isolated lang (Many.label f n) (Many.application f n))
    (step : Step base lang (Many.invoke f n (f.site.store p) xs) out) :
    ∃ as t, p = .multiLambda n as t := by
  obtain ⟨b,h,_⟩ := (isolated_iff clear rfl _ _).mp step
  obtain ⟨_,first⟩ := first_match (matchPattern_iff_matchRel.mp h)
  obtain ⟨_,actual⟩ := first_match first
  cases actual
  exact ⟨_,_,rfl⟩

theorem Move.unary (clear : Isolated lang s.use s.application) {v : Pattern}
    (move : Move base lang (s.invoke (s.store p) v) out) :
    ∃ a t, p = .lambda a t ∧ instantiateBVar v t ≃ₛ out := by
  obtain ⟨lhs,rhs,e,step,d⟩ := move
  obtain ⟨stored,w,rfl,h,arg⟩ := two_inv e
  obtain ⟨u,rfl,term⟩ := one_inv h
  obtain ⟨a,t,rfl⟩ := unary_source clear step
  obtain ⟨b,z,rfl,body⟩ := unary_inv (structural.symm term)
  rw [(Site.application_iff clear a t w _).mp step] at d
  exact ⟨_,_,rfl,structural.trans (structural_instantiate arg (structural.symm body)) d⟩

theorem Move.many (clear : Isolated lang (Many.label f n) (Many.application f n))
    (len : xs.length = n)
    (move : Move base lang (Many.invoke f n (f.site.store p) xs) out) :
    ∃ as t, p = .multiLambda n as t ∧ Many.instantiate t 0 xs ≃ₛ out := by
  obtain ⟨lhs,rhs,e,step,d⟩ := move
  obtain ⟨stored,ys,rfl,h,args⟩ := cons_inv e
  obtain ⟨u,rfl,term⟩ := one_inv h
  obtain ⟨as,t,rfl⟩ := many_source clear step
  obtain ⟨bs,z,rfl,body⟩ := many_inv (structural.symm term)
  rw [(Many.application_iff clear as t ys (args.length_eq.symm.trans len) _).mp step] at d
  exact ⟨_,_,rfl,structural.trans (structural_instantiateMany args (structural.symm body) 0) d⟩

namespace IsInstrumentBisimulation

variable {R : Pattern → Pattern → Prop} {a : Option String} {as : List String}

theorem invoke (b : IsInstrumentBisimulation base lang R) (clear : Isolated lang s.use s.application)
    (h : R (.lambda a p) q) (v : Pattern) :
    ∃ display t z, q = .lambda display t ∧ R (instantiateBVar v p) z ∧
      instantiateBVar v t ≃ₛ z := by
  have step := (Site.application_iff (base := base) clear a p v _).mpr rfl
  let ctx : OneHoleContext := .apply s.use [] (.apply s.pack [] .hole []) [v]
  obtain ⟨z,move,related⟩ := b.forward h ctx _ (Move.direct step)
  obtain ⟨display,t,rfl,ans⟩ := Move.unary clear move
  exact ⟨_,_,z,rfl,related,ans⟩

theorem invokeMany (b : IsInstrumentBisimulation base lang R)
    (clear : Isolated lang (Many.label f n) (Many.application f n))
    (h : R (.multiLambda n as p) q) (xs : List Pattern) (len : xs.length = n) :
    ∃ display t z, q = .multiLambda n display t ∧ R (Many.instantiate p 0 xs) z ∧
      Many.instantiate t 0 xs ≃ₛ z := by
  have step := (Many.application_iff (base := base) clear as p xs len _).mpr rfl
  let ctx : OneHoleContext := .apply (Many.label f n) [] (.apply f.site.pack [] .hole []) xs
  obtain ⟨z,move,related⟩ := b.forward h ctx _ (Move.direct step)
  obtain ⟨display,t,rfl,ans⟩ := Move.many clear len move
  exact ⟨_,_,z,rfl,related,ans⟩

theorem unary (b : IsInstrumentBisimulation base lang R) (clear : Isolated lang s.use s.application)
    (more : ∀ t z, R (instantiateBVar (.fvar (probe p t)) p) z →
      instantiateBVar (.fvar (probe p t)) p ≃ₛ z)
    (h : R (.lambda a p) q) : .lambda a p ≃ₛ q := by
  obtain ⟨display,t,_,rfl,_⟩ := b.invoke clear h (.fvar "")
  obtain ⟨_,_,z,eq,related,ans⟩ := b.invoke clear h (.fvar (probe p t))
  cases eq
  exact structural_laws.abstraction_congr _ _ ((probe_iff p t).mp
    (structural.trans (more t z related) (structural.symm ans)))

theorem many (b : IsInstrumentBisimulation base lang R)
    (clear : Isolated lang (Many.label f n) (Many.application f n))
    (more : ∀ t z, R (Many.instantiate p 0 (Many.probes n p t)) z →
      Many.instantiate p 0 (Many.probes n p t) ≃ₛ z)
    (h : R (.multiLambda n as p) q) : .multiLambda n as p ≃ₛ q := by
  obtain ⟨display,t,_,rfl,_⟩ := b.invokeMany clear h (List.replicate n (.fvar "")) (by simp)
  obtain ⟨_,_,z,eq,related,ans⟩ := b.invokeMany clear h (Many.probes n p t)
    (Many.probes_length _ _ _)
  cases eq
  exact structural_laws.multiple_congr _ _ _ ((probes_iff n p t).mp
    (structural.trans (more t z related) (structural.symm ans)))

end IsInstrumentBisimulation

end Raw

end Mixed

end Mettapedia.OSLF.Framework.ObserverExtension.Scoped

