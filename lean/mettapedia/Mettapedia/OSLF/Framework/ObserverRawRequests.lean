module

public import Mettapedia.OSLF.Framework.ObserverRawInstruments

/-!
# Asking for a head after converting the whole request

A hash-bag cut may have presented the request on the *other* side of
the subject. A successful answer still carries the original head and
every argument up to structural conversion. The proof uses the actual
bag matcher in the transposed case.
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

variable {c : String} {n : ℕ}

theorem two_members {a b : Pattern} (perm : [p,q].Perm [a,b]) :
    (p = a ∧ q = b) ∨ (p = b ∧ q = a) := by
  have ha := perm.symm.mem_iff.mp (List.mem_cons_self ..)
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at ha
  rcases ha with rfl | rfl
  · have one := perm.cons_inv
    exact .inl ⟨rfl,by simpa using one⟩
  · have one := ((List.Perm.swap _ _ []).trans perm).cons_inv
    exact .inr ⟨by simpa using one,rfl⟩

theorem pair_inv (e : bag [p,q] ≃ₛ bag xs) :
    ∃ a b, xs = [a,b] ∧
      ((p ≃ₛ a ∧ q ≃ₛ b) ∨ (p ≃ₛ b ∧ q ≃ₛ a)) := by
  have perm := structural_bag.mp e
  have len : xs.length = 2 := by simpa using perm.length_eq.symm
  match xs,len with
  | [a,b],_ => exact ⟨a,b,rfl,two_members perm⟩

theorem no_args {p : Pattern} (h : .apply c [] ≃ₛ p) : p = .apply c [] := by
  obtain ⟨_,rfl,rel⟩ := app_inv h
  cases rel
  rfl

theorem swap_match {xs : List Pattern} {first : Pattern} {tail : Option String} {b : Bindings}
    (h : MatchBagRel (first :: xs) tail .hashBag [p,q] b) :
    MatchBagRel (first :: xs) tail .hashBag [q,p] b := by
  cases h with
  | cons i hi picked rest merged =>
    match i,hi with
    | 0,_ => exact .cons 1 (by simp) picked rest merged
    | 1,_ => exact .cons 0 (by simp) picked rest merged

theorem transposed (clear : Opening lang .hashBag c n)
    (step : Step base lang (bag [p,.apply (askLabel c) []]) (.apply (argsLabel c) ys)) :
    Returns base lang .hashBag c p ys := by
  obtain ⟨r, hr, b, hm, k, bs, premises, done⟩ := match_of_step step
  rw [matchPatternForRule_eq_syntactic] at hm
  have mem : r ∈ lang.rewrites.filter (canIssue c) := by
    have result := done
    rw [applyBindingsForRule,applyBindingsForRuleUsing_empty] at result
    exact List.mem_filter.mpr ⟨hr,Bool.and_eq_true_iff.mpr ⟨cutHead_of_match hm,
      canReturn_of_firing (lhs := r.left) (rhs := r.right) result⟩⟩
  rw [clear,List.mem_singleton] at mem
  subst r
  have same := premisesAt_nil_eq (show PremisesAt base lang k b [] bs from premises)
  subst bs
  have swapped : b ∈ matchPatternForRule lang (openingRule .hashBag c n)
      (bag [.apply (askLabel c) [],p]) := by
    rw [matchPatternForRule_eq_syntactic]
    exact matchPattern_iff_matchRel.mpr (.collection (by decide)
      (swap_match (matchRel_collection_noRest_to_bag (matchPattern_iff_matchRel.mp hm))))
  unfold Returns
  rw [← done]
  exact step_of_premiseFree_match hr rfl swapped

theorem Move.opening (clear : Opening lang .hashBag c n)
    (move : Move base lang ((Instrument.ask c).place .hashBag p) (.apply (argsLabel c) ys)) :
    p ≃ₛ .apply c ys ∧ ys.length = n := by
  obtain ⟨lhs,rhs,e,step,d⟩ := move
  obtain ⟨items,rfl,_⟩ := bag_inv e
  obtain ⟨args,rfl,rel⟩ := app_inv (structural.symm d)
  obtain ⟨a,b,rfl,pair⟩ := pair_inv e
  have read : ∃ t, p ≃ₛ t ∧ Returns base lang .hashBag c t args := by
    rcases pair with ⟨ask,subject⟩ | ⟨ask,subject⟩
    · rw [no_args ask] at step
      exact ⟨b,subject,step⟩
    · rw [no_args ask] at step
      exact ⟨a,subject,transposed clear step⟩
  obtain ⟨t,h,answer⟩ := read
  obtain ⟨rfl,size⟩ := (opening_iff clear _ _).mp answer
  exact ⟨structural.trans h (structural.symm (structural_laws.constructor_congr c rel)),
    rel.length_eq.trans size⟩

theorem IsInstrumentBisimulation.head {R : Pattern → Pattern → Prop}
    (b : IsInstrumentBisimulation base lang R) (clear : Opening lang .hashBag c xs.length)
    (h : R (.apply c xs) q) :
    ∃ ys, q ≃ₛ .apply c ys ∧ ys.length = xs.length ∧
      R (.apply (argsLabel c) xs) (.apply (argsLabel c) ys) := by
  have direct := (opening_iff (base := base) clear (.apply c xs) xs).mpr ⟨rfl,rfl⟩
  obtain ⟨z,move,related⟩ := b.original h .hashBag (.ask c) (.direct direct)
  obtain ⟨ys,rfl⟩ := isBundle_shape (b.barbs related (.bundle c) (isBundle_apply _ xs))
  exact ⟨ys,(move.opening clear).1,(move.opening clear).2,related⟩

end Raw

end Mixed

end Mettapedia.OSLF.Framework.ObserverExtension.Scoped

