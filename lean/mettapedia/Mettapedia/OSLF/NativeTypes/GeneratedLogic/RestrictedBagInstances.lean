module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.RestrictedBagTyping

/-!
# Checks of captures and instances of local reaction rules

The capture result comes from a selected occurrence. Thus an input
check transfers to the binding at its capture depth. Reading back a
product uses the weakening at that variable's occurrence depth.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.RestrictedBags

open Mettapedia.OSLF.MeTTaIL
open Syntax
open Engine (RelationEnv)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks
open Mettapedia.GSLT.LanguageDef.WellSorted

open Match MatchSpec ReferenceStep

/-- Only names can be tested for equality. The outer rest is neither
a data variable nor an equality test. -/
def Offered (language : LanguageDef.Source) (b : Block) (r : RewriteRule) (c : Check)
    (entry : String × Pattern) : Prop :=
  (∀ sort k, declares r entry.1 = some (.base sort) → captures r entry.1 = some k →
    c.holds language b k (.base sort) entry.2) ∧
  (relevant r entry.1 → ∃ k, c.holds language b k (.base b.name) entry.2)

def Offers (language : LanguageDef.Source) (b : Block) (r : RewriteRule) (c : Check)
    (bs : Bindings) : Prop :=
  ∀ entry ∈ bs, Offered language b r c entry

variable {language : LanguageDef.Source} {b : Block} {r : RewriteRule} {c : Check}
    {bs first second : Bindings} {n : ℕ} {p : Pattern}
    {ps ts : List Pattern} {rest : String}

theorem Offers.merge (left : Offers language b r c first) (right : Offers language b r c second)
    (combined : mergeBindings first second = some bs) : Offers language b r c bs := by
  induction second generalizing first with
  | nil => cases Option.some.inj combined; exact left
  | cons pair tail ih =>
    obtain ⟨key,value⟩ := pair
    have later : Offers language b r c tail := fun _ h => right _ (List.mem_cons_of_mem _ h)
    simp only [mergeBindings,List.foldlM_cons] at combined
    cases found : first.find? (fun p => p.1 == key) with
    | none =>
      simp only [found] at combined
      refine ih (first := (key,value)::first) ?_ later combined
      intro entry present
      rcases List.mem_cons.mp present with rfl | mem
      · exact right _ List.mem_cons_self
      · exact left _ mem
    | some orig =>
      obtain ⟨k,v⟩ := orig
      by_cases eq : v = value
      · simp only [found,eq,beq_self_eq_true,↓reduceIte] at combined
        exact ih left later combined
      · simp [found,eq] at combined


mutual
  theorem Shape.offers [BlockLanguage language b] {n : ℕ} {p t : Pattern} {ty : TypeExpr} {bs : Bindings}
      (schema : Shape language b r true n ty p)
      (hit : MatchRel p t bs) (ok : c.holds language b n ty t) :
      Offers language b r c bs := by
    cases schema with
    | slot site =>
      cases hit
      intro entry mem
      obtain rfl := List.mem_singleton.mp mem
      obtain ⟨k,where_,_,eq⟩ := site.place
      obtain rfl := eq rfl
      constructor
      · intro sort k decl cap
        cases Option.some.inj (site.sort.symm.trans decl)
        cases Option.some.inj (where_.symm.trans cap)
        exact ok
      · intro tested
        obtain rfl := TypeExpr.base.inj (site.linear tested)
        exact ⟨_,ok⟩
    | bound => cases hit; exact fun _ h => by cases h
    | node mem simple args =>
      cases hit with
      | apply values => exact args.offers values ((Check.node mem simple).mp ok)
    | bind body =>
      cases hit with
      | lambda inner => exact body.offers inner (Check.bind.mp ok)
    | parallel no => contradiction
  termination_by sizeOf p

  theorem Fields.offers [BlockLanguage language b] {n : ℕ} {params : List TermParam} {ps ts : List Pattern} {bs : Bindings}
      (schema : Fields language b r true n params ps)
      (hit : MatchArgsRel ps ts bs) (ok : c.args language b n params ts) :
      Offers language b r c bs := by
    cases schema with
    | nil => cases hit; exact fun _ h => by cases h
    | cons _ expected field more =>
      cases hit with
      | cons head tail merge =>
        obtain ⟨a,z⟩ := Check.uncons expected ok
        exact (field.offers head a).merge (more.offers tail z) merge
  termination_by sizeOf ps
end

theorem Terms.offers [BlockLanguage language b] (schema : Terms language b r true 0 ps)
    (tail : declares r rest = some (.collection .hashBag (.base b.proc)))
    (separate : relevant r rest = false)
    (hit : MatchBagRel ps (some rest) .hashBag ts bs)
    (ok : ∀ t ∈ ts, c.holds language b 0 (.base b.proc) t) :
    Offers language b r c bs := by
  induction ps generalizing ts bs with
  | nil =>
    cases hit
    intro pair mem
    obtain rfl := List.mem_singleton.mp mem
    refine ⟨fun sort k decl _ => ?_,fun h => ?_⟩
    · cases Option.some.inj (tail.symm.trans decl)
    · exact absurd h (by simp [separate])
  | cons p ps ih =>
    cases schema with
    | cons first more =>
      cases hit with
      | cons i hi head inner merge =>
        exact (first.offers head (ok _ (List.getElem_mem hi))).merge
          (ih more inner (fun p mem => ok p (List.mem_of_mem_eraseIdx mem))) merge

theorem Offered.supply {sort key} (site : Site b r false n (.base sort) key)
    (keys : MatchOrder.keys bs = MatchOrder.pattern r.left)
    (offered : Offers language b r c bs) :
    c.holds language b n (.base sort) (applyBindingsScoped (captureSites r) bs n (.fvar key)) := by
  obtain ⟨k,cap,le,_⟩ := site.place
  rw [applyBindingsScoped]
  cases found : bs.find? (·.1 == key) with
  | none => exact absurd (keys.symm ▸ site.present) ((MatchOrder.absent _ _).mp found)
  | some pair =>
    obtain ⟨x,v⟩ := pair
    have same := List.find?_some found
    have eq : x = key := beq_iff_eq.mp same
    subst x
    have ok := (offered _ (List.mem_of_find?_eq_some found)).1 sort k site.sort cap
    change captureDepth key 0 (captureSites r) = some k at cap
    simp only [cap]
    exact Check.weaken le ok

theorem Shape.representation {ty : TypeExpr} (schema : Shape language b r false n ty p) (bs : Bindings)
    {param : TermParam} (rep : MatchesParameterRepresentation param p) :
    MatchesParameterRepresentation param (applyBindingsScoped (captureSites r) bs n p) := by
  cases schema <;> cases param <;> simp_all only [applyBindingsScoped,MatchesParameterRepresentation]

mutual
  theorem Shape.result [BlockLanguage language b] {n : ℕ} {p : Pattern} {ty : TypeExpr}
      (schema : Shape language b r false n ty p)
      (keys : MatchOrder.keys bs = MatchOrder.pattern r.left)
      (offered : Offers language b r c bs) :
      c.holds language b n ty (applyBindingsScoped (captureSites r) bs n p) := by
    cases schema with
    | slot site => exact Offered.supply site keys offered
    | bound small => exact Check.localName small
    | node mem simple args =>
      rw [applyBindingsScoped,applyBindingsScopedList_eq_map]
      exact (Check.node mem simple).mpr (args.result keys offered)
    | bind body =>
      rw [applyBindingsScoped]
      exact Check.bind.mpr (body.result keys offered)
    | parallel _ rows =>
      simp only [applyBindingsScoped,restSplice,List.append_nil,applyBindingsScopedList_eq_map]
      exact Check.bag.mpr (rows.result keys offered)
  termination_by sizeOf p

  theorem Fields.result [BlockLanguage language b] {n : ℕ} {params : List TermParam} {ps : List Pattern}
      (schema : Fields language b r false n params ps)
      (keys : MatchOrder.keys bs = MatchOrder.pattern r.left)
      (offered : Offers language b r c bs) :
      c.args language b n params (ps.map (applyBindingsScoped (captureSites r) bs n)) := by
    cases schema with
    | nil => exact Check.nil
    | cons rep exp field more =>
      exact Check.cons (field.representation bs rep) exp (field.result keys offered) (more.result keys offered)
  termination_by sizeOf ps

  theorem Terms.result [BlockLanguage language b] {n : ℕ} {ps : List Pattern} (schema : Terms language b r false n ps)
      (keys : MatchOrder.keys bs = MatchOrder.pattern r.left)
      (offered : Offers language b r c bs) :
      ∀ p ∈ ps.map (applyBindingsScoped (captureSites r) bs n), c.holds language b n (.base b.proc) p := by
    cases schema with
    | nil => simp
    | cons field more =>
      intro p mem
      rcases List.mem_cons.mp mem with rfl | m
      · exact field.result keys offered
      · exact more.result keys offered _ m
  termination_by sizeOf ps
end

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.RestrictedBags
