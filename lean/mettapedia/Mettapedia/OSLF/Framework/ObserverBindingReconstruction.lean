module

public import Mettapedia.OSLF.Framework.ObserverBindingSteps

/-!
# Reconstructing an open body by one fresh application

Substituting a fresh free variable removes one binder and decrements all
outer indices. Lifting the result first reinstates the missing level.
Closing the fresh variable then recovers the original body at any ambient
scope. No closedness of the observed abstraction is required.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Framework.ObserverExtension.Scoped

open Mettapedia.OSLF.MeTTaIL
open Syntax Match MatchSpec Engine ContextualStep ReflectiveCanonical ReflectiveSubstitution
open ObserverReconstruction

open Substitution

def allowance : List String → ℕ
  | [] => 0
  | x :: xs => max x.length (allowance xs)

theorem length_le {x : String} {xs : List String} (h : x ∈ xs) :
    x.length ≤ allowance xs := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    rw [allowance]
    rcases List.mem_cons.mp h with rfl | m
    · exact le_max_left _ _
    · exact (ih m).trans (le_max_right _ _)

def outside (xs : List String) : String :=
  String.ofList (List.replicate (allowance xs + 1) 'x')

theorem outside_fresh (xs : List String) : outside xs ∉ xs := by
  intro h
  have bound := length_le h
  simp [outside] at bound

def probe (p q : Pattern) := outside (freeVars p ++ freeVars q)

theorem probe_fresh (p q : Pattern) :
    probe p q ∉ freeVars p ∧ probe p q ∉ freeVars q :=
  ⟨fun h => outside_fresh _ (List.mem_append_left _ h),
    fun h => outside_fresh _ (List.mem_append_right _ h)⟩

/-- The extra lift matters at an open ambient context. -/
theorem lift_after_instantiation (x : String) (p : Pattern) (d : ℕ) :
    liftBVars d 1 (instantiateBVarAt d (.fvar x) p) = openBVar d (.fvar x) p := by
  induction p using Pattern.inductionOn generalizing d with
  | hbvar i =>
    by_cases below : i < d
    · simp [instantiateBVarAt,openBVar,liftBVars,below,not_le.mpr below,Nat.ne_of_lt below]
    by_cases same : i = d
    · subst i; simp [instantiateBVarAt,openBVar,liftBVars]
    have above : d ≤ i - 1 := by omega
    have restore : i - 1 + 1 = i := by omega
    simp [instantiateBVarAt,openBVar,liftBVars,below,same,above,restore]
  | hfvar _ => simp [instantiateBVarAt,openBVar,liftBVars]
  | happly c xs ih =>
    simp only [instantiateBVarAt,openBVar,liftBVars,liftBVarsList_eq_map,List.map_map]
    congr 1
    exact List.map_congr_left fun p h => ih p h d
  | hlambda _ _ ih => simp only [instantiateBVarAt,openBVar,liftBVars,ih]
  | hmultiLambda _ _ _ ih => simp only [instantiateBVarAt,openBVar,liftBVars,ih]
  | hsubst _ _ h k => simp only [instantiateBVarAt,openBVar,liftBVars,h,k]
  | hcollection _ xs _ ih =>
    simp only [instantiateBVarAt,openBVar,liftBVars,liftBVarsList_eq_map,List.map_map]
    congr 1
    exact List.map_congr_left fun p h => ih p h d

def rebind (x : String) (answer : Pattern) := closeFVar 0 x (liftBVars 0 1 answer)

theorem rebind_fresh {x : String} {p : Pattern} (fresh : x ∉ freeVars p) :
    rebind x (instantiateBVar (.fvar x) p) = p := by
  rw [rebind,instantiateBVar,lift_after_instantiation,close_open_id _ _ _ fresh]

theorem fresh_test_iff (p q : Pattern) :
    instantiateBVar (.fvar (probe p q)) p = instantiateBVar (.fvar (probe p q)) q ↔
      p = q := by
  constructor
  · intro h
    have e := congrArg (rebind (probe p q)) h
    rwa [rebind_fresh (probe_fresh p q).1, rebind_fresh (probe_fresh p q).2] at e
  · rintro rfl
    rfl

namespace Site

variable {base : BasePremiseEvaluator} {lang : LanguageDef.Source} {s : Site}
  {as bs : List Pattern} {leftName rightName : Option String} {p q : Pattern}

theorem one_probe (take : Isolated lang s.take s.projection)
    (use : Isolated lang s.use s.application)
    (bound : s.index < s.arity)
    (left : as.length = s.arity) (right : bs.length = s.arity)
    (a : as[s.index]? = some (.lambda leftName p))
    (b : bs[s.index]? = some (.lambda rightName q)) :
    (∃ result, Observes base lang s as (.fvar (probe p q)) result ∧
      Observes base lang s bs (.fvar (probe p q)) result) ↔ p = q := by
  simp only [observes_iff take use bound left a, observes_iff take use bound right b,
    exists_eq_left, fresh_test_iff]

/-- Every display name for the outside binder gives the same answer when
the bodies agree. Conversely the entire family is separated by one probe. -/
theorem all_probes (take : Isolated lang s.take s.projection)
    (use : Isolated lang s.use s.application)
    (bound : s.index < s.arity)
    (left : as.length = s.arity) (right : bs.length = s.arity)
    (a : as[s.index]? = some (.lambda leftName p))
    (b : bs[s.index]? = some (.lambda rightName q)) :
    (∀ v y, Observes base lang s as v y ↔ Observes base lang s bs v y) ↔ p = q := by
  constructor
  · intro same
    have answer := (observes_iff (base := base) take use bound left a
      (.fvar (probe p q)) _).mpr rfl
    exact (one_probe take use bound left right a b).mp ⟨_,answer,(same _ _).mp answer⟩
  · rintro rfl v y
    rw [observes_iff take use bound left a,observes_iff take use bound right b]

end Site

theorem capturing_probe_loses_information (x : String) :
    instantiateBVar (.fvar x) (.bvar 0) = instantiateBVar (.fvar x) (.fvar x) ∧
      Pattern.bvar 0 ≠ .fvar x := by
  simp [instantiateBVar,instantiateBVarAt,liftBVars]

theorem outer_level_needs_lift :
    closeFVar 0 "x" (instantiateBVar (.fvar "x") (.bvar 1)) ≠ .bvar 1 := by
  simp [instantiateBVar,instantiateBVarAt,closeFVar]

end Mettapedia.OSLF.Framework.ObserverExtension.Scoped

