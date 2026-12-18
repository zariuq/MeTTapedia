module

public import Mettapedia.OSLF.MeTTaIL.MatchProjection
public import Mettapedia.OSLF.MeTTaIL.DeclaredMatching

/-!
# Size of a capture

An identity occurrence binds a subterm or a collection of the remaining
elements. After projecting display labels, each value is at most as
large as its subject. In particular a selected element cannot bind,
even up to a change of binder names, a rest containing that element.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.ReferenceStep.CaptureSize

open Syntax Match MatchSpec DeclaredInstantiation

def Bound (bs : Bindings) (n : Nat) : Prop :=
  ∀ x v, bs.lookup x = some v → sizeOf v ≤ n

theorem Bound.mono {a : Bindings} {m n} (h : Bound a m) (le : m ≤ n) : Bound a n :=
  fun x v found => Nat.le_trans (h x v found) le

theorem Bound.join {a b c : Bindings} {n} (first : Bound a n) (second : Bound b n)
    (merged : mergeBindings a b = some c) : Bound c n := by
  intro x v found
  rw [lookup_of_mergeBindingsWith_eq_some (equivalent := (· == ·)) merged] at found
  cases h : a.lookup x with
  | none => rw [h] at found; exact second _ _ found
  | some t =>
    rw [h] at found
    cases (Option.some.inj found : t = v)
    exact first _ _ h

theorem one {x : String} {v : Pattern} : Bound [(x,v)] (sizeOf v) := by
  intro y u found
  rw [← (bindings_lookup_singleton.mp found).2]

theorem sublist {xs ys : List Pattern} (sub : xs.Sublist ys) : sizeOf xs ≤ sizeOf ys := by
  induction sub <;> simp only [List.cons.sizeOf_spec,List.nil.sizeOf_spec] <;> omega

theorem bag_sublist {k : CollType} {xs ys : List Pattern} {r : Option String} (sub : xs.Sublist ys) :
    sizeOf (Pattern.collection k xs none) ≤ sizeOf (Pattern.collection k ys r) := by
  have := sublist sub
  cases r <;> simp only [Pattern.collection.sizeOf_spec,Option.none.sizeOf_spec,Option.some.sizeOf_spec] <;> omega

mutual
theorem term : ∀ {p t : Pattern} {bs}, MatchRel p t bs → Bound bs (sizeOf t)
  | _,_,_,.fvar => one
  | _,_,_,.bvar => by simp [Bound,Bindings.lookup]
  | _,_,_,.apply h _ => (arguments h).mono (by simp only [Pattern.apply.sizeOf_spec]; omega)
  | _,_,_,.lambda h => (term h).mono (by simp only [Pattern.lambda.sizeOf_spec]; omega)
  | _,_,_,.multiLambda h => (term h).mono (by simp only [Pattern.multiLambda.sizeOf_spec]; omega)
  | _,_,_,.collection _ h => (bag h).mono (bag_sublist (List.Sublist.refl _))
  | _,_,_,.vector h => (arguments h).mono (by simp only [Pattern.collection.sizeOf_spec]; omega)
  | _,_,_,.vectorRest h m => by
    refine Bound.join ((arguments h).mono ?_) (one.mono (bag_sublist (List.drop_sublist ..))) m
    exact Nat.le_trans (sublist (List.take_sublist ..)) (by simp only [Pattern.collection.sizeOf_spec]; omega)
  | _,_,_,.subst h g m =>
    Bound.join ((term h).mono (by simp only [Pattern.subst.sizeOf_spec]; omega))
      ((term g).mono (by simp only [Pattern.subst.sizeOf_spec]; omega)) m

theorem arguments : ∀ {ps ts : List Pattern} {bs}, MatchArgsRel ps ts bs → Bound bs (sizeOf ts)
  | _,_,_,.nil => by simp [Bound,Bindings.lookup]
  | _,_,_,.cons h g m =>
    Bound.join ((term h).mono (by simp only [List.cons.sizeOf_spec]; omega))
      ((arguments g).mono (by simp only [List.cons.sizeOf_spec]; omega)) m

theorem bag : ∀ {ps rest k ts bs}, MatchBagRel ps rest k ts bs →
    Bound bs (sizeOf (Pattern.collection k ts none))
  | _,_,_,_,_,.nilNoRest => by simp [Bound,Bindings.lookup]
  | _,_,_,_,_,.nilRest => one
  | _,_,_,_,_,.cons i hi h g m => by
    refine Bound.join ((term h).mono ?_) ((bag g).mono (bag_sublist (List.eraseIdx_sublist ..))) m
    have := List.sizeOf_lt_of_mem (List.getElem_mem hi)
    simp only [Pattern.collection.sizeOf_spec]
    omega
end

theorem projected {p t : Pattern} {d : Nat} {path : List Nat} {bs : Bindings}
    (m : bs ∈ matchPatternReading Frame.agrees identityReading path d p t)
    {x : String} {v : Pattern} (found : bs.lookup x = some v) :
    sizeOf v.eraseBinderMetadata ≤ sizeOf t.eraseBinderMetadata := by
  have hit := List.mem_map_of_mem (f := MatchProjection.project) m
  rw [MatchProjection.term] at hit
  apply term (matchPattern_sound hit) x
  have h := congrArg (Option.map Pattern.eraseBinderMetadata) found
  simpa only [Bindings.lookup,MatchProjection.find,Option.map_map,Option.map_some,Function.comp_def,
    MatchProjection.entry] using h

theorem excludes {p t : Pattern} {d : Nat} {path : List Nat} {bs : Bindings}
    (m : bs ∈ matchPatternReading Frame.agrees identityReading path d p t)
    {x : String} {v : Pattern} (found : bs.lookup x = some v)
    {xs : List Pattern} (member : t ∈ xs) (k : CollType) :
    ¬ Frame.agrees v (.collection k xs none) := by
  intro eq
  have h := projected m found
  rw [Frame.agrees_iff,Pattern.AlphaEquiv] at eq
  rw [eq,Pattern.eraseBinderMetadata,Pattern.eraseBinderMetadataList_eq_map,
    Pattern.collection.sizeOf_spec] at h
  have := List.sizeOf_lt_of_mem (List.mem_map_of_mem (f := Pattern.eraseBinderMetadata) member)
  omega

#print axioms excludes

end Mettapedia.OSLF.MeTTaIL.ReferenceStep.CaptureSize
