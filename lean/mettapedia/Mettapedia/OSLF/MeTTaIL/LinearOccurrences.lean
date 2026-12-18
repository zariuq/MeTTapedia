module

public import Mettapedia.OSLF.MeTTaIL.ContextualMatching

/-!
# Linear contextual patterns

Every structural alignment produces one test per occurrence in
declaration order. For a linear pattern each test therefore has to
determine its own variable. Delaying non-invertible tests cannot add a
solution, and the choice of equality for repeated values is immaterial.
This holds separately for each ordering of an unordered carrier.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.ContextualMatching

open Syntax RuleBinding ScopedRuleMatching

private def names (tests : List Test) := tests.map fun q => q.1.name

private def Named (xs : Choices) (ns : List String) : Prop :=
  ∀ qs ∈ xs, names qs = ns

private theorem join_names {xs ys a b} (left : Named xs a) (right : Named ys b) :
    Named (both xs ys) (a ++ b) := by
  intro qs h
  obtain ⟨l,hl,m⟩ := List.mem_flatMap.mp h
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp m
  exact (List.map_append).trans (congrArg₂ List.append (left l hl) (right r hr))

variable (r : RewriteRule) (b : RuleBindingSpec)

mutual
private theorem term (path : List Nat) (d : Nat) : ∀ p t,
    Named (align (here r b) path d p t) p.freeFvarNames
  | .fvar _,_ => by simp [Named,names,here,locate,align,Pattern.freeFvarNames]
  | .bvar _,t => by
    cases t <;> simp only [align] <;> try solve | simp [Named]
    split <;> simp [Named,names,Pattern.freeFvarNames]
  | .apply op xs,t => by
    cases t <;> simp only [align] <;> try solve | simp [Named]
    split
    · exact args path d 0 xs _
    · simp [Named]
  | .lambda _ t,u => by
    cases u <;> simp only [align] <;> try solve | simp [Named]
    exact term _ _ t _
  | .multiLambda _ _ t,u => by
    cases u <;> simp only [align] <;> try solve | simp [Named]
    split
    · exact term _ _ t _
    · simp [Named]
  | .subst t u,v => by
    cases v <;> simp only [align] <;> try solve | simp [Named]
    exact join_names (term _ _ t _) (term _ _ u _)
  | .collection k xs rest,t => by
    cases t <;> simp only [align, Pattern.freeFvarNames] <;> try solve | simp [Named]
    split
    · split
      · cases rest with
        | none =>
          simp only [Option.toList_none,List.append_nil]
          exact args path d 0 xs _
        | some x =>
          refine join_names (args path d 0 xs _) ?_
          simp [Named,names,here,locate]
      · exact bag path d 0 xs rest k _
    · simp [Named]
termination_by structural p _ => p

private theorem args (path : List Nat) (d i : Nat) : ∀ ps ts,
    Named (ordered (here r b) path d i ps ts) (Pattern.freeFvarNamesList ps)
  | [],[] => by simp [Named,names,ordered,Pattern.freeFvarNamesList]
  | x::xs,y::ys => join_names (term _ _ x y) (args _ _ _ xs ys)
  | [],_::_ | _::_,[] => by simp [Named,ordered]
termination_by structural ps _ => ps

private theorem bag (path : List Nat) (d i : Nat) : ∀ ps rest k ts,
    Named (unordered (here r b) path d i ps rest k ts)
      (Pattern.freeFvarNamesList ps ++ rest.toList)
  | [],none,_,ts => by
    rw [unordered]
    split <;> simp [Named,names,Pattern.freeFvarNamesList]
  | [],some _,_,_ => by simp [Named,names,here,locate,unordered,Pattern.freeFvarNamesList]
  | x::xs,rest,k,ts => by
    rw [unordered, Pattern.freeFvarNamesList, List.append_assoc]
    intro qs h
    obtain ⟨⟨t,j⟩,_,hit⟩ := List.mem_flatMap.mp h
    exact join_names (term (path ++ [i]) d x t)
      (bag path d (i+1) xs rest k (ts.eraseIdx j)) _ hit
termination_by structural ps _ _ _ => ps
end

theorem aligned_names {p t path d qs}
    (h : qs ∈ align (here r b) path d p t) :
    qs.map (fun q => q.1.name) = p.freeFvarNames := term r b path d p t qs h

variable {cmp : Compare} {d : Nat} {xs : List Test} {a v : Assignment}

private theorem keys {q : Test} (absent : lookup a q.1.name = none)
    (ok : Test.action cmp d a q = some v) :
    ∃ value, v = (q.1.name,value) :: a ∧
      ∀ alt, Test.action alt d a q = some v := by
  simp only [Test.action,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨ds,domains,as,args',body,read,bound⟩ := ok
  simp only [assignWith,absent,Option.some.injEq] at bound
  subst v
  exact ⟨body,rfl,fun _ => by simp [Test.action,domains,args',read,assignWith,absent]⟩

private theorem unchanged {x : String} (absent : lookup a x = none)
    (skip : x ∉ names xs) (ok : xs.foldlM (Test.action cmp d) a = some v) :
    lookup v x = none := by
  induction xs generalizing a with
  | nil => cases Option.some.inj ok; exact absent
  | cons q qs ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨next,h,tail⟩ := Option.bind_eq_some_iff.mp ok
    rw [show names (q :: qs) = q.1.name :: names qs from rfl, List.mem_cons, not_or] at skip
    apply ih _ skip.2 tail
    unfold Test.action at h
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,_,_,_,_,put⟩ := h
    unfold assignWith at put
    split at put
    · cases Option.some.inj put
      simp only [lookup, List.find?,beq_eq_false_iff_ne.mpr (Ne.symm skip.1)]
      exact absent
    · split at put
      · cases Option.some.inj put; exact absent
      · contradiction

private theorem change_comparison (alt : Compare) (linear : (names xs).Nodup)
    (free : ∀ x ∈ names xs, lookup a x = none)
    (ok : xs.foldlM (Test.action cmp d) a = some v) :
    xs.foldlM (Test.action alt d) a = some v := by
  induction xs generalizing a with
  | nil => exact ok
  | cons q qs ih =>
    rw [List.foldlM_cons] at ok ⊢
    obtain ⟨mid,h,tail⟩ := Option.bind_eq_some_iff.mp ok
    have nf : names (q :: qs) = q.1.name :: names qs := rfl
    rw [nf,List.nodup_cons] at linear
    rw [nf,List.forall_mem_cons] at free
    obtain ⟨body,rfl,all⟩ := keys free.1 h
    refine Option.bind_eq_some_iff.mpr ⟨_,all alt,ih linear.2 ?_ tail⟩
    intro x member
    have different : q.1.name ≠ x := fun e => linear.1 (e.symm ▸ member)
    simp only [lookup,List.find?,beq_eq_false_iff_ne.mpr different]
    exact free.2 x member

/-- Linear tests cannot use each other to recover missing arguments. -/
theorem solve_linear (alt : Compare) (linear : (xs.map (fun q => q.1.name)).Nodup) :
    solve cmp d [] xs = some v ↔ xs.foldlM (Test.action alt d) [] = some v := by
  constructor
  · intro ok
    obtain ⟨held,test⟩ := solve_iff.mp ok
    have every : ∀ q ∈ xs, invertible q := by
      intro q m
      by_contra no
      have drop := Bool.eq_false_iff.mpr no
      obtain ⟨value,_,_,found,_⟩ := test q m drop
      have skip : q.1.name ∉ names (xs.filter invertible) := by
        intro seen
        obtain ⟨p,h,same⟩ := List.mem_map.mp seen
        obtain ⟨present,keep⟩ := List.mem_filter.mp h
        have eq := List.inj_on_of_nodup_map linear present m same
        exact no (eq ▸ keep)
      exact absurd ((unchanged (x := q.1.name) (by rfl) skip held).symm.trans found) (by simp)
    rw [List.filter_eq_self.mpr every] at held
    exact change_comparison alt linear (fun _ _ => rfl) held
  · exact fun h => immediate_solved (change_comparison cmp linear (fun _ _ => rfl) h)

theorem linear_solutions (cmp : Compare) (d : Nat) (s : Pattern)
    (linear : r.left.freeFvarNames.Nodup) :
    solutions cmp r b d s = matchRuleAt r b d s := by
  rw [matchRuleAt,← immediate_rule]
  unfold solutions immediate
  apply List.filterMap_congr
  intro xs m
  apply Option.ext
  intro v
  exact solve_linear _ ((aligned_names r b m).symm ▸ linear)

#print axioms linear_solutions
end Mettapedia.OSLF.MeTTaIL.ContextualMatching
