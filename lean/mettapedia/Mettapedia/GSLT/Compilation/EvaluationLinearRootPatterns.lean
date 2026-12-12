module

public import Mettapedia.GSLT.Control.ValueRootPartition
public import Mettapedia.GSLT.Control.PatternTerms
public import Mettapedia.OSLF.MeTTaIL.LinearMatch

/-! # Sorted linear shapes at the rule matcher

The shape forgets metavariable names. Checking their distinctness recovers
the precise native matching multiplicity, and the original bindings rebuild
the matched subterm in any enclosing environment that preserves them.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.LinearRootPatterns
open Mettapedia.OSLF.MeTTaIL Syntax Match
open Control (Shape TermView)
abbrev fits := Shape.fits (V := TermView.ofPattern)
abbrev fitsArgs := Shape.fitsArgs (V := TermView.ofPattern)

mutual
def shape : Pattern → Option (Shape String)
  | .fvar _ => some .hole
  | .apply h ps => return .con h (← shapes ps)
  | _ => none
def shapes : List Pattern → Option (List (Shape String))
  | [] => some []
  | p :: ps => return (← shape p) :: (← shapes ps)
end

inductive Reading {A : Type} (keys : List String) (rebuild : Bindings → A) (subject : A) :
    Bool → List Bindings → Prop where
  | miss : Reading keys rebuild subject false []
  | hit {b : Bindings} (names : (b.map Prod.fst).Perm keys)
      (restores : ∀ env : Bindings, b ⊆ env → (env.map Prod.fst).Nodup → rebuild env = subject) :
      Reading keys rebuild subject true [b]

private theorem combine {p t : Pattern} {ps ts : List Pattern} {h k : Bool} {left right : List Bindings}
    (one : Reading p.freeFvarNames (fun b => applyBindings b p) t h left)
    (tail : Reading (Pattern.freeFvarNamesList ps) (fun b => ps.map (applyBindings b)) ts k right)
    (linear : (p.freeFvarNames ++ (Pattern.freeFvarNamesList ps)).Nodup) :
    Reading (p.freeFvarNames ++ (Pattern.freeFvarNamesList ps)) (fun b => (p::ps).map (applyBindings b)) (t::ts)
      (h && k) (left.flatMap (fun x => right.filterMap (mergeBindings x))) := by
  cases one with
  | miss => exact .miss
  | @hit x names head =>
    cases tail with
    | miss => exact .miss
    | @hit y keys body =>
      have separate : ∀ s ∈ y.map Prod.fst, s ∉ x.map Prod.fst := by
        intro s hy hx
        exact (List.nodup_append.mp linear).2.2 s (names.mem_iff.mp hx) s (keys.mem_iff.mp hy) rfl
      have unique := keys.nodup_iff.mpr (List.nodup_append.mp linear).2.1
      simp only [List.flatMap_cons,List.flatMap_nil,List.filterMap_cons,
        LinearMatch.mergeBindings_of_fresh y x separate unique,List.filterMap_nil,List.cons_append,List.nil_append]
      apply Reading.hit
      · simp only [List.map_append,List.map_reverse]
        exact ((List.reverse_perm (y.map Prod.fst)).trans keys).append names |>.trans List.perm_append_comm
      · intro env inside nodup
        have leftIn : x ⊆ env := fun a ha => inside (List.mem_append_right _ ha)
        have rightIn : y ⊆ env := fun a ha => inside (List.mem_append_left _ (List.mem_reverse.mpr ha))
        simp [head env leftIn nodup,body env rightIn nodup]

private theorem parent_read {c : String} {ps ts : List Pattern} {flag bs}
    (read : Reading (Pattern.freeFvarNamesList ps) (fun b => ps.map (applyBindings b)) ts flag bs) :
    Reading (.apply c ps : Pattern).freeFvarNames (fun b => applyBindings b (.apply c ps)) (.apply c ts) flag bs := by
  cases read with
  | miss => exact .miss
  | hit keys restores =>
    apply Reading.hit keys
    intro env inc nd
    simpa only [applyBindings] using congrArg (Pattern.apply c) (restores env inc nd)

mutual
theorem pattern_read : ∀ (p : Pattern) (t : Pattern) (s : Shape String),
    shape p = some s → p.freeFvarNames.Nodup →
    Reading p.freeFvarNames (fun b => applyBindings b p) t (fits s t) (matchPattern p t)
  | .fvar x,t,_,parsed,_ => by
    cases parsed
    simp only [matchPattern.eq_def]
    change Reading [x] _ t true [[(x,t)]]
    apply Reading.hit (b := [(x,t)]) (List.Perm.refl [x])
    intro env includes unique
    have find := LinearMatch.find?_of_mem_of_nodup env unique (includes List.mem_cons_self)
    simp [applyBindings,find]
  | .apply c ps,t,_,parsed,linear => by
    obtain ⟨ss,parsedArgs,e⟩ := Option.bind_eq_some_iff.mp parsed
    cases e
    cases t with
    | apply d ts =>
      by_cases same : c = d
      · subst d
        by_cases len : ps.length = ts.length
        · have read := args_read ps ts ss parsedArgs linear
          simp only [matchPattern.eq_def]
          simp only [beq_self_eq_true,Bool.true_and,len,ite_true]
          change Reading _ _ _ (decide (c = c) && fitsArgs ss ts) _
          simp only [decide_true,Bool.true_and]
          exact parent_read read
        · have sizes : ss.length = ps.length := shapes_length ps ss parsedArgs
          have failed : fitsArgs ss ts = false := Bool.eq_false_iff.mpr fun ok =>
            len (sizes.symm.trans (Shape.fitsArgs_length ok))
          simp only [matchPattern.eq_def]
          simp only [beq_self_eq_true,beq_eq_false_iff_ne.mpr len,Bool.true_and,Bool.false_eq_true,ite_false]
          change Reading _ _ _ (decide (c = c) && fitsArgs ss ts) []
          simpa only [decide_true,Bool.true_and,failed] using (Reading.miss (keys := _) (rebuild := _) (subject := _))
      · simp only [matchPattern.eq_def]; simp [fits,Shape.fits,TermView.ofPattern,same]; exact .miss
    | _ => simp only [matchPattern.eq_def]; exact .miss
  | .bvar _,_,_,parsed,_ | .lambda ..,_,_,parsed,_ | .multiLambda ..,_,_,parsed,_
    | .subst ..,_,_,parsed,_ | .collection ..,_,_,parsed,_ => by cases parsed
theorem args_read : ∀ (ps ts : List Pattern) (ss : List (Shape String)),
    shapes ps = some ss → (Pattern.freeFvarNamesList ps).Nodup →
    Reading (Pattern.freeFvarNamesList ps) (fun b => ps.map (applyBindings b)) ts (fitsArgs ss ts) (matchArgs ps ts)
  | [],[],_,parsed,_ => by cases parsed; simp only [matchArgs.eq_def]; exact .hit (List.Perm.refl _) (by intros; rfl)
  | [],_::_,_,parsed,_ => by cases parsed; simp only [matchArgs.eq_def]; exact .miss
  | p::ps,ts,_,parsed,linear => by
    obtain ⟨s,h,rest⟩ := Option.bind_eq_some_iff.mp parsed
    obtain ⟨ss,k,e⟩ := Option.bind_eq_some_iff.mp rest
    cases e
    cases ts with
    | nil => simp only [matchArgs.eq_def]; exact .miss
    | cons t ts =>
      change (p.freeFvarNames ++ (Pattern.freeFvarNamesList ps)).Nodup at linear
      have parts := List.nodup_append.mp linear
      rw [matchArgs.eq_def]
      exact combine (pattern_read p t s h parts.1) (args_read ps ts ss k parts.2.1) linear
theorem shapes_length : ∀ (ps : List Pattern) (ss : List (Shape String)), shapes ps = some ss → ss.length = ps.length
  | [],_,h => by cases h; rfl
  | p::ps,_,h => by
    obtain ⟨s,_,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ss,k,e⟩ := Option.bind_eq_some_iff.mp rest
    cases e; exact congrArg Nat.succ (shapes_length ps ss k)
end

end Mettapedia.GSLT.Compilation.LinearRootPatterns

namespace Mettapedia.GSLT.Compilation.LinearRootPatterns
open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Control (Shape)

theorem child_shape {ps ss} (parsed : shapes ps = some ss) (q : Pattern) (member : q ∈ ps) :
    ∃ sh, shape q = some sh := by
  induction ps generalizing ss with
  | nil => cases member
  | cons p rest tail =>
    obtain ⟨sh,here,more⟩ := Option.bind_eq_some_iff.mp parsed
    obtain ⟨others,ok,_⟩ := Option.bind_eq_some_iff.mp more
    obtain rfl | later := List.mem_cons.mp member
    · exact ⟨_,here⟩
    · exact tail ok later

/-- A constructor template introduces no binder while substituting. -/
theorem scoped_zero (lhs : Pattern) (b : Bindings) (p : Pattern) {s} (firstOrder : shape p = some s) :
    applyBindingsScoped lhs b 0 p = applyBindings b p := by
  induction p using Pattern.inductionOn generalizing s with
  | hfvar x =>
    simp only [applyBindingsScoped,applyBindings]
    split <;> try rfl
    split <;> simp [Substitution.liftBVars_zero]
  | happly c ps ih =>
    obtain ⟨ss,parsed,_⟩ := Option.bind_eq_some_iff.mp firstOrder
    simp only [applyBindingsScoped,applyBindingsScopedList_eq_map,applyBindings,Pattern.apply.injEq,true_and]
    apply List.map_congr_left
    intro child member
    obtain ⟨sh,valid⟩ := child_shape parsed child member
    exact ih child member valid
  | _ => cases firstOrder

theorem prepend_fresh (k : String) (outer : Pattern) (b : Bindings) (p : Pattern) {s}
    (simple : shape p = some s) (fresh : k ∉ p.freeFvarNames) :
    applyBindings ((k,outer)::b) p = applyBindings b p := by
  induction p using Pattern.inductionOn generalizing s with
  | hfvar x =>
    have diff : k ≠ x := by simpa [Pattern.freeFvarNames] using fresh
    simp [applyBindings,diff]
  | happly c ps ih =>
    obtain ⟨ss,parsed,_⟩ := Option.bind_eq_some_iff.mp simple
    simp only [applyBindings,Pattern.apply.injEq,true_and]
    apply List.map_congr_left
    intro child member
    obtain ⟨sh,valid⟩ := child_shape parsed child member
    exact ih child member valid fun used => fresh (by simpa only [Pattern.freeFvarNames,Pattern.freeFvarNamesList_eq_flatMap] using List.mem_flatMap.mpr ⟨child,member,used⟩)
  | _ => cases simple

def outcomes (r : RewriteRule) (term : Pattern) :=
  (matchRule r term).filterMap (ruleReduct? r)

private theorem binderFree_args (args : List Pattern) (free : ∀ t ∈ args, binderFree t = true) :
    binderFreeList args = true := by
  induction args with
  | nil => rfl
  | cons first rest ih =>
    exact Bool.and_eq_true_iff.mpr ⟨free first List.mem_cons_self,
      ih (fun t h => free t (List.mem_cons_of_mem _ h))⟩

theorem binderFree_of_shape {p : Pattern} {s : Shape String} (read : shape p = some s) : binderFree p = true := by
  induction p using Pattern.inductionOn generalizing s with
  | hfvar => rfl
  | happly c ps ih =>
    obtain ⟨ss,parsed,_⟩ := Option.bind_eq_some_iff.mp read
    apply binderFree_args
    intro child member
    obtain ⟨sub,valid⟩ := child_shape parsed child member
    exact ih child member valid
  | _ => cases read

theorem keepsCaptures_of_shape {r : RewriteRule} {s : Shape String} (lhs : shape r.left = some s)
    (quiet : r.premises = []) : keepsCaptures (captureSites r) r.right = true :=
  keepsCaptures_of_premiseFree quiet (binderFree_of_shape lhs)

theorem outcomes_plain (r : RewriteRule) (term : Pattern) {s} (plain : r.bindings = none)
    (capture : leftByCapture r = true) (kept : keepsCaptures (captureSites r) r.right = true)
    (rhs : shape r.right = some s) :
    outcomes r term = (matchPattern r.left term).map (fun b => applyBindings b r.right) := by
  simp only [outcomes,matchRule_eq_matchPattern capture,ruleReduct?_of_undeclared plain kept,
    scoped_zero _ _ _ rhs,List.filterMap_eq_map']

theorem outcomes_count (r : RewriteRule) {s z} (lhs : shape r.left = some s)
    (rhs : shape r.right = some z) (plain : r.bindings = none) (capture : leftByCapture r = true)
    (quiet : r.premises = []) (linear : r.left.freeFvarNames.Nodup) (t : Pattern) :
    (outcomes r t).length = if fits s t then 1 else 0 := by
  rw [outcomes_plain r t plain capture (keepsCaptures_of_shape lhs quiet) rhs,List.length_map]
  have read := pattern_read r.left t s lhs linear
  generalize fits s t = flag at read ⊢
  generalize matchPattern r.left t = rows at read ⊢
  cases read <;> rfl

def scopeEscape : RewriteRule :=
  ⟨"escape",[("x",.base "T")],[],.lambda none (.fvar "x"),.fvar "x",none⟩

/-- A successful match can carry a bound variable that cannot move to the
outer level. Treating every match as a reduct would publish that value. -/
theorem scopeEscape_blocked :
    matchRule scopeEscape (.lambda none (.bvar 0)) ≠ [] ∧
      outcomes scopeEscape (.lambda none (.bvar 0)) = [] := by
  decide

end Mettapedia.GSLT.Compilation.LinearRootPatterns
