module

public import Mettapedia.GSLT.Compilation.EvaluationNonlinearPattern
public import Std.Data.String.ToNat

/-! # Coverage of linearization for constructor patterns

Every finite constructor pattern has a linear instance on distinct slots,
including patterns that repeat variables arbitrarily often. The grammar of
the source, not a successful physical-table check, specifies this domain.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ConstructorEquality
open Mettapedia.OSLF.MeTTaIL Syntax Match
open Control (Shape TermView)
open LinearRootPatterns (shape shapes)

def slots (s : Shape String) (names : List String) : Pattern :=
  Shape.instantiate (V := TermView.ofPattern) (.fvar "") s (names.map Pattern.fvar)
def slotArgs (ss : List (Shape String)) (names : List String) :=
  Shape.instantiateArgs (V := TermView.ofPattern) (.fvar "") ss (names.map Pattern.fvar)

private theorem slot_cons (s : Shape String) (ss : List (Shape String)) (names : List String) :
    slotArgs (s::ss) names = slots s (names.take s.holeCount) :: slotArgs ss (names.drop s.holeCount) := by
  simp [slotArgs,slots,Shape.instantiateArgs,List.map_take,List.map_drop]

structure Layout (p t : Pattern) (names : List String) : Prop where
  skeleton_eq : skeleton t = skeleton p
  keys : t.freeFvarNames = names
  captures_exist : ∃ rs, captures p t = some rs ∧ rs.map Prod.fst = p.freeFvarNames ∧
    rs.map Prod.snd = names.map Pattern.fvar

structure ArgLayout (ps ts : List Pattern) (names : List String) : Prop where
  skeleton_eq : skeletons ts = skeletons ps
  keys : Pattern.freeFvarNamesList ts = names
  captures_exist : ∃ rs, captureArgs ps ts = some rs ∧ rs.map Prod.fst = Pattern.freeFvarNamesList ps ∧
    rs.map Prod.snd = names.map Pattern.fvar

mutual
theorem slots_layout : ∀ (p : Pattern) {s}, shape p = some s → ∀ ns : List String, ns.length = s.holeCount →
    Layout p (slots s ns) ns
  | .fvar x,_,read,ns,len => by
    cases read
    cases ns with
    | nil => contradiction
    | cons n rest =>
      have empty_ : rest = [] := by simpa [Shape.holeCount] using len
      subst rest
      exact ⟨rfl,rfl,⟨[(x,.fvar n)],rfl,rfl,rfl⟩⟩
  | .apply h ps,_,read,ns,len => by
    obtain ⟨ss,ok,e⟩ := Option.bind_eq_some_iff.mp read
    cases e
    obtain ⟨skel,vars,rs,seen,first,second⟩ := args_layout ps ok ns len
    refine ⟨congrArg (Pattern.apply h) skel,vars,rs,?_,first,second⟩
    change (if h == h then captureArgs ps (slotArgs ss ns) else none) = some rs
    simpa using seen
  | .bvar _,_,h,_,_ | .lambda ..,_,h,_,_ | .multiLambda ..,_,h,_,_ | .subst ..,_,h,_,_ | .collection ..,_,h,_,_ => by cases h
private theorem args_layout : ∀ (ps : List Pattern) {ss}, shapes ps = some ss → ∀ ns : List String,
    ns.length = Shape.holeCountArgs ss → ArgLayout ps (slotArgs ss ns) ns
  | [],_,read,ns,len => by
    cases read
    have eq : ns = [] := List.length_eq_zero_iff.mp len
    subst ns; exact ⟨rfl,rfl,⟨[],rfl,rfl,rfl⟩⟩
  | p::ps,_,read,ns,len => by
    obtain ⟨s,h,rest⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨ss,ok,e⟩ := Option.bind_eq_some_iff.mp rest
    cases e
    change ns.length = s.holeCount + Shape.holeCountArgs ss at len
    have a : (ns.take s.holeCount).length = s.holeCount := by simp [len]
    have b : (ns.drop s.holeCount).length = Shape.holeCountArgs ss := by simp [len]
    obtain ⟨sk,v,r,head,keys,vals⟩ := slots_layout p h _ a
    obtain ⟨sk',v',r',tail,keys',vals'⟩ := args_layout ps ok _ b
    rw [slot_cons]
    refine ⟨?_,?_,r++r',?_,?_,?_⟩
    · simp [skeletons,sk,sk']
    · simp only [Pattern.freeFvarNamesList,v,v',List.take_append_drop]
    · simp [captureArgs,head,tail,pure]
    · simp [Pattern.freeFvarNamesList,keys,keys']
    · rw [List.map_append,vals,vals',←List.map_append,List.take_append_drop]
end

/-- The native fresh-variable spelling, one independent slot per occurrence. -/
def numbered (prefix_ : String) (n : Nat) := (List.range n).map fun i => prefix_ ++ toString i

theorem numbered_distinct (prefix_ : String) (n : Nat) : (numbered prefix_ n).Nodup := by
  apply List.Nodup.map _ List.nodup_range
  intro i j eq
  have digits : i.repr = j.repr := by simpa using eq
  simpa only [Nat.toNat?_repr,Option.some.injEq] using congrArg String.toNat? digits

/-- Coverage for all source shapes, with no caller-supplied names, bounds
on term depth, or successful target installation as a premise. -/
theorem linearization_coverage {p s} (read : shape p = some s) (prefix_ : String) :
    ∃ t, Layout p t (numbered prefix_ s.holeCount) ∧ t.freeFvarNames.Nodup := by
  have enough : (numbered prefix_ s.holeCount).length = s.holeCount := by simp [numbered]
  have ok := slots_layout p read _ enough
  refine ⟨_,ok,?_⟩
  rw [ok.keys]; exact numbered_distinct prefix_ s.holeCount

theorem comparison_count (sort : String → String) (rs seen : Bindings) :
    (comparisons sort rs seen).work.length + (comparisons sort rs seen).bindings.length = rs.length + seen.length := by
  induction rs generalizing seen with
  | nil => simp [comparisons]
  | cons p rs ih =>
    obtain ⟨x,v⟩ := p
    cases found : seen.lookup x with
    | none =>
      have counts := ih ((x,v)::seen)
      simp only [comparisons,found,List.length_cons] at counts ⊢
      omega
    | some first => simp only [comparisons,found,List.length_cons]; have := ih seen; omega

private theorem key_present (seen : Bindings) (x : String) : seen.lookup x ≠ none ↔ x ∈ seen.map Prod.fst := by
  induction seen with
  | nil => simp [Bindings.lookup]
  | cons p rs ih =>
    obtain ⟨y,v⟩ := p
    by_cases same : y = x
    · subst y; simp [Bindings.lookup]
    · have eq : Bindings.lookup ((y,v)::rs) x = Bindings.lookup rs x := by simp [Bindings.lookup,same]
      rw [eq,ih]; simp [Ne.symm same]

private theorem names (sort : String → String) (rs seen : Bindings) (distinct : (seen.map Prod.fst).Nodup) :
    let actual := (comparisons sort rs seen).bindings.map Prod.fst
    actual.Nodup ∧ actual.toFinset = (rs.map Prod.fst).toFinset ∪ (seen.map Prod.fst).toFinset := by
  induction rs generalizing seen with
  | nil => simp [comparisons,distinct]
  | cons p rs ih =>
    obtain ⟨x,v⟩ := p
    cases found : seen.lookup x with
    | none =>
      have new_ : x ∉ seen.map Prod.fst := fun present => (key_present seen x).mpr present found
      obtain ⟨nd,keys⟩ := ih ((x,v)::seen) (by simp [new_,distinct])
      refine ⟨by simpa only [comparisons,found] using nd,?_⟩
      simp only [comparisons,found,keys,List.map_cons,List.toFinset_cons]
      ext; simp
    | some first =>
      have old : x ∈ seen.map Prod.fst := (key_present seen x).mp (by simp [found])
      obtain ⟨nd,keys⟩ := ih seen distinct
      refine ⟨by simpa only [comparisons,found] using nd,?_⟩
      simp only [comparisons,found,keys,List.map_cons,List.toFinset_cons]
      ext y; by_cases eq : y = x <;> simp [eq,old]

/-- Every variable occurrence beyond the first contributes exactly one
comparison to the queue, irrespective of how many rules share an endpoint. -/
theorem first_occurrence_cost (sort : String → String) (rs : Bindings) :
    (comparisons sort rs []).work.length = rs.length - (rs.map Prod.fst).toFinset.card := by
  obtain ⟨nd,keys⟩ := names sort rs [] (by simp)
  have size := List.toFinset_card_of_nodup nd
  simp only [List.map_nil,List.toFinset_nil,Finset.union_empty] at keys
  rw [keys,List.length_map] at size
  have count := comparison_count sort rs []
  simp only [List.length_nil,Nat.add_zero] at count
  omega


end Mettapedia.GSLT.Compilation.ConstructorEquality
