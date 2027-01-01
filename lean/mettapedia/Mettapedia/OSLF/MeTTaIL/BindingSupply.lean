module

public import Mettapedia.OSLF.MeTTaIL.ScopedCongruence
public import Mettapedia.OSLF.MeTTaIL.RootQueries

/-!
# Bindings supplied along a rule

A match supplies variables and collection rests. A successful table query
can supply more variables. An occurrence used as a rest still needs a
collection of the right kind. Recording these facts about the source
syntax licenses direct substitution in a declared right side.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.ReferenceStep.BindingSupply

open Syntax Match MatchSpec Engine CaptureBindingSpec MatchedOccurrences

abbrev Slot := String × Option CollType

def initial (r : RewriteRule) : List Slot :=
  (spineOccurrences (captureOf r) .left [] 0 r.left).map fun o => (o.occurrence.name,o.restKind)

def offered (xs : List String) : List Slot := xs.map fun x => (x,none)

def Satisfies (bs : Bindings) (slots : List Slot) : Prop :=
  ∀ x kind, (x,kind) ∈ slots → Supplied bs x kind

def covers (r : RewriteRule) (slots : List Slot) : Bool :=
  (spineOccurrences (captureOf r) .right [] 0 r.right).all fun o =>
    slots.contains (o.occurrence.name,o.restKind)

variable {r : RewriteRule} {s : Pattern} {a b c : Bindings} {keys : List Slot}

theorem matched (hit : a ∈ matchPattern r.left s) : Satisfies a (initial r) := by
  intro x kind m
  obtain ⟨entry,atLeft,eq⟩ := List.mem_map.mp m
  cases eq
  exact match_covers (matchPattern_sound hit) (captureOf r) .left [] 0 entry atLeft

theorem Satisfies.names (held : Satisfies a keys) {x : String} (m : x ∈ keys.map Prod.fst) :
    ∃ t, a.find? (·.1 == x) = some (x,t) := by
  obtain ⟨⟨x,k⟩,h,rfl⟩ := List.mem_map.mp m
  obtain ⟨t,f,_⟩ := held x k h
  exact ⟨t,f⟩

theorem Satisfies.present (held : Satisfies a keys) {p : Pattern}
    (all : p.freeFvarNames ⊆ keys.map Prod.fst) : Inputs.missing a p = [] := by
  have none : p.freeFvarNames.filter (fun x => (a.lookup x).isNone) = [] := by
    refine List.filter_eq_nil_iff.mpr ?_
    intro x h
    obtain ⟨_,f⟩ := held.names (all h)
    simp [Bindings.lookup,f]
  rw [Inputs.missing,none]
  rfl

theorem Satisfies.after (held : Satisfies a keys) (h : mergeBindings a b = some c) :
    Satisfies c keys :=
  fun x kind m => (held x kind m).left h

theorem Satisfies.outputs (held : Satisfies a keys) (enough : covers r keys) :
    CoverRight r a := by
  intro entry m
  have present := List.contains_iff_mem.mp (List.all_eq_true.mp enough entry m)
  obtain ⟨v,f,k⟩ := held _ _ present
  exact ⟨v,by simp [Bindings.lookup,f],k⟩

/-- A column of the completed tuple either repeated a prior binding or
gave one to the extension. The seed can already include earlier columns. -/
theorem columns {xs : List String} {ts : List Pattern}
    (hit : b ∈ matchRelationArgs a (xs.map .fvar) ts) :
    ∀ x ∈ xs, Supplied a x none ∨ Supplied b x none := by
  induction xs generalizing ts a b with
  | nil => simp
  | cons x xs ih =>
    cases ts with
    | nil => simp [matchRelationArgs] at hit
    | cons t ts =>
      rw [List.map_cons,matchRelationArgs,List.mem_flatMap] at hit
      obtain ⟨head,seen,tail⟩ := hit
      cases join : mergeBindings a head with
      | none => rw [join] at tail; cases tail
      | some mid =>
        rw [join] at tail
        obtain ⟨rest,later,finish⟩ := List.mem_filterMap.mp tail
        rw [matchRelationArgument] at seen
        cases found : a.find? (·.1 == x) with
        | none =>
          simp only [Bindings.lookup,found,Option.map_none,List.mem_singleton] at seen
          subst head
          simp [mergeBindings,found] at join
          subst mid
          intro y present
          rcases List.mem_cons.mp present with rfl | m
          · exact .inr ((show Supplied [(y,t)] y none from ⟨t,by simp,by simp⟩).left finish)
          rcases ih later y m with ⟨v,loc,_⟩ | last
          · rw [List.find?_cons] at loc
            split at loc
            · next eq =>
              have same : x = y := by simpa using eq
              subst x
              exact .inr ((show Supplied [(y,t)] y none from ⟨t,by simp,by simp⟩).left finish)
            · exact .inl ⟨v,loc,by simp⟩
          · exact .inr (last.right finish)
        | some p =>
          obtain ⟨y,u⟩ := p
          have same : y = x := by simpa using List.find?_some found
          subst y
          simp only [Bindings.lookup,found,Option.map_some] at seen
          split at seen <;> simp only [List.mem_singleton,List.not_mem_nil] at seen
          subst head
          have start : a = mid := Option.some.inj join
          subst mid
          intro z present
          rcases List.mem_cons.mp present with rfl | m
          · exact .inl ⟨_,found,by simp⟩
          exact (ih later z m).imp_right fun last => last.right finish

theorem Satisfies.query {env : RelationEnv} {l : LanguageDef.Source} {n : String} {xs : List String}
    (held : Satisfies a keys) (hit : b ∈ relationQueryStep env l a n (xs.map .fvar)) :
    Satisfies b (keys ++ offered xs) := by
  obtain ⟨ts,_,extension,selected,join⟩ := by
    simpa only [relationQueryStep,List.mem_flatMap,List.mem_filterMap] using hit
  intro x kind m
  rcases List.mem_append.mp m with old | new
  · exact held.after join x kind old
  obtain ⟨y,present,eq⟩ := List.mem_map.mp new
  cases eq
  exact (columns selected x present).elim (fun h => h.left join) (fun h => h.right join)

theorem Satisfies.member {x : String} {v : Pattern} (held : Satisfies a keys) :
    Satisfies (bindParameter a x v) ((x,none) :: keys.filter (fun k => k.1 != x)) := by
  intro y kind m
  rcases List.mem_cons.mp m with eq | later
  · cases eq
    exact ⟨v,by simp [bindParameter],by simp⟩
  obtain ⟨h,other⟩ := List.mem_filter.mp later
  obtain ⟨w,loc,k⟩ := held y kind h
  have diff : x ≠ y := Ne.symm (bne_iff_ne.mp other)
  exact ⟨w,by simp [find?_bindParameter,Ne.symm diff,loc],k⟩

#print axioms Satisfies.query

end Mettapedia.OSLF.MeTTaIL.ReferenceStep.BindingSupply
