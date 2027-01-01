module

public import Mettapedia.OSLF.MeTTaIL.MatchedOccurrences

/-!
# A linear pattern never asks for equality of captures

If each parameter occurs once, the reader still decides whether an
occurrence can be moved to its binding site. The test on *repeated*
values, however, cannot affect a single answer, its position in the
list, or the choice of a collection remainder.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.Match.LinearReading

open Syntax

private theorem fresh (eq : Pattern → Pattern → Bool) (a b : Bindings)
    (ok : (a.map Prod.fst ++ b.map Prod.fst).Nodup) :
    mergeBindingsWith eq a b = some (b.reverse ++ a) := by
  induction b generalizing a with
  | nil => rfl
  | cons v b ih =>
    obtain ⟨x,t⟩ := v
    have nd : (x :: (a.map Prod.fst ++ b.map Prod.fst)).Nodup := List.perm_middle.nodup_iff.mp ok
    have absent : a.find? (·.1 == x) = none := by
      apply List.find?_eq_none.mpr
      intro entry present
      simp only [beq_iff_eq]
      intro same
      apply (List.nodup_cons.mp nd).1
      rw [← same]
      exact List.mem_append_left _ (List.mem_map_of_mem present)
    simp only [mergeBindingsWith, List.foldlM_cons, absent, Option.bind_eq_bind, Option.bind_some,
      List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih ((x,t)::a) nd

/-- Each answer has exactly the declared keys. The two listings
agree as ordered lists, including duplicate choices. -/
structure Same (names : List String) (xs ys : List Bindings) : Prop where
  agree : xs = ys
  keys : ∀ bs ∈ ys, (bs.map Prod.fst).Perm names

theorem Same.nil {names} : Same names [] [] := ⟨rfl, by simp⟩
theorem Same.unit : Same [] [[]] [[]] := ⟨rfl, by simp⟩

theorem Same.flat {α : Type} {xs : List α} {f g : α → List Bindings} {names : List String}
    (h : ∀ x ∈ xs, Same names (f x) (g x)) : Same names (xs.flatMap f) (xs.flatMap g) := by
  refine ⟨List.flatMap_congr fun x m => (h x m).agree,?_⟩
  intro b mem
  obtain ⟨x,m,k⟩ := List.mem_flatMap.mp mem
  exact (h x m).keys b k

variable (P Q : Pattern → Pattern → Bool)

private theorem join {a b c d : List Bindings} {xs ys} (ok : (xs ++ ys).Nodup)
    (left : Same xs a b) (right : Same ys c d) :
    Same (xs ++ ys) (a.flatMap fun x => c.filterMap (mergeBindingsWith P x))
      (b.flatMap fun x => d.filterMap (mergeBindingsWith Q x)) := by
  rw [left.agree, right.agree]
  apply Same.flat
  intro x m
  have ready y (n : y ∈ d) := ((left.keys x m).append (right.keys y n)).nodup_iff.mpr ok
  refine ⟨List.filterMap_congr ?_,?_⟩
  · intro y n
    exact (fresh P x y (ready y n)).trans (fresh Q x y (ready y n)).symm
  · intro z member
    obtain ⟨y,n,joined⟩ := List.mem_filterMap.mp member
    cases Option.some.inj ((fresh Q x y (ready y n)).symm.trans joined)
    rw [List.map_append, List.map_reverse]
    exact (((List.reverse_perm _).trans (right.keys y n)).append
      (left.keys x m)).trans List.perm_append_comm

variable (ρ : OccurrenceReading)

private theorem read (x : String) (path : List Nat) (d : Nat) (v : Pattern) :
    Same [x] (readBinding ρ x path d v) (readBinding ρ x path d v) := by
  unfold readBinding
  cases ρ x path d v with
  | none => exact Same.nil
  | some t => exact ⟨rfl,by simp⟩

private theorem residual {a b : List Bindings} {xs : List String} {x : String}
    (ok : (xs ++ [x]).Nodup) (left : Same xs a b) (v : Option Pattern) :
    Same (xs ++ [x]) (a.filterMap fun bs => v.bind fun t => mergeBindingsWith P bs [(x,t)])
      (b.filterMap fun bs => v.bind fun t => mergeBindingsWith Q bs [(x,t)]) := by
  rw [left.agree]
  cases v with
  | none => simp; exact Same.nil
  | some t =>
    have ready bs (m : bs ∈ b) := ((left.keys bs m).append (List.Perm.refl [x])).nodup_iff.mpr ok
    refine ⟨List.filterMap_congr ?_,?_⟩
    · intro bs m
      exact (fresh P bs [(x,t)] (ready bs m)).trans (fresh Q bs [(x,t)] (ready bs m)).symm
    · intro out member
      obtain ⟨bs,m,joined⟩ := List.mem_filterMap.mp member
      cases Option.some.inj ((fresh Q bs [(x,t)] (ready bs m)).symm.trans joined)
      exact ((List.Perm.refl [x]).append (left.keys bs m)).trans List.perm_append_comm

mutual
theorem term (path : List Nat) (d : Nat) : ∀ (p t : Pattern), p.freeFvarNames.Nodup →
    Same p.freeFvarNames (matchPatternReading P ρ path d p t)
      (matchPatternReading Q ρ path d p t)
  | .fvar x,t,_ => read ρ x path d t
  | .bvar i,t,_ => by
    cases t <;> simp only [matchPatternReading] <;> try exact Same.nil
    split
    · exact Same.unit
    · exact Same.nil
  | .apply op ps,t,h => by
    cases t <;> simp only [matchPatternReading] <;> try exact Same.nil
    split
    · exact ordered path d 0 ps _ h
    · exact Same.nil
  | .lambda _ p,t,h => by
    cases t <;> simp only [matchPatternReading] <;> try exact Same.nil
    exact term _ _ p _ h
  | .multiLambda _ _ p,t,h => by
    cases t <;> simp only [matchPatternReading] <;> try exact Same.nil
    split
    · exact term _ _ p _ h
    · exact Same.nil
  | .subst p q,t,h => by
    cases t <;> simp only [matchPatternReading] <;> try exact Same.nil
    rw [Pattern.freeFvarNames] at h
    exact join P Q h (term _ _ p _ h.of_append_left) (term _ _ q _ h.of_append_right)
  | .collection k ps tail,t,h => by
    cases t <;> simp only [matchPatternReading] <;> try exact Same.nil
    rename_i kind ts _
    rw [Pattern.freeFvarNames] at h
    split
    · split
      · cases tail with
        | none =>
          simp only [Pattern.freeFvarNames,Option.toList_none,List.append_nil] at h ⊢
          exact ordered path d 0 ps _ h
        | some x => exact residual P Q (x := x) h (ordered path d 0 ps _ h.of_append_left) _
      · exact unordered path d 0 ps _ _ _ h
    · exact Same.nil
termination_by structural p _ _ => p

theorem ordered (path : List Nat) (d i : Nat) : ∀ (ps ts : List Pattern), (Pattern.freeFvarNamesList ps).Nodup →
    Same (Pattern.freeFvarNamesList ps) (matchArgsReading P ρ path d i ps ts)
      (matchArgsReading Q ρ path d i ps ts)
  | [],[],_ => Same.unit
  | [],_::_,_ | _::_,[],_ => Same.nil
  | p::ps,t::ts,h => by
    simp only [Pattern.freeFvarNamesList,matchArgsReading] at h ⊢
    exact join P Q h (term _ d p t h.of_append_left)
      (ordered path d (i+1) ps ts h.of_append_right)
termination_by structural ps _ _ => ps

theorem unordered (path : List Nat) (d i : Nat) :
    ∀ (ps : List Pattern) (tail : Option String) (k : CollType) (ts : List Pattern),
    (Pattern.freeFvarNamesList ps ++ tail.toList).Nodup →
    Same (Pattern.freeFvarNamesList ps ++ tail.toList) (matchBagReading P ρ path d i ps tail k ts)
      (matchBagReading Q ρ path d i ps tail k ts)
  | [],none,_,[],_ => Same.unit
  | [],none,_,_::_,_ => Same.nil
  | [],some x,k,ts,_ => read ρ x _ _ (.collection k ts none)
  | p::ps,tail,k,ts,h => by
    simp only [matchBagReading,Pattern.freeFvarNamesList,List.append_assoc] at h ⊢
    apply Same.flat
    rintro ⟨v,j⟩ _
    exact join P Q h (term _ d p v h.of_append_left)
      (unordered path d (i+1) ps tail k (ts.eraseIdx j) h.of_append_right)
termination_by structural ps _ _ _ _ => ps
end

#print axioms term

end Mettapedia.OSLF.MeTTaIL.Match.LinearReading

namespace Mettapedia.OSLF.MeTTaIL.ReferenceStep.MatchedOccurrences

open Syntax Match

/-- Two ways to justify literal comparison at a subject. Nonlinear
patterns may have repeated occurrences, so their subjects must present
any captured binders with canonical display metadata. -/
def Comparable (l : LanguageDef.Source) (s : Pattern) : Prop :=
  s.hasCanonicalBinderMetadata ∨ ∀ r ∈ l.rewrites, r.left.freeFvarNames.Nodup

theorem identical {r : RewriteRule} {s : Pattern} (simple : Fixed.Simple r)
    (test : s.hasCanonicalBinderMetadata ∨ r.left.freeFvarNames.Nodup) (i : Inputs) :
    i.matchLeft r s = matchRule r s := by
  cases i with
  | literal => rfl
  | schematic =>
    rcases test with clean | linear
    · exact Fixed.left simple clean
    rcases simple with ⟨raw,down⟩ | plain
    · rw [Fixed.kept raw down]
      exact (LinearReading.term Frame.agrees (· == ·) (ruleReading r) [] 0 _ s linear).agree
    · exact (Fixed.at_capture plain s .schematic).trans
        ((LinearReading.term Frame.agrees (· == ·) identityReading [] 0 r.left s linear).agree.trans
          (Fixed.at_capture plain s .literal).symm)

private theorem move {l : LanguageDef.Source} {env : Engine.RelationEnv} {s t : Pattern}
    {w : Witness} {input : Inputs} (output : Inputs)
    (direct : Direct l) (test : Comparable l s) (ok : input.StepValid env l s w t) :
    output.StepValid env l s w t := by
  cases ok with
  | @rule _ _ i r initial final ws found matched ps out =>
    have here := List.mem_of_getElem? found
    obtain ⟨empty,decl⟩ := direct r here
    rw [empty] at ps
    cases ps
    have same := identical (s := s) (r := r) (decl.imp_right And.left)
      (test.imp_right fun h => h r here)
    rw [same] at matched
    have sites : Fixed.SameDepths (captureSites r) (Inputs.schematic.sites r) := by
      intro x
      simp [captureSites, captureSitesOf, Inputs.sites, Inputs.sitesOf, dependencySites, empty]
    have ready : Fixed.CompleteRight r initial := by
      intro spec has
      rcases decl with ⟨none,_⟩ | ⟨plain, support, static⟩
      · rw [none] at has
        cases has
      · refine ⟨static _ has,fun _ => ?_⟩
        rw [matchRule_eq_matchPattern plain] at matched
        exact match_covers_right empty matched support
    refine .rule (final := initial) found (by rwa [same]) (by rw [empty]; exact .nil _) ?_
    cases input <;> cases output <;> simpa only [Fixed.reduct sites ready] using out

/-- Agreement preserves even the witness, including the selected index. -/
theorem witness_iff (env : Engine.RelationEnv) {l : LanguageDef.Source} {s t : Pattern} {w : Witness}
    (direct : Direct l) (test : Comparable l s) :
    Fixed.StepValid env l s w t ↔ StepValid env l s w t :=
  ⟨move .schematic direct test, move .literal direct test⟩

theorem at_subject (env : Engine.RelationEnv) {l : LanguageDef.Source} {s t : Pattern}
    (direct : Direct l) (test : Comparable l s) : Fixed.Step env l s t ↔ Step env l s t :=
  exists_congr fun _ => witness_iff env direct test

#print axioms witness_iff

end Mettapedia.OSLF.MeTTaIL.ReferenceStep.MatchedOccurrences
