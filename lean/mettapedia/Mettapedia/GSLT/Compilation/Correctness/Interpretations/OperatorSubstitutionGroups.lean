module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.OperatorSubstitutionDisplay

/-!
# Grouped binders in displayed operators

An explicit block carries its width, even at zero. Its value is
the curried function given by the corresponding sequence of binders.
Opening a block retains the outer variables at their original indices.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.OperatorSubstitution

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.Control.OperatorTemplates (Rule build)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ContextSubstitution (lift substitute substituteList_eq_map)
open TelescopeAbstraction (BetaSteps)
open DependentJudgments

open SourceOperands (group)
open LanguageDef.ModuleSource.LbnfDecode (Decode)
open LanguageDef.ModuleSource.SortReadback (bind_ok)
open CoreReduction (wrapBinders)

variable {e : Entry} {T : Motion.Theory} {n k : Nat} {ρ : Names n} {v : Term n}
  {p q r : Pattern} {flag : Bool} {hints : Binders} {f : Option String → Option String}

/-- The binders visible to a surrounding block, with any change of
display hints made explicit. -/
def Lambdas (f : Option String → Option String) (p q : Pattern) : Prop :=
  ∀ (hs : Binders) u, p = hs.foldr Pattern.lambda u →
    ∃ t, q = (hs.map f).foldr Pattern.lambda t

theorem Lambdas.other (h : ∀ name u, p ≠ .lambda name u) : Lambdas f p q := by
  rintro (_|⟨a,hs⟩) u eq
  · exact ⟨q,rfl⟩
  · exact False.elim (h _ _ eq)

theorem Lambdas.bind (h : Lambdas f p q) (hint : Option String) :
    Lambdas f (.lambda hint p) (.lambda (f hint) q) := by
  intro hs u eq
  cases hs with
  | nil => exact ⟨_,rfl⟩
  | cons name hs =>
    obtain ⟨rfl,seen⟩ := Pattern.lambda.inj eq
    obtain ⟨t,ht⟩ := h hs u seen
    exact ⟨t,by rw [ht]; rfl⟩

private def layer (_ : Nat) (state : Pattern × List String) :
    Decode (ForInStep (Pattern × List String)) := do
  let .lambda name tail := state.1 | throw "too few abstractions for the group"
  return .yield (tail,name.toList ++ state.2)

private def finish (k : Nat) (state : Pattern × List String) : Decode Pattern := do
  unless state.2.isEmpty || state.2.length == k do throw "partially named group"
  return .multiLambda k state.2.reverse state.1

private theorem group_eq (p : Pattern) (k : Nat) :
    group k p = (forIn (List.range' 0 k) (p,[]) layer >>= finish k) := by
  simp only [group,Std.Legacy.Range.forIn_eq_forIn_range']
  have width : ([:k] : Std.Legacy.Range).size = k := by simp [Std.Legacy.Range.size]
  rw [width]
  refine congrArg (· >>= finish k) ?_
  apply congrArg (forIn (List.range' 0 k) (p,[]))
  funext i state
  obtain ⟨u,names⟩ := state
  cases u with
  | lambda hint => cases hint <;> rfl
  | _ => rfl

private theorem peel (steps : List Nat) {acc names : List String}
    (seen : forIn steps (p,acc) layer = .ok (r,names)) :
    ∃ hs : Binders, hs.length = steps.length ∧ p = hs.foldr Pattern.lambda r ∧
      ∀ t, forIn steps (hs.foldr Pattern.lambda t,acc) layer = .ok (t,names) := by
  induction steps generalizing p acc with
  | nil =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj seen)
    exact ⟨[],rfl,rfl,fun _ => rfl⟩
  | cons i steps ih =>
    cases p with
    | lambda hint u =>
      rw [List.forIn_cons] at seen
      change forIn steps (u,hint.toList ++ acc) layer = .ok (r,names) at seen
      obtain ⟨hs,size,rfl,again⟩ := ih seen
      refine ⟨hint :: hs,by simp [size],rfl,fun t => ?_⟩
      rw [List.forIn_cons]
      exact again t
    | _ => rw [List.forIn_cons] at seen; contradiction

private theorem grouped {result : Pattern} (seen : group k p = .ok result) :
    ∃ (hs : Binders) (names : List String) (body : Pattern),
      hs.length = k ∧ p = hs.foldr Pattern.lambda body ∧ result = .multiLambda k names body ∧
      ∀ t, group k (hs.foldr Pattern.lambda t) = .ok (.multiLambda k names t) := by
  rw [group_eq] at seen
  obtain ⟨⟨body,names⟩,loop,final⟩ := bind_ok seen
  obtain ⟨hs,size,first,again⟩ := peel _ loop
  simp only [List.length_range'] at size
  refine ⟨hs,names.reverse,body,size,first,?_,?_⟩
  · unfold finish at final
    split at final
    · exact (Except.ok.inj final).symm
    · contradiction
  · intro t
    rw [group_eq,again]
    change finish k (t,names) = _
    unfold finish at *
    split at final
    · rename_i passed
      rw [ite_eq_left passed]
      rfl
    · contradiction

private theorem indices (d : Denotes e ρ (hints.foldr Pattern.lambda p) v) :
    Denotes e ρ (wrapBinders hints.length p) v := by
  induction hints generalizing n with
  | nil => exact d
  | cons hint hints ih =>
    rw [List.foldr_cons] at d
    cases d with
    | bind body => exact .bind (ih body)

private theorem strip (d : Display T flag (hints.foldr Pattern.lambda p)) :
    Display T flag p := by
  induction hints with
  | nil => exact d
  | cons hint hints ih =>
    rw [List.foldr_cons] at d
    cases d with
    | bind body => exact ih body

theorem Lambdas.grouped (same : Lambdas id p q) (seen : group k p = .ok r)
    (meaning : Denotes e ρ q v) (supported : Display T flag q) :
    ∃ u, group k q = .ok u ∧ Lambdas id r u ∧ Denotes e ρ u v ∧ Display T flag u := by
  obtain ⟨hs,names,body,size,outer,rfl,again⟩ := OperatorSubstitution.grouped seen
  obtain ⟨t,ht⟩ := same hs body outer
  simp only [List.map_id_fun,id_eq] at ht
  subst q
  refine ⟨_,again t,.other (by simp),.block ?_,.block (strip supported)⟩
  rw [← size]
  exact indices meaning

/-- A surrounding group tests the same number of binders after
translation. Only the body can change. -/
theorem Lambdas.transfer (same : Lambdas id p q) (seen : group k p = .ok r) :
    ∃ u, group k q = .ok u ∧ Lambdas id r u ∧
      IndCompiler.Contextual.Blocks.width r = some k ∧
      IndCompiler.Contextual.Blocks.width u = some k := by
  obtain ⟨hs,names,body,_,outer,rfl,again⟩ := OperatorSubstitution.grouped seen
  obtain ⟨t,ht⟩ := same hs body outer
  simp only [List.map_id_fun,id_eq] at ht
  subst q
  exact ⟨_,again t,.other (by simp),rfl,rfl⟩

theorem group_wrap (k : Nat) (p : Pattern) :
    group k (wrapBinders k p) = .ok (.multiLambda k [] p) := by
  have peeled : ∀ i, forIn (List.range' i k) (wrapBinders k p,[]) layer = .ok (p,[]) := by
    induction k with
    | zero => intro i; rfl
    | succ k ih =>
      intro i
      rw [List.range'_succ,List.forIn_cons]
      exact ih (i+1)
  rw [group_eq,peeled]
  rfl

private theorem wrapped {k : Nat} :
    (List.replicate k none).foldr Pattern.lambda p = wrapBinders k p := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,wrapBinders,ih]

theorem Lambdas.wrapped (same : Lambdas (fun _ => none) (wrapBinders k p) q) :
    ∃ t, q = wrapBinders k t := by
  obtain ⟨t,ht⟩ := same (List.replicate k none) p OperatorSubstitution.wrapped.symm
  exact ⟨t,by simpa only [List.map_replicate,OperatorSubstitution.wrapped] using ht⟩

theorem emit_group (saved : Leaves) (k : Nat) (hints : List String)
    {p : Pattern} {a : Atom} (read : emit saved (wrapBinders k p) = .ok a) :
    emit saved (.multiLambda k hints p) = .ok (.expression [.symbol "@bind",.grounded (.int k),a]) := by
  let layer : Nat → Atom → Atom := fun _ x => .expression [.symbol "lam",x]
  have peelEmit : ∀ i, ∃ t, emit saved p = .ok t ∧ a = (List.range' i k).foldr layer t := by
    induction k generalizing a with
    | zero => exact fun _ => ⟨a,read,rfl⟩
    | succ k ih =>
      intro i
      rw [wrapBinders,emit] at read
      obtain ⟨u,next,eq⟩ := bind_ok read
      obtain ⟨t,first,rfl⟩ := ih next (i+1)
      refine ⟨t,first,?_⟩
      rw [List.range'_succ]
      exact (Except.ok.inj eq).symm
  obtain ⟨t,first,rfl⟩ := peelEmit 0
  rw [emit,first,List.range_eq_range']
  rfl

#print axioms Lambdas.grouped
#print axioms group_wrap

end Mettapedia.GSLT.Compilation.Correctness.OperatorSubstitution
