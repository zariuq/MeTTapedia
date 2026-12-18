module

public import Mettapedia.GSLT.Compilation.Correctness.StepNames

/-!
# Changing names in the assignments of a bound equation

The matcher first aligns the two trees, then solves all invertible
occurrences before checking the other occurrences. The action on
names commutes with both phases, even if a use before a binding
supplies no inverse of its own.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FreeNames

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep RuleBinding
open Mettapedia.GSLT.LanguageDef.Pattern (renameFVars)
open Substitution (freeVars)
open ScopedRuleMatching (Assignment assign assignWith bodies assignBody? extendBodies?)
open ContextualMatching (Test Site Choices both align ordered unordered invertible locate here check solve)

variable (σ : Equiv.Perm String)

def pair (p : String × ContextualValue) := (p.1,contextual σ p.2)
def assignment (bs : Assignment) : Assignment := bs.map (pair σ)
def slot (q : Site) : Site := {q with args := q.args.map (List.map (renameFVars σ))}
def operand (q : Test) : Test := (slot σ q.1, renameFVars σ q.2)
def options (xs : Choices) : Choices := xs.map (List.map (operand σ))

theorem get (bs : Assignment) (x : String) :
    ScopedRuleMatching.lookup (assignment σ bs) x =
      (ScopedRuleMatching.lookup bs x).map (contextual σ) := by
  simp only [ScopedRuleMatching.lookup,assignment,List.find?_map,Option.map_map]
  rfl

theorem payload (bs : Assignment) : bodies (assignment σ bs) = values σ (bodies bs) := by
  simp only [bodies,values,assignment,List.map_map]
  rfl

theorem bind {cmp : ContextualMatching.Compare}
    (stable : ∀ x a b, cmp x (renameFVars σ a) (renameFVars σ b) = cmp x a b)
    (bs : Assignment) (x : String) (v : ContextualValue) :
    assignWith cmp (assignment σ bs) x (contextual σ v) =
      (assignWith cmp bs x v).map (assignment σ) := by
  simp only [assignWith,get]
  cases ScopedRuleMatching.lookup bs x with
  | none => rfl
  | some w =>
    simp only [Option.map_some,contextual,stable]
    split <;> rfl

theorem binding (bs : Assignment) (x : String) (v : ContextualValue) :
    assign (assignment σ bs) x (contextual σ v) = (assign bs x v).map (assignment σ) :=
  by simpa only [ScopedRuleMatching.assignWith_literal] using
    bind σ (cmp := ScopedRuleMatching.literalBodyComparison) (fun _ _ _ => (injective σ).beq_eq) bs x v

theorem add (spec : RuleBindingSpec) (d : Nat) (bs : Assignment) (t : String × Pattern) :
    assignBody? spec d (assignment σ bs) (entry σ t) =
      (assignBody? spec d bs t).map (assignment σ) := by
  simp only [assignBody?,entry,scope,Option.bind_eq_bind,Option.map_bind,Function.comp_def]
  apply congrArg
  funext ds
  apply congrArg
  funext _
  exact binding σ bs t.1 ⟨ds,d,t.2⟩

theorem extend (spec : RuleBindingSpec) (d : Nat) (bs : Assignment) (final : Bindings) :
    extendBodies? spec d (assignment σ bs) (values σ final) =
      (extendBodies? spec d bs final).map (assignment σ) := by
  induction final generalizing bs with
  | nil => rfl
  | cons p tail ih =>
    unfold extendBodies? values at *
    simp only [List.map_cons,List.foldlM_cons,add,Option.bind_eq_bind,Option.bind_map,
      Option.map_bind,Function.comp_def,ih]

theorem branch (a b : Choices) : both (options σ a) (options σ b) = options σ (both a b) := by
  simp only [options,both,List.map_flatMap,List.flatMap_map,Function.comp_def,List.map_map,List.map_append]

variable {σ} {spec : RuleBindingSpec} (r : RewriteRule)

theorem Fixes.subject (ok : Fixes σ (spelling spec)) (x : String) (path : List Nat) (d : Nat) :
    slot σ (here r spec x path d) = here r spec x path d := by
  simp only [slot,ContextualMatching.here,locate]
  cases h : arguments? r spec x .left path with
  | none => rfl
  | some args => simp only [Option.map_some,ok.occurrence h]

mutual
theorem Fixes.align (ok : Fixes σ (spelling spec)) (path : List Nat) (d : Nat) :
    ∀ p t, align (here r spec) path d p (renameFVars σ t) =
      options σ (align (here r spec) path d p t)
  | .fvar x, t => by simp [ContextualMatching.align,options,operand,ok.subject r]
  | .bvar _, t => by cases t <;> simp [ContextualMatching.align,renameFVars,apply_ite,options]
  | .apply op ps, t => by
    cases t <;> simp only [ContextualMatching.align,renameFVars] <;> try rfl
    split
    · exact ok.ordered _ _ _ ps _
    · rfl
  | .lambda _ b, t => by
    cases t <;> simp only [ContextualMatching.align,renameFVars] <;> try rfl
    exact ok.align _ _ b _
  | .multiLambda _ _ b, t => by
    cases t <;> simp only [ContextualMatching.align,renameFVars] <;> try rfl
    split
    · exact ok.align _ _ b _
    · rfl
  | .subst b v, t => by
    cases t <;> simp only [ContextualMatching.align,renameFVars] <;> try rfl
    rw [ok.align _ _ b,ok.align _ _ v,branch]
  | .collection k ps rest, t => by
    cases t <;> simp only [ContextualMatching.align,renameFVars] <;> try rfl
    rename_i actual ts tail
    split
    · split
      · cases rest with
        | none => exact ok.ordered _ _ _ ps _
        | some x =>
          simp only [← List.map_take,← List.map_drop,ok.ordered _ _ _ ps]
          rw [← branch]
          simp [options,operand,ok.subject r,renameFVars]
      · exact ok.unordered path d 0 ps rest k _
    · rfl
termination_by structural p => p

theorem Fixes.ordered (ok : Fixes σ (spelling spec)) (path : List Nat) (d i : Nat) :
    ∀ ps ts : List Pattern,
    ordered (here r spec) path d i ps (ts.map (renameFVars σ)) =
      options σ (ordered (here r spec) path d i ps ts)
  | [], [] | [], _ :: _ | _ :: _, [] => rfl
  | p :: ps, t :: ts => by
    rw [List.map_cons,ContextualMatching.ordered,ContextualMatching.ordered,
      ok.align _ _ p,ok.ordered _ _ _ ps,branch]
termination_by structural ps => ps

theorem Fixes.unordered (ok : Fixes σ (spelling spec)) (path : List Nat) (d i : Nat) :
    ∀ ps rest k (ts : List Pattern),
      unordered (here r spec) path d i ps rest k (ts.map (renameFVars σ)) =
        options σ (unordered (here r spec) path d i ps rest k ts)
  | [], none, k, ts => by cases ts <;> rfl
  | [], some x, k, ts => by simp [ContextualMatching.unordered,options,operand,ok.subject r,renameFVars]
  | p :: ps, rest, k, ts => by
    rw [ContextualMatching.unordered,ContextualMatching.unordered,List.zipIdx_map,List.flatMap_map]
    unfold options
    rw [List.map_flatMap]
    apply List.flatMap_congr
    rintro ⟨v,j⟩ _
    dsimp only [Prod.map,id]
    rw [List.eraseIdx_map,ok.align _ _ p,ok.unordered _ _ _ ps,branch]
    rfl
termination_by structural ps => ps
end

variable (σ)

abbrev compare : ContextualMatching.Compare := fun _ => Frame.agrees

theorem inverted (q : Test) : invertible (operand σ q) = invertible q := by
  simp only [invertible,operand,slot,Option.any_map,spine]

theorem inspected (d : Nat) (bs : Assignment) (q : Test) :
    check compare d (assignment σ bs) (operand σ q) = check compare d bs q := by
  simp only [check,operand,slot,get]
  cases ScopedRuleMatching.lookup bs q.1.name <;> cases q.1.domains <;> cases q.1.args <;> try rfl
  simp only [Option.map_some,instantiate,Option.any_map,compare,agrees]
  rfl

theorem accepted (d : Nat) (bs : Assignment) (q : Test) :
    Test.action compare d (assignment σ bs) (operand σ q) =
      (Test.action compare d bs q).map (assignment σ) := by
  have stable : ∀ x a b, compare x (renameFVars σ a) (renameFVars σ b) = compare x a b :=
    fun _ => agrees σ
  simp only [Test.action,operand,slot,Option.bind_eq_bind,Option.bind_map,Option.map_bind,
    Function.comp_def,recover,bind σ stable]

theorem acceptedList (d : Nat) (bs : Assignment) (tests : List Test) :
    (tests.map (operand σ)).foldlM (Test.action compare d) (assignment σ bs) =
      (tests.foldlM (Test.action compare d) bs).map (assignment σ) := by
  induction tests generalizing bs with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.map_cons,List.foldlM_cons,Option.bind_eq_bind,accepted,Option.map_bind,Option.bind_map,
      Function.comp_def,ih]

theorem solved (d : Nat) (bs : Assignment) (tests : List Test) :
    solve compare d (assignment σ bs) (tests.map (operand σ)) =
      (solve compare d bs tests).map (assignment σ) := by
  simp only [solve,List.filter_map,Function.comp_def,inverted,acceptedList,Option.bind_eq_bind,
    Option.bind_map,Option.map_bind,List.all_map,inspected]
  rfl

variable {σ}

theorem Fixes.solutions (ok : Fixes σ (spelling spec)) (d : Nat) (s : Pattern) :
    ContextualMatching.solutions compare r spec d (renameFVars σ s) =
      (ContextualMatching.solutions compare r spec d s).map (assignment σ) := by
  have mapped := solved σ d []
  simp only [ContextualMatching.solutions,ok.align r,options,
    List.filterMap_map,List.map_filterMap,Function.comp_def]
  congr 1
  funext qs
  exact mapped qs

open ScopedPatterns (Template Annotate lowerAt build useValues)

abbrev resultAt : Annotate (String × List Nat × Nat) := fun x path d => (x,path,d)

def resultUsing (spec : RuleBindingSpec) (d : Nat) (bs : Assignment)
    (site : String × List Nat × Nat) : Option Pattern := do
  let value ← ScopedRuleMatching.lookup bs site.1
  let args ← arguments? r spec site.1 .right site.2.1
  instantiateValue? value d site.2.2 args

theorem orderedResult (spec : RuleBindingSpec) (d : Nat) (bs : Assignment) :
    build (useValues (resultUsing r spec d bs)) (lowerAt resultAt [] 0 r.right) =
      ScopedRuleMatching.reduct? r spec d bs :=
  ScopedPatterns.build_resolved r spec d resultAt (resultUsing r spec d bs) bs
    (fun _ _ _ => rfl) [] 0 r.right

theorem Fixes.right (ok : Fixes σ (spelling spec)) (d : Nat) (bs : Assignment)
    (rhs : Fixes σ (freeVars r.right)) :
    ScopedRuleMatching.reduct? r spec d (assignment σ bs) =
      (ScopedRuleMatching.reduct? r spec d bs).map (renameFVars σ) := by
  have use : Writes σ resultAt (useValues (resultUsing r spec d bs))
      (useValues (resultUsing r spec d (assignment σ bs))) := by
    apply writesResult
    intro x p depth
    simp only [resultUsing,get,Option.bind_eq_bind,Option.map_bind,Option.bind_map,
      Function.comp_def]
    apply congrArg
    funext v
    cases h : arguments? r spec x .right p with
    | none => rfl
    | some args =>
      have law := FreeNames.instantiate σ v d depth args
      rw [ok.occurrence h] at law
      exact law
  rw [← orderedResult,← orderedResult]
  exact use.form _ _ _ rhs

#print axioms Fixes.solutions
#print axioms Fixes.right

end Mettapedia.GSLT.Compilation.Correctness.FreeNames
