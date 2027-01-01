module

public import Mettapedia.GSLT.Compilation.EvaluationGuardedRouteCoverage
public import Mettapedia.GSLT.Compilation.EvaluationCheckedGuestRules

/-! # Source subject reduction for constructor rules with child requests

The sorted input types each occurrence captured by the left side.
A premise input is a proper subterm of that input. Its sorted reply types
the variables in the premise target. The range check then supplies every
variable needed for the sorted right side.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ClosedPremises.SourceTyping
open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Mettapedia.OSLF.MeTTaIL.Substitution (freeVars)
open Mettapedia.OSLF.Framework.PredFiniteSufficient (lookupOrFvar)
open ConstructorEquality (Signature Object Objects sortedPattern sortedArgs)
open ConstructorEquality.Wire (signature)
open ConstructorEquality.Probe (sortOf)
open EvaluationPremiseMachine (run_iff)

private theorem applied (b : Bindings) (head : String) (ps : List Pattern) :
    applyBindings b (.apply head ps) = .apply head (ps.map (applyBindings b)) := by
  rw [applyBindings.eq_def]

private def TypedNames (sig : Signature) (sort : String → String) (b : Bindings) (names : List String) : Prop :=
  ∀ x ∈ names, Object sig (sort x) (lookupOrFvar b x)

private theorem names_append {sig sort b a c} :
    TypedNames sig sort b (a ++ c) ↔ TypedNames sig sort b a ∧ TypedNames sig sort b c := by
  simp only [TypedNames,List.mem_append]
  constructor
  · intro all
    exact ⟨fun x h => all x (Or.inl h),fun x h => all x (Or.inr h)⟩
  · rintro ⟨first,last⟩ x (head | tail)
    · exact first x head
    · exact last x tail

mutual
private theorem pattern_fill (sig : Signature) (sort : String → String) (b : Bindings) :
    ∀ (p : Pattern) {s : String}, sortedPattern sig sort s p = true →
      (Object sig s (applyBindings b p) ↔ TypedNames sig sort b (freeVars p))
  | .fvar x,_,typed => by
    obtain rfl : sort x = _ := eq_of_beq typed
    simp [TypedNames,freeVars,lookupOrFvar]
  | .apply h ps,s,typed => by
    cases decl : sig h with
    | none => simp [sortedPattern,decl] at typed
    | some row =>
      obtain ⟨head,ss⟩ := row
      obtain ⟨same,children⟩ : head = s ∧ sortedArgs sig sort ss ps = true := by
        simpa [sortedPattern,decl] using typed
      subst head
      rw [applied]
      have meaning : Object sig s (.apply h (ps.map (applyBindings b))) ↔
          Objects sig ss (ps.map (applyBindings b)) := by
        constructor
        · intro obj
          cases obj with
          | app earlier args =>
            have same := (Prod.mk.inj (Option.some.inj (earlier.symm.trans decl))).2
            exact same ▸ args
        · exact .app decl
      rw [meaning]
      simpa only [freeVars] using args_fill sig sort b ps children
  | .bvar _,_,hit | .lambda ..,_,hit | .multiLambda ..,_,hit | .subst ..,_,hit | .collection ..,_,hit =>
    by cases hit
private theorem args_fill (sig : Signature) (sort : String → String) (b : Bindings) :
    ∀ (ps : List Pattern) {ss : List String}, sortedArgs sig sort ss ps = true →
      (Objects sig ss (ps.map (applyBindings b)) ↔ TypedNames sig sort b (ps.flatMap freeVars))
  | [],[],_ => by simp [TypedNames]; exact .nil
  | p::ps,s::ss,typed => by
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp typed
    simp only [List.map_cons,List.flatMap_cons,names_append]
    rw [← pattern_fill sig sort b p head,← args_fill sig sort b ps tail]
    constructor
    · intro obj; cases obj; exact ⟨by assumption,by assumption⟩
    · rintro ⟨a,z⟩; exact .cons a z
  | [],_::_,h | _::_,[],h => by cases h
end

private theorem child_lt {x y : Pattern} (edge : Child x y) : sizeOf x < sizeOf y := by
  obtain ⟨head,xs,rfl,mem⟩ := edge
  have smaller := List.sizeOf_lt_of_mem mem
  simp_wf
  omega

private theorem below_lt {x y : Pattern} (path : Below x y) : sizeOf x < sizeOf y := by
  induction path with
  | single edge => exact child_lt edge
  | tail _ edge ih => exact ih.trans (child_lt edge)

private theorem arm_types {l : LanguageDef.Source} {a : Arm} {s : String} {t : Pattern} {b : Bindings}
    (row : sortedArm l a = true) (obj : Object (signature l) s t) (matched : applyBindings b a.rule.left = t) :
    sortedPattern (signature l) (sortOf a.rule) s a.rule.left = true ∧
      sortedPattern (signature l) (sortOf a.rule) s a.rule.right = true ∧
      ∀ q ∈ a.qs, sortedPattern (signature l) (sortOf a.rule) (sortOf a.rule q.input) q.target = true := by
  obtain ⟨h,xs,left⟩ := a.head
  have shape : Object (signature l) s (.apply h (xs.map (applyBindings b))) := by
    rw [←matched,left,applied] at obj
    exact obj
  cases shape with
  | app decl _ =>
    simp only [sortedArm,left,decl,Option.any_some] at row
    obtain ⟨patterns,requests⟩ := Bool.and_eq_true_iff.mp row
    obtain ⟨input,result⟩ := Bool.and_eq_true_iff.mp patterns
    exact ⟨by rwa [left],result,List.all_eq_true.mp requests⟩

mutual
private theorem canonical {sig s t} (obj : Object sig s t) : t.hasCanonicalBinderMetadata := by
  cases obj with
  | app _ fields => exact canonical_fields fields
private theorem canonical_fields {sig ss xs} (fields : Objects sig ss xs) :
    Pattern.hasCanonicalBinderMetadataList xs := by
  cases fields with
  | nil => rfl
  | cons head tail => exact Bool.and_eq_true_iff.mpr ⟨canonical head,canonical_fields tail⟩
end

/-- Every checked guest contraction preserves the sort determined by the
source signature, including answers reached through recursive requests. -/
theorem Checked.preserves {l : LanguageDef.Source} (rules : Checked l) (rel : Engine.RelationEnv)
    {s : String} {t v : Pattern} (obj : Object (signature l) s t) (step : Step rel l t v) :
    Object (signature l) s v := by
  induction nEq : sizeOf t using Nat.strongRecOn generalizing t v s with
  | ind n ih =>
    obtain ⟨a,member,b,matched,requests,output⟩ := (rules.program.derives_step rel t v (canonical obj)).mpr step
    obtain ⟨input,result,targets⟩ := arm_types (rules.sorted a member) obj matched
    have given := (pattern_fill (signature l) (sortOf a.rule) b a.rule.left input).mp (matched.symm ▸ obj)
    rw [←output,(pattern_fill (signature l) (sortOf a.rule) b a.rule.right result)]
    intro x used
    rcases List.mem_append.mp (a.ranged used) with left | premise
    · exact given x left
    · obtain ⟨q,needed,found⟩ := List.mem_flatMap.mp premise
      have small := below_lt (matched ▸ a.proper b needed)
      have typed : Object (signature l) (sortOf a.rule q.input) (applyBindings b q.target) :=
        ih _ (nEq ▸ small) (given q.input (a.moded q needed)) (requests q needed) rfl
      exact (pattern_fill (signature l) (sortOf a.rule) b q.target (targets q needed)).mp typed x found

/-- The program's roots preserve sorts under either root scan: an ordinary scan answers by the
admitted scanner, a captured scan by the reference enumeration of steps. -/
theorem Checked.roots {p : EvaluationLocalWords.Program} (rules : Checked p.presentation) :
    Reference.Frames.RootsPreserve p := by
  intro sort t w u obj occurrence
  change (w,u) ∈ p.source.roots.run t at occurrence
  apply rules.preserves .empty obj
  apply (rules.program.reading .empty (canonical obj)).mp
  cases scan : p.source.roots with
  | ordinary admitted =>
    rw [scan] at occurrence
    exact ⟨w,(run_iff p.presentation .empty admitted t u w).mp occurrence⟩
  | captured _ =>
    rw [scan] at occurrence
    exact ⟨w,stepValid_of_mem_stepsAt .empty p.presentation occurrence⟩

end Mettapedia.GSLT.Compilation.ClosedPremises.SourceTyping
