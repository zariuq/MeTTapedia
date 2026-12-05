import Mettapedia.GSLT.Compilation.EvaluationClosedPremiseInstallation
import Mathlib.Data.List.Forall2

/-! # Every nested child proof survives a successful root wrapper

The generated row has one additional variable for the continuation. A child
match may extend the store on either side of that variable. Projection of
the actual two scans preserves order, repeated occurrences, child evidence
and the value of the continuation.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ClosedPremises.Installation
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match MatchSpec
open Mettapedia.OSLF.MeTTaIL.GeneralFirstOrderProjection (FirstOrder raw_matching_names_recursive)
open Mettapedia.OSLF.MeTTaIL.Substitution (freeVars)
open Mettapedia.OSLF.Framework.PredFiniteSufficient (lookupOrFvar applyBindings_eq_of_agree_isMatchCorrect)
open EvaluationMachineLowering
open EvaluationPremiseMachine (Request Clause Answers replies resume)
open EvaluationStructuralValues (NativeTable.layout)
open private wrap fill_wrap from Mettapedia.GSLT.Compilation.EvaluationClosedPremiseInstallation
open private names_eq Arm.outcome from Mettapedia.GSLT.Compilation.EvaluationClosedPremiseJoins

private inductive Extra (k : String) (outer : Pattern) : Bindings → Bindings → Prop where
  | start (b : Bindings) : Extra k outer b ((k,outer)::b)
  | cons {x v b c} (diff : x ≠ k) (rest : Extra k outer b c) : Extra k outer ((x,v)::b) ((x,v)::c)

private theorem Extra.find {k outer b c} (e : Extra k outer b c) (x : String) (apart : k ≠ x) :
    c.find? (·.1 == x) = b.find? (·.1 == x) := by
  induction e with
  | start => simp [apart]
  | cons _ _ ih => simp only [List.find?_cons]; rw [ih]

private theorem Extra.atK {k outer b c} (e : Extra k outer b c) : lookupOrFvar c k = outer := by
  induction e with
  | start => simp [lookupOrFvar,applyBindings]
  | cons diff _ ih => simpa [lookupOrFvar,applyBindings,diff] using ih

private theorem Extra.lookup {k outer b c} (e : Extra k outer b c) (x : String) (apart : k ≠ x) :
    lookupOrFvar c x = lookupOrFvar b x := by simp only [lookupOrFvar,applyBindings,e.find x apart]

private theorem Extra.value {k outer b c} (e : Extra k outer b c) (t : Pattern) (fo : FirstOrder t)
    (fresh : k ∉ freeVars t) : applyBindings c t = applyBindings b t :=
  applyBindings_eq_of_agree_isMatchCorrect fo.isMatchCorrect (fun x mem => e.lookup x (fun eq => fresh (eq ▸ mem)))

private theorem Extra.merge {k outer b c} (e : Extra k outer b c) (addition : Bindings)
    (apart : ∀ entry ∈ addition, entry.1 ≠ k) :
    Option.Rel (Extra k outer) (mergeBindings b addition) (mergeBindings c addition) := by
  induction addition generalizing b c with
  | nil => exact .some e
  | cons entry rest ih =>
    obtain ⟨x,v⟩ := entry
    have diff : x ≠ k := apart _ List.mem_cons_self
    have tail := fun z h => apart z (List.mem_cons_of_mem _ h)
    simp only [mergeBindings,List.foldlM_cons,e.find x diff.symm]
    cases found : b.find? (·.1 == x) with
    | none => exact ih (.cons diff e) tail
    | some row =>
      obtain ⟨_,u⟩ := row
      by_cases same : u = v
      · subst v; simpa [mergeBindings] using ih e tail
      · simp [same]

private theorem onList {α β γ : Type} {R : β → γ → Prop} (xs : List α) (f : α → List β) (g : α → List γ)
    (one : ∀ x ∈ xs, List.Forall₂ R (f x) (g x)) : List.Forall₂ R (xs.flatMap f) (xs.flatMap g) := by
  induction xs with
  | nil => exact .nil
  | cons hd tl ih => exact List.rel_append (one _ List.mem_cons_self) (ih (fun x m => one x (List.mem_cons_of_mem _ m)))

private def child : Witness → Option Witness
  | .premiseStep w .. => some w
  | _ => none

private theorem reply_order {k outer b c} (e : Extra k outer b c) (q : Request) (call : Pattern → Answers)
    (input : k ≠ q.input) (fresh : k ∉ q.target.freeFvarNames) :
    List.Forall₂ (fun (x y : Witness × Bindings) => child x.1 = child y.1 ∧ Extra k outer x.2 y.2)
      (replies call b q) (replies call c q) := by
  unfold replies
  rw [show applyBindings c (.fvar q.input) = applyBindings b (.fvar q.input) from e.lookup _ input]
  apply onList
  intro entry _
  have valid (m) (mem : m ∈ matchPattern q.target entry.2) : ∀ z ∈ m, Prod.fst z ≠ k := by
    intro z hz eq
    exact fresh ((raw_matching_names_recursive (matchPattern_sound mem) k).mp (eq ▸ List.mem_map_of_mem hz))
  generalize matchPattern q.target entry.2 = ms at valid ⊢
  induction ms with
  | nil => exact .nil
  | cons m ms ih =>
    have merged := e.merge m (valid _ List.mem_cons_self)
    have tail := ih (fun z hz => valid z (List.mem_cons_of_mem _ hz))
    change List.Forall₂ _ ((m::ms).filterMap _) ((m::ms).filterMap _)
    simp only [List.filterMap_cons]
    cases hb : mergeBindings b m <;> cases hc : mergeBindings c m <;> rw [hb,hc] at merged <;> cases merged with
    | none => exact tail
    | some ext => exact .cons ⟨rfl,ext⟩ tail

private theorem resume_order {k outer b c} (e : Extra k outer b c) (qs : List Request) (call : Pattern → Answers)
    (fresh : ∀ q ∈ qs, k ≠ q.input ∧ k ∉ q.target.freeFvarNames) :
    List.Forall₂ (fun (x y : List Witness × Bindings) => x.1.filterMap child = y.1.filterMap child ∧ Extra k outer x.2 y.2)
      (resume call b qs) (resume call c qs) := by
  induction qs generalizing b c with
  | nil => exact .cons ⟨rfl,e⟩ .nil
  | cons q qs ih =>
    have one := fresh q List.mem_cons_self
    refine List.rel_flatMap (reply_order e q call one.1 one.2) ?_
    intro x y paired
    refine List.rel_map ?_ (ih paired.2 (fun z hz => fresh z (List.mem_cons_of_mem _ hz)))
    intro u v rest
    change (x.1 :: u.1).filterMap child = (y.1 :: v.1).filterMap child ∧ _
    exact ⟨by simp only [List.filterMap_cons,paired.1,rest.1],rest.2⟩

/-- Child witnesses retain even the recursive matches and intermediate
bindings in the original guest. Only the outer wrapper's private binding
is omitted from the observer. -/
def childReceipt : Witness × Pattern → List Witness × Pattern
  | (.rule _ _ ps,v) => (ps.filterMap child,v)
  | (_,v) => ([],v)

theorem Hit.ordered {stage sort a w k} (h : Hit stage sort a w k) (call : Pattern → Answers)
    (guest physical : Nat) (t outer : Pattern) :
    ((Clause.mk w.rule w.qs).fire physical call (.apply stage [t,outer])).map childReceipt =
      ((Clause.mk a.rule a.qs).fire guest call t).map fun e =>
        ((childReceipt e).1,Pattern.apply (NativeTable.layout.eval sort) [e.2,outer]) := by
  obtain ⟨_,qs,_,lhs,rhs,free,_⟩ := h
  simp only [List.mem_append,not_or] at free
  have leftFree : k ∉ a.rule.left.freeFvarNames := (names_eq a.firstOrder) ▸ free.1.1.1.1
  have children (q) (m : q ∈ a.qs) : k ≠ q.input ∧ k ∉ q.target.freeFvarNames :=
    ⟨fun eq => free.1.1.2 (eq ▸ List.mem_map_of_mem m), fun seen => free.1.2
      (List.mem_flatMap.mpr ⟨q,m,(names_eq (a.targets q m)) ▸ seen⟩)⟩
  simp only [Clause.fire,matchRule_eq_matchPattern w.capture,matchRule_eq_matchPattern a.capture,lhs,wrap,
    ScopedContraction.match_outer stage a.rule.left t outer k leftFree,qs,List.flatMap_map,List.map_flatMap]
  apply List.flatMap_congr
  intro b _
  have related := resume_order (Extra.start (k := k) (outer := outer) b) a.qs call children
  induction related with
  | nil => rfl
  | @cons x y xs ys pair _ ih =>
    obtain ⟨proof,env⟩ := x
    obtain ⟨otherProof,env'⟩ := y
    obtain ⟨log,extra⟩ := pair
    simp only [List.filterMap_cons,a.outcome,w.outcome,Option.map_some,Option.elim_some,List.map_cons,childReceipt]
    congr 1
    · change (otherProof.filterMap child,applyBindings env' w.rule.right) = _
      rw [rhs,fill_wrap,extra.atK,extra.value a.rule.right a.resultFO free.1.1.1.2,log]
    · exact ih

end Mettapedia.GSLT.Compilation.ClosedPremises.Installation
