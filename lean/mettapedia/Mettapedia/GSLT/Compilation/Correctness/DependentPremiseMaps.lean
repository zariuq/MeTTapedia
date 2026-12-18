module

public import Mettapedia.GSLT.Compilation.Correctness.DependentRuleMaps

/-!
# Transport under hypothetical premises

The first component of a premise is its sequence of formation checks.
Different target telescopes can add or remove checks. The second
component is its ordered list of requests. A direct interpretation
preserves the latter exactly, including repeated calls. Names written
on the two fresh binders need not coincide.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open FormationSensitive (ContextFormation)
open DependentFormation (Answers)

variable {ds ts : Signature} {n m : Nat} {L K : Language}

theorem valid_append {e : Entry} {xs ys : List Check} :
    Valid e (xs ++ ys) ↔ Valid e xs ∧ Valid e ys := by
  simp only [Valid,List.mem_append,or_imp,forall_and]

/-- Dependent fields can change the number of checks. The premises
themselves keep their order and the full context of each observation. -/
structure Carries (f : Templates L.judgments K.judgments)
    (source : Family L.judgments) (target : Family K.judgments) : Prop where
  valid : Valid L.entry source.checks → Valid K.entry target.checks
  calls : target.children = source.children.map f.request

namespace Carries

variable {f : Templates L.judgments K.judgments}
    {xs : Family L.judgments} {ys : Family K.judgments}

theorem before (h : Carries (L := L) (K := K) f xs ys)
    {p q : List Check} (ok : Valid L.entry p → Valid K.entry q) :
    Carries (L := L) (K := K) f ⟨p ++ xs.checks,xs.children⟩ ⟨q ++ ys.checks,ys.children⟩ :=
  ⟨fun test => valid_append.mpr (And.imp ok h.valid (valid_append.mp test)), h.calls⟩

theorem batch {α : Type} (indices : List α)
    {a : α → Family L.judgments} {b : α → Family K.judgments}
    (h : ∀ i, Carries (L := L) (K := K) f (a i) (b i)) :
    Carries (L := L) (K := K) f (Family.all (indices.map a)) (Family.all (indices.map b)) := by
  constructor
  · intro test c mem
    obtain ⟨_,i,hc⟩ := List.mem_flatMap.mp mem
    obtain ⟨j,seen,rfl⟩ := List.mem_map.mp i
    exact (h j).valid (fun z hz => test z (List.mem_flatMap.mpr
      ⟨a j,List.mem_map_of_mem seen,hz⟩)) c hc
  · simp only [Family.all,List.flatMap_map,List.map_flatMap,fun j => (h j).calls]

theorem indexed {k : Nat}
    {a : Fin k → Family L.judgments} {b : Fin k → Family K.judgments}
    (h : ∀ i, Carries (L := L) (K := K) f (a i) (b i)) :
    Carries (L := L) (K := K) f (Family.all (List.ofFn a)) (Family.all (List.ofFn b)) := by
  simpa only [List.finRange,List.map_ofFn,Function.comp_def] using batch (List.finRange k) h

end Carries

namespace Templates

variable (f : Templates ds ts)

/-- A target rule can instantiate its own schematic variables with
terms in the source rule's telescope. -/
def apply {k : Nat} (σ : Assignment m n) (τ : Assignment k m) : Assignment k n :=
  fun i => subst (f.arguments σ) (τ i)

theorem lift_apply {k : Nat} (σ : Assignment m n) (τ : Assignment k m) :
    f.apply (liftSub σ) (liftSub τ) = liftSub (f.apply σ τ) := by
  funext i
  unfold apply
  simp only [lift,liftSub_comp_apply]

theorem agrees {k : Nat} {τ : Assignment k m} {p : Call ds m} {q : Call ts k}
    (eq : f.call p = q.atSub τ) (σ : Assignment m n) :
    f.call (p.atSub σ) = q.atSub (f.apply σ τ) := by
  rw [atSub,eq]
  unfold apply
  simp only [Call.atSub,subst_comp]

def compares : {n k : Nat} → Assignment k n → Condition ds n → Condition ts k → Bool
  | _,_,τ,.claim a,.claim b => decide (f.call a = b.atSub τ)
  | _,_,τ,.fresh _ a k p,.fresh _ b l q =>
    if size : k = l then
      decide (a.mapConst f.names = subst τ b) &&
        (List.finRange k).all (fun i => compares (liftSub τ) (p i) (q (Fin.cast size i)))
    else false
  | _,_,τ,.assuming a k p,.assuming b l q =>
    if size : k = l then
      decide (f.call a = b.atSub τ) &&
        (List.finRange k).all (fun i => compares τ (p i) (q (Fin.cast size i)))
    else false
  | _,_,_,_,_ => false
termination_by structural _ _ _ p _ => p

end Templates

namespace Typed

variable {f : Templates L.judgments K.judgments} (h : Typed (L := L) (K := K) f)

include h

theorem scope {Γ : Context n} :
    Valid L.entry [.scope Γ] → Valid K.entry [.scope (Γ.mapConst f.names)] := by
  simp only [Valid,List.forall_mem_singleton,DependentFormation.answers_iff]
  exact fun seen => FormationSensitive.ContextFormation.mapConst h.constants seen

theorem condition {k : Nat} {τ : Assignment k m} {p : Condition L.judgments m}
    {q : Condition K.judgments k} (same : f.compares τ p q)
    (σ : Assignment m n) (Γ : Context n) (hs : List (Call L.judgments n)) :
    Carries (L := L) (K := K) f (openCondition p σ Γ hs)
      (openCondition q (f.apply σ τ) (Γ.mapConst f.names) (hs.map f.call)) := by
  induction p generalizing n k with
  | claim c =>
    cases q with
    | claim d =>
      have eq : f.call c = d.atSub τ := of_decide_eq_true same
      rw [openCondition,openCondition,← f.agrees eq σ]
      exact ⟨h.guards (q := ⟨_,Γ,hs,c.atSub σ⟩),rfl⟩
    | _ => cases same
  | fresh _ a width p ih =>
    cases q with
    | fresh _ b l q =>
      rw [Templates.compares] at same
      split at same
      case isFalse => contradiction
      rename_i eq
      subst l
      obtain ⟨typed,all⟩ := Bool.and_eq_true_iff.mp same
      have dom : (subst σ a).mapConst f.names = subst (f.apply σ τ) b := by
        rw [Tm.mapConst_subst,of_decide_eq_true typed,subst_comp]
        rfl
      have body := Carries.indexed (fun i =>
        ih i (q := q i) (τ := liftSub τ) (List.all_eq_true.mp all i (List.mem_finRange _))
          (liftSub σ) (Γ.snoc (subst σ a)) (hs.map Call.weaken))
      have mapped := body.before (h.scope (Γ := Γ.snoc (subst σ a)))
      simpa only [openCondition,Templates.lift_apply,Ctx.mapConst,dom,List.map_map,Function.comp_def,
        Templates.weaken,List.singleton_append] using mapped
    | _ => cases same
  | assuming c width p ih =>
    cases q with
    | assuming d l q =>
      rw [Templates.compares] at same
      split at same
      case isFalse => contradiction
      rename_i eq
      subst l
      obtain ⟨typed,all⟩ := Bool.and_eq_true_iff.mp same
      have mappedCall := f.agrees (of_decide_eq_true typed) σ
      have body := Carries.indexed (fun i =>
        ih i (q := q i) (τ := τ) (List.all_eq_true.mp all i (List.mem_finRange _))
          σ Γ (c.atSub σ :: hs))
      have mapped := body.before (h.requirements (q := c.atSub σ) (Γ := Γ))
      simpa only [openCondition,List.map_cons,mappedCall] using mapped
    | _ => cases same

end Typed

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments

#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Typed.condition
