module

public import Mettapedia.GSLT.Compilation.Correctness.DependentPremiseMaps

/-!
# Checking direct interpretations of dependent rules

One target citation can instantiate each of its variables by an open
expression over the source telescope. The checker validates this
substitution and the whole premise tree, before any application to
particular arguments. The resulting interpretation therefore works
at later uses under binders, under assumptions and in larger proofs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation

variable {ds ts : Signature} {n m k : Nat} {L K : Language}

namespace Templates

def premises (f : Templates ds ts) (τ : Assignment k m) :
    List (Condition ds m) → List (Condition ts k) → Bool
  | [],[] => true
  | a :: xs,b :: ys => f.compares τ a b && premises f τ xs ys
  | _,_ => false

end Templates

theorem Typed.premises {f : Templates L.judgments K.judgments}
    (h : Typed (L := L) (K := K) f)
    {τ : Assignment k m} {ps : List (Condition L.judgments m)}
    {qs : List (Condition K.judgments k)} (same : f.premises τ ps qs)
    (σ : Assignment m n) (Γ : Context n) (hs : List (Call L.judgments n)) :
    Carries (L := L) (K := K) f (Family.all (ps.map (fun p => openCondition p σ Γ hs)))
      (Family.all (qs.map (fun q =>
        openCondition q (f.apply σ τ) (Γ.mapConst f.names) (hs.map f.call)))) := by
  induction ps generalizing qs with
  | nil =>
    cases qs with
    | nil => exact ⟨(by intro _ _ impossible; cases impossible),rfl⟩
    | cons => contradiction
  | cons p ps ih =>
    cases qs with
    | nil => contradiction
    | cons q qs =>
      rw [Templates.premises] at same
      obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp same
      have head := h.condition one σ Γ hs
      have tail := ih rest
      constructor
      · exact fun ok => valid_append.mpr (And.imp head.valid tail.valid (valid_append.mp ok))
      · simp only [Family.all,List.map_cons,List.flatMap_cons,List.map_append]
        exact congrArg₂ List.append head.calls tail.calls

/-- All indices select positions in the declared signatures. Each
component of the substitution has the number of free variables of
the source rule, irrespective of the target arity. -/
structure Image (L K : Language) (i : Index L) where
  position : Index K
  arguments : Assignment (atIndex K position).size (atIndex L i).size

namespace Image

variable {i : Index L} (d : Image L K i) (f : Templates L.judgments K.judgments)

def checks : List Check :=
  slots (atIndex K d.position).telescope ((atIndex L i).telescope.mapConst f.names) d.arguments

def compares : Bool :=
  let p := atIndex L i
  let q := atIndex K d.position
  decide (f.call p.conclusion = q.conclusion.atSub d.arguments) &&
    f.premises d.arguments p.premises q.premises

/-- Transfer a whole instance. Argument typing is composed by genuine
dependent substitution. The target children are an ordered map of
the original list, so no repeated request is identified. -/
theorem carries (h : Typed (L := L) (K := K) f)
    (valid : Valid K.entry (d.checks f)) (matched : d.compares f)
    (Γ : Context n) (hs : List (Call L.judgments n)) (σ : Assignment (atIndex L i).size n) :
    let src := instantiate (atIndex L i) Γ hs σ
    let dst := instantiate (atIndex K d.position) (Γ.mapConst f.names) (hs.map f.call) (f.apply σ d.arguments)
    f.request src.result = dst.result ∧
      Carries (L := L) (K := K) f src.obligations dst.obligations := by
  intro src dst
  obtain ⟨head,conditions⟩ := Bool.and_eq_true_iff.mp matched
  have conclusion : f.call (atIndex L i).conclusion = (atIndex K d.position).conclusion.atSub d.arguments :=
    of_decide_eq_true head
  have outputs : f.request src.result = dst.result := by
    simp only [src,dst,Templates.request,instantiate,f.agrees conclusion σ]
  have calls := h.premises conditions σ Γ hs
  refine ⟨outputs,?_,calls.calls⟩
  intro ok
  obtain ⟨steps,children⟩ := valid_append.mp ok
  obtain ⟨fields,guard⟩ := valid_append.mp steps
  obtain ⟨formed,typed⟩ := (slots_iff _ _ _ _).mp fields
  have registered := ((slots_iff _ _ _ _).mp valid).2
  have result := h.guards (q := src.result) guard
  rw [outputs] at result
  exact valid_append.mpr ⟨valid_append.mpr ⟨(slots_iff _ _ _ _).mpr
    ⟨formed.mapConst h.constants,typedSubstitution registered (typed.mapConst h.constants)⟩,
    result⟩,calls.valid children⟩

end Image

structure Direct (L K : Language) where
  templates : Templates L.judgments K.judgments
  image : (i : Index L) → Image L K i

namespace Direct

variable (d : Direct L K)

def checks : List Check :=
  (List.finRange L.instructions.length).flatMap fun i => (d.image i).checks d.templates

def compares : Bool :=
  (List.finRange L.instructions.length).all fun i => (d.image i).compares d.templates

theorem realizes (h : Typed (L := L) (K := K) d.templates)
    (valid : Valid K.entry d.checks) (matched : d.compares) :
    Realizes (L := L) (K := K) d.templates := by
  refine ⟨h,?_⟩
  intro i n Γ hs σ src ok
  let g := d.image i
  have present : Valid K.entry (g.checks d.templates) :=
    fun c mem => valid c (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,mem⟩)
  have same := List.all_eq_true.mp matched i (List.mem_finRange _)
  obtain ⟨output,carried⟩ := g.carries d.templates h present same Γ hs σ
  rw [output]
  refine .rule g.position _ _ _ (carried.valid ok) ?_
  intro q mem
  apply OpenProof.premise q
  · rw [← carried.calls]
    exact mem
  · exact fun c witness => carried.valid ok c (instance_covers _ _ _ _ q mem c witness)

structure Certificate where
  templates : Receipts (Templates.checks L K d.templates)
  instances : Receipts d.checks

def verify (h : Certificate d) :=
  Templates.verify L K d.templates h.templates && d.compares && replay K.entry d.checks h.instances

theorem verified (source : Formed L) {evidence : Certificate d} (ok : d.verify evidence) :
    Realizes (L := L) (K := K) d.templates := by
  obtain ⟨⟨t,c⟩,v⟩ := by simpa only [verify,Bool.and_eq_true] using ok
  exact d.realizes ((Templates.verify_iff L K d.templates source).mp ⟨_,t⟩)
    ((replay_iff _ _).mp ⟨_,v⟩) c

def check (fuel : Nat) : Bool :=
  match resolveChecks K.entry (Templates.checks L K d.templates) fuel,resolveChecks K.entry d.checks fuel with
  | some h,some g => d.verify ⟨h,g⟩
  | _,_ => false

theorem checked (source : Formed L) {fuel : Nat} (ok : d.check fuel) :
    Realizes (L := L) (K := K) d.templates := by
  unfold check at ok
  split at ok
  · exact d.verified source ok
  · contradiction

end Direct

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments

#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Direct.checked
