module

public import Mettapedia.GSLT.Compilation.Correctness.DependentMapCheck

/-!
# Interpreting rules under their open premises

Each source instance needs a target derivation whose available leaves
are exactly the translated premise requests of that instance. A leaf
includes its ambient telescope and its whole list of local hypotheses.
Grafting these derivations composes interpretations. The preservation
theorem applies to open proofs and hence also to checked executions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Hosting.Premises.CallReturn (Evaluation)

variable {ds : Signature} {n m : Nat} {L K J : Language}

def Family.Covers (f : Family ds) :=
  ∀ q ∈ f.children, ∀ c ∈ q.guards, c ∈ f.checks

theorem Family.covers_all (xs : List (Family ds)) (h : ∀ f ∈ xs, f.Covers) :
    (Family.all xs).Covers := by
  intro q mem c member
  obtain ⟨f,inside,child⟩ := List.mem_flatMap.mp mem
  exact List.mem_flatMap.mpr ⟨f,inside,h _ inside q child c member⟩

theorem condition_covers (p : Condition ds m) (σ : Assignment m n)
    (Γ : Context n) (hs : List (Call ds n)) :
    (openCondition p σ Γ hs).Covers := by
  induction p generalizing n with
  | claim =>
    intro q mem
    rw [openCondition] at mem
    obtain rfl := List.mem_singleton.mp mem
    exact fun _ h => h
  | fresh _ _ _ _ ih =>
    rw [openCondition]
    intro q mem c member
    refine List.mem_cons_of_mem _ (Family.covers_all _ ?_ _ mem _ member)
    intro f fm
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp fm
    exact ih i _ _ _
  | assuming _ _ _ ih =>
    rw [openCondition]
    intro q mem c member
    refine List.mem_append_right _ (Family.covers_all _ ?_ _ mem _ member)
    intro f fm
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp fm
    exact ih i _ _ _

theorem instance_covers (r : Inference ds) (Γ : Context n)
    (hs : List (Call ds n)) (σ : Assignment r.size n) :
    (instantiate r Γ hs σ).obligations.Covers := by
  intro q mem c member
  refine List.mem_append_right _ (Family.covers_all _ ?_ _ mem _ member)
  intro f fm
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp fm
  exact condition_covers p _ _ _

namespace OpenProof

variable {P Q : Request L.judgments → Prop} {q : Request L.judgments}

theorem graft (proof : OpenProof L P q)
    (fill : ∀ r, P r → Valid L.entry r.guards → OpenProof L Q r) :
    OpenProof L Q q := by
  induction proof with
  | premise r mem ok => exact fill r mem ok
  | hypothesis Γ hs j mem ok => exact .hypothesis Γ hs j mem ok
  | rule i Γ hs σ ok _ ih => exact .rule i Γ hs σ ok ih

theorem root (proof : OpenProof L P q) : Valid L.entry q.guards := by
  cases proof with
  | premise _ _ checked => exact checked
  | hypothesis _ _ _ _ checked => exact checked
  | rule _ _ _ _ checked _ =>
    exact fun c mem => checked c (List.mem_append_left _ (List.mem_append_right _ mem))

end OpenProof

/-- An open interpretation, allowing derived rules. There is no
requirement that the target use the same number of inferences. -/
structure Realizes (f : Templates L.judgments K.judgments) : Prop extends Typed (L := L) (K := K) f where
  rule : ∀ (i : Index L) {k : Nat} (Γ : Context k) (hs : List (Call L.judgments k))
    (σ : Assignment (atIndex L i).size k),
    let inst := instantiate (atIndex L i) Γ hs σ
    Valid L.entry inst.obligations.checks →
      OpenProof K (· ∈ inst.obligations.children.map f.request) (f.request inst.result)

namespace Realizes

variable {f : Templates L.judgments K.judgments}

theorem transport (h : Realizes (L := L) (K := K) f)
    {P : Request L.judgments → Prop} {Q : Request K.judgments → Prop}
    {q : Request L.judgments} (proof : OpenProof L P q)
    (leaves : ∀ r, P r → Valid L.entry r.guards → OpenProof K Q (f.request r)) :
    OpenProof K Q (f.request q) := by
  induction proof with
  | premise r mem ok => exact leaves r mem ok
  | hypothesis Γ hs j mem checked =>
    exact .hypothesis _ _ _ (List.mem_map_of_mem mem) (h.toTyped.guards checked)
  | rule i Γ hs σ valid _ ih =>
    apply (h.rule i Γ hs σ valid).graft
    intro q mem _
    obtain ⟨p,inside,rfl⟩ := List.mem_map.mp mem
    exact ih p inside

theorem preserves (h : Realizes (L := L) (K := K) f) {q : Request L.judgments}
    (proof : Derives L q) : Derives K (f.request q) :=
  h.transport proof (fun _ no _ => no.elim)

theorem identity (L : Language) :
    Realizes (L := L) (K := L) (Templates.identity L.judgments) := by
  refine ⟨Typed.identity L,?_⟩
  intro i n Γ hs σ inst valid
  rw [Templates.identity_request]
  refine .rule i Γ hs σ valid ?_
  intro q mem
  have mapped := List.mem_map_of_mem (f := (Templates.identity L.judgments).request) mem
  rw [Templates.identity_request] at mapped
  exact .premise q mapped (fun c h => valid c (instance_covers _ _ _ _ q mem c h))

theorem compose {g : Templates K.judgments J.judgments}
    (a : Realizes (L := L) (K := K) f) (b : Realizes (L := K) (K := J) g) :
    Realizes (L := L) (K := J) (f.thenMap g) := by
  refine ⟨a.toTyped.compose b.toTyped,?_⟩
  intro i n Γ hs σ inst valid
  rw [Templates.composite_request]
  apply b.transport (a.rule i Γ hs σ valid)
  intro q mem ok
  obtain ⟨p,inside,rfl⟩ := List.mem_map.mp mem
  refine .premise _ ?_ (b.toTyped.guards ok)
  exact List.mem_map.mpr ⟨p,inside,f.composite_request g p⟩

theorem transfer (h : Realizes (L := L) (K := K) f) (formed : Formed K)
    {q : Request L.judgments} {signatureProof log}
    (ok : accept L q signatureProof log) :
    ∃ targetProof log', accept K (f.request q) targetProof log' :=
  (accept_iff K _).mpr ⟨formed,h.preserves ((accept_iff L q).mp ⟨_,_,ok⟩).2⟩

end Realizes

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments

#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Realizes.compose
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Realizes.transfer
