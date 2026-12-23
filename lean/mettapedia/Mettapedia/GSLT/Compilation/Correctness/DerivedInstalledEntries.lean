import Mettapedia.GSLT.Compilation.Correctness.CertifiedApplications
import Mettapedia.GSLT.Compilation.Correctness.DerivedOriginCounts

/-!
# Rule transport on the selected partition declarations

The comparison here includes the whole language of the direct
installation. Every installed observation uses the same declaration
for its source, its premise and the two receiving terms.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.EntryFirings

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open CertifiedStages.Partitions (statement)
open AuthoredStages AuthoredStages.Derived
open Control.OperatorTemplates (term substitution shift)
open Control.OperatorTemplates.Typing (signature carriers typed)
open LanguageDef.WellSorted (HasType)
open ContextSubstitution (substitute lift)

section

set_option maxHeartbeats 0
set_option maxRecDepth 85000

theorem installed (k : CollType) :
    (statement (owner k)).map AuthoredCompilation.Declaration.language = some (language k) := by
  cases k <;> kernel_reflexivity

end

/-- Existence of the whole rule image at a single declaration, with
the same proof occurrences for every selection in the specified fibre. -/
theorem selected (k : CollType) :
    ∃ d : AuthoredCompilation.Declaration, statement (owner k) = some d ∧
      ∀ r : Row k,
        StepValid .empty d.language r.source.call r.source.ask done ∧
        StepValid .empty d.language (r.image r.source.call) r.ask (r.image done)
          (declaredBoundaryPolicy .empty d.language) ∧
        StepValid .empty d.language (r.image r.source.expose) r.observe (r.image r.source.result) ∧
        r.transported = {r.descendant} := by
  obtain ⟨d,h,eq⟩ := Option.map_eq_some_iff.mp (installed k)
  refine ⟨d,h,fun r => ?_⟩
  obtain ⟨call,stop,_,_,left,right⟩ := equivariant r
  rw [eq,call,stop,left,right]
  exact ⟨(checkStep_eq_some_iff _ _ _).mp (accepted r.source).2.2,cutGive r,
    (checkStep_eq_some_iff _ _ _).mp (accepted r).1,r.exact_image⟩

theorem source_occurrences :
    let a : Row .hashBag := ⟨.original,false,by decide⟩
    let b : Row .hashBag := ⟨.original,true,by decide⟩
    a.call = b.call ∧ a.ask ≠ b.ask ∧
      checkStep .empty (language .hashBag) a.call a.ask = some done ∧
      checkStep .empty (language .hashBag) a.call b.ask = some done := by
  let a : Row .hashBag := ⟨.original,false,by decide⟩
  let b : Row .hashBag := ⟨.original,true,by decide⟩
  refine ⟨rfl,?_,(accepted a).2.2,(accepted b).2.2⟩
  intro eq
  have wrong : a.bindings = b.bindings := by
    exact (Witness.premiseStep.inj
      (List.cons.inj (Witness.rule.inj eq).2.2).1).2.2.1
  exact absurd wrong (by unfold a b; decide +kernel)

/-- Constructor checking and carrier checking are on the same installed
language that supplied the three actual rule occurrences. -/
theorem formation (k : CollType) (v : View) :
    signature (language k) (language k) (v.images k) ∧
    carriers (language k) (language k) (v.images k) := by
  cases k <;> cases v <;> decide +kernel

/-- Under any additional local binders the original context variables
are shifted exactly once. The receiver acts on the ambient assignment,
leaving the locally bound variables alone. -/
theorem typed_instance {k : CollType} (r : Row k) {n m : Nat} (σ : Context n m)
    (d : Nat) (t : Pattern) {F Γ T}
    (scopedAt : t.isWellScopedAt (n+d)) (input : HasType (language k) F Γ (under d t σ) T) :
    let actual := substitute (lift d (r.image ∘ σ.val)) (r.image t)
    (under d t σ).isWellScopedAt (m+d) ∧
      r.image (under d t σ) = actual ∧ HasType (language k) F Γ actual T := by
  have eq : r.image (under d t σ) = substitute (lift d (r.image ∘ σ.val)) (r.image t) := by
    unfold Row.image under
    rw [substitution]
    congr 1
    funext j
    simp only [Function.comp_apply,lift]
    split
    · rfl
    · exact shift _ _ _ _
  exact ⟨(local_binders d σ scopedAt).1,eq,eq ▸ typed (formation k r.view).1 input⟩

/-- A positive answer for each of two selected bag proofs survives
identification. The recorded origin count is two even though support
and the two resulting rule witnesses coincide. -/
theorem support :
    let a : Row .hashBag := ⟨.identify,false,by decide⟩
    let b : Row .hashBag := ⟨.identify,true,by decide⟩
    a.descendant ≠ b.descendant ∧ a.ask = b.ask ∧ a.observe = b.observe ∧
    (checkStep .empty (language .hashBag) a.call a.ask).isSome ∧
    (checkStep .empty (language .hashBag) b.call b.ask).isSome := by
  let a : Row .hashBag := ⟨.identify,false,by decide⟩
  let b : Row .hashBag := ⟨.identify,true,by decide⟩
  exact ⟨by decide +kernel,rfl,rfl,Option.isSome_iff_exists.mpr ⟨_,(accepted a).2.2⟩,
    Option.isSome_iff_exists.mpr ⟨_,(accepted b).2.2⟩⟩

#print axioms typed_instance
#print axioms support
#print axioms installed
#print axioms selected
#print axioms source_occurrences

end Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.EntryFirings
