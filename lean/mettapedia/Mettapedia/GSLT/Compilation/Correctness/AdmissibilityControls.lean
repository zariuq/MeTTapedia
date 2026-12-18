module

public import Mettapedia.GSLT.Compilation.Correctness.OpenInferences

/-!
# Why closed admissibility does not compose

The rule “from ok(c), conclude ok(d)” is admissible in the empty
presentation because the premise cannot be proved there. Extending
that presentation by a proof of ok(c) destroys admissibility. A proof
from the actual hypothesis would have survived the extension.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.TheoryMaps.Controls.Admissibility

open Mettapedia.OSLF.Binding.ContextualFamily (Judgment generator)
open Hosting.Premises (ContextualInference)
open IndCompilation (OpenProof open_iff carried)
open Collapse

def implication : ContextualInference (S := src) judgeArity :=
  ⟨closed,[okJ cT],okJ dT⟩

def conditional : Presentation (S := src) judgeArity := ⟨Unit, fun _ => implication⟩

def empty : Presentation (S := src) judgeArity := ⟨Empty, Empty.elim⟩

theorem admissible : Admissible empty implication := by
  intro B σ proof
  have yes := proof _ (List.mem_singleton_self _)
  have no {k : Judgment judgeArity B} (h : empty.Holds k) : False := by
    cases h with
    | rule i _ _ => cases i
  exact (no yes).elim

theorem destroyed : ¬ Admissible source implication := by
  intro yes
  apply ok_d_underived
  exact yes closed (generator closed.arity) fun p member => by
    obtain rfl := List.mem_singleton.mp member
    exact ok_c_derived

def first : TheoryMap conditional empty :=
  ⟨JudgmentMap.ident (S := src) judgeArity,fun _ => by rw [JudgmentMap.inference_ident]; exact admissible⟩

def second : TheoryMap empty source :=
  ⟨JudgmentMap.ident (S := src) judgeArity,fun i => nomatch i⟩

theorem no_composite :
    ¬ ∃ m : TheoryMap conditional source,
      m.toJudgmentMap = first.toJudgmentMap.comp second.toJudgmentMap := by
  rintro ⟨m,eq⟩
  have image := m.admissible ()
  rw [eq,show first.toJudgmentMap = JudgmentMap.ident (S := src) judgeArity from rfl,
    JudgmentMap.ident_comp,show second.toJudgmentMap = JudgmentMap.ident (S := src) judgeArity from rfl,
    JudgmentMap.inference_ident] at image
  exact destroyed image

/-- The extra premise is usable in an open proof, and its image must
still be usable when the target later grows. -/
theorem no_open_proof : ¬ OpenProof empty implication := by
  intro proof
  have later := carried (G := empty) (H := source)
    (JudgmentMap.ident (S := src) judgeArity) (fun i => nomatch i) proof
  rw [JudgmentMap.inference_ident] at later
  exact destroyed (open_iff.mp later).admissible

theorem survives :
    OpenProof empty ⟨closed,[okJ cT],okJ cT⟩ ∧
    OpenProof source ⟨closed,[okJ cT],okJ cT⟩ :=
  ⟨.hyp (List.mem_singleton_self _),.hyp (List.mem_singleton_self _)⟩

#print axioms no_composite
#print axioms no_open_proof

end Mettapedia.GSLT.Compilation.Correctness.TheoryMaps.Controls.Admissibility
