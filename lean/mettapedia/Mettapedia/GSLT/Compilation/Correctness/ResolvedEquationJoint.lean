module

public import Mettapedia.GSLT.Compilation.Correctness.ResolvedEquationConversion
public import Mettapedia.GSLT.Compilation.Correctness.JointDerivation
import Mettapedia.GSLT.Compilation.Correctness.DependentFormation

/-! # Equation choices in a joint return tree

The existing joint calculus records the instruction index and the
orientation in the returned node. The same index in the installed
table recovers its declaration, local constructor choices and sorts.
Every cited judgment and every conversion requested by a conditional
firing must itself have a derivation.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.Correctness.ResolvedEquations

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open DerivedContexts (OneHoleContext)
open ScopedEquationExecution (Orientation)
open JointDerivation (System Goal Site)
open ConversionReads (Ports Firing)

variable {Context Judgment Instance Label : Type}
  (G : System Context Judgment Instance Label) (γ : Context)

private theorem children_iff {q : Goal Context Judgment} (rule : G.Rule q) :
    (∃ children, JudgmentCalls.returns G.layout q (.node q rule children)) ↔
      ∀ sub ∈ rule.body, G.Valid sub := by
  refine (DependentFormation.answers_node G.layout (j := q) rule).trans ?_
  have proof (j : Goal Context Judgment) := (JudgmentCalls.answers_iff G.layout j).symm.trans (G.answers_iff j)
  constructor
  · intro all sub member
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp member
    exact (proof _).mp (all i)
  · intro all i
    exact (proof _).mpr (all _ (List.get_mem rule.body i))

private theorem available_iff (p : Ports) :
    (∃ b : (G.supply G.established γ).Batch, p.available b.provider (G.language γ) b.equalities) ↔
      ∃ links : G.Links γ p, ∀ q ∈ links.body, G.Valid q := by
  refine ((G.supply G.established γ).common p).symm.trans ?_
  rw [JointDerivation.System.links_iff]
  exact and_congr Iff.rfl (forall_congr' fun ab => forall_congr' fun _ =>
    (G.valid_at (.equal γ ab.1 ab.2)).symm)

namespace Tables

variable {notationLanguage l : LanguageDef.Source} {R : TypedOccurrenceReader.Reading l}
  (B : Tables notationLanguage R)

/-- An equation site carries a physical index. Its table entry gives
the original ordinal and the selections made at this visit. -/
def readSite : Site Label → Option (Offer notationLanguage R × Orientation)
  | .equation index side => B.equations[index]?.map fun v => (v.offer,side)
  | _ => none

variable (installed : G.language γ = B.language)
  (i : Fin B.language.equations.length) (side : Orientation) (depth : Nat)
  (c : OneHoleContext) {s t : Pattern} {p : Ports}

def issue (fire : Firing (G.language γ) depth s t ((B.visit i).compiled.atSide side) p)
    (links : G.Links γ p) : G.Rule (.equal γ (c.fill s) (c.fill t)) := by
  let slot : Fin (G.language γ).equations.length := ⟨i.val,by rw [installed]; exact i.isLt⟩
  have law : (G.language γ).equations.get slot = (B.visit i).law := by
    refine Eq.trans ?_ (B.equation_at i)
    simp only [slot,List.get_eq_getElem,installed]
  refine .equation (.declared c slot side depth ?_) links
  rw [law,← (B.visit i).atSide]
  exact fire

theorem read_issue (fire : Firing (G.language γ) depth s t ((B.visit i).compiled.atSide side) p)
    (links : G.Links γ p) :
    B.readSite (issue G γ B installed i side depth c fire links).site = some ((B.visit i).offer,side) := by
  change B.equations[i.val]?.map (fun v => (v.offer,side)) = _
  rw [B.visit_at i]
  rfl

/-- At the given position and orientation, a successful instance
under a finite supply of established judgments is exactly a possible
root of a joint return tree. Its children are the actual ports. -/
theorem joint_iff (s t : Pattern) :
    (∃ b : (G.supply G.established γ).Batch, EquationClosure.Instance .schematic b.provider
      (G.language γ) b.equalities (B.visit i).law side depth s t) ↔
    ∃ (p : Ports) (fire : Firing (G.language γ) depth s t ((B.visit i).compiled.atSide side) p)
      (links : G.Links γ p) (children : List (JudgmentCalls.Tree G.signature)),
      let rule := issue G γ B installed i side depth c fire links
      B.readSite rule.site = some ((B.visit i).offer,side) ∧
        JudgmentCalls.returns G.layout (.equal γ (c.fill s) (c.fill t))
          (.node (.equal γ (c.fill s) (c.fill t)) rule children) := by
  constructor
  · rintro ⟨batch,used⟩
    obtain ⟨p,⟨fire⟩,ready⟩ := ((B.visit i).ports_iff ..).mp used
    obtain ⟨links,proven⟩ := (available_iff G γ p).mp ⟨batch,ready⟩
    obtain ⟨children,returned⟩ := (children_iff G (issue G γ B installed i side depth c fire links)).mpr proven
    exact ⟨p,fire,links,children,read_issue G γ B installed i side depth c fire links,returned⟩
  · rintro ⟨p,fire,links,children,_,returned⟩
    have proven := (children_iff G (issue G γ B installed i side depth c fire links)).mp ⟨children,returned⟩
    obtain ⟨batch,ready⟩ := (available_iff G γ p).mpr ⟨links,proven⟩
    exact ⟨batch,((B.visit i).ports_iff ..).mpr ⟨p,⟨fire⟩,ready⟩⟩

end Tables

#print axioms Tables.read_issue
#print axioms Tables.joint_iff

end Mettapedia.GSLT.Compilation.Correctness.ResolvedEquations
