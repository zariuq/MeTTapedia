module

public import Mettapedia.GSLT.Compilation.Correctness.ResolvedEquationUsePorts
import all Mettapedia.GSLT.Compilation.Correctness.ResolvedEquationJoint

/-! # A typed equation node in the joint return tree

The equation occurrence and the substitution receipt are fixed before
asking for the children. The children must supply the actual reads of
that firing in the chosen caller. A guard containing a rewrite may
also submit a typed witness and the list of visited physical sites.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.Correctness.ResolvedEquations.Tables

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open DerivedContexts (OneHoleContext)
open ScopedEquationExecution (Orientation)
open JointDerivation (System)
open ConversionReads (Ports Firing)
open TypedOccurrences (Typing Sites)
open AuthoredStages.RuleObservations (sequence)

variable {notationLanguage l : LanguageDef.Source} {R : TypedOccurrenceReader.Reading l}
  (B : Tables notationLanguage R)

def rewriteVisit (i : Fin B.language.rewrites.length) : ResolvedCollections.Visit notationLanguage R :=
  B.rewrites.get ⟨i.val,by simpa [language] using i.isLt⟩

/-- Use the checked formation of the instruction at the physical
slot chosen by the witness. The source offer can be read back there. -/
def rules : Sites B.language where
  Site := Fin B.language.rewrites.length
  index := id
  formation i := (B.rewriteVisit i).result.formation

theorem rule_at (i : Fin B.language.rewrites.length) :
    B.rules.rule i = (B.rewriteVisit i).result.source ∧
      B.rewrites[i.val]? = some (B.rewriteVisit i) := by
  refine ⟨?_,List.getElem?_eq_getElem _⟩
  change B.language.rewrites.get i = _
  rw [List.get_eq_getElem]
  simp [language,rewriteVisit]

variable (i : Fin B.language.equations.length) (side : Orientation)
  (judge : Typing) (Γ : List TypeExpr) (s t : Pattern) (d : Use.Receipt)

theorem called_at {env ws ids}
    (ok : Use.Direct (B.visit i) side judge Γ s t d env B.rules ws ids) :
    (sequence ws).mapM (fun j => B.rewrites[j]?) = some (ids.map B.rewriteVisit) := by
  rw [← (Use.Direct.order (B.visit i) side judge Γ s t d env B.rules ws ids ok).1]
  suffices ∀ js : List (Fin B.language.rewrites.length),
      (js.map Fin.val).mapM (fun j => B.rewrites[j]?) = some (js.map B.rewriteVisit) from this ids
  intro js
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [List.map_cons,List.mapM_cons,(B.rule_at j).2,List.map_cons]
    simp only [Option.bind_eq_bind,Option.bind_some]
    rw [ih]
    rfl

variable {Context Judgment Application Label : Type}
  (G : System Context Judgment Application Label) (γ : Context)
  (installed : G.language γ = B.language) (c : OneHoleContext)

def Issued : Prop :=
  ∃ (p : Ports) (fire : Firing (G.language γ) Γ.length s t ((B.visit i).compiled.atSide side) p)
    (links : G.Links γ p) (children : List (JudgmentCalls.Tree G.signature)),
    let rule := issue G γ B installed i side Γ.length c fire links
    Use.receipt fire = d ∧ Use.Formed (B.visit i) side judge Γ s t (Use.receipt fire) ∧
    B.readSite rule.site = some ((B.visit i).offer,side) ∧
      JudgmentCalls.returns G.layout (.equal γ (c.fill s) (c.fill t))
        (.node (.equal γ (c.fill s) (c.fill t)) rule children)

/-- The receipt refines the ordinary joint correspondence. A different
valid assignment of the same equation would give a different node. -/
theorem typed_joint_iff :
    (∃ b : (G.supply G.established γ).Batch,
      Use.Instance (B.visit i) side judge Γ s t d b.provider (G.language γ) b.equalities) ↔
    B.Issued i side judge Γ s t d G γ installed c := by
  constructor
  · rintro ⟨batch,used⟩
    obtain ⟨p,fire,same,ready,typed⟩ := (Use.instance_iff ..).mp used
    obtain ⟨links,proven⟩ := (available_iff G γ p).mp ⟨batch,ready⟩
    obtain ⟨children,returned⟩ :=
      (children_iff G (issue G γ B installed i side Γ.length c fire links)).mpr proven
    exact ⟨p,fire,links,children,same,typed,
      read_issue G γ B installed i side Γ.length c fire links,returned⟩
  · rintro ⟨p,fire,links,children,same,typed,_,returned⟩
    have proven := (children_iff G (issue G γ B installed i side Γ.length c fire links)).mp
      ⟨children,returned⟩
    obtain ⟨batch,ready⟩ := (available_iff G γ p).mpr ⟨links,proven⟩
    exact ⟨batch,(Use.instance_iff ..).mpr ⟨p,fire,same,ready,typed⟩⟩

theorem joint_replay (inspect : Use.Check judge) :
    (∃ b : (G.supply G.established γ).Batch, ∃ n,
      (Use.replay (B.visit i) side inspect Γ s t d b.provider (G.language γ)).run n = true) ↔
    B.Issued i side judge Γ s t d G γ installed c := by
  rw [← typed_joint_iff]
  exact exists_congr fun _ => Use.succeeds _

theorem direct_joint (b : (G.supply G.established γ).Batch) (ws : List Witness) (ids : List B.rules.Site)
    (typed : Use.Direct (B.visit i) side judge Γ s t d b.provider B.rules ws ids) :
    B.Issued i side judge Γ s t d G γ installed c ∧
      (sequence ws).mapM (fun j => B.rewrites[j]?) = some (ids.map B.rewriteVisit) := by
  refine ⟨(typed_joint_iff ..).mp ⟨b,?_⟩,B.called_at _ _ _ _ _ _ _ typed⟩
  rw [installed]
  exact Use.Direct.conditional (B.visit i) side Γ s t d b.provider B.rules ws ids
    (fun _ => rfl) typed b.equalities

#print axioms called_at
#print axioms typed_joint_iff
#print axioms joint_replay
#print axioms direct_joint

end Mettapedia.GSLT.Compilation.Correctness.ResolvedEquations.Tables
