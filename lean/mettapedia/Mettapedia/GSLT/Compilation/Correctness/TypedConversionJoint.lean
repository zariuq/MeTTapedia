module

public import Mettapedia.GSLT.Compilation.Correctness.TypedConversionSupport
import all Mettapedia.GSLT.Compilation.Correctness.ResolvedEquationJoint

/-! # Joint return trees for a fixed typed receipt

The judgment and conversion children belong to the exact ports recorded
in the receipt. The object checks can be replayed over that finite
record. Each other premise of the tree uses the ordinary joint
derivation system, so its availability may require further calls.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.Correctness.TypedConversion

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open ScopedEquationExecution (Orientation)
open DerivedContexts (OneHoleContext)
open JointDerivation (System)
open TypedOccurrences (Typing Sites)
open ConversionReads (Ports Firing generated)
open ResolvedEquations (Tables children_iff available_iff)

variable {Context Judgment Application Label : Type}
  (G : System Context Judgment Application Label) (γ : Context)
  (policy : Columns) (judge : Typing) (Γ : List TypeExpr) (s t : Pattern)

theorem joint_step_iff (S : Sites (G.language γ)) (direct : S.direct)
    (a b : TypeExpr) (x : Tree S.Site) :
    (∃ batch : (G.supply G.established γ).Batch,
      Step (source batch.provider S) policy judge batch.equalities Γ a b s t x) ↔
    let p := x.ports
    let w := Tree.witness (fun i => (S.index i).val) x
    Step (source (provider p) S) policy judge (generated p.equalities) Γ a b s t x ∧
      ∃ (root : ConversionReads.Root (G.language γ) s w t p)
        (links : G.Links γ p) (children : List (JudgmentCalls.Tree G.signature)),
        JudgmentCalls.returns G.layout (.contract γ s w t)
          (.node (.contract γ s w t) (.contraction root links) children) := by
  constructor
  · rintro ⟨batch,typed⟩
    obtain ⟨seen,again⟩ := supportStep x typed
    obtain ⟨⟨root⟩,_⟩ := Recorded.trace_iff.mp (runStep direct x typed)
    obtain ⟨links,proven⟩ := (available_iff G γ _).mp ⟨batch,seen⟩
    exact ⟨again _ _ (available_here _),root,links,
      (children_iff G (.contraction root links)).mpr proven⟩
  · rintro ⟨typed,root,links,children,run⟩
    have proven := (children_iff G (.contraction root links)).mp ⟨children,run⟩
    obtain ⟨batch,seen⟩ := (available_iff G γ _).mpr ⟨links,proven⟩
    exact ⟨batch,(supportStep x typed).2 _ _ seen⟩

namespace Law

variable {notationLanguage l : LanguageDef.Source} {R : TypedOccurrenceReader.Reading l}
  (B : Tables notationLanguage R) (installed : G.language γ = B.language)
  (i : Fin B.language.equations.length) (side : Orientation) (c : OneHoleContext)
  (d : ResolvedEquations.Use.Receipt) (gs : List (Tree B.rules.Site))

def Node : Prop :=
  let p := Tree.obligations gs
  let v := B.visit i
  Checked v side policy judge Γ s t d (provider p) B.rules (generated p.equalities) gs ∧
    ∃ (fire : Firing (G.language γ) Γ.length s t (v.compiled.atSide side) p)
      (links : G.Links γ p) (children : List (JudgmentCalls.Tree G.signature)),
      let rule := Tables.issue G γ B installed i side Γ.length c fire links
      ResolvedEquations.Use.receipt fire = d ∧ B.readSite rule.site = some (v.offer,side) ∧
        JudgmentCalls.returns G.layout (.equal γ (c.fill s) (c.fill t))
          (.node (.equal γ (c.fill s) (c.fill t)) rule children)

/-- The chosen guards determine the query occurrences and comparisons.
No existential replacement by a different branch with the same final
assignment is needed when forming the node. -/
theorem joint_iff :
    (∃ batch : (G.supply G.established γ).Batch,
      Source (B.visit i) side policy judge Γ s t d batch.provider B.rules batch.equalities gs) ↔
    Node G γ policy judge Γ s t B installed i side c d gs := by
  let p := Tree.obligations gs
  have localRun := firing_iff (B.visit i) side policy judge Γ s t d (provider p)
    B.rules (generated p.equalities) gs (fun _ => rfl)
  constructor
  · rintro ⟨batch,used⟩
    obtain ⟨localProof,ready⟩ := (finite_iff ..).mp used
    obtain ⟨fire,receipt,_,checked⟩ := localRun.mp localProof
    have chosen : ∃ f : Firing (G.language γ) Γ.length s t ((B.visit i).compiled.atSide side) p,
        ResolvedEquations.Use.receipt f = d := by
      rw [installed]
      exact ⟨fire,receipt⟩
    obtain ⟨f,same⟩ := chosen
    obtain ⟨links,valid⟩ := (available_iff G γ p).mp ⟨batch,by rw [installed]; exact ready⟩
    obtain ⟨children,ran⟩ :=
      (children_iff G (Tables.issue G γ B installed i side Γ.length c f links)).mpr valid
    exact ⟨checked,f,links,children,same,Tables.read_issue G γ B installed i side Γ.length c f links,ran⟩
  · rintro ⟨checked,fire,links,children,same,_,ran⟩
    have valid := (children_iff G (Tables.issue G γ B installed i side Γ.length c fire links)).mp
      ⟨children,ran⟩
    obtain ⟨batch,ready⟩ := (available_iff G γ p).mpr ⟨links,valid⟩
    have chosen : ∃ f : Firing B.language Γ.length s t ((B.visit i).compiled.atSide side) p,
        ResolvedEquations.Use.receipt f = d := by
      rw [← installed]
      exact ⟨fire,same⟩
    obtain ⟨f,receipt⟩ := chosen
    exact ⟨batch,(finite_iff ..).mpr ⟨localRun.mpr
      ⟨f,receipt,available_here p,checked⟩,by rw [installed] at ready; exact ready⟩⟩

theorem joint_replay (inspect : ResolvedEquations.Use.Check judge) :
    (∃ batch : (G.supply G.established γ).Batch, ∃ n,
      (replay (B.visit i) side policy Γ s t d batch.provider B.rules gs inspect
        (conditional batch.provider (G.language γ) [s,t])).run n = true) ↔
    Node G γ policy judge Γ s t B installed i side c d gs := by
  rw [← joint_iff]
  exact exists_congr fun _ => ResolvedEquations.Use.succeeds _

end Law

#print axioms joint_step_iff
#print axioms Law.joint_iff
#print axioms Law.joint_replay

end Mettapedia.GSLT.Compilation.Correctness.TypedConversion
