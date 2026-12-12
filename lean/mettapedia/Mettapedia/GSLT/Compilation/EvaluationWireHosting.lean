module

public import Mettapedia.GSLT.Compilation.EvaluationWireDemand
public import Mettapedia.GSLT.Compilation.Hosting.EvaluationContexts.Licence

/-! # The contextual evaluation law on packed storage

An addressed contraction checks both permission to descend and readiness
of the redex. The policy traversal consumes raw storage ports; the local
rule consumes the guest term it finds. The read and the published value are
on the same encoded occurrence. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationWirePaths
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open RulePositions (Policy probe ContextStep context_exact)
open EvaluationMetagraphValues (tree term_tree tree_injective)
open Hosting.EvaluationContexts (licence probe_tree context_iff_lowered)
open Control (Declaration TermView)
open PositionedEvaluation (reaction)

private theorem inspected (m : Policy) (s r : Pattern) (p : Path) :
    inspect m .object (wire s) (route p) = some (wire r) ↔ probe m (tree s) p = some (tree r) := by
  rw [inspect_route]
  constructor
  · intro h
    obtain ⟨v,read,encoded⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r',rfl⟩ := probe_tree m p s v read
    obtain rfl : r' = r := wire_injective (by simpa only [term_tree,Option.map_some,Option.some.injEq] using encoded)
    exact read
  · intro h; simp only [h,Option.bind_some,term_tree,Option.map_some]

def Admitted (d : Declaration TermView.ofPattern) (root : Pattern → Pattern → Prop) (s : Tree) (raw : Path) (v : Tree) : Prop :=
  ∃ p r u, parseRoute none raw = some p ∧ inspect (licence d) .object s raw = some (wire r) ∧
    d.Ready r ∧ root r u ∧ publish s p (wire u) = some v

theorem at_address (d : Declaration TermView.ofPattern) (root : Pattern → Pattern → Prop)
    (s : Pattern) (raw : Path) (dest : Tree) :
    Admitted d root (wire s) raw dest ↔ ∃ p v, raw = route p ∧
      ContextStep (licence d) (reaction d root) (tree s) p (tree v) ∧ dest = wire v := by
  constructor
  · rintro ⟨p,r,u,parsed,checked,ready,fired,made⟩
    obtain rfl := (parse_route_iff raw p).mp parsed
    obtain ⟨v,put,rfl⟩ := Option.map_eq_some_iff.mp (by simpa only [publish_exact] using made)
    have edit := (replace_exact ..).mp (by rw [EvaluationObjectPorts.tree_put,put]; rfl)
    exact ⟨p,v,rfl,(context_exact ..).mpr ⟨tree r,tree u,(inspected ..).mp checked,⟨r,u,rfl,rfl,ready,fired⟩,edit⟩,rfl⟩
  · rintro ⟨p,v,rfl,step,rfl⟩
    obtain ⟨_,_,read,⟨r,u,rfl,rfl,ready,fired⟩,edit⟩ := (context_exact ..).mp step
    have put := (replace_exact ..).mpr edit
    rw [EvaluationObjectPorts.tree_put] at put
    obtain ⟨t,installed,same⟩ := Option.map_eq_some_iff.mp put
    obtain rfl := tree_injective same
    exact ⟨p,r,u,parse_route p,(inspected ..).mpr read,ready,fired,by rw [publish_exact,installed]; rfl⟩

/-- All source options remain available, and every admitted physical
address and result read back to a source contraction. -/
theorem hosting (d : Declaration TermView.ofPattern) (root : Pattern → Pattern → Prop) (s : Pattern) (dest : Tree) :
    (∃ raw, Admitted d root (wire s) raw dest) ↔ ∃ t, d.Lowered root s t ∧ wire t = dest := by
  constructor
  · rintro ⟨a,ok⟩
    obtain ⟨p,v,_,fired,rfl⟩ := (at_address ..).mp ok
    obtain ⟨t,step,same⟩ := (context_iff_lowered d root s _).mp ⟨p,fired⟩
    exact ⟨t,step,congrArg wire (tree_injective same)⟩
  · rintro ⟨t,step,rfl⟩
    obtain ⟨p,fire⟩ := (context_iff_lowered d root s (tree t)).mpr ⟨t,step,rfl⟩
    exact ⟨route p,(at_address ..).mpr ⟨p,t,rfl,fire,rfl⟩⟩

end Mettapedia.GSLT.Compilation.EvaluationWirePaths
