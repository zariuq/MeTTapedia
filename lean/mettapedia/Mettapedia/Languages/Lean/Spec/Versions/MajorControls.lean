module

public import Mettapedia.Languages.Lean.Spec.Versions.ContainerControls
public import Mettapedia.Languages.Lean.Spec.Versions.EvidenceFootprints
import all Init.Meta.Defs
import all Init.Data.Repr

/-!
# An auxiliary recursor whose major is an earlier family

The existing wrapper may offer projections and eta without offering
large elimination. The nested tree has large elimination in both trials.
Its declarations and all three computation rules have the same shape.
The difference is exactly which equations can be used after admission.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.MajorControls

open Layout Controls CheckControls HistoryControls Theory Features
open ContainerControls Core Recursors

def smallWrapper := wrap {dataRecord with large := false}
def mixed : List Event := [.family smallWrapper,.family (request inheritedFlags)]
def large := chain inheritedFlags

def smallTree : Request :=
  ⟨nested,false,some [plain,auxiliary plain dataRecord],data nested false,
    (List.range nested.ntypes).map ((declared plain).record nested false)⟩

def reversed : List Event := [.family wrapNew,.family smallTree]

set_option maxHeartbeats 2500000 in
theorem mixed_ok : replay AxiomPolicy.standard 60 Theory.empty [] mixed = true := by
  decide +kernel

set_option maxHeartbeats 2500000 in
theorem small_tree_ok : replay AxiomPolicy.standard 60 Theory.empty [] reversed = true := by
  decide +kernel

theorem no_rules :
    smallTree.recs.length = 2 ∧ smallTree.computations = [] ∧
    rulesAfter [] reversed = wrapNew.computations := by
  exact ⟨rfl,rfl,rfl⟩

def auxRule := (declared head).equation nested 2 1 ⟨`Wrap.mk,[],
  [⟨tree,tree,.succ .zero,.recursive [] 0 []⟩],[]⟩

theorem generated :
    (request inheritedFlags).tagged.map Prod.fst = [`Tree,`Tree,`Wrap] ∧
    (request inheritedFlags).computations.length = 3 ∧
    (request inheritedFlags).computations[2]? = some auxRule ∧
    nested.recNameOf 1 = `Tree.rec_1 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem activated :
    (result Theory.empty large).equations auxRule ∧
    ¬ (result Theory.empty mixed).equations auxRule := by
  have yes := (from_empty nested_checked.1).2
  have no := (from_empty mixed_ok).2
  constructor
  · exact (Evidence.inspect_iff (d := .equation auxRule) (s := .safe) yes).mp (by decide +kernel)
  · intro active
    have inactive : Evidence.inspect (result Theory.empty mixed) (rulesAfter [] mixed) .safe
        (.equation auxRule) = false := by decide +kernel
    have observed := (Evidence.inspect_iff (d := .equation auxRule) (s := .safe) no).mpr active
    exact Bool.false_ne_true (inactive.symm.trans observed)

theorem earlier :
    (Theory.legacy .strictNeverZero Env.empty
      (fun df => df ∈ Block.blockEqns nested false)).equations auxRule := by
  rw [Theory.legacy_equations]
  change auxRule ∈ _ :: _ :: auxRule :: _
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

def wrappedLeaf := (Expr.const `Wrap.mk [.succ .zero]).appN [tree,leaf]

def auxCall : Expr :=
  let noIndex := Expr.lam tree tree
  let nestedIndex := Expr.lam branch tree
  let go (A : Expr) := Expr.lam A (.lam tree (.bvar 0))
  (Expr.const `Tree.rec_1 [.succ .zero]).appN [noIndex,nestedIndex,leaf,go branch,go tree,wrappedLeaf]

set_option maxHeartbeats 2500000 in
theorem auxiliary_large :
    Derives (result Theory.empty large) 0 .safe [] auxCall leaf tree := by
  apply Core.typed (fuel := 64) (from_empty nested_checked.1).2.laws
  decide +kernel

set_option maxHeartbeats 2500000 in
theorem mixed_leaf :
    Derives (result Theory.empty mixed) 0 .safe [] (descend leaf) leaf tree := by
  apply Core.typed (fuel := 64) (from_empty mixed_ok).2.laws
  decide +kernel

def refuses (expr : Expr) : Bool :=
  let t := result Theory.empty mixed
  (Check.checkRes false t.guard t.visible (rulesAfter [] mixed) [] 0 .safe 64 [] expr leaf tree).isNo

set_option maxHeartbeats 2500000 in
/-- Both comparisons give a definite operational refusal. In particular
the blocked auxiliary call is still needed after the outer node reduces. -/
theorem mixed_refusals : refuses auxCall = true ∧ refuses (descend subject) = true := by
  decide +kernel

end Mettapedia.Languages.Lean.Spec.Revision.MajorControls
