module

public import Mettapedia.Languages.Lean.Spec.Versions.ReplayControls
import all Init.Meta.Defs
import all Init.Data.Repr

/-!
# A revised container with a different recursor arity

The polymorphic single-field wrapper has a large recursor with the
declared permissions. The old inference chose a small one. A nested
declaration may use the installed wrapper, including its projection
permission, without manufacturing the small recursor.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.ContainerControls

open Layout Controls CheckControls HistoryControls Theory Features

theorem present {r : Request} (yes : initial r = true) (safe : r.isUnsafe = false) :
    Available (admitted r) .safe r.d := by
  unfold initial Core.checkBlock at yes
  have check := (Bool.and_eq_true_iff.mp yes).1
  have built := Core.family_sound (eqL := []) (fun _ m => nomatch m) check
  exact built.available Theory.init (first yes).valid safe .safe

theorem wrapper : Available (admitted wrapNew) .safe wrapDecl :=
  present full rfl

theorem original_misses :
    ¬ Block.InEnvOf (admitted wrapNew).visible (admitted wrapNew).equations .safe wrapDecl := by
  intro old
  have item : (wrapDecl.recNameOf 0,wrapDecl.recUvars,wrapDecl.recType 0) ∈ wrapDecl.recConstants :=
    List.mem_map.mpr ⟨0,List.mem_range.mpr (by decide),rfl⟩
  obtain ⟨ci,read,_,arity,_⟩ := old.1 _ (List.mem_append_right _ item)
  have observed : (admitted wrapNew).visible.lookup (wrapDecl.recNameOf 0) =
      some ((Recursors.declared dataRecord).record wrapDecl false 0) := by
    change (wrapNew.after Env.empty).hideProofs.lookup _ = _
    rw [Request.after,← Check.extendN_eq]
    rfl
  cases Option.some.inj (read.symm.trans observed)
  exact wrap_arity_changes arity

theorem smaller : Available (admitted natSmall) .safe natDecl ∧
    ¬ ∃ df, (admitted natSmall).equations df :=
  ⟨present natural.2 rfl,small_stuck.2⟩

def tree := Expr.const `Tree []
def asContainer : Container := ⟨`Wrap,[.succ .zero],[tree]⟩
def branch := Expr.app (.const `Wrap [.succ .zero]) tree
def outer : InductiveType :=
  ⟨`Tree,.sort (.succ .zero),[],.succ .zero,
    [⟨`Tree.leaf,[],[],[]⟩,⟨`Tree.node,[],[⟨branch,branch,.succ .zero,.recursive [] 1 []⟩],[]⟩],none⟩
def inner : InductiveType :=
  ⟨`Tree.aux,.sort (.succ .zero),[],.succ .zero,
    [⟨`Wrap.mk,[],[⟨tree,tree,.succ .zero,.recursive [] 0 []⟩],[]⟩],some asContainer⟩
def nested : InductDecl := ⟨0,[],[outer,inner]⟩
def head : Features := { plain with large := true }
def inheritedFlags := auxiliary head dataRecord

theorem container_in :
    Block.ContainerIn (Available (admitted wrapNew) .safe) asContainer [`Wrap.mk] := by
  refine ⟨wrapDecl,0,wrapDecl.types[0]'(by decide),wrapper,by decide,?_⟩
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

def request (flags : Features) : Request :=
  ⟨nested,false,some [head,flags],data nested false,
    (List.range nested.ntypes).map ((Recursors.declared head).record nested false)⟩

theorem inherited_choices :
    (request inheritedFlags).inheritedB (admitted wrapNew).index = true ∧
    (request dataRecord).inheritedB (admitted wrapNew).index = false ∧
    (request head).inheritedB (admitted wrapNew).index = false ∧
    (request inheritedFlags).inheritedB Theory.empty.index = false ∧
    inheritedFlags.projections = true ∧ inheritedFlags.eta = false := by decide +kernel

theorem exact_flag_check :
    (request inheritedFlags).agrees .v438 = true ∧
    (request head).agrees .v438 = true ∧
    (request head).inheritedB (admitted wrapNew).index = false := by
  rw [Request.agrees_iff,Request.agrees_iff]
  refine ⟨⟨rfl,head,[inheritedFlags],rfl,?_,rfl⟩,⟨rfl,head,[head],rfl,?_,rfl⟩,inherited_choices.2.2.1⟩
  all_goals exact decideBlock_iff.mp (by decide +kernel)


open Core

def prior := result Theory.empty [.family wrapNew]
def addedHeaders := insert prior (Block.typeInfos nested false)
def earlierRules := wrapNew.computations

set_option maxHeartbeats 1500000 in
theorem stages_checked :
    stages prior addedHeaders earlierRules .safe [wrapNew] 60 nested = true ∧
    stages prior addedHeaders earlierRules .safe [] 60 nested = false ∧
    stages prior addedHeaders [] .safe [wrapNew] 60 nested = false := by decide +kernel

theorem rules_known : ∀ df ∈ earlierRules, prior.equations df := by
  change ∀ df ∈ earlierRules, (Event.next Theory.empty (.family wrapNew)).equations df
  rw [Event.next_eq]
  exact initial_laws full

theorem staged :
    Nested.Staged (typedJ false prior.guard prior.visible prior.equations .safe)
      (Available prior .safe)
      (typedJ false addedHeaders.guard addedHeaders.visible prior.equations .safe) nested :=
  stages_sound rules_known stages_checked.1


def chain (f : Features) : List Event := [.family wrapNew,.family (request f)]

set_option maxHeartbeats 2500000 in
theorem nested_checked :
    replay AxiomPolicy.standard 60 Theory.empty [] (chain inheritedFlags) = true ∧
    replay AxiomPolicy.standard 60 Theory.empty [] (chain head) = false := by decide +kernel

theorem extended :
    History AxiomPolicy.standard (result Theory.empty (chain inheritedFlags)) :=
  (from_empty nested_checked.1).1


def leaf := Expr.const `Tree.leaf []

def subject : Expr :=
  let wrapped := (Expr.const `Wrap.mk [.succ .zero]).appN [tree,leaf]
  Expr.app (.const `Tree.node []) wrapped

/-- Each recursive branch returns its induction hypothesis. Computing
at the node therefore needs the auxiliary recursor at the wrapper and
the main recursor again at the leaf. -/
def descend (arg : Expr) : Expr :=
  let noIndex := Expr.lam tree tree
  let nestedIndex := Expr.lam branch tree
  let go (A : Expr) := Expr.lam A (.lam tree (.bvar 0))
  (Expr.const `Tree.rec [.succ .zero]).appN [noIndex,nestedIndex,leaf,go branch,go tree,arg]

set_option maxHeartbeats 2500000 in
theorem nested_computation :
    Derives (result Theory.empty (chain inheritedFlags)) 0 .safe [] (descend subject) leaf tree := by
  apply Core.typed (fuel := 64) (from_empty nested_checked.1).2.laws
  decide +kernel


set_option maxHeartbeats 2500000 in
/-- Removing the auxiliary computation rule leaves the same records
and the other two Tree rules. This search explicitly refuses the
comparison. It makes no claim about logical non-derivability. -/
theorem missing_auxiliary :
    let t := result Theory.empty (chain inheritedFlags)
    let eqs := (request inheritedFlags).computations.take 2 ++ wrapNew.computations
    (Check.checkRes false t.guard t.visible eqs [] 0 .safe 64 [] (descend subject) leaf tree).isNo =
      true := by decide +kernel

end Mettapedia.Languages.Lean.Spec.Revision.ContainerControls
