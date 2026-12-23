module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.RulePlans

/-!
# Interpreting rules under binders and local hypotheses

Transferring a premise changes both its formal arguments and its caller.
The transfer below works for every calling context. A fresh variable
weakens all previous hypotheses. A hypothetical premise extends that
list by a typed call. Combining transfers only requires a source for
each requested premise, so a receiver can drop, repeat and reorder them.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ConstantExpansion (expand expandCtx)
open DependentJudgments IndCompiler.Contextual
open Motion (Goal Query Branch Tasks Sequent)

theorem DependentJudgments.OpenAction.weaken {ds ts : DependentJudgments.Signature}
    {n : Nat} (f : OpenAction ds ts) (q : Call ds n) :
    f.call q.weaken = (f.call q).weaken := by
  unfold OpenAction.call Call.atSub Call.weaken OpenAction.arguments
  simp only [ConstantExpansion.expand_rename,rename_subst]

namespace FamilyReading.Receiving

variable {m n k : Nat} {A B : Program} {a : ActionOf A B}

/-- Read obligations at the actual parameters of the rule. In
particular, local assumptions may be made only after the parameters
have been supplied. -/
def Lifts (a : ActionOf A B) (D : Query A.root → Prop) (E : Query B.root → Prop)
    (p : Branch A.root.judgments m) (t : Branch B.root.judgments m) : Prop :=
  ∀ {n} (σ : Assignment m n) (Γ : Context n) hs,
    Tasks.Holds A.root.entry D (p σ Γ hs) →
    Tasks.Holds B.root.entry E
      (t (a.val.arguments σ) (expandCtx a.val.symbols Γ) (hs.map a.val.call))

/-- The path interpretation supplies positive images and retains the
source tests locally. At the receiver a premise needs a derivation. -/
abbrev Transfers (a : ActionOf A B) (p : Branch A.root.judgments m)
    (t : Branch B.root.judgments m) : Prop :=
  Lifts a (Known a (.any B)) (Motion.Established B) p t

namespace Transfers

theorem plainGoal {g : Goal A.root.judgments m} (kind : plain g) (ready : Supplies a g) :
    Transfers a (Motion.one g) (Motion.one (a.val.goal g)) := by
  intro n σ Γ hs h
  have given := h.2.2 _ List.mem_cons_self
  have known := plain_input kind ready given
  refine ⟨rfl,known.choose,?_⟩
  intro q hq
  obtain rfl := List.mem_singleton.mp hq
  exact known

theorem call (a : ActionOf A B) (q : Call A.root.judgments m) :
    Transfers a (Motion.one (.judgment q)) (Motion.one (.judgment (a.val.call q))) :=
  plainGoal (g := .judgment q) rfl (supplies_other (by intro x y h; cases h))

end Transfers

variable {D : Query A.root → Prop} {E : Query B.root → Prop}

namespace Lifts

/-- A local question used as a hypothesis of an open derivation. -/
theorem one (a : ActionOf A B) (E : Query B.root → Prop) (g : Goal A.root.judgments m) :
    Lifts a (fun x => E (a.val.sequent x)) E (Motion.one g) (Motion.one (a.val.goal g)) := by
  intro n σ Γ hs h
  have typed := a.property.sequent h.2.1
  have used := h.2.2 _ List.mem_cons_self
  simp only [OpenAction.sequent,a.val.goal_subst] at typed used
  refine ⟨rfl,typed,?_⟩
  intro q hq
  obtain rfl := List.mem_singleton.mp hq
  exact used

theorem fresh (t : Term m) {p : Branch A.root.judgments (m+1)}
    {q : Branch B.root.judgments (m+1)} (body : Lifts a D E p q) :
    Lifts a D E (Motion.fresh t p) (Motion.fresh (expand a.val.symbols t) q) := by
  intro n σ Γ hs given
  simp only [Motion.fresh,Tasks.Holds,Valid,List.forall_mem_cons] at given ⊢
  obtain ⟨done,⟨typed,tests⟩,proved⟩ := given
  have mapped := body (liftSub σ) (Γ.snoc (subst σ t)) (hs.map Call.weaken)
    ⟨done,tests,proved⟩
  have weak : (hs.map Call.weaken).map a.val.call = (hs.map a.val.call).map Call.weaken := by
    simp only [List.map_map,Function.comp_def,a.val.weaken]
  rw [a.val.lift,expandCtx,ConstantExpansion.expand_subst,weak] at mapped
  refine ⟨mapped.1,⟨?_,mapped.2.1⟩,mapped.2.2⟩
  simp only [Check.answer,DependentFormation.answers_iff] at typed ⊢
  have extended := a.property.constants.context typed
  rw [expandCtx,ConstantExpansion.expand_subst] at extended
  exact extended

theorem assuming (t : Call A.root.judgments m) {p : Branch A.root.judgments m}
    {q : Branch B.root.judgments m} (body : Lifts a D E p q) :
    Lifts a D E (Motion.assuming t p) (Motion.assuming (a.val.call t) q) := by
  intro n σ Γ hs given
  simp only [Motion.assuming,Tasks.Holds] at given ⊢
  obtain ⟨done,typed,proved⟩ := given
  obtain ⟨fact,tests⟩ := List.forall_mem_append.mp typed
  have mapped := body σ Γ (t.atSub σ :: hs) ⟨done,tests,proved⟩
  have first := a.property.requirements (q := t.atSub σ) fact
  rw [List.map_cons,a.val.atSub] at mapped
  rw [a.val.atSub] at first
  exact ⟨mapped.1,List.forall_mem_append.mpr ⟨first,mapped.2.1⟩,mapped.2.2⟩

theorem together {ps : List (Branch A.root.judgments m)}
    {qs : List (Branch B.root.judgments m)}
    (cover : ∀ q ∈ qs, ∃ p ∈ ps, Lifts a D E p q) :
    Lifts a D E (Motion.together ps) (Motion.together qs) := by
  intro n σ Γ hs given
  apply (Tasks.holds_all ..).mpr
  intro tasks member
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp member
  obtain ⟨p,hp,works⟩ := cover q hq
  exact works σ Γ hs ((Tasks.holds_all ..).mp given _ (List.mem_map_of_mem hp))

end Lifts

def instantiate {ds : DependentJudgments.Signature} (ρ : Assignment k m)
    (p : Branch ds k) : Branch ds m :=
  fun σ Γ hs => p (fun j => subst σ (ρ j)) Γ hs

/-- A direct image of a rule can have a different parameter order and
a different number of arguments. Only the single formal substitution
is chosen here. It cannot change between the conclusion and a premise. -/
structure RootTarget (a : ActionOf A B) (i : A.root.Index) where
  target : B.root.Index
  args : Assignment (B.root.atIndex target).size (A.root.atIndex i).size
  fields : FormationSensitive.CtxMor (rules B.root.entry) (B.root.atIndex target).telescope
    (expandCtx a.val.symbols (A.root.atIndex i).telescope) args
  result : a.val.goal (A.root.atIndex i).conclusion = (B.root.atIndex target).conclusion.atSub args

structure DirectRule (a : ActionOf A B) (i : A.root.Index)
    (D : Query A.root → Prop) (E : Query B.root → Prop) extends RootTarget a i where
  premises : Lifts a D E (A.root.atIndex i).premises
    (instantiate args (B.root.atIndex target).premises)

theorem DirectRule.at_instance {i : A.root.Index} (image : DirectRule a i D E)
    (Γ : Context n) (hs : List (Call A.root.judgments n))
    (σ : Assignment (A.root.atIndex i).size n) :
    let f := Motion.applyAt (A.root.atIndex i) Γ hs σ
    Tasks.Holds A.root.entry D f.obligations →
    Motion.InstanceAt B.root E (a.val.sequent f.result) := by
  intro f used
  have ok := (Motion.opened_children A.root D (q := f.result) ⟨i,n,Γ,hs,σ,rfl,used⟩).1
  have actual := ((Motion.Caller.supplied used).mapped a).compose image.fields
  have ready := image.premises σ Γ hs
    ⟨used.1,(List.forall_mem_append.mp used.2.1).2,used.2.2⟩
  let fields := fun j => subst (a.val.arguments σ) (image.args j)
  let application := Motion.applyAt (B.root.atIndex image.target)
    (expandCtx a.val.symbols Γ) (hs.map a.val.call) fields
  have same : a.val.sequent f.result = application.result := by
    simp only [f,application,fields,Motion.applyAt,OpenAction.sequent,a.val.goal_subst,
      image.result,Goal.specialize_twice]
  have typed := a.property.sequent ok
  rw [same] at typed
  refine ⟨image.target,n,expandCtx a.val.symbols Γ,hs.map a.val.call,fields,same,?_⟩
  exact ⟨ready.1,List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr
    ⟨(slots_iff ..).mpr ⟨actual.context,actual.args⟩,typed⟩,ready.2.1⟩,ready.2.2⟩

theorem DirectRule.specialize {i : A.root.Index}
    (image : DirectRule a i (Known a (.any B)) (Motion.Established B))
    (Γ : Context n) (hs : List (Call A.root.judgments n))
    (σ : Assignment (A.root.atIndex i).size n) :
    let f := Motion.applyAt (A.root.atIndex i) Γ hs σ
    Tasks.Holds A.root.entry (Known a (.any B)) f.obligations →
    ∀ ok, Program.Reads (.any B) (a.claim ⟨f.result,ok⟩) :=
  fun used _ => .proved (Program.closed_by_instance (image.at_instance Γ hs σ used))

#print axioms Lifts.one
#print axioms Lifts.fresh
#print axioms Lifts.assuming
#print axioms Lifts.together
#print axioms DirectRule.at_instance
#print axioms DirectRule.specialize

end FamilyReading.Receiving
end Mettapedia.GSLT.Compilation.Correctness
