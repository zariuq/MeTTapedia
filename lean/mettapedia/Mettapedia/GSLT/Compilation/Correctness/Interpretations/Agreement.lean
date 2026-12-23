module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.OpenActions

/-!
# Comparing actions on a whole presentation

A question mentions only finitely many of the generators of its stage.
Checking a square on that support alone can give a wrong answer to the
next question. Instead compare the composite images of every registered
symbol and every generic judgment. The comparison need not know what a
later stage does to names that were never in the source.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.OpenAction

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ConstantExpansion (expand expandCtx)
open FormationSensitive (ContextFormation Typing)
open Motion (Sequent Endpoint Goal)
open Mettapedia.GSLT.LanguageDef.ModuleSource

variable {ds ts : Signature} {n : Nat} {e : Entry} {f g : OpenAction ds ts}
  {Γ : Context n}

/-- This check is on composite bodies, so two routes may disagree
earlier and converge after applying further interpretations. -/
def agree (e : Entry) (f g : OpenAction ds ts) : Bool :=
  (program e).profiles.all (fun p => decide (f.symbols p.1 = g.symbols p.1)) &&
  (List.finRange ds.length).all (fun i => decide (f.ports i = g.ports i))

theorem agree_iff : agree e f g ↔
    (∀ p ∈ (program e).profiles, f.symbols p.1 = g.symbols p.1) ∧
    ∀ i, f.ports i = g.ports i := by
  simp [agree,List.all_eq_true]

theorem agrees_refl (e : Entry) (f : OpenAction ds ts) : agree e f f :=
  agree_iff.mpr ⟨fun _ _ => rfl,fun _ => rfl⟩

namespace Agreement

variable (same : agree e f g)

include same

theorem term {v a : Term n} (typed : Typing (rules e) Γ v a) :
    expand f.symbols v = expand g.symbols v := by
  apply ConstantExpansion.expand_eq_of_agreement
  intro name inside
  have known := typed.constants_declared name inside
  change (DependentFormation.extend Tower.rules e.registration.profiles).constantType name ≠ none at known
  unfold DependentFormation.extend at known
  dsimp only at known
  cases found : e.registration.profiles.lookup name with
  | none => rw [found] at known; contradiction
  | some p =>
    obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp found
    have mem : (name,p) ∈ (program e).profiles := by
      change (name,p) ∈ e.registration.profiles
      rw [eq]
      simp
    exact (agree_iff.mp same).1 _ mem

theorem context (ok : ContextFormation (rules e) Γ) :
    expandCtx f.symbols Γ = expandCtx g.symbols Γ := by
  induction ok with
  | nil => rfl
  | snoc _ typed _ ih => rw [expandCtx,expandCtx,ih,term same typed]

theorem call {q : Call ds n} (ok : Valid e (q.requirements Γ)) :
    f.call q = g.call q := by
  have fields := ((slots_iff _ _ _ _).mp ok).2
  have args : f.arguments q.values = g.arguments q.values :=
    funext fun i => term same (fields i)
  rw [OpenAction.call,OpenAction.call,(agree_iff.mp same).2,args]

theorem assumptions {hs : List (Call ds n)}
    (ok : Valid e (hs.flatMap (Call.requirements Γ))) :
    hs.map f.call = hs.map g.call := by
  apply List.map_congr_left
  intro q hq
  exact call (Γ := Γ) same (fun c mem => ok c (List.mem_flatMap.mpr ⟨q,hq,mem⟩))

theorem endpoint {p : Endpoint n} (ok : Valid e (p.requirements Γ)) :
    expandCtx f.symbols Γ = expandCtx g.symbols Γ ∧ f.endpoint p = g.endpoint p := by
  have info := (Endpoint.checked e Γ p).mp ((replay_iff ..).mpr ok)
  obtain ⟨formation,scope,typed⟩ := info
  cases formation with
  | snoc _ type _ =>
    exact ⟨context same scope,congrArg₂ Endpoint.mk (term same type) (term same typed)⟩

theorem goal {q : Goal ds n} (ok : Valid e (q.requirements Γ)) :
    expandCtx f.symbols Γ = expandCtx g.symbols Γ ∧ f.goal q = g.goal q := by
  cases q with
  | judgment q =>
    exact ⟨context same ((slots_iff _ _ _ _).mp ok).1,
      congrArg Goal.judgment (call (Γ := Γ) same ok)⟩
  | step a b | path a b | absent a b =>
    obtain ⟨left,right⟩ := List.forall_mem_append.mp ok
    obtain ⟨ctx,x⟩ := endpoint (Γ := Γ) (p := a) same left
    exact ⟨ctx, by rw [OpenAction.goal,OpenAction.goal,x,
      (endpoint (Γ := Γ) (p := b) same right).2]⟩
  | equation a x y | apart a x y =>
    simp only [Valid,Goal.requirements,List.forall_mem_cons,Check.answer,
      DependentFormation.answers_iff] at ok
    obtain ⟨scope,left,right,_⟩ := ok
    cases scope with
    | snoc _ ty _ =>
      exact ⟨context same left.context, by
        rw [OpenAction.goal, OpenAction.goal, term same ty, term same left.typing,
            term same right.typing]⟩

theorem sequent {q : Sequent ds} (ok : Valid e q.requirements) :
    f.sequent q = g.sequent q := by
  obtain ⟨prior,final⟩ := List.forall_mem_append.mp ok
  obtain ⟨ctx,target⟩ := goal (Γ := q.context) (q := q.goal) same final
  rw [OpenAction.sequent,OpenAction.sequent,ctx,
    assumptions (Γ := q.context) (hs := q.assumptions) same prior,target]

end Agreement

theorem unused_conflict {p} (registered : p ∈ (program e).profiles)
    (changed : f.symbols p.1 ≠ g.symbols p.1) : ¬ agree e f g :=
  fun ok => changed ((agree_iff.mp ok).1 p registered)

#print axioms Agreement.sequent
#print axioms unused_conflict

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.OpenAction
