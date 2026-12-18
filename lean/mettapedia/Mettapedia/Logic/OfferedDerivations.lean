module

public import Mettapedia.Logic.DerivationGraph

/-!
# Shared derivations from an effective list of inference instances

An instruction names an instance and its ordered references. Each
successful graph admits this description, with all conclusions and
cache addresses recovered on replay. A list can offer open assumptions
as well as rule applications, provided they have distinct witnesses.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.OfferedDerivations

universe u v

variable {J : Type u} {R : Type v} (read : Nat → Option R)
  (inputs : R → List J) (output : R → J)

def licensed (xs : List J) (y : J) : Prop :=
  ∃ n r, read n = some r ∧ inputs r = xs ∧ output r = y

variable [DecidableEq J]

def rules : RuleWitness (licensed read inputs output) where
  W := Nat
  isInstance n xs y :=
    match read n with
    | none => false
    | some r => decide (inputs r = xs ∧ output r = y)
  sound n xs y h := by
    cases e : read n with
    | none => simp [e] at h
    | some r =>
      simp only [e, decide_eq_true_eq] at h
      exact ⟨n,r,e,h⟩
  complete xs y h := by
    obtain ⟨n,r,seen,rfl,rfl⟩ := h
    exact ⟨n,by simp [seen]⟩

abbrev Instructions := List (Nat × List Nat)
abbrev Code := Nat × Instructions

/-- The origin field preserves the caller's choice of description. -/
def expand : Instructions → Option (List (DerivationGraph.Node J Nat Nat))
  | [] => some []
  | (n,refs) :: rest =>
    match read n with
    | none => none
    | some r => (expand rest).map (fun tail => ⟨output r,n,refs,n⟩ :: tail)

def check (j : J) (code : Code) : Bool :=
  match expand read output code.2 with
  | none => false
  | some graph =>
    match DerivationGraph.replay (rules read inputs output) graph with
    | none => false
    | some cache => decide (cache[code.1]? = some j)

theorem checked {j code} (h : check read inputs output j code = true) : Derives (licensed read inputs output) j := by
  unfold check at h
  split at h
  · contradiction
  · split at h
    · contradiction
    next g cache accepted =>
      exact DerivationGraph.root_sound (rules read inputs output) accepted (of_decide_eq_true h)

#print axioms checked

abbrev Graph (J : Type u) := List (DerivationGraph.Node J Nat Nat)

def indices {J : Type u} (graph : Graph J) : Instructions :=
  graph.map fun node => (node.witness,node.parents)

/-- Reconstruct every conclusion and obtain exactly the original cache,
at the same addresses. Source annotations can be discarded. -/
theorem reconstruction {xs : Graph (J)} {start finish}
    (ok : DerivationGraph.replayFrom (rules read inputs output) start xs = some finish) :
    ∃ ys, expand read output (indices xs) = some ys ∧
      DerivationGraph.replayFrom (rules read inputs output) start ys = some finish := by
  induction xs generalizing start with
  | nil => exact ⟨[],rfl,ok⟩
  | cons node xs ih =>
    cases h : node.replay (rules read inputs output) start with
    | none => simp [DerivationGraph.replayFrom,h] at ok
    | some mid =>
      obtain ⟨ps,lookup,instanceOk,exactMid⟩ :=
        (DerivationGraph.Node.replay_eq_some_iff _ _ _ _).mp h
      obtain ⟨tail,decoded,passed⟩ := ih (start := mid)
        (by simpa [DerivationGraph.replayFrom,h] using ok)
      cases given : read node.witness with
      | none => simp [rules,given] at instanceOk
      | some r =>
        have same : output r = node.conclusion := by
          simp [rules,given] at instanceOk
          exact instanceOk.2
        let restored : DerivationGraph.Node (J) Nat Nat :=
          ⟨node.conclusion,node.witness,node.parents,node.witness⟩
        have first : restored.replay (rules read inputs output) start = some mid := h
        refine ⟨restored :: tail,?_,?_⟩
        · change expand read output ((node.witness,node.parents) :: indices xs) = _
          simp [expand,given,decoded,same,restored]
        · simpa [DerivationGraph.replayFrom,first] using passed

theorem certificate_iff (j : J) :
    (∃ code, check read inputs output j code = true) ↔ Derives (licensed read inputs output) j := by
  refine ⟨fun ⟨_,h⟩ => checked read inputs output h, ?_⟩
  intro valid
  obtain ⟨nodes,cache,index,accepted,found⟩ :=
    (DerivationGraph.derives_iff_checked_graph (rules read inputs output) (0 : Nat) j).mp
      valid
  obtain ⟨graph,decoded,restored⟩ := reconstruction read inputs output accepted
  change DerivationGraph.replay (rules read inputs output) graph = some cache at restored
  exact ⟨(index,indices nodes),by simp [check,decoded,restored,found]⟩

#print axioms reconstruction
#print axioms certificate_iff

end Mettapedia.Logic.OfferedDerivations
