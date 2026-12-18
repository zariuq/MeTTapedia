module

public import Mettapedia.GSLT.Examples.OrderedDefiniteCalls
public import Mettapedia.Logic.Prolog.RuntimeControlSoundness

/-!
# Checked addresses for successful ground runtime queries

The definite-clause runtime standardizes activations apart. On a
ground program and a ground query, applying any of its unifiers leaves
the copied atoms unchanged. Hence the scoped refutation supplies a
refutation in the equality-based leftmost search space. The resulting
checked address witnesses success of the same query. There is no
identification of the two schedulers or their budgets.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Examples.OrderedDefiniteCalls

open Mettapedia.GSLT.Compilation.Hosting.Premises
open BranchReplay ReturnReplay
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.ISOProlog
open Mettapedia.Logic
open LP (Atom Term ScopedVar SLDTree SLDScopedTree queryAtScope)

section Scopes

variable {σ : LP.LPSignature}

private def forgetScope (x : Atom σ.scoped) : Atom σ :=
  Atom.renameVars (σ := σ.scoped) (V := σ.vars) ScopedVar.name x

private theorem forget_term (n : Nat) (x : Term σ) :
    (x.atScope n).renameVars ScopedVar.name = x := by
  induction x with
  | var | const => rfl
  | app f xs ih => exact congrArg (Term.app f) (funext ih)

private theorem forget_atom (n : Nat) (x : Atom σ) : forgetScope (x.atScope n) = x := by
  obtain ⟨symbol,args⟩ := x
  exact congrArg (Atom.mk symbol) (funext fun i => forget_term n (args i))

private theorem forget_list (n : Nat) (xs : List (Atom σ)) :
    (xs.map (Atom.atScope n)).map forgetScope = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.map_cons,List.map_cons,forget_atom,ih]

private theorem scope_term (n : Nat) {x : Term σ} (h : x.isGround) :
    (x.atScope n).isGround := by
  induction x with
  | var => cases h
  | const => exact h
  | app f xs ih => exact fun i => ih i (h i)

private theorem scope_atom (n : Nat) {x : Atom σ} (h : x.isGround) :
    (x.atScope n).isGround :=
  fun i => scope_term n (h i)

variable {clauses : LP.Program σ}
  (ground : ∀ c ∈ clauses, c.head.isGround ∧ ∀ b ∈ c.body, b.isGround)

include ground in
private theorem project {scope goals θ} (tree : SLDScopedTree clauses scope goals θ)
    (closed : ∀ a ∈ goals, a.isGround) :
    ∃ answer, SLDTree clauses (goals.map forgetScope) answer := by
  induction tree with
  | nil => exact ⟨_,.nil⟩
  | cons n next x xs c θ rest _ present matched _ ih =>
    obtain ⟨head,children⟩ := ground c present
    have tail : ∀ a ∈ c.body.map (Atom.atScope n) ++ xs, a.isGround := by
      intro a mem
      rcases List.mem_append.mp mem with first | last
      · obtain ⟨b,inBody,rfl⟩ := List.mem_map.mp first
        exact scope_atom n (children _ inBody)
      · exact closed _ (List.mem_cons_of_mem _ last)
    rw [applyAtom_ground θ x (closed _ List.mem_cons_self),
        applyAtom_ground θ _ (scope_atom n head)] at matched
    rw [applyAtoms_ground θ _ tail] at ih
    obtain ⟨answer,more⟩ := ih tail
    rw [List.map_append,forget_list] at more
    refine ⟨_,.cons (forgetScope x) (xs.map forgetScope) c (LP.Subst.id σ) answer present ?_ ?_⟩
    · rw [matched,forget_atom]
    · rw [LP.Subst.applyAtoms_id]
      exact more

include ground in
theorem ground_scoped {goals : List (Atom σ)} (closed : ∀ a ∈ goals, a.isGround)
    {next start : Nat} {θ} (tree : SLDScopedTree clauses next (queryAtScope start goals) θ) :
    ∃ answer, SLDTree clauses goals answer := by
  have projected := project ground tree (by
    intro x h
    obtain ⟨a,mem,rfl⟩ := List.mem_map.mp h
    exact scope_atom start (closed a mem))
  rwa [queryAtScope,forget_list] at projected

end Scopes

open Prolog.RuntimeControl

open scoped Classical in
/-- The runtime's two existing readback cases yield the same checked
observation. The finite readback hypothesis is needed only for a
signature admitting compound terms. -/
theorem runtime {σ : LP.LPSignature.{0,0,0,0}}
    [DecidableEq σ.vars] [DecidableEq σ.constants]
    [DecidableEq σ.functionSymbols] [DecidableEq σ.relationSymbols]
    (kb : LP.KnowledgeBase σ) (goals : List (Atom σ))
    (ground : ∀ c ∈ kb.prog, c.head.isGround ∧ ∀ b ∈ c.body, b.isGround)
    (closed : ∀ a ∈ goals, a.isGround)
    {before after : State σ} {fuel} {answer : LP.RuntimeQuery.Answer σ}
    (opened : openQuery (LP.RuntimeTerm.Memory.empty σ.scoped) 0 1 (Prolog.Goal.calls goals) =
      .ok before)
    (pulled : pull (Prolog.Program.ofLP kb.prog) fuel before = .answer answer after)
    (readable : IsEmpty σ.functionSymbols ∨
      LP.RuntimeUnificationSoundness.FiniteReadback answer.memory.heap) :
    ∃ address budget moves paid,
      inspect (lpSld kb.prog) .bfs budget goals (fun a => decide (a = address)) =
        .checked () moves paid ∧
      moves.filterMap Move.entry? = address ∧
      replay (reader (lpSld kb.prog)) #[] (fun _ _ => 1) moves ⟨.call goals,[]⟩ =
        some (⟨.returned (),[]⟩,paid) := by
  apply (ground_iff ground closed).mp
  rcases readable with noFunctions | finite
  · obtain ⟨_,tree,_⟩ := pureCallAnswer_leastModel kb goals _ _ _ _ opened pulled
    exact ground_scoped ground closed tree
  · obtain ⟨_,tree,_⟩ :=
      pureCallAnswer_finiteReadback_leastModel kb goals _ _ _ _ opened pulled finite
    exact ground_scoped ground closed tree

#print axioms ground_scoped
#print axioms runtime

end Mettapedia.GSLT.Examples.OrderedDefiniteCalls
