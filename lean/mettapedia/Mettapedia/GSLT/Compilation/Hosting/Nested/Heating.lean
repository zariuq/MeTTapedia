module

public import Mettapedia.GSLT.Compilation.Hosting.Nested.WorldFirings
import all Mettapedia.GSLT.Compilation.Hosting.Nested.WorldFirings
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation.Hosting
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation.Hosting
import all Mathlib.Data.List.Nodup
import all Init.Data.List.Pairwise
import all Init.Data.List.Find
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Mathlib.Data.Finset.Defs
import all Mathlib.Data.Multiset.Defs
import all Mettapedia.GSLT.Compilation.Hosting.Nested.WorldInvariants
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation.Effective
import all Mettapedia.GSLT.Compilation.Hosting.Nested.WorldReadback
import all Mettapedia.GSLT.LanguageDef.RestrictionBlocks.ReplicationGuardedSums
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Locality
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation.Characterization
import all Mettapedia.GSLT.Compilation.Hosting.Nested.Realization
import all Mettapedia.GSLT.Compilation.Hosting.Nested.WorldProcesses
import all Mettapedia.GSLT.LanguageDef.RestrictionBlocks.ReplicationMultisets
import all Mettapedia.GSLT.LanguageDef.RestrictionBlocks.ReplicationPresentations
import all Mettapedia.GSLT.LanguageDef.RestrictionBlocks.Substitution
import all Mettapedia.Languages.ProcessCalculi.Ambient.EncodingReacts
import all Mettapedia.Languages.ProcessCalculi.Ambient.EncodingTyped
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.LogicOverTheStep.ProgramAdequacy
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.CheckAccepts
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Examples
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines.Rewriting
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation.Union
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.Permissions
/-!
# Heating nested worlds

From a state related to a source state, heating fires until no atom is left that heating takes apart (`Heated`). Each
firing is silent: the state shows the same source state and the potential falls, so heating ends.

* **A firing taking one atom** (`Step.take_one`): a rule instance taking one atom fires at the world holding it,
  wherever that world sits.
* **The position of an atom** (`position_of_mem`): every atom of a world is inside a world at a position of it.
* **What heating takes apart** (`heatable_iff`): a bag, inaction, a restriction, or an ambient.
* **Heating an atom** (`heat_atom`): such an atom of a related state is taken apart by a silent firing at its world. A
  bag of a sound state has no tail, so it splits, and a restriction issues a name neither public nor issued.
* **Heating ends** (`heat_all`): silent firings reach a heated state related to the same source state.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Nested

universe u v

/-! ## A firing taking one atom -/

/-- **A rule instance taking one atom fires where the atom sits**: at the world holding it, the atom is replaced by the
atoms the instance makes, its worlds join the others, and the ledger issues its names. -/
theorem Step.take_one {T : Type u} {N : Type v} {Rules : Rule T → List N → Prop} {state : World T × Set N}
    {context : Context T} {boundary atoms rest : List T} {worlds : List (World T)} {atom : T}
    (holds : context.Holds (.mk boundary atoms worlds) state.1) (inside : atoms.Perm (atom :: rest))
    {make : List T} {makeWorlds : List (World T)} {fresh : List N}
    (admitted : Rules { take := [atom], make := make, makeWorlds := makeWorlds } fresh) (distinct : fresh.Nodup)
    (unissued : ∀ name ∈ fresh, name ∉ state.2) :
    Step Rules state (context.fill (.mk boundary (make ++ rest) (makeWorlds ++ worlds)), issue state.2 fresh) := by
  have fire := Fire.mk (boundaryRest := boundary) (atomsRest := rest) (taken := []) (worldsRest := worlds) admitted
    distinct unissued (.refl boundary) inside (.refl worlds) .nil
  simp only [List.append_nil, List.nil_append] at fire
  exact ⟨fresh, fires_iff_position.mpr ⟨context, _, _, holds, rfl, fire⟩, rfl⟩

namespace Ambients

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks (bag_tail_none)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation.Hosting (SilentStep)

/-! ## The position of an atom -/

/-- **Every atom of a world sits inside a world at a position of it.** -/
theorem position_of_mem {atom : Pattern} : ∀ {world : World Pattern}, atom ∈ allAtoms world →
    ∃ (context : Context Pattern) (inner : World Pattern), context.Holds inner world ∧ atom ∈ inner.atoms
  | .mk boundary atoms worlds, member => by
      rw [allAtoms, List.mem_append] at member
      rcases member with here | deeper
      · exact ⟨.hole, _, .hole _, here⟩
      · obtain ⟨inside, worldsRest, among, context, inner, holds, found⟩ := list deeper
        exact ⟨.inside boundary atoms worldsRest context, inner, .inside holds among, found⟩
where
  /-- An atom of a list of worlds sits in one of them, the others beside it. -/
  list : ∀ {worlds : List (World Pattern)}, atom ∈ allAtoms.allAtomsList worlds →
      ∃ (inside : World Pattern) (worldsRest : List (World Pattern)), worlds.Perm (inside :: worldsRest) ∧
        ∃ (context : Context Pattern) (inner : World Pattern), context.Holds inner inside ∧ atom ∈ inner.atoms
    | [], member => absurd member List.not_mem_nil
    | world :: worlds, member => by
        rw [allAtoms.allAtomsList, List.mem_append] at member
        rcases member with here | later
        · exact ⟨world, worlds, .refl _, position_of_mem here⟩
        · obtain ⟨inside, worldsRest, among, found⟩ := list later
          exact ⟨inside, world :: worldsRest, (among.cons world).trans (.swap inside world worldsRest), found⟩

/-! ## Heating an atom -/

/-- **What heating takes apart**: a bag, inaction, a restriction, or an ambient. -/
theorem heatable_iff {atom : Pattern} : Heatable atom ↔
    (∃ (elements : List Pattern) (tail : Option String), atom = .collection .hashBag elements tail) ∨
      atom = .apply "AZero" [] ∨
        (∃ (binder : Option String) (body : Pattern), atom = .apply "ANu" [.lambda binder body]) ∨
          ∃ name content : Pattern, atom = .apply "AAmb" [name, content] := by
  constructor
  · intro heatable
    unfold Heatable at heatable
    split at heatable
    · exact .inl ⟨_, _, rfl⟩
    · subst heatable
      exact .inr (.inl rfl)
    · subst heatable
      exact .inr (.inr (.inl ⟨_, _, rfl⟩))
    · subst heatable
      exact .inr (.inr (.inr ⟨_, _, rfl⟩))
    · exact heatable.elim
  · rintro (⟨_, _, rfl⟩ | rfl | ⟨_, _, rfl⟩ | ⟨name, _, rfl⟩)
    · exact trivial
    · exact rfl
    · exact rfl
    · cases name <;> exact rfl

/-- **An atom heating takes apart is taken apart by a silent firing** at the world holding it: a bag splits, inaction
clears, a restriction issues a name neither public nor issued, and an ambient encloses its content in a world. -/
theorem heat_atom {publicNames : Finset String} {a : Pattern} {σ : State} (related : Related publicNames a σ)
    {atom : Pattern} (member : atom ∈ allAtoms σ.1) (heatable : Heatable atom) :
    ∃ σ', SilentStep (target publicNames) (Related publicNames) (fun _ σ => potential σ) a σ σ' := by
  obtain ⟨context, ⟨boundary, atoms, worlds⟩, holds, inside⟩ := position_of_mem member
  obtain ⟨front, back, rfl⟩ := List.append_of_mem (show atom ∈ atoms from inside)
  have position : Arranged σ context (.mk boundary (atom :: (front ++ back)) worlds) :=
    ⟨_, holds, .mk (.refl boundary) List.perm_middle (.refl worlds) (World.Equiv.refl.reflList worlds)⟩
  rcases heatable_iff.mp heatable with ⟨elements, tail, rfl⟩ | rfl | ⟨binder, body, rfl⟩ | ⟨name, content, rfl⟩
  · obtain rfl := bag_tail_none (related.sound.typed _ member).2
    have step := Step.take_one (Rules := AmbientRule publicNames) holds List.perm_middle (.inl ⟨elements, rfl, rfl⟩)
      List.nodup_nil nofun
    rw [issue_nil] at step
    exact ⟨_, step, split_silent related position⟩
  · have step := Step.take_one (Rules := AmbientRule publicNames) holds List.perm_middle (.inr (.inl ⟨rfl, rfl⟩))
      List.nodup_nil nofun
    rw [issue_nil] at step
    exact ⟨_, step, clear_silent related position⟩
  · obtain ⟨names, -, members, -⟩ := related.shows
    obtain ⟨name, outside⟩ := Infinite.exists_notMem_finset (publicNames ∪ names.toFinset)
    have notPublic : name ∉ publicNames := fun inside => outside (Finset.mem_union_left _ inside)
    have notIssued : name ∉ σ.2 := fun inside =>
      outside (Finset.mem_union_right _ (List.mem_toFinset.mpr ((members name).mpr inside)))
    have step := Step.take_one (Rules := AmbientRule publicNames) holds List.perm_middle
      (.inr (.inr (.inl ⟨binder, body, name, notPublic, rfl, rfl⟩))) (List.nodup_singleton name)
      (List.forall_mem_singleton.mpr notIssued)
    exact ⟨_, step, issue_silent related notPublic notIssued position⟩
  · have step := Step.take_one (Rules := AmbientRule publicNames) holds List.perm_middle
      (.inr (.inr (.inr (.inl ⟨name, content, rfl, rfl⟩)))) List.nodup_nil nofun
    rw [issue_nil] at step
    exact ⟨_, step, enclose_silent related position⟩

/-! ## Heating ends -/

/-- **Heating ends at a heated state**: from a related state, silent firings reach a heated state related to the same
source state. -/
theorem heat_all {publicNames : Finset String} {a : Pattern} : ∀ (bound : ℕ) (σ : State), potential σ ≤ bound →
    Related publicNames a σ →
    ∃ τ, Relation.ReflTransGen (SilentStep (target publicNames) (Related publicNames) (fun _ σ => potential σ) a) σ τ ∧
      Related publicNames a τ ∧ Heated τ
  | 0, σ, bounded, related => by
      refine ⟨σ, .refl, related, fun atom member heatable => ?_⟩
      obtain ⟨σ', silent⟩ := heat_atom related member heatable
      have lower : potential σ' < potential σ := silent.2.2
      omega
  | bound + 1, σ, bounded, related => by
      by_cases heated : Heated σ
      · exact ⟨σ, .refl, related, heated⟩
      · obtain ⟨atom, member, heatable⟩ : ∃ atom ∈ allAtoms σ.1, Heatable atom := by
          by_contra cold
          exact heated fun atom member heatable => cold ⟨atom, member, heatable⟩
        obtain ⟨σ', silent⟩ := heat_atom related member heatable
        have lower : potential σ' < potential σ := silent.2.2
        obtain ⟨τ, path, related', heated'⟩ := heat_all bound σ' (by omega) silent.2.1
        exact ⟨τ, .head silent path, related', heated'⟩

end Ambients

end Mettapedia.GSLT.Compilation.Hosting.Nested

#print axioms Mettapedia.GSLT.Compilation.Hosting.Nested.Ambients.heat_all
