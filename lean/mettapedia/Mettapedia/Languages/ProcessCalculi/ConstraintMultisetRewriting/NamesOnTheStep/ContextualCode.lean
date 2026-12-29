module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep.ContextualRenaming
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.HigherOrder

/-!
# Names in a transform received as data

A live description may be determined by equations without being a
literal row. Equivariance of a single-valued reader prevents inserting
extra atoms when decoding. Combining these facts accounts for the text
of both waiting and persistent transforms, including produced code.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep
set_option backward.isDefEq.respectTransparency false
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open RuleSyntax
open Interface.Frames (Frame contextual)
open RuleSyntax.Contextual (Terms declarations canonicalOpening weakenNames)

namespace RigidNames

variable {S : Signature} {sort : S.Srt} {N : Type}

open RuleSyntax.Equivalence.NameRenaming (renameStore)
open RuleSyntax.Reflection.Acting (Transform Language)
open RuleSyntax.Reflection.Acting.HigherOrder (choose)

variable {a b : Frame (withAtoms sort N)} {O : Type} {P : Program (Terms (withAtoms sort N))} {s : State (Terms (withAtoms sort N)) O}


variable {t : Transform (contextual (withAtoms sort N))} {L : Language (contextual (withAtoms sort N))} {o : O}

/-- A model still satisfies the same knowledge after replacing an atom
absent from that knowledge. -/
theorem models_fixed (p : N → N) (fix : ∀ n ∈ live s, p n = n)
    (σ : Assignment s.frame.arity b.arity) (ok : (contextual (withAtoms sort N)).Models σ s.knowledge) :
    (contextual (withAtoms sort N)).Models (onAssignment p σ) s.knowledge := by
  have eq : renameStore (act p) s.knowledge = s.knowledge := by
    unfold renameStore
    conv_rhs => rw [← List.map_id s.knowledge]
    refine List.map_congr_left fun e hit => Prod.ext ?_ ?_
    · exact act_fixed p e.1 fun n hn => fix n ⟨_, Or.inl (List.mem_map_of_mem hit), hn⟩
    · exact act_fixed p e.2 fun n hn => fix n ⟨_, Or.inr (Or.inl (List.mem_map_of_mem hit)), hn⟩
  have changed := models_onAssignment p σ s.knowledge ok
  rwa [eq] at changed

/-- An entailed description cannot mention an extraneous atom. Move
the solution into a common larger frame to compare at *any* rule frame. -/
theorem known_atoms [Nontrivial N] (consistent : (contextual (withAtoms sort N)).Solvable s.knowledge)
    (here : o ∈ s.present) (known : t.Known s o) (a : Frame (withAtoms sort N)) :
    names (t.atom a) ⊆ live s := by
  classical
  intro n named
  by_contra outside
  obtain ⟨m, other⟩ := exists_ne n
  let p (x : N) := if x = n then m else x
  have fix : ∀ x ∈ live s, p x = x :=
    fun x hx => ite_eq_right (fun e : x = n => outside (e ▸ hx))
  obtain ⟨b, σ, solves⟩ := consistent
  let c := Contextual.extend (withAtoms sort N) a b
  let u : Assignment s.frame.arity c.arity := Assignment.compose (canonicalOpening (withAtoms sort N) a b) σ
  have ok : (contextual (withAtoms sort N)).Models u s.knowledge := Interface.Frames.models_comp solves (canonicalOpening (withAtoms sort N) a b)
  have old : t.atom c = instantiateObservation u (s.label o) := known c u ok
  have altered : t.atom c = instantiateObservation (onAssignment p u) (s.label o) :=
    known c _ (models_fixed p fix u ok)
  have row : act p (s.label o) = s.label o :=
    act_fixed _ _ fun x hx => fix x ⟨_, Or.inr (Or.inr ⟨o, here, rfl⟩), hx⟩
  have invariant : act p (t.atom c) = t.atom c := by
    calc
      _ = act p (instantiateObservation u (s.label o)) := congrArg (act p) old
      _ = _ := (act_apply p u (s.label o)).symm
      _ = _ := by rw [row, ← altered]
  have transported : n ∈ names (t.atom c) := by
    have closed : instantiateObservation (weakenNames (withAtoms sort N) a b) (t.atom a) = t.atom c :=
      t.closed (weakenNames (withAtoms sort N) a b)
    rw [← closed, names_weaken_eq]
    exact named
  rw [← invariant, names_act] at transported
  obtain ⟨x, _, eq⟩ := transported
  unfold p at eq
  split at eq
  · exact other eq
  · contradiction

/-- An operational condition on the reader. The body and its
description are renamed together. -/
def EquivariantReader (L : Language (contextual (withAtoms sort N))) : Prop :=
  ∀ (π : Equiv.Perm N) (t : Transform (contextual (withAtoms sort N))), t ∈ L.reads →
    ∃ r ∈ L.reads, r.rule = onRule π t.rule ∧ ∀ a, r.atom a = act π (t.atom a)

theorem text_finite (r : Rule (Terms (withAtoms sort N))) : (text r).Finite := by
  apply (r.terms.finite_toSet.biUnion (t := names) fun u _ => (atoms u.2.2).finite_toSet).subset
  rintro n ⟨u, member, h⟩
  exact Set.mem_biUnion member h

/-- A reader cannot introduce even a hidden atom in a check or an
argument of an unknown when its operations commute with renaming. -/
theorem decoded_atoms [Infinite N] (stable : EquivariantReader L) (licensed : t ∈ L.reads)
    (a : Frame (withAtoms sort N)) : text t.rule ⊆ names (t.atom a) := by
  classical
  intro n named
  by_contra missing
  have small : (names (t.atom a)).Finite := (atoms (t.atom a).2.2).finite_toSet
  obtain ⟨m, fresh⟩ := ((text_finite t.rule).union small).exists_notMem
  let π := Equiv.swap n m
  have fixed : act π (t.atom a) = t.atom a := by
    refine act_fixed _ _ fun x hx => Equiv.swap_apply_of_ne_of_ne ?_ ?_
    · rintro rfl
      exact missing hx
    · rintro rfl
      exact fresh (Or.inr hx)
  obtain ⟨r, hr, rule, same⟩ := stable π t licensed
  have eq : r = t := L.unique hr licensed ((same a).trans fixed)
  subst r
  have member : π n ∈ text (onRule π t.rule) := by
    rw [text_onRule]
    exact Set.mem_image_of_mem π named
  rw [← rule] at member
  exact fresh (Or.inl (by simpa only [π, Equiv.swap_apply_left] using member))

theorem stored_atoms (t : Transform (contextual (withAtoms sort N))) :
    text t.stored ⊆ text t.rule ∪ names (t.atom t.rule.locals) := by
  rintro n ⟨u, member, named⟩
  have split : u ∈ t.rule.terms ∨ t.atom t.rule.locals = u := by
    cases mode : t.mode <;>
      simp only [Transform.stored, mode, Rule.terms, List.mem_append, List.mem_cons] at member ⊢ <;>
      grind
  rcases split with h | rfl
  · exact Or.inl ⟨u, h, named⟩
  · exact Or.inr named

variable [DecidableEq O] [Infinite N]

/-- Every atom written by an actually firing, canonically opened
description already occurs in the data or knowledge of the space. -/
theorem received_code (stable : EquivariantReader L) (licensed : t ∈ L.reads)
    (sel : Selection O) (seen : List (Finset O)) (known : t.Known s o)
    (ok : (choose t s o sel seen).firing.Admits (contextual (withAtoms sort N)) s) :
    written (choose t s o sel seen).firing ⊆ live s := by
  let d := choose t s o sel seen
  obtain ⟨b, σ, solves, _⟩ := d.possible ok
  have holds := known_atoms ⟨b, σ, solves⟩ (d.present ok) known t.rule.locals
  intro n hn
  have member := canonical_bound (a := s.frame) t.stored (Program.singletonOccurrence _)
    d.withOwn seen hn
  rcases stored_atoms t member with body | description
  · exact holds (decoded_atoms stable licensed t.rule.locals body)
  · exact holds description

/-- Code produced by an earlier firing may act later. Its writes are
supported by the earlier state and the earlier firing's own inputs. -/
theorem produced_code (stable : EquivariantReader L) (licensed : t ∈ L.reads)
    (f : Firing O (declarations (withAtoms sort N)) P s.frame) (ad : f.Admits (contextual (withAtoms sort N)) s)
    (sel : Selection O) (seen : List (Finset O))
    (known : t.Known (f.result (contextual (withAtoms sort N)) s) o)
    (ok : (choose t (f.result (contextual (withAtoms sort N)) s) o sel seen).firing.Admits (contextual (withAtoms sort N)) (f.result (contextual (withAtoms sort N)) s)) :
    written (choose t (f.result (contextual (withAtoms sort N)) s) o sel seen).firing ⊆ live s ∪ written f :=
  Set.Subset.trans (received_code stable licensed sel seen known ok) (live_result f ad)

#print axioms known_atoms
#print axioms decoded_atoms
#print axioms received_code
#print axioms produced_code

end RigidNames

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep
