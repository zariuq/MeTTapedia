module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedIndependentExposure
public import Mettapedia.GSLT.Compilation.Correctness.DerivedIndependentRetries

/-!
# A single-event comparison can fail without independent growth

A server chooses one policy for the whole word. Another may change
its choice at each retry. They agree on all possible individual
events, and they disagree on two genuine retries.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)
open Online (Output RelationAt)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace RetryTrial

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)

abbrev shift (a : unit ⟶ unit) : IndDiagram Language where
  I := Fin 2
  F :=
    { obj := fun _ => unit
      map := fun {i j} _ => if i = j then 𝟙 _ else a
      map_id := fun _ => ite_eq_left rfl
      map_comp := by
        intro i j k u v
        by_cases ij : i = j
        · subst j;simp
        by_cases jk : j = k
        · subst k;simp
        have l := leOfHom u
        have h := leOfHom v
        omega }

abbrev fixedTarget := shift (𝟙 unit)

def retryReader : Program unit unit := ⟨ℕ,operator,Menu.atIndex alternatives⟩

theorem offers :
    Reader.permits (Menu.atIndex alternatives) = Menu.permits alternatives := by
  funext row
  exact propext (Menu.offered alternatives row.input row.output).symm

theorem eligible (p : History unit.stage) (q : History unit.stage) :
    retryReader.view.carries p q ↔ ∃ ks, Menu.verify alternatives p ks q := by
  change policy (Reader.permits (Menu.atIndex alternatives)) p q ↔ _
  rw [offers,← Menu.exact]
  simp only [Menu.verify_iff]

theorem single (a : Action Trials.L Trials.L operator) (e : Firing Trials.L) :
    imageOf a (Exchange.unit e) = (a e ⟨rfl⟩).map fun d => History.mk _ _ d := by
  unfold imageOf
  have eq : Action.carry a (Exchange.unit e).block = a e ⟨rfl⟩ := by
    have same := Action.carry_val a (Exchange.unit e).block
    unfold Exchange.unit Derived.single at same
    erw [Action.walk.eq_2,Action.walk.eq_1] at same
    cases h : a e ⟨rfl⟩ with
    | none =>
      rw [h] at same
      exact Option.map_eq_none_iff.mp same
    | some b =>
      rw [h,Option.bind_some,Option.map_some] at same
      obtain ⟨c,hit,full⟩ := Option.map_eq_some_iff.mp same
      rw [Mettapedia.GSLT.Core.InteractionComposition.EventPath.append_nil] at full
      exact hit.trans (congrArg some (Subtype.ext full))
  rw [eq]
  rfl

theorem same_one : AtOne coordinated retryReader.view := by
  refine ⟨rfl,fun e q => ?_⟩
  let R := Reader.permits (Menu.atIndex alternatives)
  change coordinated.carries (Exchange.unit e) q ↔ policy R (Exchange.unit e) q
  erw [show R = Menu.permits alternatives from offers,path_iff,one]
  constructor
  · rintro ⟨a,(rfl|rfl),h⟩ <;> rw [single] at h <;>
      obtain ⟨b,seen,rfl⟩ := Option.map_eq_some_iff.mp h
    · exact ⟨⟨e,b⟩,rfl,List.mem_cons.mpr (.inl seen.symm),rfl⟩
    · exact ⟨⟨e,b⟩,rfl,List.mem_cons_of_mem _ (List.mem_singleton.mpr seen.symm),rfl⟩
  · rintro ⟨⟨i,b⟩,atSource,allowed,seen⟩
    have eq : i = e := Subtype.ext atSource
    subst i
    have output := same_history ⟨_,_,b⟩ q seen
    change some b ∈ [Action.identity Trials.L e ⟨rfl⟩,twice e ⟨rfl⟩] at allowed
    rcases List.mem_cons.mp allowed with first|second
    · exact ⟨_,Or.inl rfl,(single _ _).trans (Option.map_eq_some_iff.mpr ⟨b,first.symm,output⟩)⟩
    exact ⟨_,Or.inr rfl,(single _ _).trans (Option.map_eq_some_iff.mpr
      ⟨b,(List.mem_singleton.mp second).symm,output⟩)⟩

theorem different : coordinated ≠ retryReader.view := by
  intro eq
  have mixed_step := (eligible (Trials.h 1) (Trials.h 2)).mpr ⟨_,mixed.1⟩
  exact not_coordinated (eq.symm ▸ mixed_step)

end RetryTrial

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent
