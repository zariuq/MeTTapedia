module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedOnlineLimits
public import Mettapedia.GSLT.Compilation.Correctness.DerivedPrefixMaximum
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
import all Init.Data.String.Basic
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop
import all Init.Data.List.Basic
import all Init.Data.Repr

/-!
# Waiting before arrival

In the installed RetryProcess language, a complete source history
consists of arrival followed by a number of holds. A receiver delays
arrival by taking a finite number of retry steps. After arrival no
receipt can change the number already taken.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace Wait

open Retry (retry pulse entry stage)

abbrev machineStage := stage .empty

def arrived : Pattern := .apply "Arrived" []
def proceed := Witness.rule 1 [] []
def remain := Witness.rule 3 [] []

section
set_option maxHeartbeats 0
set_option maxRecDepth 85000

theorem arrival :
    checkStep .empty entry.language retry proceed = some arrived := by
  kernel_reflexivity

theorem staying :
    checkStep .empty entry.language arrived remain = some arrived := by
  kernel_reflexivity
end

def enter : Firing machineStage :=
  ⟨root retry proceed arrived,root_program ((checkStep_eq_some_iff ..).mp arrival)⟩

def stay : Firing machineStage :=
  ⟨root arrived remain arrived,root_program ((checkStep_eq_some_iff ..).mp staying)⟩

def before (k : ℕ) : Trace machineStage retry retry :=
  Retry.ticks pulse ⟨rfl⟩ k

def after (n : ℕ) : Trace machineStage arrived arrived :=
  Retry.ticks stay ⟨rfl⟩ n

def job (k n : ℕ) : History machineStage :=
  let step : Trace machineStage retry arrived :=
    .cons (site := enter) ⟨rfl⟩ (after n)
  History.mk Retry.retry arrived ⟨(before k).append _ step,by
    erw [Mettapedia.GSLT.Core.InteractionComposition.EventPath.pathLength_append]
    apply Nat.add_pos_right
    unfold step
    erw [Mettapedia.GSLT.Core.InteractionComposition.EventPath.pathLength]
    omega⟩

abbrev start (n : ℕ) := job 0 n

theorem exact_word (k n : ℕ) :
    word (job k n).block.val =
      List.replicate k pulse.val ++ enter.val :: List.replicate n stay.val := by
  have rep {x : State machineStage} (e : Firing machineStage)
      (here : Edge machineStage x x e) (j : ℕ) :
      word (Retry.ticks e here j) = List.replicate j e.val := by
    change (authentic _).map Subtype.val = _
    rw [Count.repeats,List.map_replicate]
  unfold job
  erw [Live.word_append]
  exact congrArg₂ List.append (rep pulse (x := retry) ⟨rfl⟩ k)
    (congrArg (enter.val :: ·) (rep stay (x := arrived) ⟨rfl⟩ n))

theorem length (k n : ℕ) :
    (word (job k n).block.val).length = k + (n+1) := by
  rw [exact_word,List.length_append,List.length_cons,List.length_replicate,List.length_replicate]

theorem more (k n : ℕ) :
    word (job k (n+1)).block.val = word (job k n).block.val ++ [stay.val] := by
  simp only [exact_word,List.replicate_succ',List.append_assoc,List.cons_append]

theorem count_forced {k r n m : ℕ}
    (h : word (job k n).block.val <+: word (job r m).block.val) : k = r := by
  rw [exact_word,exact_word] at h
  have diff : pulse.val ≠ enter.val := by
    intro same
    have wrong := congrArg Event.finish same
    change retry = arrived at wrong
    exact (by decide : Retry.retry ≠ arrived) wrong
  induction k generalizing r with
  | zero =>
    cases r with
    | zero => rfl
    | succ r =>
      simp only [List.replicate_zero,List.nil_append,List.replicate_succ,List.cons_append,
        List.cons_prefix_cons] at h
      exact False.elim (diff h.1.symm)
  | succ k ih =>
    cases r with
    | zero =>
      simp only [List.replicate_zero,List.nil_append,List.replicate_succ,List.cons_append,
        List.cons_prefix_cons] at h
      exact False.elim (diff h.1)
    | succ r =>
      simp only [List.replicate_succ,List.cons_append,List.cons_prefix_cons] at h
      exact congrArg Nat.succ (ih h.2)

theorem index_forced {i j : ℕ} (same : word (start i).block.val = word (start j).block.val) :
    i = j := by
  have counts := congrArg List.length same
  rw [length,length] at counts
  omega

theorem next_forced {i j : ℕ} {e : Firing machineStage}
    (h : word (start i).block.val ++ [e.val] <+: word (start j).block.val) :
    e = stay ∧ i < j := by
  have size := h.length_le
  rw [List.length_append,length,length,List.length_singleton] at size
  have le : i < j := by omega
  obtain ⟨tail,eq⟩ := h
  obtain ⟨r,rr⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt le)
  have positive : 0 < r := by omega
  rw [rr,exact_word,exact_word] at eq
  simp only [List.replicate_zero,List.nil_append,List.cons_append,List.append_assoc,
    List.replicate_add,List.cons.injEq,true_and] at eq
  have next := List.append_cancel_left eq
  cases r with
  | zero => contradiction
  | succ n => exact ⟨Subtype.ext (List.cons.inj next).1,le⟩

def initial (k : ℕ) : Output (id : State machineStage → State machineStage) enter :=
  (job k 0).block

def later : Output (id : State machineStage → State machineStage) stay := single stay rfl

end Wait

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online
