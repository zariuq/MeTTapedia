module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.JointRoundFiring
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RoundExploration

/-! # The finite scheduling control as complete labelled executions
The operational side issues the specified existing rule firing, checks its
ordinary admission, and starts the next event in the actual result. It
does not call the finite scheduler. Its final knowledge is part of the
comparison; a refusal is absence of a full execution of that schedule. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.JointRound.Model
open RuleDomains RuleDomains.ClosedValues
open Mettapedia.Algorithms.Compression.FramedTree (Tree)

inductive Issued : State T Nat → List Nat → State T Nat → Prop where
  | nil : Issued st [] st
  | cons {s : Finset Nat} {k : EquationStore Tree} {i : Nat}
      (ready : (event.{0} i).Admits ground (source s k))
      (later : Issued ((event.{0} i).result ground (source s k)) rest out) :
      Issued (source s k) (i::rest) out

theorem issued_fires {start finish : State T Nat} {ids : List Nat} (issued : Issued start ids finish) :
    Relation.ReflTransGen (fun s t => Fires (E := Extensions.identity.{0,0,0,0} ground) (.roots program) ground s t (fun _ => true,fun _ _ _ => true)) start finish := by
  induction issued with
  | nil => exact .refl
  | cons ready _ ih => exact .head ((roots_exact ..).mpr ⟨_,ready,rfl⟩) ih

theorem run_exact (ids : List Nat) (s : Finset Nat) (k : EquationStore Tree)
    (legal : ∀ i ∈ ids, i < 3) (known : ground.Models (a := ()) (b := ()) () k) (out : State T Nat) :
    Issued (source s k) ids out ↔
      ∃ last, run exampleStep s ids = some last ∧ out = source last (k ++ ids.flatMap delta) := by
  induction ids generalizing s k with
  | nil =>
    constructor
    · intro yes; cases yes; exact ⟨s,rfl,by simp⟩
    · rintro ⟨z,ok,rfl⟩; cases ok; simpa using Issued.nil (st := source s k)
  | cons i ids ih =>
    have index := legal i (.head _)
    have rest : ∀ j ∈ ids, j < 3 := fun j h => legal j (.tail _ h)
    cases h : exampleStep s i with
    | none =>
      constructor
      · intro yes; cases yes with
        | cons ready _ => have bad := (admitted_iff s k i index known).mp ready; simp [h] at bad
      · simp [run,h]
    | some mid =>
      have step := actual_result s k i index h
      have forward := ih mid (k++delta i) rest (knowledge_after i known)
      constructor
      · intro yes; cases yes with
        | cons _ after =>
          rw [step] at after
          simpa [run,h,List.append_assoc] using forward.mp after
      · intro result
        have tail : Issued (source mid (k++delta i)) ids out := forward.mpr (by simpa [run,h,List.append_assoc] using result)
        rw [← step] at tail
        exact .cons ((admitted_iff s k i index known).mpr (by simp [h])) tail

theorem cube_preserves_answers {s : Finset Nat} {k : EquationStore Tree} {b : Finset Nat}
    (known : ground.Models (a := ()) (b := ()) () k) (bounded : ∀ i ∈ b, i < 3)
    (valid : check exampleStep s b = true) {l r : List Nat} (p : l.Perm r)
    (nd : l.Nodup) (within : l.toFinset ⊆ b) {first : State T Nat} (hasLeft : Issued (source s k) l first) :
    ∃ last, Issued (source s k) r last ∧ first.present = last.present ∧ first.label = last.label ∧
      first.knowledge.Perm last.knowledge := by
  have legalL := fun i (h : i ∈ l) => bounded i (within (List.mem_toFinset.mpr h))
  have legalR := fun i (h : i ∈ r) => legalL i (p.mem_iff.mpr h)
  obtain ⟨live,yes,rfl⟩ := (run_exact l s k legalL known first).mp hasLeft
  have eq := permuted_batch valid p nd within
  exact ⟨_,(run_exact r s k legalR known _).mpr ⟨live,eq ▸ yes,rfl⟩,rfl,rfl,
    (p.flatMap_right delta).append_left k⟩

theorem cannot_drop_refusal :
    let s : Finset Nat := {0,1}
    (¬ ∃ out, Issued (source s []) [0,1,2] out) ∧
      ∃ out, Issued (source s []) [2,0,1] out ∧ out.present = {2} := by
  intro s
  have known : ground.Models (a := ()) (b := ()) () [] := fun _ h => nomatch h
  constructor
  · rintro ⟨out,h⟩
    obtain ⟨z,found,_⟩ := (run_exact [0,1,2] s [] (by simp) known out).mp h
    have none_ : run exampleStep s [0,1,2] = none := by decide_cbv
    rw [none_] at found; contradiction
  · exact ⟨_,(run_exact [2,0,1] s [] (by simp) known _).mpr ⟨{2},by decide_cbv,rfl⟩,rfl⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.JointRound.Model
