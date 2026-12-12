module

public import Mettapedia.GSLT.Compilation.ProgramTextStoreOrder

/-! # The cost of the first promised halt

If a designated halt will occur, a positive set store cannot reach a
fixed point earlier. Two implementations which agree on the designated
halt at every snapshot therefore stop on the same paid inspection,
even when their private stores differ.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ProgramText.Execution
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (isGroundAtom)
open EvaluationLocalWords.FiniteRounds

def hasHalt (rules : List Rule) (initial halts : List Atom) (n) :=
  halts.any (stage rules (begin_ initial) n).rows.contains

theorem first_halt_cost {rules initial halts n} (good : rules.all covered = true)
    (ground : ∀ a ∈ initial, isGroundAtom a = true)
    (earliest : ∀ j < n, hasHalt rules initial halts j = false) (final : hasHalt rules initial halts n = true) :
    let runAt := fun k => Observer.run (advance rules) halts k (begin_ initial)
    (∀ k ≤ n, runAt k = ⟨k+1,k,none⟩) ∧
    ∀ extra, runAt (n+1+extra) = ⟨n+1,n+1,some (stage rules (begin_ initial) n).rows⟩ := by
  intro runAt
  have terminal : Observer.terminalAt (advance rules) halts (begin_ initial) n = true := by
    change (hasHalt rules initial halts n || _) = true; simp [final]
  have early (j) (lt : j < n) : Observer.terminalAt (advance rules) halts (begin_ initial) j = false := by
    let at_ := stage rules (begin_ initial)
    have absent := earliest j lt
    have growing : (at_ (j+1)).rows.all (at_ j).rows.contains = false := by
      apply Bool.eq_false_iff.mpr
      intro fixed
      obtain ⟨v,selected,present⟩ := List.any_eq_true.mp final
      have prior := fixed_contains good ground fixed n v (List.contains_iff_mem.mp present)
      have contrary : hasHalt rules initial halts j = true :=
        List.any_eq_true.mpr ⟨v,selected,List.contains_iff_mem.mpr prior⟩
      rw [absent] at contrary; contradiction
    change (hasHalt rules initial halts j || (at_ (j+1)).rows.all (at_ j).rows.contains) = false
    simp [absent,growing]
  exact ⟨fun k le => Observer.exhausted (fun j lt => early j (lt_of_lt_of_le lt le)),Observer.finishes early terminal⟩

end Mettapedia.GSLT.Compilation.ProgramText.Execution
