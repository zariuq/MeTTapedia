module

public import Mettapedia.Machines.TIsa.Cursors.MatchColumns

/-!
# An enumerated snapshot and a two-read loop

The code is the same `emitJoinLoop` that runs on a pair of existing
indexes. Building the columns discharges the two `SortedIndex`
obligations. There is no extra conversion or validation step at each
handoff. The machine clock starts after placement, so sorting and the
cost of the two single-pattern matches are separate.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Cursors.MatchColumns

open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedScalar (Code)
open StoreInstructions
open MemoryBinding (Native)
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Sources
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Equivalence.Lanes (answers)
attribute [local instance] X86Memory.ordinary

universe uO uV uP uT

variable {O : Type uO} {V : Type uV} {T : Type uT} {P : Type uP}
    [DecidableEq O] [DecidableEq V]
    {L : TermLayer V T P} {m : Matcher V T P} {label : O → T} {xs : List O} {p q t : P}
    {kx ky vx vy : Subst V T → Word} {decode : Word × Word → T}

variable (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers)
    (vector : VectorOpcodeHandlers) {image : NativeImage.View} {base : BitVec 48}
    {condition : Comparison} {start finished : ℕ}

/-- On any placement of the emitted loop, fetches observe precisely the
pairs of the two columns constructed from the input occurrences. The
decoded pairs are the source answer bag modulo the term theory. The
execution bound counts *all* multiplicities. -/
theorem emitted_match
    (sound : Matcher.Sound L m) (complete : Matcher.Complete L m)
    (minimal : Matcher.Minimal L m) (distinct : xs.Nodup)
    (encoding : Encoding L m label xs.toFinset p q t (number kx) (number ky) vx vy decode)
    (a : Storage (entries m label xs p kx).length)
    (b : Storage (entries m label xs q ky).length)
    (extent : start + 662 ≤ image.size) (target : finished ≤ image.size)
    (leaves : finished < start ∨ start + 662 ≤ finished) (short : image.size < 2 ^ 31)
    (code : Code image start (emitJoinLoop condition start finished))
    (beside : ColumnsBeside image base (build m label xs p kx vx a) (build m label xs q ky vy b))
    {initial : Native}
    (called : JoinCalled image base condition start (build m label xs p kx vx a)
      (build m label xs q ky vy b) .all initial) :
    let x := place (entries m label xs p kx) kx a
    let y := place (entries m label xs q ky) ky b
    let pairs := handedOver (build m label xs p kx vx a) (build m label xs q ky vy b)
    let result := answers L m label (matchBoth p q [t]) xs.toFinset
    ∃ clock : ℕ → ℕ,
      (∀ n ≤ pairs.length, ∀ pair,
        HandsPair other extra vector image base start (clock n) initial pair ↔
          pairs[n]? = some pair) ∧
      LeavesAfter other extra vector image base finished (clock pairs.length) initial ∧
      Multiset.Rel L.E (pairs.map decode : Multiset T) result ∧
      clock pairs.length ≤ (2 * (ordinals x.window).toFinset.card + 1) * turnPrice x y +
        47 * result.card + 10 := by
  let first := sorted m label xs p kx vx distinct a
  let second := sorted m label xs q ky vy distinct b
  have installed := joinLoop_of_emitted _ _ _ _ extent target leaves short code
  obtain ⟨step,exit,bag⟩ :=
    match_in_bytes other extra vector installed beside sound complete minimal encoding first second called
  exact ⟨joinClock first.ascends second.ascends .all, step, exit, bag,
    match_cost_le sound complete minimal encoding first second⟩

end Mettapedia.Machines.TIsa.Cursors.MatchColumns
