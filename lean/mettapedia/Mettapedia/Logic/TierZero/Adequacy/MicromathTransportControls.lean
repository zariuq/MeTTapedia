module

public import Mettapedia.Logic.TierZero.Adequacy.MicromathFrames

/-! # Acceptance, aliasing, fresh-definition, sharing, and refusal controls for Micromath Tier-0

This module exercises:
1. Authored fresh definition crossing (`opaque`, chained `define`, downstream `sub1`/`sub2`,
   self-overwriting destination slots, and semantic conservativity).
2. Unset-slot defaults (`⟨0, 0, 0, 0⟩`) and total self-aliasing (`subst1`/`subst2` with
   `main = left = right = result = dest = 99`).
3. Forward-reference boundary (`proj1`/`proj2`/`refl` on unissued symbols accepted; `define`
   refused on every forward operand position `f`, `x`, `y`).
4. All 14 single-guard mutations (7 for `sub1`, 7 for `sub2`), premise reordering, out-of-bounds
   parent citations, ill-formed histories, opaque-index definition attempts, forged conclusions,
   wrong roots, bad suffixes, premature frame returns, and unknown flat rows.
5. Exact sharing comparison across DAG, Flat, Cited Frames, and Uncached Frames, plus full
   round-trip decoding (`fromDAG?`, `fromFlat?`, `fromFrames?`) and executable slot recompilation
   (`toInstructions?`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MicromathTransport.Controls

open Mettapedia.Languages.Micromath
open Mettapedia.Languages.Micromath.ModelExtension
open Mettapedia.Languages.Micromath.InstructionSemantics
open Mettapedia.Logic
open TierZero.Scoped

/-! ## 1. Authored fresh definitions, chained superposition, and self-overwrite -/

/-- Introduce opaque `2`, define `3(a,b) := 2(b,a)` and `4(a,b) := 3(b,a)`, prove `4 = 2`
via `subst1`, then recover `4 = 3(1,0)` via `subst2` with self-overwrite into slot `0`,
alongside a forward-referenced projection on unissued symbols `17, 19`. -/
def freshDefStream : List Instruction :=
  [ .opaque,                      -- frontier 1 -> 2 (opaque symbol 2)
    .define 2 1 0 0,              -- frontier 2 -> 3, slot 0 := ⟨3, 2, 1, 0⟩
    .define 3 1 0 1,              -- frontier 3 -> 4, slot 1 := ⟨4, 3, 1, 0⟩
    .infer (.proj2 1 0) 2,        -- slot 2 := ⟨0, 1, 1, 0⟩
    .infer (.proj1 1 0) 3,        -- slot 3 := ⟨1, 0, 1, 0⟩
    .infer (.subst1 0 2 3 1) 4,   -- slot 4 := ⟨4, 2, 0, 1⟩ (4 = 2)
    .infer (.subst2 0 2 3 4) 0,   -- self-overwrite dest=main=0 := ⟨4, 3, 1, 0⟩
    .infer (.proj1 17 19) 5 ]     -- forward-referenced unissued symbols accepted

theorem freshDef_all_backends_agree :
    (replayStream .dag freshDefStream).map (fun s => (s.frontier, s.slot 0, s.slot 4, s.slot 5)) =
      some (4, ⟨4, 3, 1, 0⟩, symbolEquality 4 2, projectionFirst 17 19) ∧
    (replayStream .flat freshDefStream).map (fun s => (s.frontier, s.slot 0, s.slot 4, s.slot 5)) =
      some (4, ⟨4, 3, 1, 0⟩, symbolEquality 4 2, projectionFirst 17 19) ∧
    (replayStream .frames freshDefStream).map (fun s => (s.frontier, s.slot 0, s.slot 4, s.slot 5)) =
      some (4, ⟨4, 3, 1, 0⟩, symbolEquality 4 2, projectionFirst 17 19) := by
  decide +kernel

theorem freshDef_matches_instructionSemantics :
    (freshDefStream.foldlM InstructionSemantics.step InstructionSemantics.initial).map
        (fun s => (s.frontier, s.slot 0, s.slot 4, s.slot 5)) =
      some (4, ⟨4, 3, 1, 0⟩, symbolEquality 4 2, projectionFirst 17 19) := by
  decide +kernel

/-- Extract the verified Tier-0 certificate for slot 4 (`4 = 2`) from `freshDefStream`. -/
def freshDefCert? : Option (DeclHistory × Certificate × Claim) :=
  (replayStream .dag freshDefStream).map fun st =>
    (st.history, (st.journal.toList, st.slotAddr 4), st.slot 4)

def freshDefRoundTripsOk : Bool :=
  match freshDefCert? with
  | none => false
  | some (H, cert, claim) =>
      let T := theory H []
      let g := graph H [] cert.1
      let dagCert := fromDAG? H [] g (cert.1.map (·.origin)) (.node cert.2) claim
      let flatCert := fromFlat? H [] (Flat.keysOf T g) (Flat.emit T 0 g)
        (cert.1.map (·.origin)) (.node cert.2) claim
      let frameCert := (toFrames? H [] cert claim).bind fun cs =>
        fromFrames? H [] cs (fun i => ("frame", i)) claim
      let recompiled := (toInstructions? H cert).bind fun (ops, dest) =>
        (ops.foldlM InstructionSemantics.step InstructionSemantics.initial).map fun s =>
          (s.frontier, s.slot dest)
      dagCert.isSome && flatCert.isSome && frameCert.isSome &&
        (recompiled == some (H.frontier, claim))

theorem freshDef_round_trips_all_presentations : freshDefRoundTripsOk = true := by
  decide +kernel

/-! ## 2. Unset-slot default `(0,0,0,0)` and total self-aliasing -/

def unsetAliasStream : List Instruction :=
  [ .infer (.subst1 99 99 99 99) 99,
    .infer (.subst2 99 99 99 99) 99 ]

theorem unset_alias_all_backends :
    (replayStream .dag unsetAliasStream).map (fun s => (s.frontier, s.slot 99, s.slot 123)) =
      some (1, projectionFirst 0 0, projectionFirst 0 0) ∧
    (replayStream .flat unsetAliasStream).map (fun s => (s.frontier, s.slot 99, s.slot 123)) =
      some (1, projectionFirst 0 0, projectionFirst 0 0) ∧
    (replayStream .frames unsetAliasStream).map (fun s => (s.frontier, s.slot 99, s.slot 123)) =
      some (1, projectionFirst 0 0, projectionFirst 0 0) := by
  decide +kernel

/-! ## 3. Forward-reference boundary: projections accepted, forward defines refused -/

theorem forward_reference_boundary :
    (replayStream .dag [.infer (.proj1 500 600) 0, .infer (.proj2 600 700) 1,
      .infer (.refl 800) 2]).isSome = true ∧
    (replayStream .dag [.define 2 0 1 0]).isNone = true ∧
    (replayStream .dag [.define 0 2 1 0]).isNone = true ∧
    (replayStream .dag [.define 0 1 2 0]).isNone = true ∧
    (replayStream .flat [.define 2 0 1 0]).isNone = true ∧
    (replayStream .frames [.define 0 2 1 0]).isNone = true := by
  decide +kernel

/-! ## 4. Ill-formed history, opaque-index definition, and forged-conclusion refusals -/

def badHistory : DeclHistory := [.define 2 0 1]
def opaqueHistory : DeclHistory := [.opaque]

theorem ill_formed_history_refused :
    let r : Receipt := ⟨ModelExtension.definition 1 2 0 1, .definition 0, [], ("bad", 0)⟩
    (execute badHistory [] .dag [] r).isNone = true ∧
    (execute badHistory [] .flat [] r).isNone = true ∧
    (execute badHistory [] .frames [] r).isNone = true ∧
    (toFrames? badHistory [] ([r], 0) r.conclusion).isNone = true := by
  decide +kernel

theorem opaque_slot_definition_refused :
    let r : Receipt := ⟨ModelExtension.definition 1 0 0 1, .definition 0, [], ("bad", 0)⟩
    (execute opaqueHistory [] .dag [] r).isNone = true ∧
    (execute opaqueHistory [] .flat [] r).isNone = true ∧
    (execute opaqueHistory [] .frames [] r).isNone = true := by
  decide +kernel

/-! ## 5. All 14 single-guard mutations (7 for `sub1`, 7 for `sub2`) refused on all 3 backends -/

/-- Base valid fixture for `sub1` (`[main, left, right, result]`) using distinct symbols `0..8`,
with sentinel symbol `9` used to break one guard equality at a time. -/
def sub1Fixture (idx : Nat) : List Claim :=
  let c0 : Claim := ⟨3, 0, 1, 2⟩
  let c1 : Claim := if idx = 0 then ⟨6, 9, 4, 5⟩ else ⟨6, 1, 4, 5⟩
  let c2 : Claim :=
    if idx = 1 then ⟨7, 9, 4, 5⟩
    else if idx = 2 then ⟨7, 2, 9, 5⟩
    else if idx = 3 then ⟨7, 2, 4, 9⟩
    else ⟨7, 2, 4, 5⟩
  let c3 : Claim :=
    if idx = 4 then ⟨8, 9, 4, 5⟩
    else if idx = 5 then ⟨8, 3, 9, 5⟩
    else if idx = 6 then ⟨8, 3, 4, 9⟩
    else ⟨8, 3, 4, 5⟩
  [c0, c1, c2, c3]

def sub2Fixture (idx : Nat) : List Claim :=
  let c0 : Claim := ⟨3, 0, 1, 2⟩
  let c1 : Claim := if idx = 0 then ⟨6, 9, 4, 5⟩ else ⟨6, 1, 4, 5⟩
  let c2 : Claim :=
    if idx = 1 then ⟨7, 9, 4, 5⟩
    else if idx = 2 then ⟨7, 2, 9, 5⟩
    else if idx = 3 then ⟨7, 2, 4, 9⟩
    else ⟨7, 2, 4, 5⟩
  let c3 : Claim :=
    if idx = 4 then ⟨8, 9, 6, 7⟩
    else if idx = 5 then ⟨8, 0, 9, 7⟩
    else if idx = 6 then ⟨8, 0, 6, 9⟩
    else ⟨8, 0, 6, 7⟩
  [c0, c1, c2, c3]

def checkSub1Mut (b : Backend) (idx : Nat) : Bool :=
  match sub1Fixture idx with
  | [c0, c1, c2, c3] =>
      let r : Receipt := ⟨⟨8, 0, 6, 7⟩, .sub1 c0 c1 c2 c3, [0, 1, 2, 3], ("mut1", idx)⟩
      (execute [] [] b [c0, c1, c2, c3] r).isSome
  | _ => false

def checkSub2Mut (b : Backend) (idx : Nat) : Bool :=
  match sub2Fixture idx with
  | [c0, c1, c2, c3] =>
      let r : Receipt := ⟨⟨8, 3, 4, 5⟩, .sub2 c0 c1 c2 c3, [0, 1, 2, 3], ("mut2", idx)⟩
      (execute [] [] b [c0, c1, c2, c3] r).isSome
  | _ => false

theorem sub1_valid_baseline_accepted_all_backends :
    checkSub1Mut .dag 99 = true ∧ checkSub1Mut .flat 99 = true ∧ checkSub1Mut .frames 99 = true := by
  decide +kernel

theorem sub2_valid_baseline_accepted_all_backends :
    checkSub2Mut .dag 99 = true ∧ checkSub2Mut .flat 99 = true ∧ checkSub2Mut .frames 99 = true := by
  decide +kernel

theorem sub1_all_seven_guard_mutations_refused :
    (List.range 7).all (fun m =>
      !checkSub1Mut .dag m && !checkSub1Mut .flat m && !checkSub1Mut .frames m) = true := by
  decide +kernel

theorem sub2_all_seven_guard_mutations_refused :
    (List.range 7).all (fun m =>
      !checkSub2Mut .dag m && !checkSub2Mut .flat m && !checkSub2Mut .frames m) = true := by
  decide +kernel

/-! ## 6. Reordered parents, OOB parents, forged conclusion, wrong root, bad suffix, frames/flat decode refusals -/

def structuralRefusalsOk : Bool :=
  match sub1Fixture 99 with
  | [c0, c1, c2, c3] =>
    let cache := [c0, c1, c2, c3]
    let swapped : Receipt := ⟨⟨8, 0, 6, 7⟩, .sub1 c0 c1 c2 c3, [0, 2, 1, 3], ("swap", 0)⟩
    let oob : Receipt := ⟨⟨8, 0, 6, 7⟩, .sub1 c0 c1 c2 c3, [0, 1, 2, 9], ("oob", 0)⟩
    let forged : Receipt := ⟨⟨9, 0, 6, 7⟩, .sub1 c0 c1 c2 c3, [0, 1, 2, 3], ("forged", 0)⟩
    (execute [] [] .dag cache swapped).isNone &&
    (execute [] [] .flat cache swapped).isNone &&
    (execute [] [] .frames cache swapped).isNone &&
    (execute [] [] .dag cache oob).isNone &&
    (execute [] [] .flat cache oob).isNone &&
    (execute [] [] .frames cache oob).isNone &&
    (execute [] [] .dag cache forged).isNone &&
    (execute [] [] .flat cache forged).isNone &&
    (execute [] [] .frames cache forged).isNone &&
    (fromFrames? [] [] [.ret] (fun i => ("f", i)) (projectionFirst 0 0)).isNone &&
    (fromFlat? [] [] [] [(0, [])] [("f", 0)] (.node 0) (projectionFirst 0 0)).isNone
  | _ => false

theorem structural_refusals : structuralRefusalsOk = true := by
  decide +kernel

theorem assumption_refused_by_toInstructions :
    let r : Receipt := ⟨⟨2, 0, 0, 1⟩, .assumption ⟨2, 0, 0, 1⟩, [], ("ax", 0)⟩
    (toInstructions? [] ([r], 0)).isNone = true := by
  decide +kernel

/-! ## 7. Sharing control: DAG / Flat / Cited Frames stay linear while Uncached Frames expand -/

/-- Stacked 4-way self-reuse: each step cites the previous receipt four times (`4^3 = 64` leaf
calls in uncached frames vs. `4` DAG nodes / `4` flat rows / `36` cited-frame commands). -/
def sharedReuseStream : List Instruction :=
  [ .infer (.subst1 0 0 0 0) 0,
    .infer (.subst1 0 0 0 0) 0,
    .infer (.subst1 0 0 0 0) 0 ]

def sharingMetrics? : Option (Nat × Nat × Nat × Nat) :=
  (replayStream .dag sharedReuseStream).bind fun st =>
    let cert : Certificate := (st.journal.toList, st.slotAddr 0)
    let claim := st.slot 0
    let dagNodes := st.journal.size
    let flatRows := (Flat.emit (theory st.history []) 0 (graph st.history [] cert.1)).length
    let citedCmds := citedCommandCount cert.1
    (toFrames? st.history [] cert claim).map fun uncachedTape =>
      (dagNodes, flatRows, citedCmds, uncachedTape.length)

theorem sharing_vs_uncached_expansion :
    sharingMetrics? = some (4, 4, 36, 171) := by
  decide +kernel

/-! ## 8. Axiom audit on core transport, frame, and bisimulation theorems -/

#print axioms DeclHistory.extend_conservative_prefix
#print axioms checkCertificate_forces
#print axioms checkCertificate_conservative
#print axioms execute_receipt
#print axioms executeAtParents_eq
#print axioms check_graph
#print axioms check_flat
#print axioms forward
#print axioms backward
#print axioms between
#print axioms replayStream_backend_eq
#print axioms replayStream_bisim
#print axioms replayStream_slot_checked
#print axioms replayStream_slot_forces
#print axioms replayStream_slot_conservative
#print axioms frames_of_certificate
#print axioms graph_round_trip
#print axioms flat_round_trip
#print axioms fromFrames_checked
#print axioms toInstructions_sound

end Mettapedia.Logic.TierZero.Adequacy.MicromathTransport.Controls
