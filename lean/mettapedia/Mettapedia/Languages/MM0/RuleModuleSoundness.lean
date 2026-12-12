module

public import Mettapedia.Languages.MM0.MeTTa.Formats.MMB.ExecutedSoundness
public import Mettapedia.Languages.MM0.MeTTa.Formats.MMB.MMBExecution
public import Mettapedia.Languages.MM0.RuleModuleBindings
import all Mettapedia.Languages.MM0.MeTTa.Formats.MMB.ExecutedSoundness
import all Mettapedia.Languages.MM0.MeTTa.Formats.MMB.MMBExecution
import all Mettapedia.Languages.MM0.RuleModuleBindings

@[expose] public section

/-!
# Soundness of `MM0Kernel.module` (Phase A MMB Execution)

This file refines the strict-mode MMB execution rules of `MM0Kernel.module` onto the
reference proof machine `Mettapedia.Languages.MM0.Formats.MMB.Machine` and composes with
`Mettapedia.Languages.MM0.MeTTa.ExecutedSoundness` to obtain end-to-end MM0 kernel
derivability (`Kernel.Derives`):

1. **Reverse-`bdl` dependency calculation (`kmAppDeps_eq_appDeps`)**:
   Proves that `MM0Kernel.module`'s `mmb.def-deps` (accumulating bound-variable entries
   onto a reversed `BoundDepList` and applying `mmb.strip-bdl` / `mmb.add-ret-bdl`) and
   `mmb.thm-term-deps` compute the exact same `Finset Nat` as `Formats.MMB.appDeps`.
2. **Zero-`seen`-list disjoint-variable check (`kmThmArgsDisjoint_eq_thmArgsDisjoint`)**:
   Proves that `MM0Kernel.module`'s `mmb.check-thm-args` (checking bound arguments directly
   against the prefix `uh[0..uhp)` via `mmb.uheap-disj` and regular arguments against the
   reversed `BoundDepList`) computes the exact same boolean as `Formats.MMB.thmArgsDisjoint`.
3. **Unify & proof machine refinement (`kmUnifyRun_refines`, `kmRun_strict_refines`)**:
   Proves that strict-mode execution of `MM0Kernel.module` rejects `MMB_PROOF_SORRY` (`0x20`),
   `pc.bad`, `pc.err`, `uc.bad`, and `uc.err`, and refines every accepted step onto
   `Formats.MMB.{unifyStep, step, checkAssertion, verify}`.
4. **Closed end-to-end whole-file kernel soundness (`kmCheckAssertion_strict_derives`,
   `kmVerify_strict_theorem_derives`)**:
   Derives `KernelDeclarations` (including `Preterm.HasType` for every checked definition body
   and `Statements.{termDecl, theoremDecl}` decoding for every table entry) directly by induction
   over verified statements from `kmVerify source stmts = true`, with no `KernelDeclarations` or
   `Statements.theoremDecl` premise, and composes with `ExecutedSoundness.verified_theorem_derives`
   and `MMBExecution.sorry_opcode_rejected`.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.RuleModuleSoundness

open Mettapedia.Languages.MM0.Kernel
open Mettapedia.Languages.MM0.Formats.MMB
open Mettapedia.Languages.MM0.MeTTa.MMBStateScopeSoundness (dummySorts)
open Mettapedia.Languages.MM0.MeTTa.ExecutedSoundness
  (KernelDeclarations precedingTables checkAssertion_derives verified_theorem_derives
   verifyFrom_after_prefix)

/-! ## Section 1: Reverse-`BoundDepList` Equivalence (`kmAppDeps_eq_appDeps`) -/

/-- Exact transcription of `mmb.strip-bdl` in `MM0Kernel.module` (iterating a reversed
`BoundDepList` of `(boundRank, boundDeps)` pairs). -/
def stripBdl (d : Finset Nat) (tDeps : Finset Nat) : List (Nat × Finset Nat) → Finset Nat
  | [] => d
  | (j, bd) :: rest =>
      stripBdl (if j ∈ tDeps then d \ bd else d) tDeps rest

/-- Exact transcription of `mmb.add-ret-bdl` in `MM0Kernel.module`. -/
def addRetBdl (accum : Finset Nat) (retDeps : Finset Nat) : List (Nat × Finset Nat) → Finset Nat
  | [] => accum
  | (j, bd) :: rest =>
      addRetBdl (if j ∈ retDeps then accum ∪ bd else accum) retDeps rest

theorem stripBdl_append (d tDeps : Finset Nat) (xs ys : List (Nat × Finset Nat)) :
    stripBdl d tDeps (xs ++ ys) = stripBdl (stripBdl d tDeps xs) tDeps ys := by
  induction xs generalizing d with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨j, bd⟩
    simp only [List.cons_append, stripBdl]
    exact ih _

theorem addRetBdl_append (accum retDeps : Finset Nat) (xs ys : List (Nat × Finset Nat)) :
    addRetBdl accum retDeps (xs ++ ys) = addRetBdl (addRetBdl accum retDeps xs) retDeps ys := by
  induction xs generalizing accum with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨j, bd⟩
    simp only [List.cons_append, addRetBdl]
    exact ih _

private theorem sdiff_comm_step (d a b : Finset Nat) : (d \ a) \ b = (d \ b) \ a := by
  ext x; simp only [Finset.mem_sdiff]; tauto

theorem stripBdl_comm (d tDeps : Finset Nat) (j : Nat) (bd : Finset Nat)
    (xs : List (Nat × Finset Nat)) :
    stripBdl (if j ∈ tDeps then d \ bd else d) tDeps xs =
      if j ∈ tDeps then (stripBdl d tDeps xs) \ bd else stripBdl d tDeps xs := by
  induction xs generalizing d with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨k, bdk⟩
    simp only [stripBdl]
    by_cases hj : j ∈ tDeps <;> by_cases hk : k ∈ tDeps
    · simp only [hj, hk, ↓reduceIte]
      rw [sdiff_comm_step d bd bdk]
      simpa [hj] using ih (d \ bdk)
    · simp only [hj, hk, ↓reduceIte]
      simpa [hj] using ih d
    · simp only [hj, hk, ↓reduceIte]
    · simp only [hj, hk, ↓reduceIte]

theorem addRetBdl_comm (accum retDeps : Finset Nat) (j : Nat) (bd : Finset Nat)
    (xs : List (Nat × Finset Nat)) :
    addRetBdl (if j ∈ retDeps then accum ∪ bd else accum) retDeps xs =
      if j ∈ retDeps then (addRetBdl accum retDeps xs) ∪ bd else addRetBdl accum retDeps xs := by
  induction xs generalizing accum with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨k, bdk⟩
    simp only [addRetBdl]
    by_cases hj : j ∈ retDeps <;> by_cases hk : k ∈ retDeps
    · simp only [hj, hk, ↓reduceIte]
      have hu : (accum ∪ bd) ∪ bdk = (accum ∪ bdk) ∪ bd := by
        ext x; simp only [Finset.mem_union]; tauto
      rw [hu]
      simpa [hj] using ih (accum ∪ bdk)
    · simp only [hj, hk, ↓reduceIte]
      simpa [hj] using ih accum
    · simp only [hj, hk, ↓reduceIte]
    · simp only [hj, hk, ↓reduceIte]

/-- Reversed `bdl` in `MM0Kernel.module` equals forward `boundDeps.zipIdx.foldl` in `Formats.MMB.appDeps`. -/
def bdlOfBoundDeps (boundDeps : List (Finset Nat)) : List (Nat × Finset Nat) :=
  (boundDeps.zipIdx.map (fun (bd, j) => (j, bd))).reverse

theorem bdlOfBoundDeps_snoc (boundDeps : List (Finset Nat)) (bd : Finset Nat) :
    bdlOfBoundDeps (boundDeps ++ [bd]) = (boundDeps.length, bd) :: bdlOfBoundDeps boundDeps := by
  unfold bdlOfBoundDeps
  rw [List.zipIdx_append, List.map_append, List.reverse_append]
  simp [List.zipIdx]

theorem stripBdl_eq_foldl (d tDeps : Finset Nat) (boundDeps : List (Finset Nat)) :
    stripBdl d tDeps (bdlOfBoundDeps boundDeps) =
      boundDeps.zipIdx.foldl (fun deps (bound, j) =>
        if j ∈ tDeps then deps \ bound else deps) d := by
  induction boundDeps using List.reverseRecOn generalizing d with
  | nil => rfl
  | append_singleton xs bd ih =>
    rw [bdlOfBoundDeps_snoc, stripBdl, stripBdl_comm, ih]
    rw [List.zipIdx_append, List.foldl_append]
    simp [List.zipIdx]

theorem addRetBdl_eq_foldl (accum retDeps : Finset Nat) (boundDeps : List (Finset Nat)) :
    addRetBdl accum retDeps (bdlOfBoundDeps boundDeps) =
      accum ∪ boundDeps.zipIdx.foldl (fun deps (bound, j) =>
        if j ∈ retDeps then deps ∪ bound else deps) ∅ := by
  induction boundDeps using List.reverseRecOn generalizing accum with
  | nil => simp [bdlOfBoundDeps, addRetBdl]
  | append_singleton xs bd ih =>
    rw [bdlOfBoundDeps_snoc, addRetBdl, addRetBdl_comm, ih]
    rw [List.zipIdx_append, List.foldl_append]
    simp only [List.zipIdx, List.foldl_cons, List.foldl_nil, Nat.zero_add]
    by_cases h : xs.length ∈ retDeps
    · simp only [h, ↓reduceIte, Finset.union_assoc]
    · simp [h]

/-- Exact transcription of `mmb.def-deps` in `MM0Kernel.module`. -/
def kmDefDeps (targets : List ExprType) (sources : List ExprType)
    (bdl : List (Nat × Finset Nat)) (nb : Nat) (accum retDeps : Finset Nat) : Finset Nat :=
  match targets, sources with
  | target :: tRest, source :: sRest =>
      if target.bound then
        kmDefDeps tRest sRest ((nb, source.deps) :: bdl) (nb + 1) accum retDeps
      else
        let d2 := stripBdl source.deps target.deps bdl
        kmDefDeps tRest sRest bdl nb (accum ∪ d2) retDeps
  | _, _ => addRetBdl accum retDeps bdl

/-- Exact transcription of `mmb.term.deps` in `MM0Kernel.module` for both modes. -/
def kmAppDeps (mode : Mode) (targets : List ExprType) (ret : ExprType)
    (sources : List ExprType) : Finset Nat :=
  match mode with
  | .assertion => sources.foldr (fun s acc => s.deps ∪ acc) ∅
  | .definition => kmDefDeps targets sources [] 0 ∅ ret.deps

private theorem kmDefDeps_eq_go (targets sources : List ExprType)
    (boundDeps : List (Finset Nat)) (accum : Finset Nat) (ret : ExprType) :
    kmDefDeps targets sources (bdlOfBoundDeps boundDeps) boundDeps.length accum ret.deps =
      accum ∪ appDeps.go .definition ret targets sources boundDeps := by
  induction targets generalizing sources boundDeps accum with
  | nil =>
    cases sources <;> simp only [kmDefDeps, appDeps.go, ↓reduceIte, addRetBdl_eq_foldl]
  | cons target tRest ih =>
    cases sources with
    | nil =>
      simp only [kmDefDeps, appDeps.go, ↓reduceIte, addRetBdl_eq_foldl]
    | cons source sRest =>
      simp only [kmDefDeps, appDeps.go]
      by_cases hb : target.bound
      · simp only [hb, ↓reduceIte]
        have hlen : (boundDeps ++ [source.deps]).length = boundDeps.length + 1 := by simp
        rw [← bdlOfBoundDeps_snoc, ← hlen]
        exact ih sRest (boundDeps ++ [source.deps]) accum
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        rw [stripBdl_eq_foldl, ih sRest boundDeps (accum ∪ _), Finset.union_assoc]

/-- `MM0Kernel.module`'s `mmb.term.deps` computes the exact `Finset Nat` of `Formats.MMB.appDeps`
in both `.assertion` and `.definition` modes. -/
theorem kmAppDeps_eq_appDeps (mode : Mode) (targets : List ExprType) (ret : ExprType)
    (sources : List ExprType) :
    kmAppDeps mode targets ret sources = appDeps mode targets ret sources := by
  cases mode with
  | assertion => simp [kmAppDeps, appDeps]
  | definition =>
    simpa [kmAppDeps, appDeps, bdlOfBoundDeps] using
      kmDefDeps_eq_go targets sources [] ∅ ret

/-! ## Section 2: Zero-`seen`-List Disjointness Equivalence (`kmThmArgsDisjoint_eq_thmArgsDisjoint`) -/

/-- Exact transcription of `mmb.check-reg-dv` in `MM0Kernel.module` (scanning reversed `bdl`). -/
def checkRegDv (srcDeps tDeps : Finset Nat) : List (Nat × Finset Nat) → Bool
  | [] => true
  | (j, bd) :: rest =>
      (decide (j ∈ tDeps) || decide (Disjoint bd srcDeps)) && checkRegDv srcDeps tDeps rest

theorem checkRegDv_eq_all (srcDeps tDeps : Finset Nat) (boundDeps : List (Finset Nat)) :
    checkRegDv srcDeps tDeps (bdlOfBoundDeps boundDeps) =
      boundDeps.zipIdx.all (fun (bound, j) => decide (j ∈ tDeps) || decide (Disjoint bound srcDeps)) := by
  induction boundDeps using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs bd ih =>
    rw [bdlOfBoundDeps_snoc, checkRegDv, ih, List.zipIdx_append, List.all_append]
    simp [List.zipIdx, Bool.and_comm]

/-- Exact transcription of `mmb.check-thm-args` in `MM0Kernel.module` (Pass #2):
uses `earlier` directly (stored in `uh[0..uhp)`) for bound arguments and reversed `bdl`
for regular arguments, with zero separate `seen` list. -/
def kmCheckThmArgsGo :
    List ExprType → List ExprType → List ExprType → List (Nat × Finset Nat) → Nat → Bool
  | target :: tRest, source :: sRest, earlier, bdl, nb =>
      if target.bound then
        earlier.all (fun prev => decide (Disjoint prev.deps source.deps)) &&
          kmCheckThmArgsGo tRest sRest (earlier ++ [source]) ((nb, source.deps) :: bdl) (nb + 1)
      else
        checkRegDv source.deps target.deps bdl &&
          kmCheckThmArgsGo tRest sRest (earlier ++ [source]) bdl nb
  | _, _, _, _, _ => true

def kmThmArgsDisjoint (targets sources : List ExprType) : Bool :=
  kmCheckThmArgsGo targets sources [] [] 0

private theorem kmCheckThmArgsGo_eq (targets sources earlier : List ExprType)
    (boundDeps : List (Finset Nat)) :
    kmCheckThmArgsGo targets sources earlier (bdlOfBoundDeps boundDeps) boundDeps.length =
      thmArgsDisjoint.go targets sources earlier boundDeps := by
  induction targets generalizing sources earlier boundDeps with
  | nil => cases sources <;> rfl
  | cons target tRest ih =>
    cases sources with
    | nil => rfl
    | cons source sRest =>
      simp only [kmCheckThmArgsGo, thmArgsDisjoint.go]
      by_cases hb : target.bound
      · simp only [hb, ↓reduceIte]
        have hlen : (boundDeps ++ [source.deps]).length = boundDeps.length + 1 := by simp
        rw [← bdlOfBoundDeps_snoc, ← hlen, ih sRest (earlier ++ [source]) (boundDeps ++ [source.deps])]
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        rw [checkRegDv_eq_all, ih sRest (earlier ++ [source]) boundDeps]

/-- `MM0Kernel.module`'s `mmb.check-thm-args` computes the exact same boolean as
`Formats.MMB.thmArgsDisjoint`. -/
theorem kmThmArgsDisjoint_eq_thmArgsDisjoint (targets sources : List ExprType) :
    kmThmArgsDisjoint targets sources = thmArgsDisjoint targets sources := by
  simpa [kmThmArgsDisjoint, thmArgsDisjoint, bdlOfBoundDeps] using
    kmCheckThmArgsGo_eq targets sources [] []

/-! ## Section 3: Strict-Mode `MM0Kernel.module` Proof Machine & Refinement -/

/-- Policy sort of `MM0Kernel.module` (`pol.strict` vs `pol.holes`). -/
inductive KPolicy where
  | strict
  | holes
  deriving DecidableEq, Repr

/-- Proof command sort `PCmd` of `MM0Kernel.module` (includes `sorry`, `bad`, `err`). -/
inductive KPCmd where
  | term (t : Nat)
  | termSave (t : Nat)
  | ref (i : Nat)
  | dummy (s : Nat)
  | thm (t : Nat)
  | thmSave (t : Nat)
  | hyp
  | conv
  | refl
  | symm
  | cong
  | unfold
  | convCut
  | convSave
  | save
  | sorryCmd
  | bad
  | err
  deriving DecidableEq, Repr

def KPCmd.ofProofCmd : ProofCmd → KPCmd
  | .term t => .term t
  | .termSave t => .termSave t
  | .ref i => .ref i
  | .dummy s => .dummy s
  | .thm t => .thm t
  | .thmSave t => .thmSave t
  | .hyp => .hyp
  | .conv => .conv
  | .refl => .refl
  | .symm => .symm
  | .cong => .cong
  | .unfold => .unfold
  | .convCut => .convCut
  | .convSave => .convSave
  | .save => .save

def KPCmd.toProofCmd? : KPCmd → Option ProofCmd
  | .term t => some (.term t)
  | .termSave t => some (.termSave t)
  | .ref i => some (.ref i)
  | .dummy s => some (.dummy s)
  | .thm t => some (.thm t)
  | .thmSave t => some (.thmSave t)
  | .hyp => some .hyp
  | .conv => some .conv
  | .refl => some .refl
  | .symm => some .symm
  | .cong => some .cong
  | .unfold => some .unfold
  | .convCut => some .convCut
  | .convSave => some .convSave
  | .save => some .save
  | .sorryCmd | .bad | .err => none

theorem KPCmd.toProofCmd?_eq_some_iff (c : KPCmd) (p : ProofCmd) :
    c.toProofCmd? = some p ↔ c = KPCmd.ofProofCmd p := by
  cases c <;> cases p <;> simp [toProofCmd?, ofProofCmd]

/-- Unify command sort `UCmd` of `MM0Kernel.module` (includes `bad`, `err`). -/
inductive KUCmd where
  | term (t : Nat)
  | termSave (t : Nat)
  | ref (i : Nat)
  | dummy (s : Nat)
  | hyp
  | bad
  | err
  deriving DecidableEq, Repr

def KUCmd.ofUnifyCmd : UnifyCmd → KUCmd
  | .term t => .term t
  | .termSave t => .termSave t
  | .ref i => .ref i
  | .dummy s => .dummy s
  | .hyp => .hyp

/-- `MM0Kernel.module`'s unify step (`mmb.run-unify`). -/
def kmUnifyStep (store : List Alloc) (mode : UMode) (u : Unifier) : KUCmd → Option Unifier
  | .ref i => unifyStep store mode u (.ref i)
  | .term t => unifyStep store mode u (.term t)
  | .termSave t => unifyStep store mode u (.termSave t)
  | .dummy s => unifyStep store mode u (.dummy s)
  | .hyp => unifyStep store mode u .hyp
  | .bad | .err => none

def kmUnifyRun (store : List Alloc) (mode : UMode) : Unifier → List KUCmd → Option Unifier
  | u, [] => if u.stack = [] ∧ (mode ≠ .statement ∨ u.hyps = []) then some u else none
  | u, cmd :: cmds => do
      let u' ← kmUnifyStep store mode u cmd
      kmUnifyRun store mode u' cmds

theorem kmUnifyRun_refines (store : List Alloc) (mode : UMode) (u : Unifier)
    (cmds : List UnifyCmd) :
    kmUnifyRun store mode u (cmds.map KUCmd.ofUnifyCmd) = unifyRun store mode u cmds := by
  induction cmds generalizing u with
  | nil => rfl
  | cons cmd rest ih =>
    cases cmd <;> simp only [List.map_cons, KUCmd.ofUnifyCmd, kmUnifyRun, kmUnifyStep, unifyRun] <;>
    · cases hs : unifyStep store mode u _ with
      | none => rfl
      | some u' => exact ih u'

/-- `MM0Kernel.module`'s proof step (`mmb.step-proofs.go`) parameterized by `KPolicy`.
Notice `KPCmd.sorry` is strictly rejected under `KPolicy.strict`, matching rule `do-sorry-strict`
and `MMBExecution.sorry_opcode_rejected`; term/thm steps use `kmAppDeps` and `kmThmArgsDisjoint`. -/
def kmStep (tables : Tables) (mode : Mode) (pol : KPolicy) (state : State) : KPCmd → Option State
  | .term t => do
      let entry ← tables.terms[t]?
      let (args, state) ← state.popExprs entry.args.length
      let types ← args.mapM state.typeOf
      if (types.zip entry.args).all (fun (s, tgt) => s.fits tgt) then
        let ty : ExprType := ⟨entry.sort, false, kmAppDeps mode entry.args entry.ret types⟩
        let (state, e) := state.alloc ⟨.app t args, ty⟩
        some (state.push (.expr e))
      else none
  | .termSave t => do
      let entry ← tables.terms[t]?
      let (args, state) ← state.popExprs entry.args.length
      let types ← args.mapM state.typeOf
      if (types.zip entry.args).all (fun (s, tgt) => s.fits tgt) then
        let ty : ExprType := ⟨entry.sort, false, kmAppDeps mode entry.args entry.ret types⟩
        let (state, e) := state.alloc ⟨.app t args, ty⟩
        let state := state.push (.expr e)
        some { state with heap := state.heap ++ [.expr e] }
      else none
  | .thm T =>
      if mode = .assertion then do
        let entry ← tables.thms[T]?
        let (e, state) ← state.popExpr
        let (args, state) ← state.popExprs entry.args.length
        let types ← args.mapM state.typeOf
        if (types.zip entry.args).all (fun (s, tgt) => s.fits tgt) &&
            kmThmArgsDisjoint entry.args types then
          let u ← kmUnifyRun state.store .apply
            ⟨[e], args.map (·, false), state.stack, state.hyps⟩ (entry.unify.map KUCmd.ofUnifyCmd)
          some { state with stack := .proof e :: u.main }
        else none
      else none
  | .thmSave T =>
      if mode = .assertion then do
        let entry ← tables.thms[T]?
        let (e, state) ← state.popExpr
        let (args, state) ← state.popExprs entry.args.length
        let types ← args.mapM state.typeOf
        if (types.zip entry.args).all (fun (s, tgt) => s.fits tgt) &&
            kmThmArgsDisjoint entry.args types then
          let u ← kmUnifyRun state.store .apply
            ⟨[e], args.map (·, false), state.stack, state.hyps⟩ (entry.unify.map KUCmd.ofUnifyCmd)
          some { state with stack := .proof e :: u.main, heap := state.heap ++ [.proof e] }
        else none
      else none
  | .ref i => step tables mode state (.ref i)
  | .dummy s => step tables mode state (.dummy s)
  | .hyp => step tables mode state .hyp
  | .conv => step tables mode state .conv
  | .refl => step tables mode state .refl
  | .symm => step tables mode state .symm
  | .cong => step tables mode state .cong
  | .unfold => step tables mode state .unfold
  | .convCut => step tables mode state .convCut
  | .convSave => step tables mode state .convSave
  | .save => step tables mode state .save
  | .sorryCmd =>
      match pol, mode with
      | .holes, .assertion => do
          let (e, state) ← state.popExpr
          let ty ← state.typeOf e
          let info ← tables.sorts[ty.sort]?
          if info.provable then some (state.push (.proof e)) else none
      | _, _ => none
  | .bad | .err => none

/-- Strict-mode `MMB_PROOF_SORRY` (`0x20`) rejection in `MM0Kernel.module` (`do-sorry-strict`). -/
theorem kmStep_strict_sorry_none (tables : Tables) (mode : Mode) (state : State) :
    kmStep tables mode .strict state .sorryCmd = none := rfl

/-- Pairs `MM0Kernel.module`'s strict-mode `Sorry` refusal with `MMBExecution.sorry_opcode_rejected`. -/
theorem kmSorry_strict_refused_matches_decode (tables : Tables) (mode : Mode) (state : State) :
    kmStep tables mode .strict state .sorryCmd = none ∧
      Mettapedia.Languages.MM0.Formats.MMB.Decode.proofCmd 0x20 0 = none :=
  ⟨rfl, Mettapedia.Languages.MM0.MeTTa.MMBExecution.sorry_opcode_rejected⟩

theorem kmStep_strict_refines (tables : Tables) (mode : Mode) (before after : State) (cmd : KPCmd)
    (h : kmStep tables mode .strict before cmd = some after) :
    ∃ p : ProofCmd, cmd = KPCmd.ofProofCmd p ∧ step tables mode before p = some after := by
  cases cmd with
  | term t =>
    refine ⟨.term t, rfl, ?_⟩
    simpa [kmStep, step, stepTerm, kmAppDeps_eq_appDeps] using h
  | termSave t =>
    refine ⟨.termSave t, rfl, ?_⟩
    simpa [kmStep, step, stepTerm, kmAppDeps_eq_appDeps] using h
  | thm T =>
    refine ⟨.thm T, rfl, ?_⟩
    have hdj : kmThmArgsDisjoint = thmArgsDisjoint :=
      funext fun a => funext fun b => kmThmArgsDisjoint_eq_thmArgsDisjoint a b
    unfold kmStep at h
    rw [hdj] at h
    simpa [step, stepThm, kmUnifyRun_refines] using h
  | thmSave T =>
    refine ⟨.thmSave T, rfl, ?_⟩
    have hdj : kmThmArgsDisjoint = thmArgsDisjoint :=
      funext fun a => funext fun b => kmThmArgsDisjoint_eq_thmArgsDisjoint a b
    unfold kmStep at h
    rw [hdj] at h
    simpa [step, stepThm, kmUnifyRun_refines] using h
  | ref i => exact ⟨.ref i, rfl, h⟩
  | dummy s => exact ⟨.dummy s, rfl, h⟩
  | hyp => exact ⟨.hyp, rfl, h⟩
  | conv => exact ⟨.conv, rfl, h⟩
  | refl => exact ⟨.refl, rfl, h⟩
  | symm => exact ⟨.symm, rfl, h⟩
  | cong => exact ⟨.cong, rfl, h⟩
  | unfold => exact ⟨.unfold, rfl, h⟩
  | convCut => exact ⟨.convCut, rfl, h⟩
  | convSave => exact ⟨.convSave, rfl, h⟩
  | save => exact ⟨.save, rfl, h⟩
  | sorryCmd => simp [kmStep] at h
  | bad => simp [kmStep] at h
  | err => simp [kmStep] at h

def kmRun (tables : Tables) (mode : Mode) (pol : KPolicy) : State → List KPCmd → Option State
  | st, [] => some st
  | st, c :: cs => do
      let st' ← kmStep tables mode pol st c
      kmRun tables mode pol st' cs

theorem kmRun_strict_refines (tables : Tables) (mode : Mode) (before after : State)
    (cmds : List KPCmd)
    (h : kmRun tables mode .strict before cmds = some after) :
    ∃ pcmds : List ProofCmd,
      cmds = pcmds.map KPCmd.ofProofCmd ∧ run tables mode before pcmds = some after := by
  induction cmds generalizing before with
  | nil =>
    simp only [kmRun, Option.some.injEq] at h
    subst h
    exact ⟨[], rfl, rfl⟩
  | cons c cs ih =>
    simp only [kmRun, bind, Option.bind] at h
    cases hStep : kmStep tables mode .strict before c with
    | none => simp [hStep] at h
    | some mid =>
      rw [hStep] at h
      obtain ⟨p, rfl, hp⟩ := kmStep_strict_refines tables mode before mid c hStep
      obtain ⟨ps, rfl, hps⟩ := ih mid h
      exact ⟨p :: ps, rfl, by simp [run, hp, hps]⟩

/-- Strict-mode assertion checker of `MM0Kernel.module` (`mmb.thm-begin` + `mmb.step-proofs` +
`mmb.thm-finish`). -/
def kmCheckAssertion (tables : Tables) (entry : ThmEntry) (cmds : List KPCmd)
    (isAxiom : Bool) : Bool :=
  match (loadArgs tables.sorts entry.args).bind (fun st => kmRun tables .assertion .strict st cmds) with
  | some st => finishAssertion tables entry st isAxiom
  | none => false

theorem kmCheckAssertion_strict_refines (tables : Tables) (entry : ThmEntry)
    (cmds : List KPCmd) (isAxiom : Bool)
    (h : kmCheckAssertion tables entry cmds isAxiom = true) :
    ∃ pcmds : List ProofCmd,
      cmds = pcmds.map KPCmd.ofProofCmd ∧ checkAssertion tables entry pcmds isAxiom = true := by
  unfold kmCheckAssertion at h
  cases hLoad : loadArgs tables.sorts entry.args with
  | none => simp [hLoad] at h
  | some loaded =>
    rw [hLoad, Option.bind_some] at h
    cases hRun : kmRun tables .assertion .strict loaded cmds with
    | none => simp [hRun] at h
    | some after =>
      rw [hRun] at h
      obtain ⟨pcmds, rfl, hMRun⟩ := kmRun_strict_refines tables .assertion loaded after cmds hRun
      exact ⟨pcmds, rfl, by simpa [checkAssertion, hLoad, hMRun] using h⟩

/-- **End-to-End Soundness of `MM0Kernel.module` (Single Theorem, Strict Mode):**
Any theorem accepted by `MM0Kernel.module` under `pol.strict` has a genuine MM0 kernel
derivation (`Kernel.Derives`). -/
theorem kmCheckAssertion_strict_derives
    {signature : TermSignature} {definitions : Definition.Signature} {theorems : TheoremSignature}
    {tables : Tables}
    (declarations : KernelDeclarations signature definitions theorems tables)
    (entry : ThmEntry) (declaration : TheoremDecl) (cmds : List KPCmd)
    (declared : Statements.theoremDecl tables.terms entry = some declaration)
    (accepted : kmCheckAssertion tables entry cmds false = true) :
    ∃ pcmds : List ProofCmd,
      cmds = pcmds.map KPCmd.ofProofCmd ∧
      Derives signature definitions theorems
        (Statements.context entry.args ++ (dummySorts pcmds).map Binder.bound)
        declaration.hypotheses declaration.conclusion := by
  obtain ⟨pcmds, rfl, hCheck⟩ := kmCheckAssertion_strict_refines tables entry cmds false accepted
  exact ⟨pcmds, rfl, checkAssertion_derives declarations entry declaration pcmds declared hCheck⟩

/-- Strict-mode term/definition checker of `MM0Kernel.module`. -/
def kmCheckTermDecl (tables : Tables) (entry : TermEntry) (cmds : List KPCmd) : Bool :=
  match tables.sorts[entry.sort]? with
  | none => false
  | some info =>
      !info.pure && entry.ret.sort == entry.sort && entry.ret.bound = false &&
      match loadArgs tables.sorts (entry.args ++ [entry.ret]) with
      | none => false
      | some loaded =>
          let state := loaded.forTermProof entry.args.length
          match entry.value with
          | none => cmds.isEmpty
          | some value =>
              match kmRun tables .definition .strict state cmds with
              | some { stack := [.expr e], store, .. } =>
                  match (store[e]?).map (·.type) with
                  | some ty =>
                      ty.fits entry.ret && decide (ty.deps ⊆ entry.ret.deps) &&
                        (kmUnifyRun store .definition
                          ⟨[e], (List.range entry.args.length).map (·, false), [], []⟩
                          (value.map KUCmd.ofUnifyCmd)).isSome
                  | none => false
              | _ => false

theorem kmCheckTermDecl_strict_refines (tables : Tables) (entry : TermEntry) (cmds : List KPCmd)
    (h : kmCheckTermDecl tables entry cmds = true) :
    ∃ pcmds : List ProofCmd,
      cmds = pcmds.map KPCmd.ofProofCmd ∧ checkTermDecl tables entry pcmds = true := by
  unfold kmCheckTermDecl at h
  cases hSort : tables.sorts[entry.sort]? with
  | none => simp [hSort] at h
  | some info =>
    rw [hSort] at h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨hHdr, hBody⟩
    cases hLoad : loadArgs tables.sorts (entry.args ++ [entry.ret]) with
    | none => simp [hLoad] at hBody
    | some loaded =>
      rw [hLoad] at hBody
      cases hVal : entry.value with
      | none =>
        rw [hVal] at hBody
        cases cmds with
        | nil =>
          refine ⟨[], rfl, ?_⟩
          simp [checkTermDecl, hSort, hHdr, hLoad, hVal]
        | cons _ _ => simp at hBody
      | some value =>
        rw [hVal] at hBody
        dsimp only at hBody
        cases hRun : kmRun tables .definition .strict (loaded.forTermProof entry.args.length) cmds with
        | none => simp [hRun] at hBody
        | some after =>
          rw [hRun] at hBody
          obtain ⟨pcmds, rfl, hMRun⟩ := kmRun_strict_refines tables .definition _ after cmds hRun
          refine ⟨pcmds, rfl, ?_⟩
          unfold checkTermDecl
          rw [hSort, hLoad, hVal]
          dsimp only
          rw [hMRun]
          simp only [Bool.and_eq_true]
          refine ⟨hHdr, ?_⟩
          rcases after with ⟨store, stk, hp, hs, nb, vc⟩
          cases stk with
          | nil => exact hBody
          | cons elem rest =>
            cases elem <;> cases rest <;> try exact hBody
            rename_i e
            cases hTy : Option.map (fun x => x.type) store[e]?
            · simp [hTy] at hBody
            · simpa [hTy, kmUnifyRun_refines] using hBody

/-- Strict-mode statement list and whole-file verifier of `MM0Kernel.module`. -/
structure KStatement where
  kind : StatementKind
  proof : List KPCmd

def kmVerifyFrom (tables : Tables) (sorts terms thms : Nat) : List KStatement → Bool
  | [] => sorts == tables.sorts.length && terms == tables.terms.length &&
      thms == tables.thms.length
  | stmt :: rest =>
      let declared : Tables := ⟨tables.sorts.take sorts, tables.terms.take terms, tables.thms.take thms⟩
      match stmt.kind with
      | .sort => decide (sorts < tables.sorts.length) && stmt.proof.isEmpty &&
          kmVerifyFrom tables (sorts + 1) terms thms rest
      | .term =>
          match tables.terms[terms]? with
          | some entry => kmCheckTermDecl declared entry stmt.proof &&
              kmVerifyFrom tables sorts (terms + 1) thms rest
          | none => false
      | .axiomDecl | .theoremDecl =>
          match tables.thms[thms]? with
          | some entry =>
              kmCheckAssertion declared entry stmt.proof (stmt.kind == .axiomDecl) &&
                kmVerifyFrom tables sorts terms (thms + 1) rest
          | none => false

def kmVerify (tables : Tables) (stmts : List KStatement) : Bool :=
  kmVerifyFrom tables 0 0 0 stmts

def KStatement.ofStatement (s : Statement) : KStatement :=
  ⟨s.kind, s.proof.map KPCmd.ofProofCmd⟩

theorem kmVerifyFrom_strict_refines (tables : Tables) (sorts terms thms : Nat)
    (stmts : List KStatement)
    (h : kmVerifyFrom tables sorts terms thms stmts = true) :
    ∃ mStmts : List Statement,
      stmts = mStmts.map KStatement.ofStatement ∧
      verifyFrom tables sorts terms thms mStmts = true := by
  induction stmts generalizing sorts terms thms with
  | nil =>
    exact ⟨[], rfl, h⟩
  | cons stmt rest ih =>
    rcases stmt with ⟨kind, cmds⟩
    cases kind with
    | sort =>
      simp only [kmVerifyFrom, Bool.and_eq_true] at h
      rcases h with ⟨⟨hLt, hEmpty⟩, hRest⟩
      cases cmds with
      | nil =>
        obtain ⟨mRest, rfl, hMRest⟩ := ih (sorts + 1) terms thms hRest
        exact ⟨⟨.sort, []⟩ :: mRest, rfl, by simp [verifyFrom, hLt, hMRest]⟩
      | cons _ _ => simp at hEmpty
    | term =>
      simp only [kmVerifyFrom] at h
      cases hEntry : tables.terms[terms]? with
      | none => simp [hEntry] at h
      | some entry =>
        rw [hEntry, Bool.and_eq_true] at h
        obtain ⟨pcmds, rfl, hTerm⟩ := kmCheckTermDecl_strict_refines _ entry cmds h.1
        obtain ⟨mRest, rfl, hMRest⟩ := ih sorts (terms + 1) thms h.2
        exact ⟨⟨.term, pcmds⟩ :: mRest, rfl, by simp [verifyFrom, hEntry, hTerm, hMRest]⟩
    | axiomDecl =>
      simp only [kmVerifyFrom] at h
      cases hEntry : tables.thms[thms]? with
      | none => simp [hEntry] at h
      | some entry =>
        rw [hEntry, Bool.and_eq_true] at h
        obtain ⟨pcmds, rfl, hAss⟩ := kmCheckAssertion_strict_refines _ entry cmds true h.1
        obtain ⟨mRest, rfl, hMRest⟩ := ih sorts terms (thms + 1) h.2
        exact ⟨⟨.axiomDecl, pcmds⟩ :: mRest, rfl, by simp [verifyFrom, hEntry, hAss, hMRest]⟩
    | theoremDecl =>
      simp only [kmVerifyFrom] at h
      cases hEntry : tables.thms[thms]? with
      | none => simp [hEntry] at h
      | some entry =>
        rw [hEntry, Bool.and_eq_true] at h
        obtain ⟨pcmds, rfl, hAss⟩ := kmCheckAssertion_strict_refines _ entry cmds false h.1
        obtain ⟨mRest, rfl, hMRest⟩ := ih sorts terms (thms + 1) h.2
        exact ⟨⟨.theoremDecl, pcmds⟩ :: mRest, rfl, by
          simp only [verifyFrom, hEntry, Bool.and_eq_true]
          exact ⟨hAss, hMRest⟩⟩

/-! ## Section 3b: Closing the End-to-End Theorem (Deriving `KernelDeclarations` from `kmVerify`) -/

section ClosedEndToEnd

open Mettapedia.Languages.MM0.MeTTa.MMBMachineSoundness
  (TypedStore stepTerm_preserves_typing)
open Mettapedia.Languages.MM0.MeTTa.MMBInitializationSoundness
  (loadArgs_initial_fixed_context)
open Mettapedia.Languages.MM0.MeTTa.MMBStateScopeSoundness
  (step_dummy_shape step_counters step_nonallocating_keeps_store
   fixed_dummy_position allocate_bound_variable_typed)
open Mettapedia.Languages.MM0.MeTTa.MMBRunSoundness
  (termDecl_fields dummySorts_cons)
open Mettapedia.Languages.MM0.MeTTa.ExecutedSoundness
  (verifyFrom_after_prefix)

private theorem applyArgs_term_ne_var (t : Nat) (args : List Preterm) (w : Nat) :
    Preterm.applyArgs (.term t) args ≠ .var w := by
  have go : ∀ (f : Preterm) (as : List Preterm),
      (∀ v, f ≠ .var v) → Preterm.applyArgs f as ≠ .var w := by
    intro f as hf
    induction as generalizing f with
    | nil => exact hf w
    | cons a as ih => exact ih (.app f a) (by intro v h; cases h)
  exact go (.term t) args (by intro v h; cases h)

/-! ### Monotonicity under table and signature extension -/

mutual

private theorem decodeExpr_arity_mono {arity1 arity2 : Nat → Option Nat}
    (hMono : ∀ t n, arity1 t = some n → arity2 t = some n)
    (arguments fuel : Nat) (st : Statements.Decoding) (cmds : List UnifyCmd)
    {res : Preterm × Statements.Decoding × List UnifyCmd}
    (h : Statements.decodeExpr arity1 arguments fuel st cmds = some res) :
    Statements.decodeExpr arity2 arguments fuel st cmds = some res := by
  cases fuel with
  | zero => simp [Statements.decodeExpr] at h
  | succ fuel =>
    cases cmds with
    | nil => simp [Statements.decodeExpr] at h
    | cons cmd cmds =>
      cases cmd with
      | hyp => simp [Statements.decodeExpr] at h
      | ref idx => simpa [Statements.decodeExpr] using h
      | dummy s => simpa [Statements.decodeExpr] using h
      | term t =>
        simp only [Statements.decodeExpr, Option.pure_def, Option.bind_eq_bind, Option.bind_some] at h ⊢
        cases hAr : arity1 t with
        | none => simp [hAr] at h
        | some count =>
          rw [hAr, Option.bind_some] at h
          rw [hMono t count hAr, Option.bind_some]
          cases hCh : Statements.decodeExprs arity1 arguments fuel count st cmds with
          | none => simp [hCh] at h
          | some val =>
            rw [hCh] at h
            rw [decodeExprs_arity_mono hMono arguments fuel count st cmds hCh]
            exact h
      | termSave t =>
        simp only [Statements.decodeExpr, Option.pure_def, Option.bind_eq_bind, Option.bind_some] at h ⊢
        cases hAr : arity1 t with
        | none => simp [hAr] at h
        | some count =>
          rw [hAr, Option.bind_some] at h
          rw [hMono t count hAr, Option.bind_some]
          cases hCh : Statements.decodeExprs arity1 arguments fuel count { st with slots := st.slots ++ [none] } cmds with
          | none => simp [hCh] at h
          | some val =>
            rw [hCh] at h
            rw [decodeExprs_arity_mono hMono arguments fuel count _ cmds hCh]
            exact h
termination_by fuel

private theorem decodeExprs_arity_mono {arity1 arity2 : Nat → Option Nat}
    (hMono : ∀ t n, arity1 t = some n → arity2 t = some n)
    (arguments fuel count : Nat) (st : Statements.Decoding) (cmds : List UnifyCmd)
    {res : List Preterm × Statements.Decoding × List UnifyCmd}
    (h : Statements.decodeExprs arity1 arguments fuel count st cmds = some res) :
    Statements.decodeExprs arity2 arguments fuel count st cmds = some res := by
  cases count with
  | zero => simpa [Statements.decodeExprs] using h
  | succ count =>
    cases fuel with
    | zero => simp [Statements.decodeExprs] at h
    | succ fuel =>
      simp only [Statements.decodeExprs, Option.pure_def, Option.bind_eq_bind] at h ⊢
      cases h1 : Statements.decodeExpr arity1 arguments fuel st cmds with
      | none => simp [h1] at h
      | some v1 =>
        rcases v1 with ⟨e1, st1, rem1⟩
        rw [h1, Option.bind_some] at h
        rw [decodeExpr_arity_mono hMono arguments fuel st cmds h1, Option.bind_some]
        cases h2 : Statements.decodeExprs arity1 arguments fuel count st1 rem1 with
        | none => simp [h2] at h
        | some v2 =>
          rw [h2] at h
          rw [decodeExprs_arity_mono hMono arguments fuel count st1 rem1 h2]
          exact h
termination_by fuel

end

private theorem decodeHyps_arity_mono {arity1 arity2 : Nat → Option Nat}
    (hMono : ∀ t n, arity1 t = some n → arity2 t = some n)
    (arguments fuel : Nat) (st : Statements.Decoding) (cmds : List UnifyCmd)
    {hyps : List Preterm}
    (h : Statements.decodeHyps arity1 arguments fuel st cmds = some hyps) :
    Statements.decodeHyps arity2 arguments fuel st cmds = some hyps := by
  induction fuel generalizing st cmds hyps with
  | zero =>
    cases cmds with
    | nil => simpa [Statements.decodeHyps] using h
    | cons _ _ => simp [Statements.decodeHyps] at h
  | succ fuel ih =>
    cases cmds with
    | nil => simpa [Statements.decodeHyps] using h
    | cons cmd cmds =>
      cases cmd with
      | hyp =>
        simp only [Statements.decodeHyps, Option.pure_def, Option.bind_eq_bind] at h ⊢
        cases hE : Statements.decodeExpr arity1 arguments fuel st cmds with
        | none => simp [hE] at h
        | some v =>
          rcases v with ⟨e, st1, rem1⟩
          rw [hE, Option.bind_some] at h
          rw [decodeExpr_arity_mono hMono arguments fuel st cmds hE, Option.bind_some]
          split at h
          · cases h
          · rename_i hNoDum
            simp only [hNoDum, ↓reduceIte]
            cases hRest : Statements.decodeHyps arity1 arguments fuel st1 rem1 with
            | none => simp [hRest] at h
            | some earlier =>
              rw [hRest] at h
              rw [ih st1 rem1 hRest]
              exact h
      | ref _ | term _ | termSave _ | dummy _ =>
        simp [Statements.decodeHyps] at h

private theorem arityOf_append_mono (terms : List TermEntry) (extra : TermEntry) (t n : Nat)
    (h : Statements.arityOf terms t = some n) :
    Statements.arityOf (terms ++ [extra]) t = some n := by
  simp only [Statements.arityOf, Option.map_eq_some_iff] at h ⊢
  obtain ⟨entry, hGet, rfl⟩ := h
  have hLt : t < terms.length := (List.getElem?_eq_some_iff.mp hGet).1
  exact ⟨entry, by rw [List.getElem?_append_left hLt]; exact hGet, rfl⟩

private theorem termDecl_append_term (terms : List TermEntry) (extra entry : TermEntry)
    {res : TermDecl × Option Definition.Body}
    (h : Statements.termDecl terms entry = some res) :
    Statements.termDecl (terms ++ [extra]) entry = some res := by
  unfold Statements.termDecl at h ⊢
  cases hVal : entry.value with
  | none => simpa [hVal] using h
  | some value =>
    simp only [hVal, Option.pure_def, Option.bind_eq_bind] at h ⊢
    cases hDec : Statements.decodeExpr (Statements.arityOf terms) entry.args.length
        (2 * value.length + 2) (Statements.initial entry.args.length) value with
    | none => simp [hDec] at h
    | some v =>
      rw [hDec] at h
      rw [decodeExpr_arity_mono (arityOf_append_mono terms extra) _ _ _ _ hDec]
      exact h

private theorem theoremDecl_append_term (terms : List TermEntry) (extra : TermEntry)
    (entry : ThmEntry) {decl : TheoremDecl}
    (h : Statements.theoremDecl terms entry = some decl) :
    Statements.theoremDecl (terms ++ [extra]) entry = some decl := by
  unfold Statements.theoremDecl at h ⊢
  simp only [Option.pure_def, Option.bind_eq_bind] at h ⊢
  cases hDec : Statements.decodeExpr (Statements.arityOf terms) entry.args.length
      (2 * entry.unify.length + 2) (Statements.initial entry.args.length) entry.unify with
  | none => simp [hDec] at h
  | some v =>
    rcases v with ⟨concl, st, rest⟩
    rw [hDec, Option.bind_some] at h
    rw [decodeExpr_arity_mono (arityOf_append_mono terms extra) _ _ _ _ hDec, Option.bind_some]
    split at h
    · cases h
    · rename_i hNoDum
      simp only [hNoDum, ↓reduceIte]
      cases hHyps : Statements.decodeHyps (Statements.arityOf terms) entry.args.length
          (2 * entry.unify.length + 2) st rest with
      | none => simp [hHyps] at h
      | some hyps =>
        rw [hHyps] at h
        rw [decodeHyps_arity_mono (arityOf_append_mono terms extra) _ _ _ _ hHyps]
        exact h

private theorem hasType_sig_mono {sig1 sig2 : TermSignature}
    (hMono : ∀ t d, sig1 t = some d → sig2 t = some d)
    {ctx rem : Context} {e : Preterm} {s : Nat}
    (h : Preterm.HasType sig1 ctx e rem s) :
    Preterm.HasType sig2 ctx e rem s := by
  induction h with
  | var hGet => exact .var hGet
  | term hSig => exact .term (hMono _ _ hSig)
  | bound _ hBnd ih => exact .bound ih hBnd
  | regular _ _ ihF ihA => exact .regular ihF ihA

/-! ### Exact bound-variable typing on stores and general-mode run preservation -/

private def BoundExact (context : Context) (store : List Alloc) : Prop :=
  ∀ (pos : Nat) (alloc : Alloc), store[pos]? = some alloc →
    match alloc.node with
    | .var idx =>
        ∀ s, context[idx]? = some (.bound s) →
          alloc.type.bound = true ∧ alloc.type.sort = s
    | .app _ _ => alloc.type.bound = false

private theorem loadArgs_boundExact (sorts : List SortInfo) (args : List ExprType)
    (dummies : List Nat) (loaded : Formats.MMB.State)
    (hLoad : loadArgs sorts args = some loaded) :
    BoundExact (Statements.context args ++ dummies.map Binder.bound) loaded.store := by
  intro pos alloc hGet
  obtain ⟨hStore, _, _, _, _, _⟩ :=
    Mettapedia.Languages.MM0.MeTTa.MMBExecution.loadArgs_variable_shape sorts args loaded hLoad
  have hLt : pos < args.length := by
    have h1 := (List.getElem?_eq_some_iff.mp hGet).1
    simpa [hStore] using h1
  have hAt : loaded.store[pos]? = some ⟨.var pos, args[pos]'hLt⟩ := by
    rw [hStore, List.getElem?_map, List.getElem?_zipIdx, List.getElem?_eq_getElem hLt]
    simp
  have hEq : alloc = ⟨.var pos, args[pos]'hLt⟩ := Option.some.inj (hGet.symm.trans hAt)
  subst hEq
  intro s hCtx
  have hCtxLt : pos < (Statements.context args).length := by
    simpa [Statements.context] using hLt
  rw [List.getElem?_append_left hCtxLt, Statements.context, List.getElem?_map,
      List.getElem?_eq_getElem hLt] at hCtx
  simp only [Option.map_some, Option.some.injEq, Statements.binder] at hCtx
  split at hCtx
  · rename_i hBnd
    cases hCtx
    exact ⟨hBnd, rfl⟩
  · cases hCtx

private theorem step_preserves_typing_and_boundExact (signature : TermSignature)
    (tables : Tables) (mode : Mode)
    (available : ∀ (term : Nat) (entry : TermEntry), tables.terms[term]? = some entry →
      ∃ declaration body, Statements.termDecl tables.terms entry = some (declaration, body) ∧
        signature term = some declaration)
    (args : List ExprType) (seen : List Nat) (remaining : List ProofCmd)
    (command : ProofCmd) (before after : Formats.MMB.State)
    (_boundCounter : before.nextBound = (Statements.boundPositions args).length + seen.length)
    (variableCounter : before.varCount = args.length + seen.length)
    (typed : TypedStore signature
      (Statements.context args ++ (seen ++ dummySorts (command :: remaining)).map Binder.bound) before.store)
    (bExact : BoundExact
      (Statements.context args ++ (seen ++ dummySorts (command :: remaining)).map Binder.bound) before.store)
    (executed : step tables mode before command = some after) :
    let context := Statements.context args ++ (seen ++ dummySorts (command :: remaining)).map Binder.bound
    TypedStore signature context after.store ∧ BoundExact context after.store := by
  dsimp only
  cases command with
  | term term =>
    have hST : stepTerm tables mode before term false = some after := executed
    unfold stepTerm at hST
    obtain ⟨entry, entryRead, _⟩ := Option.bind_eq_some_iff.mp hST
    obtain ⟨declaration, body, decoded, known⟩ := available term entry entryRead
    have fields := termDecl_fields tables.terms entry declaration body decoded
    have hTyped := stepTerm_preserves_typing signature _ tables mode before after term false entry declaration
      typed entryRead known fields.1 fields.2.1 executed
    obtain ⟨_, _, _, _, _, hStore⟩ := stepTerm_operands tables mode before after term false entry entryRead executed
    refine ⟨hTyped, ?_⟩
    intro pos alloc hGet
    rw [hStore] at hGet
    by_cases hOld : pos < before.store.length
    · rw [List.getElem?_append_left hOld] at hGet
      exact bExact pos alloc hGet
    · have hLt := (List.getElem?_eq_some_iff.mp hGet).1
      simp only [List.length_append, List.length_cons, List.length_nil] at hLt
      have hPos : pos = before.store.length := by omega
      subst hPos
      simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, Option.some.injEq] at hGet
      subst hGet
      rfl
  | termSave term =>
    have hST : stepTerm tables mode before term true = some after := executed
    unfold stepTerm at hST
    obtain ⟨entry, entryRead, _⟩ := Option.bind_eq_some_iff.mp hST
    obtain ⟨declaration, body, decoded, known⟩ := available term entry entryRead
    have fields := termDecl_fields tables.terms entry declaration body decoded
    have hTyped := stepTerm_preserves_typing signature _ tables mode before after term true entry declaration
      typed entryRead known fields.1 fields.2.1 executed
    obtain ⟨_, _, _, _, _, hStore⟩ := stepTerm_operands tables mode before after term true entry entryRead executed
    refine ⟨hTyped, ?_⟩
    intro pos alloc hGet
    rw [hStore] at hGet
    by_cases hOld : pos < before.store.length
    · rw [List.getElem?_append_left hOld] at hGet
      exact bExact pos alloc hGet
    · have hLt := (List.getElem?_eq_some_iff.mp hGet).1
      simp only [List.length_append, List.length_cons, List.length_nil] at hLt
      have hPos : pos = before.store.length := by omega
      subst hPos
      simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, Option.some.injEq] at hGet
      subst hGet
      rfl
  | dummy sort =>
    obtain ⟨_, _, _, _, same⟩ := step_dummy_shape tables mode before after sort executed
    have position := fixed_dummy_position args seen (dummySorts remaining) sort
    dsimp only at position
    have history : dummySorts (.dummy sort :: remaining) = sort :: dummySorts remaining := rfl
    have lookup : (Statements.context args ++ (seen ++ dummySorts (.dummy sort :: remaining)).map Binder.bound)[before.varCount]? =
        some (.bound sort) := by simpa only [history, variableCounter] using position.1
    rw [same]
    refine ⟨allocate_bound_variable_typed signature _ before sort typed lookup, ?_⟩
    intro pos alloc hGet
    by_cases hOld : pos < before.store.length
    · rw [List.getElem?_append_left hOld] at hGet
      exact bExact pos alloc hGet
    · have hLt := (List.getElem?_eq_some_iff.mp hGet).1
      simp only [List.length_append, List.length_cons, List.length_nil] at hLt
      have hPos : pos = before.store.length := by omega
      subst hPos
      simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, Option.some.injEq] at hGet
      subst hGet
      intro s hCtx
      rw [lookup] at hCtx
      cases hCtx
      exact ⟨rfl, rfl⟩
  | ref _ | thm _ | thmSave _ | hyp | conv | refl | symm | cong | unfold | convCut | convSave | save =>
    have unchanged := step_nonallocating_keeps_store tables mode before after _
      (by intro; simp) (by intro; simp) (by intro; simp) executed
    simpa only [unchanged] using And.intro typed bExact

private theorem run_preserves_typing_and_boundExact (signature : TermSignature)
    (tables : Tables) (mode : Mode)
    (available : ∀ (term : Nat) (entry : TermEntry), tables.terms[term]? = some entry →
      ∃ declaration body, Statements.termDecl tables.terms entry = some (declaration, body) ∧
        signature term = some declaration)
    (args : List ExprType) (seen : List Nat) (commands : List ProofCmd)
    (before after : Formats.MMB.State)
    (boundCounter : before.nextBound = (Statements.boundPositions args).length + seen.length)
    (variableCounter : before.varCount = args.length + seen.length)
    (typed : TypedStore signature
      (Statements.context args ++ (seen ++ dummySorts commands).map Binder.bound) before.store)
    (bExact : BoundExact
      (Statements.context args ++ (seen ++ dummySorts commands).map Binder.bound) before.store)
    (executed : run tables mode before commands = some after) :
    let context := Statements.context args ++ (seen ++ dummySorts commands).map Binder.bound
    TypedStore signature context after.store ∧ BoundExact context after.store := by
  dsimp only
  induction commands generalizing seen before with
  | nil =>
    cases Option.some.inj executed
    exact ⟨typed, bExact⟩
  | cons command commands ih =>
    obtain ⟨middle, advanced, continued⟩ := Option.bind_eq_some_iff.mp executed
    have preserved := step_preserves_typing_and_boundExact signature tables mode available
      args seen commands command before middle boundCounter variableCounter typed bExact advanced
    have counters := step_counters tables mode before middle command advanced
    have nextBound : middle.nextBound = (Statements.boundPositions args).length +
        (seen ++ dummySorts [command]).length := by
      rw [counters.1, boundCounter, List.length_append, Nat.add_assoc]
    have varCount : middle.varCount = args.length + (seen ++ dummySorts [command]).length := by
      rw [counters.2, variableCounter, List.length_append, Nat.add_assoc]
    have sameContext : Statements.context args ++ (seen ++ dummySorts (command :: commands)).map Binder.bound =
        Statements.context args ++ ((seen ++ dummySorts [command]) ++ dummySorts commands).map Binder.bound := by
      rw [dummySorts_cons, List.append_assoc]
    rw [sameContext] at preserved ⊢
    exact ih (seen ++ dummySorts [command]) middle nextBound varCount preserved.1 preserved.2 continued

private theorem run_initialized_typing_and_boundExact (signature : TermSignature)
    (tables : Tables) (mode : Mode)
    (available : ∀ (term : Nat) (entry : TermEntry), tables.terms[term]? = some entry →
      ∃ declaration body, Statements.termDecl tables.terms entry = some (declaration, body) ∧
        signature term = some declaration)
    (args : List ExprType) (commands : List ProofCmd) (loaded after : Formats.MMB.State)
    (initialized : loadArgs tables.sorts args = some loaded)
    (executed : run tables mode loaded commands = some after) :
    let context := Statements.context args ++ (dummySorts commands).map Binder.bound
    TypedStore signature context after.store ∧ BoundExact context after.store := by
  obtain ⟨_, _, _, _, variableCount, boundCount⟩ :=
    Mettapedia.Languages.MM0.MeTTa.MMBExecution.loadArgs_variable_shape tables.sorts args loaded initialized
  have hInit := loadArgs_initial_fixed_context signature tables.sorts args (dummySorts commands) loaded initialized
  have hBnd := loadArgs_boundExact tables.sorts args (dummySorts commands) loaded initialized
  exact run_preserves_typing_and_boundExact signature tables mode available args [] commands
    loaded after (by simpa using boundCount) (by simpa using variableCount) hInit.1 hBnd executed

private theorem run_preserves_store_prefix (tables : Tables) (mode : Mode)
    (before after : Formats.MMB.State) (cmds : List ProofCmd)
    (hRun : run tables mode before cmds = some after) :
    ∃ extra, after.store = before.store ++ extra := by
  induction cmds generalizing before with
  | nil =>
    cases Option.some.inj hRun
    exact ⟨[], by simp⟩
  | cons cmd cmds ih =>
    obtain ⟨mid, hStep, hRest⟩ := Option.bind_eq_some_iff.mp hRun
    obtain ⟨e2, h2⟩ := ih mid hRest
    have h1 : ∃ e1, mid.store = before.store ++ e1 := by
      cases cmd with
      | term t =>
        have hST : stepTerm tables mode before t false = some mid := hStep
        unfold stepTerm at hST
        obtain ⟨entry, hE, _⟩ := Option.bind_eq_some_iff.mp hST
        obtain ⟨_, _, _, _, _, hS⟩ := stepTerm_operands tables mode before mid t false entry hE hStep
        exact ⟨_, hS⟩
      | termSave t =>
        have hST : stepTerm tables mode before t true = some mid := hStep
        unfold stepTerm at hST
        obtain ⟨entry, hE, _⟩ := Option.bind_eq_some_iff.mp hST
        obtain ⟨_, _, _, _, _, hS⟩ := stepTerm_operands tables mode before mid t true entry hE hStep
        exact ⟨_, hS⟩
      | dummy s =>
        obtain ⟨_, _, _, _, hSame⟩ := step_dummy_shape tables mode before mid s hStep
        exact ⟨_, by rw [hSame]⟩
      | ref _ | thm _ | thmSave _ | hyp | conv | refl | symm | cong | unfold | convCut | convSave | save =>
        exact ⟨[], by
          rw [step_nonallocating_keeps_store tables mode before mid _
            (by intro; simp) (by intro; simp) (by intro; simp) hStep]
          simp⟩
    obtain ⟨e1, h1⟩ := h1
    exact ⟨e1 ++ e2, by rw [h2, h1, List.append_assoc]⟩

/-! ### Stage 1: Successful `unifyRun` implies `Statements.{decodeExpr, decodeHyps}` -/

private def unifySteps (store : List Alloc) (mode : UMode) (u : Unifier) (cmds : List UnifyCmd) :
    Option Unifier :=
  cmds.foldlM (unifyStep store mode) u

private theorem unifySteps_nil (store : List Alloc) (mode : UMode) (u : Unifier) :
    unifySteps store mode u [] = some u := rfl

private theorem unifySteps_cons (store : List Alloc) (mode : UMode) (u : Unifier)
    (c : UnifyCmd) (cs : List UnifyCmd) :
    unifySteps store mode u (c :: cs) = (unifyStep store mode u c).bind (fun u' => unifySteps store mode u' cs) := rfl

private theorem unifySteps_append (store : List Alloc) (mode : UMode) (u : Unifier)
    (c1 c2 : List UnifyCmd) :
    unifySteps store mode u (c1 ++ c2) =
      (unifySteps store mode u c1).bind (fun u' => unifySteps store mode u' c2) := by
  simp [unifySteps, List.foldlM_append]

private theorem unifyRun_append_steps (store : List Alloc) (mode : UMode) (u uAfter : Unifier)
    (c1 c2 : List UnifyCmd) :
    unifyRun store mode u (c1 ++ c2) = some uAfter ↔
      ∃ uMid, unifySteps store mode u c1 = some uMid ∧ unifyRun store mode uMid c2 = some uAfter := by
  induction c1 generalizing u with
  | nil => simp [unifySteps]
  | cons c cs ih =>
    simp only [List.cons_append, unifyRun, unifySteps_cons, Option.bind_eq_bind, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨u1, h1, hRest⟩
      obtain ⟨uMid, hSteps, hTail⟩ := (ih u1).mp hRest
      exact ⟨uMid, ⟨u1, h1, hSteps⟩, hTail⟩
    · rintro ⟨uMid, ⟨u1, h1, hSteps⟩, hTail⟩
      exact ⟨u1, h1, (ih u1).mpr ⟨uMid, hSteps, hTail⟩⟩

private theorem mapM_some_length {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → xs.length = ys.length
  | [], _, h => by simp at h; subst h; rfl
  | _ :: xs, _, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, hM, hEq⟩ := h
    cases Option.some.inj hEq
    simp [mapM_some_length hM]

private theorem unifyRun_decodes_expr_aux
    (signature : TermSignature) (ctxFull : Context) (store : List Alloc)
    (typed : TypedStore signature ctxFull store)
    (arity : Nat → Option Nat)
    (arities : ∀ t d, signature t = some d → arity t = some d.arguments.length)
    (argsLen : Nat) (mode : UMode) (hMode : mode = .definition ∨ mode = .statement) :
    ∀ (n : Nat) (cmds : List UnifyCmd), cmds.length ≤ n →
    ∀ (u uAfter : Unifier) (e : Nat) (restStack : List Nat) (openMin : Nat)
      (dec : Statements.Decoding),
      u.stack = e :: restStack →
      e < openMin →
      dec.slots.length = u.heap.length →
      (∀ (idx p : Nat) (sv : Bool), u.heap[idx]? = some (p, sv) → dec.slots[idx]? = some none → openMin ≤ p) →
      unifyRun store mode u cmds = some uAfter →
      ∃ expr decMid uMid consumed rem,
        cmds = consumed ++ rem ∧
        consumed ≠ [] ∧
        unifySteps store mode u consumed = some uMid ∧
        unifyRun store mode uMid rem = some uAfter ∧
        uMid.stack = restStack ∧
        uMid.hyps = u.hyps ∧
        uMid.main = u.main ∧
        decMid.slots.length = uMid.heap.length ∧
        (∃ extraHeap, uMid.heap = u.heap ++ extraHeap) ∧
        (∀ idx < dec.slots.length, decMid.slots[idx]? = dec.slots[idx]?) ∧
        (∀ idx, dec.slots.length ≤ idx → decMid.slots[idx]? ≠ some none) ∧
        (∃ extraDums, decMid.dummies = dec.dummies ++ extraDums) ∧
        (mode = .statement → decMid.dummies = dec.dummies) ∧
        (∀ fuel, 2 * consumed.length - 1 ≤ fuel →
          Statements.decodeExpr arity argsLen fuel dec cmds = some (expr, decMid, rem)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro cmds hLen u uAfter e restStack openMin dec hStk hOpen hSLen hNone hRun
    cases cmds with
    | nil =>
      simp [unifyRun, hStk] at hRun
    | cons cmd cmds' =>
      obtain ⟨u1, hStep, hRest⟩ := Option.bind_eq_some_iff.mp hRun
      have hCmdsLt : cmds'.length < n := by simp at hLen; omega
      cases cmd with
      | hyp =>
        rcases hMode with rfl | rfl
        · simp [unifyStep] at hStep
        · simp [unifyStep, hStk] at hStep
      | ref idx =>
        simp only [unifyStep, hStk, Option.bind_eq_bind, Option.bind_eq_some_iff] at hStep
        obtain ⟨⟨p, sv⟩, hHeap, hIf⟩ := hStep
        split at hIf
        · rename_i hPEq
          subst hPEq
          cases Option.some.inj hIf
          have hIdxLt : idx < dec.slots.length := by
            rw [hSLen]; exact (List.getElem?_eq_some_iff.mp hHeap).1
          cases hSlot : dec.slots[idx]? with
          | none =>
            exfalso; exact absurd hSlot (by simp [List.getElem?_eq_getElem hIdxLt])
          | some optExpr =>
            cases optExpr with
            | none =>
              exfalso
              have hGe := hNone idx e sv hHeap hSlot
              omega
            | some expr =>
              refine ⟨expr, dec, { u with stack := restStack }, [.ref idx], cmds',
                rfl, by simp, ?_, hRest, rfl, rfl, rfl, hSLen, ⟨[], by simp⟩,
                fun _ _ => rfl, ?_, ⟨[], by simp⟩, fun _ => rfl, ?_⟩
              · simp [unifySteps, unifyStep, hHeap, hStk]
              · intro j hj hEq
                have hNoneJ : dec.slots[j]? = none := List.getElem?_eq_none hj
                rw [hNoneJ] at hEq; cases hEq
              · intro fuel hFuel
                cases fuel with
                | zero => simp at hFuel
                | succ fuel =>
                  simp [Statements.decodeExpr, hSlot]
        · cases hIf
      | dummy s =>
        rcases hMode with rfl | rfl
        · simp only [unifyStep, ne_eq, not_true_eq_false, ↓reduceIte, hStk, Option.bind_eq_bind, Option.bind_eq_some_iff] at hStep
          obtain ⟨alloc, hStore, hNode⟩ := hStep
          cases hN : alloc.node with
          | app _ _ => simp [hN] at hNode
          | var v =>
            simp only [hN] at hNode
            split at hNode
            · cases Option.some.inj hNode
              let expr := Preterm.var (argsLen + dec.dummies.length)
              let decMid : Statements.Decoding := ⟨dec.slots ++ [some expr], dec.dummies ++ [s]⟩
              refine ⟨expr, decMid, { u with stack := restStack, heap := u.heap ++ [(e, false)] },
                [.dummy s], cmds', rfl, by simp, ?_, hRest, rfl, rfl, rfl, ?_,
                ⟨[(e, false)], rfl⟩, ?_, ?_, ⟨[s], rfl⟩, (fun h => by cases h), ?_⟩
              · rename_i hCond
                simp [unifySteps, unifyStep, hStk, hStore, hN, hCond]
              · simp [decMid, hSLen]
              · intro j hj
                simp [decMid, List.getElem?_append_left hj]
              · intro j hj hEq
                by_cases hJ : j = dec.slots.length
                · subst hJ
                  simp [decMid] at hEq
                · have hGt : dec.slots.length + 1 ≤ j := by omega
                  have hNoneJ : decMid.slots[j]? = none := List.getElem?_eq_none (by simp [decMid]; omega)
                  rw [hNoneJ] at hEq; cases hEq
              · intro fuel hFuel
                cases fuel with
                | zero => simp at hFuel
                | succ fuel =>
                  simp [Statements.decodeExpr, expr, decMid]
            · cases hNode
        · simp [unifyStep] at hStep
      | term t =>
        simp only [unifyStep, unifyTerm, hStk, Option.bind_eq_bind, Option.bind_eq_some_iff] at hStep
        obtain ⟨alloc, hStore, hNode⟩ := hStep
        cases hN : alloc.node with
        | var _ => simp [hN] at hNode
        | app head args =>
          simp only [hN] at hNode
          split at hNode
          · rename_i hHead
            subst hHead
            cases Option.some.inj hNode
            obtain ⟨imgs, decl, hMap, _, hSig, hFits, hEarlier⟩ :=
              TypedStore.application signature ctxFull store typed e head args alloc.type
                (by rwa [← hN])
            have hArgsLen : args.length = decl.arguments.length :=
              (mapM_some_length hMap).trans hFits.length_eq
            have hArity : arity head = some args.length := by
              rw [hArgsLen]; exact arities head decl hSig
            -- Inner induction over args to consume args.length sub-expressions from cmds'
            have hChildren :
                ∀ (as : List Nat) (curCmds : List UnifyCmd) (curU : Unifier) (curDec : Statements.Decoding),
                  curCmds.length < n →
                  (∀ a ∈ as, a < openMin) →
                  curU.stack = as ++ restStack →
                  curDec.slots.length = curU.heap.length →
                  (∀ (idx p : Nat) (sv : Bool), curU.heap[idx]? = some (p, sv) → curDec.slots[idx]? = some none → openMin ≤ p) →
                  unifyRun store mode curU curCmds = some uAfter →
                  ∃ exprs decOut uOut consAll remOut,
                    curCmds = consAll ++ remOut ∧
                    unifySteps store mode curU consAll = some uOut ∧
                    unifyRun store mode uOut remOut = some uAfter ∧
                    uOut.stack = restStack ∧
                    uOut.hyps = curU.hyps ∧
                    uOut.main = curU.main ∧
                    decOut.slots.length = uOut.heap.length ∧
                    (∃ eh, uOut.heap = curU.heap ++ eh) ∧
                    (∀ idx < curDec.slots.length, decOut.slots[idx]? = curDec.slots[idx]?) ∧
                    (∀ idx, curDec.slots.length ≤ idx → decOut.slots[idx]? ≠ some none) ∧
                    (∃ ed, decOut.dummies = curDec.dummies ++ ed) ∧
                    (mode = .statement → decOut.dummies = curDec.dummies) ∧
                    (∀ f, 2 * consAll.length ≤ f →
                      Statements.decodeExprs arity argsLen f as.length curDec curCmds = some (exprs, decOut, remOut)) := by
              intro as
              induction as with
              | nil =>
                intro curCmds curU curDec _ _ hS curSLen _ curRun
                exact ⟨[], curDec, curU, [], curCmds, rfl, rfl, curRun, hS, rfl, rfl, curSLen,
                  ⟨[], by simp⟩, fun _ _ => rfl,
                  (fun j hj hEq => by rw [List.getElem?_eq_none hj] at hEq; cases hEq),
                  ⟨[], by simp⟩, fun _ => rfl, fun f _ => by simp [Statements.decodeExprs]⟩
              | cons a as ihAs =>
                intro curCmds curU curDec hCurLt hAllOpen hCurStk hCurSLen hCurNone hCurRun
                have hAOpen : a < openMin := hAllOpen a (by simp)
                obtain ⟨e1, dec1, u1', c1, rem1, hSplit1, hNe1, hSteps1, hRun1, hStk1, hHyps1, hMain1,
                    hSLen1, ⟨eh1, hHeap1⟩, hPres1, hNewNone1, ⟨ed1, hDum1⟩, hStmt1, hDec1⟩ :=
                  ih curCmds.length hCurLt curCmds (Nat.le_refl _) curU uAfter a (as ++ restStack) openMin curDec
                    hCurStk hAOpen hCurSLen hCurNone hCurRun
                have hRem1Lt : rem1.length < n := by
                  have hPos : 0 < c1.length := List.length_pos_iff.mpr hNe1
                  have hL : curCmds.length = c1.length + rem1.length := by rw [hSplit1, List.length_append]
                  omega
                have hNone1 : ∀ (idx p : Nat) (sv : Bool), u1'.heap[idx]? = some (p, sv) → dec1.slots[idx]? = some none → openMin ≤ p := by
                  intro idx p sv hH1 hN1
                  by_cases hOld : idx < curDec.slots.length
                  · rw [hPres1 idx hOld] at hN1
                    rw [hHeap1, List.getElem?_append_left (by rwa [← hCurSLen])] at hH1
                    exact hCurNone idx p sv hH1 hN1
                  · exact absurd hN1 (hNewNone1 idx (by omega))
                obtain ⟨es2, dec2, u2', c2, rem2, hSplit2, hSteps2, hRun2, hStk2, hHyps2, hMain2,
                    hSLen2, ⟨eh2, hHeap2⟩, hPres2, hNewNone2, ⟨ed2, hDum2⟩, hStmt2, hDec2⟩ :=
                  ihAs rem1 u1' dec1 hRem1Lt (fun x hx => hAllOpen x (by simp [hx])) hStk1 hSLen1 hNone1 hRun1
                have hSLenLe : curDec.slots.length ≤ dec1.slots.length := by
                  rw [hSLen1, hHeap1, List.length_append, hCurSLen]; omega
                refine ⟨e1 :: es2, dec2, u2', c1 ++ c2, rem2,
                  by rw [hSplit1, hSplit2, List.append_assoc],
                  by rw [unifySteps_append, hSteps1, Option.bind_some]; exact hSteps2,
                  hRun2, hStk2, hHyps2.trans hHyps1, hMain2.trans hMain1, hSLen2,
                  ⟨eh1 ++ eh2, by rw [hHeap2, hHeap1, List.append_assoc]⟩,
                  ?_, ?_,
                  ⟨ed1 ++ ed2, by rw [hDum2, hDum1, List.append_assoc]⟩,
                  fun hm => (hStmt2 hm).trans (hStmt1 hm), ?_⟩
                · intro idx hIdx
                  rw [hPres2 idx (Nat.lt_of_lt_of_le hIdx hSLenLe), hPres1 idx hIdx]
                · intro idx hIdx hEq
                  by_cases hMid : idx < dec1.slots.length
                  · rw [hPres2 idx hMid] at hEq
                    exact hNewNone1 idx hIdx hEq
                  · exact hNewNone2 idx (by omega) hEq
                · intro f hF
                  have hPos1 : 1 ≤ c1.length := Nat.succ_le_of_lt (List.length_pos_iff.mpr hNe1)
                  cases f with
                  | zero => simp only [List.length_append] at hF; omega
                  | succ f' =>
                    simp only [List.length_cons, Statements.decodeExprs, Option.pure_def, Option.bind_eq_bind]
                    have hF1 : 2 * c1.length - 1 ≤ f' := by simp only [List.length_append] at hF; omega
                    have hF2 : 2 * c2.length ≤ f' := by simp only [List.length_append] at hF; omega
                    rw [hDec1 f' hF1, Option.bind_some, hDec2 f' hF2, Option.bind_some]
            obtain ⟨exprs, decMid, uMid, consAll, rem, hSplit, hStepsC, hRunOut, hStkOut, hHypsOut, hMainOut,
                hSLenOut, hHeapOut, hPresOut, hNewNoneOut, hDumOut, hStmtOut, hDecOut⟩ :=
              hChildren args cmds' { u with stack := args ++ restStack } dec hCmdsLt
                (fun a ha => Nat.lt_trans (hEarlier a ha) hOpen) rfl hSLen hNone hRest
            refine ⟨Preterm.applyArgs (.term head) exprs, decMid, uMid, .term head :: consAll, rem,
              by rw [hSplit]; rfl, by simp, ?_, hRunOut, hStkOut, hHypsOut, hMainOut, hSLenOut,
              hHeapOut, hPresOut, hNewNoneOut, hDumOut, hStmtOut, ?_⟩
            · rw [unifySteps_cons]
              have hStepEq : unifyStep store mode u (.term head) = some { u with stack := args ++ restStack } := by
                simp [unifyStep, unifyTerm, hStk, hStore, hN]
              rw [hStepEq, Option.bind_some]
              exact hStepsC
            · intro fuel hFuel
              cases fuel with
              | zero => simp only [List.length_cons] at hFuel; omega
              | succ fuel' =>
                simp only [Statements.decodeExpr, Option.pure_def, Option.bind_eq_bind, Option.bind_some, hArity]
                have hF : 2 * consAll.length ≤ fuel' := by simp only [List.length_cons] at hFuel; omega
                rw [hDecOut fuel' hF, Option.bind_some]
          · cases hNode
      | termSave t =>
        simp only [unifyStep, unifyTerm, hStk, Option.bind_eq_bind, Option.bind_eq_some_iff] at hStep
        obtain ⟨alloc, hStore, hNode⟩ := hStep
        cases hN : alloc.node with
        | var _ => simp [hN] at hNode
        | app head args =>
          simp only [hN] at hNode
          split at hNode
          · rename_i hHead
            subst hHead
            cases Option.some.inj hNode
            obtain ⟨imgs, decl, hMap, _, hSig, hFits, hEarlier⟩ :=
              TypedStore.application signature ctxFull store typed e head args alloc.type
                (by rwa [← hN])
            have hArgsLen : args.length = decl.arguments.length :=
              (mapM_some_length hMap).trans hFits.length_eq
            have hArity : arity head = some args.length := by
              rw [hArgsLen]; exact arities head decl hSig
            let slotIdx := dec.slots.length
            let decRes : Statements.Decoding := { dec with slots := dec.slots ++ [none] }
            let uRes : Unifier := { u with stack := args ++ restStack, heap := u.heap ++ [(e, true)] }
            have hResSLen : decRes.slots.length = uRes.heap.length := by simp [decRes, uRes, hSLen]
            have hResNone : ∀ (idx p : Nat) (sv : Bool), uRes.heap[idx]? = some (p, sv) →
                decRes.slots[idx]? = some none → e ≤ p := by
              intro idx p sv hH hN0
              by_cases hOld : idx < u.heap.length
              · rw [List.getElem?_append_left hOld] at hH
                have hOldS : idx < dec.slots.length := by rwa [hSLen]
                simp only [decRes, List.getElem?_append_left hOldS] at hN0
                have hGe := hNone idx p sv hH hN0
                omega
              · have hLt := (List.getElem?_eq_some_iff.mp hH).1
                simp only [uRes, List.length_append, List.length_cons, List.length_nil] at hLt
                have hEq : idx = u.heap.length := by omega
                subst hEq
                simp only [uRes, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                  List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hH
                rw [hH.1]
            have hChildren :
                ∀ (as : List Nat) (curCmds : List UnifyCmd) (curU : Unifier) (curDec : Statements.Decoding),
                  curCmds.length < n →
                  (∀ a ∈ as, a < e) →
                  curU.stack = as ++ restStack →
                  curDec.slots.length = curU.heap.length →
                  (∀ (idx p : Nat) (sv : Bool), curU.heap[idx]? = some (p, sv) → curDec.slots[idx]? = some none → e ≤ p) →
                  unifyRun store mode curU curCmds = some uAfter →
                  ∃ exprs decOut uOut consAll remOut,
                    curCmds = consAll ++ remOut ∧
                    unifySteps store mode curU consAll = some uOut ∧
                    unifyRun store mode uOut remOut = some uAfter ∧
                    uOut.stack = restStack ∧
                    uOut.hyps = curU.hyps ∧
                    uOut.main = curU.main ∧
                    decOut.slots.length = uOut.heap.length ∧
                    (∃ eh, uOut.heap = curU.heap ++ eh) ∧
                    (∀ idx < curDec.slots.length, decOut.slots[idx]? = curDec.slots[idx]?) ∧
                    (∀ idx, curDec.slots.length ≤ idx → decOut.slots[idx]? ≠ some none) ∧
                    (∃ ed, decOut.dummies = curDec.dummies ++ ed) ∧
                    (mode = .statement → decOut.dummies = curDec.dummies) ∧
                    (∀ f, 2 * consAll.length ≤ f →
                      Statements.decodeExprs arity argsLen f as.length curDec curCmds = some (exprs, decOut, remOut)) := by
              intro as
              induction as with
              | nil =>
                intro curCmds curU curDec _ _ hS curSLen _ curRun
                exact ⟨[], curDec, curU, [], curCmds, rfl, rfl, curRun, hS, rfl, rfl, curSLen,
                  ⟨[], by simp⟩, fun _ _ => rfl,
                  (fun j hj hEq => by rw [List.getElem?_eq_none hj] at hEq; cases hEq),
                  ⟨[], by simp⟩, fun _ => rfl, fun f _ => by simp [Statements.decodeExprs]⟩
              | cons a as ihAs =>
                intro curCmds curU curDec hCurLt hAllOpen hCurStk hCurSLen hCurNone hCurRun
                have hAOpen : a < e := hAllOpen a (by simp)
                obtain ⟨e1, dec1, u1', c1, rem1, hSplit1, hNe1, hSteps1, hRun1, hStk1, hHyps1, hMain1,
                    hSLen1, ⟨eh1, hHeap1⟩, hPres1, hNewNone1, ⟨ed1, hDum1⟩, hStmt1, hDec1⟩ :=
                  ih curCmds.length hCurLt curCmds (Nat.le_refl _) curU uAfter a (as ++ restStack) e curDec
                    hCurStk hAOpen hCurSLen hCurNone hCurRun
                have hRem1Lt : rem1.length < n := by
                  have hPos : 0 < c1.length := List.length_pos_iff.mpr hNe1
                  have hL : curCmds.length = c1.length + rem1.length := by rw [hSplit1, List.length_append]
                  omega
                have hNone1 : ∀ (idx p : Nat) (sv : Bool), u1'.heap[idx]? = some (p, sv) → dec1.slots[idx]? = some none → e ≤ p := by
                  intro idx p sv hH1 hN1
                  by_cases hOld : idx < curDec.slots.length
                  · rw [hPres1 idx hOld] at hN1
                    rw [hHeap1, List.getElem?_append_left (by rwa [← hCurSLen])] at hH1
                    exact hCurNone idx p sv hH1 hN1
                  · exact absurd hN1 (hNewNone1 idx (by omega))
                obtain ⟨es2, dec2, u2', c2, rem2, hSplit2, hSteps2, hRun2, hStk2, hHyps2, hMain2,
                    hSLen2, ⟨eh2, hHeap2⟩, hPres2, hNewNone2, ⟨ed2, hDum2⟩, hStmt2, hDec2⟩ :=
                  ihAs rem1 u1' dec1 hRem1Lt (fun x hx => hAllOpen x (by simp [hx])) hStk1 hSLen1 hNone1 hRun1
                have hSLenLe : curDec.slots.length ≤ dec1.slots.length := by
                  rw [hSLen1, hHeap1, List.length_append, hCurSLen]; omega
                refine ⟨e1 :: es2, dec2, u2', c1 ++ c2, rem2,
                  by rw [hSplit1, hSplit2, List.append_assoc],
                  by rw [unifySteps_append, hSteps1, Option.bind_some]; exact hSteps2,
                  hRun2, hStk2, hHyps2.trans hHyps1, hMain2.trans hMain1, hSLen2,
                  ⟨eh1 ++ eh2, by rw [hHeap2, hHeap1, List.append_assoc]⟩,
                  ?_, ?_,
                  ⟨ed1 ++ ed2, by rw [hDum2, hDum1, List.append_assoc]⟩,
                  fun hm => (hStmt2 hm).trans (hStmt1 hm), ?_⟩
                · intro idx hIdx
                  rw [hPres2 idx (Nat.lt_of_lt_of_le hIdx hSLenLe), hPres1 idx hIdx]
                · intro idx hIdx hEq
                  by_cases hMid : idx < dec1.slots.length
                  · rw [hPres2 idx hMid] at hEq
                    exact hNewNone1 idx hIdx hEq
                  · exact hNewNone2 idx (by omega) hEq
                · intro f hF
                  have hPos1 : 1 ≤ c1.length := Nat.succ_le_of_lt (List.length_pos_iff.mpr hNe1)
                  cases f with
                  | zero => simp only [List.length_append] at hF; omega
                  | succ f' =>
                    simp only [List.length_cons, Statements.decodeExprs, Option.pure_def, Option.bind_eq_bind]
                    have hF1 : 2 * c1.length - 1 ≤ f' := by simp only [List.length_append] at hF; omega
                    have hF2 : 2 * c2.length ≤ f' := by simp only [List.length_append] at hF; omega
                    rw [hDec1 f' hF1, Option.bind_some, hDec2 f' hF2, Option.bind_some]
            obtain ⟨exprs, decMid, uMid, consAll, rem, hSplit, hStepsC, hRunOut, hStkOut, hHypsOut, hMainOut,
                hSLenOut, ⟨ehOut, hHeapOut⟩, hPresOut, hNewNoneOut, hDumOut, hStmtOut, hDecOut⟩ :=
              hChildren args cmds' uRes decRes hCmdsLt hEarlier rfl hResSLen hResNone hRest
            let bodyExpr := Preterm.applyArgs (.term head) exprs
            let decFinal : Statements.Decoding := { decMid with slots := decMid.slots.set slotIdx (some bodyExpr) }
            have hSlotLt : slotIdx < decMid.slots.length := by
              rw [hSLenOut, hHeapOut]; simp [uRes, slotIdx, hSLen]
            refine ⟨bodyExpr, decFinal, uMid, .termSave head :: consAll, rem,
              by rw [hSplit]; rfl, by simp, ?_, hRunOut, hStkOut, hHypsOut, hMainOut, ?_,
              ⟨(e, true) :: ehOut, by rw [hHeapOut]; simp [uRes]⟩, ?_, ?_, hDumOut, hStmtOut, ?_⟩
            · rw [unifySteps_cons]
              have hStepEq : unifyStep store mode u (.termSave head) = some uRes := by
                simp [unifyStep, unifyTerm, hStk, hStore, hN, uRes]
              rw [hStepEq, Option.bind_some]
              exact hStepsC
            · simp [decFinal, hSLenOut]
            · intro idx hIdx
              have hNe : slotIdx ≠ idx := (Nat.ne_of_lt hIdx).symm
              simp only [decFinal, List.getElem?_set_ne hNe]
              have hIdxRes : idx < decRes.slots.length := by simp [decRes]; omega
              rw [hPresOut idx hIdxRes]
              simp [decRes, List.getElem?_append_left hIdx]
            · intro idx hIdx hEq
              by_cases hIsSlot : idx = slotIdx
              · subst hIsSlot
                simp [decFinal, List.getElem?_set_self hSlotLt] at hEq
              · simp only [decFinal, List.getElem?_set_ne (Ne.symm hIsSlot)] at hEq
                have hGeRes : decRes.slots.length ≤ idx := by simp [decRes, slotIdx] at *; omega
                exact hNewNoneOut idx hGeRes hEq
            · intro fuel hFuel
              cases fuel with
              | zero => simp only [List.length_cons] at hFuel; omega
              | succ fuel' =>
                simp only [Statements.decodeExpr, Option.pure_def, Option.bind_eq_bind, Option.bind_some, hArity]
                have hF : 2 * consAll.length ≤ fuel' := by simp only [List.length_cons] at hFuel; omega
                rw [hDecOut fuel' hF, Option.bind_some]
          · cases hNode

private theorem unifyRun_def_decodes_termDecl
    (signature : TermSignature) (ctxFull : Context) (tables : Tables)
    (store : List Alloc) (typed : TypedStore signature ctxFull store)
    (arities : ∀ t d, signature t = some d → Statements.arityOf tables.terms t = some d.arguments.length)
    (entry : TermEntry) (value : List UnifyCmd) (e : Nat) (uAfter : Unifier)
    (hVal : entry.value = some value)
    (hUnify : unifyRun store .definition ⟨[e], (List.range entry.args.length).map (·, false), [], []⟩ value = some uAfter) :
    ∃ expr decMid,
      unifySteps store .definition ⟨[e], (List.range entry.args.length).map (·, false), [], []⟩ value = some uAfter ∧
      Statements.decodeExpr (Statements.arityOf tables.terms) entry.args.length
        (2 * value.length + 2) (Statements.initial entry.args.length) value = some (expr, decMid, []) ∧
      Statements.termDecl tables.terms entry =
        some (⟨Statements.context entry.args, entry.sort,
                entry.ret.deps.image fun rank => (Statements.boundPositions entry.args).getD rank rank⟩,
              some ⟨decMid.dummies, expr⟩) := by
  have hNoNone : ∀ (idx p : Nat) (sv : Bool),
      ((List.range entry.args.length).map (·, false))[idx]? = some (p, sv) →
      (Statements.initial entry.args.length).slots[idx]? = some none → e + 1 ≤ p := by
    intro idx p sv _ hN
    simp only [Statements.initial, List.getElem?_map, Option.map_eq_some_iff] at hN
    obtain ⟨_, _, hEq⟩ := hN
    cases hEq
  obtain ⟨expr, decMid, uMid, consumed, rem, hSplit, _, hSteps, hRunRem, hStkMid, _, _, _, _, _, _, _, _, hDec⟩ :=
    unifyRun_decodes_expr_aux signature ctxFull store typed (Statements.arityOf tables.terms) arities
      entry.args.length .definition (Or.inl rfl) value.length value (Nat.le_refl _)
      ⟨[e], (List.range entry.args.length).map (·, false), [], []⟩ uAfter e [] (e + 1)
      (Statements.initial entry.args.length) rfl (Nat.lt_succ_self e)
      (by simp [Statements.initial]) hNoNone hUnify
  cases rem with
  | cons c cs =>
    exfalso
    obtain ⟨uNext, hStep, _⟩ := Option.bind_eq_some_iff.mp hRunRem
    cases c <;> simp [unifyStep, unifyTerm, hStkMid] at hStep
  | nil =>
    have hConsEq : consumed = value := by simpa using hSplit.symm
    subst hConsEq
    have hUMidEq : uMid = uAfter := by
      simp [unifyRun, hStkMid] at hRunRem
      exact hRunRem
    subst hUMidEq
    have hDecVal := hDec (2 * consumed.length + 2) (by omega)
    refine ⟨expr, decMid, hSteps, hDecVal, ?_⟩
    simp [Statements.termDecl, hVal, hDecVal]

private theorem unifyRun_stmt_decodes_hyps
    (signature : TermSignature) (ctxFull : Context) (store : List Alloc)
    (typed : TypedStore signature ctxFull store)
    (arity : Nat → Option Nat)
    (arities : ∀ t d, signature t = some d → arity t = some d.arguments.length)
    (argsLen : Nat) :
    ∀ (n : Nat) (cmds : List UnifyCmd), cmds.length ≤ n →
    ∀ (u uAfter : Unifier) (dec : Statements.Decoding),
      u.stack = [] →
      dec.dummies = [] →
      dec.slots.length = u.heap.length →
      (∀ (idx : Nat), dec.slots[idx]? ≠ some none) →
      unifyRun store .statement u cmds = some uAfter →
      ∀ fuel, 2 * cmds.length ≤ fuel →
      ∃ hyps, Statements.decodeHyps arity argsLen fuel dec cmds = some hyps := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro cmds hLen u uAfter dec hStk hDum hSLen hNoNone hRun fuel hFuel
    cases cmds with
    | nil =>
      exact ⟨[], by simp [Statements.decodeHyps]⟩
    | cons cmd cmds' =>
      obtain ⟨u1, hStep, hRest⟩ := Option.bind_eq_some_iff.mp hRun
      cases cmd with
      | ref _ | term _ | termSave _ | dummy _ =>
        simp [unifyStep, unifyTerm, hStk] at hStep
      | hyp =>
        simp only [unifyStep, hStk, ↓reduceIte] at hStep
        cases hHyps : u.hyps with
        | nil => simp [hHyps] at hStep
        | cons h hs =>
          simp only [hHyps, Option.some.injEq] at hStep
          subst hStep
          obtain ⟨expr, dec1, uMid, consumed, rem, hSplit, hNe, _, hRunRem, hStkMid, _, _,
              hSLen1, _, hPres1, hNewNone1, _, hStmt1, hDec1⟩ :=
            unifyRun_decodes_expr_aux signature ctxFull store typed arity arities
              argsLen .statement (Or.inr rfl) cmds'.length cmds' (Nat.le_refl _)
              { u with stack := [h], hyps := hs } uAfter h [] (h + 1) dec
              rfl (Nat.lt_succ_self h) hSLen (fun idx _ _ _ hN => absurd hN (hNoNone idx)) hRest
          have hDum1 : dec1.dummies = [] := (hStmt1 rfl).trans hDum
          have hNoNone1 : ∀ (idx : Nat), dec1.slots[idx]? ≠ some none := by
            intro idx hN
            by_cases hOld : idx < dec.slots.length
            · rw [hPres1 idx hOld] at hN; exact hNoNone idx hN
            · exact hNewNone1 idx (by omega) hN
          have hRemLt : rem.length < n := by
            have hL1 : cmds'.length < n := by simp at hLen; omega
            have hL2 : cmds'.length = consumed.length + rem.length := by rw [hSplit, List.length_append]
            omega
          cases fuel with
          | zero => simp at hFuel
          | succ fuel' =>
            have hF1 : 2 * consumed.length - 1 ≤ fuel' := by
              have hL2 : cmds'.length = consumed.length + rem.length := by rw [hSplit, List.length_append]
              simp only [List.length_cons] at hFuel
              omega
            have hF2 : 2 * rem.length ≤ fuel' := by
              have hL2 : cmds'.length = consumed.length + rem.length := by rw [hSplit, List.length_append]
              have hPos : 1 ≤ consumed.length := Nat.succ_le_of_lt (List.length_pos_iff.mpr hNe)
              simp only [List.length_cons] at hFuel
              omega
            obtain ⟨earlier, hHypsDec⟩ :=
              ih rem.length hRemLt rem (Nat.le_refl _) uMid uAfter dec1 hStkMid hDum1 hSLen1 hNoNone1 hRunRem fuel' hF2
            refine ⟨earlier ++ [expr], ?_⟩
            simp only [Statements.decodeHyps, Option.pure_def, Option.bind_eq_bind]
            rw [hDec1 fuel' hF1, Option.bind_some, hDum1]
            simp only [ne_eq, not_true_eq_false, ↓reduceIte, hHypsDec, Option.bind_some]

private theorem unifyRun_stmt_decodes_theoremDecl
    (signature : TermSignature) (ctxFull : Context) (tables : Tables)
    (store : List Alloc) (typed : TypedStore signature ctxFull store)
    (arities : ∀ t d, signature t = some d → Statements.arityOf tables.terms t = some d.arguments.length)
    (entry : ThmEntry) (e : Nat) (hyps : List Nat) (uAfter : Unifier)
    (hUnify : unifyRun store .statement ⟨[e], (List.range entry.args.length).map (·, false), [], hyps⟩ entry.unify = some uAfter) :
    ∃ decl, Statements.theoremDecl tables.terms entry = some decl := by
  have hInitNoNone : ∀ (idx : Nat), (Statements.initial entry.args.length).slots[idx]? ≠ some none := by
    intro idx hN
    simp only [Statements.initial, List.getElem?_map, Option.map_eq_some_iff] at hN
    obtain ⟨_, _, hEq⟩ := hN; cases hEq
  obtain ⟨concl, decMid, uMid, consumed, rem, hSplit, _, _, hRunRem, hStkMid, _, _,
      hSLenMid, _, hPresMid, hNewNoneMid, _, hStmtMid, hDecMid⟩ :=
    unifyRun_decodes_expr_aux signature ctxFull store typed (Statements.arityOf tables.terms) arities
      entry.args.length .statement (Or.inr rfl) entry.unify.length entry.unify (Nat.le_refl _)
      ⟨[e], (List.range entry.args.length).map (·, false), [], hyps⟩ uAfter e [] (e + 1)
      (Statements.initial entry.args.length) rfl (Nat.lt_succ_self e)
      (by simp [Statements.initial]) (fun idx _ _ _ hN => absurd hN (hInitNoNone idx)) hUnify
  have hDumMid : decMid.dummies = [] := hStmtMid rfl
  have hNoNoneMid : ∀ (idx : Nat), decMid.slots[idx]? ≠ some none := by
    intro idx hN
    by_cases hOld : idx < (Statements.initial entry.args.length).slots.length
    · rw [hPresMid idx hOld] at hN; exact hInitNoNone idx hN
    · exact hNewNoneMid idx (by omega) hN
  have hLenLe : consumed.length + rem.length = entry.unify.length := by
    rw [hSplit, List.length_append]
  have hDecConcl := hDecMid (2 * entry.unify.length + 2) (by omega)
  obtain ⟨hypExprs, hDecHyps⟩ :=
    unifyRun_stmt_decodes_hyps signature ctxFull store typed (Statements.arityOf tables.terms) arities
      entry.args.length rem.length rem (Nat.le_refl _) uMid uAfter decMid hStkMid hDumMid hSLenMid
      hNoNoneMid hRunRem (2 * entry.unify.length + 2) (by omega)
  refine ⟨⟨Statements.context entry.args, hypExprs, concl⟩, ?_⟩
  simp only [Statements.theoremDecl, Option.pure_def, Option.bind_eq_bind]
  rw [hDecConcl, Option.bind_some, hDumMid]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, hDecHyps, Option.bind_some]

/-! ### Stage 2: Decoded definition body earns `Preterm.HasType` in `(args ++ dummies)` -/

private def SlotsTyped (signature : TermSignature) (ctxBody : Context) (store : List Alloc)
    (heap : List (Nat × Bool)) (slots : List (Option Preterm)) : Prop :=
  slots.length = heap.length ∧
  ∀ (idx p : Nat) (sv : Bool) (expr : Preterm), heap[idx]? = some (p, sv) → slots[idx]? = some (some expr) →
    ∃ (alloc : Alloc), store[p]? = some alloc ∧
      Preterm.HasType signature ctxBody expr [] alloc.type.sort ∧
      (alloc.type.bound = true → ∃ k, expr = .var k ∧ ctxBody[k]? = some (.bound alloc.type.sort))

mutual

private theorem decodeExpr_dummies_prefix (arity : Nat → Option Nat) (argsLen fuel : Nat)
    (dA dB : Statements.Decoding) (cs rs : List UnifyCmd) (x : Preterm)
    (h : Statements.decodeExpr arity argsLen fuel dA cs = some (x, dB, rs)) :
    ∃ ed, dB.dummies = dA.dummies ++ ed := by
  cases fuel with
  | zero => simp [Statements.decodeExpr] at h
  | succ fuel =>
    cases cs with
    | nil => simp [Statements.decodeExpr] at h
    | cons c cs' =>
      cases c with
      | hyp => simp [Statements.decodeExpr] at h
      | ref idx =>
        simp only [Statements.decodeExpr, Option.pure_def, Option.bind_eq_bind] at h
        cases hSl : dA.slots[idx]? with
        | none => simp [hSl] at h
        | some o => cases o with
          | none => simp [hSl] at h
          | some _ => simp [hSl] at h; rcases h with ⟨_, rfl, _⟩; exact ⟨[], by simp⟩
      | dummy s =>
        simp [Statements.decodeExpr] at h; rcases h with ⟨_, rfl, _⟩; exact ⟨[s], rfl⟩
      | term t =>
        simp only [Statements.decodeExpr, Option.pure_def, Option.bind_eq_bind, Option.bind_some] at h
        cases hA : arity t with
        | none => simp [hA] at h
        | some cnt =>
          rw [hA, Option.bind_some] at h
          cases hC : Statements.decodeExprs arity argsLen fuel cnt dA cs' with
          | none => simp [hC] at h
          | some v =>
            rcases v with ⟨_, dM, _⟩
            simp [hC] at h; rcases h with ⟨_, rfl, _⟩
            exact decodeExprs_dummies_prefix arity argsLen fuel cnt dA dM cs' _ _ hC
      | termSave t =>
        simp only [Statements.decodeExpr, Option.pure_def, Option.bind_eq_bind, Option.bind_some] at h
        cases hA : arity t with
        | none => simp [hA] at h
        | some cnt =>
          rw [hA, Option.bind_some] at h
          cases hC : Statements.decodeExprs arity argsLen fuel cnt { dA with slots := dA.slots ++ [none] } cs' with
          | none => simp [hC] at h
          | some v =>
            rcases v with ⟨_, dM, _⟩
            simp [hC] at h; rcases h with ⟨_, rfl, _⟩
            exact decodeExprs_dummies_prefix arity argsLen fuel cnt { dA with slots := dA.slots ++ [none] } dM cs' _ _ hC
termination_by fuel

private theorem decodeExprs_dummies_prefix (arity : Nat → Option Nat) (argsLen fuel count : Nat)
    (dA dB : Statements.Decoding) (cs rs : List UnifyCmd) (xs : List Preterm)
    (h : Statements.decodeExprs arity argsLen fuel count dA cs = some (xs, dB, rs)) :
    ∃ ed, dB.dummies = dA.dummies ++ ed := by
  cases count with
  | zero => simp [Statements.decodeExprs] at h; rcases h with ⟨_, rfl, _⟩; exact ⟨[], by simp⟩
  | succ count =>
    cases fuel with
    | zero => simp [Statements.decodeExprs] at h
    | succ fuel =>
      simp only [Statements.decodeExprs, Option.pure_def, Option.bind_eq_bind] at h
      cases h1 : Statements.decodeExpr arity argsLen fuel dA cs with
      | none => simp [h1] at h
      | some v1 =>
        rcases v1 with ⟨_, d1, r1⟩
        rw [h1, Option.bind_some] at h
        cases h2 : Statements.decodeExprs arity argsLen fuel count d1 r1 with
        | none => simp [h2] at h
        | some v2 =>
          rcases v2 with ⟨_, d2, _⟩
          simp [h2] at h; rcases h with ⟨_, rfl, _⟩
          obtain ⟨ed1, hE1⟩ := decodeExpr_dummies_prefix arity argsLen fuel dA d1 cs r1 _ h1
          obtain ⟨ed2, hE2⟩ := decodeExprs_dummies_prefix arity argsLen fuel count d1 d2 r1 _ _ h2
          exact ⟨ed1 ++ ed2, by rw [hE2, hE1, List.append_assoc]⟩
termination_by fuel

end

mutual

private theorem decodeExpr_def_hasType
    (signature : TermSignature) (ctxFull : Context) (store : List Alloc)
    (typed : TypedStore signature ctxFull store) (bExact : BoundExact ctxFull store)
    (arity : Nat → Option Nat)
    (arities : ∀ t d, signature t = some d → arity t = some d.arguments.length)
    (argsCtx : Context) (finalDummies : List Nat)
    (fuel : Nat) (dec decOut : Statements.Decoding) (cmds rem : List UnifyCmd)
    (expr : Preterm) (u uOut : Unifier) (e : Nat) (restStack : List Nat)
    (hStk : u.stack = e :: restStack)
    (hDec : Statements.decodeExpr arity argsCtx.length fuel dec cmds = some (expr, decOut, rem))
    (hPre : ∃ suf, finalDummies = dec.dummies ++ suf)
    (hPost : ∃ suf, finalDummies = decOut.dummies ++ suf)
    (hSteps : ∃ consumed, cmds = consumed ++ rem ∧ unifySteps store .definition u consumed = some uOut)
    (hSlots : SlotsTyped signature (argsCtx ++ finalDummies.map Binder.bound) store u.heap dec.slots) :
    uOut.stack = restStack ∧
    SlotsTyped signature (argsCtx ++ finalDummies.map Binder.bound) store uOut.heap decOut.slots ∧
    (∃ alloc, store[e]? = some alloc ∧
      Preterm.HasType signature (argsCtx ++ finalDummies.map Binder.bound) expr [] alloc.type.sort ∧
      (alloc.type.bound = true →
        ∃ k, expr = .var k ∧ (argsCtx ++ finalDummies.map Binder.bound)[k]? = some (.bound alloc.type.sort))) := by
  let ctxBody := argsCtx ++ finalDummies.map Binder.bound
  cases fuel with
  | zero => simp [Statements.decodeExpr] at hDec
  | succ fuel =>
    cases cmds with
    | nil => simp [Statements.decodeExpr] at hDec
    | cons cmd cmds' =>
      obtain ⟨consumed, hSplit, hU⟩ := hSteps
      have hConsNe : consumed ≠ [] := by
        obtain ⟨_, c0, _, hS0, hNe0⟩ :=
          Soundness.decodeExpr_source_order arity argsCtx.length (fuel + 1) dec decOut (cmd :: cmds') rem expr hDec
        intro hNil; subst hNil
        have hEqLen : (cmd :: cmds').length = rem.length := by simpa using congrArg List.length hSplit
        have hEqLen2 : (cmd :: cmds').length = c0.length + rem.length := by rw [hS0, List.length_append]
        have hPos : 0 < c0.length := List.length_pos_iff.mpr hNe0
        omega
      cases consumed with
      | nil => exact absurd rfl hConsNe
      | cons c0 cs0 =>
        simp only [List.cons_append, List.cons.injEq] at hSplit
        rcases hSplit with ⟨rfl, hSplitTail⟩
        obtain ⟨u1, hStep1, hStepsTail⟩ := Option.bind_eq_some_iff.mp hU
        cases cmd with
        | hyp => simp [Statements.decodeExpr] at hDec
        | ref idx =>
          simp only [Statements.decodeExpr, Option.pure_def, Option.bind_eq_bind] at hDec
          cases hSlot : dec.slots[idx]? with
          | none => simp [hSlot] at hDec
          | some optE =>
            cases optE with
            | none => simp [hSlot] at hDec
            | some se =>
              simp only [hSlot, Option.bind_some, id_eq, Option.some.injEq, Prod.mk.injEq] at hDec
              rcases hDec with ⟨rfl, rfl, hRemEq⟩
              have hCsNil : cs0 = [] := by
                have hL : cmds'.length = cs0.length + rem.length := by rw [hSplitTail, List.length_append]
                rw [hRemEq] at hL
                exact List.length_eq_zero_iff.mp (by omega)
              subst hCsNil
              cases Option.some.inj hStepsTail
              simp only [unifyStep, hStk, Option.bind_eq_bind, Option.bind_eq_some_iff] at hStep1
              obtain ⟨⟨p, sv⟩, hHeap, hIf⟩ := hStep1
              split at hIf
              · rename_i hEqP; subst hEqP
                cases Option.some.inj hIf
                exact ⟨rfl, hSlots, hSlots.2 idx e sv se hHeap hSlot⟩
              · cases hIf
        | dummy s =>
          simp only [Statements.decodeExpr] at hDec
          cases hDec
          have hCsNil : cs0 = [] := by
            have hL := congrArg List.length hSplitTail
            simp only [List.length_append] at hL
            exact List.length_eq_zero_iff.mp (by omega)
          subst hCsNil
          cases Option.some.inj hStepsTail
          simp only [unifyStep, ne_eq, not_true_eq_false, ↓reduceIte, hStk, Option.bind_eq_bind, Option.bind_eq_some_iff] at hStep1
          obtain ⟨alloc, hStore, hNode⟩ := hStep1
          cases hN : alloc.node with
          | app _ _ => simp [hN] at hNode
          | var v =>
            simp only [hN] at hNode
            split at hNode
            · rename_i hCond
              cases Option.some.inj hNode
              obtain ⟨suf, hFinalEq⟩ := hPost
              have hCtxDum : ctxBody[argsCtx.length + dec.dummies.length]? = some (.bound s) := by
                change (argsCtx ++ finalDummies.map Binder.bound)[argsCtx.length + dec.dummies.length]? = some (.bound s)
                rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
                rw [hFinalEq]
                simp
              have hSortEq : alloc.type.sort = s := hCond.2.1
              have hExprTyped : Preterm.HasType signature ctxBody (.var (argsCtx.length + dec.dummies.length)) [] alloc.type.sort := by
                rw [hSortEq]
                exact Preterm.HasType.var hCtxDum
              have hExprBnd : alloc.type.bound = true →
                  ∃ k, Preterm.var (argsCtx.length + dec.dummies.length) = .var k ∧
                    ctxBody[k]? = some (.bound alloc.type.sort) := by
                intro _; exact ⟨argsCtx.length + dec.dummies.length, rfl, by rw [hSortEq]; exact hCtxDum⟩
              refine ⟨rfl, ⟨by simp [hSlots.1], ?_⟩, ⟨alloc, hStore, hExprTyped, hExprBnd⟩⟩
              intro idx p sv ex hH hSl
              by_cases hOld : idx < u.heap.length
              · rw [List.getElem?_append_left hOld] at hH
                rw [List.getElem?_append_left (by rwa [hSlots.1])] at hSl
                exact hSlots.2 idx p sv ex hH hSl
              · have hLt := (List.getElem?_eq_some_iff.mp hH).1
                simp only [List.length_append, List.length_cons, List.length_nil] at hLt
                have hIdxEq : idx = u.heap.length := by omega
                subst hIdxEq
                simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                  List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hH
                rw [← hSlots.1] at hSl
                simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                  List.getElem?_cons_zero, Option.some.injEq] at hSl
                rcases hH with ⟨rfl, rfl⟩
                subst hSl
                exact ⟨alloc, hStore, hExprTyped, hExprBnd⟩
            · cases hNode
        | term t =>
          simp only [Statements.decodeExpr, Option.pure_def, Option.bind_eq_bind, Option.bind_some] at hDec
          cases hAr : arity t with
          | none => simp [hAr] at hDec
          | some count =>
            rw [hAr, Option.bind_some] at hDec
            cases hCh : Statements.decodeExprs arity argsCtx.length fuel count dec cmds' with
            | none => simp [hCh] at hDec
            | some val =>
              rcases val with ⟨childExprs, decMid, remMid⟩
              simp only [hCh, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hDec
              rcases hDec with ⟨rfl, rfl, rfl⟩
              simp only [unifyStep, unifyTerm, hStk, Option.bind_eq_bind, Option.bind_eq_some_iff] at hStep1
              obtain ⟨alloc, hStore, hNode⟩ := hStep1
              cases hN : alloc.node with
              | var _ => simp [hN] at hNode
              | app head args =>
                simp only [hN] at hNode
                split at hNode
                · rename_i hHead; subst hHead
                  cases Option.some.inj hNode
                  obtain ⟨childImgs, decl, hImgsMap, hDecodeE, hSig, hFitsFull, _⟩ :=
                    TypedStore.application signature ctxFull store typed e head args alloc.type (by rwa [← hN])
                  have hCountEq : count = args.length := by
                    have h1 : args.length = childImgs.length := mapM_some_length hImgsMap
                    have h2 := arities head decl hSig
                    rw [hAr] at h2
                    exact (Option.some.inj h2).trans (hFitsFull.length_eq.symm.trans h1.symm)
                  subst hCountEq
                  obtain ⟨hStkOut, hSlotsOut, hChildRes⟩ :=
                    decodeExprs_def_hasType signature ctxFull store typed bExact arity arities
                      argsCtx finalDummies fuel args.length dec decMid cmds' remMid childExprs
                      { u with stack := args ++ restStack } uOut args restStack rfl rfl
                      hCh hPre hPost ⟨cs0, hSplitTail, hStepsTail⟩ hSlots
                  -- Combine child typings with hFitsFull to get FitsBinder in ctxBody
                  have hFitsBody : List.Forall₂ (Preterm.FitsBinder signature ctxBody) childExprs decl.arguments := by
                    have go : ∀ (as : List Nat) (es imgs : List Preterm) (bs : Context),
                        as.mapM (Soundness.decode store) = some imgs →
                        List.Forall₂ (Preterm.FitsBinder signature ctxFull) imgs bs →
                        List.Forall₂ (fun a ex =>
                          ∃ al, store[a]? = some al ∧
                            Preterm.HasType signature ctxBody ex [] al.type.sort ∧
                            (al.type.bound = true → ∃ k, ex = .var k ∧ ctxBody[k]? = some (.bound al.type.sort)))
                          as es →
                        List.Forall₂ (Preterm.FitsBinder signature ctxBody) es bs := by
                      intro as
                      induction as with
                      | nil =>
                        intro es imgs bs hM hF hR
                        simp at hM; subst hM; cases hF; cases hR; exact .nil
                      | cons a as ihA =>
                        intro es imgs bs hM hF hR
                        simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at hM
                        obtain ⟨img, hImg, imgs', hImgs', hEq⟩ := hM
                        cases Option.some.inj hEq
                        cases hF with
                        | cons hF1 hFs =>
                          cases hR with
                          | cons hR1 hRs =>
                            obtain ⟨al, hAlStore, hAlTy, hAlBnd⟩ := hR1
                            refine .cons ?_ (ihA _ _ _ hImgs' hFs hRs)
                            cases hF1 with
                            | @bound w s hCtxW =>
                              have hNodeVar : al.node = .var w := by
                                cases hAlN : al.node with
                                | var v =>
                                  rw [Soundness.decode] at hImg
                                  split at hImg
                                  · rename_i hNone; rw [hAlStore] at hNone; cases hNone
                                  · rename_i al' hSome
                                    rw [hAlStore] at hSome; cases Option.some.inj hSome
                                    rw [hAlN] at hImg; dsimp only at hImg; cases hImg; rfl
                                | app t' args' =>
                                  obtain ⟨es', _, hEqApp, _⟩ :=
                                    Soundness.decode_application store a t' args' al.type (.var w)
                                      (by rwa [← hAlN]) hImg
                                  exact absurd hEqApp.symm (applyArgs_term_ne_var t' es' w)
                              have hBE := bExact a al hAlStore
                              rw [hNodeVar] at hBE
                              obtain ⟨hBndT, hSortEq⟩ := hBE s hCtxW
                              obtain ⟨k, rfl, hCtxK⟩ := hAlBnd hBndT
                              rw [hSortEq] at hCtxK
                              exact .bound hCtxK
                            | regular hImgTy =>
                              obtain ⟨img2, hImg2, hTy2, _⟩ := typed.expression a al hAlStore
                              have hSameImg : img = img2 := Option.some.inj (hImg.symm.trans hImg2)
                              subst hSameImg
                              have hSortEq := (hImgTy.deterministic hTy2).2
                              rw [hSortEq]
                              exact .regular hAlTy
                    exact go args childExprs childImgs decl.arguments hImgsMap hFitsFull hChildRes
                  have hAppTy : Preterm.HasType signature ctxBody (Preterm.applyArgs (.term head) childExprs) [] decl.resultSort :=
                    (Preterm.HasType.applyArgs_iff signature ctxBody (.term head) childExprs [] decl.resultSort).mpr
                      ⟨decl.arguments, by simpa using Preterm.HasType.term hSig, hFitsBody⟩
                  obtain ⟨imgE, hImgE, hTyE, _⟩ := typed.expression e alloc hStore
                  have hSameE : imgE = Preterm.applyArgs (.term head) childImgs :=
                    Option.some.inj (hImgE.symm.trans hDecodeE)
                  subst hSameE
                  have hAppFull : Preterm.HasType signature ctxFull (Preterm.applyArgs (.term head) childImgs) [] decl.resultSort :=
                    (Preterm.HasType.applyArgs_iff signature ctxFull (.term head) childImgs [] decl.resultSort).mpr
                      ⟨decl.arguments, by simpa using Preterm.HasType.term hSig, hFitsFull⟩
                  have hSortEq : decl.resultSort = alloc.type.sort := (hAppFull.deterministic hTyE).2
                  rw [hSortEq] at hAppTy
                  have hNotBnd : alloc.type.bound = false := by
                    have hBE := bExact e alloc hStore
                    rwa [hN] at hBE
                  exact ⟨hStkOut, hSlotsOut, ⟨alloc, hStore, hAppTy, fun h => by rw [hNotBnd] at h; cases h⟩⟩
                · cases hNode
        | termSave t =>
          simp only [Statements.decodeExpr, Option.pure_def, Option.bind_eq_bind, Option.bind_some] at hDec
          cases hAr : arity t with
          | none => simp [hAr] at hDec
          | some count =>
            rw [hAr, Option.bind_some] at hDec
            let decRes : Statements.Decoding := { dec with slots := dec.slots ++ [none] }
            change (Statements.decodeExprs arity argsCtx.length fuel count decRes cmds').bind _ = _ at hDec
            cases hCh : Statements.decodeExprs arity argsCtx.length fuel count decRes cmds' with
            | none => simp [hCh] at hDec
            | some val =>
              rcases val with ⟨childExprs, decMid, remMid⟩
              simp only [hCh, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hDec
              rcases hDec with ⟨rfl, rfl, rfl⟩
              simp only [unifyStep, unifyTerm, hStk, Option.bind_eq_bind, Option.bind_eq_some_iff] at hStep1
              obtain ⟨alloc, hStore, hNode⟩ := hStep1
              cases hN : alloc.node with
              | var _ => simp [hN] at hNode
              | app head args =>
                simp only [hN] at hNode
                split at hNode
                · rename_i hHead; subst hHead
                  cases Option.some.inj hNode
                  obtain ⟨childImgs, decl, hImgsMap, hDecodeE, hSig, hFitsFull, _⟩ :=
                    TypedStore.application signature ctxFull store typed e head args alloc.type (by rwa [← hN])
                  have hCountEq : count = args.length := by
                    have h1 : args.length = childImgs.length := mapM_some_length hImgsMap
                    have h2 := arities head decl hSig
                    rw [hAr] at h2
                    exact (Option.some.inj h2).trans (hFitsFull.length_eq.symm.trans h1.symm)
                  subst hCountEq
                  have hSlotsRes : SlotsTyped signature ctxBody store (u.heap ++ [(e, true)]) decRes.slots := by
                    refine ⟨by simp [decRes, hSlots.1], ?_⟩
                    intro idx p sv ex hH hSl
                    by_cases hOld : idx < u.heap.length
                    · rw [List.getElem?_append_left hOld] at hH
                      simp only [decRes, List.getElem?_append_left (by rwa [hSlots.1])] at hSl
                      exact hSlots.2 idx p sv ex hH hSl
                    · have hLt := (List.getElem?_eq_some_iff.mp hH).1
                      simp only [List.length_append, List.length_cons, List.length_nil] at hLt
                      have hIdxEq : idx = u.heap.length := by omega
                      subst hIdxEq
                      simp only [decRes, ← hSlots.1, List.getElem?_append_right (Nat.le_refl _),
                        Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hSl
                      cases hSl
                  obtain ⟨hStkOut, hSlotsMid, hChildRes⟩ :=
                    decodeExprs_def_hasType signature ctxFull store typed bExact arity arities
                      argsCtx finalDummies fuel args.length decRes decMid cmds' remMid childExprs
                      { u with stack := args ++ restStack, heap := u.heap ++ [(e, true)] } uOut args restStack
                      rfl rfl hCh hPre hPost ⟨cs0, hSplitTail, hStepsTail⟩ hSlotsRes
                  have hFitsBody : List.Forall₂ (Preterm.FitsBinder signature ctxBody) childExprs decl.arguments := by
                    have go : ∀ (as : List Nat) (es imgs : List Preterm) (bs : Context),
                        as.mapM (Soundness.decode store) = some imgs →
                        List.Forall₂ (Preterm.FitsBinder signature ctxFull) imgs bs →
                        List.Forall₂ (fun a ex =>
                          ∃ al, store[a]? = some al ∧
                            Preterm.HasType signature ctxBody ex [] al.type.sort ∧
                            (al.type.bound = true → ∃ k, ex = .var k ∧ ctxBody[k]? = some (.bound al.type.sort)))
                          as es →
                        List.Forall₂ (Preterm.FitsBinder signature ctxBody) es bs := by
                      intro as
                      induction as with
                      | nil =>
                        intro es imgs bs hM hF hR
                        simp at hM; subst hM; cases hF; cases hR; exact .nil
                      | cons a as ihA =>
                        intro es imgs bs hM hF hR
                        simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at hM
                        obtain ⟨img, hImg, imgs', hImgs', hEq⟩ := hM
                        cases Option.some.inj hEq
                        cases hF with
                        | cons hF1 hFs =>
                          cases hR with
                          | cons hR1 hRs =>
                            obtain ⟨al, hAlStore, hAlTy, hAlBnd⟩ := hR1
                            refine .cons ?_ (ihA _ _ _ hImgs' hFs hRs)
                            cases hF1 with
                            | @bound w s hCtxW =>
                              have hNodeVar : al.node = .var w := by
                                cases hAlN : al.node with
                                | var v =>
                                  rw [Soundness.decode] at hImg
                                  split at hImg
                                  · rename_i hNone; rw [hAlStore] at hNone; cases hNone
                                  · rename_i al' hSome
                                    rw [hAlStore] at hSome; cases Option.some.inj hSome
                                    rw [hAlN] at hImg; dsimp only at hImg; cases hImg; rfl
                                | app t' args' =>
                                  obtain ⟨es', _, hEqApp, _⟩ :=
                                    Soundness.decode_application store a t' args' al.type (.var w)
                                      (by rwa [← hAlN]) hImg
                                  exact absurd hEqApp.symm (applyArgs_term_ne_var t' es' w)
                              have hBE := bExact a al hAlStore
                              rw [hNodeVar] at hBE
                              obtain ⟨hBndT, hSortEq⟩ := hBE s hCtxW
                              obtain ⟨k, rfl, hCtxK⟩ := hAlBnd hBndT
                              rw [hSortEq] at hCtxK
                              exact .bound hCtxK
                            | regular hImgTy =>
                              obtain ⟨img2, hImg2, hTy2, _⟩ := typed.expression a al hAlStore
                              have hSameImg : img = img2 := Option.some.inj (hImg.symm.trans hImg2)
                              subst hSameImg
                              have hSortEq := (hImgTy.deterministic hTy2).2
                              rw [hSortEq]
                              exact .regular hAlTy
                    exact go args childExprs childImgs decl.arguments hImgsMap hFitsFull hChildRes
                  have hAppTy : Preterm.HasType signature ctxBody (Preterm.applyArgs (.term head) childExprs) [] decl.resultSort :=
                    (Preterm.HasType.applyArgs_iff signature ctxBody (.term head) childExprs [] decl.resultSort).mpr
                      ⟨decl.arguments, by simpa using Preterm.HasType.term hSig, hFitsBody⟩
                  obtain ⟨imgE, hImgE, hTyE, _⟩ := typed.expression e alloc hStore
                  have hSameE : imgE = Preterm.applyArgs (.term head) childImgs :=
                    Option.some.inj (hImgE.symm.trans hDecodeE)
                  subst hSameE
                  have hAppFull : Preterm.HasType signature ctxFull (Preterm.applyArgs (.term head) childImgs) [] decl.resultSort :=
                    (Preterm.HasType.applyArgs_iff signature ctxFull (.term head) childImgs [] decl.resultSort).mpr
                      ⟨decl.arguments, by simpa using Preterm.HasType.term hSig, hFitsFull⟩
                  have hSortEq : decl.resultSort = alloc.type.sort := (hAppFull.deterministic hTyE).2
                  rw [hSortEq] at hAppTy
                  have hNotBnd : alloc.type.bound = false := by
                    have hBE := bExact e alloc hStore
                    rwa [hN] at hBE
                  have hHeapPrefix : ∃ eh, uOut.heap = (u.heap ++ [(e, true)]) ++ eh := by
                    have goH : ∀ (cs : List UnifyCmd) (ua ub : Unifier),
                        unifySteps store .definition ua cs = some ub → ∃ eh, ub.heap = ua.heap ++ eh := by
                      intro cs
                      induction cs with
                      | nil => intro ua ub h; cases Option.some.inj h; exact ⟨[], by simp⟩
                      | cons c cs ihC =>
                        intro ua ub h
                        obtain ⟨um, hS, hT⟩ := Option.bind_eq_some_iff.mp h
                        obtain ⟨eh2, h2⟩ := ihC um ub hT
                        have h1 : ∃ eh1, um.heap = ua.heap ++ eh1 := by
                          cases c with
                          | ref idx =>
                            simp only [unifyStep, Option.bind_eq_bind, Option.bind_eq_some_iff] at hS
                            obtain ⟨⟨_, _⟩, _, hIf⟩ := hS
                            cases hSt : ua.stack with
                            | nil => simp [hSt] at hIf
                            | cons _ _ =>
                              simp only [hSt] at hIf
                              split at hIf
                              · cases Option.some.inj hIf; exact ⟨[], by simp⟩
                              · cases hIf
                          | term t' =>
                            simp only [unifyStep, unifyTerm] at hS
                            cases hSt : ua.stack with
                            | nil => simp [hSt] at hS
                            | cons _ _ =>
                              simp only [hSt, Option.bind_eq_bind, Option.bind_eq_some_iff] at hS
                              obtain ⟨al, _, hN'⟩ := hS
                              cases hAlN : al.node with
                              | var _ => simp [hAlN] at hN'
                              | app _ _ =>
                                simp only [hAlN] at hN'
                                split at hN'
                                · cases Option.some.inj hN'; exact ⟨[], by simp⟩
                                · cases hN'
                          | termSave t' =>
                            simp only [unifyStep, unifyTerm] at hS
                            cases hSt : ua.stack with
                            | nil => simp [hSt] at hS
                            | cons p' _ =>
                              simp only [hSt, Option.bind_eq_bind, Option.bind_eq_some_iff] at hS
                              obtain ⟨al, _, hN'⟩ := hS
                              cases hAlN : al.node with
                              | var _ => simp [hAlN] at hN'
                              | app _ _ =>
                                simp only [hAlN] at hN'
                                split at hN'
                                · cases Option.some.inj hN'; exact ⟨[(p', true)], rfl⟩
                                · cases hN'
                          | dummy s' =>
                            simp only [unifyStep, ne_eq, not_true_eq_false, ↓reduceIte] at hS
                            cases hSt : ua.stack with
                            | nil => simp [hSt] at hS
                            | cons p' _ =>
                              simp only [hSt, Option.bind_eq_bind, Option.bind_eq_some_iff] at hS
                              obtain ⟨al, _, hN'⟩ := hS
                              cases hAlN : al.node with
                              | app _ _ => simp [hAlN] at hN'
                              | var _ =>
                                simp only [hAlN] at hN'
                                split at hN'
                                · cases Option.some.inj hN'; exact ⟨[(p', false)], rfl⟩
                                · cases hN'
                          | hyp => simp [unifyStep] at hS
                        obtain ⟨eh1, h1⟩ := h1
                        exact ⟨eh1 ++ eh2, by rw [h2, h1, List.append_assoc]⟩
                    exact goH cs0 _ uOut hStepsTail
                  refine ⟨hStkOut, ⟨by simp [hSlotsMid.1], ?_⟩,
                    ⟨alloc, hStore, hAppTy, fun h => by rw [hNotBnd] at h; cases h⟩⟩
                  intro idx p sv ex hH hSl
                  by_cases hIsSlot : idx = dec.slots.length
                  · subst hIsSlot
                    have hSlotLt : dec.slots.length < decMid.slots.length := by
                      obtain ⟨eh, hHOut⟩ := hHeapPrefix
                      rw [hSlotsMid.1, hHOut]; simp [hSlots.1]
                    simp only [List.getElem?_set_self hSlotLt, Option.some.injEq] at hSl
                    subst hSl
                    obtain ⟨eh, hHOut⟩ := hHeapPrefix
                    rw [hHOut, List.append_assoc, hSlots.1, List.getElem?_append_right (Nat.le_refl _),
                        Nat.sub_self] at hH
                    simp only [List.singleton_append, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hH
                    rw [← hH.1]
                    exact ⟨alloc, hStore, hAppTy, fun h => by rw [hNotBnd] at h; cases h⟩
                  · rw [List.getElem?_set_ne (Ne.symm hIsSlot)] at hSl
                    exact hSlotsMid.2 idx p sv ex hH hSl
                · cases hNode
termination_by fuel

private theorem decodeExprs_def_hasType
    (signature : TermSignature) (ctxFull : Context) (store : List Alloc)
    (typed : TypedStore signature ctxFull store) (bExact : BoundExact ctxFull store)
    (arity : Nat → Option Nat)
    (arities : ∀ t d, signature t = some d → arity t = some d.arguments.length)
    (argsCtx : Context) (finalDummies : List Nat)
    (fuel count : Nat) (dec decOut : Statements.Decoding) (cmds rem : List UnifyCmd)
    (exprs : List Preterm) (u uOut : Unifier) (argPos restStack : List Nat)
    (hLen : argPos.length = count)
    (hStk : u.stack = argPos ++ restStack)
    (hDec : Statements.decodeExprs arity argsCtx.length fuel count dec cmds = some (exprs, decOut, rem))
    (hPre : ∃ suf, finalDummies = dec.dummies ++ suf)
    (hPost : ∃ suf, finalDummies = decOut.dummies ++ suf)
    (hSteps : ∃ consumed, cmds = consumed ++ rem ∧ unifySteps store .definition u consumed = some uOut)
    (hSlots : SlotsTyped signature (argsCtx ++ finalDummies.map Binder.bound) store u.heap dec.slots) :
    uOut.stack = restStack ∧
    SlotsTyped signature (argsCtx ++ finalDummies.map Binder.bound) store uOut.heap decOut.slots ∧
    List.Forall₂ (fun a ex =>
      ∃ alloc, store[a]? = some alloc ∧
        Preterm.HasType signature (argsCtx ++ finalDummies.map Binder.bound) ex [] alloc.type.sort ∧
        (alloc.type.bound = true →
          ∃ k, ex = .var k ∧ (argsCtx ++ finalDummies.map Binder.bound)[k]? = some (.bound alloc.type.sort)))
      argPos exprs := by
  cases count with
  | zero =>
    have hNil : argPos = [] := List.length_eq_zero_iff.mp hLen
    subst hNil
    simp only [Statements.decodeExprs, Option.some.injEq, Prod.mk.injEq] at hDec
    rcases hDec with ⟨rfl, rfl, hRemEq⟩
    obtain ⟨consumed, hSplit, hU⟩ := hSteps
    have hConsNil : consumed = [] := by
      have hL : cmds.length = consumed.length + rem.length := by rw [hSplit, List.length_append]
      rw [hRemEq] at hL
      exact List.length_eq_zero_iff.mp (by omega)
    subst hConsNil
    cases Option.some.inj hU
    exact ⟨hStk, hSlots, .nil⟩
  | succ count =>
    cases fuel with
    | zero => simp [Statements.decodeExprs] at hDec
    | succ fuel =>
      cases argPos with
      | nil => simp at hLen
      | cons a as =>
        simp only [Statements.decodeExprs, Option.pure_def, Option.bind_eq_bind] at hDec
        cases h1 : Statements.decodeExpr arity argsCtx.length fuel dec cmds with
        | none => simp [h1] at hDec
        | some v1 =>
          rcases v1 with ⟨e1, dec1, rem1⟩
          rw [h1, Option.bind_some] at hDec
          cases h2 : Statements.decodeExprs arity argsCtx.length fuel count dec1 rem1 with
          | none => simp [h2] at hDec
          | some v2 =>
            rcases v2 with ⟨es2, dec2, rem2⟩
            simp only [h2, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hDec
            rcases hDec with ⟨rfl, rfl, rfl⟩
            obtain ⟨_, c1, _, hSplit1, _⟩ :=
              Soundness.decodeExpr_source_order arity argsCtx.length fuel dec dec1 cmds rem1 e1 h1
            obtain ⟨_, c2, _, hSplit2, _⟩ :=
              Soundness.decodeExprs_source_order arity argsCtx.length fuel count dec1 dec2 rem1 rem2 es2 h2
            obtain ⟨consumed, hSplitAll, hUAll⟩ := hSteps
            have hConsEq : consumed = c1 ++ c2 := by
              have hEq : consumed ++ rem2 = (c1 ++ c2) ++ rem2 := by
                rw [← hSplitAll, hSplit1, hSplit2, List.append_assoc]
              exact List.append_cancel_right hEq
            subst hConsEq
            rw [unifySteps_append] at hUAll
            obtain ⟨u1, hU1, hU2⟩ := Option.bind_eq_some_iff.mp hUAll
            obtain ⟨ed2, hEd2⟩ := decodeExprs_dummies_prefix arity argsCtx.length fuel count dec1 dec2 rem1 rem2 es2 h2
            obtain ⟨suf, hSuf⟩ := hPost
            have hMidPre : ∃ suf', finalDummies = dec1.dummies ++ suf' :=
              ⟨ed2 ++ suf, by rw [hSuf, hEd2, List.append_assoc]⟩
            obtain ⟨hStk1, hSlots1, hRes1⟩ :=
              decodeExpr_def_hasType signature ctxFull store typed bExact arity arities
                argsCtx finalDummies fuel dec dec1 cmds rem1 e1 u u1 a (as ++ restStack)
                hStk h1 hPre hMidPre ⟨c1, hSplit1, hU1⟩ hSlots
            obtain ⟨hStk2, hSlots2, hRes2⟩ :=
              decodeExprs_def_hasType signature ctxFull store typed bExact arity arities
                argsCtx finalDummies fuel count dec1 dec2 rem1 rem2 es2 u1 uOut as restStack
                (by simp at hLen; exact hLen) hStk1 h2 hMidPre ⟨suf, hSuf⟩ ⟨c2, hSplit2, hU2⟩ hSlots1
            exact ⟨hStk2, hSlots2, .cons hRes1 hRes2⟩
termination_by fuel

end

/-! ### Stage 3: Inductive construction of `KernelDeclarations` over `verifyFrom` -/

private theorem checkTermDecl_admits
    (signature : TermSignature) (definitions : Definition.Signature) (theorems : TheoremSignature)
    (declared : Tables) (entry : TermEntry) (proof : List ProofCmd)
    (hDecls : KernelDeclarations signature definitions theorems declared)
    (hChecked : checkTermDecl declared entry proof = true) :
    ∃ (decl : TermDecl) (body : Option Definition.Body),
      Statements.termDecl declared.terms entry = some (decl, body) ∧
      decl.arguments.length = entry.args.length ∧
      (∀ cmds, entry.value = some cmds →
        ∃ b, body = some b ∧
          Preterm.HasType signature (decl.arguments ++ b.dummies.map Binder.bound)
            b.expression [] decl.resultSort) := by
  unfold checkTermDecl at hChecked
  cases hSort : declared.sorts[entry.sort]? with
  | none => simp [hSort] at hChecked
  | some info =>
    rw [hSort] at hChecked
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hChecked
    rcases hChecked with ⟨⟨⟨_, hRetSort⟩, hRetBnd⟩, hRest⟩
    cases hLoad : loadArgs declared.sorts (entry.args ++ [entry.ret]) with
    | none => simp [hLoad] at hRest
    | some loaded =>
      rw [hLoad] at hRest
      have hLoadArgs : loadArgs declared.sorts entry.args = some (loaded.forTermProof entry.args.length) :=
        Mettapedia.Languages.MM0.MeTTa.MMBExecution.validated_return_initializes_arguments
          declared.sorts entry.args entry.ret loaded hLoad hRetBnd
      cases hVal : entry.value with
      | none =>
        refine ⟨⟨Statements.context entry.args, entry.sort,
                  entry.ret.deps.image fun rank => (Statements.boundPositions entry.args).getD rank rank⟩,
                none, ?_, by simp [Statements.context], fun cmds h => by cases h⟩
        simp [Statements.termDecl, hVal]
      | some value =>
        simp only [hVal] at hRest
        cases hRun : run declared .definition (loaded.forTermProof entry.args.length) proof with
        | none => simp [hRun] at hRest
        | some after =>
          simp only [hRun] at hRest
          rcases after with ⟨store, stk, hp, hs, nb, vc⟩
          cases stk with
          | nil => simp at hRest
          | cons elem rest =>
            cases rest with
            | cons _ _ => simp at hRest
            | nil =>
              cases elem with
              | proof _ | conv _ _ | goal _ _ => simp at hRest
              | expr e =>
                cases hTy : (store[e]?).map (·.type) with
                | none => simp [hTy] at hRest
                | some ty =>
                  simp only [hTy, Bool.and_eq_true, decide_eq_true_eq] at hRest
                  rcases hRest with ⟨⟨hFits, _⟩, hUnifySome⟩
                  obtain ⟨uAfter, hUnify⟩ := Option.isSome_iff_exists.mp hUnifySome
                  have hInitTy := run_initialized_typing_and_boundExact signature declared .definition
                    hDecls.terms entry.args proof (loaded.forTermProof entry.args.length)
                    ⟨store, [.expr e], hp, hs, nb, vc⟩ hLoadArgs hRun
                  obtain ⟨bodyExpr, decMid, hSteps, hDecExpr, hTermDecl⟩ :=
                    unifyRun_def_decodes_termDecl signature _ declared store hInitTy.1 hDecls.arities
                      entry value e uAfter hVal hUnify
                  -- Initial slots for entry.args are typed in ctxBody
                  let ctxBody := Statements.context entry.args ++ decMid.dummies.map Binder.bound
                  have hInitSlots : SlotsTyped signature ctxBody store
                      ((List.range entry.args.length).map (·, false))
                      (Statements.initial entry.args.length).slots := by
                    refine ⟨by simp [Statements.initial], ?_⟩
                    intro idx p sv ex hH hSl
                    by_cases hIdxLt : idx < entry.args.length
                    · simp only [List.getElem?_map, List.getElem?_range hIdxLt, Option.map_some,
                        Option.some.injEq, Prod.mk.injEq] at hH
                      rcases hH with ⟨rfl, rfl⟩
                      simp only [Statements.initial, List.getElem?_map, List.getElem?_range hIdxLt,
                        Option.map_some, Option.some.injEq] at hSl
                      subst hSl
                      obtain ⟨hLStore, _, _, _, _, _⟩ :=
                        Mettapedia.Languages.MM0.MeTTa.MMBExecution.loadArgs_variable_shape
                          declared.sorts entry.args (loaded.forTermProof entry.args.length) hLoadArgs
                      obtain ⟨extraS, hStoreExt⟩ :=
                        run_preserves_store_prefix declared .definition (loaded.forTermProof entry.args.length)
                          ⟨store, [.expr e], hp, hs, nb, vc⟩ proof hRun
                      have hAtLoaded : (loaded.forTermProof entry.args.length).store[idx]? =
                          some ⟨.var idx, entry.args[idx]'hIdxLt⟩ := by
                        rw [hLStore, List.getElem?_map, List.getElem?_zipIdx, List.getElem?_eq_getElem hIdxLt]
                        simp
                      have hAtStore : store[idx]? = some ⟨.var idx, entry.args[idx]'hIdxLt⟩ := by
                        have hLtS : idx < (loaded.forTermProof entry.args.length).store.length := by
                          rw [hLStore]; simp [hIdxLt]
                        change (⟨store, [.expr e], hp, hs, nb, vc⟩ : Formats.MMB.State).store[idx]? = _
                        rw [hStoreExt, List.getElem?_append_left hLtS]
                        exact hAtLoaded
                      have hCtxAt : ctxBody[idx]? = some (Statements.binder (Statements.boundPositions entry.args) (entry.args[idx]'hIdxLt)) := by
                        have hLtC : idx < (Statements.context entry.args).length := by
                          simpa [Statements.context] using hIdxLt
                        dsimp only [ctxBody]
                        rw [List.getElem?_append_left hLtC, Statements.context, List.getElem?_map,
                            List.getElem?_eq_getElem hIdxLt]
                        rfl
                      have hSortB : (Statements.binder (Statements.boundPositions entry.args) (entry.args[idx]'hIdxLt)).sort =
                          (entry.args[idx]'hIdxLt).sort := by
                        unfold Statements.binder; split <;> rfl
                      refine ⟨⟨.var idx, entry.args[idx]'hIdxLt⟩, hAtStore, ?_, ?_⟩
                      · rw [← hSortB]; exact Preterm.HasType.var hCtxAt
                      · intro hBnd
                        dsimp only at hBnd
                        refine ⟨idx, rfl, ?_⟩
                        rw [hCtxAt]
                        simp [Statements.binder, hBnd]
                    · have hGe : entry.args.length ≤ idx := Nat.le_of_not_lt hIdxLt
                      have hNone : ((List.range entry.args.length).map (·, false))[idx]? = none :=
                        List.getElem?_eq_none (by simp [hGe])
                      rw [hNone] at hH; cases hH
                  have hDecTyped := decodeExpr_def_hasType signature _ store hInitTy.1 hInitTy.2
                    (Statements.arityOf declared.terms) hDecls.arities
                    (Statements.context entry.args) decMid.dummies (2 * value.length + 2)
                    (Statements.initial entry.args.length) decMid value [] bodyExpr
                    ⟨[e], (List.range entry.args.length).map (·, false), [], []⟩ uAfter e []
                    rfl (by simpa [Statements.context] using hDecExpr)
                    ⟨decMid.dummies, by simp [Statements.initial]⟩ ⟨[], by simp⟩
                    ⟨value, by simp, hSteps⟩ hInitSlots
                  obtain ⟨allocE, hStoreE, hBodyTy, _⟩ := hDecTyped.2.2
                  have hTyEq : allocE.type = ty := by
                    rw [hStoreE] at hTy; exact Option.some.inj hTy
                  have hSortEq : allocE.type.sort = entry.sort := by
                    rw [hTyEq]
                    simp only [ExprType.fits, Bool.and_eq_true, beq_iff_eq] at hFits
                    exact hFits.1.trans hRetSort
                  rw [hSortEq] at hBodyTy
                  refine ⟨⟨Statements.context entry.args, entry.sort,
                            entry.ret.deps.image fun rank => (Statements.boundPositions entry.args).getD rank rank⟩,
                          some ⟨decMid.dummies, bodyExpr⟩, hTermDecl, by simp [Statements.context], ?_⟩
                  intro cmds hC
                  cases Option.some.inj hC
                  exact ⟨⟨decMid.dummies, bodyExpr⟩, rfl, hBodyTy⟩

private theorem checkAssertion_decodes_theoremDecl
    (signature : TermSignature) (definitions : Definition.Signature) (theorems : TheoremSignature)
    (declared : Tables) (entry : ThmEntry) (proof : List ProofCmd) (isAxiom : Bool)
    (hDecls : KernelDeclarations signature definitions theorems declared)
    (hChecked : checkAssertion declared entry proof isAxiom = true) :
    ∃ decl, Statements.theoremDecl declared.terms entry = some decl := by
  unfold checkAssertion at hChecked
  cases hLoad : loadArgs declared.sorts entry.args with
  | none => simp [hLoad] at hChecked
  | some loaded =>
    rw [hLoad, Option.bind_some] at hChecked
    cases hRun : run declared .assertion loaded proof with
    | none => simp [hRun] at hChecked
    | some after =>
      rw [hRun] at hChecked
      have hInitTy := run_initialized_typing_and_boundExact signature declared .assertion
        hDecls.terms entry.args proof loaded after hLoad hRun
      unfold finishAssertion at hChecked
      rcases after with ⟨store, stk, hp, hs, nb, vc⟩
      cases stk with
      | nil => cases isAxiom <;> simp at hChecked
      | cons elem rest =>
        cases rest with
        | cons _ _ => cases isAxiom <;> simp at hChecked
        | nil =>
          cases isAxiom with
          | true =>
            cases elem with
            | expr e =>
              simp only [Bool.and_eq_true] at hChecked
              obtain ⟨uAfter, hUnify⟩ := Option.isSome_iff_exists.mp hChecked.2
              exact unifyRun_stmt_decodes_theoremDecl signature _ declared store hInitTy.1 hDecls.arities
                entry e hs uAfter hUnify
            | proof _ | conv _ _ | goal _ _ => simp at hChecked
          | false =>
            cases elem with
            | proof e =>
              simp only [Bool.and_eq_true] at hChecked
              obtain ⟨uAfter, hUnify⟩ := Option.isSome_iff_exists.mp hChecked.2
              exact unifyRun_stmt_decodes_theoremDecl signature _ declared store hInitTy.1 hDecls.arities
                entry e hs uAfter hUnify
            | expr _ | conv _ _ | goal _ _ => simp at hChecked

private theorem countP_append (p : Statement → Bool) (xs ys : List Statement) :
    (xs ++ ys).countP p = xs.countP p + ys.countP p := List.countP_append

private theorem take_succ_of_getElem? {α : Type} (xs : List α) (n : Nat) (x : α)
    (h : xs[n]? = some x) : xs.take (n + 1) = xs.take n ++ [x] := by
  rw [List.take_add_one, h, Option.toList_some]

/-- By induction over verified statements, every prefix of a verified MMB file constructs its
own `(signature, definitions, theorems)` together with a complete `KernelDeclarations` proof
(including kernel `Preterm.HasType` for every definition body). -/
theorem verify_prefix_kernelDeclarations (source : Tables)
    (preceding suffix : List Statement)
    (accepted : verify source (preceding ++ suffix) = true) :
    ∃ (signature : TermSignature) (definitions : Definition.Signature)
      (theorems : TheoremSignature),
      KernelDeclarations signature definitions theorems (precedingTables source preceding) ∧
      (∀ t d, signature t = some d → t < (precedingTables source preceding).terms.length) := by
  induction preceding using List.reverseRecOn generalizing suffix with
  | nil =>
    refine ⟨fun _ => none, fun _ => none, fun _ => none, ?_, fun _ _ h => by cases h⟩
    constructor
    · intro _ _ h; simp [precedingTables] at h
    · intro _ _ _ h; simp [precedingTables] at h
    · intro _ _ h; simp [precedingTables] at h
    · intro _ _ h; cases h
  | append_singleton pref stmt ih =>
    have hAcc : verify source (pref ++ stmt :: suffix) = true := by
      simpa [List.append_assoc] using accepted
    obtain ⟨sig, defs, thms, hDecls, hDom⟩ := ih (stmt :: suffix) hAcc
    have hCont := verifyFrom_after_prefix source 0 0 0 pref (stmt :: suffix) hAcc
    simp only [Nat.zero_add] at hCont
    let nS := pref.countP fun s => s.kind == .sort
    let nT := pref.countP fun s => s.kind == .term
    let nK := pref.countP fun s => s.kind == .axiomDecl || s.kind == .theoremDecl
    let prevTables : Tables := precedingTables source pref
    cases hKind : stmt.kind with
    | sort =>
      have hSameT : (precedingTables source (pref ++ [stmt])).terms = prevTables.terms := by
        simp [precedingTables, prevTables, List.countP_append, hKind]
      have hSameK : (precedingTables source (pref ++ [stmt])).thms = prevTables.thms := by
        simp [precedingTables, prevTables, List.countP_append, hKind]
      refine ⟨sig, defs, thms, ?_, ?_⟩
      · constructor
        · rw [hSameT]; exact hDecls.terms
        · rw [hSameT]; exact hDecls.definitions
        · rw [hSameT, hSameK]; exact hDecls.theorems
        · rw [hSameT]; exact hDecls.arities
      · rw [hSameT]; exact hDom
    | term =>
      simp only [verifyFrom, hKind] at hCont
      change (match source.terms[nT]? with
        | some entry => checkTermDecl prevTables entry stmt.proof &&
            verifyFrom source nS (nT + 1) nK suffix
        | none => false) = true at hCont
      cases hRead : source.terms[nT]? with
      | none => simp [hRead] at hCont
      | some entry =>
        rw [hRead, Bool.and_eq_true] at hCont
        have hTermChecked : checkTermDecl prevTables entry stmt.proof = true := hCont.1
        obtain ⟨newDecl, newBody, hNewTD, hNewArgLen, hNewDef⟩ :=
          checkTermDecl_admits sig defs thms prevTables entry stmt.proof hDecls hTermChecked
        have hTermsEq : (precedingTables source (pref ++ [stmt])).terms = prevTables.terms ++ [entry] := by
          simp only [precedingTables, prevTables, List.countP_append, List.countP_cons, List.countP_nil,
            hKind, beq_self_eq_true, ↓reduceIte, Nat.zero_add]
          exact take_succ_of_getElem? source.terms nT entry hRead
        have hThmsEq : (precedingTables source (pref ++ [stmt])).thms = prevTables.thms := by
          simp [precedingTables, prevTables, List.countP_append, hKind]
        have hPrevLen : prevTables.terms.length = nT := by
          have hLt : nT < source.terms.length := (List.getElem?_eq_some_iff.mp hRead).1
          simp [prevTables, precedingTables, nT, Nat.min_eq_left (Nat.le_of_lt hLt)]
        let sig' : TermSignature := fun t => if t = nT then some newDecl else sig t
        let defs' : Definition.Signature := fun t => if t = nT then newBody else defs t
        have hSigMono : ∀ t d, sig t = some d → sig' t = some d := by
          intro t d hS
          have hLt : t < nT := by rw [← hPrevLen]; exact hDom t d hS
          simp [sig', Nat.ne_of_lt hLt, hS]
        refine ⟨sig', defs', thms, ?_, ?_⟩
        · constructor
          · intro t e hGet
            rw [hTermsEq] at hGet ⊢
            by_cases hOld : t < prevTables.terms.length
            · rw [List.getElem?_append_left hOld] at hGet
              obtain ⟨d, b, hTD, hS⟩ := hDecls.terms t e hGet
              exact ⟨d, b, termDecl_append_term prevTables.terms entry e hTD, hSigMono t d hS⟩
            · have hLt := (List.getElem?_eq_some_iff.mp hGet).1
              simp only [List.length_append, List.length_cons, List.length_nil] at hLt
              have hEq : t = prevTables.terms.length := by omega
              subst hEq
              simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                List.getElem?_cons_zero, Option.some.injEq] at hGet
              subst hGet
              exact ⟨newDecl, newBody, termDecl_append_term prevTables.terms entry entry hNewTD,
                by simp [sig', hPrevLen]⟩
          · intro t e cmds hGet hVal
            rw [hTermsEq] at hGet ⊢
            by_cases hOld : t < prevTables.terms.length
            · rw [List.getElem?_append_left hOld] at hGet
              obtain ⟨d, b, hTD, hS, hD, hTy⟩ := hDecls.definitions t e cmds hGet hVal
              have hNe : t ≠ nT := by omega
              exact ⟨d, b, termDecl_append_term prevTables.terms entry e hTD,
                hSigMono t d hS, by simp [defs', hNe, hD], hasType_sig_mono hSigMono hTy⟩
            · have hLt := (List.getElem?_eq_some_iff.mp hGet).1
              simp only [List.length_append, List.length_cons, List.length_nil] at hLt
              have hEq : t = prevTables.terms.length := by omega
              subst hEq
              simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                List.getElem?_cons_zero, Option.some.injEq] at hGet
              subst hGet
              obtain ⟨b, hBodyEq, hBodyTy⟩ := hNewDef cmds hVal
              subst hBodyEq
              exact ⟨newDecl, b, termDecl_append_term prevTables.terms entry entry hNewTD,
                by simp [sig', hPrevLen], by simp [defs', hPrevLen], hasType_sig_mono hSigMono hBodyTy⟩
          · intro k e hGet
            rw [hThmsEq] at hGet
            rw [hTermsEq]
            obtain ⟨d, hTD, hK⟩ := hDecls.theorems k e hGet
            exact ⟨d, theoremDecl_append_term prevTables.terms entry e hTD, hK⟩
          · intro t d hS
            rw [hTermsEq]
            by_cases hEq : t = nT
            · subst hEq
              simp only [sig', ↓reduceIte, Option.some.injEq] at hS
              subst hS
              simp [Statements.arityOf, ← hPrevLen, hNewArgLen]
            · simp only [sig', hEq, ↓reduceIte] at hS
              exact arityOf_append_mono prevTables.terms entry t _ (hDecls.arities t d hS)
        · intro t d hS
          rw [hTermsEq, List.length_append, List.length_cons, List.length_nil, hPrevLen]
          by_cases hEq : t = nT
          · omega
          · simp only [sig', hEq, ↓reduceIte] at hS
            have hLt := hDom t d hS
            rw [hPrevLen] at hLt
            omega
    | axiomDecl | theoremDecl =>
      simp only [verifyFrom, hKind] at hCont
      cases hRead : source.thms[nK]? with
      | none =>
        have hRead' : source.thms[pref.countP fun statement =>
            statement.kind == .axiomDecl || statement.kind == .theoremDecl]? = none := hRead
        simp [hRead'] at hCont
      | some entry =>
        have hRead' : source.thms[pref.countP fun statement =>
            statement.kind == .axiomDecl || statement.kind == .theoremDecl]? = some entry := hRead
        rw [hRead', Bool.and_eq_true] at hCont
        have hAssChecked : checkAssertion prevTables entry stmt.proof (stmt.kind == .axiomDecl) = true := by
          simpa only [prevTables, precedingTables, hKind] using hCont.1
        obtain ⟨newThmDecl, hNewThm⟩ :=
          checkAssertion_decodes_theoremDecl sig defs thms prevTables entry stmt.proof
            (stmt.kind == .axiomDecl) hDecls hAssChecked
        have hTermsEq : (precedingTables source (pref ++ [stmt])).terms = prevTables.terms := by
          simp [precedingTables, prevTables, List.countP_append, hKind]
        have hThmsEq : (precedingTables source (pref ++ [stmt])).thms = prevTables.thms ++ [entry] := by
          simp only [precedingTables, prevTables, List.countP_append, List.countP_cons, List.countP_nil,
            hKind, beq_self_eq_true, Bool.true_or, Bool.or_true, ↓reduceIte, Nat.zero_add]
          exact take_succ_of_getElem? source.thms nK entry hRead
        have hPrevKLen : prevTables.thms.length = nK := by
          have hLt : nK < source.thms.length := (List.getElem?_eq_some_iff.mp hRead).1
          simp [prevTables, precedingTables, nK, Nat.min_eq_left (Nat.le_of_lt hLt)]
        let thms' : TheoremSignature := fun k => if k = nK then some newThmDecl else thms k
        refine ⟨sig, defs, thms', ?_, by rw [hTermsEq]; exact hDom⟩
        constructor
        · rw [hTermsEq]; exact hDecls.terms
        · rw [hTermsEq]; exact hDecls.definitions
        · intro k e hGet
          rw [hTermsEq]
          rw [hThmsEq] at hGet
          by_cases hOld : k < prevTables.thms.length
          · rw [List.getElem?_append_left hOld] at hGet
            obtain ⟨d, hTD, hK⟩ := hDecls.theorems k e hGet
            have hNe : k ≠ nK := by omega
            exact ⟨d, hTD, by simp [thms', hNe, hK]⟩
          · have hLt := (List.getElem?_eq_some_iff.mp hGet).1
            simp only [List.length_append, List.length_cons, List.length_nil] at hLt
            have hEq : k = prevTables.thms.length := by omega
            subst hEq
            simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero, Option.some.injEq] at hGet
            subst hGet
            exact ⟨newThmDecl, hNewThm, by simp [thms', hPrevKLen]⟩
        · rw [hTermsEq]; exact hDecls.arities

end ClosedEndToEnd

/-- **Closed End-to-End Whole-File Soundness of `MM0Kernel.module` (Strict Mode):**
From `kmVerify source (preceding ++ statement :: suffix) = true` alone — with **no**
`KernelDeclarations` or `Statements.theoremDecl` premise — constructs the kernel
`(signature, definitions, theorems)` matching the exact preceding declaration prefix (including
`Preterm.HasType` for every definition body), proves the theorem's proof stream contains no
`sorry`/`bad`/`err` commands, decodes the theorem statement, and yields a genuine `Kernel.Derives`
derivation in MM0. -/
theorem kmVerify_strict_theorem_derives
    (source : Tables) (preceding suffix : List KStatement)
    (statement : KStatement) (entry : ThmEntry)
    (kind : statement.kind = .theoremDecl)
    (read : source.thms[preceding.countP fun row =>
        row.kind == .axiomDecl || row.kind == .theoremDecl]? = some entry)
    (accepted : kmVerify source (preceding ++ statement :: suffix) = true) :
    ∃ (signature : TermSignature) (definitions : Definition.Signature)
      (theorems : TheoremSignature) (declaration : TheoremDecl)
      (mPreceding : List Statement) (proof : List ProofCmd),
      preceding = mPreceding.map KStatement.ofStatement ∧
      statement.proof = proof.map KPCmd.ofProofCmd ∧
      KernelDeclarations signature definitions theorems (precedingTables source mPreceding) ∧
      Statements.theoremDecl (precedingTables source mPreceding).terms entry = some declaration ∧
      Derives signature definitions theorems
        (Statements.context entry.args ++ (dummySorts proof).map Binder.bound)
        declaration.hypotheses declaration.conclusion := by
  obtain ⟨mStmts, hMap, hVer⟩ := kmVerifyFrom_strict_refines source 0 0 0 _ accepted
  have hSplit : ∃ mPrec mStmt mSuf,
      mStmts = mPrec ++ mStmt :: mSuf ∧
      preceding = mPrec.map KStatement.ofStatement ∧
      statement = KStatement.ofStatement mStmt ∧
      suffix = mSuf.map KStatement.ofStatement := by
    have hLen : preceding.length < mStmts.length := by
      have h1 := congrArg List.length hMap
      simp only [List.length_append, List.length_cons, List.length_map] at h1
      omega
    let mPrec := mStmts.take preceding.length
    let mTail := mStmts.drop preceding.length
    have hJoin : mStmts = mPrec ++ mTail := (List.take_append_drop preceding.length mStmts).symm
    cases hT : mTail with
    | nil =>
      exfalso
      have := congrArg List.length hT
      simp [mTail] at this
      omega
    | cons mStmt mSuf =>
      rw [hT] at hJoin
      have hMapJoin : preceding ++ statement :: suffix =
          mPrec.map KStatement.ofStatement ++
            KStatement.ofStatement mStmt :: mSuf.map KStatement.ofStatement := by
        rw [hMap, hJoin, List.map_append, List.map_cons]
      have hPrefLen : preceding.length = (mPrec.map KStatement.ofStatement).length := by
        simp [mPrec, Nat.min_eq_left (Nat.le_of_lt hLen)]
      have hEq1 : preceding = mPrec.map KStatement.ofStatement := by
        have := congrArg (List.take preceding.length) hMapJoin
        simpa [List.take_left, hPrefLen] using this
      have hEq2 : statement :: suffix = KStatement.ofStatement mStmt :: mSuf.map KStatement.ofStatement := by
        have := congrArg (List.drop preceding.length) hMapJoin
        simpa [List.drop_left, hPrefLen] using this
      simp only [List.cons.injEq] at hEq2
      exact ⟨mPrec, mStmt, mSuf, hJoin, hEq1, hEq2.1, hEq2.2⟩
  obtain ⟨mPrec, mStmt, mSuf, hMStmts, hPrecMap, hStmtEq, _⟩ := hSplit
  subst hMStmts
  have hCountEq : (preceding.countP fun row => row.kind == .axiomDecl || row.kind == .theoremDecl) =
      (mPrec.countP fun row => row.kind == .axiomDecl || row.kind == .theoremDecl) := by
    rw [hPrecMap, List.countP_map]
    rfl
  rw [hCountEq] at read
  have hMKind : mStmt.kind = .theoremDecl := by
    simpa [hStmtEq, KStatement.ofStatement] using kind
  obtain ⟨sig, defs, thms, hDecls, _⟩ := verify_prefix_kernelDeclarations source mPrec (mStmt :: mSuf) hVer
  have hCont := verifyFrom_after_prefix source 0 0 0 mPrec (mStmt :: mSuf) hVer
  simp only [Nat.zero_add, verifyFrom, hMKind, read, Bool.and_eq_true] at hCont
  obtain ⟨decl, hDecl⟩ :=
    checkAssertion_decodes_theoremDecl sig defs thms (precedingTables source mPrec) entry mStmt.proof false
      hDecls hCont.1
  have hDer := verified_theorem_derives source mPrec mSuf mStmt entry decl hMKind read hDecls hDecl hVer
  exact ⟨sig, defs, thms, decl, mPrec, mStmt.proof, hPrecMap, by simp [hStmtEq, KStatement.ofStatement],
    hDecls, hDecl, hDer⟩

/-! ## Section 4: Positive and Negative Examples -/

section Examples

def exSorts : List Mettapedia.Languages.MM0.Kernel.SortInfo :=
  [{ pure := false, strict := false, provable := true, free := false }]

def exBoundTy : ExprType := ⟨0, true, {0}⟩

def exTables : Tables :=
  ⟨exSorts, [], [⟨[exBoundTy], [.ref 0]⟩]⟩

def exEntry : ThmEntry := ⟨[exBoundTy], [.ref 0]⟩

/-- Positive: `kmCheckAssertion` in strict mode accepts a proof citing axiom 0 (`[ref 0, ref 0, thm 0]`). -/
theorem ex_strict_thm_accepted :
    kmCheckAssertion exTables exEntry [.ref 0, .ref 0, .thm 0] false = true := by
  decide

/-- Negative 1: `kmCheckAssertion` in strict mode refuses `[ref 0, sorryCmd]`. -/
theorem ex_strict_sorry_refused :
    kmCheckAssertion exTables exEntry [.ref 0, .sorryCmd] false = false := by
  decide

/-- Negative 2: `kmThmArgsDisjoint` catches a disjoint-variable violation (shared bound var `{0}`)
identically to `Formats.MMB.thmArgsDisjoint`. -/
theorem ex_dv_violation_refused :
    kmThmArgsDisjoint [⟨0, true, {0}⟩, ⟨0, true, {1}⟩] [⟨0, true, {0}⟩, ⟨0, true, {0}⟩] = false ∧
      thmArgsDisjoint [⟨0, true, {0}⟩, ⟨0, true, {1}⟩] [⟨0, true, {0}⟩, ⟨0, true, {0}⟩] = false := by
  decide

def exFileTables : Tables :=
  { sorts := [{ pure := false, strict := false, provable := true, free := false }]
    terms :=
      [ { sort := 0, args := [⟨0, true, {0}⟩, ⟨0, false, {0}⟩], ret := ⟨0, false, ∅⟩, value := none }
      , { sort := 0, args := [⟨0, false, ∅⟩], ret := ⟨0, false, ∅⟩,
          value := some [.term 0, .dummy 0, .ref 1] } ]
    thms :=
      [ { args := [⟨0, false, ∅⟩], unify := [.term 1, .ref 0] }
      , { args := [⟨0, false, ∅⟩], unify := [.term 1, .ref 0] } ] }

def exFilePreceding : List KStatement :=
  [ { kind := .sort, proof := [] }
  , { kind := .term, proof := [] }
  , { kind := .term, proof := [.dummy 0, .ref 1, .term 0] }
  , { kind := .axiomDecl, proof := [.ref 0, .term 1] } ]

def exFileTheorem : KStatement :=
  { kind := .theoremDecl, proof := [.ref 0, .ref 0, .term 1, .thm 0] }

/-- Positive whole-file example: invokes the closed `kmVerify_strict_theorem_derives` directly on
a 5-statement file (`sort`, primitive bound-variable `term`, `def` with a dummy variable, `axiom`,
`theorem`) from `kmVerify = true` alone — with no hand-constructed `KernelDeclarations`. -/
theorem ex_whole_file_strict_derives :
    ∃ (signature : TermSignature) (definitions : Definition.Signature)
      (theorems : TheoremSignature) (declaration : TheoremDecl)
      (mPreceding : List Statement) (proof : List ProofCmd),
      exFilePreceding = mPreceding.map KStatement.ofStatement ∧
      exFileTheorem.proof = proof.map KPCmd.ofProofCmd ∧
      KernelDeclarations signature definitions theorems (precedingTables exFileTables mPreceding) ∧
      Statements.theoremDecl (precedingTables exFileTables mPreceding).terms
        { args := [⟨0, false, ∅⟩], unify := [.term 1, .ref 0] } = some declaration ∧
      Derives signature definitions theorems
        (Statements.context [⟨0, false, ∅⟩] ++ (dummySorts proof).map Binder.bound)
        declaration.hypotheses declaration.conclusion :=
  kmVerify_strict_theorem_derives exFileTables exFilePreceding [] exFileTheorem
    { args := [⟨0, false, ∅⟩], unify := [.term 1, .ref 0] } rfl rfl (by decide)

end Examples

end Mettapedia.Languages.MM0.RuleModuleSoundness

end
