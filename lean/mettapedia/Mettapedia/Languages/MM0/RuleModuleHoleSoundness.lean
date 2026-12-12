module

public import Mettapedia.Languages.Megalodon.RuleModuleHoleSoundness
public import Mettapedia.Languages.MM0.Kernel.DerivedTheoremExtension
public import Mettapedia.Languages.MM0.Kernel.ProofExtension
public import Mettapedia.Languages.MM0.RuleModuleBindings

/-!
# Soundness of Typed Holes (`thy.admit-hole`, `thy.fill-hole`, `MMB_PROOF_SORRY`) in MM0

This file proves the soundness of hole-aware checking in `MM0Kernel.module`:

1. **MM0 `KernelSystem` instantiation (`mm0KernelSystem`)**:
   Instantiates the kernel-agnostic `Megalodon.RuleModuleHoleSoundness.KernelSystem`
   structure for MM0's kernel (`Mettapedia.Languages.MM0.Kernel.Derives`):
   - `weaken_addHole` via `ProofExtension.Derives.extendSignatures`
   - `cut_addHole` via `DerivedTheoremExtension.Derives.replaceTheorems`
   inheriting `discharge_all`, `discharge_acyclic_chain`, and `fill_head_upgrade` with
   zero rechecking of dependent theorems.
2. **Inline `MMB_PROOF_SORRY` (`0x20`) dummy-threaded cut (`mm0_sorry_subgoal_cut`)**:
   Models an inline `Sorry` goal under formal arguments `args`, extra bound dummy
   variables `dummies`, and hypotheses `hyps` as a typed hole declaration
   `⟨args ++ dummies, hyps, goal⟩`, proving cut elimination when discharged.
3. **Radix `IdSet` operations & `thy.fill-hole` anti-circularity**:
   Proves exact membership laws for `ns.single` and `ns.union` over canonical binary
   `MM0Nat` keys (`nsHas_single_iff`, `nsHas_union_iff`), and proves that `thy.fill-hole`'s
   `ns.has(resolved_hs, h) = false` guard strictly rejects direct and transitive cycles.
4. **Positive and negative examples**:
   Single-hole discharge, 2-step acyclic fill chain, dummy-threaded inline `Sorry` cut,
   and refusal of circular self-fills.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.RuleModuleHoleSoundness

open Mettapedia.Languages.Megalodon.RuleModuleHoleSoundness
open Mettapedia.Languages.Megalodon.RuleModuleHoleSoundness.RelativeDerivationSound
open Mettapedia.Languages.MM0.Kernel
open Mettapedia.Languages.MM0.RuleModuleBindings
  (MBool MM0Nat IdSet)

/-! ## Section 1: MM0 `KernelSystem` Instantiation and Relative Derivation Soundness -/

/-- Non-overwriting hole admission into an MM0 theorem signature: preserves every existing
theorem declaration and binds fresh hole id `h` to `decl`.  When `base h = none` (as
guaranteed by `tbl.put` / `MM0_HOLE_ID_BASE`), this coincides with `TheoremSignature.extend`. -/
def addHoleSig (base : TheoremSignature) (h : Nat) (decl : TheoremDecl) : TheoremSignature :=
  fun queried =>
    match base queried with
    | some existing => some existing
    | none => if queried = h then some decl else none

theorem addHoleSig_eq_extend_of_fresh {base : TheoremSignature} {h : Nat}
    (hFresh : base h = none) (decl : TheoremDecl) :
    addHoleSig base h decl = TheoremSignature.extend base h decl := by
  funext q
  unfold addHoleSig TheoremSignature.extend
  by_cases hq : q = h
  · subst hq; simp [hFresh]
  · cases hbase : base q <;> simp [hq]

/-- Weakening under hole admission: any derivation in `base` remains valid in `addHoleSig base h S`. -/
theorem mm0_weaken_addHole (signature : TermSignature) (definitions : Definition.Signature)
    (base : TheoremSignature) (h : Nat) (S P : TheoremDecl)
    (hP : Derives signature definitions base P.arguments P.hypotheses P.conclusion) :
    Derives signature definitions (addHoleSig base h S) P.arguments P.hypotheses P.conclusion := by
  refine hP.extendSignatures (fun _ _ hd => hd) (fun _ _ hd => hd) ?_
  intro idx decl hKnown
  simp [addHoleSig, hKnown]

/-- Cut elimination for MM0 holes: if `P` is derivable relative to hole `(h, S)` and `S` is
derivable in `base`, then `P` is derivable in `base` directly (no rechecking). -/
theorem mm0_cut_addHole (signature : TermSignature) (definitions : Definition.Signature)
    (base : TheoremSignature) (h : Nat) (S P : TheoremDecl)
    (hRel : Derives signature definitions (addHoleSig base h S) P.arguments P.hypotheses P.conclusion)
    (hFill : Derives signature definitions base S.arguments S.hypotheses S.conclusion) :
    Derives signature definitions base P.arguments P.hypotheses P.conclusion := by
  apply hRel.replaceTheorems
  intro idx decl hKnown
  unfold addHoleSig at hKnown
  cases hBase : base idx with
  | some existing =>
    rw [hBase] at hKnown
    have hEq : existing = decl := Option.some.inj hKnown
    subst hEq
    exact Or.inl rfl
  | none =>
    rw [hBase] at hKnown
    by_cases hq : idx = h
    · simp [hq] at hKnown
      subst hKnown
      exact Or.inr hFill
    · simp [hq] at hKnown

/-- Concrete `KernelSystem` instance for MM0's kernel over fixed `(signature, definitions)`. -/
def mm0KernelSystem (signature : TermSignature) (definitions : Definition.Signature) :
    KernelSystem where
  Theory := TheoremSignature
  Name := Nat
  Stmt := TheoremDecl
  Derives T decl := Derives signature definitions T decl.arguments decl.hypotheses decl.conclusion
  addHole := addHoleSig
  weaken_addHole := mm0_weaken_addHole signature definitions
  cut_addHole := mm0_cut_addHole signature definitions

/-- Simultaneous discharge of a list of MM0 holes into the base theory without rechecking. -/
theorem mm0_discharge_all (signature : TermSignature) (definitions : Definition.Signature)
    {base : TheoremSignature} {H : List (Nat × TheoremDecl)} {P : TheoremDecl}
    (hRel : (mm0KernelSystem signature definitions).Derives
      (addHoles (mm0KernelSystem signature definitions) base H) P)
    (hFill : ∀ p ∈ H, (mm0KernelSystem signature definitions).Derives base p.2) :
    Derives signature definitions base P.arguments P.hypotheses P.conclusion :=
  discharge_all (mm0KernelSystem signature definitions) hRel hFill

/-- Acyclic fill-chain discharge for MM0: upgrading a theorem checked once relative to holes `H`
all the way back to `base` with zero rechecking. -/
theorem mm0_discharge_acyclic_chain (signature : TermSignature) (definitions : Definition.Signature)
    {base : TheoremSignature} {H : List (Nat × TheoremDecl)} {P : TheoremDecl}
    (hRel : (mm0KernelSystem signature definitions).Derives
      (addHoles (mm0KernelSystem signature definitions) base H) P)
    (hChain : AcyclicFillChain (mm0KernelSystem signature definitions) base H) :
    Derives signature definitions base P.arguments P.hypotheses P.conclusion :=
  discharge_acyclic_chain (mm0KernelSystem signature definitions) hRel hChain

/-- Incremental single-hole fill upgrade for MM0. -/
theorem mm0_fill_head_upgrade (signature : TermSignature) (definitions : Definition.Signature)
    {base : TheoremSignature} {h : Nat} {s : TheoremDecl}
    {rest : List (Nat × TheoremDecl)} {P : TheoremDecl}
    (hRel : (mm0KernelSystem signature definitions).Derives
      (addHoles (mm0KernelSystem signature definitions) base ((h, s) :: rest)) P)
    (hFill : (mm0KernelSystem signature definitions).Derives
      (addHoles (mm0KernelSystem signature definitions) base rest) s) :
    (mm0KernelSystem signature definitions).Derives
      (addHoles (mm0KernelSystem signature definitions) base rest) P :=
  fill_head_upgrade (mm0KernelSystem signature definitions) hRel hFill

/-! ## Section 2: Inline `MMB_PROOF_SORRY` (`0x20`) Dummy-Threaded Cut -/

/-- The typed hole schema corresponding to an inline `MMB_PROOF_SORRY` (`0x20`) step inside
a theorem proof with formal context `args`, active dummy binders `dummies`, hypotheses `hyps`,
and goal expression `goal`. -/
def sorryGoalDecl (args dummies : Context) (hyps : List Preterm) (goal : Preterm) : TheoremDecl :=
  ⟨args ++ dummies, hyps, goal⟩

/-- Discharging an inline `MMB_PROOF_SORRY` subgoal eliminates the temporary hole hypothesis
from any proof running in the dummy-extended context `args ++ dummies`. -/
theorem mm0_sorry_subgoal_cut (signature : TermSignature) (definitions : Definition.Signature)
    {base : TheoremSignature} {h : Nat} {args dummies : Context}
    {sorryHyps thmHyps : List Preterm} {sorryGoal thmConcl : Preterm}
    (hProof : Derives signature definitions
      (addHoleSig base h (sorryGoalDecl args dummies sorryHyps sorryGoal))
      (args ++ dummies) thmHyps thmConcl)
    (hDischarge : Derives signature definitions base (args ++ dummies) sorryHyps sorryGoal) :
    Derives signature definitions base (args ++ dummies) thmHyps thmConcl :=
  mm0_cut_addHole signature definitions base h
    (sorryGoalDecl args dummies sorryHyps sorryGoal)
    ⟨args ++ dummies, thmHyps, thmConcl⟩
    hProof hDischarge

/-! ## Section 3: Radix `IdSet` Membership, Union, and Anti-Circularity Guard -/

/-- Exact functional transcription of `ns.has` in `MM0Kernel.module`. -/
def nsHas : IdSet → MM0Nat → Bool
  | .nil, _ => false
  | .node b _ _, .z => b.toBool
  | .node _ l _, .b0 n => nsHas l n
  | .node _ _ r, .b1 n => nsHas r n

/-- Exact functional transcription of `ns.single` in `MM0Kernel.module`. -/
def nsSingle : MM0Nat → IdSet
  | .z => .node .t .nil .nil
  | .b0 n => .node .f (nsSingle n) .nil
  | .b1 n => .node .f .nil (nsSingle n)

/-- Exact functional transcription of `ns.union` / `ns.union.go` in `MM0Kernel.module`. -/
def nsUnion : IdSet → IdSet → IdSet
  | .nil, b => b
  | a, .nil => a
  | .node b1 l1 r1, .node b2 l2 r2 =>
      .node (MBool.ofBool (b1.toBool || b2.toBool)) (nsUnion l1 l2) (nsUnion r1 r2)

theorem nsHas_single_raw (k n : MM0Nat) :
    nsHas (nsSingle k) n = decide (n = k) := by
  induction k generalizing n with
  | z =>
    cases n with
    | z => rfl
    | b0 m => simp [nsSingle, nsHas]
    | b1 m => simp [nsSingle, nsHas]
  | b0 k ih =>
    cases n with
    | z => simp [nsSingle, nsHas, MBool.toBool]
    | b0 m => simpa [nsSingle, nsHas] using ih m
    | b1 m => simp [nsSingle, nsHas]
  | b1 k ih =>
    cases n with
    | z => simp [nsSingle, nsHas, MBool.toBool]
    | b0 m => simp [nsSingle, nsHas]
    | b1 m => simpa [nsSingle, nsHas] using ih m

theorem nsHas_single_iff (k n : Nat) :
    nsHas (nsSingle (MM0Nat.ofNat k)) (MM0Nat.ofNat n) = decide (n = k) := by
  rw [nsHas_single_raw]
  by_cases h : n = k
  · subst h; simp
  · have hne : MM0Nat.ofNat n ≠ MM0Nat.ofNat k := fun hc => h (MM0Nat.ofNat_injective hc)
    simp [h, hne]

theorem nsHas_union_iff (a b : IdSet) (n : MM0Nat) :
    nsHas (nsUnion a b) n = (nsHas a n || nsHas b n) := by
  induction a generalizing b n with
  | nil => simp [nsUnion, nsHas]
  | node b1 l1 r1 ihl ihr =>
    cases b with
    | nil => simp [nsUnion, nsHas]
    | node b2 l2 r2 =>
      cases n with
      | z => simp [nsUnion, nsHas]
      | b0 m => simpa [nsUnion, nsHas] using ihl l2 m
      | b1 m => simpa [nsUnion, nsHas] using ihr r2 m

/-- Anti-circularity check matching `thy.fill-hole` in `MM0Kernel.module`:
filling hole `h` with resolved hole-dependency set `resolvedHs` is permitted iff
`nsHas resolvedHs (MM0Nat.ofNat h) = false`. -/
def fillHoleGuard (h : Nat) (resolvedHs : IdSet) : Bool :=
  !nsHas resolvedHs (MM0Nat.ofNat h)

theorem fillHoleGuard_refuses_self (h : Nat) :
    fillHoleGuard h (nsSingle (MM0Nat.ofNat h)) = false := by
  simp [fillHoleGuard, nsHas_single_iff]

theorem fillHoleGuard_refuses_transitive (h : Nat) (other : IdSet) :
    fillHoleGuard h (nsUnion (nsSingle (MM0Nat.ofNat h)) other) = false := by
  simp [fillHoleGuard, nsHas_union_iff, nsHas_single_iff]

theorem fillHoleGuard_ok_iff (h : Nat) (resolvedHs : IdSet) :
    fillHoleGuard h resolvedHs = true ↔ nsHas resolvedHs (MM0Nat.ofNat h) = false := by
  simp [fillHoleGuard]

/-! ## Section 4: Positive and Negative Examples -/

section Examples

def exDecl : TheoremDecl := ⟨[.bound 0], [.var 0], .var 0⟩
def exSig : TermSignature := fun _ => none
def exDefs : Definition.Signature := fun _ => none
def exBase : TheoremSignature := fun _ => none

private theorem ex_base_derives :
    Derives exSig exDefs exBase exDecl.arguments exDecl.hypotheses exDecl.conclusion :=
  Derives.hypothesis (by simp [exDecl])

/-- Positive 1: A theorem checked relative to a single open hole `h = 100` discharges
directly into `exBase` with zero rechecking once `h` is filled. -/
theorem ex_single_hole_discharge :
    Derives exSig exDefs exBase exDecl.arguments exDecl.hypotheses exDecl.conclusion := by
  have hRel : (mm0KernelSystem exSig exDefs).Derives
      (addHoles (mm0KernelSystem exSig exDefs) exBase [((100 : Nat), exDecl)]) exDecl :=
    mm0_weaken_addHole exSig exDefs exBase 100 exDecl exDecl ex_base_derives
  exact mm0_discharge_all exSig exDefs hRel (fun p hp => by
    rcases List.mem_singleton.mp hp with rfl
    exact ex_base_derives)

/-- Positive 2: A 2-step acyclic fill chain `(101 → 100 → exBase)` discharges cleanly. -/
theorem ex_two_step_acyclic_chain :
    Derives exSig exDefs exBase exDecl.arguments exDecl.hypotheses exDecl.conclusion := by
  have h100 : (mm0KernelSystem exSig exDefs).Derives
      (addHoles (mm0KernelSystem exSig exDefs) exBase []) exDecl := ex_base_derives
  have h101 : (mm0KernelSystem exSig exDefs).Derives
      (addHoles (mm0KernelSystem exSig exDefs) exBase [((100 : Nat), exDecl)]) exDecl :=
    mm0_weaken_addHole exSig exDefs exBase 100 exDecl exDecl ex_base_derives
  have hChain : AcyclicFillChain (mm0KernelSystem exSig exDefs) exBase
      [((101 : Nat), exDecl), ((100 : Nat), exDecl)] :=
    .cons h101 (.cons h100 .nil)
  have hRel : (mm0KernelSystem exSig exDefs).Derives
      (addHoles (mm0KernelSystem exSig exDefs) exBase
        [((101 : Nat), exDecl), ((100 : Nat), exDecl)]) exDecl :=
    mm0_weaken_addHole exSig exDefs _ 101 exDecl exDecl h101
  exact mm0_discharge_acyclic_chain exSig exDefs hRel hChain

/-- Positive 3: Inline `MMB_PROOF_SORRY` subgoal with a dummy binder discharges cleanly. -/
theorem ex_inline_sorry_dummy_cut :
    Derives exSig exDefs exBase ([.bound 0] ++ [.bound 0]) [.var 0] (.var 0) := by
  have hSub : Derives exSig exDefs exBase ([.bound 0] ++ [.bound 0]) [.var 0] (.var 0) :=
    Derives.hypothesis (by simp)
  have hRel : Derives exSig exDefs
      (addHoleSig exBase 200 (sorryGoalDecl [.bound 0] [.bound 0] [.var 0] (.var 0)))
      ([.bound 0] ++ [.bound 0]) [.var 0] (.var 0) :=
    Derives.hypothesis (by simp)
  exact mm0_sorry_subgoal_cut exSig exDefs hRel hSub

/-- Negative: Circular self-fill (`h = 7` depending on `{7, 42}`) is refused by `fillHoleGuard`. -/
theorem ex_circular_fill_refused :
    fillHoleGuard 7 (nsUnion (nsSingle (MM0Nat.ofNat 7)) (nsSingle (MM0Nat.ofNat 42))) = false :=
  fillHoleGuard_refuses_transitive 7 (nsSingle (MM0Nat.ofNat 42))

/-- Negative: `nsHas` accurately distinguishes distinct hole IDs (`7 ∉ {42}`). -/
theorem ex_disjoint_hole_allowed :
    fillHoleGuard 7 (nsSingle (MM0Nat.ofNat 42)) = true := by
  rw [fillHoleGuard_ok_iff, nsHas_single_iff]
  decide

end Examples

end Mettapedia.Languages.MM0.RuleModuleHoleSoundness
