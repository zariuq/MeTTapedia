module

public import Mettapedia.GSLT.Core.ProofRelevantGSLT
public import Mettapedia.Logic.TierZero.ScopedFlat
public import Mettapedia.Logic.TierZero.ScopedFrames
public import Mettapedia.Logic.DerivationGraph
public import Mettapedia.Languages.Micromath.InstructionSemantics

/-! # Transporting Micromath proof receipts and fresh definitions through Tier-0

Micromath extends its static equational calculus with chronological symbol
allocations (`opaque` and fresh `define f x y`) over reusable theorem slots.
Indexing the Tier-0 theory by a well-formed declaration history `DeclHistory`
gives each freshly defined symbol a unique definition while preserving uniform
semantic soundness and conservativity over future symbols.

Each proof receipt carries its rule request, ordered parent addresses, claimed
conclusion, and origin. The scoped DAG walk, specialized flat machine, and
cited frame machine all replay receipts identically, with exact operational
translations between them. `replayStream` compiles arbitrary `InstructionSemantics`
streams—including fresh definitions, opaque allocations, slot overwrites,
self-aliasing, unset-slot defaults, and forward-reference refusal boundaries—into
verified Tier-0 proof histories with lockstep bisimulation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MicromathTransport

open Mettapedia.Languages.Micromath
open Mettapedia.Languages.Micromath.ModelExtension
open Mettapedia.Languages.Micromath.InstructionSemantics
open Mettapedia.Logic Mettapedia.GSLT
open TierZero.Scoped

universe u

/-! ## Chronological declaration history and semantic conservativity -/

/-- One symbol-allocating declaration in Micromath's chronological frontier history. -/
inductive DeclOp where
  | opaque
  | define (f x y : Symbol)
  deriving DecidableEq, Repr

/-- Chronological list of symbol allocations starting from initial frontier `1`. -/
abbrev DeclHistory := List DeclOp

/-- Allocated symbol frontier after replaying `H` (initial projections `0, 1` give frontier `1`). -/
def DeclHistory.frontier (H : DeclHistory) : Nat := H.length + 1

/-- Check whether one declaration is authorized at the given frontier. -/
def DeclOp.okAt (frontier : Nat) : DeclOp → Bool
  | .opaque => true
  | .define f x y => decide (f ≤ frontier ∧ x ≤ frontier ∧ y ≤ frontier)

/-- Chronological well-formedness starting from a given frontier. -/
def DeclHistory.wfFrom : Nat → DeclHistory → Bool
  | _, [] => true
  | frontier, op :: rest => op.okAt frontier && wfFrom (frontier + 1) rest

/-- A declaration history is well-formed when every definition cites only previously issued symbols. -/
def DeclHistory.wf (H : DeclHistory) : Bool := wfFrom 1 H

theorem DeclHistory.wfFrom_append (n : Nat) (H₁ H₂ : DeclHistory) :
    DeclHistory.wfFrom n (H₁ ++ H₂) =
      (DeclHistory.wfFrom n H₁ && DeclHistory.wfFrom (H₁.length + n) H₂) := by
  induction H₁ generalizing n with
  | nil => simp [DeclHistory.wfFrom]
  | cons op rest ih =>
    simp only [List.cons_append, DeclHistory.wfFrom, List.length_cons, ih (n + 1), Bool.and_assoc]
    congr 2
    have h : rest.length + (n + 1) = rest.length + 1 + n := by omega
    rw [h]

theorem DeclHistory.wf_append (H₁ H₂ : DeclHistory) :
    DeclHistory.wf (H₁ ++ H₂) =
      (DeclHistory.wf H₁ && DeclHistory.wfFrom H₁.frontier H₂) :=
  DeclHistory.wfFrom_append 1 H₁ H₂

theorem DeclHistory.wf_append_singleton (H : DeclHistory) (op : DeclOp) :
    DeclHistory.wf (H ++ [op]) = (DeclHistory.wf H && op.okAt H.frontier) := by
  simp [DeclHistory.wf_append, DeclHistory.wfFrom]

theorem DeclHistory.wf_of_append {H₁ H₂ : DeclHistory} (ok : DeclHistory.wf (H₁ ++ H₂) = true) :
    DeclHistory.wf H₁ = true := by
  rw [DeclHistory.wf_append, Bool.and_eq_true] at ok
  exact ok.1

theorem DeclHistory.wf_take {H : DeclHistory} (ok : DeclHistory.wf H = true) (k : Nat) :
    DeclHistory.wf (H.take k) = true := by
  have split : H.take k ++ H.drop k = H := List.take_append_drop k H
  rw [← split] at ok
  exact DeclHistory.wf_of_append ok

/-- Look up the unique definitional claim introduced at index `k` of a well-formed history. -/
def DeclHistory.definedAt? (H : DeclHistory) (k : Nat) : Option Claim :=
  if H.wf then
    match H[k]? with
    | some (.define f x y) => some (ModelExtension.definition (k + 1) f x y)
    | _ => none
  else none

theorem DeclHistory.definedAt?_mono {H ext : DeclHistory} {k : Nat} {c : Claim}
    (ok : (H ++ ext).wf = true) (found : H.definedAt? k = some c) :
    (H ++ ext).definedAt? k = some c := by
  unfold DeclHistory.definedAt? at found ⊢
  cases hwf : H.wf with
  | false => simp [hwf] at found
  | true =>
    simp only [hwf, ↓reduceIte] at found
    cases atK : H[k]? with
    | none => simp [atK] at found
    | some op =>
      have lt : k < H.length := (List.getElem?_eq_some_iff.mp atK).1
      simp only [ok, ↓reduceIte, List.getElem?_append_left lt, atK]
      simpa [atK] using found

theorem DeclHistory.wfFrom_define_bounds {n : Nat} {H : DeclHistory}
    (ok : DeclHistory.wfFrom n H = true) {k : Nat} {f x y : Symbol}
    (found : H[k]? = some (.define f x y)) :
    f ≤ k + n ∧ x ≤ k + n ∧ y ≤ k + n := by
  induction H generalizing n k with
  | nil => simp at found
  | cons op rest ih =>
    simp only [DeclHistory.wfFrom, Bool.and_eq_true] at ok
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at found
      subst op
      simpa [DeclOp.okAt] using ok.1
    | succ k =>
      simp only [List.getElem?_cons_succ] at found
      have hkn : k + (n + 1) = k + 1 + n := by omega
      simpa [hkn] using ih ok.2 found

/-- Interpret a chronological declaration history over any initial assignment and opaque oracle. -/
def DeclHistory.extendFrom {D : Type u} (choices : Symbol → BinaryOperation D) :
    Nat → DeclHistory → Assignment D → Assignment D
  | _, [], base => base
  | frontier, .opaque :: rest, base =>
      extendFrom choices (frontier + 1) rest (ModelExtension.update frontier base (choices (frontier + 1)))
  | frontier, .define f x y :: rest, base =>
      extendFrom choices (frontier + 1) rest (ModelExtension.define frontier base f x y)

def DeclHistory.extend {D : Type u} (choices : Symbol → BinaryOperation D)
    (H : DeclHistory) (base : Assignment D) : Assignment D :=
  DeclHistory.extendFrom choices 1 H base

theorem DeclHistory.extendFrom_append {D : Type u} (choices : Symbol → BinaryOperation D)
    (n : Nat) (H₁ H₂ : DeclHistory) (base : Assignment D) :
    DeclHistory.extendFrom choices n (H₁ ++ H₂) base =
      DeclHistory.extendFrom choices (H₁.length + n) H₂ (DeclHistory.extendFrom choices n H₁ base) := by
  induction H₁ generalizing n base with
  | nil => simp [DeclHistory.extendFrom]
  | cons op rest ih =>
    cases op with
    | «opaque» =>
      simp only [List.cons_append, DeclHistory.extendFrom, List.length_cons, ih]
      have h : rest.length + (n + 1) = rest.length + 1 + n := by omega
      rw [h]
    | define f x y =>
      simp only [List.cons_append, DeclHistory.extendFrom, List.length_cons, ih]
      have h : rest.length + (n + 1) = rest.length + 1 + n := by omega
      rw [h]

theorem DeclHistory.extendFrom_agrees {D : Type u} (choices : Symbol → BinaryOperation D)
    (n : Nat) (H : DeclHistory) (base : Assignment D) :
    AgreesThrough n base (DeclHistory.extendFrom choices n H base) := by
  induction H generalizing n base with
  | nil => intro s _; rfl
  | cons op rest ih =>
    cases op with
    | «opaque» =>
      intro s hs
      have stepOld := update_old n base (choices (n + 1)) s hs
      have restOld := ih (n + 1) (update n base (choices (n + 1))) s (Nat.le_succ_of_le hs)
      exact restOld.trans stepOld
    | define f x y =>
      intro s hs
      have stepOld := update_old n base (superpose (base f) (base x) (base y)) s hs
      have restOld := ih (n + 1) (ModelExtension.define n base f x y) s (Nat.le_succ_of_le hs)
      exact restOld.trans stepOld

theorem DeclHistory.extend_agrees {D : Type u} (choices : Symbol → BinaryOperation D)
    (H : DeclHistory) (base : Assignment D) :
    AgreesThrough 1 base (DeclHistory.extend choices H base) :=
  DeclHistory.extendFrom_agrees choices 1 H base

theorem DeclHistory.extendFrom_preserves_forces {D : Type u} (choices : Symbol → BinaryOperation D)
    (n : Nat) (H : DeclHistory) (base : Assignment D) (c : Claim) (valid : Forces n base c) :
    Forces (H.length + n) (DeclHistory.extendFrom choices n H base) c := by
  induction H generalizing n base with
  | nil => simpa [DeclHistory.extendFrom] using valid
  | cons op rest ih =>
    have hlen : rest.length + (n + 1) = rest.length + 1 + n := by omega
    cases op with
    | «opaque» =>
      have nextValid : Forces (n + 1) (update n base (choices (n + 1))) c :=
        allocate_preserves n base (choices (n + 1)) {c} (by intro x hx; cases hx; exact valid) c rfl
      simpa [DeclHistory.extendFrom, List.length_cons, hlen] using ih (n + 1) _ nextValid
    | define f x y =>
      have nextValid : Forces (n + 1) (ModelExtension.define n base f x y) c :=
        allocate_preserves n base _ {c} (by intro x hx; cases hx; exact valid) c rfl
      simpa [DeclHistory.extendFrom, List.length_cons, hlen] using ih (n + 1) _ nextValid

theorem DeclHistory.extendFrom_forces_defined {D : Type u} (choices : Symbol → BinaryOperation D)
    {n : Nat} {H : DeclHistory} (ok : DeclHistory.wfFrom n H = true)
    (base : Assignment D) {k : Nat} {f x y : Symbol}
    (found : H[k]? = some (.define f x y)) :
    Forces (H.length + n) (DeclHistory.extendFrom choices n H base)
      (ModelExtension.definition (k + n) f x y) := by
  induction H generalizing n base k with
  | nil => simp at found
  | cons op rest ih =>
    simp only [DeclHistory.wfFrom, Bool.and_eq_true] at ok
    have hlen : rest.length + (n + 1) = rest.length + 1 + n := by omega
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at found
      subst op
      obtain ⟨hf, hx, hy⟩ := of_decide_eq_true ok.1
      have forcedHere := definition_forced n base f x y hf hx hy
      have lifted := DeclHistory.extendFrom_preserves_forces choices (n + 1) rest
        (ModelExtension.define n base f x y) (ModelExtension.definition n f x y) forcedHere
      simpa [DeclHistory.extendFrom, List.length_cons, hlen] using lifted
    | succ k =>
      simp only [List.getElem?_cons_succ] at found
      have hk : k + (n + 1) = k + 1 + n := by omega
      cases op with
      | «opaque» =>
        have lifted := ih ok.2 (update n base (choices (n + 1))) found
        simpa [DeclHistory.extendFrom, List.length_cons, hlen, hk] using lifted
      | define f' x' y' =>
        have lifted := ih ok.2 (ModelExtension.define n base f' x' y') found
        simpa [DeclHistory.extendFrom, List.length_cons, hlen, hk] using lifted

theorem DeclHistory.extend_forces_definedAt {D : Type u} (choices : Symbol → BinaryOperation D)
    {H : DeclHistory} (base : Assignment D) {k : Nat} {c : Claim}
    (found : H.definedAt? k = some c) :
    Forces H.frontier (DeclHistory.extend choices H base) c := by
  unfold DeclHistory.definedAt? at found
  cases hwf : H.wf with
  | false => simp [hwf] at found
  | true =>
    simp only [hwf, ↓reduceIte] at found
    cases atK : H[k]? with
    | none => simp [atK] at found
    | some op =>
      cases op with
      | «opaque» => simp [atK] at found
      | define f x y =>
        simp only [atK, Option.some.injEq] at found
        subst c
        exact DeclHistory.extendFrom_forces_defined choices hwf base atK

private theorem bounded_mono {n m : Nat} {c : Claim} (le : n ≤ m) (b : Bounded n c) :
    Bounded m c :=
  ⟨b.1.trans le, b.2.1.trans le, b.2.2.1.trans le, b.2.2.2.trans le⟩

private theorem opaque_conservative {D : Type u} (frontier : Nat) (base : Assignment D)
    (operation : BinaryOperation D) (claim : Claim) (bounded : Bounded frontier claim)
    (valid : Forces (frontier + 1) (update frontier base operation) claim) :
    Forces frontier base claim := by
  intro candidate agrees
  exact (holds_update_iff frontier candidate operation claim bounded).mp
    (valid _ (extend_agrees frontier base candidate operation agrees))

/-- Both opaque allocations and fresh definitions are semantically conservative over earlier vocabularies. -/
theorem DeclHistory.extendFrom_conservative {D : Type u} (choices : Symbol → BinaryOperation D)
    (n : Nat) (H : DeclHistory) (base : Assignment D) (c : Claim)
    (bounded : Bounded n c)
    (valid : Forces (H.length + n) (DeclHistory.extendFrom choices n H base) c) :
    Forces n base c := by
  induction H generalizing n base with
  | nil => simpa [DeclHistory.extendFrom] using valid
  | cons op rest ih =>
    have hlen : rest.length + (n + 1) = rest.length + 1 + n := by omega
    have bSucc : Bounded (n + 1) c := bounded_mono (Nat.le_succ n) bounded
    cases op with
    | «opaque» =>
      have mid : Forces (n + 1) (update n base (choices (n + 1))) c :=
        ih (n + 1) _ bSucc (by simpa [DeclHistory.extendFrom, List.length_cons, hlen] using valid)
      exact opaque_conservative n base (choices (n + 1)) c bounded mid
    | define f x y =>
      have mid : Forces (n + 1) (ModelExtension.define n base f x y) c :=
        ih (n + 1) _ bSucc (by simpa [DeclHistory.extendFrom, List.length_cons, hlen] using valid)
      exact definition_conservative n base f x y c bounded mid

theorem DeclHistory.extend_conservative_prefix {D : Type u} (choices : Symbol → BinaryOperation D)
    (H : DeclHistory) (k : Nat) (base : Assignment D) (c : Claim)
    (bounded : Bounded (DeclHistory.frontier (H.take k)) c)
    (valid : Forces H.frontier (DeclHistory.extend choices H base) c) :
    Forces (DeclHistory.frontier (H.take k)) (DeclHistory.extend choices (H.take k) base) c := by
  have split : H.take k ++ H.drop k = H := List.take_append_drop k H
  have hlen : (H.drop k).length + DeclHistory.frontier (H.take k) = H.frontier := by
    have := congrArg List.length split
    simp only [List.length_append] at this
    unfold DeclHistory.frontier
    omega
  have extEq : DeclHistory.extend choices H base =
      DeclHistory.extendFrom choices (DeclHistory.frontier (H.take k)) (H.drop k)
        (DeclHistory.extend choices (H.take k) base) := by
    unfold DeclHistory.extend
    conv_lhs => rw [← split]
    exact DeclHistory.extendFrom_append choices 1 (H.take k) (H.drop k) base
  rw [extEq, ← hlen] at valid
  exact DeclHistory.extendFrom_conservative choices (DeclHistory.frontier (H.take k)) (H.drop k) _ c bounded valid

/-! ## Micromath Tier-0 rule requests, receipts, and scoped theory -/

/-- Explicit witness for one Micromath inference or authored fresh definition step. -/
inductive RuleRequest where
  | assumption (claim : Claim)
  | proj1 (x y : Symbol)
  | proj2 (x y : Symbol)
  | refl (a : Symbol)
  | sub1 (main left right result : Claim)
  | sub2 (main left right result : Claim)
  | definition (index : Nat)
  deriving DecidableEq, Repr

def RuleRequest.premises : RuleRequest → List Claim
  | .assumption _ => []
  | .proj1 _ _ => []
  | .proj2 _ _ => []
  | .refl _ => []
  | .sub1 main left right result => [main, left, right, result]
  | .sub2 main left right result => [main, left, right, result]
  | .definition _ => []

def RuleRequest.output? (H : DeclHistory) (axioms : List Claim) : RuleRequest → Option Claim
  | .assumption c => if c ∈ axioms then some c else none
  | .proj1 x y => some (projectionFirst x y)
  | .proj2 x y => some (projectionSecond x y)
  | .refl a => some (reflexivity a)
  | .sub1 main left right result => substitute1? main left right result
  | .sub2 main left right result => substitute2? main left right result
  | .definition k => H.definedAt? k

def RuleRequest.outputSameB (H : DeclHistory) (axioms : List Claim)
    (req : RuleRequest) (c : Claim) : Bool :=
  decide (req.output? H axioms = some c)

def RuleRequest.isInstance (H : DeclHistory) (axioms : List Claim)
    (req : RuleRequest) (ps : List Claim) (c : Claim) : Bool :=
  decide (ps = req.premises) && req.outputSameB H axioms c

theorem RuleRequest.outputSameB_eq_true_iff (H : DeclHistory) (axioms : List Claim)
    (req : RuleRequest) (c : Claim) :
    req.outputSameB H axioms c = true ↔ req.output? H axioms = some c := by
  simp [RuleRequest.outputSameB]

theorem RuleRequest.isInstance_eq_true_iff (H : DeclHistory) (axioms : List Claim)
    (req : RuleRequest) (ps : List Claim) (c : Claim) :
    req.isInstance H axioms ps c = true ↔
      ps = req.premises ∧ req.output? H axioms = some c := by
  simp [RuleRequest.isInstance, RuleRequest.outputSameB]

def Rule (H : DeclHistory) (axioms : List Claim) (ps : List Claim) (c : Claim) : Prop :=
  ∃ req : RuleRequest, req.isInstance H axioms ps c = true

def ruleWitness (H : DeclHistory) (axioms : List Claim) : RuleWitness (Rule H axioms) where
  W := RuleRequest
  isInstance := RuleRequest.isInstance H axioms
  sound := fun req _ _ ok => ⟨req, ok⟩
  complete := fun _ _ ⟨req, ok⟩ => ⟨req, ok⟩

abbrev Origin := String × Nat
abbrev Receipt := DerivationGraph.Node Claim RuleRequest Origin
abbrev Certificate := List Receipt × Nat

def checkCertificate (H : DeclHistory) (axioms : List Claim) (claim : Claim)
    (cert : Certificate) : Bool :=
  match DerivationGraph.replay (ruleWitness H axioms) cert.1 with
  | none => false
  | some cache => decide (cache[cert.2]? = some claim)

theorem checkCertificate_eq_true_iff (H : DeclHistory) (axioms : List Claim)
    (claim : Claim) (cert : Certificate) :
    checkCertificate H axioms claim cert = true ↔
      ∃ cache, DerivationGraph.replay (ruleWitness H axioms) cert.1 = some cache ∧
        cache[cert.2]? = some claim := by
  unfold checkCertificate
  cases h : DerivationGraph.replay (ruleWitness H axioms) cert.1 <;> simp

theorem RuleRequest.outputSameB_mono {H ext : DeclHistory} {axioms : List Claim}
    {req : RuleRequest} {c : Claim}
    (ok : (H ++ ext).wf = true) (same : req.outputSameB H axioms c = true) :
    req.outputSameB (H ++ ext) axioms c = true := by
  rw [RuleRequest.outputSameB_eq_true_iff] at same ⊢
  cases req with
  | definition k => exact DeclHistory.definedAt?_mono ok same
  | _ => exact same

theorem RuleRequest.isInstance_mono {H ext : DeclHistory} {axioms : List Claim}
    {req : RuleRequest} {ps : List Claim} {c : Claim}
    (ok : (H ++ ext).wf = true) (inst : req.isInstance H axioms ps c = true) :
    req.isInstance (H ++ ext) axioms ps c = true := by
  simp only [RuleRequest.isInstance, Bool.and_eq_true] at inst ⊢
  exact ⟨inst.1, RuleRequest.outputSameB_mono ok inst.2⟩

theorem replayFrom_mono {H ext : DeclHistory} {axioms : List Claim}
    {cache out : Array Claim} {rs : List Receipt}
    (ok : (H ++ ext).wf = true)
    (replayed : DerivationGraph.replayFrom (ruleWitness H axioms) cache rs = some out) :
    DerivationGraph.replayFrom (ruleWitness (H ++ ext) axioms) cache rs = some out := by
  induction rs generalizing cache with
  | nil => exact replayed
  | cons r rs ih =>
    cases first : r.replay (ruleWitness H axioms) cache with
    | none => simp [DerivationGraph.replayFrom, first] at replayed
    | some mid =>
      have rest : DerivationGraph.replayFrom (ruleWitness H axioms) mid rs = some out := by
        simpa [DerivationGraph.replayFrom, first] using replayed
      obtain ⟨ps, found, inst, rfl⟩ :=
        (DerivationGraph.Node.replay_eq_some_iff (ruleWitness H axioms) cache mid r).mp first
      have first' : r.replay (ruleWitness (H ++ ext) axioms) cache = some (cache.push r.conclusion) :=
        (DerivationGraph.Node.replay_eq_some_iff (ruleWitness (H ++ ext) axioms) _ _ r).mpr
          ⟨ps, found, RuleRequest.isInstance_mono ok inst, rfl⟩
      simpa [DerivationGraph.replayFrom, first'] using ih rest

/-! ## Semantic soundness and conservativity of the history-indexed rule system -/

theorem rule_forces {D : Type u} (choices : Symbol → BinaryOperation D)
    {H : DeclHistory} {base : Assignment D} (proj : Projects base)
    {ps : List Claim} {c : Claim} (step : Rule H [] ps c)
    (kids : ∀ p ∈ ps, Forces H.frontier (DeclHistory.extend choices H base) p) :
    Forces H.frontier (DeclHistory.extend choices H base) c := by
  obtain ⟨req, ok⟩ := step
  obtain ⟨rfl, out⟩ := (RuleRequest.isInstance_eq_true_iff H [] req ps c).mp ok
  have finalProj : Projects (DeclHistory.extend choices H base) :=
    projects_of_agrees 1 base (DeclHistory.extend choices H base) proj (by decide)
      (DeclHistory.extend_agrees choices H base)
  have oneLe : 1 ≤ H.frontier := by unfold DeclHistory.frontier; omega
  cases req with
  | assumption a => simp [RuleRequest.output?] at out
  | proj1 x y =>
    cases Option.some.inj out
    intro cand agrees
    exact projectionFirst_holds cand (projects_of_agrees H.frontier _ cand finalProj oneLe agrees) x y
  | proj2 x y =>
    cases Option.some.inj out
    intro cand agrees
    exact projectionSecond_holds cand (projects_of_agrees H.frontier _ cand finalProj oneLe agrees) x y
  | refl a =>
    cases Option.some.inj out
    intro cand agrees
    exact reflexivity_holds cand (projects_of_agrees H.frontier _ cand finalProj oneLe agrees) a
  | sub1 main left right result =>
    intro cand agrees
    exact substitute1_holds cand main left right result c
      (kids main (by simp [RuleRequest.premises]) cand agrees)
      (kids left (by simp [RuleRequest.premises]) cand agrees)
      (kids right (by simp [RuleRequest.premises]) cand agrees)
      (kids result (by simp [RuleRequest.premises]) cand agrees)
      out
  | sub2 main left right result =>
    intro cand agrees
    exact substitute2_holds cand main left right result c
      (kids main (by simp [RuleRequest.premises]) cand agrees)
      (kids left (by simp [RuleRequest.premises]) cand agrees)
      (kids right (by simp [RuleRequest.premises]) cand agrees)
      (kids result (by simp [RuleRequest.premises]) cand agrees)
      out
  | definition k =>
    exact DeclHistory.extend_forces_definedAt choices base out

theorem derives_forces {D : Type u} (choices : Symbol → BinaryOperation D)
    {H : DeclHistory} {base : Assignment D} (proj : Projects base)
    {c : Claim} (proof : Mettapedia.Logic.Derives (Rule H []) c) :
    Forces H.frontier (DeclHistory.extend choices H base) c :=
  Mettapedia.Logic.Derives.least (Forces H.frontier (DeclHistory.extend choices H base))
    (fun _ _ step kids => rule_forces choices proj step kids) proof

theorem checkCertificate_forces {D : Type u} (choices : Symbol → BinaryOperation D)
    {H : DeclHistory} {base : Assignment D} (proj : Projects base)
    {claim : Claim} {cert : Certificate}
    (checked : checkCertificate H [] claim cert = true) :
    Forces H.frontier (DeclHistory.extend choices H base) claim := by
  obtain ⟨cache, replayed, found⟩ := (checkCertificate_eq_true_iff H [] claim cert).mp checked
  exact derives_forces choices proj (DerivationGraph.root_sound (ruleWitness H []) replayed found)

theorem checkCertificate_conservative {D : Type u} (choices : Symbol → BinaryOperation D)
    {H : DeclHistory} {base : Assignment D} (proj : Projects base)
    (k : Nat) {claim : Claim} {cert : Certificate}
    (bounded : Bounded (DeclHistory.frontier (H.take k)) claim)
    (checked : checkCertificate H [] claim cert = true) :
    Forces (DeclHistory.frontier (H.take k)) (DeclHistory.extend choices (H.take k) base) claim :=
  DeclHistory.extend_conservative_prefix choices H k base claim bounded
    (checkCertificate_forces choices proj checked)

/-! ## Scoped DAG, specialized flat machine, and cited frame machine -/

section TierZeroBackends

variable (H : DeclHistory) (axioms : List Claim)

abbrev theory : Scoped.Theory where
  Decl := Empty
  J := Claim
  Rule := RuleRequest × Claim
  lookupLocal _ _ := none
  instanceAt _ witness :=
    if witness.1.outputSameB H axioms witness.2 then
      some (witness.1.premises.map (fun c => ([], c)), witness.2)
    else none

def closed (c : Claim) : Scoped.Sequent (theory H axioms) := ([], c)

def row (r : Receipt) : Node (Scoped.presentation (theory H axioms)) :=
  (.applyRule (r.witness, r.conclusion), [], r.parents.map Kid.node)

def graph (rs : List Receipt) : Graph (theory H axioms) := rs.map (row H axioms)

private theorem edges (cache : Array Claim) (indices : List Nat) (ps : List Claim) :
    discharge (P := presentation (theory H axioms))
        (lookup [] (cache.toList.map (closed H axioms))) (ps.map (closed H axioms)) (indices.map Kid.node) = true ↔
      DerivationGraph.lookupPremises cache indices = some ps := by
  induction indices generalizing ps with
  | nil => cases ps <;> simp [discharge, DerivationGraph.lookupPremises, presentation]
  | cons i is ih =>
    cases ps with
    | nil =>
      cases h : cache[i]? <;> cases t : DerivationGraph.lookupPremises cache is <;>
        simp [discharge, DerivationGraph.lookupPremises, h, t]
    | cons p ps =>
      simp only [List.map_cons, discharge,
        Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, ih]
      cases h : cache[i]? <;> cases t : DerivationGraph.lookupPremises cache is <;>
        simp [lookup, closed, DerivationGraph.lookupPremises, Option.bind, h, t]

private theorem run_one {P : Presentation} [DecidableEq P.J] (done : List P.J)
    (r : P.R) (a : P.A) (kids : List Kid) (ps : List P.J) (c : P.J) (ok : Bool)
    (shape : P.inst r a = if ok then some (ps, c) else none) :
    run (P := P) [] done [(r, a, kids)] =
      (if ok && discharge (P := P) (lookup [] done) ps kids then some (done ++ [c]) else none) := by
  cases ok <;> simp_all [run]

/-- One receipt passes the scoped walk iff it passes independent graph replay. -/
theorem one_receipt (cache : Array Claim) (r : Receipt) :
    run (P := presentation (theory H axioms)) [] (cache.toList.map (closed H axioms)) [row H axioms r] =
      (r.replay (ruleWitness H axioms) cache).map (fun c => c.toList.map (closed H axioms)) := by
  let ps := r.witness.premises
  let ok := r.witness.outputSameB H axioms r.conclusion
  have shape : (presentation (theory H axioms)).inst (.applyRule (r.witness, r.conclusion)) [] =
      (if ok then some (ps.map (closed H axioms), closed H axioms r.conclusion) else none) := by
    cases h : r.witness.outputSameB H axioms r.conclusion <;>
      simp [theory, presentation, ok, ps, closed, under, h, List.map_map, Function.comp_def]
  have walk : run (P := presentation (theory H axioms)) [] (cache.toList.map (closed H axioms)) [row H axioms r] =
      (if ok && discharge (P := presentation (theory H axioms)) (lookup [] (cache.toList.map (closed H axioms)))
          (ps.map (closed H axioms)) (r.parents.map Kid.node)
        then some ((cache.toList.map (closed H axioms)) ++ [closed H axioms r.conclusion]) else none) := by
    exact run_one (P := presentation (theory H axioms)) _ _ _ _ _ _ ok shape
  rw [walk]
  cases found : DerivationGraph.lookupPremises cache r.parents with
  | none =>
    have no := Bool.eq_false_iff.mpr (fun h => by simpa [found] using (edges H axioms cache r.parents ps).mp h)
    simp [no, DerivationGraph.Node.replay, found, Option.bind]
  | some children =>
    have matchParents : discharge (P := presentation (theory H axioms)) (lookup [] (cache.toList.map (closed H axioms)))
        (ps.map (closed H axioms)) (r.parents.map Kid.node) = decide (children = ps) := by
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq, edges H axioms cache r.parents ps, found, Option.some.injEq]
    rw [matchParents]
    have license : (ruleWitness H axioms).isInstance r.witness children r.conclusion =
        (ok && decide (children = ps)) := by
      apply Bool.eq_iff_iff.mpr
      change r.witness.isInstance H axioms children r.conclusion = true ↔ _
      rw [RuleRequest.isInstance_eq_true_iff, Bool.and_eq_true, decide_eq_true_eq,
        RuleRequest.outputSameB_eq_true_iff]
      exact ⟨fun ⟨a, b⟩ => ⟨b, a⟩, fun ⟨a, b⟩ => ⟨b, a⟩⟩
    simp only [DerivationGraph.Node.replay, found, Option.bind_some, bind, license]
    cases ok && decide (children = ps) <;> simp

theorem replay_graph (cache : Array Claim) (rs : List Receipt) :
    run (P := presentation (theory H axioms)) [] (cache.toList.map (closed H axioms)) (graph H axioms rs) =
      (DerivationGraph.replayFrom (ruleWitness H axioms) cache rs).map (fun c => c.toList.map (closed H axioms)) := by
  induction rs generalizing cache with
  | nil => rfl
  | cons r rs ih =>
    change run (P := presentation (theory H axioms)) [] _ ([row H axioms r] ++ graph H axioms rs) = _
    rw [run_append (P := presentation (theory H axioms)), one_receipt H axioms cache r]
    cases h : r.replay (ruleWitness H axioms) cache <;> simp [DerivationGraph.replayFrom, h, ih]

theorem check_graph (cert : Certificate) (claim : Claim) :
    checkGraph [] (graph H axioms cert.1) (.node cert.2) (closed H axioms claim) =
      checkCertificate H axioms claim cert := by
  apply Bool.eq_iff_iff.mpr
  rw [checkCertificate_eq_true_iff]
  unfold checkGraph check
  have replay := replay_graph H axioms #[] cert.1
  simp only [List.map_nil] at replay
  rw [replay]
  change _ ↔ ∃ c, DerivationGraph.replayFrom (ruleWitness H axioms) #[] cert.1 = some c ∧ _
  cases h : DerivationGraph.replayFrom (ruleWitness H axioms) #[] cert.1 <;> simp [lookup, closed]

/-- Cited frame commands discharging each ordered parent occurrence against the current cache. -/
def citations : List Nat → List (Frames.Command (RuleRequest × Claim))
  | [] => [.ret, .ret]
  | i :: is => .enter (.citation i) :: .ret :: citations is

private theorem cited_frames (cache : Array Claim) (indices : List Nat) (ps : List Claim) :
    Frames.exec (T := theory H axioms) (cache.toList.map (closed H axioms)) [ps.map (closed H axioms), []]
        (citations indices) = some [] ↔ DerivationGraph.lookupPremises cache indices = some ps := by
  induction indices generalizing ps with
  | nil => cases ps <;> simp [citations, Frames.exec, Frames.step, DerivationGraph.lookupPremises]
  | cons i is ih =>
    cases ps with
    | nil =>
      cases h : cache[i]? <;> cases t : DerivationGraph.lookupPremises cache is <;>
        simp [Frames.exec, Frames.step, citations, DerivationGraph.lookupPremises, h, t, Option.bind]
    | cons p ps =>
      by_cases good : cache[i]? = some p
      · have rest := ih ps
        cases t : DerivationGraph.lookupPremises cache is <;>
          simpa [Frames.exec, Frames.step, citations, Frames.premises, good, closed,
            DerivationGraph.lookupPremises, Option.bind, t] using rest
      · have different : (cache.toList.map (closed H axioms))[i]? ≠ some (closed H axioms p) := by
          cases h : cache[i]? <;> simp_all [closed]
        cases h : cache[i]? <;> cases t : DerivationGraph.lookupPremises cache is <;>
          simp_all [citations, Frames.exec, Frames.step, Frames.premises,
            DerivationGraph.lookupPremises, Option.bind, closed]

def frameCall (r : Receipt) : List (Frames.Command (RuleRequest × Claim)) :=
  .enter (.inference (.applyRule (r.witness, r.conclusion))) :: citations r.parents

theorem frame_call_iff (cache : Array Claim) (r : Receipt) :
    Frames.exec (T := theory H axioms) (cache.toList.map (closed H axioms)) [[closed H axioms r.conclusion]]
        (frameCall r) = some [] ↔
      r.replay (ruleWitness H axioms) cache = some (cache.push r.conclusion) := by
  have hp : Frames.premises (T := theory H axioms) (cache.toList.map (closed H axioms))
        (closed H axioms r.conclusion) (.inference (.applyRule (r.witness, r.conclusion))) =
      (if r.witness.outputSameB H axioms r.conclusion
        then some (r.witness.premises.map (closed H axioms)) else none) := by
    cases yes : r.witness.outputSameB H axioms r.conclusion <;>
      simp [Frames.premises, theory, presentation, under, closed, yes, List.map_map, Function.comp_def]
  change ((Frames.premises (T := theory H axioms) _ (closed H axioms r.conclusion)
    (.inference (.applyRule (r.witness, r.conclusion)))).map (fun qs => [qs, []])).bind
      (fun st => Frames.exec (T := theory H axioms) _ st (citations r.parents)) = some [] ↔ _
  rw [hp]
  cases yes : r.witness.outputSameB H axioms r.conclusion with
  | false =>
    cases found : DerivationGraph.lookupPremises cache r.parents <;>
      simp [DerivationGraph.Node.replay, ruleWitness, RuleRequest.isInstance, yes, found, Option.bind]
  | true =>
    simp only [ite_true, Option.map_some, Option.bind_some]
    rw [cited_frames H axioms cache r.parents r.witness.premises]
    cases found : DerivationGraph.lookupPremises cache r.parents with
    | none => simp [DerivationGraph.Node.replay, found, Option.bind]
    | some children =>
      rw [DerivationGraph.Node.replay_eq_some_iff (ruleWitness H axioms) cache (cache.push r.conclusion) r]
      simp only [found, Option.some.injEq, and_true]
      have legal := (RuleRequest.outputSameB_eq_true_iff H axioms r.witness r.conclusion).mp yes
      constructor
      · intro same
        exact ⟨children, rfl, (RuleRequest.isInstance_eq_true_iff ..).mpr ⟨same, legal⟩⟩
      · rintro ⟨_, rfl, authorized⟩
        exact ((RuleRequest.isInstance_eq_true_iff ..).mp authorized).1

/-- The three Tier-0 presentations: scoped DAG, specialized flat machine, and cited frames. -/
inductive Backend where
  | dag
  | flat
  | frames
  deriving DecidableEq, Repr

/-- Replay one Micromath receipt via a scoped node, an installed flat row, or a cited frame call. -/
def execute (b : Backend) (cache : List Claim) (r : Receipt) :
    Option (List (Scoped.Sequent (theory H axioms))) :=
  let T := theory H axioms
  let g := [row H axioms r]
  match b with
  | .dag => run (P := presentation T) [] (cache.map (closed H axioms)) g
  | .frames =>
    if Frames.exec (T := T) (cache.map (closed H axioms)) [[closed H axioms r.conclusion]] (frameCall r) = some []
    then some ((cache ++ [r.conclusion]).map (closed H axioms)) else none
  | .flat =>
    let rows := Flat.install T (Flat.keysOf T g)
    run (P := Flat.machine rows) [] (cache.map (closed H axioms)) (Flat.code rows (Flat.emit T 0 g))

theorem execute_receipt (b : Backend) (cache : Array Claim) (r : Receipt) :
    execute H axioms b cache.toList r =
      (r.replay (ruleWitness H axioms) cache).map (fun c => c.toList.map (closed H axioms)) := by
  cases b with
  | dag => exact one_receipt H axioms cache r
  | flat =>
    apply Eq.trans _ (one_receipt H axioms cache r)
    apply Flat.linked_run
    exact .cons (i := 0) rfl .nil
  | frames =>
    change (if _ then _ else none) = _
    split
    · rename_i ok
      rw [(frame_call_iff H axioms cache r).mp ok]; simp
    · rename_i bad
      cases h : r.replay (ruleWitness H axioms) cache with
      | none => rfl
      | some next =>
        obtain rfl := DerivationGraph.Node.replay_eq_push _ h
        exact False.elim (bad ((frame_call_iff H axioms cache r).mpr h))

private theorem lookup_compact (facts : List Claim) :
    DerivationGraph.lookupPremises facts.toArray (List.range facts.length) = some facts := by
  induction facts with
  | nil => rfl
  | cons x xs ih =>
    have moved := DerivationGraph.lookupPremises_relocate (source := xs.toArray)
      (target := (x :: xs).toArray) (address := Nat.succ) (by intro i; simp) (List.range xs.length)
    rw [List.length_cons, List.range_succ_eq_map, DerivationGraph.lookupPremises, moved, ih]
    simp

/-- Dispatch one receipt to the chosen backend using only its cited premises, preserving order and multiplicity. -/
def executeAtParents (b : Backend) (cache : Array Claim) (r : Receipt) : Option (Array Claim) := do
  let facts ← DerivationGraph.lookupPremises cache r.parents
  let _ ← execute H axioms b facts { r with parents := List.range facts.length }
  return cache.push r.conclusion

theorem executeAtParents_eq (b : Backend) (cache : Array Claim) (r : Receipt) :
    executeAtParents H axioms b cache r = r.replay (ruleWitness H axioms) cache := by
  unfold executeAtParents DerivationGraph.Node.replay
  cases found : DerivationGraph.lookupPremises cache r.parents with
  | none => rfl
  | some facts =>
    let localRow := { r with parents := List.range facts.length }
    have localCheck := execute_receipt H axioms b facts.toArray localRow
    simp only [Option.bind_some, bind, localRow] at *
    rw [localCheck]
    simp only [DerivationGraph.Node.replay, lookup_compact, bind, Option.bind_some]
    split <;> rfl

theorem check_flat (cert : Certificate) (claim : Claim) :
    let T := theory H axioms
    let g := graph H axioms cert.1
    let rows := Flat.install T (Flat.keysOf T g)
    check (P := Flat.machine rows) [] (Flat.code rows (Flat.emit T 0 g)) (.node cert.2) (closed H axioms claim) =
      checkCertificate H axioms claim cert :=
  (Flat.compiled_check (T := theory H axioms) (graph H axioms cert.1) [] (.node cert.2) (closed H axioms claim)).trans
    (check_graph H axioms cert claim)

/-! ## Exact proof-relevant GSLT translations across all three Tier-0 backends -/

structure SourceState where
  cache : Array Claim
  receipts : Array Receipt

structure TargetState where
  cache : List Claim
  journal : List Receipt

def states : SourceState ≃ TargetState where
  toFun s := ⟨s.cache.toList, s.receipts.toList⟩
  invFun s := ⟨s.cache.toArray, s.journal.toArray⟩
  left_inv := by rintro ⟨cache, log⟩; simp
  right_inv := by rintro ⟨cache, log⟩; simp

def SourceEvent (s t : SourceState) (r : Receipt) : Prop :=
  r.replay (ruleWitness H axioms) s.cache = some t.cache ∧ t.receipts = s.receipts.push r

def TargetEvent (b : Backend) (s t : TargetState) (r : Receipt) : Prop :=
  execute H axioms b s.cache r = some (t.cache.map (closed H axioms)) ∧ t.journal = s.journal ++ [r]

private theorem cache_injective : Function.Injective (fun c : Array Claim => c.toList.map (closed H axioms)) := by
  intro a b eq
  have same := congrArg (List.map Prod.snd) eq
  simpa [closed, List.map_map, Function.comp_def] using same

theorem event_iff (b : Backend) (s t : SourceState) (r : Receipt) :
    SourceEvent H axioms s t r ↔ TargetEvent H axioms b (states s) (states t) r := by
  unfold SourceEvent TargetEvent
  change _ ↔ execute H axioms b s.cache.toList r = some (t.cache.toList.map _) ∧
    t.receipts.toList = s.receipts.toList ++ [r]
  rw [execute_receipt]
  cases h : r.replay (ruleWitness H axioms) s.cache with
  | none => simp
  | some c =>
    simp only [Option.map_some, Option.some.injEq, (cache_injective H axioms).eq_iff]
    rw [← Array.toList_push, Array.toList_inj]

open Mettapedia.GSLT.ProofRelevant
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)

def sourceSystem : ProofRelevantGSLT where
  theory := equalityGSLT SourceState (fun s t => ∃ r, SourceEvent H axioms s t r)
  steps := {
    Evidence := fun s t => { r : Receipt // SourceEvent H axioms s t r }
    erases_iff := fun _ _ => nonempty_subtype }

def targetSystem (b : Backend) : ProofRelevantGSLT where
  theory := equalityGSLT TargetState (fun s t => ∃ r, TargetEvent H axioms b s t r)
  steps := {
    Evidence := fun s t => { r : Receipt // TargetEvent H axioms b s t r }
    erases_iff := fun _ _ => nonempty_subtype }

def receiptEquiv (b : Backend) (s t : SourceState) :
    (sourceSystem H axioms).steps.Evidence s t ≃
      (targetSystem H axioms b).steps.Evidence (states s) (states t) :=
  Equiv.subtypeEquivRight (event_iff H axioms b s t)

def exactArrow {X Y : ProofRelevantGSLT} (e : X.theory.Term ≃ Y.theory.Term)
    (congruent : ∀ {s t}, X.theory.Equiv s t → Y.theory.Equiv (e s) (e t))
    (events : ∀ s t, X.steps.Evidence s t ≃ Y.steps.Evidence (e s) (e t)) : ExactTranslation X Y where
  mapTerm := e
  mapEquiv := congruent
  mapEvidence := fun {s t} => events s t
  liftEvidence := by
    intro s u ev
    have mapped : Y.steps.Evidence (e s) (e (e.symm u)) := by rwa [e.apply_symm_apply]
    exact ⟨e.symm u, (events s _).symm mapped, ⟨⟨e.apply_symm_apply u⟩⟩⟩
  evidenceEquiv := events
  evidenceEquiv_agrees := by intros; rfl

/-- Exact transport from Micromath graph execution to any of the three Tier-0 backends. -/
def forward (b : Backend) : ExactTranslation (sourceSystem H axioms) (targetSystem H axioms b) :=
  exactArrow states (fun h => congrArg states h) (receiptEquiv H axioms b)

def backward (b : Backend) : ExactTranslation (targetSystem H axioms b) (sourceSystem H axioms) :=
  exactArrow states.symm (fun h => congrArg states.symm h) (fun s t => by
    apply Equiv.subtypeEquivRight
    intro r
    have same := event_iff H axioms b (states.symm s) (states.symm t) r
    rw [states.apply_symm_apply s, states.apply_symm_apply t] at same
    exact same.symm)

theorem round_trip (b : Backend) (s : SourceState) :
    (backward H axioms b).mapTerm ((forward H axioms b).mapTerm s) = s := states.symm_apply_apply s

theorem target_round_trip (b : Backend) (s : TargetState) :
    (forward H axioms b).mapTerm ((backward H axioms b).mapTerm s) = s := states.apply_symm_apply s

/-- Exact commuting transport between any two Tier-0 presentations (`dag`, `flat`, `frames`). -/
def between (a b : Backend) : ExactTranslation (targetSystem H axioms a) (targetSystem H axioms b) :=
  (backward H axioms a).comp (forward H axioms b)

end TierZeroBackends

/-! ## Stateful slot-table compilation and lockstep bisimulation with `InstructionSemantics` -/

/-- Tier-0 proof state tracking chronological declarations, persistent proof receipts,
and the current mutable slot table (defaulting every unset slot to receipt `0 = proj1 0 0`). -/
structure SlotState where
  history : DeclHistory
  cache : Array Claim
  journal : Array Receipt
  slotAddr : Nat → Nat

def SlotState.frontier (st : SlotState) : Nat := st.history.frontier

def SlotState.slot (st : SlotState) (i : Nat) : Claim :=
  st.cache[st.slotAddr i]?.getD (projectionFirst 0 0)

def SlotState.toInstructionState (st : SlotState) : InstructionSemantics.State :=
  ⟨st.frontier, st.slot⟩

def SlotState.initial : SlotState where
  history := []
  cache := #[projectionFirst 0 0]
  journal := #[⟨projectionFirst 0 0, .proj1 0 0, [], ("micromath.init", 0)⟩]
  slotAddr := fun _ => 0

structure SlotState.WellFormed (st : SlotState) : Prop where
  historyWf : st.history.wf = true
  replayed : DerivationGraph.replay (ruleWitness st.history []) st.journal.toList = some st.cache
  cacheNonEmpty : 0 < st.cache.size
  slotInBounds : ∀ i, st.slotAddr i < st.cache.size

theorem SlotState.initial_wellFormed : SlotState.initial.WellFormed where
  historyWf := rfl
  replayed := rfl
  cacheNonEmpty := Nat.zero_lt_one
  slotInBounds := fun _ => Nat.zero_lt_one

theorem SlotState.initial_toInstructionState :
    SlotState.initial.toInstructionState = InstructionSemantics.initial := rfl

theorem SlotState.slot_lookup {st : SlotState} (wf : st.WellFormed) (i : Nat) :
    st.cache[st.slotAddr i]? = some (st.slot i) := by
  have lt := wf.slotInBounds i
  simp [SlotState.slot, Array.getElem?_eq_getElem lt]

def mkInferReceipt (st : SlotState) (op : Inference) : Option Receipt :=
  let origin : Origin := ("micromath.step", st.journal.size)
  match op with
  | .proj1 x y => some ⟨projectionFirst x y, .proj1 x y, [], origin⟩
  | .proj2 x y => some ⟨projectionSecond x y, .proj2 x y, [], origin⟩
  | .refl a => some ⟨reflexivity a, .refl a, [], origin⟩
  | .subst1 i j k l => do
      let cm ← st.cache[st.slotAddr i]?
      let cu ← st.cache[st.slotAddr j]?
      let cv ← st.cache[st.slotAddr k]?
      let cx ← st.cache[st.slotAddr l]?
      let c ← substitute1? cm cu cv cx
      some ⟨c, .sub1 cm cu cv cx, [st.slotAddr i, st.slotAddr j, st.slotAddr k, st.slotAddr l], origin⟩
  | .subst2 i j k l => do
      let cm ← st.cache[st.slotAddr i]?
      let cu ← st.cache[st.slotAddr j]?
      let cv ← st.cache[st.slotAddr k]?
      let cx ← st.cache[st.slotAddr l]?
      let c ← substitute2? cm cu cv cx
      some ⟨c, .sub2 cm cu cv cx, [st.slotAddr i, st.slotAddr j, st.slotAddr k, st.slotAddr l], origin⟩

/-- Execute one `InstructionSemantics.Instruction` on the chosen Tier-0 backend (`dag`, `flat`, or `frames`). -/
def stepBackend (b : Backend) (st : SlotState) : Instruction → Option SlotState
  | .infer op dest => do
      let r ← mkInferReceipt st op
      let nextCache ← executeAtParents st.history [] b st.cache r
      some { st with
        cache := nextCache
        journal := st.journal.push r
        slotAddr := Function.update st.slotAddr dest st.cache.size }
  | .opaque =>
      some { st with history := st.history ++ [.opaque] }
  | .define f x y dest =>
      if f ≤ st.frontier ∧ x ≤ st.frontier ∧ y ≤ st.frontier then
        let k := st.history.length
        let history' := st.history ++ [.define f x y]
        let r : Receipt :=
          ⟨ModelExtension.definition st.frontier f x y, .definition k, [],
            ("micromath.def", st.journal.size)⟩
        do
          let nextCache ← executeAtParents history' [] b st.cache r
          some {
            history := history'
            cache := nextCache
            journal := st.journal.push r
            slotAddr := Function.update st.slotAddr dest st.cache.size }
      else none

def replayStreamFrom (b : Backend) (st : SlotState) (ops : List Instruction) : Option SlotState :=
  ops.foldlM (stepBackend b) st

def replayStream (b : Backend) (ops : List Instruction) : Option SlotState :=
  replayStreamFrom b SlotState.initial ops

/-- All three Tier-0 backends produce the exact same step result (including refusal, history, cache, journal, and slots). -/
theorem stepBackend_eq_dag (b : Backend) (st : SlotState) (op : Instruction) :
    stepBackend b st op = stepBackend .dag st op := by
  cases op with
  | infer inference dest =>
    simp [stepBackend, executeAtParents_eq]
  | «opaque» => rfl
  | define f x y dest =>
    by_cases h : f ≤ st.frontier ∧ x ≤ st.frontier ∧ y ≤ st.frontier <;>
      simp [stepBackend, h, executeAtParents_eq]

theorem replayStream_backend_eq (b : Backend) (ops : List Instruction) :
    replayStream b ops = replayStream .dag ops := by
  unfold replayStream replayStreamFrom
  have stepEq : stepBackend b = stepBackend .dag := by
    funext st op; exact stepBackend_eq_dag b st op
  rw [stepEq]

private theorem slot_after_push {st : SlotState} (wf : st.WellFormed) (H' : DeclHistory)
    (j' : Array Receipt) (dest : Nat) (c : Claim) :
    SlotState.slot ⟨H', st.cache.push c, j', Function.update st.slotAddr dest st.cache.size⟩ =
      Function.update st.slot dest c := by
  funext i
  by_cases hi : i = dest
  · subst i
    simp [SlotState.slot, Function.update]
  · have lt : st.slotAddr i < st.cache.size := wf.slotInBounds i
    simp [SlotState.slot, Function.update_of_ne hi, Array.getElem?_push_lt lt,
      Array.getElem?_eq_getElem lt]

theorem stepBackend_wellFormed {b : Backend} {st st' : SlotState} {op : Instruction}
    (wf : st.WellFormed) (ok : stepBackend b st op = some st') : st'.WellFormed := by
  cases op with
  | infer inference dest =>
    cases hr : mkInferReceipt st inference with
    | none => simp [stepBackend, hr] at ok
    | some r =>
      cases execOk : executeAtParents st.history [] b st.cache r with
      | none => simp [stepBackend, hr, execOk] at ok
      | some nextCache =>
        simp only [stepBackend, hr, execOk, bind, Option.bind_some, Option.some.injEq] at ok
        subst st'
        rw [executeAtParents_eq] at execOk
        have pushEq : nextCache = st.cache.push r.conclusion :=
          DerivationGraph.Node.replay_eq_push (ruleWitness st.history []) execOk
        refine ⟨wf.historyWf, ?_, ?_, ?_⟩
        · rw [Array.toList_push]
          exact DerivationGraph.replayFrom_append (ruleWitness st.history []) wf.replayed
            (by simpa [DerivationGraph.replayFrom] using execOk)
        · rw [pushEq, Array.size_push]; omega
        · intro i
          rw [pushEq, Array.size_push]
          by_cases hi : i = dest
          · subst i; simp [Function.update]
          · simp only [Function.update_of_ne hi]
            exact Nat.lt_succ_of_lt (wf.slotInBounds i)
  | «opaque» =>
    cases ok
    have wf' : DeclHistory.wf (st.history ++ [DeclOp.opaque]) = true := by
      rw [DeclHistory.wf_append_singleton, wf.historyWf]; rfl
    exact ⟨wf', replayFrom_mono wf' wf.replayed, wf.cacheNonEmpty, wf.slotInBounds⟩
  | define f x y dest =>
    by_cases bounds : f ≤ st.frontier ∧ x ≤ st.frontier ∧ y ≤ st.frontier
    · let r : Receipt := ⟨ModelExtension.definition st.frontier f x y, .definition st.history.length, [],
        ("micromath.def", st.journal.size)⟩
      cases execOk : executeAtParents (st.history ++ [DeclOp.define f x y]) [] b st.cache r with
      | none => simp [stepBackend, bounds, r, execOk] at ok
      | some nextCache =>
        simp only [stepBackend, ite_eq_left bounds, r, execOk, bind, Option.bind_some,
          Option.some.injEq] at ok
        subst st'
        rw [executeAtParents_eq] at execOk
        have pushEq : nextCache = st.cache.push (ModelExtension.definition st.frontier f x y) :=
          DerivationGraph.Node.replay_eq_push _ execOk
        have wf' : DeclHistory.wf (st.history ++ [DeclOp.define f x y]) = true := by
          rw [DeclHistory.wf_append_singleton, wf.historyWf, DeclOp.okAt]
          simpa [SlotState.frontier] using bounds
        refine ⟨wf', ?_, ?_, ?_⟩
        · rw [Array.toList_push]
          exact DerivationGraph.replayFrom_append (ruleWitness (st.history ++ [DeclOp.define f x y]) [])
            (replayFrom_mono wf' wf.replayed) (by simpa [DerivationGraph.replayFrom] using execOk)
        · rw [pushEq, Array.size_push]; omega
        · intro i
          rw [pushEq, Array.size_push]
          by_cases hi : i = dest
          · subst i; simp [Function.update]
          · simp only [Function.update_of_ne hi]
            exact Nat.lt_succ_of_lt (wf.slotInBounds i)
    · simp [stepBackend, bounds] at ok

/-- Exact lockstep bisimulation between Tier-0 backend execution and `InstructionSemantics.step`. -/
theorem stepBackend_bisim (b : Backend) {st : SlotState} (wf : st.WellFormed) (op : Instruction) :
    (stepBackend b st op).map SlotState.toInstructionState =
      InstructionSemantics.step st.toInstructionState op := by
  cases op with
  | infer inference dest =>
    cases inference with
    | proj1 x y =>
      have exec : executeAtParents st.history [] b st.cache
          ⟨projectionFirst x y, .proj1 x y, [], ("micromath.step", st.journal.size)⟩ =
          some (st.cache.push (projectionFirst x y)) := by
        rw [executeAtParents_eq]
        simp [DerivationGraph.Node.replay, DerivationGraph.lookupPremises, ruleWitness,
          RuleRequest.isInstance, RuleRequest.premises, RuleRequest.outputSameB, RuleRequest.output?]
      simp [stepBackend, mkInferReceipt, exec, InstructionSemantics.step, Inference.result,
        SlotState.toInstructionState, SlotState.frontier, slot_after_push wf]
    | proj2 x y =>
      have exec : executeAtParents st.history [] b st.cache
          ⟨projectionSecond x y, .proj2 x y, [], ("micromath.step", st.journal.size)⟩ =
          some (st.cache.push (projectionSecond x y)) := by
        rw [executeAtParents_eq]
        simp [DerivationGraph.Node.replay, DerivationGraph.lookupPremises, ruleWitness,
          RuleRequest.isInstance, RuleRequest.premises, RuleRequest.outputSameB, RuleRequest.output?]
      simp [stepBackend, mkInferReceipt, exec, InstructionSemantics.step, Inference.result,
        SlotState.toInstructionState, SlotState.frontier, slot_after_push wf]
    | refl a =>
      have exec : executeAtParents st.history [] b st.cache
          ⟨reflexivity a, .refl a, [], ("micromath.step", st.journal.size)⟩ =
          some (st.cache.push (reflexivity a)) := by
        rw [executeAtParents_eq]
        simp [DerivationGraph.Node.replay, DerivationGraph.lookupPremises, ruleWitness,
          RuleRequest.isInstance, RuleRequest.premises, RuleRequest.outputSameB, RuleRequest.output?]
      simp [stepBackend, mkInferReceipt, exec, InstructionSemantics.step, Inference.result,
        SlotState.toInstructionState, SlotState.frontier, slot_after_push wf]
    | subst1 i j k l =>
      have hi := SlotState.slot_lookup wf i
      have hj := SlotState.slot_lookup wf j
      have hk := SlotState.slot_lookup wf k
      have hl := SlotState.slot_lookup wf l
      cases hsub : substitute1? (st.slot i) (st.slot j) (st.slot k) (st.slot l) with
      | none =>
        simp [stepBackend, mkInferReceipt, hi, hj, hk, hl, hsub, InstructionSemantics.step,
          Inference.result, SlotState.toInstructionState]
      | some c =>
        have exec : executeAtParents st.history [] b st.cache
            ⟨c, .sub1 (st.slot i) (st.slot j) (st.slot k) (st.slot l),
              [st.slotAddr i, st.slotAddr j, st.slotAddr k, st.slotAddr l],
              ("micromath.step", st.journal.size)⟩ = some (st.cache.push c) := by
          rw [executeAtParents_eq]
          simp [DerivationGraph.Node.replay, DerivationGraph.lookupPremises, hi, hj, hk, hl,
            ruleWitness, RuleRequest.isInstance, RuleRequest.premises, RuleRequest.outputSameB,
            RuleRequest.output?, hsub]
        simp [stepBackend, mkInferReceipt, hi, hj, hk, hl, hsub, exec, InstructionSemantics.step,
          Inference.result, SlotState.toInstructionState, SlotState.frontier, slot_after_push wf]
    | subst2 i j k l =>
      have hi := SlotState.slot_lookup wf i
      have hj := SlotState.slot_lookup wf j
      have hk := SlotState.slot_lookup wf k
      have hl := SlotState.slot_lookup wf l
      cases hsub : substitute2? (st.slot i) (st.slot j) (st.slot k) (st.slot l) with
      | none =>
        simp [stepBackend, mkInferReceipt, hi, hj, hk, hl, hsub, InstructionSemantics.step,
          Inference.result, SlotState.toInstructionState]
      | some c =>
        have exec : executeAtParents st.history [] b st.cache
            ⟨c, .sub2 (st.slot i) (st.slot j) (st.slot k) (st.slot l),
              [st.slotAddr i, st.slotAddr j, st.slotAddr k, st.slotAddr l],
              ("micromath.step", st.journal.size)⟩ = some (st.cache.push c) := by
          rw [executeAtParents_eq]
          simp [DerivationGraph.Node.replay, DerivationGraph.lookupPremises, hi, hj, hk, hl,
            ruleWitness, RuleRequest.isInstance, RuleRequest.premises, RuleRequest.outputSameB,
            RuleRequest.output?, hsub]
        simp [stepBackend, mkInferReceipt, hi, hj, hk, hl, hsub, exec, InstructionSemantics.step,
          Inference.result, SlotState.toInstructionState, SlotState.frontier, slot_after_push wf]
  | «opaque» =>
    simp only [stepBackend, Option.map_some, InstructionSemantics.step, SlotState.toInstructionState,
      Option.some.injEq]
    have hfront : SlotState.frontier { st with history := st.history ++ [DeclOp.opaque] } =
        st.frontier + 1 := by
      simp [SlotState.frontier, DeclHistory.frontier]
    have hslot : SlotState.slot { st with history := st.history ++ [DeclOp.opaque] } = st.slot := rfl
    rw [hfront, hslot]
  | define f x y dest =>
    by_cases h : f ≤ st.frontier ∧ x ≤ st.frontier ∧ y ≤ st.frontier
    · have wf' : DeclHistory.wf (st.history ++ [DeclOp.define f x y]) = true := by
        rw [DeclHistory.wf_append_singleton, wf.historyWf, DeclOp.okAt]
        simpa [SlotState.frontier] using h
      have defAt : DeclHistory.definedAt? (st.history ++ [DeclOp.define f x y]) st.history.length =
          some (ModelExtension.definition st.frontier f x y) := by
        simp [DeclHistory.definedAt?, wf', SlotState.frontier, DeclHistory.frontier]
      have exec : executeAtParents (st.history ++ [DeclOp.define f x y]) [] b st.cache
          ⟨ModelExtension.definition st.frontier f x y, .definition st.history.length, [],
            ("micromath.def", st.journal.size)⟩ =
          some (st.cache.push (ModelExtension.definition st.frontier f x y)) := by
        rw [executeAtParents_eq]
        simp [DerivationGraph.Node.replay, DerivationGraph.lookupPremises, ruleWitness,
          RuleRequest.isInstance, RuleRequest.premises, RuleRequest.outputSameB,
          RuleRequest.output?, defAt]
      simp only [stepBackend, InstructionSemantics.step, SlotState.toInstructionState,
        ite_eq_left h, exec, bind, Option.bind_some, Option.map_some]
      have hfront : SlotState.frontier
          { history := st.history ++ [DeclOp.define f x y],
            cache := st.cache.push (ModelExtension.definition st.frontier f x y),
            journal := st.journal.push ⟨ModelExtension.definition st.frontier f x y,
              .definition st.history.length, [], ("micromath.def", st.journal.size)⟩,
            slotAddr := Function.update st.slotAddr dest st.cache.size } = st.frontier + 1 := by
        simp [SlotState.frontier, DeclHistory.frontier]
      rw [hfront, slot_after_push wf]
      simp [h]
    · simp [stepBackend, h, InstructionSemantics.step, SlotState.toInstructionState]

theorem replayStreamFrom_wellFormed {b : Backend} {st st' : SlotState} {ops : List Instruction}
    (wf : st.WellFormed) (ok : replayStreamFrom b st ops = some st') : st'.WellFormed := by
  induction ops generalizing st with
  | nil => cases ok; exact wf
  | cons op rest ih =>
    cases h : stepBackend b st op with
    | none => simp [replayStreamFrom, List.foldlM, h] at ok
    | some mid =>
      exact ih (stepBackend_wellFormed wf h) (by simpa [replayStreamFrom, List.foldlM, h] using ok)

theorem replayStream_wellFormed {b : Backend} {ops : List Instruction} {st : SlotState}
    (ok : replayStream b ops = some st) : st.WellFormed :=
  replayStreamFrom_wellFormed SlotState.initial_wellFormed ok

theorem replayStreamFrom_bisim (b : Backend) {st : SlotState} (wf : st.WellFormed)
    (ops : List Instruction) :
    (replayStreamFrom b st ops).map SlotState.toInstructionState =
      ops.foldlM InstructionSemantics.step st.toInstructionState := by
  induction ops generalizing st with
  | nil => rfl
  | cons op rest ih =>
    have hstep := stepBackend_bisim b wf op
    cases h : stepBackend b st op with
    | none =>
      rw [h] at hstep
      simp [replayStreamFrom, List.foldlM, h, ← hstep]
    | some mid =>
      rw [h] at hstep
      simp only [replayStreamFrom, List.foldlM, h, ← hstep, Option.map_some]
      exact ih (stepBackend_wellFormed wf h)

/-- Any Micromath instruction stream replays identically on `InstructionSemantics` and on
all three Tier-0 backends (`dag`, `flat`, `frames`), agreeing on refusal, frontier, and every slot. -/
theorem replayStream_bisim (b : Backend) (ops : List Instruction) :
    (replayStream b ops).map SlotState.toInstructionState =
      ops.foldlM InstructionSemantics.step InstructionSemantics.initial :=
  replayStreamFrom_bisim b SlotState.initial_wellFormed ops

/-- Every slot produced by `replayStream` passes whole-graph Scoped DAG and Flat checking
and is semantically forced and conservative over earlier vocabularies. -/
theorem replayStream_slot_checked {b : Backend} {ops : List Instruction} {st : SlotState}
    (ok : replayStream b ops = some st) (slotIdx : Nat) :
    checkCertificate st.history [] (st.slot slotIdx) (st.journal.toList, st.slotAddr slotIdx) = true ∧
    checkGraph [] (graph st.history [] st.journal.toList) (.node (st.slotAddr slotIdx))
        (closed st.history [] (st.slot slotIdx)) = true ∧
    (let T := theory st.history []
     let g := graph st.history [] st.journal.toList
     let rows := Flat.install T (Flat.keysOf T g)
     check (P := Flat.machine rows) [] (Flat.code rows (Flat.emit T 0 g))
       (.node (st.slotAddr slotIdx)) (closed st.history [] (st.slot slotIdx)) = true) := by
  have wf := replayStream_wellFormed ok
  have certOk : checkCertificate st.history [] (st.slot slotIdx)
      (st.journal.toList, st.slotAddr slotIdx) = true :=
    (checkCertificate_eq_true_iff _ _ _ _).mpr ⟨st.cache, wf.replayed, SlotState.slot_lookup wf slotIdx⟩
  refine ⟨certOk, ?_, ?_⟩
  · exact (check_graph st.history [] (st.journal.toList, st.slotAddr slotIdx) (st.slot slotIdx)).trans certOk
  · exact (check_flat st.history [] (st.journal.toList, st.slotAddr slotIdx) (st.slot slotIdx)).trans certOk

theorem replayStream_slot_forces {D : Type u} (choices : Symbol → BinaryOperation D)
    {b : Backend} {ops : List Instruction} {st : SlotState}
    (ok : replayStream b ops = some st) {base : Assignment D} (proj : Projects base)
    (slotIdx : Nat) :
    Forces st.frontier (DeclHistory.extend choices st.history base) (st.slot slotIdx) :=
  checkCertificate_forces choices proj (replayStream_slot_checked ok slotIdx).1

theorem replayStream_slot_conservative {D : Type u} (choices : Symbol → BinaryOperation D)
    {b : Backend} {ops : List Instruction} {st : SlotState}
    (ok : replayStream b ops = some st) {base : Assignment D} (proj : Projects base)
    (k slotIdx : Nat) (bounded : Bounded (DeclHistory.frontier (st.history.take k)) (st.slot slotIdx)) :
    Forces (DeclHistory.frontier (st.history.take k)) (DeclHistory.extend choices (st.history.take k) base)
      (st.slot slotIdx) :=
  checkCertificate_conservative choices proj k bounded (replayStream_slot_checked ok slotIdx).1

end Mettapedia.Logic.TierZero.Adequacy.MicromathTransport
