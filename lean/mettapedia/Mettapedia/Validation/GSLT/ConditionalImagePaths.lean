module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedBlockGrowth
public import Mettapedia.GSLT.Compilation.Correctness.OpenEventDerivations
public import Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform.ConversionCodes

/-!
# Replaying path proposals with internal conversion evidence

A proposal may use any authored root rule. Each adjacent pair shares a
boundary. All the steps refer to a single language and provider. Coded
derivations justify the conditions of the step recursively. The erasure
to a history keeps the step witness and forgets the derivation of each
conversion. A consumer that reads those derivations must keep the original
proposal as well.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.ConditionalImagePaths

open Mettapedia.GSLT.Compilation.Correctness
open AuthoredStages AuthoredStages.Derived
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open EngineCoded.Schematic.Uniform.Conversion (Claim Label rules dataOf)
open Mettapedia.Computability (certifies)

abbrev Lines := List (Claim × Label)

local instance : DecidableEq Witness := witnessEq
local instance : DecidableEq BindingPlace := by
  intro x y
  cases x <;> cases y <;> first | exact isTrue rfl | apply isFalse; intro h; cases h

local instance : DecidableEq Address := by
  intro x y
  cases x; cases y
  simp only [Address.mk.injEq]
  infer_instance

local instance : DecidableEq Frame := by
  intro x y
  cases x; cases y
  simp only [Frame.mk.injEq]
  infer_instance

@[implicit_reducible] def structural : DecidableEq Claim := by
  intro x y
  cases x <;> cases y <;> first
    | apply isFalse; intro h; contradiction
    | simp only [Claim.conv.injEq, Claim.modulo.injEq, Claim.step.injEq, Claim.premise.injEq,
        Claim.premises.injEq, Claim.members.injEq]
      infer_instance

/-- Structural comparison avoids constructing a numeral for every
subtree of a claim. This is the same decision at every line. -/
theorem structural_eq : structural = (inferInstance : DecidableEq Claim) :=
  Subsingleton.elim _ _

def verify (env : Engine.RelationEnv) (lang : LanguageDef.Source)
    (lines : Lines) (q : Claim) : Bool :=
  letI : DecidableEq Claim := structural
  certifies (rules env (dataOf lang)) lines q

theorem verify_eq (env : Engine.RelationEnv) (lang : LanguageDef.Source)
    (lines : Lines) (q : Claim) :
    verify env lang lines q = certifies (rules env (dataOf lang)) lines q := by
  unfold verify
  rw [structural_eq]

variable (A : Stage) (reading : A.reading = .equational)

/-- Check the exact witness under the declared equations. -/
def accepts (x : Pattern) (w : Witness) (y : Pattern) (lines : Lines) :=
  verify A.provider A.definition lines (.step x w y)

theorem complete (x : Pattern) (w : Witness) (y : Pattern) :
    (∃ lines, accepts A x w y lines = true) ↔
      StepValid A.provider A.definition x w y (declaredBoundaryPolicy A.provider A.definition) := by
  simp only [accepts, verify_eq]
  exact (Mettapedia.Computability.derivable_iff (rules := rules A.provider (dataOf A.definition))
    (claim := .step x w y)).symm.trans
      (EngineCoded.Schematic.Uniform.Conversion.derivable_iff _ _ _)

include reading in
theorem program {x y : Pattern} {w : Witness} {lines : Lines}
    (valid : accepts A x w y lines = true) : Structural.Event.program A (root x w y) := by
  apply (Structural.Event.check_iff _ _).mpr
  refine ⟨rfl,.root ?_,rfl⟩
  unfold Structural.Event.declared
  rw [reading]
  exact (complete A x w y).mp ⟨lines,valid⟩

def issueAt (x : Pattern) (w : Witness) (y : Pattern) (lines : Lines) : Option (Block A x y) :=
  if ok : accepts A x w y lines then
    some (single ⟨_,program A reading ok⟩ rfl)
  else none

include reading in
/-- All premises use the same specialization of the caller. -/
theorem specialized {D : Type} {Γ : List (D → Claim)}
    {x y : D → Pattern} {w : D → Witness}
    (proof : Open A.provider A.definition Γ (fun σ => .step (x σ) (w σ) (y σ))) (σ : D)
    (supply : ∀ i : Fin Γ.length, (Γ.get i σ).Holds A.provider A.definition) :
    ∃ lines b, issueAt A reading (x σ) (w σ) (y σ) lines = some b := by
  obtain ⟨lines,accepted⟩ := Mettapedia.Computability.derivable_iff.mp (proof.specialize σ supply)
  have ok : accepts A (x σ) (w σ) (y σ) lines := by
    rw [accepts, verify_eq]
    exact accepted
  exact ⟨lines,_,dite_eq_left ok⟩

/-- Internal equations annotate a step. Only a step creates a node. -/
inductive Proposal : Pattern → Pattern → Type
  | last {x y} (w : Witness) (lines : Lines) : Proposal x y
  | cons {x z} (y : Pattern) (w : Witness) (lines : Lines) (next : Proposal y z) : Proposal x z

namespace Proposal

def replay : {x y : Pattern} → Proposal x y → Option (Block A x y)
  | x,y,.last w lines => issueAt A reading x w y lines
  | x,_,.cons y w lines rest => do
    let first ← issueAt A reading x w y lines
    let tail ← replay rest
    return join first tail

def valid : {x y : Pattern} → Proposal x y → Prop
  | x,y,.last w lines => accepts A x w y lines = true
  | x,_,.cons y w lines rest => accepts A x w y lines = true ∧ valid rest

def witnesses : {x y : Pattern} → Proposal x y → List Witness
  | _,_,.last w _ => [w]
  | _,_,.cons _ w _ rest => w :: witnesses rest

variable {x y : Pattern}

include reading in
theorem replay_iff (p : Proposal x y) :
    (p.replay A reading).isSome ↔ p.valid A := by
  induction p with
  | last => simp only [replay,issueAt,valid]; split <;> simp_all
  | cons y w lines rest ih =>
    rw [replay,valid]
    unfold issueAt
    cases e : replay A reading rest <;> split <;> simp_all

include reading in
theorem keeps {p : Proposal x y} {b : Block A x y} (ok : p.replay A reading = some b) :
    (b.val.sites _).map (fun e : Firing A => e.val.focus.proof) = p.witnesses := by
  induction p with
  | last =>
    rw [replay,issueAt] at ok
    split at ok
    · cases ok; rfl
    · contradiction
  | cons y w lines rest ih =>
    rw [replay] at ok
    obtain ⟨a,first,next⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail,last,eq⟩ := Option.bind_eq_some_iff.mp next
    cases eq
    unfold issueAt at first
    split at first
    · cases first
      change w :: ((tail.val.sites _).map (fun e : Firing A => e.val.focus.proof)) =
        w :: rest.witnesses
      exact congrArg (List.cons w) (ih last)
    · contradiction

end Proposal

/-- A proposal generator can depend on the exact source occurrence,
including the bindings and citations of every premise. An unchecked
output cannot supply an edge to the filtered action. -/
def action {S : Stage} {f : State S → State A}
    (propose : ∀ {x y : State S} (e : Firing S), Edge S x y e → Option (Proposal (f x) (f y))) :
    Action S A f :=
  fun e h => (propose e h).bind (Proposal.replay A reading)

#print axioms verify_eq
#print axioms complete
#print axioms specialized
#print axioms Proposal.replay_iff
#print axioms Proposal.keeps
#print axioms action

end Mettapedia.Validation.GSLT.ConditionalImagePaths
