module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Dependence
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Lemmas
public import Mettapedia.GSLT.Compilation.Correctness.ReadingsWrittenOut

/-!
# Definitions and inferences at chosen terms

A set of sequents in which definitions hold is closed under every inference of a kernel for them. This file says so at
the sorts and terms that are supplied for the parameters and unknowns of an inference.

* `definition_iff`: the conclusion of a definition holds exactly if its premises do.
* `Kernel.use`: the conclusion of an inference of the kernel holds if its premises do.
* `lemma_use`: a text derives the conclusion of a lemma if it derives the premises.

Which judgments the conclusion and the premises become at these terms is left to the kernel of Lean, which computes them
from the text. So an inference is not written out a second time, and another text needs no other proof. `readAt` is the
inference at one place of a text. To compute it, the kernel of Lean reads no other inference. `TermsFor` are the terms
for its unknowns, given one after the other.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CodedDerivations

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation (DerivesWith EqualityLaw Instances Position Reading conclusion_strict premise_strict reading
  readings reconstructed)
open FamilyImports (Embedding)
open GuardedPremises (Query Facts Requires supply unit empty request)
open HypotheticalJudgments (HypotheticalPremise JudgmentAt)
open ParametricDecode (Declarations)
open ParametricSource (objects constructors relations frame)
open SortInstantiation (atContext strictAt strictUnder)

variable {H K : Sorts} {h : Extends H K} {d : Declarations H} {k : Declarations K}

/-! ## One inference of a text -/

/-- A text that fits is accepted by the reader. -/
theorem accepted_of_fits (fit : JudgmentsWithProofs.fits k = true) : (readings k).isOk = true := by
  obtain ⟨rs, read⟩ := read_of_fits fit
  rw [read]
  rfl

/-- The reader finds an inference at each place. -/
theorem exists_reading (accepted : (readings k).isOk = true) (i : Position k) :
    ∃ r ∈ found k, reading k i = .ok r := by
  have all := List.forall₂_iff_get.mp (List.mapM_eq_ok_iff_forall₂.mp (readings_found accepted))
  have inside : i.val < (List.finRange k.rules.length).length := by simp
  have there := all.2 i.val inside (all.1 ▸ inside)
  simp only [List.get_eq_getElem, List.getElem_finRange, Fin.cast_mk, Fin.eta] at there
  exact ⟨_, List.getElem_mem _, there⟩

/-- **The inference at one place of a text.** -/
def readAt (fit : JudgmentsWithProofs.fits k = true) (i : Position k) : Reading k :=
  (reading k i).toOption.get (by
    obtain ⟨r, _, read⟩ := exists_reading (accepted_of_fits fit) i
    rw [read]
    rfl)

theorem readAt_mem (fit : JudgmentsWithProofs.fits k = true) (i : Position k) : readAt fit i ∈ found k := by
  obtain ⟨r, mem, read⟩ := exists_reading (accepted_of_fits fit) i
  have same : (reading k i).toOption = some r := by rw [read]; rfl
  have here : readAt fit i = r := Option.get_of_eq_some _ same
  exact here.symm ▸ mem

/-- The judgments and equations that an inference asks for. -/
def askedBy (r : Reading k) :
    List (HypotheticalPremise (SortInstantiation.arities (constructors k) (relations k) (Parameter r.names))
      (frame r.scope) []) :=
  r.body.1.filterMap fun
    | .claim q => some q
    | _ => none

/-- An inference that fits asks for nothing else. -/
theorem premises_asked {r : Reading k} (fit : fitting r = true) : r.body.1 = (askedBy r).map .claim := by
  have all := claims_of_fitting fit
  unfold askedBy
  generalize r.body.1 = ps at all
  induction ps with
  | nil => rfl
  | cons p ps step =>
    obtain ⟨q, rfl⟩ := all p List.mem_cons_self
    exact congrArg (List.cons _) (step fun p mem => all p (List.mem_cons_of_mem _ mem))

/-! ## Terms for the unknowns -/

section
open Mettapedia.OSLF.Binding (Ctx MetaArity Signature Term)
open Mettapedia.OSLF.Binding.ContextualFamily (signature)
variable {S : Signature} {W : Type} {e : W → MetaArity S} {Γ : Ctx S}

variable (e Γ) in
/-- Terms for `n` unknowns with the arities `d`: a tuple that ends with `()`. -/
def TermsWith : (n : Nat) → (Fin n → MetaArity S) → Type
  | 0, _ => Unit
  | n + 1, d => Term (signature S e) ((d ⟨0, Nat.zero_lt_succ n⟩).1 ++ Γ) (d ⟨0, Nat.zero_lt_succ n⟩).2 ×
      TermsWith n fun i => d ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

/-- The assignment that gives each unknown its term. -/
def TermsWith.assigned : {n : Nat} → {d : Fin n → MetaArity S} → TermsWith e Γ n d → OpenAssignment d e Γ
  | 0, _, _ => fun i => i.elim0
  | _ + 1, _, ts => fun
    | ⟨0, _⟩ => ts.1
    | ⟨i + 1, h⟩ => assigned ts.2 ⟨i, Nat.lt_of_succ_lt_succ h⟩
end

/-- **Terms for the unknowns of an inference**, in the order in which the text declares them. -/
abbrev TermsFor (r : Reading k) {V : Type} (σ : Parameter r.names → Ty K V) (B : Frame (objects k V))
    (Ω : List (Ty K V)) : Type :=
  TermsWith B.arity Ω _ ((SortInstantiation.change (constructors k) (relations k) σ).frame (frame r.scope)).arity

/-! ## An inference at chosen terms -/

section
variable {V : Type} [DecidableEq V] {B : Frame (objects k V)} {C : GuardedPremises.Interpretation B}
  {D : Query (table (declared k.judgments) (claims K)) B → Prop} {r : Reading k} {Ω : List (Ty K V)}
  {hs : Facts (table (declared k.judgments) (claims K)) B Ω} {σ : Parameter r.names → Ty K V}
  {θ : OpenAssignment ((SortInstantiation.change (constructors k) (relations k) σ).frame (frame r.scope)).arity
    B.arity Ω}
  {j : JudgmentAt (SortInstantiation.arities (constructors k) (relations k) V) B Ω}
  {asks : List (Query (table (declared k.judgments) (claims K)) B)}

set_option smartUnfolding false in
/-- What an inference requires at chosen terms is what it asks for. -/
theorem requires_asked (fit : fitting r = true)
    (premises : (askedBy r).map (fun p => request θ (unit B) (empty B) hs (strictUnder σ p)) = asks) :
    (∀ p ∈ r.body.1, Requires C σ θ D p (unit B) (empty B) hs) ↔ ∀ q ∈ asks, D q := by
  rw [← premises, premises_asked fit]
  simp only [List.forall_mem_map]
  exact forall₂_congr fun p _ => premise_strict (C := C) σ θ hs p rfl

set_option smartUnfolding false in
/-- From the premises of an inference to its conclusion. -/
theorem holds_use (holds : r.Holds B C D) (fit : fitting r = true)
    (conclusion : supply θ (unit B) (empty B) (strictAt σ r.body.2) = j)
    (premises : (askedBy r).map (fun p => request θ (unit B) (empty B) hs (strictUnder σ p)) = asks)
    (given : ∀ q ∈ asks, D q) : D ⟨Ω, hs, j⟩ :=
  (conclusion_strict σ θ hs r.body.2 conclusion).mp (holds Ω σ θ hs ((requires_asked fit premises).mpr given))

set_option smartUnfolding false in
/-- From the conclusion of a definition to its premises. -/
theorem unfolds_use (unfolds : r.Unfolds B C D) (fit : fitting r = true)
    (conclusion : supply θ (unit B) (empty B) (strictAt σ r.body.2) = j)
    (premises : (askedBy r).map (fun p => request θ (unit B) (empty B) hs (strictUnder σ p)) = asks)
    (given : D ⟨Ω, hs, j⟩) : ∀ q ∈ asks, D q :=
  (requires_asked fit premises).mp
    (unfolds Ω σ θ hs ((conclusion_strict σ θ hs r.body.2 conclusion).mpr given))
end

/-! ## Definitions, and the inferences of a kernel -/

section
variable {F : FormerPlaces K} {E : Embedding h d k} {levels : List Nat}
  {defs rules : List (Scheme K ParametricDecode.Rule)} {T : DefinitionCode}
  {forms : List (EqualityForm (.ofList k.constructors))} {V : Type} [DecidableEq V] {B : Frame (objects k V)}
  {A : ClosedJudgment (table (weakened h (declared d.judgments)) (claims K)) B → Prop}
  {D : Query (table (declared k.judgments) (claims K)) B → Prop} {Ω : List (Ty K V)}

set_option smartUnfolding false in
/-- **A definition at chosen terms.** In a set of sequents in which the definitions hold, the conclusion `j` of the
definition at the place `i` holds exactly if everything holds that it asks for. The sorts `σ` and the `terms` are
supplied for its parameters and unknowns. -/
theorem definition_iff (hold : E.DefinitionsHold defs A D) (fit : JudgmentsWithProofs.fits (withRules k defs) = true)
    (i : Position (withRules k defs)) (hs : Facts (table (declared k.judgments) (claims K)) B Ω)
    (σ : Parameter (readAt fit i).names → Ty K V) (terms : TermsFor (readAt fit i) σ B Ω)
    {j : JudgmentAt (SortInstantiation.arities (constructors (withRules k defs)) (relations (withRules k defs)) V) B Ω}
    {asks : List (Query (table (declared k.judgments) (claims K)) B)}
    (conclusion : supply terms.assigned (unit B) (empty B) (strictAt σ (readAt fit i).body.2) = j)
    (premises : (askedBy (readAt fit i)).map (fun p =>
      request terms.assigned (unit B) (empty B) hs (strictUnder σ p)) = asks) :
    D ⟨Ω, hs, j⟩ ↔ ∀ q ∈ asks, D q := by
  obtain ⟨C⟩ := exists_interpretation B
  have mem := readAt_mem fit i
  have fitting := fitting_found fit _ mem
  exact ⟨unfolds_use (k := withRules k defs) (definition_unfolds hold fit (accepted_of_fits fit) C mem) fitting
      conclusion premises,
    holds_use (k := withRules k defs) (definition_holds hold fit (accepted_of_fits fit) C mem) fitting conclusion
      premises⟩

set_option smartUnfolding false in
/-- **An inference of a kernel at chosen terms**, in a set of sequents in which the definitions hold. -/
theorem Kernel.use (kernel : Kernel F E levels defs T [] rules forms) (hold : E.DefinitionsHold defs A D)
    (fit : JudgmentsWithProofs.fits (withRules k rules) = true) (i : Position (withRules k rules))
    (hs : Facts (table (declared k.judgments) (claims K)) B Ω) (σ : Parameter (readAt fit i).names → Ty K V)
    (terms : TermsFor (readAt fit i) σ B Ω)
    {j : JudgmentAt (SortInstantiation.arities (constructors (withRules k rules)) (relations (withRules k rules)) V) B
      Ω}
    {asks : List (Query (table (declared k.judgments) (claims K)) B)}
    (conclusion : supply terms.assigned (unit B) (empty B) (strictAt σ (readAt fit i).body.2) = j)
    (premises : (askedBy (readAt fit i)).map (fun p =>
      request terms.assigned (unit B) (empty B) hs (strictUnder σ p)) = asks)
    (given : ∀ q ∈ asks, D q) : D ⟨Ω, hs, j⟩ := by
  obtain ⟨C⟩ := exists_interpretation B
  have mem := readAt_mem fit i
  exact holds_use (k := withRules k rules) (kernel.holds hold fit C mem) (fitting_found fit _ mem) conclusion premises
    given
end

/-! ## The lemmas of a text -/

section
variable {F : FormerPlaces K} {V : Type} [DecidableEq V] {B : Frame (objects k V)} {Ω : List (Ty K V)}
  {is : List (Scheme K ParametricDecode.Rule)}

set_option smartUnfolding false in
/-- **A lemma of a text at chosen terms**, in everything that the text derives with further inferences `I`. -/
theorem lemma_use (fit : JudgmentsWithProofs.fits k = true)
    (fit' : JudgmentsWithProofs.fits (withRules k is) = true)
    (derived : ∀ r ∈ found (withRules k is), ∃ p,
      derivesClause (textTable F (found k)) (codeProved F r) p = true)
    (C : GuardedPremises.Interpretation B) {I : Instances (table (declared k.judgments) (claims K)) B}
    (stable : I.Stable) (i : Position (withRules k is)) (hs : Facts (table (declared k.judgments) (claims K)) B Ω)
    (σ : Parameter (readAt fit' i).names → Ty K V) (terms : TermsFor (readAt fit' i) σ B Ω)
    {j : JudgmentAt (SortInstantiation.arities (constructors (withRules k is)) (relations (withRules k is)) V) B Ω}
    {asks : List (Query (table (declared k.judgments) (claims K)) B)}
    (conclusion : supply terms.assigned (unit B) (empty B) (strictAt σ (readAt fit' i).body.2) = j)
    (premises : (askedBy (readAt fit' i)).map (fun p =>
      request terms.assigned (unit B) (empty B) hs (strictUnder σ p)) = asks)
    (given : ∀ q ∈ asks, DerivesWith (reconstructed k) B C (EqualityLaw ⊔ I) q) :
    DerivesWith (reconstructed k) B C (EqualityLaw ⊔ I) ⟨Ω, hs, j⟩ := by
  have mem := readAt_mem fit' i
  exact holds_use (k := withRules k is) (lemma_holds (readings_found (accepted_of_fits fit))
    (readings_found (accepted_of_fits fit')) derived fit fit' C stable mem) (fitting_found fit' _ mem) conclusion
      premises given
end

end Mettapedia.GSLT.Compilation.Correctness.CodedDerivations
