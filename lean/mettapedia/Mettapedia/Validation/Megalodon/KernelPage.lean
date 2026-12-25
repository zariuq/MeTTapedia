module

public import Mettapedia.Logic.TierZero.Adequacy.MegalodonComputationSource.Files
public meta import Mettapedia.Logic.TierZero.Adequacy.MegalodonComputationSource.Page
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Lemmas
public meta import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Lemmas
public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.Examples
import all Init.Data.Repr

/-!
# A file that Megalodon's kernel page checks, and a careless kernel

`MegalodonKernelFile.module` states a small file as an inference: its constants are the unknowns, and what the kernel is
told of it are the premises. `MegalodonCarelessKernel.module` changes the kernel: a proof under an assumption shows its
conclusion, and what was assumed is forgotten. Beside each lemma stands a derivation in numbers by the inferences of its
page.

* `small`: a file with a constant `P` and a definition `Q := P -> P`. The kernel's page derives that `assume h : P. h`
  proves `Q` (`small_checked`), and so the logic derives `Q` (`small_proved`).
* `nothing_checked`: told of nothing, the kernel's page accepts no proof of `forall p, p`.
* `careless_derives`: a kernel that forgets what was assumed derives every formula. So this inference has no derivation
  from what the judgments mean (`forgetting_underivable`), whatever derivation is offered.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Megalodon.KernelPage

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.Logic.TierZero.Adequacy
open MegalodonComputationSource
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open CodedDerivations
open GuardedPremises (Query Facts)
open FamilyFormation (Reading readings DerivesWith EqualityLaw reconstructed one two forall_nil forall_one written_eq
  writtenHyps_eq query conclusion_strict premise_strict)
open FamilyFormation.WrittenOut hiding J Terms
open ParametricDecode (Declarations)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

/-! ## The texts -/

section
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricCommands
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.JoinedTheories
#joined_theory "../../../../../metta/gslt/examples/MegalodonKernelFile.module" Examples
#joined_theory "../../../../../metta/gslt/examples/MegalodonCarelessKernel.module" Careless
#joined_theory "../../../../../metta/gslt/examples/MegalodonCarelessKernel.module" Everything
end

#assembled_block Examples
#assembled_block Careless
#assembled_block Everything

/-- The inference that states the file. -/
def examples : List (Scheme K ParametricDecode.Rule) :=
  (read_page% Examples.block : Declarations K).rules.drop kernel.rules.length

theorem examples_eq : Examples.language = .ok ⟨families, withRules kernel (kernel.rules ++ examples)⟩ :=
  ParametricDeclarations.language_of_block (by kernel_reflexivity : ParametricDeclarations.assembledBlock []
    Examples.module = .ok Examples.block) (by kernel_reflexivity)

/-- The inference that forgets what is assumed. -/
def forgetting : List (Scheme K ParametricDecode.Rule) :=
  (read_page% Careless.block : Declarations K).rules.drop kernel.rules.length

/-- The kernel's page with this inference. -/
abbrev careless : Declarations K := withRules kernel (kernel.rules ++ forgetting)

theorem careless_eq : Careless.language = .ok ⟨families, careless⟩ :=
  ParametricDeclarations.language_of_block (by kernel_reflexivity : ParametricDeclarations.assembledBlock []
    Careless.module = .ok Careless.block) (by kernel_reflexivity)

/-- That every formula is a theorem. -/
def everything : List (Scheme K ParametricDecode.Rule) :=
  (read_page% Everything.block : Declarations K).rules.drop careless.rules.length

theorem everything_eq : Everything.language = .ok ⟨families, withRules kernel (careless.rules ++ everything)⟩ :=
  ParametricDeclarations.language_of_block (by kernel_reflexivity : ParametricDeclarations.assembledBlock []
    Everything.module = .ok Everything.block) (by kernel_reflexivity)

/-! ## The lemmas and their derivations -/

/-- The inferences of the kernel's page as a table. -/
def kernelInferences : DefinitionCode := ⟨table.formers, table.operations, clauses, clauses.length⟩

theorem kernelInferences_eq : textTable formers (found kernel) = kernelInferences := by kernel_reflexivity

/-- The example in numbers. -/
def exampleClauses : List InferenceCode := evaluated% ((found (withRules kernel examples)).map (codeProved formers))

/-- What the kernel does with it: it opens the definition, and it proves the formula from the assumption. -/
def exampleDerivations : List CodedDerivations.Derivation :=
  evaluated% (exampleClauses.map fun c => (derivation? kernelInferences guide 6 40000 c).getD (.hypothesis 0))

theorem exampleClauses_eq : (found (withRules kernel examples)).map (codeProved formers) = exampleClauses := by
  kernel_reflexivity

theorem example_derived : allDerived kernelInferences exampleClauses exampleDerivations = true := by
  kernel_reflexivity

theorem example_accepted : (readings (withRules kernel examples)).isOk = true := by kernel_reflexivity

/-- The careless inference in numbers. -/
def forgettingClause : InferenceCode :=
  evaluated% (((found careless)[54]?.map (codeProved formers)).getD ⟨0, [], [], .idx 0⟩)

/-- The inferences of the careless page as a table. -/
def carelessInferences : DefinitionCode :=
  ⟨table.formers, table.operations, clauses ++ [forgettingClause], (clauses ++ [forgettingClause]).length⟩

/-- The lemma in numbers. -/
def everythingClauses : List InferenceCode :=
  evaluated% ((found (withRules kernel everything)).map (codeProved formers))

/-- Its derivation: the formula is assumed, and the assumption is its own proof. -/
def everythingDerivations : List CodedDerivations.Derivation :=
  evaluated% (everythingClauses.map fun c => (derivation? carelessInferences guide 6 40000 c).getD (.hypothesis 0))

theorem careless_accepted : (readings careless).isOk = true := by kernel_reflexivity

theorem carelessClauses_eq : (found careless).map (codeProved formers) = clauses ++ [forgettingClause] := by
  kernel_reflexivity

theorem carelessInferences_eq : textTable formers (found careless) = carelessInferences := by kernel_reflexivity

theorem everythingClauses_eq : (found (withRules kernel everything)).map (codeProved formers) = everythingClauses := by
  kernel_reflexivity

theorem everything_derived : allDerived carelessInferences everythingClauses everythingDerivations = true := by
  kernel_reflexivity

theorem everything_accepted : (readings (withRules kernel everything)).isOk = true := by kernel_reflexivity

theorem kernel_fits : fits kernel = true := by kernel_reflexivity
theorem example_fits : fits (withRules kernel examples) = true := by kernel_reflexivity
theorem careless_fits : fits careless = true := by kernel_reflexivity
theorem everything_fits : fits (withRules kernel everything) = true := by kernel_reflexivity

/-! ## Two operations -/

section Operations
variable {U : Type} {F : Frame (Constructor.signature Terms U)} {Γ : List (Ty K U)}

def ImpAt (υ : Parameter [] → Ty K U) (p q : T F Γ prop) : T F Γ prop :=
  .op (.inl ⟨.declared ⟨.inl (2 : Fin 10), υ⟩, rfl⟩) (.cons p (.cons q .nil))
def PLamAt (υ : Parameter [] → Ty K U) (p : T F Γ prop) (d : T F (proofs :: Γ) proofs) : T F Γ proofs :=
  .op (.inl ⟨.declared ⟨.inl (6 : Fin 10), υ⟩, rfl⟩)
    (show Args (ParametricSource.ParameterTerms Terms F) [([], prop), ([proofs], proofs)] Γ from .cons p (.cons d .nil))

/-- `p -> q`. -/
abbrev Imp (p q : T F Γ prop) : T F Γ prop := ImpAt noSorts p q
/-- `assume h : p. d`. -/
abbrev PLam (p : T F Γ prop) (d : T F (proofs :: Γ) proofs) : T F Γ proofs := PLamAt noSorts p d

theorem Imp_eq (τ : Parameter [] → Ty K U) {p p' q q' : T F Γ prop} (hp : p = p') (hq : q = q') :
    ImpAt τ p q = Imp p' q' := by
  rw [sorts_none τ, hp, hq]

theorem PLam_eq (τ : Parameter [] → Ty K U) {p p' : T F Γ prop} {d d' : T F (proofs :: Γ) proofs} (hp : p = p')
    (hd : d = d') : PLamAt τ p d = PLam p' d' := by
  rw [sorts_none τ, hp, hd]
end Operations

/-! ## The two lemmas at chosen terms -/

/-- From `stands(Q, (P -> P))` follows `checks((assume h : P. h), Q)`. -/
def unfolded : Reading (withRules kernel examples) :=
  let E := scope (names := []) [("P", prop), ("Q", prop)]
  let P : T (unknowns E) [] prop := .op (.inr (.mk (0 : Fin 2))) .nil
  let Q : T (unknowns E) [] prop := .op (.inr (.mk (1 : Fin 2))) .nil
  .mk [] E ([premise [] (stands Q (Imp P P))], checks (PLam P (.var .zero)) Q)

theorem unfolded_found : (found (withRules kernel examples))[0]? = some unfolded := by kernel_reflexivity

/-- `theorem(p)`, for every `p`. -/
def everyFormula : Reading (withRules kernel everything) :=
  let E := scope (names := []) [("p", prop)]
  let p : T (unknowns E) [] prop := .op (.inr (.mk (0 : Fin 1))) .nil
  .mk [] E ([], «theorem» p)

theorem everyFormula_found : (found (withRules kernel everything))[0]? = some everyFormula := by kernel_reflexivity

section
variable {V : Type} [DecidableEq V] {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty K V)}
  {C : GuardedPremises.Interpretation B} {D : Query Judged B → Prop} (hs : Facts Judged B Ω)

theorem unfolded_use (holds : unfolded.Holds B C D) (P Q : T B Ω prop) (known : D ⟨Ω, hs, stands Q (Imp P P)⟩) :
    D ⟨Ω, hs, checks (PLam P (.var .zero)) Q⟩ := by
  let σ : Parameter [] → Ty K V := noSorts
  refine (conclusion_strict σ _ hs _ ?_).mp (holds Ω σ (two (kernel! P) (kernel! Q)) hs
    (forall_one.mpr ((premise_strict σ _ hs _ ?_).mpr known)))
  · exact .trans (by kernel_rfl) (checks_eq (image σ [] [] rfl)
      (PLam_eq (image σ [] [] rfl) (written_eq P) (rfl : Term.var .zero = _)) (written_eq Q))
  · exact .trans (by kernel_rfl) (query (writtenHyps_eq hs) (stands_eq (image σ ["A"] [prop] rfl) (written_eq Q)
      (Imp_eq (image σ [] [] rfl) (written_eq P) (written_eq P))))

theorem everyFormula_use (holds : everyFormula.Holds B C D) (p : T B Ω prop) : D ⟨Ω, hs, «theorem» p⟩ := by
  let σ : Parameter [] → Ty K V := noSorts
  refine (conclusion_strict σ _ hs _ ?_).mp (holds Ω σ (one (kernel! p)) hs (forall_nil.mpr trivial))
  exact .trans (by kernel_rfl) (theorem_eq (image σ [] [] rfl) (written_eq p))
end

/-! ## A small file -/

/-- `P` is a constant of the sort `Prop`, and `Q` is defined as `P -> P`. -/
def small : Declared where
  constants := ⟨Bool, fun _ => Empty, fun _ => MegalodonLogicSource.prop⟩
  Definition := Unit
  name _ := true
  value _ :=
    let P := (⟨Bool, fun _ => Empty, fun _ => MegalodonLogicSource.prop⟩ : Constants MegalodonLogicSource.H).constant
      (MegalodonLogicSource.Terms []) (Γ := []) false (fun e => e.elim)
    MegalodonLogicSource.Imp P P
  Known := Empty
  Parameters := fun e => e.elim
  formula := fun e => e.elim

section
variable {V : Type} [DecidableEq V]

/-- `P` and `Q` in the logic. -/
abbrev smallP : MegalodonLogicSource.T (small.frame V) [] MegalodonLogicSource.prop :=
  small.constants.constant (MegalodonLogicSource.Terms []) false (fun e => e.elim)
abbrev smallQ : MegalodonLogicSource.T (small.frame V) [] MegalodonLogicSource.prop :=
  small.constants.constant (MegalodonLogicSource.Terms []) true (fun e => e.elim)

/-- A constant without sort parameters. -/
def atSort (c : Bool) (τ : Empty → Ty K V) : T (small.kernelFrame V) [] prop :=
  kernel! Declared.constant (F := small) (V := V) c τ

omit [DecidableEq V] in
theorem atSort_eq (c : Bool) (τ : Empty → Ty K V) : atSort c τ = atSort c (fun e => e.elim) :=
  congrArg (atSort c) (funext fun e => e.elim)

/-- `P` and `Q` for the kernel. -/
abbrev kernelP : T (small.kernelFrame V) [] prop :=
  kernel! Declared.constant (F := small) (V := V) false (fun e => e.elim)
abbrev kernelQ : T (small.kernelFrame V) [] prop :=
  kernel! Declared.constant (F := small) (V := V) true (fun e => e.elim)

/-- The proof of `Q`: `assume h : P. h`. -/
def smallProof : T (small.kernelFrame V) [] proofs := PLam kernelP (.var .zero)

omit [DecidableEq V] in
theorem read_Q : Declared.read Ty.param (smallQ (V := V)) = kernelQ :=
  .trans (by kernel_rfl) (atSort_eq (V := V) true fun e =>
    ((Empty.elim e : Ty MegalodonLogicSource.H V).weaken extends_logic).subst Ty.param)

theorem small_line (C : GuardedPremises.Interpretation (small.kernelFrame V)) :
    DerivesWith (reconstructed kernel) (small.kernelFrame V) C (EqualityLaw ⊔ Lines (small.Told V))
      ⟨[], [], stands kernelQ (Imp kernelP kernelP)⟩ := by
  have line := derivesWith_line (reconstructed kernel) C (I := EqualityLaw)
    (Declared.Told.definition (F := small) (V := V) () (fun e => e.elim))
  refine cast (congrArg (fun j => DerivesWith (reconstructed kernel) (small.kernelFrame V) C
    (EqualityLaw ⊔ Lines (small.Told V)) ⟨[], [], j⟩) ?_) line
  let τ : Empty → Ty K V :=
    fun e => ((Empty.elim e : Ty MegalodonLogicSource.H Empty).weaken extends_logic).subst (fun e => e.elim)
  refine .trans (by kernel_rfl) (congrArg (stands kernelQ) (Imp_eq
    (fun x => ((MegalodonLogicSource.sortsAt [] [] rfl x).weaken extends_logic).subst fun e : Empty => e.elim)
    (atSort_eq (V := V) false τ) (atSort_eq (V := V) false τ)))

set_option smartUnfolding false in
/-- **The kernel's page checks the proof of `Q`**: it opens the definition and proves `P -> P`. -/
theorem small_checked (C : GuardedPremises.Interpretation (small.kernelFrame V)) :
    DerivesWith (reconstructed kernel) (small.kernelFrame V) C (EqualityLaw ⊔ Lines (small.Told V))
      ⟨[], [], checks smallProof (Declared.read Ty.param smallQ)⟩ := by
  rw [read_Q]
  exact unfolded_use [] (lemma_holds (k := kernel) (readings_found kernel_accepted) (readings_found example_accepted)
    (lemmas_derived kernelInferences_eq exampleClauses_eq example_derived) kernel_fits example_fits C
      (lines_stable (small.Told V)) (List.mem_of_getElem? unfolded_found)) kernelP kernelQ (small_line C)

/-- So the logic derives `Q` from the definition of `Q`. -/
theorem small_proved (C : GuardedPremises.Interpretation (small.frame V)) :
    DerivesWith (reconstructed MegalodonLogicSource.signature) (small.frame V) C (EqualityLaw ⊔ Lines (small.Says V))
      ⟨[], [], MegalodonLogicSource.«theorem» smallQ⟩ := by
  obtain ⟨C'⟩ := exists_interpretation (small.kernelFrame V)
  exact Declared.theorem_of_checked C smallQ smallProof (small_checked C')
end

/-! ## Nothing is proved without a file -/

/-- A file that declares nothing. -/
def noFile : Declared where
  constants := ⟨Empty, fun c => c.elim, fun c => c.elim⟩
  Definition := Empty
  name := fun d => d.elim
  value := fun d => d.elim
  Known := Empty
  Parameters := fun k => k.elim
  formula := fun k => k.elim

section
variable {d : Nat}

/-- `forall p, p`. -/
abbrev falsum : MegalodonLogicSource.T (noFile.frame (MegalodonLogicSource.Params d)) [] MegalodonLogicSource.prop :=
  MegalodonLogicSource.All (a := MegalodonLogicSource.prop) (.var .zero)

/-- The logic does not derive `forall p, p` from it. -/
theorem falsum_not_proved (C : GuardedPremises.Interpretation (noFile.frame (MegalodonLogicSource.Params d))) :
    ¬ DerivesWith (reconstructed MegalodonLogicSource.signature) (noFile.frame (MegalodonLogicSource.Params d)) C
      (EqualityLaw ⊔ Lines (noFile.Says _)) ⟨[], [], MegalodonLogicSource.«theorem» falsum⟩ := by
  intro derived
  obtain ⟨C'⟩ := exists_interpretation (MegalodonLogicSource.frame {} d)
  have moved := derivesWith_read Declared.logic_fits C C' (fun n => n.1.elim) (A' := fun _ => False)
    (by rintro _ (⟨n, _⟩ | ⟨k, _⟩) <;> [exact n.elim; exact k.elim]) derived
  have less : (EqualityLaw ⊔ Lines fun _ => False : FamilyFormation.Instances _ _) ≤
      EqualityLaw ⊔ MegalodonLogicSource.Stored {} d := by
    refine sup_le_sup le_rfl ?_
    rintro _ _ ⟨hs, no⟩
    exact no.elim
  exact MegalodonLogicSource.falsum_not_derived C' (DerivesWith.mono _ _ _ less (kernel! moved))

/-- **The kernel's page is consistent**: told of nothing, it accepts no proof of `forall p, p`. -/
theorem nothing_checked (C : GuardedPremises.Interpretation (noFile.kernelFrame (MegalodonLogicSource.Params d)))
    (proof : T (noFile.kernelFrame (MegalodonLogicSource.Params d)) [] proofs) :
    ¬ DerivesWith (reconstructed kernel) (noFile.kernelFrame (MegalodonLogicSource.Params d)) C
      (EqualityLaw ⊔ Lines (noFile.Told _)) ⟨[], [], checks proof (Declared.read Ty.param falsum)⟩ := by
  intro checked
  obtain ⟨C'⟩ := exists_interpretation (noFile.frame (MegalodonLogicSource.Params d))
  exact falsum_not_proved C' (Declared.theorem_of_checked C' falsum proof checked)
end

/-! ## A careless kernel -/

set_option smartUnfolding false in
/-- **A kernel that forgets what was assumed derives every formula**: `assume h : p. h` proves `p`. -/
theorem careless_derives {V : Type} [DecidableEq V] {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty K V)}
    (C : GuardedPremises.Interpretation B) (told : Query Judged B → Prop) (hs : Facts Judged B Ω) (p : T B Ω prop) :
    Answers careless C told ⟨Ω, hs, «theorem» p⟩ :=
  everyFormula_use hs (lemma_holds (k := careless) (readings_found careless_accepted)
    (readings_found everything_accepted) (lemmas_derived carelessInferences_eq everythingClauses_eq everything_derived)
      careless_fits everything_fits C (told_stable told) (List.mem_of_getElem? everyFormula_found)) p

/-- If the inference had a derivation, all inferences of the careless page would have one. -/
theorem careless_passes {p : CodedDerivations.Derivation} (passes : derivesClause table forgettingClause p = true) :
    ∀ r ∈ found careless, ∃ p, derivesClause table (codeProved (d := careless) formers r) p = true := by
  intro r mem
  rcases List.mem_append.mp ((congrArg (codeProved (d := careless) formers r ∈ ·) carelessClauses_eq).mp
    (List.mem_map_of_mem mem)) with there | there
  · exact derived_of_allDerived all_derived _ there
  · exact ⟨p, (congrArg (fun c => derivesClause table c p) (List.mem_singleton.mp there)).trans passes⟩

set_option smartUnfolding false in
/-- **This inference has no derivation** from what the judgments mean, whatever derivation is offered. -/
theorem forgetting_underivable (p : CodedDerivations.Derivation) : derivesClause table forgettingClause p = false := by
  refine Bool.eq_false_iff.mpr fun passes => ?_
  obtain ⟨C⟩ := exists_interpretation (noFile.kernelFrame (MegalodonLogicSource.Params 0))
  obtain ⟨C'⟩ := exists_interpretation (noFile.frame (MegalodonLogicSource.Params 0))
  have answered : Answers (withRules kernel (kernel.rules ++ forgetting)) C (fun _ => False)
      ⟨[], [], «theorem» (Declared.read Ty.param falsum)⟩ := careless_derives C (fun _ => False) [] _
  exact falsum_not_proved C' (Declared.theorem_of_follows C' falsum
    ((kernel_sound.change (rules' := kernel.rules ++ forgetting) careless_accepted (careless_passes passes)).follows
      (fun _ no => no.elim) answered))

end Mettapedia.Validation.Megalodon.KernelPage
