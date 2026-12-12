module

public import Mettapedia.GSLT.LanguageDef.DependentSignatures.Receipts
public import Mettapedia.GSLT.Compilation.OSLFReferenceOnTheStep
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.PatternCodec
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.FormationSensitiveElaboration

/-!
# Hosting checked dependent steps on Transform

The one-rule Transform reference host reads a finite frontier. Here the
frontier is computed by validating supplied proof data for typed schemata,
substitution and conversion. Each accepted receipt contributes its computed
target only at its own source. A complete finite derivation uses finitely
many receipts. No bound on proof search is needed for that existential claim.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.DependentSignatures.Hosting
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Presentation
open Mettapedia.GSLT.Compilation.OSLFReferenceOnTheStep
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.ComputedConditions
open RuleSyntax.Machines (rowState ReadsBag)

variable {State Cert : Type} [DecidableEq State]

def frontier (check : Cert → Option (State × State)) (receipts : List Cert) (start : State) : List State :=
  receipts.filterMap fun receipt => do
    let (x,y) ← check receipt
    if start = x then return y else none

theorem mem_frontier (check : Cert → Option (State × State)) (receipts : List Cert) (x y : State) :
    y ∈ frontier check receipts x ↔ ∃ c ∈ receipts, check c = some (x,y) := by
  simp only [frontier, List.mem_filterMap]
  constructor
  · rintro ⟨c, mem, ok⟩
    cases h : check c with
    | none => simp [h] at ok
    | some p =>
      obtain ⟨a,b⟩ := p
      by_cases same : x = a
      · subst a; simp [h] at ok; subst b; exact ⟨c,mem,h⟩
      · simp [h,same] at ok
  · rintro ⟨c,mem,ok⟩
    exact ⟨c,mem,by simp [ok]⟩

/-- The transition system justified by one finite receipt list. -/
def listed (check : Cert → Option (State × State)) (receipts : List Cert) : GSLT :=
  equalityGSLT State (fun x y => ∃ c ∈ receipts, check c = some (x,y))

omit [DecidableEq State] in
private theorem extend_path (check : Cert → Option (State × State)) {small large : List Cert}
    (included : small ⊆ large) {x y : State} (p : (listed check small).MultiStep x y) :
    (listed check large).MultiStep x y := by
  refine @GSLT.MultiStep.rec (listed check small) (fun a b _ => (listed check large).MultiStep a b)
    (fun t => @GSLT.MultiStep.refl (listed check large) t) ?_ x y p
  intro first middle last step _ ih
  obtain ⟨c,member,ok⟩ := step
  exact .step ⟨c,included member,ok⟩ ih

/-- A sound and certificate-complete step check admits precisely the
source's finite paths when the finite receipt list ranges freely. -/
theorem finite_receipts {S : GSLT} (check : Cert → Option (S.Term × S.Term))
    (exactly : ∀ x y, S.Step x y ↔ ∃ c, check c = some (x,y)) (s t : S.Term) :
    S.MultiStep s t ↔ ∃ receipts, (listed check receipts).MultiStep s t := by
  constructor
  · intro path
    induction path with
    | refl => exact ⟨[],.refl _⟩
    | step edge _ ih =>
      obtain ⟨c,h⟩ := (exactly _ _).mp edge
      obtain ⟨cs,tail⟩ := ih
      refine ⟨c::cs, .step ⟨c,.head _,h⟩ ?_⟩
      exact extend_path check (List.subset_cons_self _ _) tail
  · rintro ⟨cs,path⟩
    refine @GSLT.MultiStep.rec (listed check cs) (fun x y _ => S.MultiStep x y)
      (fun x => @GSLT.MultiStep.refl S x) ?_ s t path
    intro a b z edge _ ih
    obtain ⟨c,_,valid⟩ := edge
    exact @GSLT.MultiStep.step S a b z ((exactly a b).mpr ⟨c,valid⟩) ih

variable {H : Type} {n : Nat}

def termEncoding (headCodec : KernelAuthority.Checker.PartialCodec H Pattern) (n : Nat)
    (scalars : PatternCodec.ScalarCodecs := PatternCodec.existingScalars) : Encoding (Tm H n) where
  store term := patternEncoding.store (PatternCodec.WithScalars.encodeTm scalars headCodec term)
  read row := (patternEncoding.read row).bind (PatternCodec.WithScalars.decodeTm? scalars headCodec n)
  read_store term := by
    rw [patternEncoding.read_store]
    exact PatternCodec.WithScalars.decodeTm?_encodeTm scalars headCodec term

variable {R : Rules H} [DecidableEq H] [DecidableRel R.headTyping] [DecidablePred R.isUniverse]
variable [∀ u v w, Decidable (R.join u v w)] [DecidableRel R.cumulative] [DecidableRel R.headEq]
variable (D : StructuralConversionCode.RootDecoder R.computation) (E P : List (Schema H))
variable {Γ : Ctx H n} (A : Tm H n) (encoding : Encoding (Tm H n))

/-- Given a chosen rule and assignment, attempt to construct its certificates.
The proposal has no authority until the frontier checks it. -/
def propose (choices : FormationSensitiveElaboration.Choices H D.Code) (fuel : Nat)
    (index : Fin P.length) (σ : Sub H P[index].arity n) : Option (Receipts.Instance D P Γ) := do
  let s := P[index]
  let context ← FormationSensitiveElaboration.context R choices fuel Γ
  let atSlot (i : Fin s.arity) := FormationSensitiveElaboration.check R choices fuel Γ (σ i)
    (subst σ (Ctx.lookup s.telescope i))
  if present : ∀ i, (atSlot i).isSome then
    let conversion ← choices.conversion fuel (subst σ s.leftType) A
    return ⟨index, σ, ⟨context, fun i => (atSlot i).get (present i)⟩, conversion⟩
  else none

/-- One proposed root firing, with reflexive equation paths on both sides. -/
def rootMove {E P : List (Schema H)} {Γ : Ctx H n} (r : Receipts.Instance D P Γ) : Receipts.Move D E P Γ :=
  ⟨.refl (subst r.assignment P[r.index].left), r, .refl (subst r.assignment P[r.index].right)⟩

/-- At one step the actual executable Transform rule publishes the encoded
destination iff some checked receipt supplies a qualified source move. -/
theorem hosted_step_iff (formed : FormationSensitive.ContextFormation R Γ) (x y : Tm H n) :
    (modulo R {e | e ∈ E} {p | p ∈ P} Γ A).Step x y ↔
      ∃ receipts : List (Receipts.Move D E P Γ),
        encoding.store y ∈ Executable.successors
          (builtins encoding (frontier (Receipts.Move.endpoints D A) receipts)) [schema] (encoding.store x) := by
  rw [Receipts.move_iff D E P formed]
  constructor
  · rintro ⟨c,ok⟩
    refine ⟨[c], (mem_successors _ _ _ _).mpr ⟨y,?_,rfl⟩⟩
    exact (mem_frontier _ _ _ _).mpr ⟨c,.head _,ok⟩
  · rintro ⟨cs,h⟩
    obtain ⟨z,front,eq⟩ := (mem_successors _ _ _ _).mp h
    obtain rfl := encoding.injective eq
    obtain ⟨c,_,ok⟩ := (mem_frontier _ _ _ _).mp front
    exact ⟨c,ok⟩

/-- Executable finite-receipt frontiers host exactly the finite runs on the
typed fibre. Each receipt is rechecked; the finite list need not exhaust
the frontier for any state. -/
theorem hosted_reach_iff (eqs : ∀ s ∈ E, s.Qualified R) (rules : ∀ s ∈ P, s.Qualified R)
    (formed : Formed R Γ A) (x y : (fiber R {e | e ∈ E} {p | p ∈ P} Γ A).Term) :
    (fiber R {e | e ∈ E} {p | p ∈ P} Γ A).MultiStep x y ↔
      ∃ (receipts : List (Receipts.Move D E P Γ)) (final : _),
        (compiledStep encoding (frontier (Receipts.Move.endpoints D A) receipts)).MultiStep
          (rowState (encoding.store x.val)) final ∧ ReadsBag final {encoding.store y.val} := by
  refine (fiber_reach_iff R {e | e ∈ E} {p | p ∈ P} Γ A eqs rules formed x y).trans ?_
  obtain ⟨_,_,result⟩ := formed
  refine (finite_receipts (S := modulo R {e | e ∈ E} {p | p ∈ P} Γ A)
    (Receipts.Move.endpoints D A) (Receipts.move_iff D E P result.context A) x.val y.val).trans ?_
  apply exists_congr
  intro receipts
  exact reaches_iff (listed (Receipts.Move.endpoints D A) receipts) encoding
    (frontier (State := Tm H n) (Receipts.Move.endpoints D A) receipts)
    (mem_frontier (State := Tm H n) _ _) x.val y.val

end Mettapedia.GSLT.LanguageDef.DependentSignatures.Hosting
