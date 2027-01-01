module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.PatternAnswers
public import Mettapedia.GSLT.Dedukti.CaptureTelescopes

/-!
# Repeated functions in the answer of the Dedukti pattern judgment

The instantiated left side supplies the evidence for using the facts
of the pattern. All the captures use one substitution, including in
the telescope domains. A conflict at any position of two independent
occurrences excludes this typing. Nothing is inferred from failing
to find a conversion.
-/

@[expose] public section

set_option autoImplicit false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.PatternAnswers

open Mettapedia.GSLT
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Theory Value
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.LFTyping (Ctx)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.GSLT.Dedukti (Theory Conv RuleTypingLaws PatternFact)
open Mettapedia.GSLT.Dedukti.PatternConflict (Scoped)
open Mettapedia.GSLT.Dedukti.Captures
open CodedDerivations (AnswersWith)
open RuleValues

variable {V : Type} [DecidableEq V] {Γ : List (Ty K V)}
  {Θ θ : Theory} {fixed : String → Prop}
  (L : RuleTypingLaws Θ θ fixed) (bodies : Θ.ClosedBodies) (types : Θ.ClosedTypes)
  {C : GuardedPremises.Interpretation (names (V := V))}
  {p : TreeAt Γ expr} {q A : LF.Term} {F : PatternFact} {κ : Choice Γ} {Δ : Ctx}
  {d : Nat} (locals : ∀ s ∈ Γ, s = expr) (vs : List (TreeAt Γ expr))
  (answered : AnswersWith kernel C (TellsForRules Θ fixed)
    ⟨Γ, vs.map variableAt, patternAt p (instanceAt κ q) (instanceAt κ A) (factAt κ F)⟩)
  (positions : Variables κ d) (qs : LF.WellScoped d q) (ascope : LF.WellScoped d A)
  (fs : Scoped d F) (σ : Nat → LF.Term) (entries : L.Entries Δ)

include bodies types locals answered positions qs ascope fs entries

/-- Two sites can agree at their final bodies yet require incompatible
domains. Both domain lists here are those of the actual instantiated
types contributed by the answer. -/
theorem incompatible_positions {x a b u v : LF.Term} {ds es : List LF.Term}
    (one : (⟨0,x,a⟩ : Occurrence) ∈ occurrences 0 F)
    (two : (⟨0,x,b⟩ : Occurrence) ∈ occurrences 0 F)
    (first : Dedukti.inst σ a = product ds u) (second : Dedukti.inst σ b = product es v)
    (arity : ds.length = es.length) (conflict : ¬ List.Forall₂ (Conv θ) ds es)
    (B : LF.Term) : ¬ L.Ty Δ (Dedukti.inst σ q) B := by
  intro typed
  have claim := arbitrary_instance L bodies types locals vs answered positions qs ascope fs σ entries typed
  exact conflict (domains claim.2 one two first second arity).1

/-- After checking the instance and aligning the types of its
independent sites, the linear list of comparisons asks exactly for
a common value observable at the supplied arity. -/
theorem repeated_captures {B x : LF.Term} {a : Site} {rest : List Site} {k : Nat}
    (typed : L.Ty Δ (Dedukti.inst σ q) B)
    (aligned : ∀ site ∈ a :: rest, Aligned θ σ F x k site) :
    compares θ k a rest ↔ ∃ z, ∀ site ∈ a :: rest, Dedukti.ConvApplied θ k site.value z := by
  have claim := arbitrary_instance L bodies types locals vs answered positions qs ascope fs σ entries typed
  exact observation_iff claim.2 aligned

open Dedukti.Captures.Arguments (Capture)

/-- Each mixed comparison may use the current binders, omitting
any number of them from the arguments and reordering the rest.
The independent pairs still expose their own domains. -/
theorem scoped_captures {B x : LF.Term} {k : Nat} {a : Capture k} {rest : List (Capture k)}
    (conf : Mettapedia.Logic.Relation.Confluent (Dedukti.Step θ)) (head : θ.Headed)
    (typed : L.Ty Δ (Dedukti.inst σ q) B)
    (aligned : ∀ site ∈ a :: rest, Aligned θ σ F x k site.site) :
    Capture.scan θ a rest ↔ ∃ z, ∀ b ∈ a :: rest, Dedukti.ConvApplied θ k b.site.value z := by
  have layout : ∀ site ∈ a.site :: rest.map Capture.site, Aligned θ σ F x k site := by
    rw [← List.map_cons]
    simpa only [List.mem_map,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂] using aligned
  rw [Capture.scan_iff L.closed conf head,
    repeated_captures L bodies types locals vs answered positions qs ascope fs σ entries typed layout,
    ← List.map_cons]
  simp only [List.mem_map,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂]

end Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.PatternAnswers
