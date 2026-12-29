module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LiteralBoundary
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Value semantics for noncanonical and open numerals

A sequence of binary digits may have leading zeroes, or end in a
term other than a digit. In the latter case its value depends on a
valuation of the remaining terms. Every arithmetic judgment can be
specialized at every valuation and returned to canonical spelling.
A definite numeral is exactly one whose value is independent of
the valuation.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level head sameLevel sortAt zeroAt convert prop)
open FieldIndices (Scope)
open Elimination (inside bindsAt under)
open Mettapedia.Languages.Lean
open GuardedPremises (Query Facts)
open Ordinary (From params context)
open CodedDerivations
open Spec (Expr LocalDecl Revision LocalTyLookup LocalValLookup)
open Lean4Lean (VLevel)
open Files (Names Issued)
open DeclarationOrder (Library)
open ContextualAssumptions (Locals letFacts)
open SelectedSpine (TermAt)
open ScopeReflection (Separates Slots)
open AppliedFamily (field appAt)
open ContainerInstance (substitute)
open ReadbackScope (Reads)
open OpenContributions (Extension)
open _root_.Lean (Name DefinitionSafety)


open scoped UnseenValues
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

open SelectedSpine (Answer Host)
open CoreReadback (Book)
open MixedAnswers (Compared)

open Mettapedia.GSLT.LanguageDef
open NumericReading (numeralAt numeralsAt)
open Arithmetic (digits numeral evenTerm zeroTerm)
open UnseenValues (convertAt)
open Spec.NatLitArith (litE natE)

open Arithmetic (Rest Digits Statement Operation written_spelled written_numeral)
open Spec.NatLitArith (NatOp)
open Spec.Revision.LiteralFunctions (Laws call)
open NumericReading (appliedAt computesAt)

namespace DigitInterpretation

noncomputable section

variable {N : Type} {U : Nat} {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {env : Scope (Names N) Ω} {Γ : List LocalDecl} (M : Places N)
    {old : Library N} {owner : T (Names N) Ω head} {d a b : T (Names N) Ω digits}
    {i : Nat} {t : Revision.Theory} {s : DefinitionSafety}

abbrev Atoms (N : Type) (Ω : List (Ty H Empty)) := Rest (Names N) Ω

def parse (d : T (Names N) Ω digits) : Digits (Atoms N Ω) :=
  Classical.choose (Arithmetic.exists_spelled noParameters M d)

def evaluate (ρ : Atoms N Ω → Nat) (d : T (Names N) Ω digits) : Nat :=
  (parse M d).value ρ

theorem spell (d : T (Names N) Ω digits) : (parse M d).spelled = d :=
  Classical.choose_spec (Arithmetic.exists_spelled noParameters M d)

theorem parse_spelled (x : Digits (Atoms N Ω)) : parse M x.spelled = x :=
  Arithmetic.spelled_injective (spell M _)

theorem valuation_iff : Arithmetic.Written d i ↔ ∀ ρ, evaluate M ρ d = i := by
  rw [← spell M d,written_spelled]
  simp only [evaluate,parse_spelled]
  exact ⟨fun h => h.value_eq,Digits.writes_of_value⟩

theorem canonical (ρ : Atoms N Ω → Nat) (i : Nat) :
    evaluate M ρ (numeral i) = i := (valuation_iff M).mp (written_numeral _) _

theorem padded (ρ : Atoms N Ω → Nat) : evaluate M ρ (evenTerm zeroTerm) = 0 :=
  (valuation_iff M).mp Arithmetic.even_zero_term.1 _

theorem atom (ρ : Atoms N Ω → Nat) (x : Atoms N Ω) :
    evaluate M ρ x.term = ρ x := by
  exact congrArg (Digits.value ρ) (parse_spelled M (.other x))

include M in
theorem indeterminate (x : Atoms N Ω) :
    ¬ ∃ i, Arithmetic.Written x.term i := by
  rintro ⟨i,ok⟩
  have zero := (valuation_iff M).mp ok (fun _ => 0)
  have one := (valuation_iff M).mp ok (fun _ => 1)
  rw [atom] at zero one
  exact Nat.zero_ne_one (zero.trans one.symm)

variable (locals : Locals hs) (ρ : Atoms N Ω → Nat)

include locals

theorem arithmetic (q : Statement (T (Names N) Ω digits))
    (seen : From (Issued old) ⟨Ω,hs,q.judgment⟩) :
    (q.map (evaluate M ρ)).Holds := by
  obtain ⟨claim,rfl⟩ := Arithmetic.exists_map (Arithmetic.exists_spelled noParameters M) q
  obtain ⟨C⟩ := exists_interpretation (Names N)
  have steps := (Arithmetic.derives_iff noParameters M C
    (Arithmetic.quiet_lines (NumericConversion.published (old := old)))
    (NumericConversion.localFacts locals) claim).mp ((Ordinary.from_iff C _).mp seen)
  rw [Arithmetic.map_map,show evaluate M ρ ∘ Digits.spelled = Digits.value ρ by
    funext x; simp only [Function.comp_apply,evaluate,parse_spelled]]
  exact Arithmetic.holds_of_derived ρ steps

theorem specialize (q : Statement (T (Names N) Ω digits))
    (seen : From (Issued old) ⟨Ω,hs,q.judgment⟩) :
    From (Issued old) ⟨Ω,hs,((q.map (evaluate M ρ)).map numeral).judgment⟩ := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  exact (Ordinary.from_iff C _).mpr
    (Arithmetic.derives_of_holds noParameters M C hs (arithmetic M locals ρ q seen))

theorem interpreted (visible : NumericImport.Installed t)
    (ok : NumericImport.Family old env hs owner) (d : T (Names N) Ω digits) :
    From (Issued old) ⟨Ω,hs,convert (numeralAt noSorts owner d) (numeralAt noSorts owner d)
      (NumericImport.natural env)⟩ ∧
    Compared old env hs (litE (evaluate M ρ d)) (litE (evaluate M ρ d)) natE ∧
    Revision.Derives t U s Γ (litE (evaluate M ρ d)) (litE (evaluate M ρ d)) natE := by
  refine ⟨LiteralBoundary.typed M locals ok _,?_,visible.basis.numeral _⟩
  exact ⟨_,_,_,ok.spelling _,ok.spelling _,rfl,LiteralBoundary.typed M locals ok _⟩

theorem next (visible : NumericImport.Installed t)
    (ok : NumericImport.Family old env hs owner)
    (ask : From (Issued old) ⟨Ω,hs,(Statement.next a b).judgment⟩) :
    From (Issued old) ⟨Ω,hs,convert (numeralAt noSorts owner b)
      (appAt noSorts (NumericImport.successor env) (numeralAt noSorts owner a)) (NumericImport.natural env)⟩ ∧
    Compared old env hs (litE (evaluate M ρ b)) (Spec.natLitToConstructor (evaluate M ρ a + 1)) natE ∧
    Revision.Derives t U s Γ (litE (evaluate M ρ b)) (Spec.natLitToConstructor (evaluate M ρ a + 1)) natE := by
  have value : evaluate M ρ b = evaluate M ρ a + 1 := arithmetic M locals ρ (.next a b) ask
  rw [value]
  exact ⟨(NumeralSteps.expose (ok.natural_numbers M locals)).2 _ _ ask,
    NaturalSession.both M locals ok visible _⟩

theorem computation {op : NatOp} {o : Operation} {f : Expr} {fn : TermAt N Ω}
    (visible : NumericImport.Installed t) (ok : NumericImport.Family old env hs owner)
    (mapped : env.write f = some fn) (which : NumericAnswers.Numeric op o) (valid : Laws t U s Γ op f)
    (law : From (Issued old) ⟨Ω,hs,computesAt noSorts owner o.term fn⟩)
    (result : From (Issued old) ⟨Ω,hs,(Statement.gives o a b d).judgment⟩) :
    From (Issued old) ⟨Ω,hs,convert (appliedAt noSorts owner fn a b)
      (numeralAt noSorts owner d) (NumericImport.natural env)⟩ ∧
    Compared old env hs (call f (evaluate M ρ a) (evaluate M ρ b)) (litE (evaluate M ρ d)) natE ∧
    Revision.Derives t U s Γ (call f (evaluate M ρ a) (evaluate M ρ b)) (litE (evaluate M ρ d)) natE := by
  have family := ok.natural_numbers M locals
  have act := NumericReading.conversion family law result
  have normalized := NumericReading.conversion family law
    (specialize M locals ρ (.gives o a b d) result)
  have eq : evaluate M ρ d = o.apply (evaluate M ρ a) (evaluate M ρ b) :=
    arithmetic M locals ρ (.gives o a b d) result
  refine ⟨act,⟨_,_,_,ok.call mapped _ _,ok.spelling _,rfl,normalized⟩,?_⟩
  rw [eq]
  have derived := valid.eval visible.basis (evaluate M ρ a) (evaluate M ρ b)
  cases which <;> exact derived

end
end DigitInterpretation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
