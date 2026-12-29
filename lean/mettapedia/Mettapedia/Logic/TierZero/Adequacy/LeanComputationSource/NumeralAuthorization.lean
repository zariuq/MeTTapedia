module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ReadbackCapabilities
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ReadbackDependencies
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ReadbackEntries
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Recognizing numeral authorization in a mixed library

The numeral rule requires a particular recursive two-constructor
family. Exclude that form under every specialization of the issued
schemes, without excluding unrelated inductive or quotient entries.
This condition is decided syntactically for ordinary declarations,
nonrecursive blocks and quotients.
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

open Mettapedia.GSLT.LanguageDef
open CoreReadback (Book)
open GuardedPremises (unit empty)

open Articles (scheme issued)
open UnseenValues (headSays saying sameHead declared atLevel forLevels operationOf secondOf
  saysOperation levelsOperation saysJudgment)
open HeadInstantiation (inContext openAt)
open ParametricSource (ParameterTerms)
open GuardedPremises (Local)

open ReadbackOrigins (Restriction header)

open ReadbackOrigins (Accounted Lifted Path Ends)
open ReadbackGuards (Without Avoids)
open ReadbackOwnerGuards (Requires primitive)

open EquationPermission (elimination)
open Elimination (block)
open InductiveAdmission (declaration)
open NumeralHeader (formAt)
open LevelTransport (publish)
open RecursorSubstitution (apply)
open ReadbackGuards (numberSource)
open UnseenValues (forAll)

namespace NumeralAuthorization

noncomputable section

variable {N : Type} {n : Nat} {Ω Δ : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {old : Library N} {h : T (Names N) Ω head} {S T₁ : T (Names N) Ω scheme}
    {e : T (Names N) Ω elimination}

/-- Syntactic exposure permits arbitrary raw level arguments. -/
inductive Opens : T (Names N) Ω scheme → T (Names N) Ω scheme → Prop where
  | here {H₁ : T (Names N) Ω scheme} : Opens H₁ H₁
  | level {body out l} : Opens (openAt body l) out → Opens (forLevels body) out

theorem origin (path : Path old hs h S) (rest : Opens S T₁) :
    ∃ a s, (a,s) ∈ old ∧ Opens (inContext Ω s) T₁ := by
  induction path with
  | start present => exact ⟨_,_,present,rest⟩
  | step _ _ ih => exact ih (.level rest)

def Excludes (S : Files.Says N) :=
  ∀ ⦃Ω : List (Ty H Empty)⦄ (e : T (Names N) Ω elimination),
    ¬ Opens (inContext Ω S) (formAt noSorts e)

def Terminal (S : T (Names N) Δ scheme) :=
  ∀ ⦃Ω : List (Ty H Empty)⦄ (δ : Local (Names N) Δ Ω) (e : T (Names N) Ω elimination),
    ¬ Opens (apply δ S) (formAt noSorts e)

theorem Terminal.rename (ok : Terminal S) (ρ : Ren (ParameterTerms Terms (Names N)) Ω Δ) :
    Terminal (rename ρ S) := by
  intro Γ δ mode
  unfold RecursorSubstitution.apply
  rw [bind_rename]
  exact ok _ mode

theorem Terminal.bindLevel {S : T (Names N) (level::Ω) scheme} (ok : Terminal S) :
    Terminal (forLevels S) := by
  intro Δ δ mode step
  cases step with
  | level h =>
    unfold openAt inst at h
    change Opens (bind _ (bind (S := ParameterTerms Terms (Names N)) (liftSub δ [level]) S)) _ at h
    rw [bind_comp] at h
    exact ok _ mode h

theorem Terminal.all {S : T (Names N) (params n) scheme} (ok : Terminal S) :
    Terminal (forAll (Γ := []) n S) := by
  induction n with
  | zero => exact ok
  | succ n ih => exact ih ok.bindLevel

theorem Terminal.publish {S : T (Names N) (params n) scheme} (ok : Terminal S) :
    Excludes (publish S) := by
  intro Ω mode
  have full := (ok.rename (LevelTransport.reverse n)).all
  unfold inContext
  rw [← bind_var_eq_rename]
  exact full _ mode

theorem ordinary (w : TermAt N Ω) (v : T (Names N) Ω UnseenValues.value) :
    Terminal (saying w v) := by
  intro Δ δ mode exposure
  cases exposure

theorem nonrecursive (l : T (Names N) Ω level) (e : T (Names N) Ω elimination)
    (b : T (Names N) Ω block) :
    Terminal (declaration l e (DeclaredFeatures.simpleAt noSorts) b) := by
  intro Δ δ mode exposure
  change Opens (declaration (apply δ l) (apply δ e) (DeclaredFeatures.simpleAt noSorts)
    (apply δ b)) _ at exposure
  generalize apply δ l = levelAt at exposure
  generalize apply δ e = modeAt at exposure
  cases exposure

theorem quotient (h : T (Names N) Ω head) (l : T (Names N) Ω level)
    (t : T (Names N) Ω QuotientAgreement.edition) :
    Terminal (QuotientMembers.quotientSchemeRaw h l t) := by
  intro Δ δ mode exposure
  cases exposure

def Absent (old : Library N) := ∀ a s, (a,s) ∈ old → Excludes s

theorem Absent.denied (absent : Absent old) (locals : Locals hs) :
    ¬ From (Issued old) ⟨Ω,hs,headSays h (formAt noSorts e)⟩ := by
  intro seen
  rcases ReadbackOrigins.reached seen locals rfl with ⟨_,_,eq,p⟩ | ⟨_,bad⟩
  · cases eq
    obtain ⟨a,s,here,opened⟩ := origin p .here
    exact absent _ _ here e opened
  · cases bad

theorem covers : Focus.Covers (judgment% "numerals") NumeralHeader.sites [] (fun _ => false) :=
  ⟨by kernel_reflexivity,by simp⟩

/-- Every arithmetic family has a single visible source: the form with
the specified zero and successor constructors. -/
def Owner (old : Library N) (q : Query Judged (Names N)) :=
  Locals q.hypotheses → ReadbackGuards.Tagged numberSource q.conclusion →
  ∃ h e, q.conclusion = NumeralHeader.conclusionAt noSorts h ∧
    From (Issued old) ⟨q.context,q.hypotheses,headSays h (formAt noSorts e)⟩

theorem owner {q : Query Judged (Names N)} (seen : From (Issued old) q) : Owner old q := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  have steps : ∀ r ∈ part (found logicText) NumeralHeader.sites,
      r.Holds (Names N) C (fun q => From (Issued old) q ∧ Owner old q) := by
    rw [Introductions.selected NumeralHeader.read (by kernel_reflexivity) C]
    simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq]
    intro Γ σ θ facts
    exact (NumeralHeader.use facts σ θ).mpr (fun h => ⟨NumeralHeader.derive h.1,
      fun _ _ => ⟨_,_,rfl,h.1⟩⟩)
  have clear : ∀ q : Query Judged (Names N),
      q.conclusion.head.index ≠ .inl (judgment% "numerals") → Owner old q := by
    rintro q diff _ ⟨i,eq,hit⟩
    exact (diff (eq.trans (congrArg Sum.inl (Fin.ext (List.mem_singleton.mp hit))))).elim
  have closed := covers.closed (D := From (Issued old)) (E := Owner old) C
    (pageOf logicText).derivesBy_closed
    (fun mem ctx tag => (ReadbackGuards.assumptions (by kernel_reflexivity) (ctx _ mem) tag).elim)
    clear (by simp) steps
  refine (seen _ closed ?_).2
  intro ps goal law all
  refine ⟨(pageOf logicText).derivesBy_holds _ _ law (fun a mem => (all a mem).1),clear goal ?_⟩
  rcases law with test | line
  · cases test; nofun
  · cases line with
    | line _ hit => obtain ⟨_,_,rfl⟩ := hit; nofun

/-- The arithmetic declaration may occupy any position. Other lines
may use its constants and may have their own universe parameters. -/
def Recognized (i : N) (old : Library N) :=
  ∀ a s, (a,s) ∈ old →
    (a = i ∧ ∃ k : T (Names N) [] elimination, s = formAt noSorts k) ∨ Excludes s

variable {i : N}

theorem Recognized.path (only : Recognized i old) (path : Path old hs h S)
    (visible : Opens S (formAt noSorts e)) :
    h = NumeralHeader.named i ∧ S = formAt noSorts e := by
  induction path with
  | start present =>
    rcases only _ _ present with ⟨rfl,k,rfl⟩ | fails
    · change Opens (formAt noSorts (rename (S := ParameterTerms Terms (Names N))
        (fun _ (v : Var [] _) => nomatch v) k)) (formAt noSorts e) at visible
      cases visible
      exact ⟨rfl,rfl⟩
    · exact (fails e visible).elim
  | step _ _ ih => cases (ih (.level visible)).2

theorem Recognized.authorized (only : Recognized i old) (locals : Locals hs)
    (seen : From (Issued old) ⟨Ω,hs,headSays h (formAt noSorts e)⟩) :
    h = NumeralHeader.named i := by
  rcases ReadbackOrigins.reached seen locals rfl with ⟨_,_,eq,p⟩ | ⟨_,bad⟩
  · cases eq; exact (only.path p .here).1
  · cases bad

theorem arguments {a b c x y z : TermAt N Ω} {k : T (Names N) Ω head}
    (eq : NumericReading.numeralsAt noSorts h a b c = NumericReading.numeralsAt noSorts k x y z) :
    h = k ∧ a = x ∧ b = y ∧ c = z := by
  cases eq
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem Recognized.resolve (only : Recognized i old) (locals : Locals hs)
    {t z s : TermAt N Ω}
    (seen : From (Issued old) ⟨Ω,hs,NumericReading.numeralsAt noSorts h t z s⟩) :
    h = NumeralHeader.named i ∧ NumericReading.numeralsAt noSorts h t z s =
      NumeralHeader.conclusionAt noSorts h := by
  have tag : ReadbackGuards.Tagged numberSource (NumericReading.numeralsAt noSorts h t z s) :=
    ⟨judgment% "numerals",rfl,List.mem_cons_self⟩
  obtain ⟨k,b,eq,line⟩ := owner seen locals tag
  change NumericReading.numeralsAt noSorts h t z s = NumeralHeader.conclusionAt noSorts k at eq
  have idHead : h = k := (arguments eq).1
  subst k
  exact ⟨only.authorized locals line,eq⟩

theorem Absent.source (absent : Absent old) : Without numberSource old := by
  intro Γ facts j locals seen tag
  obtain ⟨_,_,_,line⟩ := owner seen locals tag
  exact absent.denied locals line

theorem Absent.unavailable (absent : Absent old) : Without ReadbackGuards.numeric old :=
  ReadbackGuards.no_numbers absent.source

theorem present (k : T (Names N) Ω elimination) :
    ¬ Terminal (formAt noSorts k) := by
  intro misses
  apply misses (fun _ x => .var x) k
  unfold RecursorSubstitution.apply
  rw [bind_id]
  exact .here

end
end NumeralAuthorization
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
