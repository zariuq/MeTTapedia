module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MemberSources
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecordOpening
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ReadbackSpine
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Recovering constructor ordinals from arbitrary source answers

The two position terms are initially unclassified. The skip and
selection proofs force both to be natural positions. The complete
row table then determines the exact family, constructor and type.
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

open ReadbackOrigins (Path tag reached)
open UnseenValues (const primitive defined)
open EquationPermission (elimination)
open Elimination (block)
open InductiveAdmission (declaration typeOfAt recursorAt)
open DeclaredFeatures (recTy)
open ConstructorLookup (pos)
open ConstructorMember (ctorName)
open RecursorConclusions (demand)
open QuotientMembers (member quotientSchemeRaw classSortAt quotHead classHead liftHead indHead
  quotType classType liftType indType)

open FieldIndices.Scope (position)
open ConstructorLookup (first following nth after seqTy Row tableOfRows chosen)
open ConstructorLookup.Written (Skip Pick)
open RecordSources (rows)
open Elimination (paramAt whereAt formerAt)

namespace MemberBounds

noncomputable section

variable {N : Type} {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {old : Library N} {h e : T (Names N) Ω head} {k i : T (Names N) Ω pos}
    {p : T (Names N) (head :: Ω) expr} {b : T (Names N) Ω block}
    {g z : T (Names N) Ω seqTy} {t : TermAt N Ω}

theorem isolated (j : Files.Closed (Names N)) (hit : Issued old j) : Isolation.apart chosen j := by
  obtain ⟨_,_,rfl⟩ := hit
  rfl

theorem clear (locals : Locals hs) : ∀ j ∈ hs, Isolation.apart chosen j := by
  intro j hit
  cases locals _ hit <;> rfl

theorem table (locals : Locals hs) :
    From (Issued old) ⟨Ω,hs,rows h k p b g⟩ ↔ RecordOpening.Opens h p k b g :=
  RecordOpening.rows_iff (by rintro _ ⟨_,_,rfl⟩; constructor <;> nofun)
    (by intro j hit; cases locals _ hit <;> constructor <;> nofun)

theorem member (locals : Locals hs) :
    From (Issued old) ⟨Ω,hs,FamilyMember.lookup h e p b t⟩ ↔
      MemberSources.Member (From (Issued old)) ⟨Ω,hs,FamilyMember.lookup h e p b t⟩ :=
  MemberSources.members.recover (by rintro _ ⟨_,_,rfl⟩; nofun)
    (by intro j hit; cases locals _ hit <;> nofun) rfl

theorem former (locals : Locals hs) :
    From (Issued old) ⟨Ω,hs,FamilyMember.former h k i p b t⟩ ↔
      MemberSources.Former (From (Issued old)) ⟨Ω,hs,FamilyMember.former h k i p b t⟩ :=
  MemberSources.formers.recover (by rintro _ ⟨_,_,rfl⟩; nofun)
    (by intro j hit; cases locals _ hit <;> nofun) rfl

theorem parameter (locals : Locals hs) {a : TermAt N Ω} {r : T (Names N) (expr :: Ω) block} :
    From (Issued old) ⟨Ω,hs,FamilyMember.lookup h e p (paramAt noSorts a r) t⟩ ↔
      ∃ u, t = field a u ∧ From (Issued old) ⟨expr :: Ω, FamilyFormation.below expr hs,
        FamilyMember.lookup (under h) (under e) (MethodInstances.supplied p) r u⟩ := by
  rw [member locals]
  constructor
  · intro step
    cases step with
    | param _ _ _ _ _ _ read => exact ⟨_,rfl,read⟩
    | typeAt _ _ _ _ _ read => cases (former locals).mp read
    | ctorAt _ _ _ _ _ _ _ _ read _ _ => cases (table locals).mp read
  · rintro ⟨_,rfl,read⟩
    exact .param _ _ _ _ _ _ read

open ConstructorLookup (tree after_code nth_code)

variable (M : Places N)
include M

theorem skipped {n a b : Tree} (path : Skip n a b) :
    ∃ j, n = tree noParameters M (position (B := Names N) (Ω := Ω) j) := by
  induction path with
  | here => exact ⟨0,rfl⟩
  | ctor _ _ ih | structureMark _ _ ih => exact ih
  | through _ ih =>
    obtain ⟨j,rfl⟩ := ih
    exact ⟨j+1,rfl⟩

theorem picked {n a b : Tree} (path : Pick n a b) :
    ∃ j, n = tree noParameters M (position (B := Names N) (Ω := Ω) j) := by
  induction path with
  | first => exact ⟨0,rfl⟩
  | structureMark _ _ ih => exact ih
  | tail _ _ ih =>
    obtain ⟨j,rfl⟩ := ih
    exact ⟨j+1,rfl⟩

theorem after_position (locals : Locals hs) (seen : From (Issued old) ⟨Ω,hs,after k g z⟩) :
    ∃ j, k = position j := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  have read := ConstructorLookup.Written.meaning.necessary noParameters M
    ConstructorLookup.cover.contains isolated (clear locals) ((Ordinary.from_iff C _).mp seen)
  obtain ⟨j,eq⟩ := skipped (Ω := Ω) M (read.1 _ _ _ (after_code noParameters M k g z))
  exact ⟨j,(coding (A := Names N) LogicRange.numbers noParameters M).tree_injective eq⟩

theorem nth_position (locals : Locals hs) (seen : From (Issued old) ⟨Ω,hs,nth i z t⟩) :
    ∃ j, i = position j := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  have read := ConstructorLookup.Written.meaning.necessary noParameters M
    ConstructorLookup.cover.contains isolated (clear locals) ((Ordinary.from_iff C _).mp seen)
  obtain ⟨j,eq⟩ := picked (Ω := Ω) M (read.2 _ _ _ (nth_code noParameters M i z t))
  exact ⟨j,(coding (A := Names N) LogicRange.numbers noParameters M).tree_injective eq⟩

theorem constructor_iff (locals : Locals hs) {rs : List (Row (Names N) Ω)}
    (opened : RecordOpening.Opens h p first b (tableOfRows rs)) :
    From (Issued old) ⟨Ω,hs,FamilyMember.lookup h (ctorName h k i) p b t⟩ ↔
      ∃ j n r, k = position j ∧ i = position n ∧ rs[j]? = some r ∧ r.fields[n]? = some t := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  rw [member locals]
  constructor
  · intro step
    cases step with
    | param => cases opened
    | ctorAt _ _ _ _ _ _ _ _ read skip pick =>
      obtain rfl := ((table locals).mp read).unique opened
      obtain ⟨j,rfl⟩ := after_position M locals skip
      obtain ⟨n,rfl⟩ := nth_position M locals pick
      rw [RecordOpening.offset] at skip pick
      obtain ⟨r,there,hit⟩ :=
        (ConstructorLookup.lookup_iff noParameters M C isolated (clear locals) rs j n t).mp
          ⟨_,(Ordinary.from_iff C _).mp skip,(Ordinary.from_iff C _).mp pick⟩
      exact ⟨j,n,r,rfl,rfl,there,hit⟩
  · rintro ⟨j,n,r,rfl,rfl,there,hit⟩
    obtain ⟨z,skip,pick⟩ :=
      (ConstructorLookup.lookup_iff noParameters M C (isolated (old := old)) (clear locals) rs j n t).mpr
        ⟨r,there,hit⟩
    rw [RecordOpening.offset,RecordOpening.offset]
    exact .ctorAt _ _ _ _ _ _ _ _ opened.read ((Ordinary.from_iff C _).mpr skip) ((Ordinary.from_iff C _).mpr pick)

end
end MemberBounds
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
