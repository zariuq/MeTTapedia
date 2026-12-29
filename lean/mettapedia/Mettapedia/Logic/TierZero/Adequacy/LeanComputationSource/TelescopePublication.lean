module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LevelTransport
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Publication and lookup at the original universe parameters

Reordering level slots preserves admission in both directions. An
issued scheme opened in source order at its original parameters
returns the original body. A distinct directory precludes any other
body, even when the file contains many polymorphic declarations.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts unit empty)
open CodedDerivations FamilyFormation
open ParametricSource (objects)
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open UnseenValues (expr level sameLevel sameLevelAt zeroAt)
open scoped UnseenValues
open Ordinary (From from_iff)
open EquationPermission (elimination large small unbounded withK inferred)
open ConstructorLookup (seqTy eta)
open Lean4Lean (VLevel)
open Mettapedia.Languages.Lean.Spec

namespace TelescopePublication

open Ordinary (context params)
open Files (Names Issued)
open UnseenValues (forAll headSays forLevels)
open HeadInstantiation (Opens inContext)
open Articles (scheme Policy admitted)
open ParametricSource (ParameterTerms)
open DeclarationOrder (Library Allows)
open SuppliedJudgments (moved)
open Mettapedia.GSLT.LanguageDef
open Mettapedia.Languages.Lean
open LevelTransport (publish)

variable {N : Type} {n : Nat} {s : Ty H Empty}
    {old : Library N} {p : Policy} {a : N}

/-- The permutation is an involution at every sort and under
arbitrary numbers of intervening binders. -/
theorem twice (x : T (Names N) (params n) s) :
    rename (LevelTransport.reverse n) (rename (LevelTransport.reverse n) x) = x := by
  rw [rename_comp]
  have same : (fun t v => LevelTransport.reverse (N := N) n t (LevelTransport.reverse (N := N) n t v)) =
      (fun _ x => x) := by
    funext t v
    exact LevelTransport.twice v
  rw [same,rename_id]

theorem permute (body : T (Names N) (params n) scheme)
    (accepted : From (Issued old) ⟨params n,context N n,admitted p.term body⟩) :
    From (Issued old) ⟨params n,context N n,admitted p.term (rename (LevelTransport.reverse n) body)⟩ := by
  let σ : GuardedPremises.Local (Names N) (params n) (params n) :=
    fun t v => .var (LevelTransport.reverse (N := N) n t v)
  have stable : Instances.Stable (equality.instances (declared logicText.judgments) ⊔ Lines (Issued old)
      : Instances LogicRange.Judged (Names N)) :=
    equality_stable.instances.sup (lines_stable _)
  have ready : ∀ j ∈ context N n, moved σ j ∈ context N n := by
    intro j h
    obtain ⟨x,rfl⟩ := (LevelFacts.in_file N n j).mp h
    exact LevelFacts.inside N n (LevelTransport.reverse (N := N) n _ x)
  have result := (pageOf logicText).derivesBy_moved stable accepted (params n) σ (context N n) ready
  rw [← bind_var_eq_rename]
  cases p <;> exact result

variable (C : GuardedPremises.Interpretation (Names N))

theorem allows (body : T (Names N) (params n) scheme) :
    Allows C p old (publish body) ↔ Allows C p old (forAll n body) := by
  unfold publish
  rw [Ordinary.open_levels C,Ordinary.open_levels C]
  refine ⟨fun h => ?_,permute body⟩
  have back := permute _ h
  rw [twice] at back
  exact back

variable (M : Places N)
include C

theorem at_arguments {k : Nat} (body : T (Names N) (params k) scheme)
    (here : (a,publish body) ∈ old) (us : List VLevel) (size : us.length = k)
    (wf : ∀ u ∈ us, u.WF n) :
    From (Issued old) ⟨params n,context N n,
      headSays (HeadLevels.spine (LevelFacts.read M n) a us)
        (LevelTransport.image (LevelFacts.read M n) us body)⟩ := by
  exact (PublicLicence.opened M C old a us wf _).mpr ⟨_,here,LevelTransport.applied _ _ size _⟩

omit C in
theorem parameters (n : Nat) : ∀ u ∈ VLevel.params n, u.WF n := by
  intro u mem
  obtain ⟨i,hit,rfl⟩ := List.mem_map.mp mem
  exact List.mem_range.mp hit

theorem original (body : T (Names N) (params n) scheme)
    (here : (a,publish body) ∈ old) :
    From (Issued old) ⟨params n,context N n,
      headSays (HeadLevels.spine (LevelFacts.read M n) a (VLevel.params n)) body⟩ := by
  have ok := at_arguments C M body here _ VLevel.params_length (parameters n)
  rw [LevelTransport.identity] at ok
  exact ok

theorem unique (body : T (Names N) (params n) scheme) (here : (a,publish body) ∈ old)
    (distinct : (old.map Prod.fst).Nodup) (other : T (Names N) (params n) scheme) :
    From (Issued old) ⟨params n,context N n,headSays
      (HeadLevels.spine (LevelFacts.read M n) a (VLevel.params n)) other⟩ ↔ other = body := by
  constructor
  · intro hit
    obtain ⟨s',present,applied⟩ := (PublicLicence.opened M C old a _ (parameters n) other).mp hit
    have same : s' = publish body := by
      have agree := (List.inj_on_of_nodup_map distinct)
      exact congrArg Prod.snd (agree present here rfl)
    rw [same] at applied
    exact applied.functional (LevelTransport.original M body)
  · rintro rfl
    exact original C M _ here

end TelescopePublication
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
