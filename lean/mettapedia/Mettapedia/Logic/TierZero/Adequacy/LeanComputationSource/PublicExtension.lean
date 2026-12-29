module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IssuedRecursor
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Execution
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Public recursors after a successful program selection

A checked scheme can be used after insertion into the library. Results
from a smaller library remain available only when the hypotheses they
used can still be supplied and the new name is free.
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

namespace PublicExtension

open Elimination (block)
open FieldIndices.Scope (position)
open Ordinary (context params)
open Files (Names Issued)
open UnseenValues (headSays saying primitive convert)
open DeclarationOrder (Library Allows)
open Mettapedia.Languages.Lean
open Spec.Revision
open Spec.Revision.Layout (Request)
open Spec.Revision.CanonicalRecursion (display)
open PublicPage (Page)
open PublicPage.Page (owner)
open PublicAnswers (destination signature familyScope equationScope record)
open MotiveSpecialization (target)
open SpecializedOutput (typeQuestion ruleQuestion)
open EquationRendering (Writes)
open ConstructorOrder (Slot)
open Articles (Policy publishing scheme)
open IssuedRecursor (update)
open Mettapedia.GSLT.Compilation.Hosting.Premises

variable {v : Revision} {r : Request} {t : Revision.Theory} {N : Type} {M : Places N}
    (page : Page M t v r) (a : N) (old : Library N)

/-- Consequences of checking a single public extension. The first
two judgments precede publication, and the remaining judgments use
the library which results from publication. -/
structure Consequences : Prop where
  formation : From (Issued old) ⟨params r.d.uvars,context N r.d.uvars,
    BlockFormation.formed page.result page.mode page.text⟩
  elimination : From (Issued old) ⟨params r.d.uvars,context N r.d.uvars,
    Elimination.ask page.result page.text page.mode⟩
  distinct : ((update page a old).map Prod.fst).Nodup
  resolves : ∀ other : T (Names N) (params r.d.uvars) scheme,
    From (Issued (update page a old)) ⟨params r.d.uvars,context N r.d.uvars,
      headSays (owner M r a) other⟩ ↔ other = page.header
  typed : ∀ m : VLevel, m.WF r.d.uvars → ∀ j, j < r.d.ntypes →
    ∃! ty, (familyScope page a m).write (signature page m j) = some ty ∧
      From (Issued (update page a old)) ⟨params r.d.uvars,context N r.d.uvars,
        headSays (record page a m j) (saying ty primitive)⟩
  computes : ∀ m : VLevel, m.WF r.d.uvars → ∀ (i : Nat) (s : Slot), (ConstructorOrder.table (display r.d))[i]? = some s →
    page.policy.computes = true →
    NestedMajor.Access (r := r) (update page a old) page.src s.family →
    ∃! out, Writes (equationScope page a m)
        (page.policy.equation (display r.d) i s.family s.ctor) out ∧
      From (Issued (update page a old)) ⟨params r.d.uvars,context N r.d.uvars,
        convert out.left out.right out.type⟩
  direct : ∀ m (i : Nat) (s : Slot), (ConstructorOrder.table (display r.d))[i]? = some s → ∀ out,
    (From (Issued (update page a old)) ⟨params r.d.uvars,context N r.d.uvars,
       EquationPermission.ask page.mode⟩ ∧
     From (Issued (update page a old)) ⟨params r.d.uvars,context N r.d.uvars,
       ruleQuestion (owner M r a) (destination page m) r.d page.text s out⟩) ↔
    ∃ eq, (page.policy.equations (display r.d) r.isUnsafe)[i]? = some eq ∧
      Writes (equationScope page a m) eq out

/-- Every equation at a public family needs only the new declaration's
permission. There is no earlier container to authorize in this case. -/
theorem Consequences.original (checked : Consequences page a old)
    {m : VLevel} (wf : m.WF r.d.uvars) {i : Nat} {s : Slot}
    (here : (ConstructorOrder.table (display r.d))[i]? = some s)
    (active : page.policy.computes = true) (ordinary : s.family < r.d.norig) :
    ∃! out, Writes (equationScope page a m)
        (page.policy.equation (display r.d) i s.family s.ctor) out ∧
      From (Issued (update page a old)) ⟨params r.d.uvars,context N r.d.uvars,
        convert out.left out.right out.type⟩ :=
  checked.computes m wf i s here active (NestedMajor.ordinary _ _ ordinary)

variable (C : GuardedPremises.Interpretation (Names N)) {p : Policy}

theorem checked (safe : r.isUnsafe = false) (distinct : (old.map Prod.fst).Nodup)
    (fresh : a ∉ old.map Prod.fst) (admitted : Allows C p old page.line) :
    Consequences page a old := by
  obtain ⟨formed,eliminates⟩ := (page.admission C).mp admitted
  have added : update page a old = (a,page.line) :: old := by
    rw [update,safe,ite_eq_right (by decide)]
  have present : (a,page.line) ∈ update page a old := by rw [added]; exact List.mem_cons_self
  have ordered : ((update page a old).map Prod.fst).Nodup := by
    rw [added,List.map_cons,List.nodup_cons]
    exact ⟨fresh,distinct⟩
  exact ⟨formed,eliminates,ordered,page.unique C present ordered,
    fun _ wf _ known => IssuedRecursor.at_type page C present wf known,
    fun _ wf _ _ here enabled access => IssuedRecursor.at_rule page C present wf here enabled access,
    fun m _ _ here => PublicAnswers.direct_iff page a m C _ here⟩

include C in
/-- All conclusions follow from a selected part of the mathematical
program with only a sublibrary supplied. The chosen search order and
the number of unsuccessful proposals are immaterial. -/
theorem selected (I : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N)))
    (safe : r.isUnsafe = false) (distinct : (old.map Prod.fst).Nodup)
    (fresh : a ∉ old.map Prod.fst) (used : Execution.Uses I p old page.line) :
    Consequences page a old :=
  checked page a old C safe distinct fresh (p := p)
    (Files.admitted_of_admits M C distinct (used.admits I))

include C in
/-- The permission is evidence from the original declaration, so the
consequences can be reused after a change which retains that evidence. -/
theorem enlarged (I : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N)))
    (safe : r.isUnsafe = false) (used : Execution.Uses I p old page.line)
    (new : Library N) (retained : ∀ entry ∈ old, entry ∈ new)
    (distinct : (new.map Prod.fst).Nodup) (fresh : a ∉ new.map Prod.fst) :
    Consequences page a new :=
  selected page a new C I safe distinct fresh (used.reuse I retained)

end PublicExtension
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
