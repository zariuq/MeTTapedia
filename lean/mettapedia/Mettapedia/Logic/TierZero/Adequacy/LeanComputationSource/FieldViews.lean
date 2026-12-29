module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FamilyViews
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Reading all fields of a constructor under simultaneous substitution

Nonrecursive fields have the same term on both sides up to the
abstract head binder. Recursive fields can bind further arguments
before they reach their chosen family.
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

namespace FieldViews

open Elimination (under)
open ContainerInstance (shift)
open UnseenValues (head)
open AppliedFamily (field)
open Determined (Telescope)
open FieldIndices (Scope)
open ScopedConstructors (arguments product Owners liftOwners readFields)
open MotiveTable (former later ArgsIn)
open RecursorViews (Views Related)
open FamilyViews (Image)
open MethodInput (inputs)
open Mettapedia.Languages.Lean
open Spec.Expr (liftN_zero)
open Spec.Revision.ConstructorTelescopes (canonical domains)

variable {V : Type} {B : Frame (Constructor.signature Terms V)}
    {Γ Δ : List (Ty H V)} {θ : Views B Γ Δ}
    {src : Scope B Γ} {dst live : Scope B Δ} {d : InductDecl}
    {hidden : List Lean.Name} {ps : ArgsIn B Δ} {j k : Nat} {v : Var Γ expr}
    {ns : Owners Γ} {ts : Telescope B Γ} {f : Spec.Field} {c : Spec.Constructor}
    {fs : List Spec.Field} {a : T B Γ expr}

def OwnersAt (d : InductDecl) (θ : Views B Γ Δ) (dst : Scope B Δ)
    (ps : ArgsIn B Δ) (k : Nat) (ns : Owners Γ) :=
  ∀ i x, ns[i]? = some x → Image d θ dst ps k i x

theorem OwnersAt.push (known : OwnersAt d θ dst ps k ns) :
    OwnersAt d θ.push dst.push (later ps) (k+1) (liftOwners ns) := by
  intro i x hit
  rw [liftOwners,List.getElem?_map] at hit
  obtain ⟨old,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  exact (known i old found).push

/-- Only indices, the domains of a recursive argument, and ordinary
fields must be readable in the external vocabulary. The terminal
head of a recursive argument is supplied through its family slot. -/
def External (hidden : List Lean.Name) (f : Spec.Field) :=
  match f.kind with
  | .nonrecursive => f.type.mentions hidden = false
  | .recursive xs _ is =>
    (∀ x ∈ xs, x.mentions hidden = false) ∧ (∀ x ∈ is, x.mentions hidden = false)

theorem no_gap (env : Scope B Δ) (d : InductDecl) (n : Nat) (ws is : List Spec.Expr) :
    FieldSupply.read env d 0 n n ws is =
      product (is.map d.toRec) env (ws.map d.toRec) := by
  unfold FieldSupply.read RecursiveApplication.domains RecursiveApplication.arguments
  simp only [Nat.sub_self,MethodTransport.telescope_zero,liftN_zero]

theorem one (relation : Related d hidden θ src dst) (known : OwnersAt d θ dst ps k ns)
    (fits : f.type = canonical d k f) (outside : External hidden f)
    (shown : ScopedConstructors.domain src ns f = some a) :
    MethodInput.domain d 0 k dst ps f = some (θ.inspect a,θ.read a) := by
  unfold ScopedConstructors.domain at shown
  cases original : src.write f.type <;> simp [original] at shown
  unfold canonical at fits
  unfold External at outside
  cases how : f.kind with
  | nonrecursive =>
    rw [how] at outside
    simp [how] at shown
    subst a
    obtain ⟨written,left⟩ := relation.external outside original
    exact (MethodInput.plain how).mpr ⟨_,by rw [liftN_zero,written],congrArg (·,_) left⟩
  | recursive xs i is =>
    rw [how] at outside fits shown
    cases index : ns[i]? <;> simp [index] at shown
    cases fieldType : product is src xs <;> simp [fieldType] at shown
    subst a
    rename_i var args
    obtain ⟨moved,ready,left,right⟩ :=
      FamilyViews.telescope relation (known i _ index) outside.1 outside.2 fieldType
    refine (MethodInput.recursive how).mpr ⟨θ.read (args.expression var),moved,?_,?_,?_⟩
    · rw [liftN_zero,fits]; exact right
    · rw [no_gap]; exact ready
    · rw [left]

theorem remaining (relation : Related d hidden θ src dst) (known : OwnersAt d θ dst ps k ns)
    (atFamily : ns[j]? = some v)
    (size : k + fs.length = c.fields.length)
    (fits : fs.map Spec.Field.type = domains d k fs)
    (outside : ∀ f ∈ fs, External hidden f)
    (returns : ∀ e ∈ c.ret, e.mentions hidden = false)
    (shown : readFields c.ret src ns fs = some ts) :
    inputs d 0 j c dst ps k fs = some (θ.inspect (ts.expression v),θ.read (ts.expression v)) := by
  induction fs generalizing Γ Δ k with
  | nil =>
    rw [readFields] at shown
    obtain ⟨vs,ready,rfl⟩ := Option.map_eq_some_iff.mp shown
    obtain ⟨args,hit,left,right⟩ := FamilyViews.supplied relation (known j v atFamily) returns ready
    rw [List.length_nil,Nat.add_zero] at size
    subst k
    exact MethodInput.finish.mpr ⟨args,_,by simpa only [FieldPrefix.returns,liftN_zero] using hit,
      by rw [MethodInput.original,liftN_zero]; exact right,congrArg (·,_) left⟩
  | cons f fs ih =>
    rw [List.map_cons,domains,List.cons.injEq] at fits
    rw [readFields] at shown
    cases first : ScopedConstructors.domain src ns f <;> simp [first] at shown
    cases more : readFields c.ret src.push (liftOwners ns) fs <;> simp [more] at shown
    subst ts
    have read := one relation known fits.1 (outside _ List.mem_cons_self) first
    have tail := ih relation.push known.push
      (v := .succ v) (by simp [liftOwners,atFamily])
      (by rw [List.length_cons] at size; omega) fits.2
      (fun a h => outside a (List.mem_cons_of_mem _ h)) more
    refine MethodInput.start.mpr ⟨_,_,_,_,read,tail,?_⟩
    rw [RecursorViews.inspect_under]
    rfl

/-- The extra motives in the result context shift every external
index but introduce no new constructor field. -/
theorem whole (relation : Related d hidden θ src dst) (known : OwnersAt d θ dst ps 0 ns)
    (atFamily : ns[j]? = some v)
    (fits : c.fields.map Spec.Field.type = domains d 0 c.fields)
    (outside : ∀ f ∈ c.fields, External hidden f)
    (returns : ∀ e ∈ c.ret, e.mentions hidden = false)
    (shown : readFields c.ret src ns c.fields = some ts)
    (gap : ScopeShift.Gap dst live d.ntypes 0) :
    inputs d d.ntypes j c live ps 0 c.fields =
      some (θ.inspect (ts.expression v),θ.read (ts.expression v)) := by
  have move := MethodTransport.input_gap (c := c) (fs := c.fields) (params := ps)
    (j := j) (decl := d) (block := 0) gap (Nat.zero_add _)
  rw [Nat.zero_add] at move
  exact move.trans (remaining relation known atFamily (Nat.zero_add _) fits outside returns shown)

end FieldViews
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
