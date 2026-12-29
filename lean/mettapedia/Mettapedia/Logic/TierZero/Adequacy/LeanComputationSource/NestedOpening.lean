module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NestedMethods
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicOpening
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Opening a mixed header

The bound family and the eventual subject of its motive are distinct.
For ordinary families the subject is fresh. At each auxiliary, open
the container application under precisely the preceding binders.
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

namespace NestedOpening

open Elimination (under block formerAt whereAt paramAt)
open BlockFormation (nestedAt)
open ContainerInstance (shift)
open UnseenValues (head)
open FamilyIndices (outside)
open FieldIndices (Scope)
open FieldIndices.Scope (position)
open MotiveTable (ArgsIn)
open RecursorViews (Views)
open ScopedConstructors (Owners)
open RecursionInstances (real symbolic)
open PublicMotives (Stage introduced)
open PublicOpening (Prefix former_input parameter_input)
open ContainerExpressions (instanceAt)
open Mettapedia.Languages.Lean
open Spec.ProductFormation (signature)
open Spec.Revision

variable {B : Frame (Constructor.signature Terms Empty)}
    {Γ Δ : List (Ty H Empty)} {θ : Views B Γ Δ}
    {src : Scope B Γ} {base live : Scope B Δ} {d : InductDecl}
    {ps values : ArgsIn B Δ} {j : Nat} {ns : Owners Γ}
    {hs : Facts Judged B Δ} {ctx : MethodSteps.State B Δ}
    {m : T B Δ level} {mark : Nat → Option Bool} {b : T B Γ block}

structure Data (d : InductDecl) (mark : Nat → Option Bool) : Prop where
  earlier : ContainerAuthority.External d
  parameters : ∀ p ∈ d.params, p.mentions (PublishedNames.names d) = false
  fields : PublicMethods.Fields (PublishedNames.names d) d
  permissions : PublicMethods.Marks d mark

noncomputable section

def bind (src : Scope B Γ) (ns : Owners Γ) (d : InductDecl) (j : Nat)
    (a : T B Γ expr) (rest : T B (expr :: Γ) block) : Option (T B Γ block) :=
  match d.containerOf j with
  | none => some (formerAt noSorts a rest)
  | some C => do
    let args ← ContainerReader.many d (PublishedNames.names d) src ns 0 C.args
    return nestedAt noSorts (instanceAt src C C.name args) a rest

def formers (d : InductDecl) (mark : Nat → Option Bool) :
    {Γ : List (Ty H Empty)} → Scope B Γ → Owners Γ → Nat →
    List InductiveType → Option (T B Γ block)
  | _,src,ns,_,[] => do
    return whereAt noSorts (← NestedMethods.rows src ns mark d d.types.zipIdx)
  | _,src,ns,j,t::ts => do
    let a ← src.write (signature t)
    let rest ← formers d mark (outside src) (introduced ns) (j+1) ts
    bind src ns d j a rest

def write (d : InductDecl) (mark : Nat → Option Bool) (types : List InductiveType) :
    {Γ : List (Ty H Empty)} → Scope B Γ → List Spec.Expr → Option (T B Γ block)
  | _,src,[] => formers d mark src [] 0 types
  | _,src,p::ps => do
    return paramAt noSorts (← src.write p) (← write d mark types src.push ps)

end

theorem nested_input (θ : Views B Γ Δ) (s a : T B Γ expr) (b : T B (expr :: Γ) block) :
    θ.inspect (nestedAt noSorts s a b) =
      nestedAt noSorts (θ.inspect s) (θ.inspect a) (swapFirst (θ.push.inspect b)) := by
  rw [RecursorViews.inspect_under]
  rfl

theorem families (ok : Data d mark) {types : List InductiveType}
    (tail : (d.types.drop j).map InductiveType.indices = types.map InductiveType.indices)
    (clean : ∀ t ∈ types, (signature t).mentions (PublishedNames.names d) = false)
    (bound : j ≤ d.ntypes)
    (pre : Stage hs ctx θ src base live ns ps values d (PublishedNames.names d) j m)
    (render : formers d mark src ns j types = some b) :
    MotivePass.Aligned d hs ctx base live ps j (θ.inspect b) (θ.read b) := by
  induction types generalizing Γ Δ j with
  | nil =>
    rw [formers] at render
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at render
    obtain ⟨rows,done,rfl⟩ := render
    have eq : j = d.ntypes :=
      Nat.le_antisymm bound (List.drop_eq_nil_iff.mp (List.map_eq_nil_iff.mp tail))
    subst j
    exact .methods _ (NestedMethods.complete (pre.finish ok.fields) ok.earlier ok.permissions done)
  | cons ty types ih =>
    rw [formers] at render
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at render
    obtain ⟨a,first,rest,next,read⟩ := render
    have present : j < d.types.length := by
      by_contra beyond
      rw [List.drop_eq_nil_of_le (Nat.le_of_not_gt beyond)] at tail
      cases tail
    rw [List.drop_eq_getElem_cons present,List.map_cons,List.map_cons,List.cons.injEq] at tail
    obtain ⟨shape,more⟩ := tail
    have atType := List.getElem?_eq_getElem present
    rw [bind] at read
    cases origin : d.containerOf j with
    | none =>
      rw [origin] at read
      cases read
      obtain ⟨same,entry⟩ := pre.arity atType origin shape (clean _ List.mem_cons_self) first
      have deeper := ih more (fun _ m => clean _ (List.mem_cons_of_mem _ m)) present
        (pre.enter entry) next
      change MotivePass.Aligned _ _ _ _ _ _ _
        (θ.inspect (formerAt noSorts a rest))
        (formerAt noSorts (θ.read a) (θ.push.read rest))
      rw [former_input,same]
      apply MotivePass.Aligned.member entry
      rw [RecursorViews.supply_left θ _ _ _ (real ctx.owner (position j) ctx.params),
        RecursorViews.supply_right θ _ (symbolic ctx.params (position j))]
      exact deeper
    | some C =>
      rw [origin] at read
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at read
      obtain ⟨args,seen,rfl⟩ := read
      have root := ContainerExpressions.subject pre.relation pre.owners origin
        (ContainerAuthority.copied_type ok.earlier origin) (ContainerReader.members seen)
      obtain ⟨same,entry⟩ := pre.subject atType shape (clean _ List.mem_cons_self) first root
      have deeper := ih more (fun _ m => clean _ (List.mem_cons_of_mem _ m)) present
        (pre.nested origin entry) next
      let f := instanceAt src C C.name args
      change MotivePass.Aligned _ _ _ _ _ _ _
        (θ.inspect (nestedAt noSorts f a rest))
        (nestedAt noSorts (θ.read f) (θ.read a) (θ.push.read rest))
      rw [nested_input,same]
      apply MotivePass.Aligned.nested _ entry
      rw [RecursorViews.supply_left θ _ _ _ (θ.read f),
        RecursorViews.supply_right θ _ (symbolic ctx.params (position j))]
      exact deeper


theorem telescope (ok : Data d mark) {types : List InductiveType}
    (ordered : d.types.map InductiveType.indices = types.map InductiveType.indices)
    (clean : ∀ t ∈ types, (signature t).mentions (PublishedNames.names d) = false)
    {args : List Spec.Expr} (tail : d.params.drop j = args) (bound : j ≤ d.nparams)
    (pre : Prefix hs ctx θ src base ps d (PublishedNames.names d) j m)
    (render : write d mark types src args = some b) :
    RecursorParameters.Aligned d hs ctx base ps j (θ.inspect b) (θ.read b) := by
  induction args generalizing Γ Δ j with
  | nil =>
    have eq : j = d.nparams :=
      Nat.le_antisymm bound (List.drop_eq_nil_iff.mp tail)
    subst j
    rw [write] at render
    exact .motives (families ok (j := 0) ordered clean (Nat.zero_le _) pre.finish render)
  | cons x args ih =>
    rw [write] at render
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at render
    obtain ⟨a,first,rest,next,rfl⟩ := render
    have present : j < d.params.length := by
      by_contra beyond
      rw [List.drop_eq_nil_of_le (Nat.le_of_not_gt beyond)] at tail
      contradiction
    rw [List.drop_eq_getElem_cons present,List.cons.injEq] at tail
    obtain ⟨rfl,more⟩ := tail
    have atParam := List.getElem?_eq_getElem present
    obtain ⟨read,same⟩ := pre.relation.external
      (ok.parameters _ (List.mem_of_getElem? atParam)) first
    have deeper := ih more present pre.enter next
    change RecursorParameters.Aligned _ _ _ _ _ _
      (θ.inspect (paramAt noSorts a rest))
      (paramAt noSorts (θ.read a) (θ.push.read rest))
    rw [parameter_input,same]
    exact .param atParam read deeper

end NestedOpening
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
