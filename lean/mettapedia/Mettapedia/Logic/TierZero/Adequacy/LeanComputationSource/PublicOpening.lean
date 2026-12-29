module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicMotives
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RowPermissions
public import Mettapedia.Languages.Lean.Spec.Versions.CanonicalRecursion
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Recovering both recursor inputs from the published syntax

The original header and constructor reader supplies one block.
Opening it symbolically and at its public name produces the two
inputs expected by recursion, in their prescribed binder order.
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

namespace PublicOpening

open Elimination (under block formerAt whereAt paramAt)
open ContainerInstance (shift)
open UnseenValues (head)
open FamilyIndices (outside)
open FieldIndices (Scope)
open FieldIndices.Scope (position)
open MotiveTable (member former later ArgsIn Positions)
open RecursorViews (Views Related)
open ScopedConstructors (Owners)
open RecursionInstances (real symbolic withFamily)
open RecursorAdmission (marking)
open FieldViews (OwnersAt)
open PublicMotives (Stage introduced openMember)
open FormationSpine (Header wrap)
open HeaderScope (place owners)
open InductiveFiles (Family)
open ConstructorLookup (tableOfRows)
open Mettapedia.Languages.Lean
open Spec.ProductFormation (signature)

variable {B : Frame (Constructor.signature Terms Empty)}
    {Γ Δ Ω : List (Ty H Empty)} {θ : Views B Γ Δ}
    {src : Scope B Γ} {base live : Scope B Δ} {d : InductDecl}
    {hidden : List Lean.Name} {ps values : ArgsIn B Δ} {j : Nat}
    {ns : Owners Γ} {hs : Facts Judged B Δ} {ctx : MethodSteps.State B Δ}
    {m : T B Δ level} {t : T B Γ expr} {ty : InductiveType} {mark : Nat → Option Bool}

structure Data (hidden : List Lean.Name) (mark : Nat → Option Bool) (d : InductDecl) : Prop where
  plain : d.norig = d.ntypes
  parameters : ∀ p ∈ d.params, p.mentions hidden = false
  signatures : ∀ u ∈ d.types, (signature u).mentions hidden = false
  fields : PublicMethods.Fields hidden d
  permissions : PublicMethods.Marks d mark

noncomputable def body (p : Header B Γ Ω) (ms : List (Family B Ω)) :=
  wrap p (whereAt noSorts (tableOfRows (ms.map Family.row)))

def total (ns : Owners Γ) (p : Header B Γ Ω) : Owners Ω :=
  ns.map (place p) ++ owners p

theorem done (ns : Owners Γ) : total ns (.stop (B := B)) = ns := by
  change ns.map id ++ [] = ns
  simp

theorem next (ns : Owners Γ) (a : T B Γ expr) (p : Header B (expr :: Γ) Ω) :
    total ns (.former a p) = total (introduced ns) p := by
  rw [total,total,owners,introduced,ScopedConstructors.liftOwners,List.map_append,List.map_map]
  simp only [List.map_singleton,List.append_assoc,List.singleton_append]
  rfl

theorem former_input (θ : Views B Γ Δ) (s : T B Γ expr) (rest : T B (expr :: Γ) block) :
    θ.inspect (formerAt noSorts s rest) =
      formerAt noSorts (θ.inspect s) (swapFirst (θ.push.inspect rest)) := by
  rw [RecursorViews.inspect_under]
  rfl

theorem formers (ok : Data hidden mark d)
    {types : List InductiveType}
    (tail : (d.types.drop j).map InductiveType.indices = types.map InductiveType.indices)
    (clean : ∀ t ∈ types, (signature t).mentions hidden = false)
    (bound : j ≤ d.ntypes)
    (pre : Stage hs ctx θ src base live ns ps values d hidden j m)
    {p : Header B Γ Ω} (render : PublicHeader.formers src types = some ⟨_,p⟩)
    {ms : List (Family B Ω)}
    (rows : MemberRendering.rows (HeaderScope.push p src) (total ns p) mark d = some ms) :
    MotivePass.Aligned d hs ctx base live ps j (θ.inspect (body p ms)) (θ.read (body p ms)) := by
  induction types generalizing Γ Δ j with
  | nil =>
    rw [PublicHeader.formers] at render
    cases render
    rw [done] at rows
    have eq : j = d.ntypes := Nat.le_antisymm bound (List.drop_eq_nil_iff.mp (List.map_eq_nil_iff.mp tail))
    subst j
    exact .methods _ (PublicMethods.complete (pre.finish ok.fields) ok.plain ok.permissions rows)
  | cons ty types ih =>
    rw [PublicHeader.formers] at render
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at render
    obtain ⟨a,first,⟨Ξ,q⟩,rest,eq⟩ := render
    cases eq
    have present : j < d.types.length := by
      by_contra beyond
      rw [List.drop_eq_nil_of_le (Nat.le_of_not_gt beyond)] at tail
      cases tail
    rw [List.drop_eq_getElem_cons present,List.map_cons,List.map_cons,List.cons.injEq] at tail
    obtain ⟨shape,more⟩ := tail
    have atType := List.getElem?_eq_getElem present
    obtain ⟨same,entry⟩ := pre.arity atType (d.containerOf_of_lt_norig (by rw [ok.plain]; exact present))
      shape (clean _ List.mem_cons_self) first
    rw [next] at rows
    have deeper := ih more (fun _ m => clean _ (List.mem_cons_of_mem _ m)) present
      (pre.enter entry) rest rows
    change MotivePass.Aligned _ _ _ _ _ _ _
      (θ.inspect (formerAt noSorts a (body q ms)))
      (formerAt noSorts (θ.read a) (θ.push.read (body q ms)))
    rw [former_input,same]
    apply MotivePass.Aligned.member entry
    rw [RecursorViews.supply_left θ _ _ _ (real ctx.owner (position j) ctx.params),
      RecursorViews.supply_right θ _ (symbolic ctx.params (position j))]
    exact deeper


structure Prefix (hs : Facts Judged B Δ) (ctx : MethodSteps.State B Δ)
    (θ : Views B Γ Δ) (src : Scope B Γ) (env : Scope B Δ)
    (ps : ArgsIn B Δ) (d : InductDecl) (hidden : List Lean.Name) (j : Nat) (m : T B Δ level) : Prop where
  progress : RecursorParameters.Prefix hs ctx env ps d j m
  relation : Related d hidden θ src env
  names : PublicRecursors.Named env d ctx.owner
  size : ps.length = j
  slots : Positions env 0 ps
  flagAt : ctx.flag = marking d

theorem Prefix.enter (pre : Prefix hs ctx θ src base ps d hidden j m) :
    Prefix (FamilyFormation.below expr hs) (RecursionSteps.parameter ctx)
      θ.push src.push base.push (later ps ++ [.var .zero]) d hidden (j+1) (under m) := by
  refine ⟨pre.progress.enter,pre.relation.push,pre.names.push,?_,pre.slots.add,?_⟩
  · simp [later,pre.size]
  · change under ctx.flag = _
    rw [pre.flagAt,PublicMotives.flag_under]

theorem Prefix.finish (pre : Prefix hs ctx θ src base ps d hidden d.nparams m) :
    Stage hs ctx θ src base base [] ps [] d hidden 0 m := by
  refine ⟨pre.progress.finish,pre.relation,?_,rfl,pre.names,pre.size,pre.slots,?_,pre.flagAt⟩
  · intro j y hit
    simp at hit
  · intro j earlier
    exact (Nat.not_lt_zero _ earlier).elim

theorem parameter_input (θ : Views B Γ Δ) (s : T B Γ expr) (rest : T B (expr :: Γ) block) :
    θ.inspect (paramAt noSorts s rest) =
      paramAt noSorts (θ.inspect s) (swapFirst (θ.push.inspect rest)) := by
  rw [RecursorViews.inspect_under]
  rfl

/-- The header supplies the actual sorts. Recursion depends only
on the ordered index telescopes in the header and on the rows.
In particular the motive universe may be supplied independently. -/
theorem telescope (ok : Data hidden mark d)
    {types : List InductiveType}
    (ordered : d.types.map InductiveType.indices = types.map InductiveType.indices)
    (clean : ∀ t ∈ types, (signature t).mentions hidden = false)
    {args : List Spec.Expr}
    (tail : d.params.drop j = args) (bound : j ≤ d.nparams)
    (pre : Prefix hs ctx θ src base ps d hidden j m)
    {p : Header B Γ Ω} (render : PublicHeader.write src args types = some ⟨_,p⟩)
    {ms : List (Family B Ω)}
    (rows : MemberRendering.rows (HeaderScope.push p src) (owners p) mark d = some ms) :
    RecursorParameters.Aligned d hs ctx base ps j (θ.inspect (body p ms)) (θ.read (body p ms)) := by
  induction args generalizing Γ Δ j with
  | nil =>
    have eq : j = d.nparams := Nat.le_antisymm bound (List.drop_eq_nil_iff.mp tail)
    subst j
    rw [PublicHeader.write] at render
    exact .motives (formers ok (j := 0) ordered clean (Nat.zero_le _) pre.finish render rows)
  | cons x args ih =>
    rw [PublicHeader.write] at render
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at render
    obtain ⟨a,first,⟨Ξ,q⟩,rest,eq⟩ := render
    cases eq
    have present : j < d.params.length := by
      by_contra beyond
      rw [List.drop_eq_nil_of_le (Nat.le_of_not_gt beyond)] at tail
      contradiction
    rw [List.drop_eq_getElem_cons present,List.cons.injEq] at tail
    obtain ⟨rfl,more⟩ := tail
    have atParam := List.getElem?_eq_getElem present
    obtain ⟨read,same⟩ := pre.relation.external
      (ok.parameters _ (List.mem_of_getElem? atParam)) first
    have deeper := ih more present pre.enter rest rows
    change RecursorParameters.Aligned _ _ _ _ _ _
      (θ.inspect (paramAt noSorts a (body q ms)))
      (paramAt noSorts (θ.read a) (θ.push.read (body q ms)))
    rw [parameter_input,same]
    exact .param atParam read deeper

theorem parameters (ok : Data hidden mark d)
    {args : List Spec.Expr}
    (tail : d.params.drop j = args) (bound : j ≤ d.nparams)
    (pre : Prefix hs ctx θ src base ps d hidden j m)
    {p : Header B Γ Ω} (render : PublicHeader.write src args d.types = some ⟨_,p⟩)
    {ms : List (Family B Ω)}
    (rows : MemberRendering.rows (HeaderScope.push p src) (owners p) mark d = some ms) :
    RecursorParameters.Aligned d hs ctx base ps j (θ.inspect (body p ms)) (θ.read (body p ms)) :=
  telescope ok rfl ok.signatures tail bound pre render rows

/-- Only the ordinary interpretation has to be fixed at the
start. The symbolic interpretation is its weakening at a new head. -/
theorem related {dst : Scope B (head :: Γ)}
    (ok : RecursorSubstitution.Transfer d hidden RecursorViews.opening.right src dst) :
    Related d hidden RecursorViews.opening src dst :=
  ⟨ok.rename (fun _ x => .succ x),ok⟩

theorem aligned (ok : Data hidden mark d)
    {dst : Scope B (head :: Γ)} {hyp : Facts Judged B Γ} {u : T B (head :: Γ) level}
    (signatureOK : RecursorOpening.Signature dst d (.var .zero) u)
    (names : PublicRecursors.Named dst d (.var .zero))
    (relations : RecursorSubstitution.Transfer d hidden RecursorViews.opening.right src dst)
    (fresh : RecursorOpening.Fresh (FamilyFormation.below head hyp))
    {p : Header B Γ Ω}
    (header : PublicHeader.render src d = some ⟨_,p⟩)
    {ms : List (Family B Ω)}
    (rows : MemberRendering.rows (HeaderScope.push p src) (owners p) mark d = some ms) :
    RecursorParameters.Aligned d (FamilyFormation.below head hyp) (RecursorOpening.start (.var .zero) u (shift head (marking d))) dst [] 0
      (shift head (shift head (body p ms))) (shift head (body p ms)) := by
  let first := RecursorOpening.start (.var .zero) u (shift head (marking (B := B) (Γ := Γ) d))
  have pre : Prefix (FamilyFormation.below head hyp) first RecursorViews.opening src dst [] d hidden 0 u := by
    refine ⟨RecursorOpening.initial signatureOK fresh,related relations,names,rfl,Positions.start,?_⟩
    change InductiveAdmission.shift (marking d) = _
    unfold marking
    split <;> rfl
  unfold PublicHeader.render at header
  rw [ok.plain,InductDecl.ntypes,List.take_length] at header
  have reached := parameters ok (j := 0) rfl (Nat.zero_le _) pre header rows
  rw [RecursorViews.initial_left,RecursorViews.initial_right] at reached
  exact reached

end PublicOpening
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
