module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicMethods
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Family slots accumulated while opening motives

A public source binds the recursive subjects. The two readings
of the body supply these subjects and bind motives instead. Each
old family name and each parameter keeps its position.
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

namespace PublicMotives

open Elimination (under block formerAt whereAt)
open ContainerInstance (shift)
open UnseenValues (head)
open FamilyIndices (outside)
open FieldIndices (Scope)
open FieldIndices.Scope (position)
open MotiveTable (member former later ArgsIn Positions)
open RecursorNames (parameters)
open RecursorFacts (fresh)
open RecursorViews (Views Related)
open ScopedConstructors (Owners liftOwners)
open RecursionInstances (real symbolic withFamily withMotive)
open RecursorAdmission (marking)
open FieldViews (OwnersAt)
open Mettapedia.Languages.Lean
open Spec.ProductFormation (signature)
open Spec.RecursorProducts (indices)

variable {B : Frame (Constructor.signature Terms Empty)}
    {Γ Δ : List (Ty H Empty)} {θ : Views B Γ Δ}
    {src : Scope B Γ} {base live : Scope B Δ} {d : InductDecl}
    {hidden : List Lean.Name} {ps values : ArgsIn B Δ} {j : Nat}
    {ns : Owners Γ} {hs : Facts Judged B Δ} {ctx : MethodSteps.State B Δ}
    {m : T B Δ level} {t : T B Γ expr} {ty : InductiveType}

def introduced (ns : Owners Γ) : Owners (expr :: Γ) := liftOwners ns ++ [.zero]

theorem length (ns : Owners Γ) : (introduced ns).length = ns.length + 1 := by
  simp [introduced,liftOwners]

theorem owner {w : T B Δ expr} (known : OwnersAt d θ base ps 0 ns)
    (size : ns.length = j) (subject : base.write (RecursorProducts.base d j) = some w) :
    OwnersAt d (θ.former (former j ps) w) (outside base) (later ps) 0 (introduced ns) := by
  intro i x hit
  rw [introduced] at hit
  have count : (liftOwners ns).length = j := by simp [liftOwners,size]
  by_cases earlier : i < j
  · rw [List.getElem?_append_left (count.symm ▸ earlier),liftOwners,List.getElem?_map] at hit
    obtain ⟨prior,mapped,rfl⟩ := Option.map_eq_some_iff.mp hit
    obtain ⟨abstractName,realName⟩ := known i prior mapped
    constructor
    · change reopenUnder expr (θ.inspect (.var prior)) = _
      rw [abstractName,MotiveTable.after_former]
    · rw [FamilyIndices.outside_write,realName]
      rfl
  · have eq : i = j := by
      have present := (List.getElem?_eq_some_iff.mp hit).1
      rw [List.length_append,count,List.length_singleton] at present
      omega
    subst i
    rw [List.getElem?_append_right (le_of_eq count),count,Nat.sub_self] at hit
    cases hit
    constructor
    · exact MotiveTable.after_former j ps
    · rw [FamilyIndices.outside_write,Spec.Expr.liftN_zero,subject]
      rfl

/-- At the next family, the original type variable becomes a
motive variable in the answer and is replaced by a family term
in each of the two remaining input views. -/
structure Stage (hs : Facts Judged B Δ) (ctx : MethodSteps.State B Δ)
    (θ : Views B Γ Δ) (src : Scope B Γ) (base live : Scope B Δ)
    (ns : Owners Γ) (ps values : ArgsIn B Δ)
    (d : InductDecl) (hidden : List Lean.Name) (j : Nat) (m : T B Δ level) : Prop where
  progress : MotivePrefix.Prefix hs ctx base live ps values d j m
  relation : Related d hidden θ src base
  owners : OwnersAt d θ base ps 0 ns
  count : ns.length = j
  names : PublicRecursors.Named base d ctx.owner
  size : ps.length = d.nparams
  slots : Positions base 0 ps
  freshAt : ∀ i, i < j → d.containerOf i = none → fresh (member ctx.owner i) ∈ hs
  flagAt : ctx.flag = marking d

theorem flag_under (d : InductDecl) : under (marking (B := B) (Γ := Δ) d) = marking d := by
  unfold marking
  split <;> rfl

theorem Stage.subject (pre : Stage hs ctx θ src base live ns ps values d hidden j m)
    (atType : d.types[j]? = some ty) {w : T B Δ expr}
    {given : InductiveType} (shape : ty.indices = given.indices)
    (free : (signature given).mentions hidden = false)
    (source : src.write (signature given) = some t)
    (root : base.write (RecursorProducts.base d j) = some w) :
    θ.inspect t = shift head (θ.read t) ∧
    MotivePrefix.Member base d j (θ.read t) w := by
  obtain ⟨read,other⟩ := pre.relation.external free source
  have present : j < d.ntypes := (List.getElem?_eq_some_iff.mp atType).1
  refine ⟨other,present,⟨given.level.inst d.blockLevels,?_⟩,root⟩
  have all : indices d j = ty.indices.map d.toRec := by
    simp [indices,InductDecl.indicesOf,atType]
  rw [all,shape]
  unfold signature InductDecl.toRec at read
  rw [Spec.Expr.instL_forallTel] at read
  exact read

theorem Stage.arity (pre : Stage hs ctx θ src base live ns ps values d hidden j m)
    (atType : d.types[j]? = some ty) (ordinary : d.containerOf j = none)
    {given : InductiveType} (shape : ty.indices = given.indices)
    (free : (signature given).mentions hidden = false)
    (source : src.write (signature given) = some t) :
    θ.inspect t = shift head (θ.read t) ∧
    MotivePrefix.Member base d j (θ.read t) (real ctx.owner (position j) ctx.params) :=
  pre.subject atType shape free source
    (PublicRecursors.type_at pre.names ordinary (List.getElem?_eq_some_iff.mp atType).1
      pre.size pre.slots pre.progress.args)

noncomputable def openMember (θ : Views B Γ Δ) (ctx : MethodSteps.State B Δ) (j : Nat) :=
  θ.former (symbolic ctx.params (position j)) (real ctx.owner (position j) ctx.params)

theorem Stage.enter (pre : Stage hs ctx θ src base live ns ps values d hidden j m)
    (entry : MotivePrefix.Member base d j (θ.read t) (real ctx.owner (position j) ctx.params)) :
    Stage (withFamily hs ctx.owner (position j) ctx.params (θ.read t)) ctx.enter
      (openMember θ ctx j) (outside src) (outside base) live.push
      (introduced ns) (later ps) (later values ++ [.var .zero]) d hidden (j+1) (under m) := by
  refine ⟨pre.progress.enter_named entry,pre.relation.former _ _,?_,?_,pre.names.outside,?_,
    MethodTransport.positions pre.slots,?_,?_⟩
  · have sym : symbolic ctx.params (position j) = former j ps := by
      rw [pre.progress.args,RecursorNames.symbolic_member]
    rw [openMember,sym]
    exact owner pre.owners pre.count entry.subject
  · rw [length,pre.count]
  · simp [later,pre.size]
  · intro i known original
    by_cases earlier : i < j
    · exact List.mem_cons_of_mem _ (MethodRows.reclose ctx i (pre.freshAt i earlier original) _)
    have eq : i = j := by omega
    subst i
    change fresh (member (under ctx.owner) j) ∈ _
    rw [← MotiveTable.after_member]
    exact List.mem_cons_self
  · change under ctx.flag = _
    rw [pre.flagAt,flag_under]

/-- An auxiliary adds a motive and a slot in the two readings of
the header. Its head is supplied by its container. In particular it
contributes no new freshness fact for making constructors. -/
theorem Stage.nested (pre : Stage hs ctx θ src base live ns ps values d hidden j m)
    {w : T B Δ expr} {C : Container} (origin : d.containerOf j = some C)
    (entry : MotivePrefix.Member base d j (θ.read t) w) :
    Stage (withMotive hs ctx.owner (position j) ctx.params (θ.read t) w) ctx.enter
      (θ.former (symbolic ctx.params (position j)) w) (outside src) (outside base) live.push
      (introduced ns) (later ps) (later values ++ [.var .zero]) d hidden (j+1) (under m) := by
  refine ⟨pre.progress.enter entry,pre.relation.former _ _,?_,?_,pre.names.outside,?_,
    MethodTransport.positions pre.slots,?_,?_⟩
  · have sym : symbolic ctx.params (position j) = former j ps := by
      rw [pre.progress.args,RecursorNames.symbolic_member]
    rw [sym]
    exact owner pre.owners pre.count entry.subject
  · rw [length,pre.count]
  · simp [later,pre.size]
  · intro i known original
    have ne : i ≠ j := by
      rintro rfl
      rw [original] at origin
      contradiction
    exact MethodRows.reclose ctx i (pre.freshAt i (by omega) original) _
  · change under ctx.flag = _
    rw [pre.flagAt,flag_under]

theorem Stage.finish (pre : Stage hs ctx θ src base live ns ps values d hidden d.ntypes m)
    (fields : PublicMethods.Fields hidden d) :
    PublicMethods.Context hs ctx θ src base live ns ps d hidden :=
  ⟨pre.relation,pre.owners,pre.names,pre.size,pre.slots,pre.progress.args,
    pre.progress.gap,pre.freshAt,pre.progress.types,pre.flagAt,fields⟩

end PublicMotives
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
