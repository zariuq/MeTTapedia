module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ArgumentSupply
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecordTable
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Families at a supplied argument list

A public family is the corresponding member applied to the supplied
parameters. A nested auxiliary instead uses the original container
at the arguments which may refer to earlier families.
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
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level)
open FieldIndices (Scope)
open Elimination (under)
open ConstructorLookup (pos first following)
open Mettapedia.Languages.Lean

namespace ArgumentOwners

open Lean4Lean (VLevel)
open Spec (InductDecl Container)
open Spec.Expr (instL substAll liftN_zero)
open RecursorSubstitution (Map apply inserted under_apply)
open ScopedConstructors (arguments Owners liftOwners)
open ContainerExpressions (Spells)
open ContainerInstance (underHead substitute)
open UnseenValues (head)
open InductiveAdmission (memberAt)
open FieldIndices.Scope (position)
open ArgumentSupply (Supplies specialize)
open PublicMotives (introduced)

variable {B : Frame (Constructor.signature Terms Empty)}
    {Γ Δ : List (Ty H Empty)} {src : Scope B Γ} {dst : Scope B Δ}
    {σ : Map B Γ Δ} {k i j : Nat} {xs : List Spec.Expr}
    {hidden : List Lean.Name} {ls : List VLevel} {ns : Owners Γ}
    {d : InductDecl} {t : T B Γ expr} {e : Spec.Expr}

def Assigned (d : InductDecl) (dst : Scope B Δ) (σ : Map B Γ Δ) (ns : Owners Γ)
    (ls : List VLevel) (xs : List Spec.Expr) (k : Nat) :=
  ∀ i x, ns[i]? = some x →
    dst.write (specialize ls xs k ((d.typeApp i 0 []).liftN k)) = some (apply σ (.var x))

theorem Assigned.push (given : Assigned d dst σ ns ls xs k) :
    Assigned d dst.push (RecursorSubstitution.push σ) (liftOwners ns) ls xs (k+1) := by
  intro i x hit
  rw [liftOwners,List.getElem?_map] at hit
  obtain ⟨prior,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  rw [ArgumentSupply.beneath, ScopeShift.push_write, given i prior found]
  rfl

theorem Assigned.next (given : Assigned d dst σ ns ls xs 0)
    (size : ns.length = j) {v : T B Δ expr}
    (ok : dst.write (specialize ls xs 0 (d.typeApp j 0 [])) = some v) :
    Assigned d dst (RecursorSubstitution.insert σ v) (introduced ns) ls xs 0 := by
  intro i x hit
  rw [introduced] at hit
  have count : (liftOwners ns).length = j := by simp [liftOwners,size]
  by_cases earlier : i < j
  · rw [List.getElem?_append_left (count.symm ▸ earlier),liftOwners,List.getElem?_map] at hit
    obtain ⟨prior,found,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact given i prior found
  · have eq : i = j := by
      have inside := (List.getElem?_eq_some_iff.mp hit).1
      rw [List.length_append,count,List.length_singleton] at inside
      omega
    subst i
    rw [List.getElem?_append_right (le_of_eq count),count,Nat.sub_self] at hit
    cases hit
    rw [liftN_zero]
    exact ok

set_option smartUnfolding true in
theorem spelled (given : Supplies σ src dst hidden ls xs k) (own : Assigned d dst σ ns ls xs k)
    (render : Spells d hidden src ns k e t) :
    dst.write (specialize ls xs k e) = some (apply σ t) := by
  induction render generalizing Δ with
  | outside free ok => exact given.write free ok
  | member h => exact own _ _ h
  | app _ _ ihf iha =>
    simp only [specialize] at *
    rw [instL,substAll,Scope.write,ihf given own,iha given own]
    rfl
  | lam _ _ iha ihb | pi _ _ iha ihb =>
    simp only [specialize] at *
    rw [instL,substAll,Scope.write,iha given own,ihb given.push own.push]
    rfl
  | letE _ _ _ iha ihv ihb =>
    simp only [specialize] at *
    rw [instL,substAll,Scope.write,iha given own,ihv given own,ihb given.push own.push]
    rfl
  | @proj _ s _ _ c i _ v _ ih =>
    simp only [specialize] at *
    rw [instL,substAll,Scope.write,ih given own]
    have same := RecursorSubstitution.projected σ (s.recordAt c).1 (s.recordAt c).2 i v
    rw [given.recordAt] at same
    exact congrArg some same.symm

theorem nested {C : Container} {values : List (T B Γ expr)}
    (given : Supplies σ src dst hidden ls xs 0) (own : Assigned d dst σ ns ls xs 0)
    (atFamily : d.containerOf j = some C) (permitted : C.name ∉ hidden)
    (args : List.Forall₂ (Spells d hidden src ns 0) C.args values) :
    dst.write (specialize ls xs 0 (d.typeApp j 0 [])) =
      some (apply σ (ContainerExpressions.instanceAt src C C.name values)) := by
  apply spelled given own
  simp only [InductDecl.typeApp,atFamily,List.append_nil,Spec.Expr.liftN_zero]
  rw [show C.args.map (fun x => x) = C.args from List.map_id _]
  exact ContainerExpressions.spine (ContainerExpressions.prior permitted) args

theorem supplied (ls : List VLevel) :
    (VLevel.params ls.length).map (VLevel.inst ls) = ls := by
  apply List.ext_getElem
  · simp
  intro i _ valid
  simp [VLevel.params,VLevel.inst,List.getD_eq_getElem?_getD,valid]

theorem ordinary {h : T B Δ head} {ps : List (T B Δ expr)}
    (plain : d.containerOf j = none) (size : ls.length = d.uvars)
    (arity : xs.length = d.nparams) (read : arguments dst xs = some ps)
    (named : dst.constantAt (d.typeName j) ls = memberAt noSorts h (position j)) :
    dst.write (specialize ls xs.reverse 0 (d.typeApp j 0 [])) =
      some (substitute (underHead ps) (memberAt noSorts h (position j))) := by
  have first : (Spec.Expr.bvarsFrom 0 d.nparams).map (specialize ls xs.reverse 0) = xs := by
    simpa [arity] using ArgumentSupply.earlier ls xs.reverse
  rw [InductDecl.typeApp,plain,List.append_nil,ArgumentSupply.spine,first,
    ContainerInstance.specializes]
  apply FamilyViews.write_spine _ read
  change some (UnseenValues.const (dst.constantAt (d.typeName j)
    ((VLevel.params d.uvars).map (VLevel.inst ls)))) = _
  rw [← size,supplied,named]


open ScopedConstructors (product readFields)
open Determined (Telescope)
open Spec.Expr (appN forallTel)
open Spec.Revision.ConstructorTelescopes (canonical domains displayed)

theorem at_indices (d : InductDecl) (j k : Nat) (is : List Spec.Expr) :
    d.typeApp j k is = ((d.typeApp j 0 []).liftN k).appN is := by
  unfold InductDecl.typeApp
  cases d.containerOf j with
  | none =>
    simp only [List.append_nil,Spec.Expr.liftN_appN,Spec.RecursorProducts.shifted,Spec.Expr.appN_append]
    rfl
  | some C =>
    simp only [List.append_nil,Spec.Expr.liftN_appN,List.map_map,Function.comp_def,liftN_zero,
      Spec.Expr.appN_append]
    rfl

variable {x : Var Γ expr} {args is : List Spec.Expr} {vs : List (T B Γ expr)}
    {ts : Telescope B Γ}

theorem applied (given : Supplies σ src dst hidden ls xs k)
    (own : Assigned d dst σ ns ls xs k) (here : ns[j]? = some x)
    (free : ∀ e ∈ is, e.mentions hidden = false) (read : arguments src is = some vs) :
    dst.write (specialize ls xs k (d.typeApp j k is)) =
      some (apply σ (Returned.indices (.var x) vs)) := by
  rw [at_indices,ArgumentSupply.spine,FamilyViews.applied]
  exact FamilyViews.write_spine (own j x here) (given.many free read)

theorem product_type (given : Supplies σ src dst hidden ls xs k)
    (own : Assigned d dst σ ns ls xs k) (here : ns[j]? = some x)
    (free : ∀ e ∈ is, e.mentions hidden = false)
    (external : ∀ a ∈ args, a.mentions hidden = false)
    (read : product is src args = some ts) :
    dst.write (specialize ls xs k (forallTel args (d.typeApp j (k + args.length) is))) =
      some (apply σ (ts.expression x)) := by
  induction args generalizing Γ Δ k with
  | nil =>
    rw [product] at read
    obtain ⟨_,ready,rfl⟩ := Option.map_eq_some_iff.mp read
    exact applied given own here free ready
  | cons a args ih =>
    rw [product] at read
    cases dom : src.write a <;> simp [dom] at read
    cases more : product is src.push args <;> simp [more] at read
    subst ts
    have next := ih given.push own.push (x := .succ x) (by simp [liftOwners,here])
      (fun a h => external a (List.mem_cons_of_mem _ h)) more
    rw [List.length_cons,← Nat.add_assoc,Nat.add_right_comm k args.length]
    exact EveryProduct.written_field.mpr
      ⟨_,_,given.write (external _ List.mem_cons_self) dom,next,rfl⟩

theorem domain (given : Supplies σ src dst hidden ls xs k)
    (own : Assigned d dst σ ns ls xs k) {f : Spec.Field}
    (free : FieldViews.External hidden f) (read : ScopedConstructors.domain src ns f = some t) :
    dst.write (specialize ls xs k (canonical d k f)) = some (apply σ t) := by
  unfold ScopedConstructors.domain at read
  cases original : src.write f.type <;> simp [original] at read
  unfold FieldViews.External at free
  cases kind : f.kind with
  | nonrecursive =>
    rw [kind] at free
    simp [kind] at read
    subst t
    rw [canonical,kind]
    exact given.write free original
  | recursive args j is =>
    rw [kind] at free read
    cases atFamily : ns[j]? <;> simp [atFamily] at read
    cases shape : product is src args <;> simp [shape] at read
    subst t
    rw [canonical,kind]
    exact product_type given own atFamily free.2 free.1 shape

theorem fields (given : Supplies σ src dst hidden ls xs k)
    (own : Assigned d dst σ ns ls xs k) (here : ns[j]? = some x)
    {fs : List Spec.Field} (free : ∀ f ∈ fs, FieldViews.External hidden f)
    (returns : ∀ e ∈ is, e.mentions hidden = false)
    (read : readFields is src ns fs = some ts) :
    dst.write (specialize ls xs k (forallTel (domains d k fs)
      (d.typeApp j (k+fs.length) is))) = some (apply σ (ts.expression x)) := by
  induction fs generalizing Γ Δ k with
  | nil =>
    rw [readFields] at read
    obtain ⟨_,ready,rfl⟩ := Option.map_eq_some_iff.mp read
    exact applied given own here returns ready
  | cons f fs ih =>
    rw [readFields] at read
    cases first : ScopedConstructors.domain src ns f <;> simp [first] at read
    cases more : readFields is src.push (liftOwners ns) fs <;> simp [more] at read
    subst ts
    have next := ih given.push own.push (x := .succ x) (by simp [liftOwners,here])
      (fun a h => free a (List.mem_cons_of_mem _ h)) more
    rw [List.length_cons,← Nat.add_assoc,Nat.add_right_comm k fs.length]
    exact EveryProduct.written_field.mpr
      ⟨_,_,domain given own (free _ List.mem_cons_self) first,next,rfl⟩

end ArgumentOwners
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
