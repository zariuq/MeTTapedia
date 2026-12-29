module

public import Mettapedia.Languages.Lean.Spec.PublicFormation
import Mathlib.Data.List.Forall2
public import Mettapedia.Languages.Lean.Spec.Versions.FamilyTerms

/-!
# Substituting a family of fresh type formers

First each variable is replaced by the corresponding type constant
applied to the common parameters. That substitution is typed before
constructors or new computation equations have been installed. A
subsequent field may depend on all preceding fields.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.FamilyAssignment

open Lean4Lean (VLevel)
open Expr ProductFormation
open Revision (Theory Derives familyJ)
open _root_.Lean (DefinitionSafety)

variable {t : Theory} {s : DefinitionSafety} {U i : Nat} {Γ before types args xs ys : List Expr}
    {x y T : Expr} {d : InductDecl} {v : VLevel}

/-- A simultaneous substitution for independent variables under
an arbitrary telescope of additional, possibly dependent, locals. -/
theorem substitute
    (closed : EnvClosed t.visible t.equations)
    (given : List.Forall₂ (fun A a => (familyJ t s).HasType U Γ a A) types args)
    (proof : familyJ t s U (before ++ independent types ++ Γ) x y T) :
    familyJ t s U (under args before ++ Γ)
      (x.substAll args 0 before.length) (y.substAll args 0 before.length)
      (T.substAll args 0 before.length) := by
  induction given generalizing before with
  | nil => simpa only [under_empty,independent,List.append_nil,substAll_nil,liftN_zero] using proof
  | @cons domain arg types values has rest ih =>
    let A := domain.liftN types.length
    have previous := ih (before := before ++ [A])
      (by simpa only [A,independent,List.append_assoc,List.singleton_append] using proof)
    have fits : Derives t U s (Γ.map .cdecl) arg arg (A.substAll values 0) := by
      unfold A
      rw [List.Forall₂.length_eq rest,fillGap]
      exact has
    have result := Derives.supply (d := .cdecl (A.substAll values 0)) (a := arg)
      closed fits previous (single before Γ values A arg)
    simpa only [familyJ,substAll_cons,List.length_append,List.length_cons,List.length_nil] using result

theorem telescope
    (closed : EnvClosed t.visible t.equations)
    (given : List.Forall₂ (fun A a => (familyJ t s).HasType U Γ a A) types args)
    (valid : (familyJ t s).TelWF U (before ++ independent types ++ Γ) xs) :
    (familyJ t s).TelWF U (under args before ++ Γ) (domains args before.length xs) := by
  induction xs generalizing before with
  | nil => trivial
  | cons a xs ih =>
    obtain ⟨⟨u,first⟩,remaining⟩ := valid
    exact ⟨⟨u,substitute closed given first⟩,ih (before := a::before) remaining⟩

theorem arguments
    (closed : EnvClosed t.visible t.equations)
    (given : List.Forall₂ (fun A a => (familyJ t s).HasType U Γ a A) types args)
    (valid : (familyJ t s).ArgsWF U (before ++ independent types ++ Γ) xs ys) :
    (familyJ t s).ArgsWF U (under args before ++ Γ)
      (xs.map (fun x => x.substAll args 0 before.length)) (domains args before.length ys) := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => trivial
    | cons => cases valid
  | cons a xs ih =>
    cases ys with
    | nil => cases valid
    | cons A ys =>
      have first := substitute closed given valid.1
      have tail := ih valid.2
      have same := consume ys args a before.length 0
      rw [Nat.add_zero] at same
      rw [same] at tail
      exact ⟨first,tail⟩

/-- Only the public type records enter this environment. -/
def headers (t : Theory) (d : InductDecl) := t.append (Block.typeInfos d false)

structure Source (t : Theory) (d : InductDecl) : Prop where
  current : OrdinaryProducts.Ready t
  members : PublicFormation.Formed t d
  ordinary : d.norig = d.ntypes
  transparent : PublicFormation.Stated d
  levels : ∀ ty ∈ d.types, ty.type.LevelWF d.uvars
  fresh : ∀ ci ∈ Block.typeInfos d false, t.env.lookup ci.name = none
  distinct : ((Block.typeInfos d false).map ConstInfo.name).Nodup

theorem Source.growth (src : Source t d) : Revision.Grows t (headers t d) :=
  Revision.Theory.grows_append src.fresh src.distinct

theorem Source.public_part (src : Source t d) : PublicFormation.publicTypes d = d.types := by
  rw [PublicFormation.publicTypes,src.ordinary,InductDecl.ntypes,List.take_length]

theorem Source.exact_type (src : Source t d) {ty : InductiveType} (atType : ty ∈ d.types) :
    ty.type = forallTel d.params (signature ty) :=
  (src.transparent ty (src.public_part.symm ▸ atType)).trans (forallTel_append ..)


theorem same_view (u : Theory) (cs : List ConstInfo)
    (visible : ∀ ci ∈ cs, ci.hideProof = ci) :
    (u.append cs).visible = cs.foldl Env.extend u.visible := by
  induction cs generalizing u with
  | nil => rfl
  | cons c cs ih =>
    change ((u.append [c]).append cs).visible = _
    rw [ih _ (fun ci h => visible ci (List.mem_cons_of_mem _ h)),ProjectionFree.next_view]
    have same : ProjectionFree.shown u.revision c = c := by
      cases u.revision with
      | v436 => rfl
      | v438 => exact visible c List.mem_cons_self
    rw [same]
    rfl

theorem view (t : Theory) (d : InductDecl) :
    (headers t d).visible = (Block.typeInfos d false).foldl Env.extend t.visible := by
  refine same_view t _ ?_
  intro ci hit
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hit
  rfl

theorem Source.closed (src : Source t d) :
    EnvClosed (headers t d).visible (headers t d).equations := by
  have same : (headers t d).equations = t.equations := by
    funext df
    exact propext ⟨fun ⟨o,h,_⟩ => ⟨o,h,src.current.active h⟩,src.growth.laws⟩
  rw [same,view t d]
  apply src.current.closed.foldl_extend
  · intro ci hit
    obtain ⟨ty,mem,rfl⟩ := List.mem_map.mp hit
    have formed := (src.members.2 (fun _ => False) ty mem).2.2.2
    rw [d.container_of_take mem] at formed
    obtain ⟨_,ok⟩ := formed
    exact (TypedDefEq.closedN src.current.closed
      (Derives.forget (fun _ => src.current.closed) ok) trivial).1
  · intro ci hit
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hit
    rfl

theorem Source.supplied (src : Source t d) {ty : InductiveType} (atType : ty ∈ d.types) :
    (familyJ (headers t d) .safe).HasType d.uvars d.params.reverse (meaning d ty) (signature ty) := by
  let ci := Block.typeInfo d false ty
  have present : ty ∈ PublicFormation.publicTypes d := src.public_part.symm ▸ atType
  have member : ci ∈ Block.typeInfos d false := List.mem_map_of_mem present
  have found : (headers t d).visible.lookup ty.name = some ci := by
    rw [view t d]
    exact Env.lookup_foldl_extend_of_mem src.distinct member
  have ok : constAllowed .safe ci := ⟨(fun h => nomatch h),fun h => nomatch h⟩
  have wf : ci.type.LevelWF ci.uvars := src.levels ty atType
  have params : ∀ l ∈ VLevel.params d.uvars, l.WF d.uvars := fun _ h => VLevel.params_wf h
  have typed : Derives (headers t d) d.uvars .safe []
      (.const ty.name (VLevel.params d.uvars)) (.const ty.name (VLevel.params d.uvars))
      (ty.type.instL (VLevel.params d.uvars)) :=
    .constDF found ok wf params params VLevel.params_length (forall₂_equiv_refl _)
  rw [(src.levels ty atType).instL_params,src.exact_type atType] at typed
  have applied := typed.openTel src.closed
  rw [meaning,d.container_of_take present]
  simpa only [familyJ,Block.Judgment.HasType,List.append_nil,InductDecl.nparams,liftN] using applied

theorem Source.assignment (src : Source t d) :
    List.Forall₂ (fun A a => (familyJ (headers t d) .safe).HasType d.uvars d.params.reverse a A)
      (parameters d) (values d) := by
  suffices ∀ ts : List InductiveType, (∀ τ ∈ ts, τ ∈ d.types) →
    List.Forall₂ (fun A a => (familyJ (headers t d) .safe).HasType d.uvars d.params.reverse a A)
      (ts.map signature) (ts.map (meaning d)) from this _ (fun _ h => List.mem_reverse.mp h)
  intro ts
  induction ts with
  | nil => exact fun _ => .nil
  | cons _ _ ih =>
    intro keep
    exact .cons (src.supplied (keep _ List.mem_cons_self)) (ih (fun _ h => keep _ (List.mem_cons_of_mem _ h)))


open FamilyDomains (staged)
open PublicFormation (publicTypes)

theorem staged_reverse (ts : List InductiveType) (prior : List Expr) :
    (staged prior.length ts).reverse ++ independent prior =
      independent (ts.reverse.map signature ++ prior) := by
  induction ts generalizing prior with
  | nil => rfl
  | cons ty ts ih =>
    rw [staged,List.reverse_cons,List.reverse_cons,List.map_append,List.map_singleton,
      List.append_assoc,List.append_assoc,List.singleton_append,List.singleton_append]
    exact ih (signature ty :: prior)

theorem order (d : InductDecl) :
    (d.params ++ staged 0 d.types).reverse = locals d ++ d.params.reverse := by
  have families := staged_reverse d.types []
  rw [List.length_nil,independent,List.append_nil,List.append_nil] at families
  rw [List.reverse_append,families]
  rfl

theorem Source.order (src : Source t d) :
    (d.params ++ staged 0 (publicTypes d)).reverse = locals d ++ d.params.reverse := by
  rw [src.public_part,FamilyAssignment.order]

/-- A judgment on a field is valid after substituting all type
formers. Earlier fields are transformed at their own depths. -/
theorem Source.substitute (src : Source t d)
    (proof : familyJ t .safe d.uvars
      (before ++ (d.params ++ staged 0 (publicTypes d)).reverse) x y T) :
    familyJ (headers t d) .safe d.uvars (region d before)
      (x.substAll (values d) 0 before.length) (y.substAll (values d) 0 before.length)
      (T.substAll (values d) 0 before.length) := by
  rw [src.order,← List.append_assoc] at proof
  exact FamilyAssignment.substitute (before := before) src.closed src.assignment
    (Derives.weakenTheory src.growth proof)

theorem substAll_appN (e : Expr) (xs values : List Expr) (k : Nat) :
    (e.appN xs).substAll values 0 k =
      (e.substAll values 0 k).appN (xs.map (fun x => x.substAll values 0 k)) := by
  induction xs generalizing e with
  | nil => rfl
  | cons _ _ ih => rw [appN_cons,ih]; rfl

/-- The constructor result identifies the declared family even
under a telescope of dependent fields. -/
theorem Source.result (src : Source t d) (inside : i < d.ntypes)
    (proof : familyJ t .safe d.uvars
      (before ++ (d.params ++ staged 0 (publicTypes d)).reverse)
      ((Expr.bvar (before.length + (d.ntypes-1-i))).appN xs)
      ((Expr.bvar (before.length + (d.ntypes-1-i))).appN xs) (.sort v)) :
    let actual := d.typeApp i before.length
      (xs.map (fun x => x.substAll (values d) 0 before.length))
    (familyJ (headers t d) .safe).HasType d.uvars (region d before) actual (.sort v) := by
  have step := src.substitute proof
  have restored : ((Expr.bvar (before.length + (d.ntypes-1-i))).appN xs).substAll
      (values d) 0 before.length =
      d.typeApp i before.length (xs.map (fun x => x.substAll (values d) 0 before.length)) := by
    rw [substAll_appN,substAll_bvar,ite_eq_right (by omega),Nat.add_sub_cancel_left,
      at_family d i inside,Option.map_some,Option.getD_some,family_shift,family_appended]
  rw [restored] at step
  exact step

end Mettapedia.Languages.Lean.Spec.FamilyAssignment
