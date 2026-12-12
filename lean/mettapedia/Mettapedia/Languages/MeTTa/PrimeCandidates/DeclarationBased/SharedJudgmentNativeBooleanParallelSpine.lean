module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ApplicationSpine
public import Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased.SharedJudgmentNativeBooleanParallel
import all Init.Prelude

/-!
# Rigid spines for the combined native parallel relation

All four eliminator heads retain their distinct arities. Below those arities,
and for the constructor heads, a parallel development is necessarily structural.
The recovered fields retain authored argument order and every metadata slot.
These are inversion laws for proof-side parallel development, not runtime rules.
-/


@[expose] public section

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.UniverseLevel

set_option autoImplicit false

open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId

namespace Mettapedia.Languages.MeTTa.PrimeCandidates
open Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased
namespace SharedJudgmentNativeBooleanParallel

open Presentation NativeIndexedFamilies

variable {n : Nat}

/-- Arguments are outermost first. -/
def spine (name : DeclName) : List (Tower.Tm n) → Tower.Tm n
  | [] => .const name
  | argument :: rest => .app (spine name rest) argument

def spineHead : Tower.Tm n → Option DeclName
  | .const name => some name
  | .app function _ => spineHead function
  | _ => none

def spineDepth : Tower.Tm n → Nat
  | .app function _ => spineDepth function + 1
  | _ => 0

private theorem spine_eq_constant (name : DeclName) (arguments : List (Tower.Tm n)) :
    spine name arguments = ApplicationSpine.constant name arguments := by
  induction arguments with
  | nil => rfl
  | cons _ _ ih => simp only [spine, ApplicationSpine.constant, ih]

theorem spine_injective (name : DeclName) : Function.Injective (spine (n := n) name) := by
  intro first second same
  apply ApplicationSpine.constant_injective name
  simpa only [spine_eq_constant] using same

@[simp] theorem spineHead_spine (name : DeclName) (arguments : List (Tower.Tm n)) :
    spineHead (spine name arguments) = some name := by
  induction arguments with
  | nil => rfl
  | cons _ _ ih => exact ih

@[simp] theorem spineDepth_spine (name : DeclName) (arguments : List (Tower.Tm n)) :
    spineDepth (spine name arguments) = arguments.length := by
  induction arguments with
  | nil => rfl
  | cons _ _ ih => exact congrArg (fun count => count + 1) ih

/-- None of the four eliminator heads can contract this spine. -/
def Rigidity (name : DeclName) (arity : Nat) : Prop :=
  (name ≠ Intrinsic.eliminateName ∨ arity < 5) ∧
  (name ≠ Intrinsic.identityEliminateName ∨ arity < 6) ∧
  (name ≠ IntrinsicRelator.eliminateName ∨ arity < 9) ∧
  (name ≠ SharedJudgmentNativeBooleanRegion.eliminateName ∨ arity < 4)

private theorem Rigidity.shorten {name : DeclName} {arity : Nat}
    (rigid : Rigidity name (arity + 1)) : Rigidity name arity :=
  ⟨ApplicationSpine.excludes_at_smaller_arity (Nat.le_succ _) rigid.1,
    ApplicationSpine.excludes_at_smaller_arity (Nat.le_succ _) rigid.2.1,
    ApplicationSpine.excludes_at_smaller_arity (Nat.le_succ _) rigid.2.2.1,
    ApplicationSpine.excludes_at_smaller_arity (Nat.le_succ _) rigid.2.2.2⟩

private theorem spine_inversion_aux {source target : Tower.Tm n} (parallel : Par source target) :
    ∀ name arguments, source = spine name arguments →
      Rigidity name arguments.length →
      ∃ arguments', target = spine name arguments' ∧ List.Forall₂ Par arguments arguments' := by
  induction parallel with
  | const original =>
      intro name arguments equality _
      cases arguments with
      | nil => cases equality; exact ⟨[], rfl, .nil⟩
      | cons argument rest => cases equality
  | @app n function function' argument argument' functionStep argumentStep ihFunction _ =>
      intro name arguments equality rigid
      cases arguments with
      | nil => cases equality
      | cons first rest =>
          cases equality
          obtain ⟨rest', shape, arguments⟩ := ihFunction name rest rfl rigid.shorten
          exact ⟨argument' :: rest', by simp only [spine, shape], .cons argumentStep arguments⟩
  | listNil =>
      intro name arguments equality rigid
      exact (ApplicationSpine.excludes_root rigid.1 rfl (equality.trans (spine_eq_constant _ _))).elim
  | listCons =>
      intro name arguments equality rigid
      exact (ApplicationSpine.excludes_root rigid.1 rfl (equality.trans (spine_eq_constant _ _))).elim
  | identity =>
      intro name arguments equality rigid
      exact (ApplicationSpine.excludes_root rigid.2.1 rfl (equality.trans (spine_eq_constant _ _))).elim
  | relNil =>
      intro name arguments equality rigid
      exact (ApplicationSpine.excludes_root rigid.2.2.1 rfl (equality.trans (spine_eq_constant _ _))).elim
  | relCons =>
      intro name arguments equality rigid
      exact (ApplicationSpine.excludes_root rigid.2.2.1 rfl (equality.trans (spine_eq_constant _ _))).elim
  | boolFalse =>
      intro name arguments equality rigid
      exact (ApplicationSpine.excludes_root rigid.2.2.2 rfl (equality.trans (spine_eq_constant _ _))).elim
  | boolTrue =>
      intro name arguments equality rigid
      exact (ApplicationSpine.excludes_root rigid.2.2.2 rfl (equality.trans (spine_eq_constant _ _))).elim
  | _ =>
      intro name arguments equality _
      exact (ApplicationSpine.excludes_headless rfl (equality.trans (spine_eq_constant _ _))).elim



theorem spine_inversion (name : DeclName) (arguments : List (Tower.Tm n))
    (rigid : Rigidity name arguments.length)
    {target : Tower.Tm n} (parallel : Par (spine name arguments) target) :
    ∃ arguments', target = spine name arguments' ∧ List.Forall₂ Par arguments arguments' :=
  spine_inversion_aux parallel name arguments rfl rigid

private theorem spine_related_of_fixed (name : DeclName)
    {arguments target : List (Tower.Tm n)}
    (rigid : Rigidity name arguments.length)
    (parallel : Par (spine name arguments) (spine name target)) :
    List.Forall₂ Par arguments target :=
  ApplicationSpine.related_of_fixed (name := name) (by
    simpa only [spine_eq_constant] using spine_inversion name arguments rigid parallel)

def listPrefix (a p z s : Tower.Tm n) : Tower.Tm n :=
  spine Intrinsic.eliminateName [s, z, p, a]

theorem par_listPrefix
    {a p z s a' p' z' s' : Tower.Tm n}
    (ha : Par a a')
    (hp : Par p p')
    (hz : Par z z')
    (hs : Par s s') :
    Par (listPrefix a p z s) (listPrefix a' p' z' s') :=
  .app (.app (.app (.app (.const _) ha) hp) hz) hs

theorem listPrefix_inversion
    {a p z s result : Tower.Tm n}
    (parallel : Par (listPrefix a p z s) result) :
    ∃ a' p' z' s', result = listPrefix a' p' z' s' ∧
      Par a a' ∧ Par p p' ∧ Par z z' ∧ Par s s' := by
  obtain ⟨arguments, shape, argumentSteps⟩ := spine_inversion Intrinsic.eliminateName
    [s, z, p, a] (by simp only [List.length_cons, List.length_nil, Rigidity]; decide) parallel
  cases argumentSteps with | cons hs rest =>
    cases rest with | cons hz rest =>
      cases rest with | cons hp rest =>
        cases rest with | cons ha rest =>
          cases rest
          exact ⟨_, _, _, _, shape, ha, hp, hz, hs⟩

theorem listPrefix_to_fixed
    {a p z s a' p' z' s' : Tower.Tm n}
    (parallel : Par (listPrefix a p z s) (listPrefix a' p' z' s')) :
    Par a a' ∧ Par p p' ∧ Par z z' ∧ Par s s' := by
  have related := spine_related_of_fixed Intrinsic.eliminateName
    (arguments := [s, z, p, a]) (target := [s', z', p', a'])
    (by simp only [List.length_cons, List.length_nil, Rigidity]; decide) parallel
  simpa only [List.forall₂_cons, List.forall₂_nil_left_iff, eq_self, and_assoc,
    and_left_comm, and_comm, and_true, true_and] using related

def identityPrefix (a x p d y : Tower.Tm n) : Tower.Tm n :=
  spine Intrinsic.identityEliminateName [y, d, p, x, a]

theorem par_identityPrefix
    {a x p d y a' x' p' d' y' : Tower.Tm n}
    (ha : Par a a')
    (hx : Par x x')
    (hp : Par p p')
    (hd : Par d d')
    (hy : Par y y') :
    Par (identityPrefix a x p d y) (identityPrefix a' x' p' d' y') :=
  .app (.app (.app (.app (.app (.const _) ha) hx) hp) hd) hy

theorem identityPrefix_inversion
    {a x p d y result : Tower.Tm n}
    (parallel : Par (identityPrefix a x p d y) result) :
    ∃ a' x' p' d' y', result = identityPrefix a' x' p' d' y' ∧
      Par a a' ∧ Par x x' ∧ Par p p' ∧ Par d d' ∧ Par y y' := by
  obtain ⟨arguments, shape, argumentSteps⟩ := spine_inversion Intrinsic.identityEliminateName
    [y, d, p, x, a] (by simp only [List.length_cons, List.length_nil, Rigidity]; decide) parallel
  cases argumentSteps with | cons hy rest =>
    cases rest with | cons hd rest =>
      cases rest with | cons hp rest =>
        cases rest with | cons hx rest =>
          cases rest with | cons ha rest =>
            cases rest
            exact ⟨_, _, _, _, _, shape, ha, hx, hp, hd, hy⟩

theorem identityPrefix_to_fixed
    {a x p d y a' x' p' d' y' : Tower.Tm n}
    (parallel : Par (identityPrefix a x p d y) (identityPrefix a' x' p' d' y')) :
    Par a a' ∧ Par x x' ∧ Par p p' ∧ Par d d' ∧ Par y y' := by
  have related := spine_related_of_fixed Intrinsic.identityEliminateName
    (arguments := [y, d, p, x, a]) (target := [y', d', p', x', a'])
    (by simp only [List.length_cons, List.length_nil, Rigidity]; decide) parallel
  simpa only [List.forall₂_cons, List.forall₂_nil_left_iff, eq_self, and_assoc,
    and_left_comm, and_comm, and_true, true_and] using related

def relPrefix (a b r p z s xs ys : Tower.Tm n) : Tower.Tm n :=
  spine IntrinsicRelator.eliminateName [ys, xs, s, z, p, r, b, a]

theorem par_relPrefix
    {a b r p z s xs ys a' b' r' p' z' s' xs' ys' : Tower.Tm n}
    (ha : Par a a')
    (hb : Par b b')
    (hr : Par r r')
    (hp : Par p p')
    (hz : Par z z')
    (hs : Par s s')
    (hxs : Par xs xs')
    (hys : Par ys ys') :
    Par (relPrefix a b r p z s xs ys) (relPrefix a' b' r' p' z' s' xs' ys') :=
  .app (.app (.app (.app (.app (.app (.app (.app (.const _) ha) hb) hr) hp) hz) hs) hxs) hys

theorem relPrefix_inversion
    {a b r p z s xs ys result : Tower.Tm n}
    (parallel : Par (relPrefix a b r p z s xs ys) result) :
    ∃ a' b' r' p' z' s' xs' ys', result = relPrefix a' b' r' p' z' s' xs' ys' ∧
      Par a a' ∧ Par b b' ∧ Par r r' ∧ Par p p' ∧ Par z z' ∧ Par s s' ∧ Par xs xs' ∧ Par ys ys' := by
  obtain ⟨arguments, shape, argumentSteps⟩ := spine_inversion IntrinsicRelator.eliminateName
    [ys, xs, s, z, p, r, b, a] (by simp only [List.length_cons, List.length_nil, Rigidity]; decide) parallel
  cases argumentSteps with | cons hys rest =>
    cases rest with | cons hxs rest =>
      cases rest with | cons hs rest =>
        cases rest with | cons hz rest =>
          cases rest with | cons hp rest =>
            cases rest with | cons hr rest =>
              cases rest with | cons hb rest =>
                cases rest with | cons ha rest =>
                  cases rest
                  exact ⟨_, _, _, _, _, _, _, _, shape, ha, hb, hr, hp, hz, hs, hxs, hys⟩

theorem relPrefix_to_fixed
    {a b r p z s xs ys a' b' r' p' z' s' xs' ys' : Tower.Tm n}
    (parallel : Par (relPrefix a b r p z s xs ys) (relPrefix a' b' r' p' z' s' xs' ys')) :
    Par a a' ∧ Par b b' ∧ Par r r' ∧ Par p p' ∧ Par z z' ∧ Par s s' ∧ Par xs xs' ∧ Par ys ys' := by
  have related := spine_related_of_fixed IntrinsicRelator.eliminateName
    (arguments := [ys, xs, s, z, p, r, b, a]) (target := [ys', xs', s', z', p', r', b', a'])
    (by simp only [List.length_cons, List.length_nil, Rigidity]; decide) parallel
  simpa only [List.forall₂_cons, List.forall₂_nil_left_iff, eq_self, and_assoc,
    and_left_comm, and_comm, and_true, true_and] using related

theorem par_nilApp
    {a a' : Tower.Tm n}
    (ha : Par a a') :
    Par (Intrinsic.nilApp a) (Intrinsic.nilApp a') :=
  .app (.const _) ha

theorem nilApp_inversion
    {a result : Tower.Tm n}
    (parallel : Par (Intrinsic.nilApp a) result) :
    ∃ a', result = Intrinsic.nilApp a' ∧
      Par a a' := by
  obtain ⟨arguments, shape, argumentSteps⟩ := spine_inversion Intrinsic.nilName
    [a] (by simp only [List.length_cons, List.length_nil, Rigidity]; decide) parallel
  cases argumentSteps with | cons ha rest =>
    cases rest
    exact ⟨_, shape, ha⟩

theorem nilApp_to_fixed
    {a a' : Tower.Tm n}
    (parallel : Par (Intrinsic.nilApp a) (Intrinsic.nilApp a')) :
    Par a a' := by
  have related := spine_related_of_fixed Intrinsic.nilName
    (arguments := [a]) (target := [a'])
    (by simp only [List.length_cons, List.length_nil, Rigidity]; decide) parallel
  simpa only [List.forall₂_cons, List.forall₂_nil_left_iff, eq_self, and_assoc,
    and_left_comm, and_comm, and_true, true_and] using related

theorem par_consApp
    {a h t a' h' t' : Tower.Tm n}
    (ha : Par a a')
    (hh : Par h h')
    (ht : Par t t') :
    Par (Intrinsic.consApp a h t) (Intrinsic.consApp a' h' t') :=
  .app (.app (.app (.const _) ha) hh) ht

theorem consApp_inversion
    {a h t result : Tower.Tm n}
    (parallel : Par (Intrinsic.consApp a h t) result) :
    ∃ a' h' t', result = Intrinsic.consApp a' h' t' ∧
      Par a a' ∧ Par h h' ∧ Par t t' := by
  obtain ⟨arguments, shape, argumentSteps⟩ := spine_inversion Intrinsic.consName
    [t, h, a] (by simp only [List.length_cons, List.length_nil, Rigidity]; decide) parallel
  cases argumentSteps with | cons ht rest =>
    cases rest with | cons hh rest =>
      cases rest with | cons ha rest =>
        cases rest
        exact ⟨_, _, _, shape, ha, hh, ht⟩

theorem consApp_to_fixed
    {a h t a' h' t' : Tower.Tm n}
    (parallel : Par (Intrinsic.consApp a h t) (Intrinsic.consApp a' h' t')) :
    Par a a' ∧ Par h h' ∧ Par t t' := by
  have related := spine_related_of_fixed Intrinsic.consName
    (arguments := [t, h, a]) (target := [t', h', a'])
    (by simp only [List.length_cons, List.length_nil, Rigidity]; decide) parallel
  simpa only [List.forall₂_cons, List.forall₂_nil_left_iff, eq_self, and_assoc,
    and_left_comm, and_comm, and_true, true_and] using related

theorem par_nilRelApp
    {a b r a' b' r' : Tower.Tm n}
    (ha : Par a a')
    (hb : Par b b')
    (hr : Par r r') :
    Par (IntrinsicRelator.nilRelApp a b r) (IntrinsicRelator.nilRelApp a' b' r') :=
  .app (.app (.app (.const _) ha) hb) hr

theorem nilRelApp_inversion
    {a b r result : Tower.Tm n}
    (parallel : Par (IntrinsicRelator.nilRelApp a b r) result) :
    ∃ a' b' r', result = IntrinsicRelator.nilRelApp a' b' r' ∧
      Par a a' ∧ Par b b' ∧ Par r r' := by
  obtain ⟨arguments, shape, argumentSteps⟩ := spine_inversion IntrinsicRelator.nilRelName
    [r, b, a] (by simp only [List.length_cons, List.length_nil, Rigidity]; decide) parallel
  cases argumentSteps with | cons hr rest =>
    cases rest with | cons hb rest =>
      cases rest with | cons ha rest =>
        cases rest
        exact ⟨_, _, _, shape, ha, hb, hr⟩

theorem nilRelApp_to_fixed
    {a b r a' b' r' : Tower.Tm n}
    (parallel : Par (IntrinsicRelator.nilRelApp a b r) (IntrinsicRelator.nilRelApp a' b' r')) :
    Par a a' ∧ Par b b' ∧ Par r r' := by
  have related := spine_related_of_fixed IntrinsicRelator.nilRelName
    (arguments := [r, b, a]) (target := [r', b', a'])
    (by simp only [List.length_cons, List.length_nil, Rigidity]; decide) parallel
  simpa only [List.forall₂_cons, List.forall₂_nil_left_iff, eq_self, and_assoc,
    and_left_comm, and_comm, and_true, true_and] using related

theorem par_consRelApp
    {a b r h k t u he te a' b' r' h' k' t' u' he' te' : Tower.Tm n}
    (ha : Par a a')
    (hb : Par b b')
    (hr : Par r r')
    (hh : Par h h')
    (hk : Par k k')
    (ht : Par t t')
    (hu : Par u u')
    (hhe : Par he he')
    (hte : Par te te') :
    Par (IntrinsicRelator.consRelApp a b r h k t u he te) (IntrinsicRelator.consRelApp a' b' r' h' k' t' u' he' te') :=
  .app (.app (.app (.app (.app (.app (.app (.app (.app (.const _) ha) hb) hr) hh) hk) ht) hu) hhe) hte

theorem consRelApp_inversion
    {a b r h k t u he te result : Tower.Tm n}
    (parallel : Par (IntrinsicRelator.consRelApp a b r h k t u he te) result) :
    ∃ a' b' r' h' k' t' u' he' te', result = IntrinsicRelator.consRelApp a' b' r' h' k' t' u' he' te' ∧
      Par a a' ∧ Par b b' ∧ Par r r' ∧ Par h h' ∧ Par k k' ∧ Par t t' ∧ Par u u' ∧ Par he he' ∧ Par te te' := by
  obtain ⟨arguments, shape, argumentSteps⟩ := spine_inversion IntrinsicRelator.consRelName
    [te, he, u, t, k, h, r, b, a] (by simp only [List.length_cons, List.length_nil, Rigidity]; decide) parallel
  cases argumentSteps with | cons hte rest =>
    cases rest with | cons hhe rest =>
      cases rest with | cons hu rest =>
        cases rest with | cons ht rest =>
          cases rest with | cons hk rest =>
            cases rest with | cons hh rest =>
              cases rest with | cons hr rest =>
                cases rest with | cons hb rest =>
                  cases rest with | cons ha rest =>
                    cases rest
                    exact ⟨_, _, _, _, _, _, _, _, _, shape, ha, hb, hr, hh, hk, ht, hu, hhe, hte⟩

theorem consRelApp_to_fixed
    {a b r h k t u he te a' b' r' h' k' t' u' he' te' : Tower.Tm n}
    (parallel : Par (IntrinsicRelator.consRelApp a b r h k t u he te) (IntrinsicRelator.consRelApp a' b' r' h' k' t' u' he' te')) :
    Par a a' ∧ Par b b' ∧ Par r r' ∧ Par h h' ∧ Par k k' ∧ Par t t' ∧ Par u u' ∧ Par he he' ∧ Par te te' := by
  have related := spine_related_of_fixed IntrinsicRelator.consRelName
    (arguments := [te, he, u, t, k, h, r, b, a]) (target := [te', he', u', t', k', h', r', b', a'])
    (by simp only [List.length_cons, List.length_nil, Rigidity]; decide) parallel
  simpa only [List.forall₂_cons, List.forall₂_nil_left_iff, eq_self, and_assoc,
    and_left_comm, and_comm, and_true, true_and] using related

theorem lam_inversion {body : Tower.Tm (n + 1)} {target : Tower.Tm n}
    (parallel : Par (.lam body) target) :
    ∃ body', target = .lam body' ∧ Par body body' := by
  cases parallel with | lam inner => exact ⟨_, rfl, inner⟩

theorem pair_inversion {first second target : Tower.Tm n}
    (parallel : Par (.pair first second) target) :
    ∃ first' second', target = .pair first' second' ∧ Par first first' ∧ Par second second' := by
  cases parallel with | pair firstStep secondStep => exact ⟨_, _, rfl, firstStep, secondStep⟩

theorem refl_inversion {term target : Tower.Tm n}
    (parallel : Par (.refl term) target) :
    ∃ term', target = .refl term' ∧ Par term term' := by
  cases parallel with | refl inner => exact ⟨_, rfl, inner⟩

theorem refl_to_fixed {term term' : Tower.Tm n}
    (parallel : Par (.refl term) (.refl term')) : Par term term' := by
  cases parallel with | refl inner => exact inner

def boolPrefix (motive onFalse onTrue : Tower.Tm n) : Tower.Tm n :=
  spine SharedJudgmentNativeBooleanRegion.eliminateName [onTrue, onFalse, motive]

theorem par_boolPrefix {motive onFalse onTrue motive' onFalse' onTrue' : Tower.Tm n}
    (hm : Par motive motive') (hf : Par onFalse onFalse') (ht : Par onTrue onTrue') :
    Par (boolPrefix motive onFalse onTrue) (boolPrefix motive' onFalse' onTrue') :=
  .app (.app (.app (.const _) hm) hf) ht

theorem boolPrefix_inversion {motive onFalse onTrue result : Tower.Tm n}
    (parallel : Par (boolPrefix motive onFalse onTrue) result) :
    ∃ motive' onFalse' onTrue', result = boolPrefix motive' onFalse' onTrue' ∧
      Par motive motive' ∧ Par onFalse onFalse' ∧ Par onTrue onTrue' := by
  obtain ⟨arguments, shape, argumentSteps⟩ := spine_inversion SharedJudgmentNativeBooleanRegion.eliminateName
    [onTrue, onFalse, motive] (by simp only [List.length_cons, List.length_nil, Rigidity]; decide) parallel
  cases argumentSteps with | cons ht rest =>
    cases rest with | cons hf rest =>
      cases rest with | cons hm rest =>
        cases rest
        exact ⟨_, _, _, shape, hm, hf, ht⟩

theorem boolPrefix_to_fixed {motive onFalse onTrue motive' onFalse' onTrue' : Tower.Tm n}
    (parallel : Par (boolPrefix motive onFalse onTrue) (boolPrefix motive' onFalse' onTrue')) :
    Par motive motive' ∧ Par onFalse onFalse' ∧ Par onTrue onTrue' := by
  have related := spine_related_of_fixed SharedJudgmentNativeBooleanRegion.eliminateName
    (arguments := [onTrue, onFalse, motive]) (target := [onTrue', onFalse', motive'])
    (by simp only [List.length_cons, List.length_nil, Rigidity]; decide) parallel
  simpa only [List.forall₂_cons, List.forall₂_nil_left_iff, eq_self, and_assoc,
    and_left_comm, and_comm, and_true, true_and] using related

theorem const_inversion {name : DeclName} {target : Tower.Tm n}
    (parallel : Par (.const name) target) : target = .const name := by
  cases parallel
  rfl

#print axioms spine_injective
#print axioms spine_inversion
#print axioms par_listPrefix
#print axioms listPrefix_inversion
#print axioms listPrefix_to_fixed
#print axioms par_identityPrefix
#print axioms identityPrefix_inversion
#print axioms identityPrefix_to_fixed
#print axioms par_relPrefix
#print axioms relPrefix_inversion
#print axioms relPrefix_to_fixed
#print axioms par_nilApp
#print axioms nilApp_inversion
#print axioms nilApp_to_fixed
#print axioms par_consApp
#print axioms consApp_inversion
#print axioms consApp_to_fixed
#print axioms par_nilRelApp
#print axioms nilRelApp_inversion
#print axioms nilRelApp_to_fixed
#print axioms par_consRelApp
#print axioms consRelApp_inversion
#print axioms consRelApp_to_fixed
#print axioms lam_inversion
#print axioms pair_inversion
#print axioms refl_inversion
#print axioms refl_to_fixed
#print axioms boolPrefix_inversion
#print axioms boolPrefix_to_fixed
#print axioms const_inversion

end SharedJudgmentNativeBooleanParallel
end Mettapedia.Languages.MeTTa.PrimeCandidates
