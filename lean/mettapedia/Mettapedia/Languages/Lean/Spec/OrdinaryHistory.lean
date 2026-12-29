module

public import Mettapedia.Languages.Lean.Spec.Versions.RevisionHistory

/-!
# Sequences of individual declarations across editions

The environment that justifies each line contains exactly the preceding
lines in addition to the incoming environment. Later declarations do
not justify earlier ones. The revised history retains its equation
permissions. A historical sequence uses the historical environment
extension judgment with the original projection guard.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.OrdinaryHistory

open Revision (Theory Single History Step Derives)
open _root_.Lean (Name)

inductive Sequence (policy : AxiomPolicy) : Theory → List ConstInfo → Prop
  | empty {t} : Sequence policy t []
  | next {t ci rest} :
      t.env.lookup ci.name = none → isQuotFamily ci.name = false → Single policy t ci →
      Sequence policy (t.append [ci]) rest → Sequence policy t (ci :: rest)

variable {policy : AxiomPolicy} {base : Theory} {ci : ConstInfo} {lines : List ConstInfo}
    {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}

theorem growth (fresh : base.env.lookup ci.name = none) : Revision.Grows base (base.append [ci]) :=
  Theory.grows_append (by simpa using fresh) (by simp)

theorem advance (h : Sequence policy base lines) :
    Relation.ReflTransGen (Step policy) base (base.append lines) := by
  induction h with
  | empty => exact .refl
  | next fresh permitted check _ ih => exact .head (.single fresh permitted check) ih

theorem revised (start : History policy base) (h : Sequence policy base lines) :
    History policy (base.append lines) :=
  (start.transport (advance h)).1

theorem legacy_step (fresh : E.lookup ci.name = none) (ordinary : isQuotFamily ci.name = false)
    (line : Single policy (.legacy pg E eqs) ci) :
    TypedDeclStep true pg policy (E,eqs) (E.extend ci,eqs) := by
  cases line with
  | assumption allow standard scope type =>
    exact .addAxiom _ _ _ _ _ fresh allow
      (fun h => (Revision.canonical_earlier ..).mp (standard h))
      scope (Derives.legacy_iff.mp type)
  | definition safe partialOk scope value type body =>
    exact .addDef _ _ _ _ _ _ fresh ordinary safe partialOk scope value
      (Derives.legacy_iff.mp type) (Derives.legacy_iff.mp body)
  | proof scope value type prop body =>
    exact .addThm _ _ _ _ _ fresh ordinary scope value (Derives.legacy_iff.mp type)
      prop (Derives.legacy_iff.mp body)
  | opaqueValue safe scope _ type body =>
    exact .addOpaque _ _ _ _ _ _ fresh ordinary safe scope
      (Derives.legacy_iff.mp type) (Derives.legacy_iff.mp body)

theorem earlier (h : Sequence policy (.legacy pg E eqs) lines) :
    TypedEnvExt true pg policy (E,eqs) (lines.foldl Env.extend E,eqs) := by
  induction lines generalizing E with
  | nil => exact .refl _
  | cons ci rest ih =>
    cases h with
    | next fresh ordinary ok more =>
      have first := legacy_step (E := E) fresh ordinary ok
      exact TypedEnvExt.trans (.step (.refl _) first) (ih (E := E.extend ci) more)

theorem at_position {before after : List ConstInfo} (h : Sequence policy base (before ++ ci :: after)) :
    Single policy (base.append before) ci := by
  induction before generalizing base with
  | nil => cases h with | next _ _ ok _ => exact ok
  | cons _ _ ih => cases h with | next _ _ _ rest => exact ih rest

theorem fresh (h : Sequence policy base lines) :
    ∀ x ∈ lines, base.env.lookup x.name = none := by
  induction h with
  | empty => simp
  | @next t ci _ free _ _ _ ih =>
    intro x hit
    rcases List.mem_cons.mp hit with rfl | old
    · exact free
    · have unused : (t.env.extend ci).lookup x.name = none := ih _ old
      rw [Env.lookup_extend] at unused
      split at unused
      · contradiction
      · exact unused

theorem distinct (h : Sequence policy base lines) :
    (lines.map ConstInfo.name).Nodup := by
  induction h with
  | empty => exact List.nodup_nil
  | @next t ci _ _ _ _ rest ih =>
    refine List.nodup_cons.mpr ⟨?_,ih⟩
    intro duplicate
    obtain ⟨later,there,same⟩ := List.mem_map.mp duplicate
    have absent : (t.env.extend ci).lookup later.name = none := fresh rest _ there
    rw [same,Env.lookup_extend_self] at absent
    contradiction

end Mettapedia.Languages.Lean.Spec.OrdinaryHistory
