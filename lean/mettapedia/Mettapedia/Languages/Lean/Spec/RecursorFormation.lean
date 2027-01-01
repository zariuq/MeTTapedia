module

public import Mettapedia.Languages.Lean.Spec.MethodConclusion

/-!
# Recursor types follow from the checked formation stages

A declared or inferred elimination policy fixes the actual recursor
records. Their types and universe bounds follow in the environment
containing just the data. This removes a separate typing premise
from both versions of family admission. Computation equations are
a different question, asked after installation of the recursors.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.RecursorFormation

open Expr Lean4Lean Revision Block
open Revision.Layout (Permissions Formation Resident Verified Request)
open ConstructorStage (Data)
open Recursors (Policy inferred declared)

variable {v : Revision} {t : Theory} {r : Request} {p : AxiomPolicy}
    {E : Env} {pg : ProjGuardPolicy} {eqs : Equation → Prop} {index : Permissions}
    {old : InductDecl → Prop}

theorem policy (shape : Request.Matches v r) :
    ∃ q : Policy, r.recs = (List.range r.d.ntypes).map (q.record r.d r.isUnsafe) := by
  cases v with
  | v436 =>
    refine ⟨inferred r.d,?_⟩
    rw [show (inferred r.d).record r.d r.isUnsafe = recInfo r.d r.isUnsafe from
      funext (Recursors.record_eq r.d r.isUnsafe)]
    exact shape.2.2.2
  | v438 =>
    obtain ⟨a,_,_,_,records⟩ := shape.2
    exact ⟨declared a,records⟩

theorem checked (stage : Data t r) (shape : Request.Matches v r) :
    ∀ ci ∈ r.recs, ci.type.LevelWF ci.uvars ∧
      ∃ u, Derives t ci.uvars r.safety [] ci.type ci.type (.sort u) := by
  obtain ⟨q,records⟩ := policy shape
  rw [records]
  intro ci present
  obtain ⟨i,m,rfl⟩ := List.mem_map.mp present
  have found := List.getElem?_eq_getElem (show i < r.d.types.length from List.mem_range.mp m)
  exact ⟨MethodConclusion.levels stage found q,MethodConclusion.typed stage found q⟩

theorem stage (closed : EnvClosed t.visible t.equations)
    (active : ∀ ⦃o df⦄, t.registered o df → t.enabled df o)
    (shape : Request.Matches v r)
    (fresh : ∀ ci ∈ r.records, t.env.lookup ci.name = none)
    (distinct : (r.records.map ConstInfo.name).Nodup)
    (formed : Formation v (familyJ t r.safety) old
      (familyJ (t.append (typeInfos r.d r.isUnsafe)) r.safety) r.d r.isUnsafe) :
    Data (t.append r.base) r := by
  have part : r.base.Sublist r.records := List.sublist_append_left _ _
  exact ConstructorStage.current closed active shape.1 (fun ci m => fresh ci (part.subset m))
    (distinct.sublist (part.map ConstInfo.name)) formed

theorem revised (ok : t.Valid)
    (shape : Request.Matches .v438 r)
    (inherited : r.Inherited t.index) (known : r.known (r.extend t.index))
    (permitted : r.isUnsafe = true → p.allowUnsafe = true)
    (fresh : ∀ ci ∈ r.records, t.env.lookup ci.name = none)
    (distinct : (r.records.map ConstInfo.name).Nodup)
    (reserved : ∀ ci ∈ r.records, isQuotFamily ci.name = false)
    (formed : Formation .v438 (familyJ t r.safety) (Available t r.safety)
      (familyJ (t.append (typeInfos r.d r.isUnsafe)) r.safety) r.d r.isUnsafe)
    (laid : LaidOut (Available t r.safety) r.d) :
    Family p t r :=
  ⟨shape,inherited,known,permitted,fresh,distinct,reserved,formed,laid,
    checked (stage ok.hidden ok.active shape fresh distinct formed) shape⟩

theorem earlier (closed : EnvClosed E eqs)
    (shape : Request.Matches .v436 r)
    (permitted : r.isUnsafe = true → p.allowUnsafe = true)
    (fresh : ∀ ci ∈ r.records, E.lookup ci.name = none)
    (distinct : (r.records.map ConstInfo.name).Nodup)
    (reserved : ∀ ci ∈ r.records, isQuotFamily ci.name = false)
    (formed : Formation .v436 (familyJ (.legacy pg E eqs) r.safety)
      (Resident index .v436 E eqs r.safety)
      (familyJ ((Theory.legacy pg E eqs).append (typeInfos r.d r.isUnsafe)) r.safety) r.d r.isUnsafe)
    (laid : LaidOut (Resident index .v436 E eqs r.safety) r.d) :
    Verified .v436 pg p E eqs r index := by
  let t := Theory.legacy pg E eqs
  have ctx : EnvClosed t.visible t.equations := by
    rw [Theory.legacy_equations]
    exact closed
  have active : ∀ ⦃o df⦄, t.registered o df → t.enabled df o := by
    intro o df m
    cases m.1
    rfl
  have start := stage (t := t) ctx active shape fresh distinct formed
  refine ⟨shape,permitted,fresh,distinct,reserved,?_,laid,?_⟩
  · exact formed.mono (fun _ _ _ _ _ h => Derives.legacy_iff.mp h) (fun _ => id)
      (fun _ _ _ _ _ h => Derives.legacy_iff.mp h)
  · intro ci m
    obtain ⟨wf,u,judgment⟩ := checked start shape ci m
    exact ⟨wf,u,Derives.legacy_iff.mp judgment⟩

end Mettapedia.Languages.Lean.Spec.RecursorFormation
