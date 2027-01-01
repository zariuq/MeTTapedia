module

public import Mettapedia.Languages.Lean.Spec.MethodApplication

/-!
# Typing the equations generated for a whole family

Each present constructor determines one method by its position, with
the method of a different constructor at a different position. Both
sides of its computation equation are checked in the signature before
registration. Authorization to compute is still a separate decision.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.RecursorEquations

open Expr Lean4Lean Revision Block
open Recursors (Policy inferred declared)
open RecursorApplication (Installed)
open Revision.Layout (Permissions Formation Resident Verified Request)
open Theory (RuleTyped)

variable {t : Theory} {r : Request} {q : Policy} {α : AxiomPolicy}
    {E : Env} {pg : ProjGuardPolicy} {eqs : Equation → Prop} {index : Permissions}
    {i m : Nat} {c : Constructor}

theorem row (stage : Installed t r q) (hit : r.d.ctors[m]? = some (i,c)) :
    RuleTyped t {q.equation r.d m i c with isUnsafe := r.isUnsafe} := by
  let eq := q.equation r.d m i c
  have entry := List.mem_of_getElem? hit
  have doms := RecursiveCalls.domains stage entry
  have lhs := RecursiveCalls.left stage entry
  have rhs := MethodApplication.right stage hit
  rw [← List.append_nil (RecursiveCalls.binders r.d q c).reverse] at lhs rhs
  have left : Derives t eq.uvars r.safety [] eq.lhs eq.lhs eq.type :=
    TelescopeMovement.abstract_terms doms lhs
  have right : Derives t eq.uvars r.safety [] eq.rhs eq.rhs eq.type :=
    TelescopeMovement.abstract_terms doms rhs
  have a := (left.forget (fun _ => stage.closed)).closedLevels
  have b := (right.forget (fun _ => stage.closed)).closedLevels
  exact ⟨⟨a.1,b.1,a.2.2⟩,left,right⟩

theorem rules (stage : Installed t r q) :
    ∀ df ∈ q.equations r.d r.isUnsafe, RuleTyped t df := by
  intro df found
  unfold Policy.equations at found
  split at found
  · obtain ⟨⟨⟨j,c⟩,m⟩,there,rfl⟩ := List.mem_map.mp found
    exact row stage (List.mk_mem_zipIdx_iff_getElem?.mp there)
  · cases found

/-- This covers the equations before the per-family permission
filter. Filtering never has to hide an ill-typed equation. -/
theorem revised (ok : t.Valid) (block : Family α t r) :
    ∀ df ∈ r.computations, RuleTyped (signature t r) df := by
  obtain ⟨a,rest,found,_,records⟩ := block.shape.2
  rw [Request.computations,found]
  exact rules (RecursorApplication.revised ok block records)

theorem earlier (closed : EnvClosed E eqs) (block : Verified .v436 pg α E eqs r index) :
    ∀ df ∈ r.d.iotaRules.map (fun df => {df with isUnsafe := r.isUnsafe}),
      RuleTyped (.legacy pg (r.after E) eqs) df := by
  rw [← Recursors.legacy_equations]
  exact rules (RecursorApplication.earlier closed block)

/-- The revised reference step needs no additional proof searches
on the generated recursors or equations. All obligations on the
input name space, permissions and the data stay in force. -/
theorem step (ok : t.Valid)
    (shape : Request.Matches .v438 r)
    (inherited : r.Inherited t.index) (known : r.known (r.extend t.index))
    (permitted : r.isUnsafe = true → α.allowUnsafe = true)
    (fresh : ∀ ci ∈ r.records, t.env.lookup ci.name = none)
    (distinct : (r.records.map ConstInfo.name).Nodup)
    (reserved : ∀ ci ∈ r.records, isQuotFamily ci.name = false)
    (formed : Formation .v438 (familyJ t r.safety) (Available t r.safety)
      (familyJ (t.append (typeInfos r.d r.isUnsafe)) r.safety) r.d r.isUnsafe)
    (laid : LaidOut (Available t r.safety) r.d) :
    Step α t (addFamily t r) := by
  have block := RecursorFormation.revised ok shape inherited known permitted fresh distinct
    reserved formed laid
  exact .inductiveBlock block (revised ok block)

end Mettapedia.Languages.Lean.Spec.RecursorEquations
