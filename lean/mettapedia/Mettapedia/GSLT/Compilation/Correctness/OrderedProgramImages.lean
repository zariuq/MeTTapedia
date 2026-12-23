module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedImageControls
public import Mettapedia.GSLT.Compilation.Correctness.DerivedBlockObservations

/-!
# Ordered rule transport in a selected program

A plan is partial. Every accepted occurrence emits one event and
preserves the local sequence of calls. On a stage family this claim
about a root applies for every selection order of the machine.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open AuthoredStages AuthoredStages.Derived

namespace AuthoredStages.Derived.Ordered

open CertifiedStages (ModuleAt Request)

theorem Plan.unit (f : Plan) (A B : Stage) : UnitCost (f.action A B) := by
  intro x y e h p hit
  dsimp only [action] at hit
  split at hit
  · unfold emit at hit
    split at hit
    · obtain rfl := Option.some.inj hit
      rfl
    · contradiction
  · contradiction

/-- A fixed accepted image has the same number of commitments
regardless of the number of premises of each event. -/
theorem Plan.length (f : Plan) (A B : Stage) {x y : State A}
    (p : Trace A x y) (q : Trace B (f.term x) (f.term y))
    (hit : Action.walk (f.action A B) p = some q) : q.pathLength _ = p.pathLength _ :=
  (unit_iff _).mp (f.unit A B) p q hit

theorem Plan.module_image {s t : ModuleGrammar.Files String} {i j : Request}
    (f : Plan) (X : ModuleAt s i) (Y : ModuleAt t j) (c : Call)
    (ok : accepts f X.definition Y.definition c)
    (env next : Engine.RelationEnv) (u v : Nat → Bool) (m n : ScopedContexts.Reading) :
    ScopedContexts.fires m u (X.result env).program c.start c.proof c.finish ∧
    ScopedContexts.fires n v (Y.result next).program
      (f.term c.start) (f.proof c.proof) (f.term c.finish) := by
  obtain ⟨left,right⟩ := (accepts_iff.mp ok).sound env next
  rw [X.firings,Y.firings]
  constructor
  · cases m with
    | presentation => exact left
    | equational => exact stepValid_equational_of_presentation _ _ left
  · cases n with
    | presentation => exact right
    | equational => exact stepValid_equational_of_presentation _ _ right

end AuthoredStages.Derived.Ordered

namespace ReceivingOrigins.EntryFirings.Images

open AuthoredStages.Derived.Ordered (accepts)
open ContextSubstitution (substitute lift)
open Control.OperatorTemplates (substitution shift)

theorem beneath {k : CollType} {n m : Nat} (v : View) (t : Pattern) (σ : Context n m) :
    (plan k v).term (under 1 t σ) =
      substitute (lift 1 ((plan k v).term ∘ σ.val)) ((plan k v).term t) := by
  change Control.OperatorTemplates.term (v.images k) (under 1 t σ) = _
  unfold under
  rw [substitution]
  congr 1
  funext i
  simp only [Function.comp_apply,lift]
  split
  · rfl
  · exact shift _ _ _ _

/-- A whole family with the same parsed installation and arbitrary
well-scoped assignments to both fields. The receiving proof tree is
determined from the source occurrence, including the Give child. -/
theorem assigned {files : ModuleGrammar.Files String} {request : CertifiedStages.Request}
    {k : CollType} (X : CertifiedStages.ModuleAt files request) (installed : X.definition = language k)
    {n m : Nat} (x y : Pattern) (left : x.isWellScopedAt (n+1)) (right : y.isWellScopedAt (n+1))
    (σ : Context n m) (v : View) (display : Option String) (order : Nat → Bool) :
    let f := plan k v
    let a := nested display (ask k (under 1 x σ) (under 1 y σ))
    let specialize := fun p => substitute (lift 1 (f.term ∘ σ.val)) (f.term p)
    let hit := ScopedContexts.fires .equational order (X.result .empty).program
    a.start.isWellScopedAt m ∧ (f.send a).start.isWellScopedAt m ∧
    accepts f X.definition X.definition a ∧
    f.send a = nested display (ask k (specialize x) (specialize y)) ∧
    hit a.start a.proof a.finish ∧ hit (f.term a.start) (f.proof a.proof) (f.term a.finish) := by
  intro f a specialize hit
  have scope : a.start.isWellScopedAt m := by
    simp [a,nested,BindingField.Schema.wrap,ask,pack,Pattern.isWellScopedAt,
      Pattern.isWellScopedListAt,(local_binders 1 σ left).1,(local_binders 1 σ right).1]
  have ok : accepts f X.definition X.definition a := by
    rw [installed]
    exact all_terms k v display _ _
  refine ⟨scope,f.natural.scopedAt scope,ok,?_,f.module_image X X a ok .empty .empty
    order order .equational .equational⟩
  dsimp only [a,specialize,f]
  rw [send_nested,(sent k v _ _).1,beneath,beneath]

#print axioms Ordered.Plan.length
#print axioms Ordered.Plan.module_image
#print axioms assigned

end ReceivingOrigins.EntryFirings.Images
end Mettapedia.GSLT.Compilation.Correctness
