import Mettapedia.GSLT.Compilation.Correctness.OrderedProgramImages
import Mettapedia.GSLT.Compilation.Correctness.OrderedImageDomain
import Mettapedia.GSLT.Compilation.Correctness.OpenRepeatedPremises

/-!
# Ordered interpretation on the verified input file

Every tree here is read from the same parsed installation. Two entries
of a collection may themselves contain arbitrary free and bound names.
The whole request, including the child's bindings, is transported
through the local scope of Body.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.EntryFirings.Images

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match
open AuthoredStages AuthoredStages.Derived
open AuthoredStages.Derived.Ordered (accepts accepts_iff Linked Call Plan)
open CertifiedStages.Partitions (first)
open ContextSubstitution (substitute lift)

/-- The input file supplies the installed declarations. No stage or
admission premise is required from the client. -/
theorem from_text (k : CollType) :
    ∃ a : Input k, first (owner k) = some a ∧
    ∀ {n m} (x y : Pattern), x.isWellScopedAt (n+1) → y.isWellScopedAt (n+1) →
    ∀ (σ : Context n m) (v : View) (display : Option String) (order : Nat → Bool),
      let f := plan k v
      let c := nested display (ask k (under 1 x σ) (under 1 y σ))
      let specialize := fun p => substitute (lift 1 (f.term ∘ σ.val)) (f.term p)
      let hit := ScopedContexts.fires .equational order (a.result .empty).program
      c.start.isWellScopedAt m ∧ (f.send c).start.isWellScopedAt m ∧
      accepts f a.definition a.definition c ∧
      f.send c = nested display (ask k (specialize x) (specialize y)) ∧
      hit c.start c.proof c.finish ∧ hit (f.term c.start) (f.proof c.proof) (f.term c.finish) := by
  obtain ⟨a,choice,installed⟩ := received k
  exact ⟨a,choice,fun x y left right σ v display order =>
    assigned a installed x y left right σ v display order⟩

/-- Agreement with the origin-carrying producer. This records the
actual output position as well as the ordered derivation. -/
theorem rows (k : CollType) :
    ∃ a : Input k, first (owner k) = some a ∧
    ∀ r : Row k,
      let f := plan k r.view
      accepts f a.definition a.definition (observeAt r.source) ∧
      accepts f a.definition a.definition (askAt r.source) ∧
      f.send (observeAt r.source) = observeAt r ∧
      produce a r r.source.ask = some ⟨r.descendant,(f.send (askAt r.source)).proof⟩ := by
  obtain ⟨a,choice,installed⟩ := received k
  refine ⟨a,choice,fun r => ?_⟩
  obtain ⟨see,ask,yes,also⟩ := row_images r
  dsimp only
  rw [installed,ask]
  exact ⟨yes,also,see,(produce_iff choice r _ _).mpr ⟨rfl,by rw [r.exact_image]; simp,rfl⟩⟩

def twice (t : Pattern) : Call :=
  ⟨1,Twice.same t,Twice.proof t t (returns t) (returns t),done⟩

theorem take (t : Pattern) (next : Bool) :
    Ordered.extract (Twice.frame next) (Twice.before next t t) Twice.asks
      (Twice.field t t (returns t)) = some (leaf t,Twice.assign t t) := by
  have ends : stepEndpoints Twice.asks = some (ret (.fvar "x"),.fvar "y") := rfl
  have depth : Inputs.schematic.level (Twice.frame next) Twice.asks = 0 := by cases next <;> rfl
  have sent : Inputs.schematic.request? (Twice.frame next) (Twice.before next t t) 0
      (ret (.fvar "x")) (Twice.assign t t) = some (ret t) := Twice.sent next t t
  have reply : [("y",t)] ∈ Inputs.schematic.outputs (Twice.frame next) 0 (.fvar "y") t
      (Inputs.schematic.enter? (Twice.before next t t) (ret (.fvar "x")) (Twice.assign t t)) :=
    Twice.replied next t t
  have merge : Inputs.schematic.resolve? (Twice.before next t t)
      (ret (.fvar "x")) [("y",t)] (Twice.assign t t) = some (Twice.assign t t) :=
    Twice.reconciled next t t
  simp only [Twice.field,Ordered.extract,Ordered.schematic,ends,depth,sent,reply,merge,
    guard,Option.bind_eq_bind,Option.bind_some,ite_true,Option.pure_def]
  rfl

theorem twice_read (k : CollType) (t : Pattern) :
    (twice t).read (language k) = some [leaf t,leaf t] := by
  have ordered : Ordered.ordered (Inputs.schematic.start Twice.rule) (Twice.initial t)
      Twice.rule.premises [Twice.field t t (returns t),Twice.field t t (returns t)] =
      some ([leaf t,leaf t],Twice.assign t t) := by
    change Ordered.ordered (Twice.frame false) (Twice.before false t t) [Twice.asks,Twice.asks]
      [Twice.field t t (returns t),Twice.field t t (returns t)] = _
    rw [Ordered.ordered,take]
    change ((Ordered.ordered (Twice.frame true) (Twice.before true t t) [Twice.asks]
      [Twice.field t t (returns t)]).bind fun rest => some (leaf t :: rest.1,rest.2)) = _
    rw [Ordered.ordered,take]
    rfl
  have endAt : ruleReduct? Twice.rule (Twice.assign t t) .schematic = some done := rfl
  simp only [Call.read,twice,Twice.proof,Ordered.children,Ordered.schematic,Twice.declared,
    Twice.entry,ordered,endAt,guard,Option.bind_eq_bind,Option.bind_some,ite_true,Option.pure_def]

theorem twice_linked (k : CollType) (v : View) (t : Pattern) :
    Linked (plan k v) (language k) (language k) (twice t) := by
  have hit : (plan k v).send (twice t) = twice ((plan k v).term t) := by cases v <;> rfl
  have child : (plan k v).send (leaf t) = leaf ((plan k v).term t) := by cases v <;> rfl
  refine .rule (twice_read k t) ?_ ?_
  · simp only [hit,twice_read,List.map_cons,List.map_nil,child]
  · intro c mem
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at mem
    exact mem.symm ▸ inner k v t

theorem repeated_from_text (k : CollType) :
    ∃ a : Input k, first (owner k) = some a ∧
    ∀ (t : Pattern) (v : View) (display : Option String) (order : Nat → Bool),
      let f := plan k v
      let c := nested display (twice t)
      let hit := ScopedContexts.fires .equational order (a.result .empty).program
      accepts f a.definition a.definition c ∧
      hit c.start c.proof c.finish ∧ hit (f.term c.start) (f.proof c.proof) (f.term c.finish) := by
  obtain ⟨a,choice,installed⟩ := received k
  refine ⟨a,choice,?_⟩
  intro t v display order f c hit
  have ok : accepts f a.definition a.definition c := by
    rw [installed,accepts_iff]
    refine .rule (nested_read k display (twice t) rfl) ?_ ?_
    · unfold c f
      rw [send_nested,nested_read _ _ _ rfl,List.map_singleton]
    · intro u h
      rw [List.mem_singleton.mp h]
      exact twice_linked k v t
  exact ⟨ok,f.module_image a a c ok .empty .empty order order .equational .equational⟩

#print axioms from_text
#print axioms rows
#print axioms repeated_from_text

end Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.EntryFirings.Images
