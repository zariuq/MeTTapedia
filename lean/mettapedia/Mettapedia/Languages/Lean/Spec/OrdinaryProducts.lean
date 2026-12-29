module

public import Mettapedia.Languages.Lean.Spec.RevisionProducts

/-!
# Product formation in a growing signature

The evidence needed to open a product is available in an empty
library. Each new declaration supplies it for its own visible body
in the preceding signature. Earlier equations cannot appear for the
first time when an unrelated declaration is added.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.OrdinaryProducts

open Lean4Lean (VLevel)
open Revision (Theory Derives Single)
open ProjectionFree (Inactive shown)
open RevisionProducts (Signature Parts Values)
open OrdinaryHistory (Sequence)

structure Ready (t : Theory) : Prop where
  closed : EnvClosed t.visible t.equations
  quiet : Inactive t
  active : ∀ ⦃o df⦄, t.registered o df → t.enabled df o
  products : Signature t .safe

variable {t : Theory} {ci : ConstInfo} {policy : AxiomPolicy} {us : List VLevel} {U : Nat}

theorem closed_term {safety : _root_.Lean.DefinitionSafety} {a T : Expr}
    (closed : EnvClosed t.visible t.equations) (ty : Derives t U safety [] a a T) :
    a.ClosedN 0 :=
  (TypedDefEq.closedN closed (ty.forget (fun _ => closed)) trivial).1

theorem content (closed : EnvClosed t.visible t.equations) (ok : Single policy t ci) :
    ci.type.ClosedN 0 ∧
    ∀ v, ci.deltaValue? = some v → Derives t ci.uvars .safe [] v v ci.type := by
  cases ok with
  | assumption _ _ _ a | opaqueValue _ _ _ a _ =>
    exact ⟨closed_term closed a,fun _ val => by cases val⟩
  | definition _ _ _ _ a v | proof _ _ a _ v =>
    exact ⟨closed_term closed a,fun _ val => by cases val; exact v⟩

theorem view (v : Revision) (ci : ConstInfo) :
    (shown v ci).type = ci.type ∧ (shown v ci).uvars = ci.uvars ∧
    ∀ x, (shown v ci).deltaValue? = some x → ci.deltaValue? = some x := by
  cases v <;> cases ci <;> exact ⟨rfl,rfl,fun _ val => by first | exact val | cases val⟩

theorem Ready.closed_next (prior : Ready t) (fresh : t.env.lookup ci.name = none)
    (ok : Single policy t ci) :
    EnvClosed (t.append [ci]).visible (t.append [ci]).equations := by
  have more := OrdinaryHistory.growth fresh
  have same : (t.append [ci]).equations = t.equations := by
    funext df
    exact propext ⟨fun ⟨o,h,_⟩ => ⟨o,h,prior.active h⟩,more.laws⟩
  rw [same,ProjectionFree.next_view]
  obtain ⟨domain,value⟩ := content prior.closed ok
  have actual := view t.revision ci
  exact prior.closed.extend (actual.1.symm ▸ domain)
    (fun x read => closed_term prior.closed (value x (actual.2.2 x read)))

theorem Ready.next (prior : Ready t) (fresh : t.env.lookup ci.name = none)
    (ok : Single policy t ci) : Ready (t.append [ci]) := by
  have more := OrdinaryHistory.growth fresh
  refine ⟨prior.closed_next fresh ok,prior.quiet.next ok,
    fun _ _ h => more.enabled (prior.active h),?_,?_⟩
  · intro name record v seen legal defn V ls levels size
    rw [ProjectionFree.next_view] at seen
    rcases Env.lookup_extend_cases seen with rfl | earlier
    · have actual := view t.revision ci
      have typed := (content prior.closed ok).2 v (actual.2.2 _ defn)
      have parts := (RevisionProducts.endpoints prior.closed prior.products typed (Values.plain [])).1
      exact (parts.levels prior.quiet levels).grow more
    · exact (prior.products.definition earlier legal defn levels size).grow more
  · rintro df ⟨o,registered,_⟩ permitted V ls levels size
    have old : t.equations df := ⟨o,registered,prior.active registered⟩
    obtain ⟨left,right⟩ := prior.products.equation old permitted levels size
    exact ⟨left.grow more,right.grow more⟩

theorem Ready.sequence (prior : Ready t) {xs : List ConstInfo}
    (steps : Sequence policy t xs) : Ready (t.append xs) := by
  induction steps with
  | empty => exact prior
  | next free _ ok _ ih => exact ih (prior.next free ok)

theorem initial : Ready .empty where
  closed := Theory.init.hidden
  quiet := ProjectionFree.initial
  active := fun _ _ h => h.elim
  products := ⟨(fun _ _ _ h => nomatch h),fun _ h => by obtain ⟨_,empty,_⟩ := h; exact empty.elim⟩

theorem historical (pg : ProjGuardPolicy) : Ready (.legacy pg .empty (fun _ => False)) where
  closed := by rw [Theory.legacy_equations]; exact envClosed_empty
  quiet := ProjectionFree.earlier pg
  active := by rintro o df ⟨rfl,_⟩; rfl
  products := ⟨(fun _ _ _ h => nomatch h),fun _ h => by obtain ⟨_,⟨_,no⟩,_⟩ := h; exact no.elim⟩

end Mettapedia.Languages.Lean.Spec.OrdinaryProducts
