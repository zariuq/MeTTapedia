module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.ConditionalCompilation
public import Mettapedia.GSLT.Logic.HigherOrderModalEvaluation

/-!
# Correlated questions on typed conditional firings

Both systems use the higher-order modal language. A label specifies the
requested rule path, the order of the rules used by the proof and the
interfaces of the payload slots. The actual slot values live in the
corresponding typed carriers. Several tests in an event all inspect the
same proof. The result is one more testable position.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.Conditional

open Mettapedia.OSLF.MeTTaIL
open Syntax Match ReferenceStep
open Engine (RelationEnv)
open Mettapedia.GSLT.Compilation.Correctness
open TypedOccurrences (Formation Sites Typing Demand)
open AuthoredStages.RuleObservations (positions)

open Mettapedia.GSLT
open HigherOrderBisimulation (Vocabulary Label System)
open HigherOrderModal (Holds Equivalent FiniteCover)
open TypedFirings (compile)

universe u

abbrev Term (J : Typing) (i : Interface) := {p : Pattern // J i.scope p i.sort}

structure Shape where
  requested : StepLabel
  order : List ℕ
  size : ℕ
  field : Fin size → Position

def vocabulary : Vocabulary Interface where
  Skeleton _ _ := Shape
  Slot k := Fin k.size
  interface k i := (k.field i).kind

variable {L : LanguageDef.Source} {S : Sites L} {env : RelationEnv} {J : Typing}
    {i j : Interface} {x : Term J i} {y : Term J j}

def encode (i j : Interface) (q : Observation) (sorted : Sorted J q.payloads) :
    Label vocabulary (Term J) i j :=
  ⟨⟨q.requested,q.order,q.payloads.length,fun k => (q.payloads.get k).1⟩,
    fun k => ⟨(q.payloads.get k).2,sorted _ (List.get_mem ..)⟩⟩

def observe (l : Label vocabulary (Term J) i j) : Observation :=
  ⟨l.skeleton.requested,l.skeleton.order,
    List.ofFn (fun k : Fin l.skeleton.size => (l.skeleton.field k,(l.payload k).val))⟩

theorem observe_encode (i j : Interface) (q : Observation) (sorted : Sorted J q.payloads) :
    observe (encode i j q sorted) = q := by
  change Observation.mk _ _ (List.ofFn (fun k : Fin q.payloads.length => q.payloads.get k)) = q
  rw [List.ofFn_get]
  rfl

/-- Atom policies can forget distinctions between payloads without
identifying the operational events that supplied them. -/
structure Policy (J : Typing) where
  Atom : Interface → Type u
  holds : ∀ {i : Interface}, Atom i → Term J i → Prop

def structureOf (policy : Policy J) (acts : Action) : System vocabulary (Term J) where
  Atom := policy.Atom
  observes := policy.holds
  act := fun {i j} k x y =>
    i.scope = j.scope ∧ acts i.scope i.sort j.sort x.val y.val (observe k)

/-- The authored and compiled systems use different transition relations.
Their comparison keeps both typed endpoints and the full label. -/
theorem systems (env : RelationEnv) (S : Sites L) (policy : Policy J) :
    structureOf policy (inProgram (compile env S) J) = structureOf policy (atSource env S J) := by
  rw [action_exact]

theorem test_iff (env : RelationEnv) (S : Sites L) (policy : Policy J)
    (q : HigherOrderModal.Formula vocabulary policy.Atom i) (x : Term J i) :
    Holds (structureOf policy (inProgram (compile env S) J)) q x ↔
      Holds (structureOf policy (atSource env S J)) q x := by
  generalize eq : inProgram (compile env S) J = A
  cases eq.symm.trans (action_exact env S J)
  rfl

theorem typed_report (policy : Policy J) {Γ : List TypeExpr} {a b : TypeExpr}
    (x : Term J ⟨Γ,a⟩) (y : Term J ⟨Γ,b⟩) (l : StepLabel) :
    (∃ k : Label vocabulary (Term J) ⟨Γ,a⟩ ⟨Γ,b⟩, k.skeleton.requested = l ∧
      (structureOf policy (inProgram (compile env S) J)).act k x y) ↔
      ∃ w, l.admits w = true ∧
        Nonempty (TypedOccurrences.WithTyping.Trace env L S J Γ a b x.val w y.val) := by
  constructor
  · rintro ⟨k,rfl,_,w,ids,fired⟩
    obtain ⟨tr,_,selected,_⟩ := emitted_iff.mp fired
    exact ⟨w,selected.1,⟨tr⟩⟩
  · rintro ⟨w,selected,⟨tr⟩⟩
    let report : Observation :=
      ⟨l,positions w,fields (TypedConversion.source env S) Γ (TypedFirings.visits tr) w⟩
    let k := encode ⟨Γ,a⟩ ⟨Γ,b⟩ report (fields_sorted tr)
    refine ⟨k,rfl,rfl,w,TypedFirings.visits tr,emitted_iff.mpr ?_⟩
    change Authored _ _ _ _ _ _ _ _ _ _ (observe (encode _ _ report _))
    rw [observe_encode]
    exact ⟨tr,rfl,⟨selected,rfl⟩,rfl⟩

/-- Finite coverage is needed only for the converse from agreement on
finite tests to bisimilarity. The compiler comparison above is unrestricted. -/
theorem adequate (policy : Policy J)
    (finite : FiniteCover (structureOf policy (atSource env S J))) (x y : Term J i) :
    Equivalent (structureOf policy (inProgram (compile env S) J)) i x y ↔
      (structureOf policy (atSource env S J)).Bisimilar i x y := by
  rw [systems]
  exact HigherOrderModal.adequate _ finite x y

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.Conditional
