module

public import Mettapedia.GSLT.Causality.HistoryMonad
public import Mettapedia.GSLT.Core.HistoryResolver

/-! # History policies on the event writer

Recording a legal labelled path gives a word in the event monoid. A controller
with access to the recorded word can use an ordinary guard on the logged
state. Its finite reachable logged states are exactly the records of the
histories its path policy permits. Parallel events are retained through
their labels; the interface can merge events that have the same label and
the same endpoints.
-/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.GSLT.Causality.HistoryPolicy

open HistoryMonad HistoryResolver Quiver
universe u v
variable {S : GSLT.{u}} {E : Type v}

def Vertex (_ : EventLabels S E) := S.Term
instance (labels : EventLabels S E) : Quiver (Vertex labels) :=
  ⟨fun s t => {e : E // labels.labelled s t e}⟩

variable {labels : EventLabels S E} {root s t : Vertex labels}

def record {a : Vertex labels} : {b : Vertex labels} → Path a b → FreeMonoid E
  | _, .nil => 1
  | _, .cons h e => record h * FreeMonoid.of e.val

theorem record_comp (h : Path root s) (k : Path s t) :
    record (h.comp k) = record h * record k := by
  induction k with
  | nil => simp [record]
  | cons k e ih => simp only [Path.comp, record, ih, mul_assoc]

/-- A decision may depend on the present term, the entire event word,
the proposed event and its endpoint. -/
abbrev Guard (S : GSLT.{u}) (E : Type v) := S.Term × FreeMonoid E → E → S.Term → Prop

def onPaths (labels : EventLabels S E) (root : Vertex labels) (allow : Guard S E) :
    Policy root Unit where
  permit := fun {s t} h e => allow (s, record h) e.val t
  publish := fun _ _ => False

def guarded (labels : EventLabels S E) (allow : Guard S E)
    (x y : S.Term × FreeMonoid E) : Prop :=
  ∃ e, labels.labelled x.1 y.1 e ∧ y.2 = x.2 * FreeMonoid.of e ∧ allow x e y.1

theorem guarded_is_history_step (allow : Guard S E) {x y : S.Term × FreeMonoid E}
    (taken : guarded labels allow x y) : (history labels).Step x y := by
  obtain ⟨e,step,word,_⟩ := taken
  exact (history_step_iff labels).mpr ⟨e,step,word⟩

private theorem run_of_live (allow : Guard S E) {r t : Vertex labels} (h : Path r t)
    (live : (onPaths labels r allow).Live h) :
    Relation.ReflTransGen (guarded labels allow) (r,1) (t, record h) := by
  induction h with
  | nil => exact .refl
  | cons h e ih => exact (ih live.1).tail ⟨e.val,e.property,rfl,live.2⟩

/-- A guard on logged states and a history-sensitive path controller permit
exactly the same reachable endpoints and event words from the given root. -/
theorem reachable_iff (allow : Guard S E) (root : Vertex labels) (y : S.Term × FreeMonoid E) :
    Relation.ReflTransGen (guarded labels allow) (root,1) y ↔
      ∃ h : Path root (show Vertex labels from y.1),
        (onPaths labels root allow).Live h ∧ record h = y.2 := by
  constructor
  · intro run
    induction run with
    | refl => exact ⟨.nil,trivial,rfl⟩
    | @tail x y _ step ih =>
      obtain ⟨h,live,logEq⟩ := ih
      obtain ⟨e,legal,logNext,permit⟩ := step
      let d : (show Vertex labels from x.1) ⟶ (show Vertex labels from y.1) := ⟨e,legal⟩
      refine ⟨h.cons d, ⟨live, ?_⟩, ?_⟩
      · change allow (x.1,record h) e y.1
        simpa [logEq] using permit
      · exact (congrArg (· * FreeMonoid.of e) logEq).trans logNext.symm
  · obtain ⟨t,w⟩ := y
    change (∃ h : Path root (show Vertex labels from t), (onPaths labels root allow).Live h ∧ record h = w) → _
    rintro ⟨h,live,rfl⟩
    exact run_of_live allow h live

/-- A deterministic action using only a view of history meets a purpose
exactly when every attainable view admits an action good for all its possible
histories. Different acceptable action sets can overlap. -/
theorem decision_exists_iff {H K A : Type*} (view : H → K) (good : H → A → Prop) :
    (∃ choose : Set.range view → A, ∀ h, good h (choose ⟨view h, h, rfl⟩)) ↔
      ∀ k ∈ Set.range view, ∃ a, ∀ h, view h = k → good h a := by
  constructor
  · rintro ⟨choose,works⟩ k used
    refine ⟨choose ⟨k,used⟩, ?_⟩
    rintro h rfl
    exact works h
  · intro common
    classical
    exact ⟨fun k => (common k.val k.property).choose,
      fun h => (common (view h) ⟨h,rfl⟩).choose_spec h rfl⟩

end Mettapedia.GSLT.Causality.HistoryPolicy
