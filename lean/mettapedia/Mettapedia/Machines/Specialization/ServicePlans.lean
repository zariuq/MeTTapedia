module

public import Mettapedia.GSLT.Dynamics.ServiceFrontier
public import Mettapedia.Machines.Specialization.PlanCapture

/-!
# A static query plan as a cut in a dependent service program

Driving the language-only prefix requires neither an input nor an execution
state. It is the same cut for every future input. Even an effectful client
may be attached after the query; the plan never runs that client early.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Specialization.PlanCapture

open ReadOnlyQuery
open Mettapedia.GSLT.Dynamics.ServiceResumption
open Mettapedia.GSLT.Dynamics.ContextualEffectHandlers (BranchTrace)

variable {K L I V A S B E : Type*}

abbrev Service (K V S A E : Type*) := Resumption K (fun _ => V) S A E

def asService : Program K V A → Service K V S A E
  | .pure a => .pure a
  | .read q k => .request q fun r => asService (k r)

def replies (items : Reads K V) : List (Σ _ : K, V) := items.map fun x => ⟨x.1,x.2⟩

theorem asService_run (mem : K → V) (p : Program K V A) (s : S) (b : BranchTrace) :
    runWorldsAt (Intent := E) (Reply := fun _ => V) mem (asService p) s b =
      [⟨⟨b, (run mem p).answer, s, []⟩, replies (run mem p).reads⟩] := by
  induction p with
  | pure => rfl
  | read q k ih =>
    rw [asService, runWorldsAt_request, ih]
    rfl

/-- The state and continuation belong to the caller, not to the cache. -/
def Plan.front (plan : Plan L I V A) (s : S) (b : BranchTrace) (k : A → Service (L ⊕ I) V S B E) :
    List (Frontier.Pending (L ⊕ I) (fun _ => V) S B E) :=
  [⟨⟨b, (asService plan.residual).bind k, s, []⟩,
    plan.prefixReads.map fun r => ⟨Sum.inl r.1, r.2⟩⟩]

variable (old now : L → V) (input : I → V) (p : Program (L ⊕ I) V A)
  (s : S) (b : BranchTrace) (k : A → Service (L ⊕ I) V S B E)

/-- The static prefix is exactly one leaf of the service frontier. Its
position and payload do not depend on the input or the caller's effects. -/
theorem prepare_checkpoint :
    Frontier.checkpoint (R := fun _ => V) (Sum.elim old input) s b
      ((asService p).bind k) (prepare old p).prefixReads.length =
      (prepare old p).front s b k := by
  induction p with
  | pure a => rfl
  | read key next ih =>
    cases key with
    | inr i => rfl
    | inl l =>
      have tail := ih (old l)
      unfold Frontier.checkpoint at tail ⊢
      simp only [prepare, List.length_cons, asService, Resumption.request_bind,
        Frontier.slice, runWorldsAt_request, Sum.elim_inl, tail]
      rfl

theorem Plan.agrees_iff (plan : Plan L I V A) :
    Frontier.Agrees (R := fun _ => V) (Sum.elim now input) (plan.front s b k) ↔
      Agrees now plan.prefixReads := by
  constructor
  · intro valid r hr
    exact valid _ (List.mem_singleton_self _) _ (List.mem_map.mpr ⟨r, hr, rfl⟩)
  · intro valid x hx e he
    rw [List.mem_singleton.mp hx] at he
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
    exact valid r hr

/-- At the complete observation, extending a compiled query by an arbitrary
client is fresh exactly when its language prefix is current. No earlier
answer, branch, intent or caller input is an assumption of the plan. -/
theorem client_iff :
    Frontier.finish (R := fun _ => V) (Sum.elim now input) ((prepare old p).front s b k) =
        runWorldsAt (Sum.elim now input) ((asService p).bind k) s b ↔
      Agrees now (prepare old p).prefixReads := by
  have exactCut := Frontier.finish_iff (R := fun _ => V)
    (Sum.elim old input) (Sum.elim now input) s b ((asService p).bind k)
    (prepare old p).prefixReads.length
  rw [prepare_checkpoint] at exactCut
  exact exactCut.trans (Plan.agrees_iff ..)

/-- The trace criterion also characterizes equality of the prepared
programs themselves. The live suffix need not be inspected for equality. -/
theorem prepare_eq_iff :
    prepare old p = prepare now p ↔ Agrees now (prepare old p).prefixReads := by
  constructor
  · intro eq
    rw [eq]
    exact prepare_valid now p
  · induction p with
    | pure => exact fun _ => rfl
    | read key next ih =>
      cases key with
      | inr i => exact fun _ => rfl
      | inl l =>
        intro valid
        have h : now l = old l := valid _ (List.mem_cons_self (a := (l,old l)))
        have tail := ih (old l) (fun r hr => valid r (List.mem_cons_of_mem _ hr))
        simp only [prepare, h, tail]

theorem resume_eq_run_iff :
    (prepare old p).resume now input = run (Sum.elim now input) p ↔
      Agrees now (prepare old p).prefixReads := by
  refine ⟨?_, resume_eq_run old now input p⟩
  intro eq r hr
  have valid := run_agrees (Sum.elim now input) p
  rw [← eq] at valid
  exact valid _ (List.mem_append_left _ (List.mem_map.mpr ⟨r, hr, rfl⟩))

namespace Controls

/-- The input chooses a language entry *after* preparation. -/
def dispatch : Program (ℕ ⊕ Bool) Bool Bool :=
  .read (.inl 0) fun gate =>
    if gate then .read (.inr true) fun side =>
      .read (.inl (if side then 1 else 2)) .pure
    else .pure false

def initial (i : ℕ) := i == 0
def edited (i : ℕ) := decide (i ≤ 1)

def caller (reply : Bool) : Service (ℕ ⊕ Bool) Bool Bool Bool Bool :=
  .choose (.intent reply (.read .pure)) (.write reply (.pure reply))

theorem input_and_later_edit_are_live :
    let plan := prepare initial dispatch
    plan.prefixReads = [(0,true)] ∧
    (plan.resume initial id).answer = false ∧
    (plan.resume edited id).answer = true ∧
    (plan.resume edited not).answer = false ∧
    Frontier.finish (R := fun _ => Bool) (Sum.elim edited id) (plan.front false [] caller) =
      runWorldsAt (Sum.elim edited id) ((asService dispatch).bind caller) false [] := by
  refine ⟨rfl,rfl,rfl,rfl,(client_iff ..).mpr ?_⟩
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  rfl

/-- The same answer does not excuse a stale read when reads are public. -/
theorem same_answer_stale_history :
    let p : Program (ℕ ⊕ Bool) Bool ℕ := .read (.inl 1) fun _ => .pure 7
    ((prepare initial p).resume edited id).answer = (run (Sum.elim edited id) p).answer ∧
    (prepare initial p).resume edited id ≠ run (Sum.elim edited id) p := by
  intro query
  refine ⟨rfl,fun equal => ?_⟩
  have wrong : true = false := (resume_eq_run_iff initial edited id query).mp equal
    (1,false) (List.mem_singleton_self _)
  cases wrong

end Controls

end Mettapedia.Machines.Specialization.PlanCapture
