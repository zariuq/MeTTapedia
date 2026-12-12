module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.StructuralBreadthFirst

/-! # A refused projection is not a terminal state
A query that successfully returns no successors settles the current state.
Failure to make the current state readable settles nothing. Previous
expansions remain observable. This is the one-unit-per-expansion profile;
it makes no claim about failures inside graph allocation after an
expansion has already started publishing edges. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AcknowledgedExploration
open Search.StructuralBreadthFirst
variable {K V : Type} [LinearOrder K]

inductive Cut (K V : Type) where
  | finished (view : V)
  | budget (view : V)
  | refused (key : K)
  deriving DecidableEq, Repr

structure Report (K V : Type) where
  frontier : Frontier K
  cut : Cut K V
  work : Nat
  published : Nat
  deriving DecidableEq

abbrev Reader (K V : Type) := V → K → Option (V × List K)

def add (n : Nat) (r : Report K V) : Report K V :=
  {r with work := n+r.work, published := n+r.published}

def run (read : Reader K V) : Nat → Frontier K → V → Report K V
  | 0,f,v => if f.queue.isEmpty then ⟨f,.finished v,0,0⟩ else ⟨f,.budget v,0,0⟩
  | n+1,f,v => match f.queue with
    | [] => ⟨f,.finished v,0,0⟩
    | k::_ => match read v k with
      | none => ⟨f,.refused k,1,0⟩
      | some (w,next) => add 1 (run read n (expand (fun _ => next) f) w)

def resume (read : Reader K V) (n : Nat) (r : Report K V) : Report K V :=
  match r.cut with
  | .budget v => add r.published (run read n r.frontier v)
  | _ => r

omit [LinearOrder K] in
theorem add_add (n m : Nat) (r : Report K V) : add n (add m r) = add (n+m) r := by
  cases r; simp [add,Nat.add_assoc]

theorem resume_add (rd : Reader K V) (m n : Nat) (r : Report K V) :
    resume rd n (add m r) = add m (resume rd n r) := by
  cases r with
  | mk f c w p => cases c <;> simp [resume,add,Nat.add_assoc]

/-- A budget split preserves the failed key, earlier terminal outcomes and
work count as well as successful results. Only a budget cut has a live
view to resume. A retry after a refused write needs a fresh projection. -/
theorem split_budget (rd : Reader K V) (m n : Nat) (f : Frontier K) (v : V) :
    run rd (m+n) f v = resume rd n (run rd m f v) := by
  induction m generalizing f v with
  | zero =>
    cases q : f.queue with
    | nil => cases n <;> simp [run,q,resume]
    | cons k ks =>
      simp only [Nat.zero_add,run,q,List.isEmpty_cons,Bool.false_eq_true,ite_false,resume,add,Nat.zero_add]
  | succ m ih =>
    cases q : f.queue with
    | nil => simp [Nat.succ_add,run,q,resume]
    | cons k ks =>
      cases hit : rd v k with
      | none => simp [Nat.succ_add,run,q,hit,resume]
      | some pair =>
        obtain ⟨next,edges⟩ := pair
        simp only [Nat.succ_add,run,q,hit,resume_add,ih]

theorem expand_here {f : Frontier K} {k : K} {ks raw edges}
    (next : f.queue = k::ks) (cover : ∀ j, j ∈ edges ↔ j ∈ raw k) :
    expand (fun _ => edges) f = expand raw f := by
  have eq : edges.toFinset = (raw k).toFinset := by ext j; simpa using cover j
  simp [expand,next,eq]

def faultCharge : Cut K V → Nat | .refused _ => 1 | _ => 0

def Boundary (fuel : Nat) (r : Report K V) : Prop :=
  r.work = r.published + faultCharge r.cut ∧ r.work ≤ fuel ∧
  match r.cut with
  | .finished _ => r.frontier.queue = []
  | .budget _ => r.work = fuel ∧ r.frontier.queue ≠ []
  | .refused k => r.frontier.queue.head? = some k

omit [LinearOrder K] in
private theorem next_boundary {n : Nat} {r : Report K V} (h : Boundary n r) :
    Boundary (n+1) (add 1 r) := by
  obtain ⟨w,p,c⟩ := h
  refine ⟨by simp [add,w,Nat.add_assoc],by change 1+r.work ≤ n+1; omega,?_⟩
  cases cut : r.cut <;> simp [cut] at c <;> simp [add,cut,c,Nat.add_comm]

/-- The entire public frontier on refusal is the successful reference
prefix. No assumption is made about a failed callback's physical state;
its view is not available in the returned report. Successful callbacks
may enumerate in arbitrary order and may repeat successors. -/
theorem prefix_exact (rd : Reader K V) (raw : K → List K) (soundView : V → Prop)
    (honest : ∀ v k w es, soundView v → rd v k = some (w,es) →
      soundView w ∧ ∀ j, j ∈ es ↔ j ∈ raw k)
    (n : Nat) (f : Frontier K) (v : V) (start : soundView v) :
    let r := run rd n f v
    r.frontier = explore raw r.published f ∧ Boundary n r := by
  induction n generalizing f v with
  | zero =>
    cases q : f.queue <;> simp [run,q,explore,Boundary,faultCharge]
  | succ n ih =>
    cases q : f.queue with
    | nil => simp [run,q,explore,Boundary,faultCharge]
    | cons k ks =>
      cases h : rd v k with
      | none => simp [run,q,h,explore,Boundary,faultCharge]
      | some pair =>
        obtain ⟨w,es⟩ := pair
        obtain ⟨ok,cover⟩ := honest v k w es start h
        have equal := expand_here q cover
        have ind := ih (expand raw f) w ok
        simp only [run,q,h,equal]
        exact ⟨by simpa [add,explore,Function.iterate_succ_apply,Nat.add_comm 1] using ind.1,
          next_boundary ind.2⟩

/-- Rebuilding after refusal may use a different physical reader. When
both readers implement the same successors, running the second from the
saved frontier preserves the entire reference history. The refused
attempt is still charged. Neither the damaged view nor a declaration of
successful completion is passed to the second run. -/
theorem rebuild_after_refusal {W : Type} (rd : Reader K V) (fresh : Reader K W)
    (raw : K → List K) (soundV : V → Prop) (soundW : W → Prop)
    (oldOK : ∀ v k w es, soundV v → rd v k = some (w,es) →
      soundV w ∧ ∀ j, j ∈ es ↔ j ∈ raw k)
    (newOK : ∀ v k w es, soundW v → fresh v k = some (w,es) →
      soundW w ∧ ∀ j, j ∈ es ↔ j ∈ raw k)
    (n m : Nat) (f : Frontier K) {v : V} {w : W}
    (atStart : soundV v) (atRestart : soundW w) {k : K}
    (failed : (run rd n f v).cut = .refused k) :
    let a := run rd n f v
    let b := run fresh m a.frontier w
    b.frontier = explore raw (a.published + b.published) f ∧
      a.work + b.work = a.published + b.published + 1 + faultCharge b.cut := by
  let a := run rd n f v
  let b := run fresh m a.frontier w
  obtain ⟨(ha : a.frontier = _),boundA⟩ := prefix_exact rd raw soundV oldOK n f v atStart
  obtain ⟨(hb : b.frontier = _),boundB⟩ := prefix_exact fresh raw soundW newOK m a.frontier w atRestart
  have costA : a.work = a.published + 1 := by
    have h := boundA.1
    simpa [failed,faultCharge,a] using h
  have costB : b.work = b.published + faultCharge b.cut := boundB.1
  change b.frontier = explore raw (a.published + b.published) f ∧
    a.work + b.work = a.published + b.published + 1 + faultCharge b.cut
  constructor
  · conv_rhs => rw [Nat.add_comm a.published b.published, explore, Function.iterate_add_apply]
    exact hb.trans (congrArg ((expand raw)^[b.published]) ha)
  · omega

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AcknowledgedExploration
