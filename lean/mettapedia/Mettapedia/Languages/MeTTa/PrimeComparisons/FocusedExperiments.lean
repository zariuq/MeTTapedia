module

public import Mettapedia.GSLT.Dynamics.ResumptionFocus
public import Mettapedia.GSLT.Dynamics.HiddenCommitment
public import Mettapedia.GSLT.LanguageDef.TopDownMatchDerivatives

/-! # Recomputing a focused experiment

The stochastic handler keeps the joint state and observation. The
matcher instead consumes one constructor observation and keeps a list
of outstanding obligations. The common law concerns composition,
not interchangeability of these two representations.
-/
@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.FocusedExperiments
open Mettapedia.GSLT.Dynamics
open ResumptionAlgebra ResumptionFocus ExperimentalTransport
open Mettapedia.InformationTheory

section Machine
variable {A O S X : Type} [Fintype O] [Fintype S] [Fintype X]
  [DecidableEq O] [DecidableEq S] [DecidableEq X]

theorem edit (W : World A S O) (z : Spine A (fun _ => O) X) (p : Client A O X) :
    play W (ascend perform z p) =
      ascend (O := fun _ => O) (X := S → Prob (S × X))
        (fun a k s => Prob.bind (W a s) fun t => k t.2 t.1)
        (z.map (Frame.map (play W))) (play W p) :=
  evaluate (O := fun _ => O) (fun (x : X) (s : S) => Prob.dirac (s,x))
    (fun a k s => Prob.bind (W a s) fun t => k t.2 t.1) z p

/-- Syntactic support, conservative even across branches which might
not be visited. This is a sufficient condition, not the least support. -/
def asks : Client A O X → Set A :=
  fold (fun _ => ∅) fun a k => {b | a = b ∨ ∃ o, b ∈ k o}

omit [DecidableEq O] in
theorem unchanged (W V : World A S O) (p : Client A O X)
    (same : ∀ a ∈ asks p, W a = V a) : play W p = play V p := by
  induction p with
  | mk node rest ih =>
    cases node with
    | inl => rfl
    | inr a =>
      have here := same a (Or.inl rfl)
      have next (o) := ih o (fun b h => same b (Or.inr ⟨o,h⟩))
      funext s
      change Prob.bind (W a s) (fun t => play W (rest t.2) t.1) =
        Prob.bind (V a s) (fun t => play V (rest t.2) t.1)
      simp_rw [here,next]

theorem live_edit (W V : World A S O) (z : Spine A (fun _ => O) X) (p : Client A O X)
    (same : ∀ frame ∈ z, ∀ i, ∀ a ∈ asks (frame.siblings i), W a = V a) :
    play V (ascend perform z p) =
      ascend (O := fun _ => O) (X := S → Prob (S × X))
        (fun a k s => Prob.bind (V a s) fun t => k t.2 t.1)
        (z.map (Frame.map (play W))) (play V p) := by
  rw [edit]
  have cached : z.map (Frame.map (play W)) = z.map (Frame.map (play V)) := by
    apply List.map_congr_left
    intro frame mem
    unfold Frame.map
    congr 1
    funext i
    exact unchanged W V _ (same frame mem i)
  rw [cached]

def inspect (x : Bool) : Client Bool Bool Bool :=
  perform x fun b => ResumptionAlgebra.pure b

theorem stale_sibling :
    play (tagged fun _ _ => false) (inspect true) false ≠
    play (tagged fun a _ => a) (inspect true) false := by
  unfold inspect
  rw [one,one]
  intro eq
  have bad := congrArg (fun r : Prob (Bool × Bool) => r.val (false,true)) eq
  simp [tagged] at bad

end Machine

section Matcher
open Mettapedia.GSLT.LanguageDef.TopDownMatchDerivatives

variable {H : Type} [DecidableEq H]

/-- At each step inspect just the current derivative. Discarding
all observations after refusal does not turn pending work into success. -/
def focusMatch (obs : List (Observation H)) (goal : List (Obligation H)) :
    Option (List (Obligation H)) := obs.foldl (fun g o => g.bind (derive o)) (some goal)

theorem compose_match (xs ys : List (Observation H)) (g : List (Obligation H)) :
    focusMatch (xs ++ ys) g = (focusMatch xs g).bind (focusMatch ys) := by
  unfold focusMatch
  rw [List.foldl_append]
  generalize List.foldl _ (some g) xs = v
  cases v with
  | some => rfl
  | none => induction ys <;> simp_all

theorem finish_match (obs : List (Observation H)) (g : List (Obligation H)) :
    ((focusMatch obs g).map List.isEmpty).getD false = finish obs g := by
  induction obs generalizing g with
  | nil => rfl
  | cons o obs ih =>
    rw [show o::obs = [o] ++ obs from rfl, compose_match, List.singleton_append, finish]
    change (((derive o g).bind _).map _).getD false = _
    cases h : derive o g <;> simp [ih]

end Matcher

end Mettapedia.Languages.MeTTa.PrimeComparisons.FocusedExperiments
