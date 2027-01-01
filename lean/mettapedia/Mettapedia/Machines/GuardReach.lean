module

public import Mettapedia.Machines.GuardDischarge
public import Mettapedia.Machines.GraphInspection
public import Mettapedia.GSLT.Compilation.BottomUp.Discovery

/-!
# Discharging an inequality by reachability at a pattern-matrix leaf

At a pure observation of the guarded subject, specialize the decision
graph to the forbidden value. At other observations keep every branch,
including the default. A leaf excluded by the resulting graph can never
see an equal subject. Node identity is the whole remaining decision,
including which occurrence is selected.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.GuardDischarge

open GraphInspection
open Mettapedia.GSLT.GuardedResolution
open Mettapedia.GSLT.Compilation.BottomUp

inductive Read (World Subject Tag : Type) where
  | subject (observe : Subject → Tag)
  | other (observe : World → Tag)

structure Split (Node World Subject Tag : Type) where
  read : Read World Subject Tag
  arms : List (Tag × Node)
  fallback : Node

variable {N W V T : Type} [DecidableEq T]

def choose (tag : T) (fallback : N) : List (T × N) → N
  | [] => fallback
  | (key,node) :: arms => if tag = key then node else choose tag fallback arms

theorem choice_in (tag : T) (fallback : N) (arms : List (T × N)) :
    choose tag fallback arms ∈ fallback :: arms.map Prod.snd := by
  induction arms with
  | nil => exact List.mem_cons_self
  | cons pair rest ih =>
    obtain ⟨key,node⟩ := pair
    simp only [choose,List.map_cons,List.mem_cons] at ih ⊢
    split <;> grind

abbrev Graph (N W V T : Type) := N → Option (Split N W V T)

def step (read : W → V) (w : W) (graph : Graph N W V T) (node : N) : List N :=
  match graph node with
  | none => []
  | some s =>
    let tag := match s.read with
      | .subject f => f (read w)
      | .other g => g w
    [choose tag s.fallback s.arms]

def specialize (graph : Graph N W V T) (forbidden : V) (node : N) : List N :=
  match graph node with
  | none => []
  | some s =>
    match s.read with
    | .subject f => [choose (f forbidden) s.fallback s.arms]
    | .other _ => s.fallback :: s.arms.map Prod.snd

variable (read : W → V) (graph : Graph N W V T) (forbidden : V)

/-- For an equality modulo equations, only the observed columns must
be invariant. Literal equality is one sufficient condition. -/
def Coincide (a b : V) :=
  ∀ n s, graph n = some s → ∀ f, s.read = .subject f → f a = f b

theorem covers {w : W} (agrees : Coincide graph (read w) forbidden) (n : N) :
    step read w graph n ⊆ specialize graph forbidden n := by
  intro j used
  cases h : graph n with
  | none => simp [step,h] at used
  | some s =>
    cases r : s.read with
    | subject f =>
      simpa only [step,specialize,h,r,agrees n s h f r] using used
    | other g =>
      simp only [step,h,r,List.mem_singleton] at used
      subst j
      simpa only [specialize,h,r] using choice_in (g w) s.fallback s.arms

def Arrives (read : W → V) (graph : Graph N W V T) (root leaf : N) (w : W) :=
  Reached (step read w graph) (fun _ => false) root leaf

theorem path {w : W} {root leaf : N} (agrees : Coincide graph (read w) forbidden)
    (live : Arrives read graph root leaf w) :
    Reached (specialize graph forbidden) (fun _ => false) root leaf := by
  induction live with
  | root => exact .root
  | child _ open_ edge ih =>
    exact .child ih open_ (covers read graph forbidden agrees _ edge)

/-- A full finite discovery processes one root entry and every
outgoing edge of a reached node once. -/
theorem discovery {root leaf : N} {w : W} {visited : List N} {steps : Nat} {stop : N → N → Prop}
    (ran : Discovery.Run stop (specialize graph forbidden) [] [root] (.made visited) steps)
    (live : Arrives read graph root leaf w) (notFound : leaf ∉ visited) :
    ¬ Coincide graph (read w) forbidden ∧ visited.Nodup ∧
      steps = 1 + Discovery.edges (specialize graph forbidden) visited := by
  obtain ⟨one,cost,_⟩ := ran.visits (by simp)
  refine ⟨?_,one,by simpa [Discovery.edges] using cost⟩
  intro agree
  apply notFound
  apply (ran.exactly _).mpr
  have reached := path read graph forbidden agree live
  clear live notFound
  induction reached with
  | root => exact .root List.mem_cons_self
  | child _ _ edge ih => exact .next ih edge

/-- Only exhausted graph inspection can license a deletion.
A storage refusal, budget cutoff or incomplete expansion cannot. -/
theorem excluded [DecidableEq N] {root leaf : N} {w : W} {seen : List N}
    (store : Finset N → N → Bool) (expand : List N → Bool) (budget steps : Nat)
    (absent : run (specialize graph forbidden) (fun _ => false) (fun n => decide (n = leaf))
      store expand root steps (initial root budget) = .absent seen)
    (live : Arrives read graph root leaf w) : ¬ Coincide graph (read w) forbidden := by
  intro agree
  have no := absence_sound _ _ _ _ _ _ _ _ _ (initial_valid _ _ _ _ _) absent
    leaf (path read graph forbidden agree live) rfl
  simp at no

open Mettapedia.GSLT.GuardedResolution in
theorem discharge {root leaf : N} {w : W} {i : Isolation} {A Label : Type}
    (live : Arrives read graph root leaf w)
    (excludedLeaf : ¬ Reached (specialize graph forbidden) (fun _ => false) root leaf)
    (eq : V → V → Bool)
    (stable : ∀ x, eq x forbidden = true → Coincide graph x forbidden)
    (arm : Arm Label W A) (rest : List (Arm Label W A)) :
    resolve i (guarded (fun y => !(eq (read y) forbidden)) arm :: rest) w =
      resolve i (arm :: rest) w := by
  have different : eq (read w) forbidden = false :=
    Bool.eq_false_iff.mpr fun hit =>
      excludedLeaf (path read graph forbidden (stable _ hit) live)
  simp only [guarded,resolve,different,Bool.not_false,↓reduceIte]

end Mettapedia.Machines.GuardDischarge
