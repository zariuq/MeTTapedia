module

public import Mettapedia.Logic.TierZero.ComputedConversion

/-!
# Computed conversion: a separation in proof size, and controls

* **A separation in proof size** (`predecessor_separation`). The predecessor computation on the natural numbers fires
  its one rule at its one position from `k + 1` to `k`. Every accepted tier-0 proof of `k ≡ 0` without hypotheses
  has at least `k` nodes, shared nodes counted once (`predecessor_proof_length`): if no node fires from `i + 1` for
  some `i < k`, then `k` and `0` lie on two sides of the cut at `i`, and no judgment the proof concludes crosses it
  (`conclusions_connected`). An accepted proof with at most `2 * k + 4` nodes exists (`predecessor_proof_exists`).
  The checker answers `yes` for `k ≡ 0` at every fuel from `k` on (`predecessor_convCheck`). So for `2 ^ n ≡ 0` the
  statement is short, every tier-0 proof is as long as the run, and the checker answers `yes` at fuel `2 ^ n + 1`.

## Controls (`Controls`)

On letters, the diamond `a → b → d`, `a → c → d` is confluent (`diamond_confluent`). The checker answers `yes` for
`b ≡ c` and `a ≡ d` along either route (`routes_answer`), and does not answer with too little fuel
(`low_fuel_unknown`). A strategy that forges the edge `a → e` gets no answer (`forged_unknown`), and no strategy at any
fuel answers `yes` for `a` and `e` (`a_e_never_yes`), which are not convertible (`a_e_not_convertible`). The tier-0
walk accepts a proof of `b ≡ c` (`bcProof_accepted`) and refuses the forged firing (`forged_firing_refused`). On the
fork `a → b`, `a → c`, the normal letters `b` and `c` are convertible (`fork_converts`), the fork is not confluent
(`fork_not_confluent`), and no strategy at any fuel answers `yes` for `b` and `c` (`fork_never_yes`): completeness
needs confluence (`completeness_needs_confluence`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.ComputedConversion

open _root_.Relation
open Mettapedia.Logic.Relation (IsNormal Confluent)
open DeclaredComputation

universe u

/-! ## A separation in proof size -/

/-- **The predecessor computation** on the natural numbers: its one rule fires at its one position from `k + 1` to
`k`, and `0` is normal. -/
abbrev predecessor : DeclaredComputation.{0} where
  T := ℕ
  Rule := Unit
  Pos := Unit
  fire _ _ k := match k with
    | 0 => none
    | k + 1 => some k

/-- The strategy that proposes the only rule at the only position. -/
def onlyRule : predecessor.Strategy :=
  fun _ => some ((), ())

/-- The term at which a node fires, for a firing node. -/
def firingTerm {C : DeclaredComputation.{u}} : Node (conversion C) → Option C.T
  | (.firing, .firing a _ _, _) => some a
  | _ => none

/-- Every accepted proof of `k ≡ 0` fires from `i + 1` for every `i < k`: without that firing, `k` and `0` lie on two
sides of the cut at `i`, which no conclusion of the proof crosses. -/
theorem predecessor_fires {k : ℕ} {proof : List (Node (conversion predecessor))} {root : Kid}
    (accepted : check [] proof root (k, 0) = true) {i : ℕ} (below : i < k) :
    ∃ rule pos kids, (ConversionRule.firing, ConversionArguments.firing (i + 1) rule pos, kids) ∈ proof := by
  by_contra absent
  unfold check at accepted
  cases walk : run [] [] proof with
  | none => simp [walk] at accepted
  | some out =>
      simp only [walk, decide_eq_true_eq] at accepted
      have concluded : ((k : ℕ), (0 : ℕ)) ∈ out := by
        cases root with
        | hyp _ => simp [lookup] at accepted
        | node _ => exact List.mem_of_getElem? accepted
      have cut : Equivalence fun x y : ℕ => (x ≤ i ↔ y ≤ i) :=
        ⟨fun _ => Iff.rfl, Iff.symm, Iff.trans⟩
      have sides := cut.eqvGen_iff.mp (EqvGen.mono (fun x y fires => by
        obtain ⟨rule, pos, kids, mem, fired⟩ := fires
        cases x with
        | zero => simp at fired
        | succ x =>
            simp only [Option.some.injEq] at fired
            subst fired
            have : x ≠ i := fun same => absent ⟨rule, pos, kids, same ▸ mem⟩
            omega) _ _ (conclusions_connected walk _ concluded))
      have : k ≤ i := sides.mpr (Nat.zero_le i)
      omega

/-- **Every accepted tier-0 proof of `k ≡ 0` has at least `k` nodes**, shared nodes counted once. -/
theorem predecessor_proof_length {k : ℕ} {proof : List (Node (conversion predecessor))} {root : Kid}
    (accepted : check [] proof root (k, 0) = true) : k ≤ proof.length := by
  let fired : List ℕ := proof.filterMap firingTerm
  have covered : Finset.Icc 1 k ⊆ fired.toFinset := by
    intro x member
    obtain ⟨low, high⟩ := Finset.mem_Icc.mp member
    obtain ⟨i, rfl⟩ : ∃ i, x = i + 1 := ⟨x - 1, by omega⟩
    obtain ⟨rule, pos, kids, mem⟩ := predecessor_fires accepted (by omega : i < k)
    simp only [fired, List.mem_toFinset, List.mem_filterMap]
    exact ⟨_, mem, rfl⟩
  calc k = (Finset.Icc 1 k).card := by simp
    _ ≤ fired.toFinset.card := Finset.card_le_card covered
    _ ≤ fired.length := List.toFinset_card_le _
    _ ≤ proof.length := List.length_filterMap_le _ _

/-- `k` reaches `0` in `k` firings. -/
theorem predecessor_reaches (k : ℕ) : predecessor.Reaches k k 0 := by
  induction k with
  | zero => exact .refl _
  | succ k ih => exact .head () () rfl ih

/-- An accepted proof of `k ≡ 0` with at most `2 * k + 4` nodes exists: the lower bound is tight up to a factor of
two. -/
theorem predecessor_proof_exists (k : ℕ) :
    ∃ (proof : List (Node (conversion predecessor))) (root : Kid),
      check [] proof root (k, 0) = true ∧ proof.length ≤ 2 * k + 4 := by
  simpa using (derivation_of_common_reduct (predecessor_reaches k) (.refl _)).2

/-- The run of the only rule counts down by the fuel. -/
theorem reduce_onlyRule (fuel k : ℕ) : predecessor.reduce onlyRule fuel k = k - fuel := by
  induction fuel generalizing k with
  | zero => rfl
  | succ fuel ih =>
      cases k with
      | zero => simp [reduce, onlyRule]
      | succ k => simp [reduce, onlyRule, ih]

/-- **The checker answers `yes` for `k ≡ 0`** at every fuel from `k` on. -/
theorem predecessor_convCheck {k fuel : ℕ} (enough : k ≤ fuel) :
    predecessor.convCheck onlyRule fuel k 0 = .yes := by
  rw [convCheck_eq_yes (C := predecessor), reduce_onlyRule, reduce_onlyRule]
  exact (Nat.sub_eq_zero_of_le enough).trans (Nat.zero_sub fuel).symm

/-- **The separation**: every accepted tier-0 proof of `2 ^ n ≡ 0` has at least `2 ^ n` nodes, shared nodes counted
once, while the checker answers `yes` at fuel `2 ^ n + 1`. -/
theorem predecessor_separation (n : ℕ) :
    (∀ (proof : List (Node (conversion predecessor))) (root : Kid),
      check [] proof root (2 ^ n, 0) = true → 2 ^ n ≤ proof.length) ∧
    predecessor.convCheck onlyRule (2 ^ n + 1) (2 ^ n) 0 = .yes :=
  ⟨fun _ _ accepted => predecessor_proof_length accepted, predecessor_convCheck (Nat.le_succ _)⟩

/-! ## Controls -/

namespace Controls

/-- Letters, the terms of the controls. -/
inductive Letter where
  | a
  | b
  | c
  | d
  | e
  deriving DecidableEq, Repr

/-- The rewriting system on letters with the given edges: each edge is a rule, firing at the root of its source. -/
abbrev edges (graph : List (Letter × Letter)) : DeclaredComputation.{0} where
  T := Letter
  Rule := Letter × Letter
  Pos := Unit
  fire edge _ x := if edge ∈ graph ∧ x = edge.1 then some edge.2 else none

/-- A step is an edge. -/
theorem edges_step {graph : List (Letter × Letter)} {x y : Letter} : (edges graph).Step x y ↔ (x, y) ∈ graph := by
  constructor
  · rintro ⟨edge, _, fired⟩
    simp only at fired
    split at fired
    · rename_i present
      obtain ⟨member, rfl⟩ := present
      cases fired
      exact member
    · cases fired
  · intro member
    exact ⟨(x, y), (), by simp [member]⟩

/-- A letter without an outgoing edge is normal. -/
theorem edges_normal {graph : List (Letter × Letter)} {x : Letter} (noEdge : ∀ y, (x, y) ∉ graph) :
    IsNormal (edges graph).Step x :=
  fun y step => noEdge y (edges_step.mp step)

/-- **The diamond** `a → b → d`, `a → c → d`; `e` stands apart. -/
abbrev diamond : DeclaredComputation.{0} :=
  edges [(.a, .b), (.a, .c), (.b, .d), (.c, .d)]

/-- **The fork** `a → b`, `a → c`. -/
abbrev fork : DeclaredComputation.{0} :=
  edges [(.a, .b), (.a, .c)]

/-- The normal form of a letter in the diamond. -/
def diamondNormal : Letter → Letter
  | .e => .e
  | _ => .d

/-- The diamond is confluent: every step keeps the normal form, and every letter reaches its normal form. -/
theorem diamond_confluent : Confluent diamond.Step := by
  have keeps : ∀ {x y : Letter}, ReflTransGen diamond.Step x y → diamondNormal y = diamondNormal x := by
    intro x y steps
    induction steps with
    | refl => rfl
    | tail _ step ih =>
        rw [← ih]
        rcases List.mem_cons.mp (edges_step.mp step) with same | rest
        · cases same; rfl
        rcases List.mem_cons.mp rest with same | rest
        · cases same; rfl
        rcases List.mem_cons.mp rest with same | rest
        · cases same; rfl
        rcases List.mem_singleton.mp rest with same
        cases same; rfl
  have reaches : ∀ x : Letter, ReflTransGen diamond.Step x (diamondNormal x) := by
    intro x
    cases x
    · exact .head (b := .b) (edges_step.mpr (by decide)) (.single (edges_step.mpr (by decide)))
    · exact .single (edges_step.mpr (by decide))
    · exact .single (edges_step.mpr (by decide))
    · exact .refl
    · exact .refl
  intro source left right toLeft toRight
  refine ⟨diamondNormal source, ?_, ?_⟩
  · rw [← keeps toLeft]
    exact reaches left
  · rw [← keeps toRight]
    exact reaches right

/-- The route through `b`. -/
def viaB : diamond.Strategy
  | .a => some ((.a, .b), ())
  | .b => some ((.b, .d), ())
  | .c => some ((.c, .d), ())
  | _ => none

/-- The route through `c`. -/
def viaC : diamond.Strategy
  | .a => some ((.a, .c), ())
  | .b => some ((.b, .d), ())
  | .c => some ((.c, .d), ())
  | _ => none

/-- A strategy that forges the edge `a → e`, which the diamond does not have. -/
def forged : diamond.Strategy :=
  fun _ => some ((.a, .e), ())

/-- **Positive control**: both routes answer `yes` for `b ≡ c` and for `a ≡ d`. -/
theorem routes_answer :
    diamond.convCheck viaB 2 .b .c = .yes ∧ diamond.convCheck viaC 2 .b .c = .yes ∧
      diamond.convCheck viaB 2 .a .d = .yes ∧ diamond.convCheck viaC 2 .a .d = .yes := by
  decide

/-- With too little fuel the checker does not answer. -/
theorem low_fuel_unknown : diamond.convCheck viaB 1 .a .d = .unknown := by
  decide

/-- **Negative control**: the forged edge is not fired, so the forging strategy gets no answer, for the convertible
`a ≡ d` as for `a` and `e`. -/
theorem forged_unknown : diamond.convCheck forged 5 .a .e = .unknown ∧ diamond.convCheck forged 5 .a .d = .unknown := by
  decide

/-- `a` and `e` are not convertible in the diamond: the route through `b` reaches the distinct normal forms `d` and
`e`. -/
theorem a_e_not_convertible : ¬ EqvGen diamond.Step .a .e :=
  not_eqvGen_of_normal_ne (fuel := 2) diamond_confluent viaB
    (edges_normal fun y => by cases y <;> decide) (edges_normal fun y => by cases y <;> decide) (by decide)

/-- **No strategy at any fuel answers `yes` for `a` and `e`.** -/
theorem a_e_never_yes (strategy : diamond.Strategy) (fuel : ℕ) : diamond.convCheck strategy fuel .a .e = .unknown := by
  cases answer : diamond.convCheck strategy fuel .a .e with
  | yes => exact absurd (eqvGen_of_derivable (convCheck_sound strategy answer)) a_e_not_convertible
  | unknown => rfl

/-- `b ≡ c` in the diamond: fire `b → d` and `c → d`, reverse the second, compose. -/
def bcProof : List (Node (conversion diamond)) :=
  [(.firing, .firing .b (.b, .d) (), []), (.firing, .firing .c (.c, .d) (), []),
    (.symm, .terms [.c, .d], [.node 1]), (.trans, .terms [.b, .d, .c], [.node 0, .node 2])]

/-- The tier-0 walk accepts it. -/
theorem bcProof_accepted : check [] bcProof (.node 3) (.b, .c) = true := by
  decide

/-- The forged firing `a → e` has no instance, so the walk refuses it. -/
theorem forged_firing_refused :
    check (P := conversion diamond) [] [(.firing, .firing .a (.a, .e) (), [])] (.node 0) (.a, .e) = false := by
  decide

/-- In the fork, `b` and `c` are convertible through `a`. -/
theorem fork_converts : EqvGen fork.Step .b .c :=
  EqvGen.trans _ _ _ (EqvGen.symm _ _ (EqvGen.rel .a .b (edges_step.mpr (by decide))))
    (EqvGen.rel .a .c (edges_step.mpr (by decide)))

/-- `b` and `c` are normal in the fork. -/
theorem fork_normal : IsNormal fork.Step .b ∧ IsNormal fork.Step .c :=
  ⟨edges_normal fun y => by cases y <;> decide, edges_normal fun y => by cases y <;> decide⟩

/-- The fork is not confluent. -/
theorem fork_not_confluent : ¬ Confluent fork.Step := by
  intro confluent
  obtain ⟨_, toB, toC⟩ := confluent .a .b .c (.single (edges_step.mpr (by decide)))
    (.single (edges_step.mpr (by decide)))
  exact absurd ((fork_normal.1.reflTransGen_eq toB).symm.trans (fork_normal.2.reflTransGen_eq toC)) (by decide)

/-- **No strategy at any fuel answers `yes` for the convertible `b` and `c` of the fork.** -/
theorem fork_never_yes (strategy : fork.Strategy) (fuel : ℕ) : fork.convCheck strategy fuel .b .c = .unknown := by
  have stays : fork.reduce strategy fuel .b = .b ∧ fork.reduce strategy fuel .c = .c :=
    ⟨reduce_of_isNormal fork_normal.1 fuel, reduce_of_isNormal fork_normal.2 fuel⟩
  unfold convCheck
  rw [stays.1, stays.2]
  decide

/-- **Completeness needs confluence**: on the fork, both runs end at normal forms of convertible letters, and the
checker does not answer `yes`. -/
theorem completeness_needs_confluence :
    ¬ ∀ (strategy : fork.Strategy) (fuel : ℕ) (x y : Letter), IsNormal fork.Step (fork.reduce strategy fuel x) →
      IsNormal fork.Step (fork.reduce strategy fuel y) → EqvGen fork.Step x y →
        fork.convCheck strategy fuel x y = .yes :=
  fun complete => by
    have := complete (fun _ => none) 0 .b .c fork_normal.1 fork_normal.2 fork_converts
    rw [fork_never_yes] at this
    cases this

end Controls

#print axioms predecessor_proof_length
#print axioms predecessor_proof_exists
#print axioms predecessor_convCheck
#print axioms predecessor_separation
#print axioms Controls.diamond_confluent
#print axioms Controls.routes_answer
#print axioms Controls.low_fuel_unknown
#print axioms Controls.forged_unknown
#print axioms Controls.a_e_not_convertible
#print axioms Controls.a_e_never_yes
#print axioms Controls.bcProof_accepted
#print axioms Controls.forged_firing_refused
#print axioms Controls.fork_converts
#print axioms Controls.fork_not_confluent
#print axioms Controls.fork_never_yes
#print axioms Controls.completeness_needs_confluence

end Mettapedia.Logic.TierZero.ComputedConversion
