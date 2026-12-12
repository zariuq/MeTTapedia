module

public import Mettapedia.Logic.Supervaluation
public import Mettapedia.GSLT.Core.StoppingConservativity
public import Mettapedia.GSLT.Core.InevitableObservation
public import Mathlib.Order.FixedPoints

/-!
# The determinacy cut: stop exactly where stopping does not change the answer

Making the states of `C` terminal (`cut`) changes a query defined as a least fixed point only at `C`, where the cut
system answers what a stopped state answers. **The cut preserves the query iff the query already gives that answer at
every state of `C`** (`lfp_cut_iff`): permission to stop at `x` is the answer at `x` being settled, with stopping at
`x` counted as one more completion.

* May-reachability (`reach_cut_iff`): a cut state must have reached the goal or be unable to. Over the finite paths
  from `x` this is exactly settledness in the sense of `Logic.Supervaluation` (`reach_settled_iff`), so the cut is
  conservative iff every cut state is settled (`reach_cut_iff_settled`). Stopping on a good prefix or a bad prefix is
  the LTL₃ monitor's halting rule.
* Must-reachability (`inevitable_cut_iff`): a cut state must satisfy the goal exactly when every maximal run from it
  does. A state where must is settled yes but the goal fails is not a permitted stop: stopping adds a maximal run that
  misses the goal.
* Endpoints (`endpoint_cut_iff`): every reachable endpoint survives iff cut states only loop to themselves.
* One-step moves (`move_cut_iff`): every move survives iff cut states have no moves.

`StopAtObservation.target_reachable_iff`, `InevitableObservation.cut_iff`, `StoppingConservativity.all_endpoints_iff`
and the condition of `StoppingConservativity.identity_extension_iff` are the four instances at `C = goal`
(`target_reachable_iff'`, `inevitable_cut_iff'`, `all_endpoints_iff'`, `moves_iff_terminal`). The cut is local: it keeps
the queries settled at `C` and, in general, no others (`StopAtObservation`'s clock).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.Supervaluation.DeterminacyCut

open Mettapedia.Logic.Supervaluation

variable {X : Type*}

/-- Make the states of `C` terminal. -/
def cut (C : X → Prop) (step : X → X → Prop) (x y : X) : Prop := ¬ C x ∧ step x y

theorem pred_eq_iff {P Q : X → Prop} : P = Q ↔ ∀ x, P x ↔ Q x :=
  ⟨fun h _ => h ▸ Iff.rfl, fun h => funext fun x => propext (h x)⟩

/-- **The determinacy cut for least fixed points.** If `Ψ` agrees with `Φ` off `C` and is the constant `terminal` on
`C`, their least fixed points agree iff that of `Φ` is `terminal` on `C`. -/
theorem lfp_cut_iff (Φ Ψ : (X → Prop) →o (X → Prop)) (C terminal : X → Prop)
    (agree : ∀ Q x, ¬ C x → (Ψ Q x ↔ Φ Q x)) (stops : ∀ Q x, C x → (Ψ Q x ↔ terminal x)) :
    OrderHom.lfp Ψ = OrderHom.lfp Φ ↔ ∀ x, C x → (OrderHom.lfp Φ x ↔ terminal x) := by
  have fixedΦ (x : X) : Φ (OrderHom.lfp Φ) x ↔ OrderHom.lfp Φ x := by rw [OrderHom.map_lfp]
  have fixedΨ (x : X) : Ψ (OrderHom.lfp Ψ) x ↔ OrderHom.lfp Ψ x := by rw [OrderHom.map_lfp]
  constructor
  · intro same x hx
    rw [← same]
    exact (fixedΨ x).symm.trans (stops _ x hx)
  · intro settled
    have below : OrderHom.lfp Ψ ≤ OrderHom.lfp Φ := by
      refine OrderHom.lfp_le Ψ fun x h => ?_
      by_cases hx : C x
      · exact (settled x hx).mpr ((stops _ x hx).mp h)
      · exact (fixedΦ x).mp ((agree _ x hx).mp h)
    have above : OrderHom.lfp Φ ≤ OrderHom.lfp Ψ := by
      refine OrderHom.lfp_le Φ fun x h => ?_
      by_cases hx : C x
      · have atΦ : OrderHom.lfp Φ x := (fixedΦ x).mp (Φ.monotone below x h)
        exact (fixedΨ x).mp ((stops _ x hx).mpr ((settled x hx).mp atΦ))
      · exact (fixedΨ x).mp ((agree _ x hx).mpr h)
    exact le_antisymm below above

/-! ## May-reachability -/

/-- The goal holds now or after some finite path. -/
def Reach (step : X → X → Prop) (goal : X → Prop) (x : X) : Prop := ∃ y, Relation.ReflTransGen step x y ∧ goal y

/-- One unfolding of may-reachability. -/
def mayOp (step : X → X → Prop) (goal : X → Prop) : (X → Prop) →o (X → Prop) where
  toFun Q x := goal x ∨ ∃ y, step x y ∧ Q y
  monotone' _ _ h _ := Or.imp_right fun ⟨y, s, q⟩ => ⟨y, s, h y q⟩

theorem reach_eq_lfp (step : X → X → Prop) (goal : X → Prop) : Reach step goal = OrderHom.lfp (mayOp step goal) := by
  have fixed (x : X) : mayOp step goal (OrderHom.lfp (mayOp step goal)) x ↔ OrderHom.lfp (mayOp step goal) x := by
    rw [OrderHom.map_lfp]
  apply le_antisymm
  · intro x reach
    obtain ⟨y, path, hit⟩ := reach
    induction path using Relation.ReflTransGen.head_induction_on with
    | refl => exact (fixed _).mp (.inl hit)
    | head move _ ih => exact (fixed _).mp (.inr ⟨_, move, ih⟩)
  · apply OrderHom.lfp_le
    intro x h
    rcases h with hit | ⟨y, move, z, path, hit⟩
    · exact ⟨x, .refl, hit⟩
    · exact ⟨z, .head move path, hit⟩

/-- **May-reachability survives the cut iff every cut state has reached the goal or cannot reach it.** -/
theorem reach_cut_iff (C : X → Prop) (step : X → X → Prop) (goal : X → Prop) :
    (∀ x, Reach (cut C step) goal x ↔ Reach step goal x) ↔ ∀ x, C x → (Reach step goal x ↔ goal x) := by
  rw [← pred_eq_iff, reach_eq_lfp, reach_eq_lfp]
  refine lfp_cut_iff _ _ C goal (fun Q x hx => ?_) (fun Q x hx => ?_)
  · show (goal x ∨ ∃ y, (¬ C x ∧ step x y) ∧ Q y) ↔ (goal x ∨ ∃ y, step x y ∧ Q y)
    simp [hx]
  · show (goal x ∨ ∃ y, (¬ C x ∧ step x y) ∧ Q y) ↔ goal x
    simp [hx]

/-! ### The supervaluation reading -/

/-- The completions of a state for may-reachability: finite paths continuing from it. -/
def pathFrom (step : X → X → Prop) (x : X) (path : X × List X) : Prop := path.1 = x ∧ List.IsChain step (x :: path.2)

open Classical in
/-- A path reaches the goal somewhere along it. -/
noncomputable def pathHits (goal : X → Prop) (path : X × List X) : Bool := decide (goal path.1 ∨ ∃ z ∈ path.2, goal z)

theorem reach_of_chain {step : X → X → Prop} {goal : X → Prop} :
    ∀ {x : X} {p : List X}, List.IsChain step (x :: p) → ∀ z ∈ p, goal z → Reach step goal x
  | _, [], _, _, member, _ => by cases member
  | x, a :: p, chain, z, member, hit => by
      obtain ⟨move, rest⟩ := List.isChain_cons_cons.mp chain
      rcases List.mem_cons.mp member with rfl | inside
      · exact ⟨z, .single move, hit⟩
      · obtain ⟨y, path, hy⟩ := reach_of_chain rest z inside hit
        exact ⟨y, .head move path, hy⟩

/-- **A state is settled for may-reachability iff reaching the goal from it is reaching the goal at it.** -/
theorem reach_settled_iff (step : X → X → Prop) (goal : X → Prop) (x : X) :
    (∃ b, Settles (pathFrom step) (pathHits goal) x b) ↔ (Reach step goal x ↔ goal x) := by
  classical
  constructor
  · rintro ⟨b, settled⟩
    have trivial := settles_iff.mp settled (x, []) ⟨rfl, .singleton x⟩
    cases b
    · refine iff_of_false (fun ⟨y, path, hit⟩ => ?_) (fun hit => by simp [pathHits, hit] at trivial)
      obtain ⟨p, chain, last⟩ := List.exists_isChain_cons_of_relationReflTransGen path
      have := settles_iff.mp settled (x, p) ⟨rfl, chain⟩
      simp only [pathHits, decide_eq_false_iff_not, not_or, not_exists, not_and] at this
      cases p with
      | nil =>
          simp only [List.getLast_singleton] at last
          subst last
          exact this.1 hit
      | cons a p =>
          rw [List.getLast_cons_cons] at last
          exact this.2 y (by rw [← last]; exact List.getLast_mem _) hit
    · exact iff_of_true ⟨x, .refl, by simpa [pathHits] using trivial⟩ (by simpa [pathHits] using trivial)
  · intro same
    by_cases hit : goal x
    · exact ⟨true, settles_iff.mpr fun ⟨y, p⟩ ⟨hy, _⟩ => by subst hy; simp [pathHits, hit]⟩
    · refine ⟨false, settles_iff.mpr fun ⟨y, p⟩ ⟨hy, chain⟩ => ?_⟩
      subst hy
      simp only [pathHits, decide_eq_false_iff_not, not_or, not_exists, not_and]
      exact ⟨hit, fun z member hz => hit (same.mp (reach_of_chain chain z member hz))⟩

/-- **The cut is conservative for may-reachability iff every cut state is settled.** -/
theorem reach_cut_iff_settled (C : X → Prop) (step : X → X → Prop) (goal : X → Prop) :
    (∀ x, Reach (cut C step) goal x ↔ Reach step goal x) ↔
      ∀ x, C x → ∃ b, Settles (pathFrom step) (pathHits goal) x b := by
  rw [reach_cut_iff]
  exact forall₂_congr fun x _ => (reach_settled_iff step goal x).symm

/-! ## Must-reachability -/

open Mettapedia.GSLT.InevitableObservation

/-- One unfolding of must-reachability. -/
def mustOp (step : X → X → Prop) (goal : X → Prop) : (X → Prop) →o (X → Prop) where
  toFun Q x := goal x ∨ ((∃ y, step x y) ∧ ∀ y, step x y → Q y)
  monotone' _ _ h _ := Or.imp_right fun ⟨live, all⟩ => ⟨live, fun y s => h y (all y s)⟩

theorem inevitable_eq_lfp (step : X → X → Prop) (goal : X → Prop) :
    Inevitable step goal = OrderHom.lfp (mustOp step goal) := by
  have fixed (x : X) : mustOp step goal (OrderHom.lfp (mustOp step goal)) x ↔ OrderHom.lfp (mustOp step goal) x := by
    rw [OrderHom.map_lfp]
  apply le_antisymm
  · intro x must
    induction must with
    | hit ok => exact (fixed _).mp (.inl ok)
    | progress live _ ih => exact (fixed _).mp (.inr ⟨live, ih⟩)
  · apply OrderHom.lfp_le
    intro x h
    rcases h with ok | ⟨live, all⟩
    · exact .hit ok
    · exact .progress live all

/-- **Must-reachability survives the cut iff every cut state satisfies the goal exactly when every maximal run from it
does.** -/
theorem inevitable_cut_iff (C : X → Prop) (step : X → X → Prop) (goal : X → Prop) :
    (∀ x, Inevitable (cut C step) goal x ↔ Inevitable step goal x) ↔
      ∀ x, C x → (Inevitable step goal x ↔ goal x) := by
  rw [← pred_eq_iff, inevitable_eq_lfp, inevitable_eq_lfp]
  refine lfp_cut_iff _ _ C goal (fun Q x hx => ?_) (fun Q x hx => ?_)
  · show (goal x ∨ ((∃ y, ¬ C x ∧ step x y) ∧ ∀ y, ¬ C x ∧ step x y → Q y)) ↔
      (goal x ∨ ((∃ y, step x y) ∧ ∀ y, step x y → Q y))
    simp [hx]
  · show (goal x ∨ ((∃ y, ¬ C x ∧ step x y) ∧ ∀ y, ¬ C x ∧ step x y → Q y)) ↔ goal x
    simp [hx]

/-! ## Endpoints and moves -/

theorem stays_of_loops {step : X → X → Prop} {x y : X} (loops : ∀ z, step x z → x = z)
    (path : Relation.ReflTransGen step x y) : x = y := by
  revert loops
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun _ => rfl
  | @head a c move _ ih =>
      intro loops
      have same := loops c move
      subst same
      exact ih loops

/-- **Every reachable endpoint survives the cut iff cut states only loop to themselves.** -/
theorem endpoint_cut_iff (C : X → Prop) (step : X → X → Prop) :
    (∀ x y, Relation.ReflTransGen (cut C step) x y ↔ Relation.ReflTransGen step x y) ↔
      ∀ x, C x → ∀ y, step x y → x = y := by
  have asReach (r : X → X → Prop) (x y : X) : Relation.ReflTransGen r x y ↔ Reach r (· = y) x :=
    ⟨fun path => ⟨y, path, rfl⟩, fun ⟨_, path, hit⟩ => hit ▸ path⟩
  constructor
  · intro all x hx y move
    have each := (reach_cut_iff C step (· = y)).mp fun z => by rw [← asReach, ← asReach]; exact all z y
    exact (each x hx).mp ((asReach step x y).mp (.single move))
  · intro loops x y
    rw [asReach, asReach]
    refine (reach_cut_iff C step (· = y)).mpr (fun z hz => ?_) x
    exact ⟨fun ⟨w, path, hw⟩ => hw ▸ stays_of_loops (loops z hz) path, fun same => ⟨y, same ▸ .refl, rfl⟩⟩

/-- **Every move survives the cut iff cut states have no moves.** -/
theorem move_cut_iff (C : X → Prop) (step : X → X → Prop) :
    (∀ x y, cut C step x y ↔ step x y) ↔ ∀ x, C x → ∀ y, ¬ step x y :=
  ⟨fun all x hx y move => ((all x y).mpr move).1 hx,
    fun none x y => ⟨And.right, fun move => ⟨fun hx => none x hx y move, move⟩⟩⟩

/-! ## The instances at `C = goal` -/

/-- Cutting at the goal keeps must-reachability: `InevitableObservation.cut_iff`. -/
theorem inevitable_cut_iff' (step : X → X → Prop) (goal : X → Prop) (x : X) :
    Inevitable (cut goal step) goal x ↔ Inevitable step goal x :=
  (inevitable_cut_iff goal step goal).mpr (fun _ hit => iff_of_true (.hit hit) hit) x

section GSLT

open Mettapedia.GSLT Mettapedia.GSLT.StopAtObservation Mettapedia.OSLF.Framework.GSLTTypeSynthesis

variable {S : GSLT} (goal : EquationPredicate S)

theorem multiStep_iff (T : GSLT) (x y : T.Term) : T.MultiStep x y ↔ Relation.ReflTransGen T.Step x y := by
  constructor
  · intro path
    induction path with
    | refl => exact .refl
    | step move _ ih => exact .head move ih
  · intro path
    induction path using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl _
    | head move _ ih => exact .step move ih

/-- Stopping at the goal is the cut at the goal. -/
theorem stopped_step (x y : S.Term) : (stopped goal).Step x y ↔ cut goal S.Step x y := Iff.rfl

theorem stopped_multiStep (x y : S.Term) :
    (stopped goal).MultiStep x y ↔ Relation.ReflTransGen (cut goal S.Step) x y :=
  multiStep_iff (stopped goal) x y

/-- **`StopAtObservation.target_reachable_iff`, as the determinacy cut at the goal.** -/
theorem target_reachable_iff' (start : S.Term) :
    (∃ last, (stopped goal).MultiStep start last ∧ goal last) ↔ semanticReach S goal start := by
  have cutSame := (reach_cut_iff (fun x => goal x) S.Step (fun x => goal x)).mpr
    (fun x hit => iff_of_true ⟨x, .refl, hit⟩ hit) start
  change (∃ last, _ ∧ _) ↔ ∃ last, S.MultiStep start last ∧ goal last
  constructor
  · rintro ⟨last, path, hit⟩
    obtain ⟨y, p, h⟩ := cutSame.mp ⟨last, (stopped_multiStep goal start last).mp path, hit⟩
    exact ⟨y, (multiStep_iff S start y).mpr p, h⟩
  · rintro ⟨last, path, hit⟩
    obtain ⟨y, p, h⟩ := cutSame.mpr ⟨last, (multiStep_iff S start last).mp path, hit⟩
    exact ⟨y, (stopped_multiStep goal start y).mpr p, h⟩

/-- **`StoppingConservativity.all_endpoints_iff`, as the determinacy cut for every endpoint.** -/
theorem all_endpoints_iff' :
    (∀ x y, (stopped goal).MultiStep x y ↔ S.MultiStep x y) ↔ ∀ x y, goal x → S.Step x y → x = y := by
  have h := endpoint_cut_iff (fun x => goal x) S.Step
  constructor
  · intro all x y hit move
    exact h.mp (fun a b => (stopped_multiStep goal a b).symm.trans ((all a b).trans (multiStep_iff S a b))) x hit y move
  · intro loops a b
    exact (stopped_multiStep goal a b).trans
      ((h.mpr fun x hit y move => loops x y hit move) a b |>.trans (multiStep_iff S a b).symm)

/-- **The condition of `StoppingConservativity.identity_extension_iff`, as the determinacy cut for every move.** -/
theorem moves_iff_terminal :
    (∀ x y, (stopped goal).Step x y ↔ S.Step x y) ↔ ∀ x, goal x → S.IsNormalForm x := by
  have h := move_cut_iff (fun x => goal x) S.Step
  constructor
  · rintro all x hit ⟨y, move⟩
    exact h.mp (fun a b => (stopped_step goal a b).symm.trans (all a b)) x hit y move
  · intro normal a b
    exact (stopped_step goal a b).trans (h.mpr (fun x hit y move => normal x hit ⟨y, move⟩) a b)

end GSLT

/-! ## Controls -/

namespace Controls

/-- A chain `0 → 1 → 2` with goal `2`. -/
def chain (x y : Nat) : Prop := y = x + 1 ∧ y ≤ 2

/-- Cutting at `1`, which can still reach the goal but has not, loses may-reachability from `0`. -/
example : Reach chain (· = 2) 0 ∧ ¬ Reach (cut (· = 1) chain) (· = 2) 0 := by
  refine ⟨⟨2, .head ⟨rfl, by omega⟩ (.single ⟨rfl, le_refl 2⟩), rfl⟩, fun ⟨y, path, hit⟩ => ?_⟩
  subst hit
  have stuck : ∀ z, Relation.ReflTransGen (cut (· = 1) chain) 0 z → z ≤ 1 := by
    intro z path
    induction path with
    | refl => omega
    | tail _ move ih =>
        obtain ⟨notOne, next, _⟩ := move
        omega
  exact absurd (stuck 2 path) (by omega)

/-- Cutting at `1` when `1` cannot reach the goal `3` is conservative: `1` is settled no. -/
example (x : Nat) : Reach (cut (· = 1) chain) (· = 3) x ↔ Reach chain (· = 3) x := by
  refine (reach_cut_iff (· = 1) chain (· = 3)).mpr (fun z hz => ?_) x
  subst hz
  refine iff_of_false (fun ⟨y, path, hit⟩ => ?_) (by omega)
  subst hit
  have bounded : ∀ w, Relation.ReflTransGen chain 1 w → w ≤ 2 := by
    intro w path
    induction path with
    | refl => omega
    | tail _ move _ => exact move.2
  exact absurd (bounded 3 path) (by omega)

end Controls

end Mettapedia.Logic.Supervaluation.DeterminacyCut
