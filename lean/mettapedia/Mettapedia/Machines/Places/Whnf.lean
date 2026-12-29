module

public import Mathlib.Logic.Relation
public import Mettapedia.Machines.Places.Core

/-!
# Generic zero-materialization weak-head closure machine on `Place`s

This module builds a generic weak-head reduction machine directly over
`Mettapedia.Machines.Places.Core` (`BindingSyntax`, `Backing`, `Place`) without
materializing any intermediate terms of the target syntax `T`:

* `HeadRole` classifies operator heads into `.app`, `.lam bodyIdx`,
  `.letE valIdx bodyIdx`, and `.other`, abstracting over binder field positions
  (e.g. untyped `λ` at field `0` vs typed Lean `λ` at field `1`, untyped `let`
  at `(0, 1)` vs typed Lean `let` at `(1, 2)`).
* `Frame` combines delayed call-by-name application arguments (`.arg a`) with
  left-to-right strict operator evaluation frames (`.strictF op done todo`) for
  projections (`projBeta`), recursor major premises (`ι`), and strict literal
  operators, supporting both direct `S.mkNode op args` and curried
  `appHead`-spine operators via `isCurried : H → Bool`.
* `HeadService` generalizes head-level services past closed-constant `δ` to
  local `bvarZeta`, `projBeta`, `ι`/recursors, and multi-argument strict
  operators through `fireHead`, `demand`, and `fireStrict`, linked honestly to a
  deterministic 1-step source reduction `sourceStep : B → Nat → T → Option T`.
* `whnfStep` and `runWhnf` perform O(1) environment-extending `β`/`ζ`
  contractions (proved exact via `clos_beta_denote`), zero-copy layer opening
  for `projBeta`/`ι`, and clean unwinding of stuck neutral frames.
* `silentRank` establishes unconditional well-founded termination of silent
  administrative transitions independently of `sizeOf Node`, yielding exact
  adequacy (`whnfPlace_iff`) with no strong-normalization assumption.
* Concrete positive and negative controls instantiate `HeadService` once for a
  language combining `β`, `ζ`, closed `δ`, `bvarZeta`, `projBeta` (direct
  `fst`), `ι` (curried `natRec`), and multi-strict `natAdd`, demonstrating both
  clean neutral unwinding and divergence of `Ω`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places.Whnf

open Mettapedia.Machines.Places

/-! ## 1. Head roles, frames, control, and machine states -/

/-- Structural role of an operator head in weak-head reduction.
* `app`: binary 0-binder application head.
* `lam bodyIdx`: binder abstraction whose single-binder body sits at `bodyIdx`.
* `letE valIdx bodyIdx`: local definition with 0-binder value at `valIdx` and
  1-binder body at `bodyIdx`.
* `other`: constants, constructors, projections, recursors, literals, sorts, etc. -/
inductive HeadRole where
  | app
  | lam (bodyIdx : Nat)
  | letE (valIdx bodyIdx : Nat)
  | other
  deriving DecidableEq

/-- Evaluation frames around the focused `Place`:
* `arg a`: delayed argument on the application spine.
* `strictF op done todo`: strict operator `op` with already-collected arguments
  `done` (in reverse order, most recently collected first) and remaining strict
  arguments `todo` to evaluate left-to-right after the current focus. -/
inductive Frame (Node H : Type) where
  | arg (a : Place Node H)
  | strictF (op : H) (done : List (Place Node H)) (todo : List (Place Node H))

/-- Control state of the weak-head closure machine. -/
inductive Control (Node H : Type) where
  | ev (p : Place Node H)
  | ret (whnf : Place Node H)

/-- Machine configuration: focused control plus continuation frames (innermost
frame at the head of `frames`). -/
structure WhnfState (Node H : Type) where
  ctrl : Control Node H
  frames : List (Frame Node H)

/-- Initial machine configuration for reducing a place `p`. -/
def WhnfState.init {Node H : Type} (p : Place Node H) : WhnfState Node H :=
  ⟨.ev p, []⟩

/-! ## 2. Spine and strict-operator helpers (syntax and places) -/

section Helpers

variable {H T B Node : Type} {S : BindingSyntax H T}

/-- Apply a list of argument terms left-associatively via `appHead`. -/
def applySpineTerm (S : BindingSyntax H T) (appHead : H) (f : T) (args : List T) : T :=
  args.foldl (fun acc a => S.mkNode appHead [(0, acc), (0, a)]) f

/-- Apply a list of argument places left-associatively via synthetic
`Place.app appHead`. -/
def applySpinePlace (appHead : H) (f : Place Node H)
    (args : List (Place Node H)) : Place Node H :=
  args.foldl (fun acc a => Place.app appHead [acc, a]) f

/-- Reconstruct a strict operator application in syntax `T`: curried through
`appHead` when `isCurried op = true`, or a direct `S.mkNode op` otherwise. -/
def rebuildStrictTerm (S : BindingSyntax H T) (appHead : H) (isCurried : H → Bool)
    (op : H) (args : List T) : T :=
  if isCurried op then
    applySpineTerm S appHead (S.mkNode op []) args
  else
    S.mkNode op (args.map fun a => (0, a))

/-- Reconstruct a stuck strict operator application as a `Place` without
materializing any term of `T`. -/
def rebuildStrictPlace (appHead : H) (isCurried : H → Bool)
    (op : H) (args : List (Place Node H)) : Place Node H :=
  if isCurried op then
    applySpinePlace appHead (Place.app op []) args
  else
    Place.app op args

/-- Shape validity for a strict operator `op` applied to `n` arguments. -/
def StrictShapeValid (S : BindingSyntax H T) (isCurried : H → Bool)
    (op : H) (n : Nat) : Prop :=
  if isCurried op then
    S.validShape op []
  else
    S.validShape op (List.replicate n 0)

theorem applySpineTerm_nil (appHead : H) (f : T) :
    applySpineTerm S appHead f [] = f := rfl

theorem applySpineTerm_cons (appHead : H) (f a : T) (args : List T) :
    applySpineTerm S appHead f (a :: args) =
      applySpineTerm S appHead (S.mkNode appHead [(0, f), (0, a)]) args := rfl

theorem applySpineTerm_append (appHead : H) (f : T) (xs ys : List T) :
    applySpineTerm S appHead f (xs ++ ys) =
      applySpineTerm S appHead (applySpineTerm S appHead f xs) ys := by
  simp [applySpineTerm, List.foldl_append]

theorem applySpinePlace_cons (appHead : H) (f a : Place Node H) (args : List (Place Node H)) :
    applySpinePlace appHead f (a :: args) =
      applySpinePlace appHead (Place.app appHead [f, a]) args := rfl

theorem denoteAt_applySpinePlace (V : Backing S B Node) (b : B) (d : Nat)
    (appHead : H) (f : Place Node H) (args : List (Place Node H)) :
    Places.denoteAt V b d (applySpinePlace appHead f args) =
      applySpineTerm S appHead (Places.denoteAt V b d f) (args.map (Places.denoteAt V b d)) := by
  induction args generalizing f with
  | nil => rfl
  | cons a rest ih =>
    rw [applySpinePlace_cons, List.map_cons, applySpineTerm_cons, ih, denoteAt_app]
    rfl

theorem denoteAt_rebuildStrictPlace (V : Backing S B Node) (b : B) (d : Nat)
    (appHead : H) (isCurried : H → Bool) (op : H) (args : List (Place Node H)) :
    Places.denoteAt V b d (rebuildStrictPlace appHead isCurried op args) =
      rebuildStrictTerm S appHead isCurried op (args.map (Places.denoteAt V b d)) := by
  unfold rebuildStrictPlace rebuildStrictTerm
  split
  · rw [denoteAt_applySpinePlace, denoteAt_app]; rfl
  · rw [denoteAt_app, List.map_map]; rfl

theorem applySpinePlace_valid {appHead : H} (happ : S.validShape appHead [0, 0])
    {d : Nat} {f : Place Node H} {args : List (Place Node H)}
    (hf : f.Valid S d) (hargs : ∀ a ∈ args, a.Valid S d) :
    (applySpinePlace appHead f args).Valid S d := by
  induction args generalizing f with
  | nil => exact hf
  | cons a rest ih =>
    rw [applySpinePlace_cons]
    apply ih
    · refine ⟨?_, ?_⟩
      · rw [Place.wf_app]
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hf.1
        · rw [List.mem_singleton] at hx; rw [hx]
          exact (hargs a List.mem_cons_self).1
      · rw [Place.wellShaped_app]
        refine ⟨happ, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hf.2
        · rw [List.mem_singleton] at hx; rw [hx]
          exact (hargs a List.mem_cons_self).2
    · intro x hx
      exact hargs x (List.mem_cons_of_mem _ hx)

theorem rebuildStrictPlace_valid {appHead : H} (happ : S.validShape appHead [0, 0])
    {isCurried : H → Bool} {op : H} {d : Nat} {args : List (Place Node H)}
    (hsh : StrictShapeValid S isCurried op args.length)
    (hargs : ∀ a ∈ args, a.Valid S d) :
    (rebuildStrictPlace appHead isCurried op args).Valid S d := by
  unfold rebuildStrictPlace
  unfold StrictShapeValid at hsh
  split at hsh
  · rename_i hcur
    rw [ite_eq_left hcur]
    apply applySpinePlace_valid happ _ hargs
    refine ⟨?_, ?_⟩
    · rw [Place.wf_app]; intro _ h; cases h
    · rw [Place.wellShaped_app]; exact ⟨hsh, fun _ h => nomatch h⟩
  · rename_i hcur
    rw [ite_eq_right hcur]
    refine ⟨?_, ?_⟩
    · rw [Place.wf_app]; intro a ha; exact (hargs a ha).1
    · rw [Place.wellShaped_app]; exact ⟨hsh, fun a ha => (hargs a ha).2⟩

/-- Denotation of a single evaluation frame wrapping a term `t : T`.
Specification-only; never called by the runtime machine. -/
def wrapFrame (V : Backing S B Node) (b : B) (d : Nat)
    (appHead : H) (isCurried : H → Bool) : Frame Node H → T → T
  | .arg a, t => S.mkNode appHead [(0, t), (0, Places.denoteAt V b d a)]
  | .strictF op done todo, t =>
    rebuildStrictTerm S appHead isCurried op
      (done.reverse.map (Places.denoteAt V b d) ++ [t] ++ todo.map (Places.denoteAt V b d))

/-- Denotation of a frame stack wrapping a term `t : T`. -/
def wrapFrames (V : Backing S B Node) (b : B) (d : Nat)
    (appHead : H) (isCurried : H → Bool) (frames : List (Frame Node H)) (t : T) : T :=
  frames.foldl (fun acc f => wrapFrame V b d appHead isCurried f acc) t

/-- Exact denotation of a `WhnfState` in syntax `T` (specification-only). -/
def WhnfState.denoteAt (V : Backing S B Node) (b : B) (d : Nat)
    (appHead : H) (isCurried : H → Bool) (st : WhnfState Node H) : T :=
  let focus := match st.ctrl with
    | .ev p => Places.denoteAt V b d p
    | .ret w => Places.denoteAt V b d w
  wrapFrames V b d appHead isCurried st.frames focus

/-- Denotations of the contiguous prefix of `.arg` frames before the first
`.strictF` frame (or end of stack). -/
def leadingArgTerms (V : Backing S B Node) (b : B) (d : Nat) : List (Frame Node H) → List T
  | .arg a :: rest => Places.denoteAt V b d a :: leadingArgTerms V b d rest
  | _ => []

theorem wrapFrames_nil (V : Backing S B Node) (b : B) (d : Nat)
    (appHead : H) (isCurried : H → Bool) (t : T) :
    wrapFrames V b d appHead isCurried [] t = t := rfl

theorem wrapFrames_cons (V : Backing S B Node) (b : B) (d : Nat)
    (appHead : H) (isCurried : H → Bool) (f : Frame Node H)
    (frames : List (Frame Node H)) (t : T) :
    wrapFrames V b d appHead isCurried (f :: frames) t =
      wrapFrames V b d appHead isCurried frames (wrapFrame V b d appHead isCurried f t) := rfl

theorem wrapFrames_append (V : Backing S B Node) (b : B) (d : Nat)
    (appHead : H) (isCurried : H → Bool) (fs₁ fs₂ : List (Frame Node H)) (t : T) :
    wrapFrames V b d appHead isCurried (fs₁ ++ fs₂) t =
      wrapFrames V b d appHead isCurried fs₂ (wrapFrames V b d appHead isCurried fs₁ t) := by
  simp [wrapFrames, List.foldl_append]

theorem wrapFrames_map_arg (V : Backing S B Node) (b : B) (d : Nat)
    (appHead : H) (isCurried : H → Bool) (args : List (Place Node H)) (t : T) :
    wrapFrames V b d appHead isCurried (args.map Frame.arg) t =
      applySpineTerm S appHead t (args.map (Places.denoteAt V b d)) := by
  induction args generalizing t with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, wrapFrames_cons, wrapFrame, applySpineTerm_cons]
    exact ih _

theorem WhnfState.denoteAt_init (V : Backing S B Node) (b : B) (d : Nat)
    (appHead : H) (isCurried : H → Bool) (p : Place Node H) :
    (WhnfState.init p).denoteAt V b d appHead isCurried = Places.denoteAt V b d p := rfl

/-! ## 3. Silent-step termination rank (independent of `sizeOf Node`) -/

/-- Node-count budget of a single frame (erased at runtime). -/
def frameBudget (V : Backing S B Node) (b : B) (d : Nat) : Frame Node H → Nat
  | .arg a => 2 * S.nodes (Places.denoteAt V b d a)
  | .strictF _ _ todo => (todo.map fun t => 2 * S.nodes (Places.denoteAt V b d t)).sum + 1

/-- Primary silent-step budget of a `WhnfState`: strictly decreases on app
pushes, `ev ↦ ret`, `demand`, `strictF` operand advances, and frame unwinding,
and stays invariant on closure variable lookups. -/
def stateBudget (V : Backing S B Node) (b : B) (d : Nat) (st : WhnfState Node H) : Nat :=
  (match st.ctrl with
   | .ev p => 2 * S.nodes (Places.denoteAt V b d p) - 1
   | .ret _ => 0) +
  (st.frames.map (frameBudget V b d)).sum

/-- Secondary silent-step tie-breaker: `placeHeight` of an `ev` focus (strictly
decreases on closure environment variable lookup). -/
def focusHeight (V : Backing S B Node) (b : B) (st : WhnfState Node H) : Nat :=
  match st.ctrl with
  | .ev p => placeHeight V b p
  | .ret _ => 0

/-- Lexicographic silent-step termination rank on `Nat × Nat`, completely
independent of `sizeOf Node`. -/
def silentRank (V : Backing S B Node) (b : B) (d : Nat) (st : WhnfState Node H) : Nat × Nat :=
  (stateBudget V b d st, focusHeight V b st)

/-- Strict lexicographic ordering on `silentRank`. -/
abbrev SilentLt (V : Backing S B Node) (b : B) (d : Nat)
    (st₁ st₂ : WhnfState Node H) : Prop :=
  Prod.Lex (· < ·) (· < ·) (silentRank V b d st₁) (silentRank V b d st₂)

theorem silentLt_wf (V : Backing S B Node) (b : B) (d : Nat) :
    WellFounded (SilentLt V b d) :=
  InvImage.wf (silentRank V b d) (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf

private theorem sum_map_two_mul {α : Type} (f : α → Nat) (xs : List α) :
    (xs.map fun x => 2 * f x).sum = 2 * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

/-- Budget-decrease helper for direct strict operators (`demand` inspects a
node `p` and schedules distinct sub-fields `focus` and `todo` without touching
`frames`). -/
theorem demand_budget_lt_direct (V : Backing S B Node) (b : B) (d : Nat)
    {p focus : Place Node H} {op : H} {done todo : List (Place Node H)}
    {frames : List (Frame Node H)}
    (hlt : S.nodes (Places.denoteAt V b d focus) +
        (todo.map fun t => S.nodes (Places.denoteAt V b d t)).sum <
      S.nodes (Places.denoteAt V b d p)) :
    stateBudget V b d ⟨.ev focus, .strictF op done todo :: frames⟩ <
      stateBudget V b d ⟨.ev p, frames⟩ := by
  simp only [stateBudget, List.map_cons, List.sum_cons, frameBudget]
  rw [sum_map_two_mul (fun t => S.nodes (Places.denoteAt V b d t)) todo]
  have hpos_f := S.nodes_pos (Places.denoteAt V b d focus)
  have hpos_p := S.nodes_pos (Places.denoteAt V b d p)
  omega

/-- Budget-decrease helper for curried strict operators (`demand` pops leading
`.arg` frames `args` from `frames` and schedules `focus` and `todo` whose total
node count does not exceed that of `args`). -/
theorem demand_budget_lt_curried (V : Backing S B Node) (b : B) (d : Nat)
    {p focus : Place Node H} {op : H} {done todo args : List (Place Node H)}
    {rest : List (Frame Node H)}
    (hle : S.nodes (Places.denoteAt V b d focus) +
        (todo.map fun t => S.nodes (Places.denoteAt V b d t)).sum ≤
      (args.map fun a => S.nodes (Places.denoteAt V b d a)).sum) :
    stateBudget V b d ⟨.ev focus, .strictF op done todo :: rest⟩ <
      stateBudget V b d ⟨.ev p, args.map Frame.arg ++ rest⟩ := by
  simp only [stateBudget, List.map_cons, List.sum_cons, List.map_append,
    List.sum_append, List.map_map, frameBudget]
  have hargs :
      (args.map (frameBudget V b d ∘ Frame.arg)).sum =
        2 * (args.map fun a => S.nodes (Places.denoteAt V b d a)).sum := by
    simpa [Function.comp_def, frameBudget] using
      sum_map_two_mul (fun a => S.nodes (Places.denoteAt V b d a)) args
  rw [hargs, sum_map_two_mul (fun t => S.nodes (Places.denoteAt V b d t)) todo]
  have hpos_f := S.nodes_pos (Places.denoteAt V b d focus)
  have hpos_p := S.nodes_pos (Places.denoteAt V b d p)
  omega

/-! ## 4. Frame validity and general `HeadService` -/

/-- Semantic readiness of a `.strictF op done todo` evaluation frame:
* while evaluating the current hole, `sourceStep` commutes with the frame;
* if `todo = next :: rest`, moving any WHNF `w` into `done` yields a ready
  frame for `rest`;
* if `todo = []`, any WHNF `w` either triggers `fireStrict` matching one
  `sourceStep`, or leaves the unwound strict application stuck under any extra
  spine arguments. -/
def StrictFrameReady (V : Backing S B Node) (appHead : H) (isCurried : H → Bool)
    (sourceStep : B → Nat → T → Option T)
    (fireStrict : B → Nat → H → List (Place Node H) → Option (Place Node H))
    (b : B) (d : Nat) (op : H) (done : List (Place Node H)) :
    List (Place Node H) → Prop
  | [] =>
    (∀ t t', sourceStep b d t = some t' →
      sourceStep b d
        (rebuildStrictTerm S appHead isCurried op
          (done.reverse.map (Places.denoteAt V b d) ++ [t])) =
      some (rebuildStrictTerm S appHead isCurried op
          (done.reverse.map (Places.denoteAt V b d) ++ [t']))) ∧
    (∀ w : Place Node H, w.Valid S d → sourceStep b d (Places.denoteAt V b d w) = none →
      match fireStrict b d op (done.reverse ++ [w]) with
      | some res =>
        res.Valid S d ∧
        sourceStep b d
          (rebuildStrictTerm S appHead isCurried op
            ((done.reverse ++ [w]).map (Places.denoteAt V b d))) =
        some (Places.denoteAt V b d res)
      | none =>
        ∀ extra : List T,
          sourceStep b d
            (applySpineTerm S appHead
              (rebuildStrictTerm S appHead isCurried op
                ((done.reverse ++ [w]).map (Places.denoteAt V b d)))
              extra) = none)
  | next :: rest =>
    (∀ t t', sourceStep b d t = some t' →
      sourceStep b d
        (rebuildStrictTerm S appHead isCurried op
          (done.reverse.map (Places.denoteAt V b d) ++ [t] ++
            (next :: rest).map (Places.denoteAt V b d))) =
      some (rebuildStrictTerm S appHead isCurried op
          (done.reverse.map (Places.denoteAt V b d) ++ [t'] ++
            (next :: rest).map (Places.denoteAt V b d)))) ∧
    (∀ w : Place Node H, w.Valid S d → sourceStep b d (Places.denoteAt V b d w) = none →
      StrictFrameReady V appHead isCurried sourceStep fireStrict b d op (w :: done) rest)

/-- Validity of a single frame at ambient `(b, d)` against `(appHead, isCurried,
sourceStep, fireStrict)`. -/
def FrameValid (V : Backing S B Node) (appHead : H) (isCurried : H → Bool)
    (sourceStep : B → Nat → T → Option T)
    (fireStrict : B → Nat → H → List (Place Node H) → Option (Place Node H))
    (b : B) (d : Nat) : Frame Node H → Prop
  | .arg a => a.Valid S d
  | .strictF op done todo =>
    (∀ q ∈ done, q.Valid S d) ∧
    (∀ q ∈ todo, q.Valid S d) ∧
    StrictShapeValid S isCurried op (done.length + 1 + todo.length) ∧
    StrictFrameReady V appHead isCurried sourceStep fireStrict b d op done todo

end Helpers

/-- General weak-head reduction service over a pinned `Backing S B Node` and
head classification `role : H → HeadRole`.

Covers `β`, `ζ`, closed `δ`, local `bvarZeta`, `projBeta`, `ι`/recursors, and
multi-argument strict operators through three zero-materialization hooks
(`fireHead`, `demand`, `fireStrict`) proved sound and complete against the
deterministic 1-step source semantics `sourceStep`. -/
structure HeadService {H T B Node : Type} {S : BindingSyntax H T}
    (V : Backing S B Node) (role : H → HeadRole) where
  appHead : H
  isCurried : H → Bool
  sourceStep : B → Nat → T → Option T
  fireHead : B → Nat → NodeForm H (Place Node H) → Option (Place Node H)
  demand : B → Nat → Place Node H → List (Frame Node H) →
    Option (Place Node H × Frame Node H × List (Frame Node H))
  fireStrict : B → Nat → H → List (Place Node H) → Option (Place Node H)
  role_app : ∀ h, role h = .app ↔ h = appHead
  app_shape : ∀ bs, S.validShape appHead bs ↔ bs = [0, 0]
  lam_shape : ∀ h bodyIdx bs, role h = .lam bodyIdx → S.validShape h bs →
    bs[bodyIdx]? = some 1
  letE_shape : ∀ h valIdx bodyIdx bs, role h = .letE valIdx bodyIdx → S.validShape h bs →
    bs[valIdx]? = some 0 ∧ bs[bodyIdx]? = some 1
  sourceStep_beta : ∀ b d f a h fs bodyIdx body,
    S.split f = .op h fs → role h = .lam bodyIdx → fs[bodyIdx]? = some (1, body) →
    sourceStep b d (S.mkNode appHead [(0, f), (0, a)]) = some (S.inst0 body a)
  sourceStep_lam_whnf : ∀ b d t h fs bodyIdx,
    S.split t = .op h fs → role h = .lam bodyIdx →
    sourceStep b d t = none
  sourceStep_zeta : ∀ b d t h fs valIdx bodyIdx val body,
    S.split t = .op h fs → role h = .letE valIdx bodyIdx →
    fs[valIdx]? = some (0, val) → fs[bodyIdx]? = some (1, body) →
    sourceStep b d t = some (S.inst0 body val)
  sourceStep_app_cong : ∀ b d f f' a,
    sourceStep b d f = some f' →
    sourceStep b d (S.mkNode appHead [(0, f), (0, a)]) =
      some (S.mkNode appHead [(0, f'), (0, a)])
  fireHead_bvar_sound : ∀ b d i p',
    fireHead b d (.bvar i) = some p' →
    p'.Valid S d ∧ sourceStep b d (S.mkVar i) = some (Places.denoteAt V b d p')
  fireHead_bvar_none : ∀ b d i,
    fireHead b d (.bvar i) = none →
    ∀ args : List T, sourceStep b d (applySpineTerm S appHead (S.mkVar i) args) = none
  fireHead_op_sound : ∀ b d (p : Place Node H) h fs p',
    p.Valid S d → openLayer V b d p = .op h fs → role h = .other →
    fireHead b d (.op h fs) = some p' →
    p'.Valid S d ∧ sourceStep b d (Places.denoteAt V b d p) = some (Places.denoteAt V b d p')
  demand_some : ∀ b d (p : Place Node H) h fs frames focus frame rest,
    p.Valid S d → openLayer V b d p = .op h fs → role h = .other →
    fireHead b d (.op h fs) = none →
    (∀ f ∈ frames, FrameValid V appHead isCurried sourceStep fireStrict b d f) →
    demand b d p frames = some (focus, frame, rest) →
    focus.Valid S d ∧
    FrameValid V appHead isCurried sourceStep fireStrict b d frame ∧
    (∀ f ∈ rest, FrameValid V appHead isCurried sourceStep fireStrict b d f) ∧
    (WhnfState.mk (.ev focus) (frame :: rest)).denoteAt V b d appHead isCurried =
      (WhnfState.mk (.ev p) frames).denoteAt V b d appHead isCurried ∧
    stateBudget V b d ⟨.ev focus, frame :: rest⟩ < stateBudget V b d ⟨.ev p, frames⟩
  demand_none : ∀ b d (p : Place Node H) h fs frames,
    p.Valid S d → openLayer V b d p = .op h fs → role h = .other →
    fireHead b d (.op h fs) = none →
    (∀ f ∈ frames, FrameValid V appHead isCurried sourceStep fireStrict b d f) →
    demand b d p frames = none →
    sourceStep b d
      (applySpineTerm S appHead (Places.denoteAt V b d p) (leadingArgTerms V b d frames)) = none

/-! ## 5. Source reduction, state validity, and machine execution -/

section Machine

variable {H T B Node : Type} {S : BindingSyntax H T} {V : Backing S B Node}
  {role : H → HeadRole}

/-- Multi-step weak-head source reduction on syntax `T`. -/
abbrev SourceReduces (svc : HeadService V role) (b : B) (d : Nat) : T → T → Prop :=
  Relation.ReflTransGen (fun t u => svc.sourceStep b d t = some u)

/-- Denotation of a `WhnfState` under service `svc` (specification-only). -/
abbrev WhnfState.denote (svc : HeadService V role) (b : B) (d : Nat)
    (st : WhnfState Node H) : T :=
  st.denoteAt V b d svc.appHead svc.isCurried

/-- Full state validity invariant for `WhnfState` under `svc` at `(b, d)`:
* every frame in `st.frames` satisfies `FrameValid`;
* in `.ev p`, `p.Valid S d`;
* in `.ret w`, `w.Valid S d` and `w` applied to any leading `.arg` frames is
  already in source weak-head normal form. -/
def WhnfState.Valid (svc : HeadService V role) (b : B) (d : Nat)
    (st : WhnfState Node H) : Prop :=
  (∀ f ∈ st.frames,
    FrameValid V svc.appHead svc.isCurried svc.sourceStep svc.fireStrict b d f) ∧
  match st.ctrl with
  | .ev p => p.Valid S d
  | .ret w =>
    w.Valid S d ∧
    svc.sourceStep b d
      (applySpineTerm S svc.appHead (Places.denoteAt V b d w)
        (leadingArgTerms V b d st.frames)) = none

theorem WhnfState.valid_init (svc : HeadService V role) (b : B) (d : Nat)
    {p : Place Node H} :
    (WhnfState.init p).Valid svc b d ↔ p.Valid S d := by
  simp [WhnfState.Valid, WhnfState.init]

/-- One deterministic zero-materialization step of the weak-head closure
machine. Returns `none` iff the state is a completed `⟨.ret w, []⟩`. -/
def whnfStep (svc : HeadService V role) (b : B) (d : Nat) :
    WhnfState Node H → Option (WhnfState Node H)
  | ⟨.ret _, []⟩ => none
  | ⟨.ret w, .arg a :: rest⟩ =>
    some ⟨.ret (.app svc.appHead [w, a]), rest⟩
  | ⟨.ret w, .strictF op done [] :: rest⟩ =>
    match svc.fireStrict b d op (done.reverse ++ [w]) with
    | some p' => some ⟨.ev p', rest⟩
    | none =>
      some ⟨.ret (rebuildStrictPlace svc.appHead svc.isCurried op (done.reverse ++ [w])), rest⟩
  | ⟨.ret w, .strictF op done (next :: todo) :: rest⟩ =>
    some ⟨.ev next, .strictF op (w :: done) todo :: rest⟩
  | ⟨.ev p, frames⟩ =>
    match p with
    | .rigid lvl =>
      match svc.fireHead b d (.bvar (d - 1 - lvl)) with
      | some p' => some ⟨.ev p', frames⟩
      | none => some ⟨.ret (.rigid lvl), frames⟩
    | .app h args =>
      match role h with
      | .app =>
        match args with
        | [f, a] => some ⟨.ev f, .arg a :: frames⟩
        | _ => some ⟨.ret (.app h args), frames⟩
      | .other =>
        match svc.fireHead b d (.op h (args.map fun a => (0, a))) with
        | some p' => some ⟨.ev p', frames⟩
        | none =>
          match svc.demand b d (.app h args) frames with
          | some (focus, frame, rest) => some ⟨.ev focus, frame :: rest⟩
          | none => some ⟨.ret (.app h args), frames⟩
      | _ => some ⟨.ret (.app h args), frames⟩
    | .clos node env orig =>
      match V.inspect b node with
      | .bvar i =>
        if h : i < env.length then
          some ⟨.ev env[i], frames⟩
        else
          match svc.fireHead b d (.bvar (i - env.length + (d - orig))) with
          | some p' => some ⟨.ev p', frames⟩
          | none => some ⟨.ret (.clos node env orig), frames⟩
      | .op h fields =>
        match role h with
        | .app =>
          match fields with
          | [(0, fn), (0, arg)] =>
            some ⟨.ev (.clos fn env orig), .arg (.clos arg env orig) :: frames⟩
          | _ => some ⟨.ret (.clos node env orig), frames⟩
        | .lam bodyIdx =>
          match frames with
          | .arg a :: rest =>
            match fields[bodyIdx]? with
            | some (1, bodyNode) =>
              some ⟨.ev (.clos bodyNode (a :: env) orig), rest⟩
            | _ => some ⟨.ret (.clos node env orig), frames⟩
          | _ => some ⟨.ret (.clos node env orig), frames⟩
        | .letE valIdx bodyIdx =>
          match fields[valIdx]?, fields[bodyIdx]? with
          | some (0, valNode), some (1, bodyNode) =>
            some ⟨.ev (.clos bodyNode (.clos valNode env orig :: env) orig), frames⟩
          | _, _ => some ⟨.ret (.clos node env orig), frames⟩
        | .other =>
          let exposedFields := fields.map fun fc => (fc.1, Place.enterBinders d fc.1 fc.2 env orig)
          match svc.fireHead b d (.op h exposedFields) with
          | some p' => some ⟨.ev p', frames⟩
          | none =>
            match svc.demand b d (.clos node env orig) frames with
            | some (focus, frame, rest) => some ⟨.ev focus, frame :: rest⟩
            | none => some ⟨.ret (.clos node env orig), frames⟩

/-- Multi-step machine reachability. -/
abbrev WhnfSteps (svc : HeadService V role) (b : B) (d : Nat) :
    WhnfState Node H → WhnfState Node H → Prop :=
  Relation.ReflTransGen (fun s s' => whnfStep svc b d s = some s')

/-- Extract a completed WHNF `Place` from a halted state. -/
def extractRet {Node H : Type} : WhnfState Node H → Option (Place Node H)
  | ⟨.ret w, []⟩ => some w
  | _ => none

/-- Fueled tail-recursive machine loop returning the WHNF `Place` on completion
and `none` on fuel exhaustion. -/
def runWhnfLoop (svc : HeadService V role) (b : B) (d : Nat) :
    Nat → WhnfState Node H → Option (Place Node H)
  | 0, _ => none
  | n + 1, st =>
    match whnfStep svc b d st with
    | some st' => runWhnfLoop svc b d n st'
    | none => extractRet st

/-- Run the zero-materialization weak-head machine on place `p` for up to `n`
transitions. -/
def runWhnf (svc : HeadService V role) (b : B) (d n : Nat) (p : Place Node H) :
    Option (Place Node H) :=
  runWhnfLoop svc b d n (WhnfState.init p)

/-! ## 6. Core transition classification, soundness, and adequacy -/

private theorem replicate_zero_getElem?_ne_one (n idx : Nat) :
    (List.replicate n 0)[idx]? ≠ some 1 := by
  intro h
  have hmem := List.mem_of_getElem? h
  have hzero := List.eq_of_mem_replicate hmem
  cases hzero

private theorem denoteAt_clos_bvar (V : Backing S B Node) (b : B) (d : Nat)
    {node : Node} {env : List (Place Node H)} {orig i : Nat}
    (hV : V.inspect b node = .bvar i) :
    Places.denoteAt V b d (.clos node env orig) =
      match env[i]? with
      | some q => Places.denoteAt V b d q
      | none => S.mkVar (i - env.length + (d - orig)) := by
  have hins := V.inspect_sound b node
  rw [hV, NodeForm.map] at hins
  have hnode : V.denoteNode b node = S.mkVar i :=
    S.split_injective (hins.symm.trans (S.split_mkVar i).symm)
  rw [denoteAt_clos, hnode, S.subst_var]
  rfl

private theorem placeHeight_env_lt (V : Backing S B Node) (b : B)
    (node : Node) (env : List (Place Node H)) (orig : Nat)
    {i : Nat} (hi : i < env.length) :
    placeHeight V b env[i] < placeHeight V b (.clos node env orig) := by
  rw [placeHeight_clos]
  have hpos := S.nodes_pos (V.denoteNode b node)
  have hle : placeHeight V b env[i] ≤ listMax (env.map (placeHeight V b)) :=
    le_listMax_of_mem (List.mem_map.mpr ⟨env[i], List.getElem_mem hi, rfl⟩)
  omega

private theorem nodes_app_gt (S : BindingSyntax H T) {appHead : H}
    (hshape : S.validShape appHead [0, 0]) (f a : T) :
    S.nodes f + S.nodes a < S.nodes (S.mkNode appHead [(0, f), (0, a)]) := by
  have hlt := S.nodes_lt (S.mkNode appHead [(0, f), (0, a)])
  rw [S.split_mkNode appHead [(0, f), (0, a)] hshape] at hlt
  simpa [NodeForm.fields] using hlt

private theorem sourceStep_wrapFrames_cong (svc : HeadService V role) (b : B) (d : Nat)
    {frames : List (Frame Node H)}
    (hfv : ∀ f ∈ frames,
      FrameValid V svc.appHead svc.isCurried svc.sourceStep svc.fireStrict b d f)
    {t t' : T} (hstep : svc.sourceStep b d t = some t') :
    svc.sourceStep b d (wrapFrames V b d svc.appHead svc.isCurried frames t) =
      some (wrapFrames V b d svc.appHead svc.isCurried frames t') := by
  induction frames generalizing t t' with
  | nil => exact hstep
  | cons f rest ih =>
    have hf := hfv f List.mem_cons_self
    have hrest : ∀ g ∈ rest,
        FrameValid V svc.appHead svc.isCurried svc.sourceStep svc.fireStrict b d g :=
      fun g hg => hfv g (List.mem_cons_of_mem _ hg)
    rw [wrapFrames_cons, wrapFrames_cons]
    apply ih hrest
    cases f with
    | arg a =>
      exact svc.sourceStep_app_cong b d t t' (Places.denoteAt V b d a) hstep
    | strictF op done todo =>
      rcases hf with ⟨_, _, _, hready⟩
      cases todo with
      | nil =>
        simpa [wrapFrame, List.append_nil] using hready.1 t t' hstep
      | cons next more =>
        exact hready.1 t t' hstep

/-- Classification of every single machine transition from a valid state. -/
inductive WhnfTransition (svc : HeadService V role) (b : B) (d : Nat)
    (st : WhnfState Node H) : Option (WhnfState Node H) → Prop
  | final (w : Place Node H) :
      st = ⟨.ret w, []⟩ →
      w.Valid S d →
      svc.sourceStep b d (Places.denoteAt V b d w) = none →
      WhnfTransition svc b d st none
  | silent {st' : WhnfState Node H} :
      st'.Valid svc b d →
      SilentLt V b d st' st →
      st'.denote svc b d = st.denote svc b d →
      WhnfTransition svc b d st (some st')
  | real {st' : WhnfState Node H} :
      st'.Valid svc b d →
      svc.sourceStep b d (st.denote svc b d) = some (st'.denote svc b d) →
      WhnfTransition svc b d st (some st')

/-- Master single-step classification theorem: every step from a valid state is
either terminal (`⟨.ret w, []⟩`), a rank-decreasing denotation-preserving silent
step, or a single source reduction step. -/
theorem whnfStep_transition (svc : HeadService V role) (b : B) (d : Nat)
    {st : WhnfState Node H} (hval : st.Valid svc b d) :
    WhnfTransition svc b d st (whnfStep svc b d st) := by
  have happ : S.validShape svc.appHead [0, 0] := (svc.app_shape [0, 0]).mpr rfl
  rcases st with ⟨ctrl, frames⟩
  rcases hval with ⟨hframes, hctrl⟩
  cases ctrl with
  | ret w =>
    rcases hctrl with ⟨hw, hwhnf⟩
    cases frames with
    | nil =>
      exact .final w rfl hw hwhnf
    | cons f rest =>
      have hf := hframes f List.mem_cons_self
      have hrest : ∀ g ∈ rest,
          FrameValid V svc.appHead svc.isCurried svc.sourceStep svc.fireStrict b d g :=
        fun g hg => hframes g (List.mem_cons_of_mem _ hg)
      cases f with
      | arg a =>
        rw [whnfStep]
        have ha : a.Valid S d := hf
        have hwa : (Place.app svc.appHead [w, a]).Valid S d := by
          refine ⟨?_, ?_⟩
          · rw [Place.wf_app]
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact hw.1
            · simp only [List.mem_singleton] at hx; subst hx; exact ha.1
          · rw [Place.wellShaped_app]
            refine ⟨happ, fun x hx => ?_⟩
            rcases List.mem_cons.mp hx with rfl | hx
            · exact hw.2
            · simp only [List.mem_singleton] at hx; subst hx; exact ha.2
        apply WhnfTransition.silent
        · refine ⟨hrest, hwa, ?_⟩
          rw [denoteAt_app]
          simpa [leadingArgTerms, applySpineTerm_cons] using hwhnf
        · apply Prod.Lex.left
          simp only [stateBudget, List.map_cons, List.sum_cons, frameBudget]
          have hpos := S.nodes_pos (Places.denoteAt V b d a)
          omega
        · simp [WhnfState.denote, WhnfState.denoteAt, wrapFrames_cons, wrapFrame, denoteAt_app]
      | strictF op done todo =>
        rcases hf with ⟨hdone, htodo, hshape, hready⟩
        have hw_whnf : svc.sourceStep b d (Places.denoteAt V b d w) = none := by
          simpa [leadingArgTerms, applySpineTerm_nil] using hwhnf
        cases todo with
        | nil =>
          rw [whnfStep]
          have hfire := hready.2 w hw hw_whnf
          cases hres : svc.fireStrict b d op (done.reverse ++ [w]) with
          | some p' =>
            rw [hres] at hfire
            apply WhnfTransition.real
            · exact ⟨hrest, hfire.1⟩
            · simp only [WhnfState.denote, WhnfState.denoteAt, wrapFrames_cons, wrapFrame]
              apply sourceStep_wrapFrames_cong svc b d hrest
              simpa [List.map_append] using hfire.2
          | none =>
            rw [hres] at hfire
            let w' := rebuildStrictPlace svc.appHead svc.isCurried op (done.reverse ++ [w])
            have hargs_val : ∀ q ∈ done.reverse ++ [w], q.Valid S d := by
              intro q hq
              rcases List.mem_append.mp hq with hq | hq
              · exact hdone q (List.mem_reverse.mp hq)
              · simp only [List.mem_singleton] at hq; subst hq; exact hw
            have hlen : (done.reverse ++ [w]).length = done.length + 1 + ([] : List (Place Node H)).length := by
              simp
            have hw' : w'.Valid S d :=
              rebuildStrictPlace_valid happ (hlen ▸ hshape) hargs_val
            apply WhnfTransition.silent
            · refine ⟨hrest, hw', ?_⟩
              dsimp only [w']
              rw [denoteAt_rebuildStrictPlace]
              exact hfire (leadingArgTerms V b d rest)
            · apply Prod.Lex.left
              simp only [stateBudget, List.map_cons, List.sum_cons, frameBudget, List.map_nil,
                List.sum_nil]
              omega
            · simp [WhnfState.denote, WhnfState.denoteAt, wrapFrames_cons, wrapFrame,
                denoteAt_rebuildStrictPlace, List.map_append]
        | cons next more =>
          rw [whnfStep]
          have hnext : next.Valid S d := htodo next List.mem_cons_self
          have hmore : ∀ q ∈ more, q.Valid S d :=
            fun q hq => htodo q (List.mem_cons_of_mem _ hq)
          have hdone' : ∀ q ∈ w :: done, q.Valid S d := by
            intro q hq
            rcases List.mem_cons.mp hq with rfl | hq
            · exact hw
            · exact hdone q hq
          have hshape' : StrictShapeValid S svc.isCurried op
              ((w :: done).length + 1 + more.length) := by
            simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hshape
          have hready' := hready.2 w hw hw_whnf
          apply WhnfTransition.silent
          · refine ⟨?_, hnext⟩
            intro g hg
            rcases List.mem_cons.mp hg with rfl | hg
            · exact ⟨hdone', hmore, hshape', hready'⟩
            · exact hrest g hg
          · apply Prod.Lex.left
            simp only [stateBudget, List.map_cons, List.sum_cons, frameBudget]
            have hpos := S.nodes_pos (Places.denoteAt V b d next)
            omega
          · simp [WhnfState.denote, WhnfState.denoteAt, wrapFrames_cons, wrapFrame,
              List.reverse_cons, List.map_append, List.append_assoc]
  | ev p =>
    have hp : p.Valid S d := hctrl
    cases p with
    | rigid lvl =>
      rw [whnfStep]
      cases hfh : svc.fireHead b d (.bvar (d - 1 - lvl)) with
      | some p' =>
        have hsound := svc.fireHead_bvar_sound b d (d - 1 - lvl) p' hfh
        apply WhnfTransition.real
        · exact ⟨hframes, hsound.1⟩
        · simp only [WhnfState.denote, WhnfState.denoteAt, denoteAt_rigid]
          exact sourceStep_wrapFrames_cong svc b d hframes hsound.2
      | none =>
        apply WhnfTransition.silent
        · refine ⟨hframes, hp, ?_⟩
          rw [denoteAt_rigid]
          exact svc.fireHead_bvar_none b d (d - 1 - lvl) hfh (leadingArgTerms V b d frames)
        · apply Prod.Lex.left
          simp only [stateBudget]
          have hpos := S.nodes_pos (Places.denoteAt V b d (.rigid lvl))
          omega
        · rfl
    | app h args =>
      have hsh_app : S.validShape h (List.replicate args.length 0) ∧
          ∀ a ∈ args, a.WellShaped S := by
        simpa [Place.wellShaped_app] using hp.2
      have hwf_app : ∀ a ∈ args, a.WF d := by
        simpa [Place.wf_app] using hp.1
      cases hrole : role h with
      | app =>
        have hEq : h = svc.appHead := (svc.role_app h).mp hrole
        subst hEq
        have hrep : List.replicate args.length 0 = [0, 0] :=
          (svc.app_shape _).mp hsh_app.1
        have hlen : args.length = 2 := by
          have := congrArg List.length hrep
          simpa using this
        rcases args with _ | ⟨f, _ | ⟨a, _ | _⟩⟩ <;> simp at hlen
        have hf : f.Valid S d :=
          ⟨hwf_app f List.mem_cons_self, hsh_app.2 f List.mem_cons_self⟩
        have ha : a.Valid S d :=
          ⟨hwf_app a (List.mem_cons_of_mem _ List.mem_cons_self),
           hsh_app.2 a (List.mem_cons_of_mem _ List.mem_cons_self)⟩
        simp only [whnfStep, hrole]
        apply WhnfTransition.silent
        · refine ⟨?_, hf⟩
          intro g hg
          rcases List.mem_cons.mp hg with rfl | hg
          · exact ha
          · exact hframes g hg
        · apply Prod.Lex.left
          simp only [stateBudget, List.map_cons, List.sum_cons, frameBudget]
          have hlt := nodes_app_gt S happ (Places.denoteAt V b d f) (Places.denoteAt V b d a)
          have hpos_f := S.nodes_pos (Places.denoteAt V b d f)
          have hden : Places.denoteAt V b d (.app svc.appHead [f, a]) =
              S.mkNode svc.appHead [(0, Places.denoteAt V b d f), (0, Places.denoteAt V b d a)] := by
            rw [denoteAt_app]; rfl
          rw [hden]
          omega
        · simp [WhnfState.denote, WhnfState.denoteAt, wrapFrames_cons, wrapFrame, denoteAt_app]
      | lam bodyIdx =>
        exact absurd (svc.lam_shape h bodyIdx _ hrole hsh_app.1)
          (replicate_zero_getElem?_ne_one args.length bodyIdx)
      | letE valIdx bodyIdx =>
        exact absurd (svc.letE_shape h valIdx bodyIdx _ hrole hsh_app.1).2
          (replicate_zero_getElem?_ne_one args.length bodyIdx)
      | other =>
        have hopen : openLayer V b d (.app h args) = .op h (args.map fun a => (0, a)) := by
          rw [openLayer]
        simp only [whnfStep, hrole]
        cases hfh : svc.fireHead b d (.op h (args.map fun a => (0, a))) with
        | some p' =>
          have hsound := svc.fireHead_op_sound b d (.app h args) h _ p' hp hopen hrole hfh
          apply WhnfTransition.real
          · exact ⟨hframes, hsound.1⟩
          · simp only [WhnfState.denote, WhnfState.denoteAt]
            exact sourceStep_wrapFrames_cong svc b d hframes hsound.2
        | none =>
          cases hdem : svc.demand b d (.app h args) frames with
          | some res =>
            rcases res with ⟨focus, frame, rest⟩
            have hd := svc.demand_some b d (.app h args) h _ frames focus frame rest
              hp hopen hrole hfh hframes hdem
            apply WhnfTransition.silent
            · refine ⟨?_, hd.1⟩
              intro g hg
              rcases List.mem_cons.mp hg with rfl | hg
              · exact hd.2.1
              · exact hd.2.2.1 g hg
            · exact Prod.Lex.left _ _ hd.2.2.2.2
            · exact hd.2.2.2.1
          | none =>
            have hd := svc.demand_none b d (.app h args) h _ frames
              hp hopen hrole hfh hframes hdem
            apply WhnfTransition.silent
            · exact ⟨hframes, hp, hd⟩
            · apply Prod.Lex.left
              simp only [stateBudget]
              have hpos := S.nodes_pos (Places.denoteAt V b d (.app h args))
              omega
            · rfl
    | clos node env orig =>
      rw [whnfStep]
      have hwf_clos : orig ≤ d ∧ ∀ q ∈ env, q.WF d := by
        simpa [Place.wf_clos] using hp.1
      have hsh_clos : ∀ q ∈ env, q.WellShaped S := by
        simpa [Place.wellShaped_clos] using hp.2
      cases hV : V.inspect b node with
      | bvar i =>
        dsimp only
        by_cases hi : i < env.length
        · rw [dite_eq_left hi]
          have hmem := List.getElem_mem hi
          have hq : env[i].Valid S d := ⟨hwf_clos.2 _ hmem, hsh_clos _ hmem⟩
          have hden : Places.denoteAt V b d (.clos node env orig) = Places.denoteAt V b d env[i] := by
            rw [denoteAt_clos_bvar V b d hV, List.getElem?_eq_getElem hi]
          apply WhnfTransition.silent
          · exact ⟨hframes, hq⟩
          · have hbud : stateBudget V b d ⟨.ev env[i], frames⟩ =
                stateBudget V b d ⟨.ev (.clos node env orig), frames⟩ := by
              simp [stateBudget, hden]
            unfold SilentLt silentRank
            rw [hbud]
            exact Prod.Lex.right _ (placeHeight_env_lt V b node env orig hi)
          · simp [WhnfState.denote, WhnfState.denoteAt, hden]
        · rw [dite_eq_right hi]
          have hden : Places.denoteAt V b d (.clos node env orig) =
              S.mkVar (i - env.length + (d - orig)) := by
            rw [denoteAt_clos_bvar V b d hV, List.getElem?_eq_none (Nat.le_of_not_lt hi)]
          cases hfh : svc.fireHead b d (.bvar (i - env.length + (d - orig))) with
          | some p' =>
            have hsound := svc.fireHead_bvar_sound b d _ p' hfh
            apply WhnfTransition.real
            · exact ⟨hframes, hsound.1⟩
            · simp only [WhnfState.denote, WhnfState.denoteAt, hden]
              exact sourceStep_wrapFrames_cong svc b d hframes hsound.2
          | none =>
            apply WhnfTransition.silent
            · refine ⟨hframes, hp, ?_⟩
              rw [hden]
              exact svc.fireHead_bvar_none b d _ hfh (leadingArgTerms V b d frames)
            · apply Prod.Lex.left
              simp only [stateBudget]
              have hpos := S.nodes_pos (Places.denoteAt V b d (.clos node env orig))
              omega
            · rfl
      | op h fields =>
        dsimp only
        have hins := V.inspect_sound b node
        rw [hV, NodeForm.map] at hins
        have hnode_shape : S.validShape h (fields.map Prod.fst) := by
          have hv := S.split_valid (V.denoteNode b node) h _ hins.symm
          simpa [List.map_map, Function.comp_def] using hv
        have hopen : openLayer V b d (.clos node env orig) =
            .op h (fields.map fun fc => (fc.1, Place.enterBinders d fc.1 fc.2 env orig)) := by
          rw [openLayer, hV]
        have hsplit : S.split (Places.denoteAt V b d (.clos node env orig)) =
            .op h (fields.map fun fc =>
              (fc.1, Places.denoteAt V b (d + fc.1) (Place.enterBinders d fc.1 fc.2 env orig))) := by
          have hs := openLayer_denoteAt V b d hp.1 hp.2
          rw [hopen, NodeForm.mapWithBinders, List.map_map] at hs
          simpa [Function.comp_def] using hs.symm
        cases hrole : role h with
        | app =>
          have hEq : h = svc.appHead := (svc.role_app h).mp hrole
          subst hEq
          have hfs : fields.map Prod.fst = [0, 0] := (svc.app_shape _).mp hnode_shape
          rcases fields with _ | ⟨⟨k₁, fn⟩, _ | ⟨⟨k₂, arg⟩, _ | _⟩⟩ <;> simp at hfs
          obtain ⟨rfl, rfl⟩ := hfs
          have hfn : (Place.clos fn env orig).Valid S d :=
            ⟨by rw [Place.wf_clos]; exact hwf_clos, by rw [Place.wellShaped_clos]; exact hsh_clos⟩
          have harg : (Place.clos arg env orig).Valid S d :=
            ⟨by rw [Place.wf_clos]; exact hwf_clos, by rw [Place.wellShaped_clos]; exact hsh_clos⟩
          have hden : Places.denoteAt V b d (.clos node env orig) =
              S.mkNode svc.appHead
                [(0, Places.denoteAt V b d (.clos fn env orig)),
                 (0, Places.denoteAt V b d (.clos arg env orig))] := by
            apply S.split_injective
            rw [hsplit, S.split_mkNode svc.appHead
              [(0, Places.denoteAt V b d (.clos fn env orig)),
               (0, Places.denoteAt V b d (.clos arg env orig))] happ]
            rfl
          apply WhnfTransition.silent
          · refine ⟨?_, hfn⟩
            intro g hg
            rcases List.mem_cons.mp hg with rfl | hg
            · exact harg
            · exact hframes g hg
          · apply Prod.Lex.left
            simp only [stateBudget, List.map_cons, List.sum_cons, frameBudget]
            have hlt := nodes_app_gt S happ
              (Places.denoteAt V b d (.clos fn env orig))
              (Places.denoteAt V b d (.clos arg env orig))
            have hpos_f := S.nodes_pos (Places.denoteAt V b d (.clos fn env orig))
            rw [hden]
            omega
          · simp [WhnfState.denote, WhnfState.denoteAt, wrapFrames_cons, wrapFrame, hden]
        | lam bodyIdx =>
          have hbi : (fields.map Prod.fst)[bodyIdx]? = some 1 :=
            svc.lam_shape h bodyIdx _ hrole hnode_shape
          rw [List.getElem?_map] at hbi
          cases hget : fields[bodyIdx]? with
          | none => simp [hget] at hbi
          | some fc =>
            rw [hget, Option.map_some] at hbi
            rcases fc with ⟨k, bodyNode⟩
            cases Option.some.inj hbi
            cases frames with
            | nil =>
              apply WhnfTransition.silent
              · refine ⟨hframes, hp, ?_⟩
                simpa [leadingArgTerms, applySpineTerm_nil] using
                  svc.sourceStep_lam_whnf b d _ h _ bodyIdx hsplit hrole
              · apply Prod.Lex.left
                simp only [stateBudget]
                have hpos := S.nodes_pos (Places.denoteAt V b d (.clos node env orig))
                omega
              · rfl
            | cons f rest =>
              cases f with
              | arg a =>
                have ha : a.Valid S d := hframes (.arg a) List.mem_cons_self
                have hrest : ∀ g ∈ rest,
                    FrameValid V svc.appHead svc.isCurried svc.sourceStep svc.fireStrict b d g :=
                  fun g hg => hframes g (List.mem_cons_of_mem _ hg)
                have hbody_val : (Place.clos bodyNode (a :: env) orig).Valid S d := by
                  refine ⟨?_, ?_⟩
                  · rw [Place.wf_clos]
                    refine ⟨hwf_clos.1, fun q hq => ?_⟩
                    rcases List.mem_cons.mp hq with rfl | hq
                    · exact ha.1
                    · exact hwf_clos.2 q hq
                  · rw [Place.wellShaped_clos]
                    intro q hq
                    rcases List.mem_cons.mp hq with rfl | hq
                    · exact ha.2
                    · exact hsh_clos q hq
                simp only [hget]
                apply WhnfTransition.real
                · exact ⟨hrest, hbody_val⟩
                · simp only [WhnfState.denote, WhnfState.denoteAt, wrapFrames_cons, wrapFrame]
                  apply sourceStep_wrapFrames_cong svc b d hrest
                  have hget_split :
                      (fields.map fun fc =>
                        (fc.1, Places.denoteAt V b (d + fc.1)
                          (Place.enterBinders d fc.1 fc.2 env orig)))[bodyIdx]? =
                        some (1, Places.denoteAt V b (d + 1)
                          (Place.enterBinders d 1 bodyNode env orig)) := by
                    rw [List.getElem?_map, hget]
                    rfl
                  have hbeta := svc.sourceStep_beta b d
                    (Places.denoteAt V b d (.clos node env orig))
                    (Places.denoteAt V b d a) h _ bodyIdx _ hsplit hrole hget_split
                  rw [hbeta, clos_beta_denote V b d bodyNode env orig a hwf_clos.1 hwf_clos.2 hsh_clos]
              | strictF op done todo =>
                apply WhnfTransition.silent
                · refine ⟨hframes, hp, ?_⟩
                  simpa [leadingArgTerms, applySpineTerm_nil] using
                    svc.sourceStep_lam_whnf b d _ h _ bodyIdx hsplit hrole
                · apply Prod.Lex.left
                  simp only [stateBudget]
                  have hpos := S.nodes_pos (Places.denoteAt V b d (.clos node env orig))
                  omega
                · rfl
        | letE valIdx bodyIdx =>
          have hlet := svc.letE_shape h valIdx bodyIdx _ hrole hnode_shape
          have hvi := hlet.1
          have hbi := hlet.2
          rw [List.getElem?_map] at hvi hbi
          cases hgetv : fields[valIdx]? with
          | none => simp [hgetv] at hvi
          | some fcv =>
            rw [hgetv, Option.map_some] at hvi
            rcases fcv with ⟨kv, valNode⟩
            cases Option.some.inj hvi
            cases hgetb : fields[bodyIdx]? with
            | none => simp [hgetb] at hbi
            | some fcb =>
              rw [hgetb, Option.map_some] at hbi
              rcases fcb with ⟨kb, bodyNode⟩
              cases Option.some.inj hbi
              have hval_p : (Place.clos valNode env orig).Valid S d :=
                ⟨by rw [Place.wf_clos]; exact hwf_clos,
                 by rw [Place.wellShaped_clos]; exact hsh_clos⟩
              have hbody_val :
                  (Place.clos bodyNode (.clos valNode env orig :: env) orig).Valid S d := by
                refine ⟨?_, ?_⟩
                · rw [Place.wf_clos]
                  refine ⟨hwf_clos.1, fun q hq => ?_⟩
                  rcases List.mem_cons.mp hq with rfl | hq
                  · exact hval_p.1
                  · exact hwf_clos.2 q hq
                · rw [Place.wellShaped_clos]
                  intro q hq
                  rcases List.mem_cons.mp hq with rfl | hq
                  · exact hval_p.2
                  · exact hsh_clos q hq
              simp only [hgetv, hgetb]
              apply WhnfTransition.real
              · exact ⟨hframes, hbody_val⟩
              · simp only [WhnfState.denote, WhnfState.denoteAt]
                apply sourceStep_wrapFrames_cong svc b d hframes
                have hgetv_split :
                    (fields.map fun fc =>
                      (fc.1, Places.denoteAt V b (d + fc.1)
                        (Place.enterBinders d fc.1 fc.2 env orig)))[valIdx]? =
                      some (0, Places.denoteAt V b d (.clos valNode env orig)) := by
                  rw [List.getElem?_map, hgetv]
                  rfl
                have hgetb_split :
                    (fields.map fun fc =>
                      (fc.1, Places.denoteAt V b (d + fc.1)
                        (Place.enterBinders d fc.1 fc.2 env orig)))[bodyIdx]? =
                      some (1, Places.denoteAt V b (d + 1)
                        (Place.enterBinders d 1 bodyNode env orig)) := by
                  rw [List.getElem?_map, hgetb]
                  rfl
                have hzeta := svc.sourceStep_zeta b d
                  (Places.denoteAt V b d (.clos node env orig))
                  h _ valIdx bodyIdx _ _ hsplit hrole hgetv_split hgetb_split
                rw [hzeta, clos_beta_denote V b d bodyNode env orig (.clos valNode env orig)
                  hwf_clos.1 hwf_clos.2 hsh_clos]
        | other =>
          cases hfh : svc.fireHead b d
              (.op h (fields.map fun fc => (fc.1, Place.enterBinders d fc.1 fc.2 env orig))) with
          | some p' =>
            have hsound := svc.fireHead_op_sound b d (.clos node env orig) h _ p'
              hp hopen hrole hfh
            apply WhnfTransition.real
            · exact ⟨hframes, hsound.1⟩
            · simp only [WhnfState.denote, WhnfState.denoteAt]
              exact sourceStep_wrapFrames_cong svc b d hframes hsound.2
          | none =>
            cases hdem : svc.demand b d (.clos node env orig) frames with
            | some res =>
              rcases res with ⟨focus, frame, rest⟩
              have hd := svc.demand_some b d (.clos node env orig) h _ frames focus frame rest
                hp hopen hrole hfh hframes hdem
              apply WhnfTransition.silent
              · refine ⟨?_, hd.1⟩
                intro g hg
                rcases List.mem_cons.mp hg with rfl | hg
                · exact hd.2.1
                · exact hd.2.2.1 g hg
              · exact Prod.Lex.left _ _ hd.2.2.2.2
              · exact hd.2.2.2.1
            | none =>
              have hd := svc.demand_none b d (.clos node env orig) h _ frames
                hp hopen hrole hfh hframes hdem
              apply WhnfTransition.silent
              · exact ⟨hframes, hp, hd⟩
              · apply Prod.Lex.left
                simp only [stateBudget]
                have hpos := S.nodes_pos (Places.denoteAt V b d (.clos node env orig))
                omega
              · rfl

/-- Every transition preserves `WhnfState.Valid`. -/
theorem whnfStep_valid (svc : HeadService V role) (b : B) (d : Nat)
    {st st' : WhnfState Node H} (hval : st.Valid svc b d)
    (hstep : whnfStep svc b d st = some st') :
    st'.Valid svc b d := by
  have h := whnfStep_transition svc b d hval
  rw [hstep] at h
  cases h <;> assumption

/-- Single-step soundness: every transition is either a silent
denotation-preserving step with strictly decreasing `silentRank`, or a single
source reduction step `sourceStep`. -/
theorem whnfStep_sound (svc : HeadService V role) (b : B) (d : Nat)
    {st st' : WhnfState Node H} (hval : st.Valid svc b d)
    (hstep : whnfStep svc b d st = some st') :
    (st'.denote svc b d = st.denote svc b d ∧ SilentLt V b d st' st) ∨
    svc.sourceStep b d (st.denote svc b d) = some (st'.denote svc b d) := by
  have h := whnfStep_transition svc b d hval
  rw [hstep] at h
  cases h with
  | silent _ hlt hden => exact .inl ⟨hden, hlt⟩
  | real _ hred => exact .inr hred

/-- A valid state halts iff it is `⟨.ret w, []⟩` with `w` valid and in source
weak-head normal form. -/
theorem whnfStep_none_iff (svc : HeadService V role) (b : B) (d : Nat)
    {st : WhnfState Node H} (hval : st.Valid svc b d) :
    whnfStep svc b d st = none ↔
      ∃ w, st = ⟨.ret w, []⟩ ∧ w.Valid S d ∧
        svc.sourceStep b d (Places.denoteAt V b d w) = none := by
  constructor
  · intro hnone
    have h := whnfStep_transition svc b d hval
    rw [hnone] at h
    cases h with
    | final w heq hw hwhnf => exact ⟨w, heq, hw, hwhnf⟩
  · rintro ⟨w, rfl, _, _⟩
    rfl

/-- Unconditional silent-step termination: from any valid state, finitely many
machine steps expose either the next source reduction step or the terminal WHNF
answer. -/
theorem expose (svc : HeadService V role) (b : B) (d : Nat)
    (st : WhnfState Node H) (hval : st.Valid svc b d) :
    ∃ st' : WhnfState Node H,
      WhnfSteps svc b d st st' ∧
      st'.Valid svc b d ∧
      st'.denote svc b d = st.denote svc b d ∧
      svc.sourceStep b d (st.denote svc b d) =
        (whnfStep svc b d st').map (WhnfState.denote svc b d) := by
  induction st using (silentLt_wf V b d).induction with
  | h st ih =>
    have act := whnfStep_transition svc b d hval
    cases hstep : whnfStep svc b d st with
    | none =>
      rw [hstep] at act
      cases act with
      | final w heq _ hwhnf =>
        refine ⟨st, .refl, hval, rfl, ?_⟩
        rw [hstep, Option.map_none, heq]
        exact hwhnf
    | some next =>
      rw [hstep] at act
      cases act with
      | real _ hred =>
        exact ⟨st, .refl, hval, rfl, by rw [hstep, Option.map_some, hred]⟩
      | silent hval' hlt hsame =>
        obtain ⟨u, hsteps, hval_u, hden_u, hsrc_u⟩ := ih next hlt hval'
        refine ⟨u, .head hstep hsteps, hval_u, hden_u.trans hsame, ?_⟩
        rw [← hsame, hsrc_u]

/-- Forward simulation: machine execution traces source reductions and
preserves validity. -/
theorem simulate (svc : HeadService V role) (b : B) (d : Nat)
    {st st' : WhnfState Node H} (hval : st.Valid svc b d)
    (hsteps : WhnfSteps svc b d st st') :
    st'.Valid svc b d ∧ SourceReduces svc b d (st.denote svc b d) (st'.denote svc b d) := by
  induction hsteps with
  | refl => exact ⟨hval, .refl⟩
  | @tail u v _ hstep ih =>
    obtain ⟨hu, hred⟩ := ih
    have htr := whnfStep_transition svc b d hu
    rw [hstep] at htr
    cases htr with
    | silent hv _ hden =>
      exact ⟨hv, by rwa [hden]⟩
    | real hv hsrc =>
      exact ⟨hv, hred.tail hsrc⟩

/-- Backward realization: every source reduction path from `st.denote` is
realized by a finite sequence of machine steps. -/
theorem realize (svc : HeadService V role) (b : B) (d : Nat)
    {st : WhnfState Node H} {y : T} (hval : st.Valid svc b d)
    (hred : SourceReduces svc b d (st.denote svc b d) y) :
    ∃ st' : WhnfState Node H,
      WhnfSteps svc b d st st' ∧ st'.Valid svc b d ∧ st'.denote svc b d = y := by
  induction hred with
  | refl => exact ⟨st, .refl, hval, rfl⟩
  | @tail a c _ hstep ih =>
    obtain ⟨u, hpath, hu, hden_u⟩ := ih
    obtain ⟨v, hwalk, hv, hden_v, hsrc_v⟩ := expose svc b d u hu
    rw [hden_u] at hsrc_v
    have hstep' : svc.sourceStep b d a = some c := hstep
    rw [hstep'] at hsrc_v
    cases hnext : whnfStep svc b d v with
    | none => simp [hnext] at hsrc_v
    | some next =>
      rw [hnext, Option.map_some] at hsrc_v
      exact ⟨next, (hpath.trans hwalk).tail hnext, whnfStep_valid svc b d hv hnext,
        (Option.some.inj hsrc_v).symm⟩

theorem runWhnfLoop_path (svc : HeadService V role) (b : B) (d : Nat)
    {n : Nat} {st : WhnfState Node H} {w : Place Node H}
    (hrun : runWhnfLoop svc b d n st = some w) :
    WhnfSteps svc b d st ⟨.ret w, []⟩ := by
  induction n generalizing st with
  | zero => simp [runWhnfLoop] at hrun
  | succ n ih =>
    rw [runWhnfLoop] at hrun
    cases hstep : whnfStep svc b d st with
    | some st' =>
      rw [hstep] at hrun
      exact .head hstep (ih hrun)
    | none =>
      rw [hstep] at hrun
      rcases st with ⟨ctrl, frames⟩
      cases ctrl <;> cases frames <;> simp [extractRet] at hrun
      subst hrun
      exact .refl

theorem runWhnfLoop_complete (svc : HeadService V role) (b : B) (d : Nat)
    {st : WhnfState Node H} {w : Place Node H}
    (hsteps : WhnfSteps svc b d st ⟨.ret w, []⟩) :
    ∃ n, runWhnfLoop svc b d n st = some w := by
  induction hsteps using Relation.ReflTransGen.head_induction_on with
  | refl =>
    exact ⟨1, rfl⟩
  | @head u v hstep _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, by rw [runWhnfLoop, hstep]; exact hn⟩

theorem runWhnfLoop_mono (svc : HeadService V role) (b : B) (d : Nat)
    {n m : Nat} {st : WhnfState Node H} {w : Place Node H}
    (hrun : runWhnfLoop svc b d n st = some w) (hle : n ≤ m) :
    runWhnfLoop svc b d m st = some w := by
  induction n generalizing m st with
  | zero => simp [runWhnfLoop] at hrun
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [runWhnfLoop] at hrun ⊢
      cases hstep : whnfStep svc b d st with
      | some st' =>
        rw [hstep] at hrun
        exact ih hrun (Nat.le_of_succ_le_succ hle)
      | none =>
        rw [hstep] at hrun
        exact hrun

theorem runWhnf_mono (svc : HeadService V role) (b : B) (d : Nat)
    {n m : Nat} {p w : Place Node H}
    (hrun : runWhnf svc b d n p = some w) (hle : n ≤ m) :
    runWhnf svc b d m p = some w :=
  runWhnfLoop_mono svc b d hrun hle

/-- Determinism of `runWhnf`: any two fuel budgets that succeed return the
exact same `Place`. -/
theorem whnfPlace_deterministic (svc : HeadService V role) (b : B) (d : Nat)
    {n₁ n₂ : Nat} {p w₁ w₂ : Place Node H}
    (h₁ : runWhnf svc b d n₁ p = some w₁) (h₂ : runWhnf svc b d n₂ p = some w₂) :
    w₁ = w₂ := by
  have hm₁ := runWhnf_mono svc b d h₁ (Nat.le_max_left n₁ n₂)
  have hm₂ := runWhnf_mono svc b d h₂ (Nat.le_max_right n₁ n₂)
  rw [hm₁] at hm₂
  exact Option.some.inj hm₂

/-- **Soundness of `runWhnf`:** a completed weak-head reduction from a valid
place yields a valid WHNF place reachable by `SourceReduces`. -/
theorem whnfPlace_sound (svc : HeadService V role) (b : B) (d n : Nat)
    {p w : Place Node H} (hp : p.Valid S d)
    (hrun : runWhnf svc b d n p = some w) :
    w.Valid S d ∧
    SourceReduces svc b d (Places.denoteAt V b d p) (Places.denoteAt V b d w) ∧
    svc.sourceStep b d (Places.denoteAt V b d w) = none := by
  have hsteps := runWhnfLoop_path svc b d hrun
  have hinit : (WhnfState.init p).Valid svc b d := (WhnfState.valid_init svc b d).mpr hp
  obtain ⟨hfin, hred⟩ := simulate svc b d hinit hsteps
  obtain ⟨_, hw, hwhnf⟩ := hfin
  exact ⟨hw, hred, hwhnf⟩

/-- **Completeness of `runWhnf`:** any source weak-head normal form reachable
from `denoteAt V b d p` is reached by `runWhnf` in finite fuel with no
normalization assumption. -/
theorem whnfPlace_complete (svc : HeadService V role) (b : B) (d : Nat)
    {p : Place Node H} {y : T} (hp : p.Valid S d)
    (hred : SourceReduces svc b d (Places.denoteAt V b d p) y)
    (hwhnf : svc.sourceStep b d y = none) :
    ∃ n w, runWhnf svc b d n p = some w ∧ w.Valid S d ∧ Places.denoteAt V b d w = y := by
  have hinit : (WhnfState.init p).Valid svc b d := (WhnfState.valid_init svc b d).mpr hp
  obtain ⟨st₁, hsteps₁, hval₁, hden₁⟩ := realize svc b d hinit hred
  obtain ⟨st₂, hsteps₂, hval₂, hden₂, hsrc₂⟩ := expose svc b d st₁ hval₁
  rw [hden₁, hwhnf] at hsrc₂
  have hnone : whnfStep svc b d st₂ = none := by
    cases h : whnfStep svc b d st₂ with
    | none => rfl
    | some _ => simp [h] at hsrc₂
  obtain ⟨w, heq, hw, _⟩ := (whnfStep_none_iff svc b d hval₂).mp hnone
  subst heq
  obtain ⟨n, hrun⟩ := runWhnfLoop_complete svc b d (hsteps₁.trans hsteps₂)
  exact ⟨n, w, hrun, hw, hden₂.trans hden₁⟩

/-- **Exact weak-head adequacy (no strong-normalization assumption):**
`runWhnf` terminates at a place denoting `y` iff `denoteAt V b d p` source-reduces
to `y` and `y` is in source weak-head normal form. -/
theorem whnfPlace_iff (svc : HeadService V role) (b : B) (d : Nat)
    {p : Place Node H} {y : T} (hp : p.Valid S d) :
    (∃ n w, runWhnf svc b d n p = some w ∧ Places.denoteAt V b d w = y) ↔
    SourceReduces svc b d (Places.denoteAt V b d p) y ∧ svc.sourceStep b d y = none := by
  constructor
  · rintro ⟨n, w, hrun, rfl⟩
    obtain ⟨_, hred, hwhnf⟩ := whnfPlace_sound svc b d n hp hrun
    exact ⟨hred, hwhnf⟩
  · rintro ⟨hred, hwhnf⟩
    obtain ⟨n, w, hrun, _, hden⟩ := whnfPlace_complete svc b d hp hred hwhnf
    exact ⟨n, w, hrun, hden⟩

/-- Any deterministic self-looping source term reaches only itself. -/
theorem sourceReduces_self_loop {R : T → Option T} {x y : T}
    (hloop : R x = some x)
    (hred : Relation.ReflTransGen (fun t u => R t = some u) x y) :
    y = x := by
  induction hred using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | @head a c hstep _ ih =>
    rw [hloop] at hstep
    cases Option.some.inj hstep
    exact ih hloop

/-- A self-looping term causes `runWhnf` to return `none` for every finite fuel
bound `n`. -/
theorem whnfPlace_diverges_of_loop (svc : HeadService V role) (b : B) (d : Nat)
    {p : Place Node H} (hp : p.Valid S d)
    (hloop : svc.sourceStep b d (Places.denoteAt V b d p) = some (Places.denoteAt V b d p)) :
    ∀ n, runWhnf svc b d n p = none := by
  intro n
  cases h : runWhnf svc b d n p with
  | none => rfl
  | some w =>
    obtain ⟨_, hred, hwhnf⟩ := whnfPlace_sound svc b d n hp h
    have heq := sourceReduces_self_loop hloop hred
    rw [heq, hloop] at hwhnf
    cases hwhnf

end Machine

/-! ## 7. Concrete nontrivial positive and negative controls -/

namespace Controls

/-- Concrete syntax combining `λ`, `let`, closed constants (`δ`), ambient
variables (`bvarZeta`), pairs with direct `fst` (`projBeta`), natural numbers
with curried `natRec` (`ι`), and literals with 2-operand strict `natAdd`. -/
inductive RecTerm where
  | var (idx : Nat)
  | app (f a : RecTerm)
  | lam (body : RecTerm)
  | letE (val body : RecTerm)
  | const (id : Nat)
  | zero
  | succ (n : RecTerm)
  | mkPair (a b : RecTerm)
  | fst (p : RecTerm)
  | natRec
  | lit (n : Nat)
  | natAdd (a b : RecTerm)
  deriving DecidableEq

/-- Operator heads of `RecTerm`. -/
inductive RecHead where
  | app
  | lam
  | letE
  | const (id : Nat)
  | zero
  | succ
  | mkPair
  | fst
  | natRec
  | lit (n : Nat)
  | natAdd
  deriving DecidableEq

def recValidShape : RecHead → List Nat → Prop
  | .app, bs => bs = [0, 0]
  | .lam, bs => bs = [1]
  | .letE, bs => bs = [0, 1]
  | .const _, bs => bs = []
  | .zero, bs => bs = []
  | .succ, bs => bs = [0]
  | .mkPair, bs => bs = [0, 0]
  | .fst, bs => bs = [0]
  | .natRec, bs => bs = []
  | .lit _, bs => bs = []
  | .natAdd, bs => bs = [0, 0]

def recSplit : RecTerm → NodeForm RecHead RecTerm
  | .var i => .bvar i
  | .app f a => .op .app [(0, f), (0, a)]
  | .lam b => .op .lam [(1, b)]
  | .letE v b => .op .letE [(0, v), (1, b)]
  | .const id => .op (.const id) []
  | .zero => .op .zero []
  | .succ n => .op .succ [(0, n)]
  | .mkPair a b => .op .mkPair [(0, a), (0, b)]
  | .fst p => .op .fst [(0, p)]
  | .natRec => .op .natRec []
  | .lit n => .op (.lit n) []
  | .natAdd a b => .op .natAdd [(0, a), (0, b)]

def recMkNode : RecHead → List (Nat × RecTerm) → RecTerm
  | .app, [(0, f), (0, a)] => .app f a
  | .lam, [(1, b)] => .lam b
  | .letE, [(0, v), (1, b)] => .letE v b
  | .const id, [] => .const id
  | .zero, [] => .zero
  | .succ, [(0, n)] => .succ n
  | .mkPair, [(0, a), (0, b)] => .mkPair a b
  | .fst, [(0, p)] => .fst p
  | .natRec, [] => .natRec
  | .lit n, [] => .lit n
  | .natAdd, [(0, a), (0, b)] => .natAdd a b
  | _, _ => .zero

def recNodes : RecTerm → Nat
  | .var _ | .const _ | .zero | .natRec | .lit _ => 1
  | .lam b | .succ b | .fst b => recNodes b + 1
  | .app f a | .letE f a | .mkPair f a | .natAdd f a => recNodes f + recNodes a + 1

def recLift (c n : Nat) : RecTerm → RecTerm
  | .var i => .var (if i < c then i else i + n)
  | .app f a => .app (recLift c n f) (recLift c n a)
  | .lam b => .lam (recLift (c + 1) n b)
  | .letE v b => .letE (recLift c n v) (recLift (c + 1) n b)
  | .const id => .const id
  | .zero => .zero
  | .succ m => .succ (recLift c n m)
  | .mkPair a b => .mkPair (recLift c n a) (recLift c n b)
  | .fst p => .fst (recLift c n p)
  | .natRec => .natRec
  | .lit k => .lit k
  | .natAdd a b => .natAdd (recLift c n a) (recLift c n b)

def recSubst (σ : Nat → RecTerm) : RecTerm → RecTerm
  | .var i => σ i
  | .app f a => .app (recSubst σ f) (recSubst σ a)
  | .lam b => .lam (recSubst (upN recLift RecTerm.var 1 σ) b)
  | .letE v b => .letE (recSubst σ v) (recSubst (upN recLift RecTerm.var 1 σ) b)
  | .const id => .const id
  | .zero => .zero
  | .succ m => .succ (recSubst σ m)
  | .mkPair a b => .mkPair (recSubst σ a) (recSubst σ b)
  | .fst p => .fst (recSubst σ p)
  | .natRec => .natRec
  | .lit k => .lit k
  | .natAdd a b => .natAdd (recSubst σ a) (recSubst σ b)

def recSyntax : BindingSyntax RecHead RecTerm where
  validShape := recValidShape
  mkVar := RecTerm.var
  mkNode := recMkNode
  split := recSplit
  split_injective := by
    intro x y h
    cases x <;> cases y <;> simp [recSplit] at h
    all_goals first | rfl | exact congrArg _ h | (obtain ⟨rfl, rfl⟩ := h; rfl)
  split_valid := by
    intro t h fs hs
    cases t <;> simp [recSplit] at hs
    all_goals (obtain ⟨rfl, rfl⟩ := hs; rfl)
  split_mkVar _ := rfl
  split_mkNode := by
    intro h fs hv
    cases h <;> simp [recValidShape] at hv
    · rcases fs with _ | ⟨⟨k₁, f⟩, _ | ⟨⟨k₂, a⟩, _ | _⟩⟩ <;> simp at hv
      obtain ⟨rfl, rfl⟩ := hv; rfl
    · rcases fs with _ | ⟨⟨k₁, b⟩, _ | _⟩ <;> simp at hv
      subst hv; rfl
    · rcases fs with _ | ⟨⟨k₁, v⟩, _ | ⟨⟨k₂, b⟩, _ | _⟩⟩ <;> simp at hv
      obtain ⟨rfl, rfl⟩ := hv; rfl
    · cases fs with | nil => rfl | cons _ _ => simp at hv
    · cases fs with | nil => rfl | cons _ _ => simp at hv
    · rcases fs with _ | ⟨⟨k₁, n⟩, _ | _⟩ <;> simp at hv
      subst hv; rfl
    · rcases fs with _ | ⟨⟨k₁, a⟩, _ | ⟨⟨k₂, b⟩, _ | _⟩⟩ <;> simp at hv
      obtain ⟨rfl, rfl⟩ := hv; rfl
    · rcases fs with _ | ⟨⟨k₁, p⟩, _ | _⟩ <;> simp at hv
      subst hv; rfl
    · cases fs with | nil => rfl | cons _ _ => simp at hv
    · cases fs with | nil => rfl | cons _ _ => simp at hv
    · rcases fs with _ | ⟨⟨k₁, a⟩, _ | ⟨⟨k₂, b⟩, _ | _⟩⟩ <;> simp at hv
      obtain ⟨rfl, rfl⟩ := hv; rfl
  nodes := recNodes
  nodes_lt := by
    intro t
    cases t <;> simp [recSplit, NodeForm.fields, recNodes]
  lift := recLift
  subst := recSubst
  split_lift := by
    intro c n t
    cases t <;> rfl
  split_subst := by
    intro σ t
    cases t <;> rfl

/-- Backing environment providing closed definitions (`consts`) and optional
local let-bindings (`localLet` at ambient depth `d` and de Bruijn index `i`). -/
structure RecEnv where
  consts : Nat → Option RecTerm
  localLet : Nat → Nat → Option RecTerm

def recBacking : Backing recSyntax RecEnv RecTerm where
  denoteNode _ t := t
  inspect _ t := recSplit t
  inspect_sound _ t := NodeForm.map_id (recSplit t)

def recRole : RecHead → HeadRole
  | .app => .app
  | .lam => .lam 0
  | .letE => .letE 0 1
  | _ => .other

def recIsCurried : RecHead → Bool
  | .natRec => true
  | _ => false

/-- Deterministic 1-step weak-head source reduction on `RecTerm`:
`β`, `ζ`, closed `δ`, `bvarZeta`, direct `projBeta` (`fst`), curried `ι`
(`natRec`), and left-to-right strict `natAdd`. -/
def recSourceStep (env : RecEnv) (d : Nat) : RecTerm → Option RecTerm
  | .var i => env.localLet d i
  | .const id => env.consts id
  | .letE val body => some (recSyntax.inst0 body val)
  | .fst p =>
    match recSourceStep env d p with
    | some p' => some (.fst p')
    | none =>
      match p with
      | .mkPair a _ => some a
      | _ => none
  | .natAdd a b =>
    match recSourceStep env d a with
    | some a' => some (.natAdd a' b)
    | none =>
      match recSourceStep env d b with
      | some b' => some (.natAdd a b')
      | none =>
        match a, b with
        | .lit m, .lit n => some (.lit (m + n))
        | _, _ => none
  | .app (.lam body) a => some (recSyntax.inst0 body a)
  | .app f a =>
    match recSourceStep env d f with
    | some f' => some (.app f' a)
    | none =>
      match f with
      | .app (.app .natRec base) step =>
        match recSourceStep env d a with
        | some a' => some (.app (.app (.app .natRec base) step) a')
        | none =>
          match a with
          | .zero => some base
          | .succ k =>
            some (.app (.app step k) (.app (.app (.app .natRec base) step) k))
          | _ => none
      | _ => none
  | _ => none

/-- Zero-materialization head redexes: `bvarZeta` and closed `δ`. -/
def recFireHead (env : RecEnv) (d : Nat) :
    NodeForm RecHead (Place RecTerm RecHead) → Option (Place RecTerm RecHead)
  | .bvar i => (env.localLet d i).map fun v => .clos v [] d
  | .op (.const id) [] => (env.consts id).map fun v => .clos v [] d
  | _ => none

/-- Zero-materialization strict-operator demand: direct `fst` and `natAdd`, plus
curried 3-argument `natRec` (keeping `base` and `step` lazy in `done` and
demanding only `major`). -/
def recDemand (env : RecEnv) (d : Nat) (p : Place RecTerm RecHead)
    (frames : List (Frame RecTerm RecHead)) :
    Option (Place RecTerm RecHead × Frame RecTerm RecHead × List (Frame RecTerm RecHead)) :=
  match openLayer recBacking env d p with
  | .op .fst [(0, s)] => some (s, .strictF .fst [] [], frames)
  | .op .natAdd [(0, a), (0, b)] => some (a, .strictF .natAdd [] [b], frames)
  | .op .natRec [] =>
    match frames with
    | .arg base :: .arg step :: .arg major :: rest =>
      some (major, .strictF .natRec [step, base] [], rest)
    | _ => none
  | _ => none

/-- Zero-materialization strict-operator firing: `projBeta` extracts field `0`
directly via `openLayer`, `ι` matches `zero`/`succ` via `openLayer`, and
`natAdd` folds numerals. -/
def recFireStrict (env : RecEnv) (d : Nat) :
    RecHead → List (Place RecTerm RecHead) → Option (Place RecTerm RecHead)
  | .fst, [w] =>
    match openLayer recBacking env d w with
    | .op .mkPair [(0, a), (0, _)] => some a
    | _ => none
  | .natRec, [base, step, w] =>
    match openLayer recBacking env d w with
    | .op .zero [] => some base
    | .op .succ [(0, k)] =>
      some (.app .app
        [.app .app [step, k],
         applySpinePlace .app (.app .natRec []) [base, step, k]])
    | _ => none
  | .natAdd, [w₁, w₂] =>
    match openLayer recBacking env d w₁, openLayer recBacking env d w₂ with
    | .op (.lit m) [], .op (.lit n) [] => some (.app (.lit (m + n)) [])
    | _, _ => none
  | _, _ => none

private theorem denoteAt_clos_nil_self (env : RecEnv) (d : Nat) (t : RecTerm) :
    Places.denoteAt recBacking env d (.clos t [] d) = t := by
  rw [denoteAt_clos]
  simpa [recBacking, Nat.sub_self] using recSyntax.subst_id t

private theorem clos_nil_valid (d : Nat) (t : RecTerm) :
    (Place.clos (H := RecHead) t [] d).Valid recSyntax d := by
  refine ⟨?_, ?_⟩
  · rw [Place.wf_clos]; exact ⟨Nat.le_refl d, fun _ h => nomatch h⟩
  · rw [Place.wellShaped_clos]; intro _ h; cases h

/-- A term that stays stuck under arbitrary further applications. -/
private structure RecStuck (env : RecEnv) (d : Nat) (t : RecTerm) : Prop where
  whnf : recSourceStep env d t = none
  ne_lam : ∀ b, t ≠ .lam b
  ne_natRec2 : ∀ base step, t ≠ .app (.app .natRec base) step
  ne_natRec1 : ∀ base, t ≠ .app .natRec base
  ne_natRec0 : t ≠ .natRec

private theorem recSyntax_mkNode (h : RecHead) (fs : List (Nat × RecTerm)) :
    recSyntax.mkNode h fs = recMkNode h fs := rfl

private theorem recSyntax_mkVar (i : Nat) :
    recSyntax.mkVar i = .var i := rfl

private theorem recSyntax_nodes (t : RecTerm) :
    recSyntax.nodes t = recNodes t := rfl

private theorem recSourceStep_fst (env : RecEnv) (d : Nat) (p : RecTerm) :
    recSourceStep env d (.fst p) =
      match recSourceStep env d p with
      | some p' => some (.fst p')
      | none =>
        match p with
        | .mkPair a _ => some a
        | _ => none := rfl

private theorem recSourceStep_natAdd (env : RecEnv) (d : Nat) (a b : RecTerm) :
    recSourceStep env d (.natAdd a b) =
      match recSourceStep env d a with
      | some a' => some (.natAdd a' b)
      | none =>
        match recSourceStep env d b with
        | some b' => some (.natAdd a b')
        | none =>
          match a, b with
          | .lit m, .lit n => some (.lit (m + n))
          | _, _ => none := rfl

private theorem recSourceStep_natRec3 (env : RecEnv) (d : Nat) (base step a : RecTerm) :
    recSourceStep env d (.app (.app (.app .natRec base) step) a) =
      match recSourceStep env d a with
      | some a' => some (.app (.app (.app .natRec base) step) a')
      | none =>
        match a with
        | .zero => some base
        | .succ k => some (.app (.app step k) (.app (.app (.app .natRec base) step) k))
        | _ => none := rfl

private theorem recSourceStep_app_ne_lam (env : RecEnv) (d : Nat) {f a : RecTerm}
    (hnl : ∀ b, f ≠ .lam b) :
    recSourceStep env d (.app f a) =
      match recSourceStep env d f with
      | some f' => some (.app f' a)
      | none =>
        match f with
        | .app (.app .natRec base) step =>
          match recSourceStep env d a with
          | some a' => some (.app (.app (.app .natRec base) step) a')
          | none =>
            match a with
            | .zero => some base
            | .succ k => some (.app (.app step k) (.app (.app (.app .natRec base) step) k))
            | _ => none
        | _ => none := by
  cases f with
  | lam b => exact absurd rfl (hnl b)
  | app f₁ f₂ =>
    cases f₁ with
    | app g₁ g₂ => cases g₁ <;> rfl
    | _ => rfl
  | _ => rfl

private theorem recStuck_app {env : RecEnv} {d : Nat} {t : RecTerm}
    (hs : RecStuck env d t) (a : RecTerm) : RecStuck env d (.app t a) where
  whnf := by
    rw [recSourceStep_app_ne_lam env d hs.ne_lam, hs.whnf]
    cases t with
    | app f₁ f₂ =>
      cases f₁ with
      | app g₁ g₂ =>
        cases g₁ with
        | natRec => exact absurd rfl (hs.ne_natRec2 g₂ f₂)
        | _ => rfl
      | _ => rfl
    | _ => rfl
  ne_lam _ h := by cases h
  ne_natRec2 base step h := by
    cases h
    exact hs.ne_natRec1 base rfl
  ne_natRec1 _ h := by
    cases h
    exact hs.ne_natRec0 rfl
  ne_natRec0 h := by cases h

private theorem recStuck_spine {env : RecEnv} {d : Nat} {t : RecTerm}
    (hs : RecStuck env d t) (args : List RecTerm) :
    recSourceStep env d (applySpineTerm recSyntax .app t args) = none := by
  induction args generalizing t with
  | nil => exact hs.whnf
  | cons a rest ih =>
    rw [applySpineTerm_cons]
    exact ih (recStuck_app hs a)

private theorem denoteAt_eq_of_openLayer_op {env : RecEnv} {d : Nat}
    {p : Place RecTerm RecHead} (hp : p.Valid recSyntax d) {h : RecHead}
    {fs : List (Nat × Place RecTerm RecHead)}
    (ho : openLayer recBacking env d p = .op h fs) :
    recSplit (Places.denoteAt recBacking env d p) =
      .op h (fs.map fun kc => (kc.1, Places.denoteAt recBacking env (d + kc.1) kc.2)) := by
  have hs := openLayer_denoteAt recBacking env d hp.1 hp.2
  rw [ho, NodeForm.mapWithBinders] at hs
  exact hs.symm

private theorem fst_strictFrameReady (env : RecEnv) (d : Nat) :
    StrictFrameReady recBacking .app recIsCurried recSourceStep recFireStrict env d .fst [] [] := by
  refine ⟨?_, ?_⟩
  · intro t t' hstep
    simp only [rebuildStrictTerm, recIsCurried, Bool.false_eq_true, ↓reduceIte,
      List.reverse_nil, List.map_nil, List.nil_append, List.map_cons, recSyntax_mkNode, recMkNode]
    rw [recSourceStep_fst, hstep]
  · intro w hw hwhnf
    simp only [List.reverse_nil, List.nil_append, recFireStrict]
    cases ho : openLayer recBacking env d w with
    | bvar i =>
      intro extra
      have hsp := openLayer_denoteAt recBacking env d hw.1 hw.2
      rw [ho, NodeForm.mapWithBinders] at hsp
      have hw_eq : Places.denoteAt recBacking env d w = .var i :=
        recSyntax.split_injective hsp.symm
      simp only [rebuildStrictTerm, recIsCurried, Bool.false_eq_true, ↓reduceIte,
        List.map_singleton, recSyntax_mkNode, recMkNode]
      apply recStuck_spine
      exact ⟨(by rw [recSourceStep_fst, hwhnf, hw_eq]),
        (fun _ h => nomatch h), (fun _ _ h => nomatch h),
        (fun _ h => nomatch h), (fun h => nomatch h)⟩
    | op hd fs =>
      have hsp := denoteAt_eq_of_openLayer_op hw ho
      have hvalid := recSyntax.split_valid _ _ _ hsp
      cases hd with
      | mkPair =>
        have hfs : fs.map Prod.fst = [0, 0] := by
          simpa [recSyntax, recValidShape, List.map_map, Function.comp_def] using hvalid
        rcases fs with _ | ⟨⟨k₁, a⟩, _ | ⟨⟨k₂, b⟩, _ | _⟩⟩ <;> simp at hfs
        obtain ⟨rfl, rfl⟩ := hfs
        have ha_mem : (0, a) ∈ (openLayer recBacking env d w).fields := by
          rw [ho]; exact List.mem_cons_self
        have ha : a.Valid recSyntax d :=
          ⟨openLayer_wf recBacking env d hw.1 _ ha_mem,
           openLayer_wellShaped recBacking env d hw.2 _ ha_mem⟩
        have hw_eq : Places.denoteAt recBacking env d w =
            .mkPair (Places.denoteAt recBacking env d a) (Places.denoteAt recBacking env d b) :=
          recSyntax.split_injective hsp
        refine ⟨ha, ?_⟩
        simp only [rebuildStrictTerm, recIsCurried, Bool.false_eq_true, ↓reduceIte,
          List.map_singleton, recSyntax_mkNode, recMkNode]
        rw [recSourceStep_fst, hwhnf, hw_eq]
      | _ =>
        intro extra
        have hnotpair : ∀ a b, Places.denoteAt recBacking env d w ≠ .mkPair a b := by
          intro a b heq
          rw [heq] at hsp
          simp [recSplit] at hsp
        simp only [rebuildStrictTerm, recIsCurried, Bool.false_eq_true, ↓reduceIte,
          List.map_singleton, recSyntax_mkNode, recMkNode]
        apply recStuck_spine
        refine ⟨?_, (fun _ h => nomatch h), (fun _ _ h => nomatch h),
          (fun _ h => nomatch h), (fun h => nomatch h)⟩
        rw [recSourceStep_fst, hwhnf]
        cases hw' : Places.denoteAt recBacking env d w with
        | mkPair a b => exact absurd hw' (hnotpair a b)
        | _ => rfl

private theorem natAdd_strictFrameReady (env : RecEnv) (d : Nat)
    {bPlace : Place RecTerm RecHead} :
    StrictFrameReady recBacking .app recIsCurried recSourceStep recFireStrict
      env d .natAdd [] [bPlace] := by
  refine ⟨?_, ?_⟩
  · intro t t' hstep
    simp only [rebuildStrictTerm, recIsCurried, Bool.false_eq_true, ↓reduceIte,
      List.reverse_nil, List.map_nil, List.nil_append,
      List.singleton_append, List.map_cons, recSyntax_mkNode, recMkNode]
    rw [recSourceStep_natAdd, hstep]
  · intro w₁ hw₁ hwhnf₁
    refine ⟨?_, ?_⟩
    · intro t t' hstep
      simp only [rebuildStrictTerm, recIsCurried, Bool.false_eq_true, ↓reduceIte,
        List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append, List.map_cons, List.map_nil, recSyntax_mkNode, recMkNode]
      rw [recSourceStep_natAdd, hwhnf₁, hstep]
    · intro w₂ hw₂ hwhnf₂
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
        recFireStrict]
      cases ho₁ : openLayer recBacking env d w₁ with
      | bvar i =>
        intro extra
        have hsp₁ := openLayer_denoteAt recBacking env d hw₁.1 hw₁.2
        rw [ho₁, NodeForm.mapWithBinders] at hsp₁
        have heq₁ : Places.denoteAt recBacking env d w₁ = .var i :=
          recSyntax.split_injective hsp₁.symm
        simp only [rebuildStrictTerm, recIsCurried, Bool.false_eq_true, ↓reduceIte,
          List.map_cons, List.map_nil, recSyntax_mkNode, recMkNode]
        apply recStuck_spine
        exact ⟨(by rw [recSourceStep_natAdd, hwhnf₁, hwhnf₂, heq₁]),
          (fun _ h => nomatch h), (fun _ _ h => nomatch h),
          (fun _ h => nomatch h), (fun h => nomatch h)⟩
      | op hd₁ fs₁ =>
        have hsp₁ := denoteAt_eq_of_openLayer_op hw₁ ho₁
        have hval₁ := recSyntax.split_valid _ _ _ hsp₁
        cases hd₁ with
        | lit m =>
          have hfs₁ : fs₁ = [] := by
            cases fs₁ with | nil => rfl | cons _ _ => simp [recSyntax, recValidShape] at hval₁
          subst hfs₁
          have heq₁ : Places.denoteAt recBacking env d w₁ = .lit m :=
            recSyntax.split_injective hsp₁
          cases ho₂ : openLayer recBacking env d w₂ with
          | bvar j =>
            intro extra
            have hsp₂ := openLayer_denoteAt recBacking env d hw₂.1 hw₂.2
            rw [ho₂, NodeForm.mapWithBinders] at hsp₂
            have heq₂ : Places.denoteAt recBacking env d w₂ = .var j :=
              recSyntax.split_injective hsp₂.symm
            simp only [rebuildStrictTerm, recIsCurried, Bool.false_eq_true, ↓reduceIte,
              List.map_cons, List.map_nil, recSyntax_mkNode, recMkNode]
            apply recStuck_spine
            exact ⟨(by rw [recSourceStep_natAdd, hwhnf₁, hwhnf₂, heq₁, heq₂]),
              (fun _ h => nomatch h), (fun _ _ h => nomatch h),
              (fun _ h => nomatch h), (fun h => nomatch h)⟩
          | op hd₂ fs₂ =>
            have hsp₂ := denoteAt_eq_of_openLayer_op hw₂ ho₂
            have hval₂ := recSyntax.split_valid _ _ _ hsp₂
            cases hd₂ with
            | lit n =>
              have hfs₂ : fs₂ = [] := by
                cases fs₂ with | nil => rfl | cons _ _ => simp [recSyntax, recValidShape] at hval₂
              subst hfs₂
              have heq₂ : Places.denoteAt recBacking env d w₂ = .lit n :=
                recSyntax.split_injective hsp₂
              refine ⟨⟨(by rw [Place.wf_app]; intro _ h; cases h),
                (by rw [Place.wellShaped_app]; exact ⟨rfl, fun _ h => nomatch h⟩)⟩, ?_⟩
              simp only [rebuildStrictTerm, recIsCurried, Bool.false_eq_true, ↓reduceIte,
                List.map_cons, List.map_nil, recSyntax_mkNode, recMkNode, denoteAt_app]
              rw [recSourceStep_natAdd, hwhnf₁, hwhnf₂, heq₁, heq₂]
            | _ =>
              intro extra
              have hnotlit : ∀ n, Places.denoteAt recBacking env d w₂ ≠ .lit n := by
                intro n heq; rw [heq] at hsp₂; simp [recSplit] at hsp₂
              simp only [rebuildStrictTerm, recIsCurried, Bool.false_eq_true, ↓reduceIte,
                List.map_cons, List.map_nil, recSyntax_mkNode, recMkNode]
              apply recStuck_spine
              refine ⟨?_, (fun _ h => nomatch h), (fun _ _ h => nomatch h),
                (fun _ h => nomatch h), (fun h => nomatch h)⟩
              rw [recSourceStep_natAdd, hwhnf₁, hwhnf₂, heq₁]
              cases hw₂' : Places.denoteAt recBacking env d w₂ with
              | lit n => exact absurd hw₂' (hnotlit n)
              | _ => rfl
        | _ =>
          intro extra
          have hnotlit : ∀ m, Places.denoteAt recBacking env d w₁ ≠ .lit m := by
            intro m heq; rw [heq] at hsp₁; simp [recSplit] at hsp₁
          simp only [rebuildStrictTerm, recIsCurried, Bool.false_eq_true, ↓reduceIte,
            List.map_cons, List.map_nil, recSyntax_mkNode, recMkNode]
          apply recStuck_spine
          refine ⟨?_, (fun _ h => nomatch h), (fun _ _ h => nomatch h),
            (fun _ h => nomatch h), (fun h => nomatch h)⟩
          rw [recSourceStep_natAdd, hwhnf₁, hwhnf₂]
          cases hw₁' : Places.denoteAt recBacking env d w₁ with
          | lit m => exact absurd hw₁' (hnotlit m)
          | _ => rfl

private theorem natRec_strictFrameReady (env : RecEnv) (d : Nat)
    {base step : Place RecTerm RecHead}
    (hbase : base.Valid recSyntax d) (hstep : step.Valid recSyntax d) :
    StrictFrameReady recBacking .app recIsCurried recSourceStep recFireStrict
      env d .natRec [step, base] [] := by
  have happ : recSyntax.validShape .app [0, 0] := rfl
  refine ⟨?_, ?_⟩
  · intro t t' hred
    simp only [rebuildStrictTerm, recIsCurried, ↓reduceIte,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.map_cons, List.map_nil, applySpineTerm, List.foldl_cons, List.foldl_nil,
      recSyntax_mkNode, recMkNode]
    rw [recSourceStep_natRec3, hred]
  · intro w hw hwhnf
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      recFireStrict]
    cases ho : openLayer recBacking env d w with
    | bvar i =>
      intro extra
      have hsp := openLayer_denoteAt recBacking env d hw.1 hw.2
      rw [ho, NodeForm.mapWithBinders] at hsp
      have hw_eq : Places.denoteAt recBacking env d w = .var i :=
        recSyntax.split_injective hsp.symm
      simp only [rebuildStrictTerm, recIsCurried, ↓reduceIte, List.map_cons, List.map_nil,
        applySpineTerm, List.foldl_cons, List.foldl_nil, recSyntax_mkNode, recMkNode]
      apply recStuck_spine
      exact ⟨(by rw [recSourceStep_natRec3, hwhnf, hw_eq]),
        (fun _ h => nomatch h), (fun _ _ h => nomatch h),
        (fun _ h => nomatch h), (fun h => nomatch h)⟩
    | op hd fs =>
      have hsp := denoteAt_eq_of_openLayer_op hw ho
      have hvalid := recSyntax.split_valid _ _ _ hsp
      cases hd with
      | zero =>
        have hfs : fs = [] := by
          cases fs with | nil => rfl | cons _ _ => simp [recSyntax, recValidShape] at hvalid
        subst hfs
        have hw_eq : Places.denoteAt recBacking env d w = .zero :=
          recSyntax.split_injective hsp
        refine ⟨hbase, ?_⟩
        simp only [rebuildStrictTerm, recIsCurried, ↓reduceIte, List.map_cons, List.map_nil,
          applySpineTerm, List.foldl_cons, List.foldl_nil, recSyntax_mkNode, recMkNode]
        rw [recSourceStep_natRec3, hwhnf, hw_eq]
      | succ =>
        have hfs : fs.map Prod.fst = [0] := by
          simpa [recSyntax, recValidShape, List.map_map, Function.comp_def] using hvalid
        rcases fs with _ | ⟨⟨k₁, kPlace⟩, _ | _⟩ <;> simp at hfs
        subst hfs
        have hk_mem : (0, kPlace) ∈ (openLayer recBacking env d w).fields := by
          rw [ho]; exact List.mem_cons_self
        have hk : kPlace.Valid recSyntax d :=
          ⟨openLayer_wf recBacking env d hw.1 _ hk_mem,
           openLayer_wellShaped recBacking env d hw.2 _ hk_mem⟩
        have hw_eq : Places.denoteAt recBacking env d w =
            .succ (Places.denoteAt recBacking env d kPlace) :=
          recSyntax.split_injective hsp
        have hrec_call :
            (applySpinePlace .app (.app .natRec []) [base, step, kPlace]).Valid recSyntax d := by
          apply applySpinePlace_valid happ
          · exact ⟨(by rw [Place.wf_app]; intro _ h; cases h),
              (by rw [Place.wellShaped_app]; exact ⟨rfl, fun _ h => nomatch h⟩)⟩
          · intro q hq
            rcases List.mem_cons.mp hq with rfl | hq
            · exact hbase
            · rcases List.mem_cons.mp hq with rfl | hq
              · exact hstep
              · simp only [List.mem_singleton] at hq; subst hq; exact hk
        have hstep_k : (Place.app .app [step, kPlace]).Valid recSyntax d := by
          refine ⟨?_, ?_⟩
          · rw [Place.wf_app]
            intro q hq
            rcases List.mem_cons.mp hq with rfl | hq
            · exact hstep.1
            · simp only [List.mem_singleton] at hq; subst hq; exact hk.1
          · rw [Place.wellShaped_app]
            refine ⟨happ, fun q hq => ?_⟩
            rcases List.mem_cons.mp hq with rfl | hq
            · exact hstep.2
            · simp only [List.mem_singleton] at hq; subst hq; exact hk.2
        have hres_val :
            (Place.app .app
              [.app .app [step, kPlace],
               applySpinePlace .app (.app .natRec []) [base, step, kPlace]]).Valid recSyntax d := by
          refine ⟨?_, ?_⟩
          · rw [Place.wf_app]
            intro q hq
            rcases List.mem_cons.mp hq with rfl | hq
            · exact hstep_k.1
            · simp only [List.mem_singleton] at hq; subst hq; exact hrec_call.1
          · rw [Place.wellShaped_app]
            refine ⟨happ, fun q hq => ?_⟩
            rcases List.mem_cons.mp hq with rfl | hq
            · exact hstep_k.2
            · simp only [List.mem_singleton] at hq; subst hq; exact hrec_call.2
        refine ⟨hres_val, ?_⟩
        simp only [rebuildStrictTerm, recIsCurried, ↓reduceIte, List.map_cons, List.map_nil,
          applySpineTerm, List.foldl_cons, List.foldl_nil, denoteAt_app,
          denoteAt_applySpinePlace, recSyntax_mkNode, recMkNode]
        rw [recSourceStep_natRec3, hwhnf, hw_eq]
      | _ =>
        intro extra
        have hnot0 : Places.denoteAt recBacking env d w ≠ .zero := by
          intro heq; rw [heq] at hsp; simp [recSplit] at hsp
        have hnots : ∀ k, Places.denoteAt recBacking env d w ≠ .succ k := by
          intro k heq; rw [heq] at hsp; simp [recSplit] at hsp
        simp only [rebuildStrictTerm, recIsCurried, ↓reduceIte, List.map_cons, List.map_nil,
          applySpineTerm, List.foldl_cons, List.foldl_nil, recSyntax_mkNode, recMkNode]
        apply recStuck_spine
        refine ⟨?_, (fun _ h => nomatch h), (fun _ _ h => nomatch h),
          (fun _ h => nomatch h), (fun h => nomatch h)⟩
        rw [recSourceStep_natRec3, hwhnf]
        cases hw' : Places.denoteAt recBacking env d w with
        | zero => exact absurd hw' hnot0
        | succ k => exact absurd hw' (hnots k)
        | _ => rfl

/-- Complete `HeadService` instance exercising `β`, `ζ`, closed `δ`, `bvarZeta`,
direct `projBeta` (`fst`), curried `ι` (`natRec`), and multi-strict `natAdd`
simultaneously with zero materialization. -/
def recService : HeadService recBacking recRole where
  appHead := .app
  isCurried := recIsCurried
  sourceStep := recSourceStep
  fireHead := recFireHead
  demand := recDemand
  fireStrict := recFireStrict
  role_app := by
    intro h
    cases h <;> simp [recRole]
  app_shape := by intro bs; rfl
  lam_shape := by
    intro h bodyIdx bs hr hs
    cases h <;> simp [recRole] at hr
    subst hr
    simp [recSyntax, recValidShape] at hs
    subst hs; rfl
  letE_shape := by
    intro h valIdx bodyIdx bs hr hs
    cases h <;> simp [recRole] at hr
    obtain ⟨rfl, rfl⟩ := hr
    simp [recSyntax, recValidShape] at hs
    subst hs; exact ⟨rfl, rfl⟩
  sourceStep_beta := by
    intro env d f a h fs bodyIdx body hsp hr hget
    cases h <;> simp [recRole] at hr
    subst hr
    cases f <;> simp [recSyntax, recSplit] at hsp
    obtain ⟨rfl⟩ := hsp
    simp at hget
    subst hget
    rfl
  sourceStep_lam_whnf := by
    intro env d t h fs bodyIdx hsp hr
    cases h <;> simp [recRole] at hr
    cases t <;> simp [recSyntax, recSplit] at hsp
    rfl
  sourceStep_zeta := by
    intro env d t h fs valIdx bodyIdx val body hsp hr hgv hgb
    cases h <;> simp [recRole] at hr
    obtain ⟨rfl, rfl⟩ := hr
    cases t <;> simp [recSyntax, recSplit] at hsp
    obtain ⟨rfl⟩ := hsp
    simp at hgv hgb
    subst hgv; subst hgb
    rfl
  sourceStep_app_cong := by
    intro env d f f' a hstep
    have hnl : ∀ b, f ≠ .lam b := by
      intro b heq; subst heq; simp [recSourceStep] at hstep
    change recSourceStep env d (.app f a) = some (.app f' a)
    rw [recSourceStep_app_ne_lam env d hnl, hstep]
  fireHead_bvar_sound := by
    intro env d i p' hfh
    simp only [recFireHead] at hfh
    cases hl : env.localLet d i with
    | none => simp [hl] at hfh
    | some v =>
      rw [hl, Option.map_some] at hfh
      cases Option.some.inj hfh
      exact ⟨clos_nil_valid d v, by rw [recSyntax_mkVar, recSourceStep, hl, denoteAt_clos_nil_self]⟩
  fireHead_bvar_none := by
    intro env d i hfh args
    simp only [recFireHead] at hfh
    have hnone : env.localLet d i = none := by
      cases hl : env.localLet d i with
      | none => rfl
      | some v => simp [hl] at hfh
    rw [recSyntax_mkVar]
    apply recStuck_spine
    exact ⟨(by simp [recSourceStep, hnone]),
      (fun _ h => nomatch h), (fun _ _ h => nomatch h),
      (fun _ h => nomatch h), (fun h => nomatch h)⟩
  fireHead_op_sound := by
    intro env d p h fs p' hp ho hr hfh
    cases h <;> simp [recFireHead] at hfh
    rename_i id
    cases fs with
    | cons _ _ => simp at hfh
    | nil =>
      dsimp only at hfh
      cases hc : env.consts id with
      | none => simp [hc] at hfh
      | some v =>
        rw [hc, Option.map_some] at hfh
        cases Option.some.inj hfh
        have hsp := denoteAt_eq_of_openLayer_op hp ho
        have hp_eq : Places.denoteAt recBacking env d p = .const id :=
          recSyntax.split_injective hsp
        exact ⟨clos_nil_valid d v, by simp [hp_eq, recSourceStep, hc, denoteAt_clos_nil_self]⟩
  demand_some := by
    intro env d p h fs frames focus frame rest hp ho hr hfh hframes hdem
    have hsp := denoteAt_eq_of_openLayer_op hp ho
    simp only [recDemand, ho] at hdem
    cases h with
    | fst =>
      rcases fs with _ | ⟨⟨k₁, s⟩, _ | _⟩
      · simp at hdem
      · cases k₁ with
        | succ _ => simp at hdem
        | zero =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hdem
          obtain ⟨rfl, rfl, rfl⟩ := hdem
          have hs_mem : (0, s) ∈ (openLayer recBacking env d p).fields := by
            rw [ho]; exact List.mem_cons_self
          have hs : s.Valid recSyntax d :=
            ⟨openLayer_wf recBacking env d hp.1 _ hs_mem,
             openLayer_wellShaped recBacking env d hp.2 _ hs_mem⟩
          have hp_eq : Places.denoteAt recBacking env d p =
              .fst (Places.denoteAt recBacking env d s) :=
            recSyntax.split_injective hsp
          refine ⟨hs, ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), rfl,
            fst_strictFrameReady env d⟩, hframes, ?_, ?_⟩
          · simp [WhnfState.denoteAt, wrapFrames_cons, wrapFrame, rebuildStrictTerm,
              recIsCurried, recSyntax_mkNode, recMkNode, hp_eq]
          · apply demand_budget_lt_direct
            simp [recSyntax_nodes, hp_eq, recNodes]
      · simp at hdem
    | natAdd =>
      rcases fs with _ | ⟨⟨k₁, a⟩, _ | ⟨⟨k₂, b⟩, _ | _⟩⟩
      · simp at hdem
      · simp at hdem
      · cases k₁ with
        | succ _ => simp at hdem
        | zero =>
          cases k₂ with
          | succ _ => simp at hdem
          | zero =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hdem
            obtain ⟨rfl, rfl, rfl⟩ := hdem
            have ha_mem : (0, a) ∈ (openLayer recBacking env d p).fields := by
              rw [ho]; exact List.mem_cons_self
            have hb_mem : (0, b) ∈ (openLayer recBacking env d p).fields := by
              rw [ho]; exact List.mem_cons_of_mem _ List.mem_cons_self
            have ha : a.Valid recSyntax d :=
              ⟨openLayer_wf recBacking env d hp.1 _ ha_mem,
               openLayer_wellShaped recBacking env d hp.2 _ ha_mem⟩
            have hb : b.Valid recSyntax d :=
              ⟨openLayer_wf recBacking env d hp.1 _ hb_mem,
               openLayer_wellShaped recBacking env d hp.2 _ hb_mem⟩
            have hp_eq : Places.denoteAt recBacking env d p =
                .natAdd (Places.denoteAt recBacking env d a) (Places.denoteAt recBacking env d b) :=
              recSyntax.split_injective hsp
            refine ⟨ha, ⟨(fun _ h => nomatch h), (fun q hq => by
                simp only [List.mem_singleton] at hq; subst hq; exact hb),
              rfl, natAdd_strictFrameReady env d⟩, hframes, ?_, ?_⟩
            · simp [WhnfState.denoteAt, wrapFrames_cons, wrapFrame, rebuildStrictTerm,
                recIsCurried, recSyntax_mkNode, recMkNode, hp_eq]
            · apply demand_budget_lt_direct
              simp [recSyntax_nodes, hp_eq, recNodes]
      · simp at hdem
    | natRec =>
      cases fs with
      | cons _ _ => simp at hdem
      | nil =>
        rcases frames with _ | ⟨f₁, _ | ⟨f₂, _ | ⟨f₃, rest'⟩⟩⟩ <;> simp at hdem
        cases f₁ with
        | strictF _ _ _ => simp at hdem
        | arg base =>
          cases f₂ with
          | strictF _ _ _ => simp at hdem
          | arg step =>
            cases f₃ with
            | strictF _ _ _ => simp at hdem
            | arg major =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hdem
              obtain ⟨rfl, rfl, rfl⟩ := hdem
              have hbase : base.Valid recSyntax d := hframes (.arg base) List.mem_cons_self
              have hstep : step.Valid recSyntax d :=
                hframes (.arg step) (List.mem_cons_of_mem _ List.mem_cons_self)
              have hmaj : major.Valid recSyntax d :=
                hframes (.arg major)
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
              have hrest' : ∀ g ∈ rest',
                  FrameValid recBacking .app recIsCurried recSourceStep recFireStrict env d g :=
                fun g hg => hframes g
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg)))
              have hp_eq : Places.denoteAt recBacking env d p = .natRec :=
                recSyntax.split_injective hsp
              refine ⟨hmaj, ⟨fun q hq => ?_, (fun _ h => nomatch h), rfl,
                natRec_strictFrameReady env d hbase hstep⟩, hrest', ?_, ?_⟩
              · rcases List.mem_cons.mp hq with rfl | hq
                · exact hstep
                · simp only [List.mem_singleton] at hq; subst hq; exact hbase
              · simp [WhnfState.denoteAt, wrapFrames_cons, wrapFrame, rebuildStrictTerm,
                  recIsCurried, applySpineTerm, recSyntax_mkNode, recMkNode, hp_eq]
              · have h := demand_budget_lt_curried recBacking env d (p := p) (focus := major)
                  (op := .natRec) (done := [step, base]) (todo := [])
                  (args := [base, step, major]) (rest := rest') (by simp; omega)
                simpa using h
    | _ => simp at hdem
  demand_none := by
    intro env d p h fs frames hp ho hr hfh hframes hdem
    have hsp := denoteAt_eq_of_openLayer_op hp ho
    have hvalid := recSyntax.split_valid _ _ _ hsp
    simp only [recDemand, ho] at hdem
    cases h with
    | app | lam | letE => simp [recRole] at hr
    | fst =>
      have hfs : fs.map Prod.fst = [0] := by
        simpa [recSyntax, recValidShape, List.map_map, Function.comp_def] using hvalid
      rcases fs with _ | ⟨⟨k₁, s⟩, _ | _⟩ <;> simp at hfs
      subst hfs; simp at hdem
    | natAdd =>
      have hfs : fs.map Prod.fst = [0, 0] := by
        simpa [recSyntax, recValidShape, List.map_map, Function.comp_def] using hvalid
      rcases fs with _ | ⟨⟨k₁, a⟩, _ | ⟨⟨k₂, b⟩, _ | _⟩⟩ <;> simp at hfs
      obtain ⟨rfl, rfl⟩ := hfs; simp at hdem
    | const id =>
      have hfs : fs = [] := by
        cases fs with | nil => rfl | cons _ _ => simp [recSyntax, recValidShape] at hvalid
      subst hfs
      have hc : env.consts id = none := by
        simp only [recFireHead] at hfh
        cases h' : env.consts id with | none => rfl | some v => simp [h'] at hfh
      have hp_eq : Places.denoteAt recBacking env d p = .const id :=
        recSyntax.split_injective hsp
      rw [hp_eq]
      apply recStuck_spine
      exact ⟨(by simp [recSourceStep, hc]), (fun _ h => nomatch h),
        (fun _ _ h => nomatch h), (fun _ h => nomatch h), (fun h => nomatch h)⟩
    | zero =>
      have hfs : fs = [] := by
        cases fs with | nil => rfl | cons _ _ => simp [recSyntax, recValidShape] at hvalid
      subst hfs
      have hp_eq : Places.denoteAt recBacking env d p = .zero :=
        recSyntax.split_injective hsp
      rw [hp_eq]
      apply recStuck_spine
      exact ⟨rfl, (fun _ h => nomatch h), (fun _ _ h => nomatch h),
        (fun _ h => nomatch h), (fun h => nomatch h)⟩
    | succ =>
      have hfs : fs.map Prod.fst = [0] := by
        simpa [recSyntax, recValidShape, List.map_map, Function.comp_def] using hvalid
      rcases fs with _ | ⟨⟨k₁, n⟩, _ | _⟩ <;> simp at hfs
      subst hfs
      have hp_eq : Places.denoteAt recBacking env d p =
          .succ (Places.denoteAt recBacking env d n) :=
        recSyntax.split_injective hsp
      rw [hp_eq]
      apply recStuck_spine
      exact ⟨rfl, (fun _ h => nomatch h), (fun _ _ h => nomatch h),
        (fun _ h => nomatch h), (fun h => nomatch h)⟩
    | mkPair =>
      have hfs : fs.map Prod.fst = [0, 0] := by
        simpa [recSyntax, recValidShape, List.map_map, Function.comp_def] using hvalid
      rcases fs with _ | ⟨⟨k₁, a⟩, _ | ⟨⟨k₂, b⟩, _ | _⟩⟩ <;> simp at hfs
      obtain ⟨rfl, rfl⟩ := hfs
      have hp_eq : Places.denoteAt recBacking env d p =
          .mkPair (Places.denoteAt recBacking env d a) (Places.denoteAt recBacking env d b) :=
        recSyntax.split_injective hsp
      rw [hp_eq]
      apply recStuck_spine
      exact ⟨rfl, (fun _ h => nomatch h), (fun _ _ h => nomatch h),
        (fun _ h => nomatch h), (fun h => nomatch h)⟩
    | lit n =>
      have hfs : fs = [] := by
        cases fs with | nil => rfl | cons _ _ => simp [recSyntax, recValidShape] at hvalid
      subst hfs
      have hp_eq : Places.denoteAt recBacking env d p = .lit n :=
        recSyntax.split_injective hsp
      rw [hp_eq]
      apply recStuck_spine
      exact ⟨rfl, (fun _ h => nomatch h), (fun _ _ h => nomatch h),
        (fun _ h => nomatch h), (fun h => nomatch h)⟩
    | natRec =>
      have hfs : fs = [] := by
        cases fs with | nil => rfl | cons _ _ => simp [recSyntax, recValidShape] at hvalid
      subst hfs
      have hp_eq : Places.denoteAt recBacking env d p = .natRec :=
        recSyntax.split_injective hsp
      rw [hp_eq]
      rcases frames with _ | ⟨f₁, r₁⟩
      · rfl
      · cases f₁ with
        | strictF _ _ _ => rfl
        | arg a₁ =>
          rcases r₁ with _ | ⟨f₂, r₂⟩
          · rfl
          · cases f₂ with
            | strictF _ _ _ => rfl
            | arg a₂ =>
              rcases r₂ with _ | ⟨f₃, r₃⟩
              · rfl
              · cases f₃ with
                | strictF _ _ _ => rfl
                | arg a₃ => simp at hdem

/-- Classic diverging self-application `Ω = (λ x. x x) (λ x. x x)`. -/
def omegaTerm : RecTerm :=
  .app (.lam (.app (.var 0) (.var 0))) (.lam (.app (.var 0) (.var 0)))

/-- Sample environment for concrete controls:
* `const 0` unfolds to `let id := λ x. x in λ y. id y` (`δ` + `ζ` + `β`);
* `const 1` unfolds to `succ zero`;
* at depth `1`, `bvar 0` has local let-binding `const 0` (`bvarZeta`). -/
def sampleEnv : RecEnv where
  consts
    | 0 => some (.letE (.lam (.var 0)) (.lam (.app (.var 1) (.var 0))))
    | 1 => some (.succ .zero)
    | _ => none
  localLet
    | 1, 0 => some (.const 0)
    | _, _ => none

/-- **Positive Control 1 (`β` + `ζ` + closed `δ` + `bvarZeta`):**
At depth `1`, `app (rigid 0) (lit 42)` unfolds `rigid 0 ↦ const 0` via
`bvarZeta`, unfolds `const 0 ↦ let id := λ x. x in λ y. id y` via closed `δ`,
contracts `ζ` and two `β` steps in O(1) closure environments, and returns a
valid WHNF `Place` denoting `lit 42`. Also verifies multi-strict `natAdd`
evaluating two nested `fst` redexes left-to-right to `lit 7`. -/
theorem positive_beta_zeta_delta :
    (∃ w, runWhnf recService sampleEnv 1 20
        (.app .app [.rigid 0, .clos (.lit 42) [] 1]) = some w ∧
      w.Valid recSyntax 1 ∧
      Places.denoteAt recBacking sampleEnv 1 w = .lit 42) ∧
    (∃ w, runWhnf recService sampleEnv 0 20
        (.clos (.natAdd (.fst (.mkPair (.lit 3) omegaTerm))
                        (.fst (.mkPair (.lit 4) omegaTerm))) [] 0) = some w ∧
      w.Valid recSyntax 0 ∧
      Places.denoteAt recBacking sampleEnv 0 w = .lit 7) := by
  constructor
  · have hrun :
        runWhnf recService sampleEnv 1 20
          (.app .app [.rigid 0, .clos (.lit 42) [] 1]) =
        some (.clos (.lit 42) [] 1) := by
      simp [runWhnf, runWhnfLoop, WhnfState.init, whnfStep, extractRet,
        recService, recBacking, recRole, recFireHead, recDemand,
        recSplit, sampleEnv, openLayer, Place.enterBinders]
    have hp : (Place.app RecHead.app [.rigid 0, .clos (RecTerm.lit 42) [] 1]).Valid recSyntax 1 := by
      refine ⟨?_, ?_⟩
      · rw [Place.wf_app]
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · rw [Place.wf_rigid]; omega
        · simp only [List.mem_singleton] at hq; subst hq; exact (clos_nil_valid 1 (RecTerm.lit 42)).1
      · rw [Place.wellShaped_app]
        refine ⟨rfl, fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · rw [Place.wellShaped_rigid]; trivial
        · simp only [List.mem_singleton] at hq; subst hq; exact (clos_nil_valid 1 (RecTerm.lit 42)).2
    have hsound := whnfPlace_sound recService sampleEnv 1 20 hp hrun
    exact ⟨.clos (.lit 42) [] 1, hrun, hsound.1, denoteAt_clos_nil_self sampleEnv 1 (.lit 42)⟩
  · have hrun :
        runWhnf recService sampleEnv 0 20
          (.clos (.natAdd (.fst (.mkPair (.lit 3) omegaTerm))
                          (.fst (.mkPair (.lit 4) omegaTerm))) [] 0) =
        some (.app (.lit 7) []) := by
      simp [runWhnf, runWhnfLoop, WhnfState.init, whnfStep, extractRet,
        recService, recBacking, recRole, recFireHead, recDemand,
        recFireStrict, recSplit, sampleEnv, openLayer, Place.enterBinders, freshRigids]
    have hp := clos_nil_valid 0
      (.natAdd (.fst (.mkPair (.lit 3) omegaTerm)) (.fst (.mkPair (.lit 4) omegaTerm)))
    have hsound := whnfPlace_sound recService sampleEnv 0 20 hp hrun
    exact ⟨.app (.lit 7) [], hrun, hsound.1, by rw [denoteAt_app]; rfl⟩

/-- **Positive Control 2 (`projBeta`):**
`fst (mkPair (clos (succ zero) [] 0) Ω)` reduces via `demand`/`strictF`/`fireStrict`
directly to the untouched first-component `Place` `.clos (.succ .zero) [] 0`
without ever touching the diverging second component `Ω` or materializing. -/
theorem positive_projBeta_extracts_place :
    let aPlace : Place RecTerm RecHead := .clos (.succ .zero) [] 0
    let bPlace : Place RecTerm RecHead := .clos omegaTerm [] 0
    let target : Place RecTerm RecHead := .app .fst [.app .mkPair [aPlace, bPlace]]
    runWhnf recService sampleEnv 0 10 target = some aPlace ∧
    aPlace.Valid recSyntax 0 ∧
    Places.denoteAt recBacking sampleEnv 0 aPlace = .succ .zero ∧
    SourceReduces recService sampleEnv 0
      (Places.denoteAt recBacking sampleEnv 0 target) (.succ .zero) := by
  dsimp only
  have hrun :
      runWhnf recService sampleEnv 0 10
        (.app .fst [.app .mkPair [.clos (.succ .zero) [] 0, .clos omegaTerm [] 0]]) =
      some (.clos (.succ .zero) [] 0) := by
    simp [runWhnf, runWhnfLoop, WhnfState.init, whnfStep, extractRet,
      recService, recBacking, recRole, recFireHead, recDemand,
      recFireStrict, recSplit, sampleEnv, openLayer, Place.enterBinders, freshRigids]
  have ha := clos_nil_valid 0 (.succ .zero)
  have hb := clos_nil_valid 0 omegaTerm
  have hpair : (Place.app .mkPair [.clos (.succ .zero) [] 0, .clos omegaTerm [] 0]).Valid
      recSyntax 0 := by
    refine ⟨?_, ?_⟩
    · rw [Place.wf_app]
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ha.1
      · simp only [List.mem_singleton] at hq; subst hq; exact hb.1
    · rw [Place.wellShaped_app]
      refine ⟨rfl, fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ha.2
      · simp only [List.mem_singleton] at hq; subst hq; exact hb.2
  have htarget :
      (Place.app .fst [.app .mkPair [.clos (.succ .zero) [] 0, .clos omegaTerm [] 0]]).Valid
        recSyntax 0 := by
    refine ⟨?_, ?_⟩
    · rw [Place.wf_app]
      intro q hq; simp only [List.mem_singleton] at hq; subst hq; exact hpair.1
    · rw [Place.wellShaped_app]
      exact ⟨rfl, fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact hpair.2⟩
  have hsound := whnfPlace_sound recService sampleEnv 0 10 htarget hrun
  have hden := denoteAt_clos_nil_self sampleEnv 0 (.succ .zero)
  have hred := hsound.2.1
  rw [hden] at hred
  exact ⟨hrun, ha, hden, hred⟩

/-- **Positive Control 3 (`ι`/recursor):**
`natRec (const 1) (λ k. λ ih. fst (mkPair ih Ω)) (succ (succ zero))` recurses
twice through `succ (succ zero) ↦ succ zero ↦ zero` via
`demand`/`strictF`/`fireStrict` (`ι`), `β`, `projBeta` (skipping `Ω` on every
iteration), and closed `δ` (`const 1 ↦ succ zero`) to WHNF `succ zero`. -/
theorem positive_iota_recursor_reduces :
    let stepTerm : RecTerm := .lam (.lam (.fst (.mkPair (.var 0) omegaTerm)))
    let expr : RecTerm :=
      .app (.app (.app .natRec (.const 1)) stepTerm) (.succ (.succ .zero))
    ∃ w, runWhnf recService sampleEnv 0 60 (.clos expr [] 0) = some w ∧
      w.Valid recSyntax 0 ∧
      Places.denoteAt recBacking sampleEnv 0 w = .succ .zero ∧
      SourceReduces recService sampleEnv 0 expr (.succ .zero) := by
  dsimp only
  let stepTerm : RecTerm := .lam (.lam (.fst (.mkPair (.var 0) omegaTerm)))
  let expr : RecTerm :=
    .app (.app (.app .natRec (.const 1)) stepTerm) (.succ (.succ .zero))
  have hrun :
      runWhnf recService sampleEnv 0 60 (.clos expr [] 0) =
        some (.clos (.succ .zero) [] 0) := by
    simp [expr, stepTerm, runWhnf, runWhnfLoop, WhnfState.init, whnfStep, extractRet,
      recService, recBacking, recRole, recFireHead, recDemand,
      recFireStrict, recSplit, sampleEnv, openLayer, Place.enterBinders,
      freshRigids, applySpinePlace]
  have hp := clos_nil_valid 0 expr
  have hsound := whnfPlace_sound recService sampleEnv 0 60 hp hrun
  have hden_p := denoteAt_clos_nil_self sampleEnv 0 expr
  have hden_w := denoteAt_clos_nil_self sampleEnv 0 (.succ .zero)
  have hred := hsound.2.1
  rw [hden_p, hden_w] at hred
  exact ⟨.clos (.succ .zero) [] 0, hrun, hsound.1, hden_w, hred⟩

/-- **Negative Control (stuck neutrals AND diverging `Ω`):**
1. Stuck `fst (rigid 1)` (denoting `fst (var 0)` at depth `2`, where `var 0` has
   no local let-binding) unwinds cleanly to a WHNF neutral `Place` denoting
   `.fst (.var 0)`;
2. Stuck `natRec zero (λ k. λ ih. ih) (rigid 0)` (denoting `var 1` at depth `2`)
   unwinds cleanly to a WHNF neutral `Place` denoting
   `.app (.app (.app .natRec .zero) (λ. λ. #0)) (.var 1)`;
3. Divergent `Ω = (λ x. x x) (λ x. x x)` returns `none` for EVERY finite fuel
   `n : Nat`, witnessing exact adequacy without any normalization assumption. -/
theorem negative_stuck_neutral_and_divergent_omega :
    (∃ w, runWhnf recService sampleEnv 2 10 (.app .fst [.rigid 1]) = some w ∧
      w.Valid recSyntax 2 ∧
      Places.denoteAt recBacking sampleEnv 2 w = .fst (.var 0) ∧
      recSourceStep sampleEnv 2 (.fst (.var 0)) = none) ∧
    (∃ w, runWhnf recService sampleEnv 2 20
        (applySpinePlace .app (.app .natRec [])
          [.clos .zero [] 2, .clos (.lam (.lam (.var 0))) [] 2, .rigid 0]) = some w ∧
      w.Valid recSyntax 2 ∧
      Places.denoteAt recBacking sampleEnv 2 w =
        .app (.app (.app .natRec .zero) (.lam (.lam (.var 0)))) (.var 1) ∧
      recSourceStep sampleEnv 2
        (.app (.app (.app .natRec .zero) (.lam (.lam (.var 0)))) (.var 1)) = none) ∧
    (∀ n, runWhnf recService sampleEnv 0 n (.clos omegaTerm [] 0) = none) := by
  refine ⟨?_, ?_, ?_⟩
  · have hrun :
        runWhnf recService sampleEnv 2 10 (.app .fst [.rigid 1]) =
          some (.app .fst [.rigid 1]) := by
      simp [runWhnf, runWhnfLoop, WhnfState.init, whnfStep, extractRet,
        recService, recBacking, recRole, recIsCurried, recFireHead, recDemand,
        recFireStrict, recSplit, sampleEnv, openLayer, rebuildStrictPlace]
    have hp : (Place.app (Node := RecTerm) .fst [.rigid 1]).Valid recSyntax 2 := by
      refine ⟨?_, ?_⟩
      · rw [Place.wf_app]
        intro q hq; simp only [List.mem_singleton] at hq; subst hq; rw [Place.wf_rigid]; omega
      · rw [Place.wellShaped_app]
        exact ⟨rfl, fun q hq => by
          simp only [List.mem_singleton] at hq; subst hq; rw [Place.wellShaped_rigid]; trivial⟩
    have hsound := whnfPlace_sound recService sampleEnv 2 10 hp hrun
    have hden : Places.denoteAt recBacking sampleEnv 2 (.app .fst [.rigid 1]) = .fst (.var 0) := by
      rw [denoteAt_app]
      simp [denoteAt_rigid, recSyntax_mkNode, recSyntax_mkVar, recMkNode]
    exact ⟨.app .fst [.rigid 1], hrun, hsound.1, hden, by rw [← hden]; exact hsound.2.2⟩
  · let target : Place RecTerm RecHead := applySpinePlace .app (.app .natRec [])
      [.clos .zero [] 2, .clos (.lam (.lam (.var 0))) [] 2, .rigid 0]
    have hrun :
        runWhnf recService sampleEnv 2 20 target = some target := by
      simp [target, runWhnf, runWhnfLoop, WhnfState.init, whnfStep, extractRet,
        recService, recBacking, recRole, recIsCurried, recFireHead, recDemand,
        recFireStrict, recSplit, sampleEnv, openLayer, rebuildStrictPlace, applySpinePlace]
    have hp : target.Valid recSyntax 2 := by
      apply applySpinePlace_valid (S := recSyntax) (appHead := .app) rfl
      · exact ⟨(by rw [Place.wf_app]; intro _ h; cases h),
          (by rw [Place.wellShaped_app]; exact ⟨rfl, fun _ h => nomatch h⟩)⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact clos_nil_valid 2 .zero
        · rcases List.mem_cons.mp hq with rfl | hq
          · exact clos_nil_valid 2 (.lam (.lam (.var 0)))
          · simp only [List.mem_singleton] at hq; subst hq
            exact ⟨(by rw [Place.wf_rigid]; omega), (by rw [Place.wellShaped_rigid]; trivial)⟩
    have hsound := whnfPlace_sound recService sampleEnv 2 20 hp hrun
    have hden : Places.denoteAt recBacking sampleEnv 2 target =
        .app (.app (.app .natRec .zero) (.lam (.lam (.var 0)))) (.var 1) := by
      dsimp only [target]
      rw [denoteAt_applySpinePlace, denoteAt_app]
      simp [applySpineTerm, denoteAt_clos_nil_self, denoteAt_rigid,
        recSyntax_mkNode, recSyntax_mkVar, recMkNode]
    exact ⟨target, hrun, hsound.1, hden, by rw [← hden]; exact hsound.2.2⟩
  · have hloop :
        recSourceStep sampleEnv 0 (Places.denoteAt recBacking sampleEnv 0 (.clos omegaTerm [] 0)) =
          some (Places.denoteAt recBacking sampleEnv 0 (.clos omegaTerm [] 0)) := by
      rw [denoteAt_clos_nil_self]
      rfl
    exact whnfPlace_diverges_of_loop recService sampleEnv 0 (clos_nil_valid 0 omegaTerm) hloop

end Controls

end Mettapedia.Machines.Places.Whnf
