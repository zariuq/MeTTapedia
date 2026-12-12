module

public import Mettapedia.GSLT.Compilation.DispatchStageInvariant

/-! # Exact single-step readback of generated dispatch controls

The original module supplies the service rewrites. The extended, reread
module uses its own ordinary evaluator strategy at every term, including
the constructor that keeps the saved store beside the service expression.
The static checks are independent of an invocation or its duration.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.DispatchStageMachine
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (Step)
open Control (Declaration TermView)
open Control.AuthoredEvaluation (Machine Spec Root SourceStep)
open DispatchSourceResolution (Result Source)
open EvaluationMachineLowering.RootExecution (Ground ground_root)
open LanguageClasses (stepModulo_iff_step)
variable {p : String} {s : Source} {arms : List String} {m : Machine} (q : Qualified p s arms m)

private theorem value_of_name (c : String) (xs : List Pattern) (h : c ∈ m.spec.values) :
    m.spec.declaration.isValue (.apply c xs) = true := by
  exact decide_eq_true h

include q

private theorem guard_value {t : Pattern} {v} (h : s.guardReply t = some v) :
    m.spec.declaration.isValue t = true := by
  obtain rfl := (read_guard s q.names t v).mp h
  cases v <;> apply value_of_name <;> apply q.replyValues <;> simp

private theorem trial_value {t : Pattern} {v} (h : s.trialReply t = some v) :
    m.spec.declaration.isValue t = true := by
  obtain rfl := (read_trial s t v).mp h
  obtain ⟨a,w⟩ := v
  cases a <;> apply value_of_name <;> apply q.replyValues <;> simp

private theorem guest_nonvalue {t u : Pattern} (pure_ : Ground (alphabet s.language) t) (e : Step s.env s.language t u) :
    m.spec.declaration.isValue t = false := by
  obtain ⟨head,xs,rfl,decl⟩ := ground_root pure_
  have root := (DispatchStrategyContexts.root_iff m.spec.declaration (Root s.env m.language m.spec) head xs
    (q.opaqueGuest _ decl).1 u).mp ((guest_context q pure_ u).mpr e)
  exact root.1

theorem wire_value (x : State) (member : x.parts.1 ∈ directory arms.length) :
    m.spec.declaration.isValue (wire p x) = x.parts.1.value := by
  have h := (q.governs x.parts.1 member).2.2
  change decide (x.parts.1.name p ∈ m.spec.values) = x.parts.1.value
  simpa only [List.contains_eq_mem] using h

theorem done_value (r : Result) : m.spec.declaration.isValue (wire p (.done_ r)) = true := by
  obtain ⟨o,w⟩ := r
  cases o <;> exact wire_value q _ (by simp [State.parts,directory])

private theorem root_control (x : State) (inv : Invariant (alphabet s.language) arms x) (t : Pattern) :
    Root s.env m.language m.spec (wire p x) t ↔ ∃ y, Control s arms x y ∧ t = wire p y := by
  have val := wire_value q x (head_active inv)
  have steps := (qualified_control q x.parts.1 (head_active inv) x.parts.2 t).trans (control_exact p s arms x t)
  change (m.spec.declaration.isValue (wire p x) = false ∧ _) ↔ _
  rw [stepModulo_iff_step m.admitted.equationFree]
  constructor
  · intro h; exact steps.mp h.2
  · rintro ⟨y,h,rfl⟩
    refine ⟨?_,steps.mpr ⟨y,h,rfl⟩⟩
    rw [val]
    have actual := control_move s q.names arms x y h
    cases x with
    | scan | guard_ | trial => rfl
    | done_ => exact actual.elim

private theorem silent_call {t u : Pattern} (pure_ : Ground (alphabet s.language) t) (e : Step s.env s.language t u) :
    s.guardReply t = none ∧ s.trialReply t = none := by
  have nv := guest_nonvalue q pure_ e
  constructor
  · cases h : s.guardReply t with
    | none => rfl
    | some a => simp [guard_value q h] at nv
  · cases h : s.trialReply t with
    | none => rfl
    | some a => simp [trial_value q h] at nv

private theorem passive_control (x : State) (inv : Invariant (alphabet s.language) arms x) (t : Pattern)
    (quiet : x.parts.1.strict = []) (finished : ∀ y, ¬Service s arms x y) :
    SourceStep s.env m.language m.spec (wire p x) t ↔ ∃ y, Move s arms x y ∧ t = wire p y := by
  have order := (q.governs _ (head_active inv)).2.1.trans quiet
  refine (DispatchStrategyContexts.root_iff m.spec.declaration (Root s.env m.language m.spec)
    (x.parts.1.name p) x.parts.2 order t).trans ((root_control q x inv t).trans ?_)
  apply exists_congr
  intro y
  exact and_congr_left' (((step_cases s q.names arms x y).trans (or_iff_left (finished y))).symm)

theorem step_exact (x : State) (inv : Invariant (alphabet s.language) arms x) (target : Pattern) :
    SourceStep s.env m.language m.spec (wire p x) target ↔
      ∃ y, Move s arms x y ∧ target = wire p y := by
  have governance := (q.governs x.parts.1 (head_active inv)).2.1
  have rootLaw := root_control q x inv target
  change m.spec.declaration.Lowered (Root s.env m.language m.spec) (wire p x) target ↔ _
  cases x with
  | scan i w => exact passive_control q _ inv target rfl (fun _ h => h)
  | done_ r =>
    obtain ⟨o,w⟩ := r
    cases o <;> exact passive_control q _ inv target rfl (fun _ h => h)
  | guard_ i w t =>
    obtain ⟨lt,_,operand⟩ := inv
    have existsArm := List.getElem?_eq_getElem lt
    have children := DispatchStrategyContexts.first_iff m.spec.declaration (Root s.env m.language m.spec)
      ((Head.guard_ i).name p) t w target governance
    refine children.trans ?_
    change (m.spec.declaration.isValue t = true ∧ Root _ _ _ (wire p (.guard_ i w t)) target ∨
      ∃ u, SourceStep s.env m.language m.spec t u ∧ target = wire p (.guard_ i w u)) ↔ _
    rw [rootLaw]
    simp only [guest_context q operand]
    constructor
    · rintro (⟨_,y,control,eq⟩ | ⟨u,move,eq⟩)
      · exact ⟨y,control_move s q.names arms _ _ control,eq⟩
      · exact ⟨_,(step_cases s q.names ..).mpr (.inr ⟨by simp [existsArm],(silent_call q operand move).1,u,move,rfl⟩),eq⟩
    · rintro ⟨y,move,eq⟩
      obtain ⟨a,atArm,next⟩ := move
      cases r : s.guardReply t with
      | none =>
        obtain ⟨u,inner,rfl⟩ := (by simpa [r] using next : ∃ u, Step s.env s.language t u ∧ y = .guard_ i w u)
        exact .inr ⟨u,inner,eq⟩
      | some v =>
        have no : ¬Service s arms (.guard_ i w t) y := by simp [Service,r]
        exact .inl ⟨guard_value q r,y,((step_cases s q.names arms (.guard_ i w t) y).mp ⟨a,atArm,next⟩).resolve_right no,eq⟩
  | trial i w t =>
    obtain ⟨lt,_,operand⟩ := inv
    have existsArm := List.getElem?_eq_getElem lt
    have children := DispatchStrategyContexts.first_iff m.spec.declaration (Root s.env m.language m.spec)
      ((Head.trial i).name p) t w target governance
    refine children.trans ?_
    change (m.spec.declaration.isValue t = true ∧ Root _ _ _ (wire p (.trial i w t)) target ∨
      ∃ u, SourceStep s.env m.language m.spec t u ∧ target = wire p (.trial i w u)) ↔ _
    rw [rootLaw]
    simp only [guest_context q operand]
    constructor
    · rintro (⟨_,y,control,eq⟩ | ⟨u,move,eq⟩)
      · exact ⟨y,control_move s q.names arms _ _ control,eq⟩
      · exact ⟨_,(step_cases s q.names ..).mpr (.inr ⟨by simp [existsArm],(silent_call q operand move).2,u,move,rfl⟩),eq⟩
    · rintro ⟨y,move,eq⟩
      obtain ⟨a,atArm,next⟩ := move
      cases r : s.trialReply t with
      | none =>
        obtain ⟨u,inner,rfl⟩ := (by simpa [r] using next : ∃ u, Step s.env s.language t u ∧ y = .trial i w u)
        exact .inr ⟨u,inner,eq⟩
      | some v =>
        have no : ¬Service s arms (.trial i w t) y := by simp [Service,r]
        exact .inl ⟨trial_value q r,y,((step_cases s q.names arms (.trial i w t) y).mp ⟨a,atArm,next⟩).resolve_right no,eq⟩

end Mettapedia.GSLT.Compilation.DispatchStageMachine
