module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.ScopedActionFocus
public import Mettapedia.Languages.MeTTa.PrimeComparisons.MotiveReviewObservers

/-!
# Choosing a continuation after the first review

One prefix runs with no second policy supplied. It reaches a typed
binder in both alternatives, with the old result in the environment.
Only that open continuation is replaced; the machine world, path,
receipt history, work, environment and outer continuation survive.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.LateMotiveStrategy

open _root_.CategoryTheory
open Mettapedia.TypeTheory.Calculi
open ParameterizedPiSigmaId CumulativePiSigmaId
open Mettapedia.Machines.BranchLocalNeed
open Mettapedia.Languages.MeTTa.PrimeCandidates
open SharedJudgmentFragment DeclarationBased
open Presentation ScopedComputation
open PolarizedNeedMachine
open ScopedActionTrace (Focus history)
open PolarizedNeedInferenceService
open ReviewImplementation (World authority)
open ScopedMotiveReview
open DependentMotiveDemand (Input original expanded first second kind)

variable {n m : ℕ}

def operand (x y a b : Tower.Tm n) : Code Tower.Head Operation n :=
  .choose (arm x a) (arm y b)

def launch (x y a b : Tower.Tm n) : Program n :=
  code (ScopedActionTrace.reuse (operand x y a b))

abbrev Held (n m : ℕ) := Focus Tower.Head Operation Operation Empty Empty (n + 1) 0 0 m

def picked (z : Held n m) : Option Bool :=
  match history z.world with
  | [.inl i, .inr .qualify] => some i
  | _ => none

def keep : Program (n + 1) := .returnValue (.native (.var 0))

def suffix (x y a b : Tower.Tm n) (p : Policy) (i : Bool) : Program (n + 1) :=
  match p with
  | .cache => keep
  | .revisit => code (if i then arm (rename wk y) (rename wk b) else arm (rename wk x) (rename wk a))
  | .renew => code (operand (rename wk x) (rename wk y) (rename wk a) (rename wk b))

def switch (x y a b : Tower.Tm n) (p : Policy) (z : Held n m) (old : Program (n+1)) :=
  match picked z with
  | some i => suffix x y a b p i
  | none => old

variable (x y a b : Tower.Tm n) (σ : Sub Tower.Head n m) (f g : Read m)

def stopped := advance f 19 [startAt (launch x y a b) σ]

def find (i : Bool) :=
  (stopped x y a b σ f)[if i then 1 else 0]?.getD (startAt (launch x y a b) σ)

def saved (i : Bool) : Held n m :=
  let s : State m := find x y a b σ f i
  let r : Tower.Tm m := if i then ScopedMotiveReview.receive y b σ f else ScopedMotiveReview.receive x a σ f
  Focus.mk s.world s.work r (consSub r σ) Fin.elim0 Fin.elim0

set_option maxHeartbeats 600000 in
theorem reached :
    stopped x y a b σ f =
      [(saved x y a b σ f false).plug keep,(saved x y a b σ f true).plug keep] := by
  run_tac ProviderDeclaration.byConversion

theorem events (i : Bool) :
    history (saved x y a b σ f i).world = mark i := by
  cases i <;> run_tac ProviderDeclaration.byConversion

theorem records (i : Bool) : picked (saved x y a b σ f i) = some i := by
  rw [picked,events]
  rfl

variable (p : Policy)

def update := Focus.edit (switch x y a b (m := m) p)

theorem at_cut (i : Bool) :
    let z := saved x y a b σ f i
    update x y a b p (z.plug keep) = some (z.plug (suffix x y a b p i)) := by
  dsimp only [update]
  rw [Focus.edit_plug,switch,records]

def install (ss : List (State m)) := ss.mapM (update x y a b p)

def chosen := [(saved x y a b σ f false).plug (suffix x y a b p false),
  (saved x y a b σ f true).plug (suffix x y a b p true)]

theorem installed :
    install x y a b p (stopped x y a b σ f) = some (chosen x y a b σ f p) := by
  rw [install,reached]
  simp only [List.mapM_cons,at_cut,List.mapM_nil]
  rfl

def again (x a : Tower.Tm n) (σ : Sub Tower.Head n m) (g : Read m) (first : Tower.Tm m) :=
  ScopedMotiveReview.receive (rename wk x) (rename wk a) (consSub first σ) g

theorem again_eq (previous : Tower.Tm m) :
    again x a σ g previous = ScopedMotiveReview.receive x a σ g := by
  rw [again,receive_eq,subst_consSub_rename_wk,subst_consSub_rename_wk,receive_eq]

open ScopedMotiveReview (outcome)

def model (l r : Tower.Tm m) (ll rl : Tower.Tm m → Tower.Tm m) :
    Policy → List (ScopedActionTrace.Reading Tower.Head Operation m)
  | .cache => [outcome l l (mark false),outcome r r (mark true)]
  | .revisit => [outcome l (ll l) (mark false ++ [.inr .qualify]),
      outcome r (rl r) (mark true ++ [.inr .qualify])]
  | .renew => [outcome l (ll l) (mark false ++ mark false),
      outcome l (rl l) (mark false ++ mark true),
      outcome r (ll r) (mark true ++ mark false),
      outcome r (rl r) (mark true ++ mark true)]

def continueWith := advance g 26 (chosen x y a b σ f p)

set_option maxHeartbeats 800000 in
theorem evaluated :
    (continueWith x y a b σ f g p).map view =
    (model (ScopedMotiveReview.receive x a σ f) (ScopedMotiveReview.receive y b σ f)
      (again x a σ g) (again y b σ g) p).map (fun r => (true,some r)) := by
  cases p <;> run_tac ProviderDeclaration.byConversion

theorem agrees :
    (continueWith x y a b σ f g p).map view =
    (ScopedMotiveReview.finish x y a b p σ f g).map view := by
  rw [evaluated,resumes]
  cases p <;> simp only [model,again_eq,predict]

def resume (x y a b : Tower.Tm n) (p : Policy) (g : Read m) (ss : List (State m)) :=
  (install x y a b p ss).map (advance g 26)

theorem real_run :
    resume x y a b p g (stopped x y a b σ f) = some (continueWith x y a b σ f g p) := by
  rw [resume,installed]
  rfl

theorem same_worlds :
    (stopped x y a b σ f).map NeedReference.Machine.world =
      (chosen x y a b σ f p).map NeedReference.Machine.world := by
  rw [reached]
  rfl

theorem same_work :
    (stopped x y a b σ f).map NeedReference.Machine.work =
      (chosen x y a b σ f p).map NeedReference.Machine.work := by
  rw [reached]
  rfl

set_option maxHeartbeats 800000 in
theorem charges :
    ((ScopedMotiveReview.trace f 19 [startAt (launch x y a b) σ]).length,
      (ScopedMotiveReview.trace g 26 (chosen x y a b σ f p)).length) =
      (2, paid p - 2) := by
  cases p <;> run_tac ProviderDeclaration.byConversion

open ScopedActionTrace (implementation start)

theorem distinct :
    (ScopedMotiveReview.trace f 19 [startAt (launch x y a b) σ] ++
      ScopedMotiveReview.trace g 26 (chosen x y a b σ f p)).Nodup ∧
    (EffectOccurrences.visible watch (continueWith x y a b σ f g p)).card = paid p := by
  have law := EffectOccurrences.reconfigured watch
    (extension (implementation (F := Empty) (U := Empty) f))
    (extension (implementation g)) 19 26
    (EffectOccurrences.initial_valid watch (s := startAt (launch x y a b) σ)
      (by simp [startAt,start,NeedReference.ReceiptGraph.SerialBound,NeedReference.ReceiptGraph.empty]))
    (same_worlds x y a b σ f p)
  refine ⟨law.1,law.2.trans ?_⟩
  have h := Prod.mk.inj (charges x y a b σ f g p)
  change 0 + (ScopedMotiveReview.trace f 19 [startAt (launch x y a b) σ]).length +
    (ScopedMotiveReview.trace g 26 (chosen x y a b σ f p)).length = paid p
  rw [h.1,h.2]
  cases p <;> rfl

section Typing

open NativeIndexedFamilies.Intrinsic (motiveLevel)
open ProviderReview (D)

variable {Γ : Tower.Ctx n} {B : Tower.Tm n} {x y a b}

theorem launched (t : Has Γ B (.head (.sort motiveLevel)))
    (u : Has Γ x B) (v : Has Γ y B) (s : Has Γ a D) (r : Has Γ b D) :
    Checked Γ (launch x y a b) (paired B) :=
  ScopedActionTrace.typed some
    (ScopedActionTrace.source_pair_typing (packet_formed t) (.sort _) (.sorts ..) (.sort _)
      (.choose (arm_typed t u s) (arm_typed t v r))).1 _ _

theorem suffix_typed (t : Has Γ B (.head (.sort motiveLevel)))
    (u : Has Γ x B) (v : Has Γ y B) (s : Has Γ a D) (r : Has Γ b D) (i : Bool) :
    Checked (Γ.snoc (packet B)) (suffix x y a b p i) (rename wk (packet B)) := by
  have shift : rename wk (packet B) = packet (rename wk B) := by
    rw [← subst_projection,packet_substitute,subst_projection]
  cases p with
  | cache => exact .returnValue (.native (.var 0))
  | revisit =>
    rw [shift]
    cases i
    · exact ScopedActionTrace.typed some (arm_typed t.weaken u.weaken s.weaken) _ _
    · exact ScopedActionTrace.typed some (arm_typed t.weaken v.weaken r.weaken) _ _
  | renew =>
    rw [shift]
    exact ScopedActionTrace.typed some (.choose (arm_typed t.weaken u.weaken s.weaken)
      (arm_typed t.weaken v.weaken r.weaken)) _ _

end Typing

section Client

variable {Γ Δ : DependentMotiveDemand.Context} (i : Input Γ) (c d : Reply)
    (ρ : Δ ⟶ i.basedContext) (old now : World)

def beginReview := launch (original i) (expanded i) (ticket c) (ticket d)

theorem begin_typed : Checked i.basedContext.raw (beginReview i c d) (paired (kind i)) :=
  launched (DependentMotiveDemand.formed i) i.nativeJ.typed
    (DependentMotiveDemand.expanded_typed i) (ticket_typed _ _) (ticket_typed _ _)

def checkpoint := advance (reviewer old) 19 [startAt (beginReview i c d) ρ.substitution]

def move (ss : List (State m)) :=
  resume (original i) (expanded i) (ticket c) (ticket d) p (reviewer now) ss

def position := saved (original i) (expanded i) (ticket c) (ticket d) ρ.substitution (reviewer old)

theorem found :
    (checkpoint i c d ρ old).map (Focus.split (i.basedContext.arity + 1) 0 0) =
      [some (position i c d ρ old false,keep),some (position i c d ρ old true,keep)] := by
  change (stopped (original i) (expanded i) (ticket c) (ticket d)
    ρ.substitution (reviewer old)).map _ = _
  rw [reached]
  simp only [List.map_cons,Focus.split_plug,List.map_nil]
  rfl

theorem captured (side : Bool) :
    FormationSensitive.CtxMor common.rules
      (i.basedContext.raw.snoc (packet (kind i))) Δ.raw (position i c d ρ old side).native := by
  apply extendEnvironment ρ.typed
  rw [packet_substitute]
  have ok : Has Δ.raw (subst ρ.substitution (kind i)) (.head (.sort NativeIndexedFamilies.Intrinsic.motiveLevel)) :=
    (DependentMotiveDemand.formed i).substitute ρ.typed
  have decision_ok (b : Bool) : Has Δ.raw (decision b) ProviderReview.D :=
    HOLNativeRelatorCompatibility.wire_typing (NativeWireData.encode_typing _ _)
  cases side <;> simp only [Bool.false_eq_true, ite_false,ite_true,reviewed]
  · exact bundle_typed ok (DependentMotiveDemand.left i ρ).typed (decision_ok _)
  · exact bundle_typed ok (DependentMotiveDemand.right i ρ).typed (decision_ok _)

theorem installed_typed (side : Bool) :
    Checked (i.basedContext.raw.snoc (packet (kind i)))
      (switch (original i) (expanded i) (ticket c) (ticket d) p (position i c d ρ old side) keep)
      (rename wk (packet (kind i))) := by
  rw [switch,position,records]
  exact suffix_typed p (DependentMotiveDemand.formed i) i.nativeJ.typed
    (DependentMotiveDemand.expanded_typed i) (ticket_typed _ _) (ticket_typed _ _) side

theorem late :
    ∃ ys, move p i c d now (checkpoint i c d ρ old) = some ys ∧
      ys.map view = (runBoth i c d p ρ old now).map view ∧
      (EffectOccurrences.visible watch ys).card = paid p := by
  refine ⟨_,real_run (original i) (expanded i) (ticket c) (ticket d)
      ρ.substitution (reviewer old) (reviewer now) p,?_,?_⟩
  · exact agrees _ _ _ _ _ _ _ p
  · exact (distinct _ _ _ _ _ _ _ p).2

def readAfter {A : Type} (read : Tower.Tm Δ.arity → A) :=
  (move p i c d now (checkpoint i c d ρ old)).map (MotiveReviewObservers.signals read)

theorem read_after {A : Type} (read : Tower.Tm Δ.arity → A) :
    readAfter p i c d ρ old now read =
      some (MotiveReviewObservers.observed i c d ρ old now read p) := by
  obtain ⟨states,ok,equal,_⟩ := late p i c d ρ old now
  rw [readAfter,ok]
  simp only [Option.map_some,MotiveReviewObservers.observed,MotiveReviewObservers.signals,equal]

end Client

end Mettapedia.Languages.MeTTa.PrimeComparisons.LateMotiveStrategy
