module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.ScopedActionCompilation

/-!
# Adequacy for ordered, labelled runs of the polarized machine

The trace is extracted from the machine's receipt graphs. Entry,
allocation and commitment receipts are not operations of the source.
Left and right choices and explicit emissions remain observable.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.ScopedActionTrace

open Mettapedia.Machines.BranchLocalNeed NeedReference NeedAllocationBound
open PolarizedNeed PolarizedNeedMachine PolarizedNeedMachine.Settlement
open PolarizedNeedNaturalSemantics (enterWorld)

variable {H O E F U A : Type} {n m v k : ℕ}

abbrev Payload (H O E F U : Type) (m : ℕ) :=
  ReceiptPayload (Closure H O E m) Rule (Answer H O E m) F (Fault U) E

def event : Payload H O E F U m → Option (Bool ⊕ E)
  | .chooseRule _ .left => some (.inl false)
  | .chooseRule _ .right => some (.inl true)
  | .effect e => some (.inr e)
  | _ => none

def history (w : NeedWorld H O E F U m) : Log E :=
  w.receipts.nodes.reverse.filterMap fun node => event node.payload

theorem history_recorded (w : NeedWorld H O E F U m) (p : Payload H O E F U m) :
    history (recorded w p) = history w ++ (event p).toList := by
  simp only [history, recorded, World.record, ReceiptGraph.append, List.reverse_cons,
    List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  cases event p <;> rfl

theorem history_allocate {w w' : NeedWorld H O E F U m} {t : Closure H O E m} {c : CellId}
    (h : w.allocate? t = some (w',c)) : history w' = history w := by
  have same := (World.allocate?_metadata h).2.2
  simp only [history, same, ReceiptGraph.append, List.reverse_cons,
    List.filterMap_append, List.filterMap_cons, event, List.filterMap_nil, List.append_nil]

theorem history_enter (w : NeedWorld H O E F U m) (c : CellId) (t : Closure H O E m)
    (j : ℕ) (r : Rule) :
    history (enterWorld w c t j r) = history w ++
      (match r with | .entry => [] | .left => [.inl false] | .right => [.inl true]) := by
  cases r <;>
    simp [enterWorld, history, World.record, World.fork, World.setKnownCache,
      ReceiptGraph.append, List.reverse_cons, event]

/-- The client is arbitrary. It may inspect all earlier events,
but the proof must work for every extension of the private heap. -/
def Follows (api : API H O F U m) (t : Closure H O E m) (p : Plan H E m) : Prop :=
  ∀ {A : Type} (see : NeedMachine H O E F U m → A)
    (w : NeedWorld H O E F U m), SlotBound w →
    ∀ (kont : Kont H O E m) (stack : Stk H O E m)
      (next : Reading H E m → List A) (price : Reading H E m → ℕ),
      (∀ r ∈ p.readings, ∀ after, Private w after →
        history after = history w ++ r.history →
        Finishes api see after (.returned (finish (result r.answer) kont) stack) (next r) (price r)) →
      Finishes api see w (.run (.evaluate t kont) stack)
        (p.readings.flatMap next) (p.cost + (p.readings.map price).sum)

/-- A suspended choice splits immediately on demand. A computation
run directly reaches that same choice through a fresh allocation.
Keep both interfaces, since they give different administrative traces. -/
def OnForce (api : API H O F U m) (t : Closure H O E m) (p : Plan H E m) : Prop :=
  ∀ {A : Type} (see : NeedMachine H O E F U m → A)
    {w v : NeedWorld H O E F U m}, Private w v →
    ∀ {c : CellId}, w.nextCell ≤ c.slot → v.heap.lookup c = some ⟨t,.suspended⟩ →
    ∀ (stack : Stk H O E m)
      (next : Reading H E m → List A) (price : Reading H E m → ℕ),
      (∀ r ∈ p.readings, ∀ after, Private w after →
        history after = history v ++ r.history →
        Finishes api see after (.returned (result r.answer) stack) (next r) (price r)) →
      Finishes api see v (.force c stack)
        (p.readings.flatMap next) (p.cost + (p.readings.map price).sum)

structure Realizes (api : API H O F U m) (t : Closure H O E m) (p : Plan H E m) : Prop where
  evaluates : Follows api t p
  forced : OnForce api t p

variable {api : API H O F U m} {t : Closure H O E m} {p q : Plan H E m}

def branchLog : Rule → Log E
  | .entry => []
  | .left => [.inl false]
  | .right => [.inl true]

theorem Follows.arm (run : Follows api t p)
    (see : NeedMachine H O E F U m → A)
    {w v : NeedWorld H O E F U m} (pri : Private w v)
    {c : CellId} {origin : Closure H O E m}
    (fresh : w.nextCell ≤ c.slot) (hit : v.heap.lookup c = some ⟨origin,.suspended⟩)
    (index : ℕ) (rule : Rule) (stack : Stk H O E m)
    (next : Reading H E m → List A) (price : Reading H E m → ℕ)
    (rest : ∀ r ∈ p.readings, ∀ after, Private w after →
      history after = history v ++ (branchLog rule ++ r.history) →
      Finishes api see after (.returned (result r.answer) stack) (next r) (price r)) :
    Finishes api see (enterWorld v c origin index rule)
      (.run (.evaluate t .done) (.commit c v.nextEvaluator :: stack))
      (p.readings.flatMap next) (p.cost + (p.readings.map price).sum) := by
  have enter := pri.enter fresh hit index rule
  apply run see _ enter.bounded .done _ next price
  intro r hr after h recordedEvents
  have owns := h.preserves enter.bounded (enter_hit v c origin index rule)
  apply commit (value := .returned (.native r.answer)) owns
  apply rest r hr _ (((enter.trans h).change fresh owns _).log _)
  rw [history_recorded]
  change history after ++ [] = _
  rw [List.append_nil, recordedEvents, history_enter, List.append_assoc]
  cases rule <;> rfl

theorem Follows.single (run : Follows api t p)
    (one : alternatives (StableFault := F) (NativeFault := U) t =
      [(.entry,.evaluate t .done)]) : Realizes api t p := by
  refine ⟨run,?_⟩
  intro A see w v pri c h hit stack next price rest
  apply entry hit one
  exact run.arm see pri h hit 0 .entry stack next price rest

theorem returns (x : Tm H n) (σ : Sub H n m)
    (env : Fin v → RuntimeValue H O E m) (cells : Fin k → CellId) :
    Realizes api ⟨n,v,k,.returnValue (.native x),σ,env,cells⟩ (.ret (subst σ x)) := by
  apply Follows.single _ rfl
  intro A see w ok kont stack next price rest
  simp only [Plan.ret, List.flatMap_singleton, List.map_singleton, List.sum_singleton, zero_add]
  apply quiet _ _ (rest ⟨subst σ x,[]⟩ (List.mem_singleton_self _) _ (Private.refl ok)
    (List.append_nil _).symm)
  · intro work; exact ⟨work.bump 0 0 0 0,rfl⟩
  · intro work; rfl

theorem primitive_call (o : O) (x : Tm H n) (σ : Sub H n m)
    (env : Fin v → RuntimeValue H O E m) (cells : Fin k → CellId)
    {out : Tm H m} (ok : api o (subst σ x) = .value out) :
    Realizes api ⟨n,v,k,.call o x,σ,env,cells⟩ (.ret out) := by
  apply Follows.single _ rfl
  intro A see w bounded kont stack next price rest
  simp only [Plan.ret, List.flatMap_singleton, List.map_singleton, List.sum_singleton, zero_add]
  apply quiet _ _ (rest ⟨out,[]⟩ (List.mem_singleton_self _) _ (Private.refl bounded)
    (List.append_nil _).symm)
  · intro work
    exact ⟨work.bump 0 0 0 0, by
      simp only [NeedLocalSteps.advance, NeedLocalSteps.step, NeedReference.step,
        extension, reference, localStep, action, ok, finished, liftOutcome, result]⟩
  · intro work; rfl

theorem emit (e : E) {t : Computation H O E n v k}
    {σ : Sub H n m} {env : Fin v → RuntimeValue H O E m} {cells : Fin k → CellId}
    (tail : Realizes api ⟨n,v,k,t,σ,env,cells⟩ p) :
    Realizes api ⟨n,v,k,.emit e t,σ,env,cells⟩ (.emit e p) := by
  apply Follows.single _ rfl
  intro A see w ok kont stack next price rest
  have move := (Private.refl ok).log (.effect e)
  simp only [Plan.emit, List.flatMap_map, List.map_map, Nat.add_assoc]
  apply one (n := 1) _ _ (tail.evaluates see _ move.bounded kont stack
    (fun r => next (Plan.prefixWith (.inr e) r)) _ _)
  · intro work; exact ⟨work.bump 0 0 1 0,rfl⟩
  · intro work; rfl
  · intro r hr after h eq
    apply rest (Plan.prefixWith (.inr e) r) (List.mem_map_of_mem hr) after (move.trans h)
    rw [eq, history_recorded, List.append_assoc]
    rfl

theorem choose {l r : Computation H O E n v k}
    {σ : Sub H n m} {env : Fin v → RuntimeValue H O E m} {cells : Fin k → CellId}
    (left : Realizes api ⟨n,v,k,l,σ,env,cells⟩ p)
    (right : Realizes api ⟨n,v,k,r,σ,env,cells⟩ q) :
    Realizes api ⟨n,v,k,.choose l r,σ,env,cells⟩ (.choice p q) := by
  let src : Closure H O E m := ⟨n,v,k,.choose l r,σ,env,cells⟩
  have splits : OnForce api src (.choice p q) := by
    intro A see w v pri c h hit stack next price rest
    let ltag := Plan.prefixWith (H := H) (E := E) (m := m) (.inl false)
    let rtag := Plan.prefixWith (H := H) (E := E) (m := m) (.inl true)
    simp only [Plan.choice, List.flatMap_append, List.flatMap_map,
      List.map_append, List.sum_append, List.map_map]
    rw [add_add_add_comm]
    exact fork hit rfl
      (Follows.arm left.evaluates see pri h hit 0 .left stack (fun r => next (ltag r)) (price ∘ ltag)
        (fun a ha u hu => rest (ltag a) (List.mem_append_left _ (List.mem_map_of_mem ha)) u hu))
      (Follows.arm right.evaluates see pri h hit 1 .right stack (fun r => next (rtag r)) (price ∘ rtag)
        (fun a ha u hu => rest (rtag a) (List.mem_append_right _ (List.mem_map_of_mem ha)) u hu))
  refine ⟨?_,splits⟩
  intro A see w ok kont stack next price rest
  apply allocate_exact (origin := src) (token := .finish kont) ok rfl rfl
  intro u c pri fresh hit alloc
  apply demand
  apply splits see pri fresh hit _ next price
  intro x mem after h eq
  rw [history_allocate alloc] at eq
  exact delivered (rest x mem after h eq)

def sequence (keep : Bool) (x : Computation H O E n v k)
    (y : Computation H O E (n+1) v k) : Computation H O E n v k :=
  if keep then .sequenceSigma x y else .bindNative x y

def resumeAt (keep : Bool) (t : NativeBody H O E m) (kont : Kont H O E m) : Resume H O E m :=
  if keep then .bindSigma t kont else .bindNative t kont

def continueAt (keep : Bool) (x : Tm H m) (kont : Kont H O E m) : Kont H O E m :=
  if keep then .pair x kont else kont

theorem resume_at (keep : Bool) (t : NativeBody H O E m) (kont : Kont H O E m)
    (x : Tm H m) :
    afterDemand (StableFault := F) (NativeFault := U) (resumeAt keep t kont) (result x) =
      .evaluate (t.open x) (continueAt keep x kont) := by cases keep <;> rfl

theorem seq_cost (keep : Bool) (p : Plan H E m) (body : Tm H m → Plan H E m)
    (price : Reading H E m → ℕ) :
    (Plan.seq keep p body).cost + ((Plan.seq keep p body).readings.map price).sum =
      p.cost + (p.readings.map fun x => (body x.answer).cost +
        ((body x.answer).readings.map (price ∘ Plan.combine keep x)).sum).sum := by
  simp only [Plan.seq, Nat.add_assoc]
  congr 1
  induction p.readings with
  | nil => simp
  | cons h t ih =>
    simp only [List.map_cons, List.flatMap_cons, List.sum_cons, List.map_append,
      List.sum_append, List.map_map]
    omega

theorem bind (keep : Bool) {l : Computation H O E n v k}
    {r : Computation H O E (n+1) v k} {σ : Sub H n m}
    {env : Fin v → RuntimeValue H O E m} {cells : Fin k → CellId}
    (first : Realizes api ⟨n,v,k,l,σ,env,cells⟩ p)
    (body : Tm H m → Plan H E m)
    (later : ∀ x, Realizes api ⟨n+1,v,k,r,consSub x σ,env,cells⟩ (body x)) :
    Realizes api ⟨n,v,k,sequence keep l r,σ,env,cells⟩ (.seq keep p body) := by
  apply Follows.single _ (by cases keep <;> rfl)
  intro A see w ok kont stack next price rest
  let token := resumeAt keep ⟨n,v,k,r,σ,env,cells⟩ kont
  apply allocate_exact (origin := ⟨n,v,k,l,σ,env,cells⟩) (token := token)
    ok (by cases keep <;> rfl) (by cases keep <;> rfl)
  intro u c pri fresh hit alloc
  rw [show afterAllocation (StableFault := F) (NativeFault := U) token c =
    .demand c token by unfold token; cases keep <;> rfl]
  apply demand
  rw [seq_cost]
  simp only [Plan.seq, List.flatMap_assoc, List.flatMap_map]
  apply first.forced see pri fresh hit _
    (fun x => (body x.answer).readings.flatMap fun y => next (Plan.combine keep x y)) _
  intro x hx after frame beforeLog
  rw [history_allocate alloc] at beforeLog
  apply resume
  unfold token
  rw [resume_at]
  apply (later x.answer).evaluates see _ frame.bounded (continueAt keep x.answer kont) stack
    (fun y => next (Plan.combine keep x y)) (price ∘ Plan.combine keep x)
  intro y hy last h afterLog
  have full : history last = history w ++ (Plan.combine keep x y).history := by
    rw [afterLog, beforeLog, List.append_assoc]; rfl
  have close := rest (Plan.combine keep x y)
    (List.mem_flatMap.mpr ⟨x,hx,List.mem_map_of_mem hy⟩) last (frame.trans h) full
  cases keep <;> exact close

abbrev implementation (answer : O → Tm H m → Tm H m) : API H O F U m :=
  fun o x => .value (answer o x)

theorem realize_compile (tag : O → Option E) (answer : O → Tm H m → Tm H m)
    (code : ScopedComputation.Code H O n) (σ : Sub H n m)
    (env : Fin v → RuntimeValue H O E m) (cells : Fin k → CellId) :
    Realizes (implementation (F := F) (U := U) answer)
      ⟨n,v,k,compile tag code,σ,env,cells⟩ (plan tag answer σ code) := by
  induction code with
  | returnValue x => exact returns x σ env cells
  | call o x =>
    simp only [compile, plan]
    cases tag o with
    | none => exact primitive_call o x σ env cells rfl
    | some e => exact emit e (primitive_call o x σ env cells rfl)
  | choose p q ip iq => exact choose (ip σ) (iq σ)
  | sequence p q ip iq =>
    exact bind false (ip σ) (fun x => plan tag answer (consSub x σ) q)
      (fun x => iq (consSub x σ))
  | sequenceSigma p q ip iq =>
    exact bind true (ip σ) (fun x => plan tag answer (consSub x σ) q)
      (fun x => iq (consSub x σ))

theorem Realizes.produces (law : Realizes api t p) :
    Produces api t (p.readings.map Reading.answer) p.cost := by
  intro A see w ok kont stack next price rest
  rw [List.flatMap_map, List.map_map]
  apply law.evaluates see w ok kont stack (fun r => next r.answer) (price ∘ Reading.answer)
  exact fun _ mem after h _ => rest _ (List.mem_map_of_mem mem) after h

def inspect (state : NeedMachine H O E F U m) : Option (Reading H E m) :=
  match haltedOutcome state with
  | some (.value (.returned (.native x))) => some ⟨x,history state.world⟩
  | _ => none

def start (t : Closure H O E m) : NeedMachine H O E F U m :=
  ⟨⟨0, [], .empty, .empty, 0, 0⟩,.run (.evaluate t .done) [],{}⟩

theorem Realizes.settles (law : Realizes api t p) :
    (observe api E).Settles inspect [start t] (p.readings.map some) p.cost := by
  let w : NeedWorld H O E F U m := ⟨0, [], .empty, .empty, 0, 0⟩
  let next (r : Reading H E m) := [some r]
  have run := law.evaluates inspect w (SlotBound.of_empty w rfl) .done []
    next (fun _ => 0)
  have last : ∀ r ∈ p.readings, ∀ after, Private w after →
      history after = history w ++ r.history →
      Finishes api inspect after (.returned (result r.answer) []) (next r) 0 := by
    intro r _ u _ same
    have hist : history u = r.history := same
    apply quiet (w' := u) (k' := .halted (result r.answer))
    · intro before; exact ⟨before.bump 0 0 0 0, rfl⟩
    · intro; rfl
    · intro work
      have done := Mettapedia.GSLT.Distinction.FrontierOccurrences.Ledger.Stage.Settles.done
        (p := observe api E) (see := inspect) (s := ⟨u,.halted (result r.answer),work⟩) rfl
      simpa only [inspect, haltedOutcome, result, hist, next] using done
  have map : p.readings.flatMap next = p.readings.map some := by
    induction p.readings with
    | nil => rfl
    | cons h t ih => rw [List.flatMap_cons, ih]; rfl
  simpa [map,start,w] using run last {}

def run (api : API H O F U m) (t : Closure H O E m) (fuel : ℕ) :=
  NeedLocalSteps.runFrontier (extension api) fuel [start t]

theorem Realizes.exact (law : Realizes api t p) :
    ∃ cut, ∀ n ≥ cut,
      (run api t n).all isHalted = true ∧
      (run api t n).map inspect = p.readings.map some ∧
      (EffectOccurrences.visible (fun _ => true) (run api t n)).card = p.cost := by
  obtain ⟨cut, ok⟩ := law.settles.large_enough (EffectOccurrences.initial_valid _
    (s := start t) (by simp [start,ReceiptGraph.SerialBound,ReceiptGraph.empty]))
  refine ⟨cut, fun n hn => ?_⟩
  have h := ok n hn
  have born : ((EffectOccurrences.book (fun _ : E => true)).archive
      [start (F := F) (U := U) t]).toFinset.card = 0 := by
    simp [start, Mettapedia.GSLT.Distinction.FrontierOccurrences.Ledger.archive,
      EffectOccurrences.book, EffectOccurrences.ids, ReceiptGraph.empty]
  unfold run
  rw [← NeedLocalSteps.ordered_run]
  exact ⟨h.1,h.2.1,h.2.2.trans ((congrArg (· + p.cost) born).trans (zero_add _))⟩

open Mettapedia.GSLT.Dynamics.ContextualEffectHandlers

def decode {S I : Type} (act : Action E S I) (s : S) (b : BranchTrace) (state : NeedMachine H O E F U m) :=
  (inspect state).map (restore act s b)

/-- An observation-preserving implementation of source code need
not be the literal translation. In particular it may compute a policy. -/
theorem realizes_worlds {S I : Type} {act : Action E S I} {tag : O → Option E}
    {answer : O → Tm H m → Tm H m}
    {primitive : O → Tm H m → S → BranchTrace → List (WorldResult S (Tm H m) I)}
    (ok : Factors act tag answer primitive)
    (code : ScopedComputation.Code H O n) (σ : Sub H n m)
    (independent : Realizes api t (plan tag answer σ code)) :
    ∃ cut, ∀ fuel ≥ cut,
      let out := run api t fuel
      out.all isHalted = true ∧
        (∀ s b, out.map (decode act s b) = (code.worlds primitive σ s b).map some) ∧
        (EffectOccurrences.visible (fun _ => true) out).card = (plan tag answer σ code).cost := by
  obtain ⟨cut, done⟩ := independent.exact
  refine ⟨cut, fun fuel enough => ?_⟩
  obtain ⟨finished, read, count⟩ := done fuel enough
  refine ⟨finished, fun s b => ?_, count⟩
  rw [← restore_exact act tag answer primitive ok, List.map_map]
  unfold decode
  simpa only [List.map_map, Function.comp_def, Option.map_some] using
    congrArg (List.map (Option.map (restore act s b))) read

/-- No unsuccessful or unobserved machine branch is dropped. All
ordered source worlds are restored, including path, intents and
final state. The same execution also gives the cost of the plan. -/
theorem operational {S I : Type} (act : Action E S I) (tag : O → Option E)
    (answer : O → Tm H m → Tm H m)
    (primitive : O → Tm H m → S → BranchTrace → List (WorldResult S (Tm H m) I))
    (ok : Factors act tag answer primitive)
    (code : ScopedComputation.Code H O n) (σ : Sub H n m)
    (env : Fin v → RuntimeValue H O E m) (cells : Fin k → CellId) :
    ∃ cut, ∀ fuel ≥ cut,
      let out := run (implementation (F := F) (U := U) answer)
        ⟨n,v,k,compile tag code,σ,env,cells⟩ fuel
      out.all isHalted = true ∧
        (∀ s b, out.map (decode act s b) = (code.worlds primitive σ s b).map some) ∧
        (EffectOccurrences.visible (fun _ => true) out).card = (plan tag answer σ code).cost :=
  realizes_worlds ok code σ (realize_compile tag answer code σ env cells)

section Interface

variable {S I : Type} (act : Action E S I) (tag : O → Option E)
    (answer : O → Tm H m → Tm H m)
    (primitive : O → Tm H m → S → BranchTrace → List (WorldResult S (Tm H m) I))

/-- The replay comparison for every program, with no free value
or cell handles. The native context remains open. -/
def Implements : Prop :=
  ∀ n (code : ScopedComputation.Code H O n) (σ : Sub H n m),
    ∃ cut, ∀ fuel ≥ cut,
      let out := run (implementation (F := Empty) (U := Empty) answer)
        ⟨n,0,0,compile tag code,σ,Fin.elim0,Fin.elim0⟩ fuel
      out.all isHalted = true ∧
        ∀ s b, out.map (decode act s b) = (code.worlds primitive σ s b).map some

theorem implements_iff :
    Implements act tag answer primitive ↔ Factors act tag answer primitive := by
  constructor
  · intro test
    apply (restore_iff ..).mp
    intro n p σ s b
    obtain ⟨cut,h⟩ := test n p σ
    obtain ⟨later,l⟩ := (realize_compile (F := Empty) (U := Empty) tag answer p σ
      Fin.elim0 Fin.elim0).exact
    obtain ⟨_,read,_⟩ := l (max cut later) (le_max_right ..)
    have a := (h _ (le_max_left cut later)).2 s b
    unfold decode at a
    have result := congrArg (List.map (Option.map (restore act s b))) read
    apply (List.map_injective_iff (f := some)).mpr (fun _ _ => Option.some.inj)
    rw [← a]
    simp only [List.map_map, Function.comp_def, Option.map_some] at result ⊢
    exact result.symm
  · intro law n p σ
    obtain ⟨cut, h⟩ := operational (F := Empty) (U := Empty) act tag answer primitive
      law p σ Fin.elim0 Fin.elim0
    exact ⟨cut, fun n hn => ⟨(h n hn).1,(h n hn).2.1⟩⟩

end Interface

section Restriction

variable {S T I : Type}

def pushState (f : S → T) (r : WorldResult S (Tm H m) I) :
    WorldResult T (Tm H m) I := ⟨r.branch,r.answer,f r.state,r.intents⟩

/-- An embedded family of states suffices. Outside the image of f
the implementation may admit arbitrary additional behaviour. -/
theorem push_worlds (f : S → T)
    (small : O → Tm H m → S → BranchTrace → List (WorldResult S (Tm H m) I))
    (large : O → Tm H m → T → BranchTrace → List (WorldResult T (Tm H m) I))
    (square : ∀ o t s b, (small o t s b).map (pushState f) = large o t (f s) b)
    (code : ScopedComputation.Code H O n) (σ : Sub H n m) (s : S) (b : BranchTrace) :
    (code.worlds small σ s b).map (pushState f) = code.worlds large σ (f s) b := by
  induction code generalizing s b with
  | returnValue => rfl
  | call o x => exact square o _ _ _
  | choose p q ip iq =>
    simp only [ScopedComputation.Code.worlds, List.map_append, ip, iq]
  | sequence p q ip iq | sequenceSigma p q ip iq =>
    simp only [ScopedComputation.Code.worlds, ← ip, List.map_flatMap, List.flatMap_map,
      List.map_map, Function.comp_def, pushState, ← iq]

end Restriction

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.ScopedActionTrace
