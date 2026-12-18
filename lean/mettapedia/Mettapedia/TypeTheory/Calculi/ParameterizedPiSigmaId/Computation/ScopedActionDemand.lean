module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.ScopedActionExecution
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.PolarizedNeedDemandPair

/-!
# Sharing and resampling with the full source observation

Reconstruct one chronological word per result. For a shared cell,
the first invocation supplies both data components but only one word.
When a thunk is passed by name the second word continues the first.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.ScopedActionTrace

open Mettapedia.Machines.BranchLocalNeed NeedReference NeedAllocationBound
open PolarizedNeed PolarizedNeed.Strategies PolarizedNeedMachine PolarizedNeedMachine.Settlement
open PolarizedNeedNaturalSemantics (enterWorld)

variable {H O E F U A : Type} {n m v k : ℕ}
    {api : API H O F U m} {t : Closure H O E m} {p : Plan H E m}

def Plan.twice (p : Plan H E m) : Plan H E m :=
  .seq true p (fun _ => p)

def Plan.share (p : Plan H E m) : Plan H E m :=
  ⟨p.readings.map (fun x => ⟨.pair x.answer x.answer,x.history⟩),p.cost⟩

theorem single_step {q : Closure H O E m}
    (step : ∀ kont, localStep (StableFault := F) (NativeFault := U) (.evaluate q kont) =
      some (.evaluate t kont)) (run : Realizes api t p) : Follows api q p := by
  intro B see w ok kont stack next price rest
  exact local_step (step _) (run.evaluates see w ok kont stack next price rest)

theorem Realizes.both (run : Realizes api t p) (e : Closure H O E m) :
    Realizes api (Settlement.both e (suspend t)) p.twice := by
  apply bind true _ (fun _ => p)
  · intro x
    exact Follows.single (single_step (fun _ => rfl) run) rfl
  · exact Follows.single (single_step (fun _ => rfl) run) rfl

theorem Realizes.by_name (run : Realizes api t p) :
    Realizes api (play t byName) p.twice := by
  apply Follows.single _ rfl
  intro B see w ok kont stack next price rest
  iterate 7 apply local_step rfl
  exact (run.both t).evaluates see w ok kont stack next price rest

theorem Realizes.operand (run : Realizes api t p) :
    Realizes api (Settlement.operand t) p :=
  Follows.single (single_step (fun _ => rfl) run) rfl

theorem ready (e : Closure H O E m) (x : Tm H m) :
    Realizes api (Settlement.ready e x) (.ret x) := by
  apply Follows.single _ rfl
  intro B see w ok kont stack next price rest
  simp only [Plan.ret, List.flatMap_singleton, List.map_singleton, List.sum_singleton, zero_add]
  apply quiet _ _ (rest ⟨x,[]⟩ (List.mem_singleton_self _) _ (Private.refl ok)
    (List.append_nil _).symm)
  · intro work; exact ⟨work.bump 0 0 0 0,rfl⟩
  · intro work; rfl

def repeatOne (r : Reading H E m) : Reading H E m := ⟨.pair r.answer r.answer,r.history⟩

theorem Realizes.by_value (run : Realizes api t p) :
    Realizes api (play t byValue) p.share := by
  apply Follows.single _ rfl
  intro B see w ok kont stack next price rest
  iterate 4 apply local_step rfl
  apply allocate_exact (origin := Settlement.operand t)
    (token := .bindValue (eagerBody t) kont) ok rfl rfl
  intro v c h fresh hit alloc
  apply demand
  rw [Plan.share, List.flatMap_map, List.map_map]
  apply run.operand.forced see h fresh hit _
    (next ∘ repeatOne) (price ∘ repeatOne)
  intro x mem u frame pre
  rw [history_allocate alloc] at pre
  apply resume
  iterate 3 apply local_step rfl
  have pair := ((ready (api := api) t x.answer).both t).evaluates see u frame.bounded kont stack
    (fun z => next ⟨z.answer,x.history⟩) (fun z => price ⟨z.answer,x.history⟩)
  simp only [Plan.twice, Plan.seq, Plan.ret, List.flatMap_singleton, List.map_singleton,
    List.sum_singleton, Nat.zero_add] at pair
  apply pair
  intro y my a last events
  obtain rfl := List.mem_singleton.mp my
  change history a = history u ++ [] at events
  rw [List.append_nil,pre] at events
  exact rest _ (List.mem_map_of_mem mem) a (frame.trans last) events

private theorem commit_record {c : CellId} {owner : EvaluatorId} {t : Closure H O E m}
    {x : Tm H m} {stack : Stk H O E m} {w u : NeedWorld H O E F U m}
    {see : NeedMachine H O E F U m → A} {xs : List A} {i : ℕ}
    (prev : Private w u) (fresh : w.nextCell ≤ c.slot)
    (hit : u.heap.lookup c = some ⟨t,.evaluating owner⟩)
    (next : ∀ a, Private w a → a.heap.lookup c = some ⟨t,.value (.returned (.native x))⟩ →
      (∀ d, d ≠ c → a.heap.lookup d = u.heap.lookup d) →
      history a = history u → Finishes api see a (.returned (result x) stack) xs i) :
    Finishes api see u (.returned (result x) (.commit c owner :: stack)) xs i := by
  apply commit hit
  apply next _ ((prev.change fresh hit _).log _)
  · exact Heap.setKnownCache_lookup_same ..
  · exact fun _ h => Heap.setKnownCache_preserves_other _ _ _ h
  · rw [history_recorded]
    exact List.append_nil _

theorem Realizes.by_need {t : Closure H O E m} (producer : Realizes api t p) :
    Realizes api (play t byNeed) p.share := by
  apply Follows.single _ rfl
  intro A see w ok kont stack next price rest
  iterate 4 apply local_step rfl
  apply allocate_exact (origin := Settlement.operand t) (token := .bindNeed (lazyBody t) kont) ok rfl rfl
  intro w₁ c h₁ freshC hc allocC
  iterate 3 apply local_step rfl
  apply allocate_exact (origin := firstDemand t c) (token := .bindSigma (secondDemand t c) kont)
    h₁.bounded rfl rfl
  intro w₂ d h₂ freshD hd allocD
  have sep : c ≠ d := by
    intro eq
    exact Nat.not_lt_of_ge freshD (eq ▸ h₁.bounded _ _ hc)
  let a := enterWorld w₂ d (firstDemand t c) 0 .entry
  have priA : Private w a := h₁.trans (h₂.enter freshD hd 0 .entry)
  have hc' : a.heap.lookup c = _ :=
    (untouched (w := w₂) sep (firstDemand t c)).trans (h₂.preserves h₁.bounded hc)
  apply demand
  apply entry hd rfl
  apply local_step rfl
  apply force_ref
  apply entry hc' rfl
  let b := enterWorld a c (Settlement.operand t) 0 .entry
  have priB : Private w b := priA.enter freshC hc' 0 .entry
  have hd' : b.heap.lookup d = _ :=
    (untouched (w := a) sep.symm (Settlement.operand t)).trans (enter_hit w₂ d _ 0 .entry)
  simp only [Plan.share, List.flatMap_map, List.map_map]
  apply producer.operand.evaluates see _ priB.bounded .done _
    (next ∘ repeatOne) (price ∘ repeatOne)
  intro x mem u frame word
  have locked := frame.preserves priB.bounded (enter_hit a c (Settlement.operand t) 0 .entry)
  have parked := frame.preserves priB.bounded hd'
  apply commit_record (x := x.answer) (priB.trans frame) freshC locked
  intro u₁ h₃ cachedC keptD eq₁
  apply delivered
  apply commit_record (x := x.answer) h₃ (le_trans h₁.next freshD) ((keptD d sep.symm).trans parked)
  intro u₂ h₄ _ keptC eq₂
  apply resume
  apply local_step rfl
  apply force_ref
  apply cached ((keptC c sep).trans cachedC)
  apply delivered
  apply rest (repeatOne x) (List.mem_map_of_mem mem) _
    (h₄.log (.observe c (result x.answer)))
  rw [history_recorded, eq₂, eq₁, word]
  simp [a,b, history_enter, history_allocate allocC, history_allocate allocD,
    event,repeatOne]

variable (tag : O → Option E) (answer : O → Tm H m → Tm H m)

open ScopedComputation

theorem plan_substitute (c : Code H O n) (σ : Sub H n k) (τ : Sub H k m) :
    plan tag answer τ (c.substitute σ) = plan tag answer (subComp τ σ) c := by
  induction c generalizing k with
  | sequence l r il ir | sequenceSigma l r il ir =>
      simp only [Code.substitute, plan, il]
      congr 1
      funext x
      rw [ir,Code.consSub_liftSub_comp]
  | choose p q ip iq => simp only [Code.substitute,plan,ip,iq]
  | call | returnValue => simp only [Code.substitute,plan,subst_subComp]

def reuse (c : Code H O n) : Code H O n := .sequenceSigma c (.returnValue (.var 0))

def repeatCall (c : Code H O n) : Code H O n := .sequenceSigma c (c.rename wk)

theorem plan_repeat (c : Code H O n) (σ : Sub H n m) :
    plan tag answer σ (repeatCall c) = (plan tag answer σ c).twice := by
  rw [repeatCall, plan, Plan.twice]
  congr 1
  funext x
  have reindex := plan_substitute tag answer (c.rename wk) (consSub x σ) ids
  rw [Code.substitute_consSub_rename_wk, subComp_ids_left, plan_substitute,
    subComp_ids_left] at reindex
  exact reindex.symm

theorem plan_reuse (c : Code H O n) (σ : Sub H n m) :
    plan tag answer σ (reuse c) = (plan tag answer σ c).share := by
  rw [reuse,plan]
  have eq (rs : List (Reading H E m)) :
      (rs.flatMap fun x => [Plan.combine true x ⟨x.answer,[]⟩]) = rs.map repeatOne := by
    induction rs with
    | nil => rfl
    | cons h t ih =>
      rw [List.flatMap_cons, ih]
      simp [Plan.combine, Plan.pairIf, repeatOne]
  simp [Plan.seq, plan, Plan.ret, Plan.share, subst, consSub, eq, repeatOne]

theorem policies (p : Code H O n) (σ : Sub H n m)
    (env : Fin v → RuntimeValue H O E m) (cells : Fin k → CellId) :
    let t : Closure H O E m := ⟨n,v,k,compile tag p,σ,env,cells⟩
    let api := implementation (F := F) (U := U) answer
    Realizes api (play t byNeed) (plan tag answer σ (reuse p)) ∧
    Realizes api (play t byValue) (plan tag answer σ (reuse p)) ∧
    Realizes api (play t byName) (plan tag answer σ (repeatCall p)) := by
  dsimp only
  rw [plan_reuse,plan_repeat]
  have ok := realize_compile (F := F) (U := U) tag answer p σ env cells
  exact ⟨ok.by_need,ok.by_value,ok.by_name⟩

variable {R : Rules H} {sig : OperationSignature H O} {Γ : Ctx H n}
    {B : Tm H n} {u : H} {code : Code H O n}

theorem source_pair_typing {z : H}
    (b : FormationSensitive.Typing R Γ B (.head u)) (hu : R.isUniverse u)
    (join : R.join u u z) (hz : R.isUniverse z) (ok : Typing R sig Γ code B) :
    Typing R sig Γ (reuse code) (.sigma B (rename wk B)) ∧
    Typing R sig Γ (repeatCall code) (.sigma B (rename wk B)) := by
  have formed : FormationSensitive.Typing R Γ (.sigma B (rename wk B)) (.head z) :=
    .sigmaForm b hu b.weaken hu join
  exact ⟨.sequenceSigma formed hz ok (.returnValue (.var 0)),
    .sequenceSigma formed hz ok (ok.rename (fun _ => rfl))⟩

theorem client_typing {z : H}
    (b : FormationSensitive.Typing R Γ B (.head u)) (hu : R.isUniverse u)
    (join : R.join u u z) (hz : R.isUniverse z)
    (Δ : Fin v → VTy H n) (Ξ : Fin k → CTy H n) :
    ComputationTyping (Effect := E) R sig Γ Δ Ξ demandPair
      (client (.returns (.native B)) (.returns (.native (.sigma B (rename wk B))))) := by
  have pair : NativeFormation R Γ (.sigma B (rename wk B)) :=
    ⟨z,hz,.sigmaForm b hu b.weaken hu join⟩
  exact .valueLambda (.thunk (.returns (.native ⟨_,hu,b⟩))) (.returns (.native pair))
    (.sequenceSigma pair (.forceThunk (.variable 0)) (.forceThunk (.variable 0)))

theorem demand_typed {z : H}
    (b : FormationSensitive.Typing R Γ B (.head u)) (hu : R.isUniverse u)
    (join : R.join u u z) (hz : R.isUniverse z) (ok : Typing R sig Γ code B)
    {Δ : Fin v → VTy H n} {Ξ : Fin k → CTy H n}
    {s : Computation H O E n v k}
    (selector : ComputationTyping R sig Γ Δ Ξ s
      (policy (.returns (.native B)) (.returns (.native (.sigma B (rename wk B)))))) :
    ComputationTyping R sig Γ Δ Ξ (usePolicy s (compile tag code) demandPair)
      (.returns (.native (.sigma B (rename wk B)))) :=
  usePolicy_typed selector (typed tag ok Δ Ξ) (client_typing b hu join hz Δ Ξ)

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.ScopedActionTrace
