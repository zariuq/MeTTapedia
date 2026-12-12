module

public import Mettapedia.GSLT.Core.ProofRelevantGSLT
public import Mettapedia.Logic.TierZero.ScopedFlat
public import Mettapedia.Logic.TierZero.ScopedFrames
public import Mettapedia.Languages.HOLLight.ProofSystem

/-! # Transporting HOL Light proof receipts through Tier-0

HOL hypotheses and axiom dependencies belong to the HOL theorem value. The
external context of this guest is empty. A submitted receipt retains its rule
request, ordered parent occurrences, claimed theorem, and origin. The scoped
walk checks the request against the claim and discharges its actual parent
addresses. The flat machine specializes the same applications to finite rows.
-/


@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Logic.TierZero.Adequacy.HOLLightTransport

open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open Mettapedia.Logic Mettapedia.GSLT
open ProofExecution (Origin Receipt)
open TierZero.Scoped

variable (policy : AxiomPolicy) [DecidablePred policy]

abbrev theory : Scoped.Theory where
  Decl := Empty
  J := Theorem
  Rule := RuleRequest × Theorem
  lookupLocal _ _ := none
  instanceAt _ witness :=
    if witness.1.outputSameB policy witness.2 then
      some (witness.1.premises.map (fun th => ([],th)),witness.2)
    else none

def closed (th : Theorem) : Scoped.Sequent (theory policy) := ([],th)

def row (r : Receipt) : Node (Scoped.presentation (theory policy)) :=
  (.applyRule (r.witness,r.conclusion),[],r.parents.map Kid.node)

def graph (rs : List Receipt) : Graph (theory policy) := rs.map (row policy)

private theorem edges (cache : Array Theorem) (indices : List Nat) (ps : List Theorem) :
    discharge (P := presentation (theory policy))
        (lookup [] (cache.toList.map (closed policy))) (ps.map (closed policy)) (indices.map Kid.node) = true ↔
      DerivationGraph.lookupPremises cache indices = some ps := by
  induction indices generalizing ps with
  | nil => cases ps <;> simp [discharge,DerivationGraph.lookupPremises,presentation]
  | cons i is ih =>
    cases ps with
    | nil =>
      cases h : cache[i]? <;> cases t : DerivationGraph.lookupPremises cache is <;>
        simp [discharge,DerivationGraph.lookupPremises,h,t]
    | cons p ps =>
      simp only [List.map_cons,discharge,
        Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq,ih]
      cases h : cache[i]? <;> cases t : DerivationGraph.lookupPremises cache is <;>
        simp [lookup,closed,DerivationGraph.lookupPremises,Option.bind,h,t]

private theorem run_one {P : Presentation} [DecidableEq P.J] (done : List P.J)
    (r : P.R) (a : P.A) (kids : List Kid) (ps : List P.J) (c : P.J) (ok : Bool)
    (shape : P.inst r a = if ok then some (ps,c) else none) :
    run (P := P) [] done [(r,a,kids)] =
      (if ok && discharge (P := P) (lookup [] done) ps kids then some (done ++ [c]) else none) := by
  cases ok <;> simp_all [run]

/-- A receipt passes exactly when the independent named-edge walk appends the
claimed theorem. This compares failure and the entire resulting cache. -/
theorem one_receipt (cache : Array Theorem) (r : Receipt) :
    run (P := presentation (theory policy)) [] (cache.toList.map (closed policy)) [row policy r] =
      (r.replay (ruleWitness policy) cache).map (fun c => c.toList.map (closed policy)) := by
  let ps := r.witness.premises
  let ok := r.witness.outputSameB policy r.conclusion
  have shape : (presentation (theory policy)).inst (.applyRule (r.witness,r.conclusion)) [] =
      (if ok then some (ps.map (closed policy), closed policy r.conclusion) else none) := by
    cases h : r.witness.outputSameB policy r.conclusion <;>
      simp [theory,presentation,ok,ps,closed,under,h,List.map_map,Function.comp_def]
  have walk : run (P := presentation (theory policy)) [] (cache.toList.map (closed policy)) [row policy r] =
      (if ok && discharge (P := presentation (theory policy)) (lookup [] (cache.toList.map (closed policy)))
          (ps.map (closed policy)) (r.parents.map Kid.node)
        then some ((cache.toList.map (closed policy)) ++ [closed policy r.conclusion]) else none) := by
    exact run_one (P := presentation (theory policy)) _ _ _ _ _ _ ok shape
  rw [walk]
  cases found : DerivationGraph.lookupPremises cache r.parents with
  | none =>
    have no := Bool.eq_false_iff.mpr (fun h => by simpa [found] using (edges policy cache r.parents ps).mp h)
    simp [no,DerivationGraph.Node.replay,found,Option.bind]
  | some children =>
    have matchParents : discharge (P := presentation (theory policy)) (lookup [] (cache.toList.map (closed policy)))
        (ps.map (closed policy)) (r.parents.map Kid.node) = decide (children = ps) := by
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq,edges policy cache r.parents ps,found,Option.some.injEq]
    rw [matchParents]
    have license : (ruleWitness policy).isInstance r.witness children r.conclusion =
        (ok && decide (children = ps)) := by
      apply Bool.eq_iff_iff.mpr
      change r.witness.isInstance policy children r.conclusion = true ↔ _
      rw [RuleRequest.isInstance_eq_true_iff,Bool.and_eq_true,decide_eq_true_eq]
      simp only [ok,ps,RuleRequest.outputSameB_eq_true_iff]
      exact ⟨fun ⟨a,b⟩ => ⟨b,a.symm⟩,fun ⟨a,b⟩ => ⟨b.symm,a⟩⟩
    simp only [DerivationGraph.Node.replay,found,Option.bind_some,bind,license]
    cases ok && decide (children = ps) <;> simp

theorem replay_graph (cache : Array Theorem) (rs : List Receipt) :
    run (P := presentation (theory policy)) [] (cache.toList.map (closed policy)) (graph policy rs) =
      (DerivationGraph.replayFrom (ruleWitness policy) cache rs).map (fun c => c.toList.map (closed policy)) := by
  induction rs generalizing cache with
  | nil => rfl
  | cons r rs ih =>
    change run (P := presentation (theory policy)) [] _ ([row policy r] ++ graph policy rs) = _
    rw [run_append (P := presentation (theory policy)),one_receipt policy cache r]
    cases h : r.replay (ruleWitness policy) cache <;> simp [DerivationGraph.replayFrom,h,ih]

theorem check_graph (cert : ProofSystem.Certificate) (claim : Theorem) :
    checkGraph [] (graph policy cert.1) (.node cert.2) (closed policy claim) =
      (ProofSystem.checker policy).check claim cert := by
  apply Bool.eq_iff_iff.mpr
  rw [ProofSystem.checker_check_iff]
  unfold checkGraph check
  have replay := replay_graph policy #[] cert.1
  simp only [List.map_nil] at replay
  rw [replay]
  change _ ↔ ∃ c, DerivationGraph.replayFrom (ruleWitness policy) #[] cert.1 = some c ∧ _
  cases h : DerivationGraph.replayFrom (ruleWitness policy) #[] cert.1 <;> simp [lookup,closed]

/-- The subgoals of one LCF call can cite the current theorem cache. Each
citation opens an empty frame and immediately returns. -/
def citations : List Nat → List (Frames.Command (RuleRequest × Theorem))
  | [] => [.ret,.ret]
  | i :: is => .enter (.citation i) :: .ret :: citations is

private theorem cited_frames (cache : Array Theorem) (indices : List Nat) (ps : List Theorem) :
    Frames.exec (T := theory policy) (cache.toList.map (closed policy)) [ps.map (closed policy),[]]
        (citations indices) = some [] ↔ DerivationGraph.lookupPremises cache indices = some ps := by
  induction indices generalizing ps with
  | nil => cases ps <;> simp [citations,Frames.exec,Frames.step,DerivationGraph.lookupPremises]
  | cons i is ih =>
    cases ps with
    | nil =>
      cases h : cache[i]? <;> cases t : DerivationGraph.lookupPremises cache is <;>
        simp [Frames.exec,Frames.step,citations,DerivationGraph.lookupPremises,h,t,Option.bind]
    | cons p ps =>
      by_cases good : cache[i]? = some p
      · have rest := ih ps
        cases t : DerivationGraph.lookupPremises cache is <;>
          simpa [Frames.exec,Frames.step,citations,Frames.premises,good,closed,DerivationGraph.lookupPremises,
            Option.bind,t] using rest
      · have different : (cache.toList.map (closed policy))[i]? ≠ some (closed policy p) := by
          cases h : cache[i]? <;> simp_all [closed]
        cases h : cache[i]? <;> cases t : DerivationGraph.lookupPremises cache is <;>
          simp_all [citations,Frames.exec,Frames.step,Frames.premises,DerivationGraph.lookupPremises,Option.bind,closed]

def frameCall (r : Receipt) : List (Frames.Command (RuleRequest × Theorem)) :=
  .enter (.inference (.applyRule (r.witness,r.conclusion))) :: citations r.parents

private theorem frame_call_iff (cache : Array Theorem) (r : Receipt) :
    Frames.exec (T := theory policy) (cache.toList.map (closed policy)) [[closed policy r.conclusion]]
        (frameCall r) = some [] ↔
      r.replay (ruleWitness policy) cache = some (cache.push r.conclusion) := by
  have hp : Frames.premises (T := theory policy) (cache.toList.map (closed policy)) (closed policy r.conclusion)
        (.inference (.applyRule (r.witness,r.conclusion))) =
      (if r.witness.outputSameB policy r.conclusion then some (r.witness.premises.map (closed policy)) else none) := by
    cases yes : r.witness.outputSameB policy r.conclusion <;>
      simp [Frames.premises,theory,presentation,under,closed,yes,List.map_map,Function.comp_def]
  change ((Frames.premises (T := theory policy) _ (closed policy r.conclusion)
    (.inference (.applyRule (r.witness,r.conclusion)))).map (fun qs => [qs,[]])).bind
      (fun st => Frames.exec (T := theory policy) _ st (citations r.parents)) = some [] ↔ _
  rw [hp]
  cases yes : r.witness.outputSameB policy r.conclusion with
  | false =>
    cases found : DerivationGraph.lookupPremises cache r.parents <;>
      simp [DerivationGraph.Node.replay,ruleWitness,RuleRequest.isInstance,yes,found,Option.bind]
  | true =>
    simp only [ite_true,Option.map_some,Option.bind_some]
    rw [cited_frames policy cache r.parents r.witness.premises]
    cases found : DerivationGraph.lookupPremises cache r.parents with
    | none => simp [DerivationGraph.Node.replay,found,Option.bind]
    | some children =>
      rw [DerivationGraph.Node.replay_eq_some_iff (ruleWitness policy) cache (cache.push r.conclusion) r]
      simp only [found,Option.some.injEq,and_true]
      have legal := (RuleRequest.outputSameB_eq_true_iff policy r.witness r.conclusion).mp yes
      constructor
      · intro same
        exact ⟨children,rfl,(RuleRequest.isInstance_eq_true_iff ..).mpr ⟨same.symm,legal⟩⟩
      · rintro ⟨_,rfl,authorized⟩
        exact ((RuleRequest.isInstance_eq_true_iff ..).mp authorized).1.symm

inductive Backend where | dag | flat | frames deriving DecidableEq

/-- Replay one HOL inference via a scoped node, an installed flat row, or a completed frame call. -/
def execute (b : Backend) (cache : List Theorem) (r : Receipt) :
    Option (List (Scoped.Sequent (theory policy))) :=
  let T := theory policy
  let g := [row policy r]
  match b with
  | .dag => run (P := presentation T) [] (cache.map (closed policy)) g
  | .frames =>
    if Frames.exec (T := T) (cache.map (closed policy)) [[closed policy r.conclusion]] (frameCall r) = some []
    then some ((cache ++ [r.conclusion]).map (closed policy)) else none
  | .flat =>
    let rows := Flat.install T (Flat.keysOf T g)
    run (P := Flat.machine rows) [] (cache.map (closed policy)) (Flat.code rows (Flat.emit T 0 g))

theorem execute_receipt (b : Backend) (cache : Array Theorem) (r : Receipt) :
    execute policy b cache.toList r =
      (r.replay (ruleWitness policy) cache).map (fun c => c.toList.map (closed policy)) := by
  cases b with
  | dag => exact one_receipt policy cache r
  | flat =>
    apply Eq.trans _ (one_receipt policy cache r)
    apply Flat.linked_run
    exact .cons (i := 0) rfl .nil

  | frames =>
    change (if _ then _ else none) = _
    split
    · rename_i ok
      rw [(frame_call_iff policy cache r).mp ok]; simp
    · rename_i bad
      cases h : r.replay (ruleWitness policy) cache with
      | none => rfl
      | some next =>
        obtain rfl := DerivationGraph.Node.replay_eq_push _ h
        exact False.elim (bad ((frame_call_iff policy cache r).mpr h))

private theorem lookup_compact (facts : List Theorem) :
    DerivationGraph.lookupPremises facts.toArray (List.range facts.length) = some facts := by
  induction facts with
  | nil => rfl
  | cons x xs ih =>
    have moved := DerivationGraph.lookupPremises_relocate (source := xs.toArray)
      (target := (x :: xs).toArray) (address := Nat.succ) (by intro i; simp) (List.range xs.length)
    rw [List.length_cons, List.range_succ_eq_map, DerivationGraph.lookupPremises, moved, ih]
    simp

/-- Give the backend only the cited facts, retaining every occurrence in its
original order. The caller keeps the original receipt and global addresses.
The local frame library has the size of the rule's premise vector. -/
def executeAtParents (b : Backend) (cache : Array Theorem) (r : Receipt) : Option (Array Theorem) := do
  let facts ← DerivationGraph.lookupPremises cache r.parents
  let _ ← execute policy b facts { r with parents := List.range facts.length }
  return cache.push r.conclusion

theorem executeAtParents_eq (b : Backend) (cache : Array Theorem) (r : Receipt) :
    executeAtParents policy b cache r = r.replay (ruleWitness policy) cache := by
  unfold executeAtParents DerivationGraph.Node.replay
  cases found : DerivationGraph.lookupPremises cache r.parents with
  | none => rfl
  | some facts =>
    let localRow := {r with parents := List.range facts.length}
    have localCheck := execute_receipt policy b facts.toArray localRow
    simp only [Option.bind_some,bind,localRow] at *
    rw [localCheck]
    simp only [DerivationGraph.Node.replay,lookup_compact,bind,Option.bind_some]
    split <;> rfl

theorem check_flat (cert : ProofSystem.Certificate) (claim : Theorem) :
    let T := theory policy
    let g := graph policy cert.1
    let rows := Flat.install T (Flat.keysOf T g)
    check (P := Flat.machine rows) [] (Flat.code rows (Flat.emit T 0 g)) (.node cert.2) (closed policy claim) =
      (ProofSystem.checker policy).check claim cert :=
  (Flat.compiled_check (T := theory policy) (graph policy cert.1) [] (.node cert.2) (closed policy claim)).trans (check_graph policy cert claim)

/-! ## Exact operational translations

The observable event is one checked LCF inference. A kernel cache and its
chronological receipt journal are both retained. Affixing a different origin,
repeating a parent, or changing the requested root remains observable.
-/

structure State where
  cache : List Theorem
  journal : List Receipt

def states : ProofExecution.State ≃ State where
  toFun s := ⟨s.cache.toList,s.receipts.toList⟩
  invFun s := ⟨s.cache.toArray,s.journal.toArray⟩
  left_inv := by rintro ⟨cache,log⟩; simp
  right_inv := by rintro ⟨cache,log⟩; simp

def SourceEvent (s t : ProofExecution.State) (r : Receipt) : Prop :=
  r.replay (ruleWitness policy) s.cache = some t.cache ∧ t.receipts = s.receipts.push r

def TargetEvent (b : Backend) (s t : State) (r : Receipt) : Prop :=
  execute policy b s.cache r = some (t.cache.map (closed policy)) ∧ t.journal = s.journal ++ [r]

private theorem cache_injective : Function.Injective (fun c : Array Theorem => c.toList.map (closed policy)) := by
  intro a b eq
  have same := congrArg (List.map Prod.snd) eq
  simpa [closed,List.map_map,Function.comp_def] using same

theorem event_iff (b : Backend) (s t : ProofExecution.State) (r : Receipt) :
    SourceEvent policy s t r ↔ TargetEvent policy b (states s) (states t) r := by
  unfold SourceEvent TargetEvent
  change _ ↔ execute policy b s.cache.toList r = some (t.cache.toList.map _) ∧
    t.receipts.toList = s.receipts.toList ++ [r]
  rw [execute_receipt]
  cases h : r.replay (ruleWitness policy) s.cache with
  | none => simp
  | some c =>
    simp only [Option.map_some,Option.some.injEq,(cache_injective policy).eq_iff]
    rw [← Array.toList_push,Array.toList_inj]

open Mettapedia.GSLT.ProofRelevant
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)

def sourceSystem : ProofRelevantGSLT where
  theory := ProofExecution.gslt policy
  steps := {
    Evidence := fun s t => {r : Receipt // SourceEvent policy s t r}
    erases_iff := fun _ _ => nonempty_subtype }

def targetSystem (b : Backend) : ProofRelevantGSLT where
  theory := equalityGSLT State (fun s t => ∃ r, TargetEvent policy b s t r)
  steps := {
    Evidence := fun s t => {r : Receipt // TargetEvent policy b s t r}
    erases_iff := fun _ _ => nonempty_subtype }

def receiptEquiv (b : Backend) (s t : ProofExecution.State) :
    (sourceSystem policy).steps.Evidence s t ≃ (targetSystem policy b).steps.Evidence (states s) (states t) :=
  Equiv.subtypeEquivRight (event_iff policy b s t)

def exactArrow {X Y : ProofRelevantGSLT} (e : X.theory.Term ≃ Y.theory.Term)
    (congruent : ∀ {s t}, X.theory.Equiv s t → Y.theory.Equiv (e s) (e t))
    (events : ∀ s t, X.steps.Evidence s t ≃ Y.steps.Evidence (e s) (e t)) : ExactTranslation X Y where
  mapTerm := e
  mapEquiv := congruent
  mapEvidence := fun {s t} => (events s t)
  liftEvidence := by
    intro s u ev
    have mapped : Y.steps.Evidence (e s) (e (e.symm u)) := by rwa [e.apply_symm_apply]
    exact ⟨e.symm u,(events s _).symm mapped,⟨⟨e.apply_symm_apply u⟩⟩⟩
  evidenceEquiv := events
  evidenceEquiv_agrees := by intros; rfl

/-- HOL proof-building steps to the three Tier-0 presentations, preserving and reflecting
each occurrence, its inputs, its full theorem output, and its origin. -/
def forward (b : Backend) : ExactTranslation (sourceSystem policy) (targetSystem policy b) :=
  exactArrow states (fun h => congrArg states h) (receiptEquiv policy b)

def backward (b : Backend) : ExactTranslation (targetSystem policy b) (sourceSystem policy) :=
  exactArrow states.symm (fun h => congrArg states.symm h) (fun s t => by
    apply Equiv.subtypeEquivRight
    intro r
    have same := event_iff policy b (states.symm s) (states.symm t) r
    rw [states.apply_symm_apply s,states.apply_symm_apply t] at same
    exact same.symm)

theorem round_trip (b : Backend) (s : ProofExecution.State) :
    (backward policy b).mapTerm ((forward policy b).mapTerm s) = s := states.symm_apply_apply s

theorem target_round_trip (b : Backend) (s : State) :
    (forward policy b).mapTerm ((backward policy b).mapTerm s) = s := states.apply_symm_apply s

/-- Transport between two presentations at the boundary of a checked HOL inference. -/
def between (a b : Backend) : ExactTranslation (targetSystem policy a) (targetSystem policy b) :=
  (backward policy a).comp (forward policy b)

/-- The ordinary behavioral GSLT arrow follows from the local two-sided event translation. -/
def toLCF (b : Backend) : GSLT.Morphism (targetSystem policy b).theory (ProofExecution.gslt policy) :=
  (backward policy b).toTranslation.toCovered.toBehavioralMorphism

def fromLCF (b : Backend) : GSLT.Morphism (ProofExecution.gslt policy) (targetSystem policy b).theory :=
  (forward policy b).toTranslation.toCovered.toBehavioralMorphism

end Mettapedia.Logic.TierZero.Adequacy.HOLLightTransport
