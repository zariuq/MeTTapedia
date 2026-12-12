module

public import Mettapedia.Logic.TierZero.Adequacy.HOLLightOccurrenceWord
public import Mettapedia.Logic.TierZero.ScopedFlat
public import Mettapedia.Logic.TierZero.ScopedFrames

/-! # Replaying ordered occurrence constraints of a registered foreign rule

The foreign kernel computes the meaning of its primitive inferences. These machines
check a proposed call against its installed interface, resolving the ordered
argument citations and checking the output occurrence. The driver invokes the
foreign kernel on the original payload only after the control program succeeds.
World changes and multi-output allocation belong to the registered receiver. -/


@[expose] public section

namespace Mettapedia.Logic.TierZero.Scoped.HOLLightOccurrenceReplay
open TierZero

variable [DecidableEq UInt64]

/-- An operation at a fixed stream position has a single installed instance.
Two outputs of a registered type definition have different occurrence keys. -/
structure Interface where
  operation : UInt8
  premises : List UInt64
  conclusion : UInt64

abbrev theory (entry : Interface) : Theory where
  Decl := Empty
  J := UInt64
  Rule := UInt8
  lookupLocal _ _ := none
  instanceAt _ op := if op = entry.operation then
    some (entry.premises.map (fun p => ([],p)),entry.conclusion) else none

def judgement (e : Interface) (f : UInt64) : Sequent (theory e) := ([],f)

def row (e : Interface) (op : UInt8) (indices : List Nat) : Node (presentation (theory e)) :=
  (.applyRule op, [], indices.map Kid.hyp)

def dag (e : Interface) (op : UInt8) (cache : List UInt64) (indices : List Nat) (out : UInt64) : Bool :=
  check (P := presentation (theory e)) (cache.map (judgement e)) [row e op indices] (.node 0) (judgement e out)

def flat (e : Interface) (op : UInt8) (cache : List UInt64) (indices : List Nat) (out : UInt64) : Bool :=
  let T := theory e
  let keys : List (Flat.Key T) := [(.applyRule op,[])]
  let installed := Flat.install T keys
  check (P := Flat.machine installed) (cache.map (judgement e))
    (Flat.code installed [(0,indices.map Kid.hyp)]) (.node 0) (judgement e out)

theorem flat_eq_dag (e : Interface) (op : UInt8) (cache : List UInt64) (indices : List Nat) (out : UInt64) :
    flat e op cache indices out = dag e op cache indices out := by
  unfold flat dag
  apply Flat.linked_check
  exact .cons (i := 0) rfl .nil

def cite (e : Interface) : List Nat → List (Frames.Command (theory e).Rule)
  | [] => [.ret,.ret]
  | i :: is => .enter (.citation i) :: .ret :: cite e is

def frames (e : Interface) (op : UInt8) (cache : List UInt64) (indices : List Nat) (out : UInt64) : Bool :=
  decide (Frames.exec (T := theory e) (cache.map (judgement e)) [[judgement e out]]
    (.enter (.inference (.applyRule op)) :: cite e indices) = some [])

private def cited (cache : List UInt64) : List UInt64 → List Nat → Bool
  | [], [] => true
  | p :: ps, i :: is => decide (cache[i]? = some p) && cited cache ps is
  | _, _ => false

private theorem cited_frames (e : Interface) (cache : List UInt64) (ps : List UInt64) (is : List Nat) :
    Frames.exec (T := theory e) (cache.map (judgement e)) [ps.map (judgement e),[]] (cite e is) =
      (if cited cache ps is then some [] else none) := by
  induction is generalizing ps with
  | nil => cases ps <;> rfl
  | cons i is ih =>
    cases ps with
    | nil => rfl
    | cons p ps =>
      by_cases good : cache[i]? = some p
      · have mapped : (cache.map (judgement e))[i]? = some (judgement e p) := by simp [good]
        simpa [cite,Frames.exec,Frames.step,Frames.premises,cited,good,mapped,Option.bind] using ih ps
      · cases q : cache[i]? <;> simp_all [cite,Frames.exec,Frames.step,Frames.premises,cited,judgement,Option.bind]

private theorem cited_dag (e : Interface) (cache : List UInt64) (ps : List UInt64) (is : List Nat) :
    discharge (P := presentation (theory e)) (lookup (cache.map (judgement e)) [])
      (ps.map (judgement e)) (is.map Kid.hyp) = cited cache ps is := by
  induction is generalizing ps with
  | nil => cases ps <;> rfl
  | cons i is ih =>
    cases ps with
    | nil => rfl
    | cons p ps =>
      simp [discharge,lookup,presentation,cited,ih,judgement,List.getElem?_map]

omit [DecidableEq UInt64] in
private theorem run_one {P : Presentation} [DecidableEq P.J] (lib : List P.J)
    (r : P.R) (a : P.A) (kids : List Kid) (ps : List P.J) (c : P.J) (ok : Bool)
    (shape : P.inst r a = if ok then some (ps,c) else none) :
    run (P := P) lib [] [(r,a,kids)] =
      (if ok && discharge (P := P) (lookup lib []) ps kids then some [c] else none) := by
  cases ok <;> simp_all [run]

private theorem cited_iff (cache : List UInt64) (ps : List UInt64) (is : List Nat) :
    cited cache ps is = true ↔ is.mapM (fun i => cache[i]?) = some ps := by
  induction is generalizing ps with
  | nil => cases ps <;> simp [cited]
  | cons i is ih =>
    cases h : cache[i]? <;> cases t : is.mapM (fun i => cache[i]?) <;> cases ps <;>
      simp [cited,List.mapM_cons,h,t,ih]

theorem dag_iff (e : Interface) (op : UInt8) (cache : List UInt64) (is : List Nat) (out : UInt64) :
    dag e op cache is out = true ↔ op = e.operation ∧ is.mapM (fun i => cache[i]?) = some e.premises ∧
      e.conclusion = out := by
  let T := theory e
  let lib := cache.map (judgement e)
  let ps := e.premises.map (judgement e)
  let result := judgement e e.conclusion
  let args := is.map Kid.hyp
  have shape : (presentation T).inst (.applyRule op) [] =
      (if op = e.operation then some (ps,result) else none) := by
    by_cases h : op = e.operation <;> simp [T,ps,result,judgement,presentation,h,List.map_map,Function.comp_def,under]
  have single := run_one (P := presentation T) lib (.applyRule op) [] args ps result
      (decide (op = e.operation)) (by simpa using shape)
  have pay := cited_dag e cache e.premises is
  rw [pay] at single
  unfold dag check
  rw [← cited_iff,show [row e op is] = [(.applyRule op,[],args)] from rfl, single]
  by_cases h : op = e.operation <;> cases hc : cited cache e.premises is <;>
    simp [h,lookup,result,judgement]

theorem frames_eq_dag (e : Interface) (op : UInt8) (cache : List UInt64) (is : List Nat) (out : UInt64) :
    frames e op cache is out = dag e op cache is out := by
  let T := theory e
  let lib := cache.map (judgement e)
  let ps := e.premises.map (judgement e)
  let outGoal := judgement e out
  let result := judgement e e.conclusion
  have shape : (presentation T).inst (.applyRule op) [] =
      (if op = e.operation then some (ps,result) else none) := by
    by_cases h : op = e.operation <;> simp [T,ps,result,judgement,presentation,h,List.map_map,Function.comp_def,under]
  have frameEq : Frames.exec (T := T) lib [ps, []] (cite e is) =
      (if cited cache e.premises is then some [] else none) := cited_frames e cache e.premises is
  have premiseEq : Frames.premises (T := T) lib outGoal (.inference (.applyRule op)) =
      (if op = e.operation ∧ e.conclusion = out then some ps else none) := by
    unfold Frames.premises
    change ((presentation T).inst (.applyRule op) []).bind _ = _
    rw [shape]
    by_cases h : op = e.operation <;> by_cases q : e.conclusion = out <;>
      simp [h,q,result,outGoal,judgement]
  have frameRun : Frames.exec (T := T) lib [[outGoal]]
      (.enter (.inference (.applyRule op)) :: cite e is) =
      (if op = e.operation ∧ e.conclusion = out ∧ cited cache e.premises is then some [] else none) := by
    change ((Frames.premises (T := T) lib outGoal (.inference (.applyRule op))).map
      (fun p => [p,[]])).bind (fun s => Frames.exec lib s (cite e is)) = _
    rw [premiseEq]
    by_cases h : op = e.operation <;> by_cases q : e.conclusion = out <;>
      cases paid : cited cache e.premises is <;> simp [h,q,paid,frameEq]
  apply Bool.eq_iff_iff.mpr
  rw [dag_iff]
  unfold frames
  rw [decide_eq_true_eq,frameRun,← cited_iff]
  by_cases h : op = e.operation <;> by_cases q : e.conclusion = out <;>
    cases hc : cited cache e.premises is <;> simp [h,q]

omit [DecidableEq UInt64] in
private theorem read_range (ps : List UInt64) :
    (List.range ps.length).mapM (fun i => ps[i]?) = some ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [List.range_succ_eq_map,List.mapM_cons,List.mapM_map,Function.comp_def,ih]

/-- Every input occurrence is read at its compact position; two identical cited
origins still require two ordered reads. -/
theorem dag_compact_iff (e : Interface) (op : UInt8) (available : List UInt64) (out : UInt64) :
    dag e op available (List.range available.length) out = true ↔
      op = e.operation ∧ available = e.premises ∧ e.conclusion = out := by
  rw [dag_iff,read_range,Option.some.injEq]

inductive Mode where | dag | flat | frames

def dispatch (mode : Mode) (e : Interface) (op : UInt8) (lib : List UInt64) (goal : UInt64) : Bool :=
  let slots := List.range lib.length
  match mode with
  | .dag => dag e op lib slots goal
  | .flat => flat e op lib slots goal
  | .frames => frames e op lib slots goal

theorem dispatch_iff (mode : Mode) (e : Interface) (op : UInt8) (lib : List UInt64) (goal : UInt64) :
    dispatch mode e op lib goal = true ↔ op = e.operation ∧ lib = e.premises ∧ e.conclusion = goal := by
  cases mode <;> simp only [dispatch,flat_eq_dag,frames_eq_dag,dag_compact_iff]

/-- At most two theorem parents per HOLR proof-producing opcode; term and
type parameters are carried by the intact source instruction. -/
def vector (n x y : Nat) : Option (List UInt64) :=
  match n with
  | 0 => some []
  | 1 => some [x.toUInt64]
  | 2 => some [x.toUInt64,y.toUInt64]
  | _ => none

abbrev Gate := Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool

/-- This is the actual callback installed by the executable. -/
def wireGate (mode : Mode) : Gate := fun op proposed arity cited a b x y origin goal =>
  match vector arity a b, vector cited x y with
  | some required, some available =>
    dispatch mode ⟨op.toUInt8,required,origin.toUInt64⟩ proposed.toUInt8 available goal.toUInt64
  | _, _ => false

theorem wireGate_iff (mode : Mode) (op proposed arity cited a b x y origin goal : Nat) :
    wireGate mode op proposed arity cited a b x y origin goal = true ↔
      ∃ ps, vector arity a b = some ps ∧ vector cited x y = some ps ∧
        proposed.toUInt8 = op.toUInt8 ∧ origin.toUInt64 = goal.toUInt64 := by
  cases h : vector arity a b <;> cases t : vector cited x y <;>
    simp [wireGate,h,t,dispatch_iff]
  tauto

end Mettapedia.Logic.TierZero.Scoped.HOLLightOccurrenceReplay
