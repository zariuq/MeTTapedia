module

public import Mettapedia.Machines.ReadOnlyQuery
public import Mettapedia.Algorithms.ExhaustiveSearch

/-! Finite nondeterministic layers lower to read-only queries on lists of
replies. A bounded run can exhibit a positive witness without exhausting
the other alternatives. Only a covered run certifies absence. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ReadOnlyAlternatives

open ReadOnlyQuery (Program run flatTraverse run_bind run_map run_flatTraverse run_flatTraverse_reads)
open Mettapedia.Algorithms.ExhaustiveSearch (Cover)

inductive Layer (Key Value : Type*) where
  | reject
  | give (value : Value)
  | either (first second : Layer Key Value)
  | ask (key : Key) (next : Value → Layer Key Value)

variable {Key Value : Type*}

namespace Layer

def choose {A : Type*} (next : A → Layer Key Value) : List A → Layer Key Value
  | [] => .reject
  | first :: later => .either (next first) (choose next later)

def Yields (reads : Key → Value → Prop) : Layer Key Value → Value → Prop
  | .reject, _ => False
  | .give v, out => out = v
  | .either a b, out => Yields reads a out ∨ Yields reads b out
  | .ask key next, out => ∃ read, reads key read ∧ Yields reads (next read) out

@[simp] theorem yields_choose {A : Type*} (reads : Key → Value → Prop) (next : A → Layer Key Value)
    (inputs : List A) (out : Value) : (choose next inputs).Yields reads out ↔ ∃ a ∈ inputs, (next a).Yields reads out := by
  induction inputs with
  | nil => simp [choose, Yields]
  | cons first later ih => simp [choose, Yields, ih, List.mem_cons]

/-- This lowering keeps every read and every occurrence of an output.
Disjunction is concatenation, not deduplication. -/
def lower : Layer Key Value → Program Key (List Value) (List Value)
  | .reject => .pure []
  | .give value => .pure [value]
  | .either first second => ReadOnlyQuery.bind first.lower fun a => ReadOnlyQuery.map (a ++ ·) second.lower
  | .ask key next => .read key (fun seen => flatTraverse seen (fun value => (next value).lower))

theorem mem_lower (store : Key → List Value) (layer : Layer Key Value) (out : Value) :
    out ∈ (run store layer.lower).answer ↔ layer.Yields (fun key reply => reply ∈ store key) out := by
  induction layer with
  | reject => simp [lower, run, Yields]
  | give value => simp [lower, run, Yields]
  | either first second ihFirst ihSecond => simp [lower, run_bind, run_map, Yields, ihFirst, ihSecond]
  | ask key next ih =>
    change out ∈ (run store (flatTraverse (store key) (fun value => (next value).lower))).answer ↔ _
    simp [run_flatTraverse, List.mem_flatMap, Yields, ih]

theorem monotone {before after : Key → Value → Prop} (widen : ∀ key reply, before key reply → after key reply)
    (layer : Layer Key Value) {out : Value} (seen : layer.Yields before out) : layer.Yields after out := by
  induction layer with
  | reject => exact seen.elim
  | give _ => exact seen
  | either _ _ ihFirst ihSecond => exact seen.elim (fun h => .inl (ihFirst h)) (fun h => .inr (ihSecond h))
  | ask key next ih =>
    obtain ⟨reply, read, rest⟩ := seen
    exact ⟨reply, widen key reply read, ih reply rest⟩

theorem yields_at_covered_reads (store : Key → List Value) (R : Key → Value → Prop)
    (layer : Layer Key Value) {out : Value} (seen : layer.Yields R out)
    (complete : ∀ read ∈ (run store layer.lower).reads, ∀ v, R read.1 v → v ∈ read.2) :
    layer.Yields (fun k v => v ∈ store k) out := by
  induction layer with
  | reject => exact seen.elim
  | give _ => exact seen
  | either first second ihFirst ihSecond =>
    have joined : (run store (.either first second : Layer Key Value).lower).reads =
        (run store first.lower).reads ++ (run store second.lower).reads := by
      simp [lower, run_bind, run_map]
    rw [joined] at complete
    exact seen.elim (fun h => .inl (ihFirst h (fun r present => complete r (List.mem_append_left _ present))))
      (fun h => .inr (ihSecond h (fun r present => complete r (List.mem_append_right _ present))))
  | ask key next ih =>
    have readTrace : (run store (.ask key next : Layer Key Value).lower).reads =
        (key, store key) :: (store key).flatMap (fun found => (run store (next found).lower).reads) := by
      simp only [lower, run, run_flatTraverse_reads]
    rw [readTrace] at complete
    obtain ⟨reply, licensed, rest⟩ := seen
    have present : reply ∈ store key := complete (key, store key) List.mem_cons_self reply licensed
    exact ⟨reply, present, ih reply rest (fun read child => complete read
      (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨reply, present, child⟩)))⟩

end Layer

variable (body : Key → Layer Key Value)

def evaluate : Nat → Key → List Value
  | 0, _ => []
  | fuel + 1, key => (run (evaluate fuel) (body key).lower).answer

def covered : Nat → Key → Bool :=
  ReadOnlyQuery.depthCovered (fun key => (body key).lower) (evaluate body)

theorem sound {R : Key → Value → Prop}
    (layer_sound : ∀ key v, (body key).Yields R v → R key v) (fuel : Nat) (key : Key) (v : Value)
    (seen : v ∈ evaluate body fuel key) : R key v := by
  induction fuel generalizing key v with
  | zero => cases seen
  | succ fuel ih =>
    exact layer_sound key v ((body key).monotone (fun req reply mem => ih req reply mem)
      ((Layer.mem_lower (evaluate body fuel) (body key) v).mp seen))

theorem covers {R : Key → Value → Prop}
    (layer_complete : ∀ key v, R key v → (body key).Yields R v) (fuel : Nat) (key : Key) (v : Value)
    (complete : covered body fuel key = true) (licensed : R key v) : v ∈ evaluate body fuel key := by
  induction fuel generalizing key v with
  | zero => cases complete
  | succ fuel ih =>
    apply (Layer.mem_lower (evaluate body fuel) (body key) v).mpr
    refine Layer.yields_at_covered_reads _ R _ (layer_complete key v licensed) ?_
    intro read reached reply legal
    have correct : read.2 = evaluate body fuel read.1 := (ReadOnlyQuery.run_agrees _ _ read reached).symm
    rw [correct]
    exact ih read.1 reply (List.all_eq_true.mp complete _ reached) legal

def certify {R : Key → Value → Prop} (layer_exact : ∀ key v, (body key).Yields R v ↔ R key v)
    (fuel : Nat) (key : Key) : Option (Cover (R key)) :=
  if done : covered body fuel key = true then
    some ⟨evaluate body fuel key, fun v => ⟨sound body (fun k b => (layer_exact k b).mp) fuel key v,
      covers body (fun k b => (layer_exact k b).mpr) fuel key v done⟩⟩
  else none

theorem stable (fuel extra : Nat) (key : Key) (done : covered body fuel key = true) :
    evaluate body (fuel + extra) key = evaluate body fuel key :=
  ReadOnlyQuery.depthCovered_stable (fun k => (body k).lower) (evaluate body) (fun _ _ => rfl) fuel extra key done

def Eventually (key : Key) (v : Value) : Prop := ∃ bound, ∀ depth, bound ≤ depth → v ∈ evaluate body depth key

theorem eventual_layer (layer : Layer Key Value) {v : Value} (proof : layer.Yields (Eventually body) v) :
    ∃ bound, ∀ depth, bound ≤ depth → layer.Yields (fun key reply => reply ∈ evaluate body depth key) v := by
  induction layer with
  | reject => exact proof.elim
  | give _ => exact ⟨0, fun _ _ => proof⟩
  | either _ _ ihFirst ihSecond =>
    rcases proof with first | second
    · obtain ⟨bound, keeps⟩ := ihFirst first
      exact ⟨bound, fun depth enough => .inl (keeps depth enough)⟩
    · obtain ⟨bound, keeps⟩ := ihSecond second
      exact ⟨bound, fun depth enough => .inr (keeps depth enough)⟩
  | ask key next ih =>
    obtain ⟨reply, ⟨m, present⟩, suffix⟩ := proof
    obtain ⟨n, ready⟩ := ih reply suffix
    exact ⟨max m n, fun depth enough => ⟨reply, present depth (Nat.le_trans (Nat.le_max_left ..) enough),
      ready depth (Nat.le_trans (Nat.le_max_right ..) enough)⟩⟩

/-- A concrete finite derivation will eventually be produced, whether or
not its siblings can all be exhausted. -/
theorem eventually_of_layer {key : Key} {v : Value} (proof : (body key).Yields (Eventually body) v) :
    Eventually body key v := by
  obtain ⟨bound, realized⟩ := eventual_layer body (body key) proof
  refine ⟨bound + 1, fun fuel enough => ?_⟩
  cases fuel with
  | zero => omega
  | succ depth =>
    exact (Layer.mem_lower (evaluate body depth) (body key) v).mpr
      (realized depth (Nat.le_of_succ_le_succ enough))

end Mettapedia.Machines.ReadOnlyAlternatives
