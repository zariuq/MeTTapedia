module

public import Mettapedia.Machines.ReadOnlyQuery

/-!
# Reusing a local computation at its original cost

A reader may consult a fixed signature and a changing local context.
A bounded counter detects whether any lookup, however deeply nested,
consulted the changing part. It need not store the keys. For arbitrary
changes of that part, this test is sharp for preserving the entire
observation. Preserving an answer alone can allow more.

The evaluation below can stop between any two reads. Reusing an answer
must charge the same amount, leave the same counter for callers, and
preserve the unexecuted suffix if the allowance runs out.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.MeteredReadReuse
open ReadOnlyQuery

universe u v w z

variable {K : Type u} {V : Type v} {A : Type w} {Q : Type z}

/-- The fixed part includes the binding signature and the meanings of
all operations for this invocation. Changing either starts a new region. -/
structure Region (K : Type u) (V : Type v) where
  localKey : K → Bool
  fixed : K → V

variable (R : Region K V) (cap : Nat)

def Inside (store : K → V) : Prop := ∀ k, R.localKey k = false → store k = R.fixed k

def advance (stamp : Nat) (k : K) : Nat :=
  if R.localKey k then min cap (stamp + 1) else stamp

def scan (stamp : Nat) (rs : Reads K V) : Nat :=
  rs.foldl (fun s r => advance R cap s r.1) stamp

theorem scan_append (stamp : Nat) (xs ys : Reads K V) :
    scan R cap stamp (xs ++ ys) = scan R cap (scan R cap stamp xs) ys := by
  simp [scan]

theorem scan_bind {U : Type*} (store : K → V) (stamp : Nat) (p : Program K V A)
    (next : A → Program K V U) :
    scan R cap stamp (run store (bind p next)).reads =
      scan R cap (scan R cap stamp (run store p).reads) (run store (next (run store p).answer)).reads := by
  rw [run_bind]
  exact scan_append _ _ _ _ _

theorem scan_bounds {s : Nat} (hs : s ≤ cap) (rs : Reads K V) :
    s ≤ scan R cap s rs ∧ scan R cap s rs ≤ cap := by
  induction rs generalizing s with
  | nil => exact ⟨le_rfl,hs⟩
  | cons r rs ih =>
    have step : s ≤ advance R cap s r.1 ∧ advance R cap s r.1 ≤ cap := by
      unfold advance
      split <;> omega
    exact ⟨step.1.trans (ih step.2).1,(ih step.2).2⟩

theorem scan_unchanged {s : Nat} (hs : s < cap) (rs : Reads K V) :
    scan R cap s rs = s ↔ ∀ r ∈ rs, R.localKey r.1 = false := by
  induction rs with
  | nil => simp [scan]
  | cons r rs ih =>
    change scan R cap (advance R cap s r.1) rs = s ↔ _
    cases h : R.localKey r.1 with
    | false => simp [advance,h,ih]
    | true =>
      have lower := (scan_bounds R cap (s := min cap (s+1)) (min_le_left _ _) rs).1
      simp [advance,h]
      omega

variable {R cap} {store : K → V} {s : Nat}

theorem stable {current : K → V} (old : Inside R store) (now : Inside R current)
    (p : Program K V A) (space : s < cap) (same : scan R cap s (run store p).reads = s) :
    run current p = run store p := by
  apply run_eq_of_agrees
  intro r mem
  have fixed := (scan_unchanged R cap space _).mp same r mem
  rw [now _ fixed,← old _ fixed]
  exact run_agrees store p r mem

/-- When changing an ambient reply is possible, equality of all
observations forces the original execution to avoid ambient reads. -/
theorem stable_iff [Nontrivial V] (old : Inside R store) (p : Program K V A) (space : s < cap) :
    scan R cap s (run store p).reads = s ↔
      ∀ current, Inside R current → run current p = run store p := by
  classical
  refine ⟨fun unchanged _ now => stable old now p space unchanged, fun h => ?_⟩
  apply (scan_unchanged R cap space _).mpr
  intro r mem
  by_contra changed
  obtain ⟨v,other⟩ := exists_ne r.2
  let next := Function.update store r.1 v
  have inside : Inside R next := by
    intro k fixed
    have ne : k ≠ r.1 := by rintro rfl; exact changed fixed
    rw [show next k = store k from Function.update_of_ne ne _ _,old k fixed]
  have agrees := run_agrees next p
  rw [h next inside] at agrees
  exact other (by simpa [next] using agrees r mem)


section
variable (R cap)

/-- Suspended computations retain their next operation. A finished
operation returns its answer even when it spends the last unit. -/
structure State (K : Type u) (V : Type v) (A : Type w) where
  left : Nat
  stamp : Nat
  rest : Program K V A

def execute (cost : K → Nat) (σ : K → V) : Nat → Nat → Program K V A → State K V A
  | n,t,.pure a => ⟨n,t,.pure a⟩
  | n,t,.read k next =>
    if cost k ≤ n then
      execute cost σ (n - cost k) (advance R cap t k) (next (σ k))
    else ⟨n,t,.read k next⟩

def charge (cost : K → Nat) (rs : Reads K V) : Nat :=
  (rs.map fun r => cost r.1).sum

theorem finish (cost : K → Nat) (σ : K → V) (n t : Nat) (p : Program K V A)
    (enough : charge cost (run σ p).reads ≤ n) :
    execute R cap cost σ n t p =
      ⟨n - charge cost (run σ p).reads, scan R cap t (run σ p).reads, .pure (run σ p).answer⟩ := by
  induction p generalizing n t with
  | pure a => rfl
  | read k next ih =>
    have h : cost k + charge cost (run σ (next (σ k))).reads ≤ n := by
      simpa only [run,charge,List.map_cons,List.sum_cons] using enough
    rw [execute,ite_eq_left (show cost k ≤ n by omega),ih _ _ _ (by omega)]
    simp [scan,charge,run,Nat.sub_sub]

theorem completed {cost : K → Nat} {σ : K → V} {n t : Nat} {p : Program K V A}
    {a : A} (ok : (execute R cap cost σ n t p).rest = .pure a) :
    charge cost (run σ p).reads ≤ n := by
  induction p generalizing n t with
  | pure => simp [run,charge]
  | read k next ih =>
    rw [execute] at ok
    split at ok
    · have h := ih _ ok
      simp only [run,charge,List.map_cons,List.sum_cons]
      unfold charge at h
      omega
    · cases ok

/-- Only the answer and original cost survive. A failed operation
represented by none has no value to install. -/
structure Entry (Q : Type z) (A : Type w) where
  key : Q
  value : A
  debit : Nat

def save (cap : Nat) (q : Q) (n t : Nat) (after : State K V (Option A)) : Option (Entry Q A) :=
  if t < cap ∧ after.stamp = t then
    match after.rest with
    | .pure (some a) => some ⟨q,a,n - after.left⟩
    | _ => none
  else none

variable (cost : K → Nat) (program : Q → Program K V (Option A))

def learn (q : Q) (σ : K → V) (n t : Nat) :=
  save cap q n t (execute R cap cost σ n t (program q))

def Valid (entry : Entry Q A) : Prop :=
  ∀ σ, Inside R σ →
    (run σ (program entry.key)).answer = some entry.value ∧
    charge cost (run σ (program entry.key)).reads = entry.debit ∧
    ∀ t, scan R cap t (run σ (program entry.key)).reads = t

theorem learn_valid {σ : K → V} (old : Inside R σ)
    (q : Q) (n t : Nat) (entry : Entry Q A)
    (ok : learn R cap cost program q σ n t = some entry) : Valid R cap cost program entry := by
  unfold learn save at ok
  split at ok
  · rename_i guard
    split at ok
    · rename_i a ha
      have enough := completed R cap ha
      have normal := finish R cap cost σ n t (program q) enough
      rw [normal] at ha guard ok
      cases ok
      have unchanged := guard.2
      change scan R cap t (run σ (program q)).reads = t at unchanged
      intro σ' now
      change (run σ' (program q)).answer = some a ∧
        charge cost (run σ' (program q)).reads = n - (n - charge cost (run σ (program q)).reads) ∧
        ∀ s, scan R cap s (run σ' (program q)).reads = s
      rw [stable old now (program q) guard.1 unchanged]
      refine ⟨Program.pure.inj ha,by omega,?_⟩
      intro s
      have silent := (scan_unchanged R cap guard.1 _).mp unchanged
      generalize (run σ (program q)).reads = rs at silent ⊢
      clear unchanged
      induction rs with
      | nil => rfl
      | cons r rs ih =>
        change scan R cap (advance R cap s r.1) rs = s
        rw [advance,ite_eq_right (by simp [silent r (by simp)])]
        exact ih (fun x mem => silent x (List.mem_cons_of_mem _ mem))
    · cases ok
  · cases ok

end


section
variable (R cap) (cost : K → Nat) (program : Q → Program K V (Option A))
    [DecidableEq Q]

/-- A hint may point to a different question. A miss or an unaffordable
hit starts the ordinary computation with the full original allowance. -/
def reuse (q : Q) (σ : K → V) (n t : Nat) (hint : Option (Entry Q A)) :
    State K V (Option A) :=
  match hint with
  | none => execute R cap cost σ n t (program q)
  | some entry =>
    if q = entry.key ∧ entry.debit ≤ n then
      ⟨n - entry.debit,t,.pure (some entry.value)⟩
    else execute R cap cost σ n t (program q)

theorem exact_reuse {σ : K → V} (now : Inside R σ)
    (q : Q) (n t : Nat) {hint : Option (Entry Q A)}
    (sound : ∀ a ∈ hint, Valid R cap cost program a) :
    reuse R cap cost program q σ n t hint = execute R cap cost σ n t (program q) := by
  cases hint with
  | none => rfl
  | some entry =>
    simp only [reuse]
    split
    · rename_i hit
      obtain ⟨rfl,paid⟩ := hit
      obtain ⟨answer,chargeEq,quiet⟩ := sound entry rfl σ now
      rw [finish R cap cost σ n t (program entry.key) (chargeEq.trans_le paid), chargeEq,quiet,answer]
    · rfl

/-- After either a fresh execution or a shortcut, any completed
observation can be sampled again. The new proof does not depend on
knowing which of the two supplied it. -/
theorem resample {σ : K → V} (now : Inside R σ) (q : Q) (n t : Nat)
    {hint : Option (Entry Q A)} (sound : ∀ a ∈ hint, Valid R cap cost program a) :
    ∀ a ∈ save cap q n t (reuse R cap cost program q σ n t hint),
      Valid R cap cost program a := by
  rw [exact_reuse R cap cost program now q n t sound]
  intro a ha
  exact learn_valid R cap cost program now q n t a ha

/-- Each request can use a different local store. Adjacent requests
share only one slot. The result records the exact suspended programs. -/
structure Request (Q : Type z) (K : Type u) (V : Type v) where
  key : Q
  store : K → V
  budget : Nat
  start : Nat

def service : Option (Entry Q A) → List (Request Q K V) → List (State K V (Option A))
  | _,[] => []
  | slot,h::ts =>
    let observed := reuse R cap cost program h.key h.store h.budget h.start slot
    let refreshed := save cap h.key h.budget h.start observed
    observed :: service (refreshed.or slot) ts

theorem service_exact (rs : List (Request Q K V))
    (inside : ∀ h ∈ rs, Inside R h.store) (initial : Option (Entry Q A))
    (sound : ∀ a ∈ initial, Valid R cap cost program a) :
    service R cap cost program initial rs =
      rs.map (fun h => execute R cap cost h.store h.budget h.start (program h.key)) := by
  induction rs generalizing initial with
  | nil => rfl
  | cons h ts ih =>
    have here := inside h List.mem_cons_self
    have tail : ∀ a ∈ ts, Inside R a.store := fun a hm => inside _ (List.mem_cons_of_mem _ hm)
    rw [service,List.map_cons]
    refine congrArg₂ List.cons (exact_reuse R cap cost program here _ _ _ sound) (ih tail _ ?_)
    have fresh := resample R cap cost program here h.key h.budget h.start sound
    cases hnew : save cap h.key h.budget h.start
        (reuse R cap cost program h.key h.store h.budget h.start initial) with
    | none => exact sound
    | some a => rw [hnew] at fresh; exact fresh

end


/-- With room on the counter and a successful answer, the exact
criterion for installing an entry is invariance of the full observation
on this region, together with enough budget. -/
theorem learns_iff [Nontrivial V] {cost : K → Nat} {program : Q → Program K V (Option A)}
    {q : Q} {σ : K → V} (old : Inside R σ) {n t : Nat} (room : t < cap)
    {a : A} (success : (run σ (program q)).answer = some a) :
    learn R cap cost program q σ n t =
        some ⟨q,a,charge cost (run σ (program q)).reads⟩ ↔
      charge cost (run σ (program q)).reads ≤ n ∧
        ∀ σ', Inside R σ' → run σ' (program q) = run σ (program q) := by
  constructor
  · intro h
    have sound := learn_valid R cap cost program old q n t _ h
    refine ⟨?_,(stable_iff old (program q) room).mp ((sound σ old).2.2 t)⟩
    unfold learn save at h
    split at h
    · split at h
      · rename_i found
        exact completed R cap found
      · cases h
    · cases h
  · rintro ⟨paid,independent⟩
    have quiet := (stable_iff old (program q) room).mpr independent
    unfold learn save
    rw [finish R cap cost σ n t _ paid]
    simp only [quiet,success,room,and_self,ite_true]
    congr 2
    omega

namespace Examples

def fixed : Region Bool (Option Nat) := ⟨id,fun _ => some 11⟩
def absent : Bool → Option Nat := fun | false => some 11 | true => none
def present : Bool → Option Nat := fun | false => some 11 | true => some 3

def child (useLocal : Bool) : Program Bool (Option Nat) (Option Nat) :=
  .read false fun n => if useLocal then .read true fun x => .pure (some (x.getD 2))
    else .pure n

def query (b : Bool) : Program Bool (Option Nat) (Option Nat) :=
  bind (child b) (fun n => .read false fun x => .pure (some (x.getD 0 + n.getD 0)))

def units : Bool → Nat := fun _ => 1

theorem detects_nested :
    learn fixed 8 units query true absent 3 0 = none ∧
    (run present (query true)).answer ≠ (run absent (query true)).answer := by
  constructor
  · rfl
  · decide

theorem measured :
    learn fixed 8 units query false absent 5 1 = some ⟨false,22,2⟩ ∧
    reuse fixed 8 units query false present 3 4 (some ⟨false,22,2⟩) =
      ⟨1,4,.pure (some 22)⟩ ∧
    (reuse fixed 8 units query true present 3 0 (some ⟨false,22,2⟩)).rest = .pure (some 14) := by
  exact ⟨rfl,rfl,rfl⟩

theorem interrupted :
    let stopped := reuse fixed 8 units query false absent 1 1 (some ⟨false,22,2⟩)
    stopped.left = 0 ∧ stopped.rest ≠ .pure (some 22) := by
  refine ⟨rfl,?_⟩
  intro h
  cases h

theorem exhausted_clock :
    scan fixed 8 8 (run absent (query true)).reads = 8 ∧
    learn fixed 8 units query true absent 3 8 = none := ⟨rfl,rfl⟩

/-- A reader can inspect a local value and return the same answer in
every store. It still cannot reuse the observation universally. -/
def ignoreLocal : Program Bool (Option Nat) Nat := .read true fun _ => .pure 5

theorem answer_only :
    (∀ σ, (run σ ignoreLocal).answer = 5) ∧ run present ignoreLocal ≠ run absent ignoreLocal := by
  refine ⟨fun _ => rfl,fun equal => ?_⟩
  have wrong : some 3 = (none : Option Nat) := by
    exact congrArg (fun o => (o.reads.headD (false,none)).2) equal
  cases wrong

end Examples

end Mettapedia.Machines.MeteredReadReuse
