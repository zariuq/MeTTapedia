module

public import Mettapedia.Languages.MeTTa.Relay.Handler
public import Mettapedia.Languages.MeTTa.SpaceKindContracts
public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.FootprintedSpaceTransactions
public import Mettapedia.Coalgebra.StreamFinality
public import Mettapedia.Machines.VersionedValidation.DeferredStep

/-!
# Delegating one answer in a frozen interpretation

Check the payload against the request before issuing a ground rule.
Publication consults grant, time and ticket, but no user code. The owner
may inspect the pure receiving continuation repeatedly or consume the
delivery. The distinction between an observation and the power to
publish survives even when two senders send identical evidence.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.Channel

open Handler Mettapedia.Machines.VersionedValidation.DeferredStep

variable {Q Wire : Type} {R S : Q → Type}

abbrev Decoder (Wire : Type) (R : Q → Type) := (q : Q) → Wire → Verdict (R q)

structure Delivery (Wire : Type) where
  sender : ℕ
  payload : Wire
  deriving DecidableEq

inductive Cell (Wire : Type) where
  | waiting
  | delivered (answer : Delivery Wire)
  | received (sender : ℕ)
  deriving DecidableEq

def post (d : Delivery Wire) : Cell Wire → Option (Delivery Wire × Cell Wire)
  | .waiting => some (d,.delivered d)
  | _ => none

def take : Cell Wire → Option (Delivery Wire × Cell Wire)
  | .delivered d => some (d,.received d.sender)
  | _ => none

def issue (decode : Decoder Wire R) (q : Q) (d : Delivery Wire) :
    Option (Cell Wire → Option (Delivery Wire × Cell Wire)) :=
  match decode q d.payload with
  | .ok _ => some (post d)
  | _ => none

/-- The receiving context and the capability are independently necessary.
Neither type evidence nor an unused ticket alone is enough. -/
theorem deliver_iff (decode : Decoder Wire R) (q : Q) (d : Delivery Wire)
    (s : State (Cell Wire)) (g k : ℕ) :
    (∃ pick, issue decode q d = some pick ∧ ∃ p t, prepare pick s g k = some p ∧
      publish s g p = some (d,t) ∧ t.data = .delivered d) ↔
      (∃ a, decode q d.payload = .ok a) ∧ g ∉ s.revoked ∧ k ∉ s.spent ∧
      s.data = .waiting := by
  cases h : decode q d.payload with
  | bad | waiting => simp [issue, h]
  | ok a =>
    have step := at_cut (post d) s g k d (.delivered d)
    simp only [issue, h, Option.some.injEq, exists_eq_left', Verdict.ok.injEq,
      exists_eq', true_and]
    rw [step]
    cases s.data <;> simp [post]

theorem delivered {decode : Decoder Wire R} {q : Q} {d x : Delivery Wire}
    {s t u : State (Cell Wire)} {g k supplied : ℕ} {p pick}
    (checked : issue decode q d = some pick) (sent : prepare pick s g k = some p)
    (later : Later s t) (won : publish t supplied p = some (x, u)) :
    supplied = g ∧ g ∉ t.revoked ∧ k ∉ t.spent ∧
    (∃ a, decode q x.payload = .ok a) ∧ x = d ∧ t.data = .waiting ∧
    u.data = .delivered d ∧ take u.data = some (d,.received d.sender) := by
  obtain ⟨eq, auth, free, run, _⟩ := current sent later won
  cases e : decode q d.payload with
  | bad | waiting => simp [issue, e] at checked
  | ok a =>
    simp only [issue, e, Option.some.injEq] at checked
    subst pick
    cases h : t.data <;> simp [h, post] at run
    obtain ⟨rfl, r⟩ := run
    exact ⟨eq, auth, free, ⟨a,e⟩, rfl, rfl, r.symm, by rw [← r]; rfl⟩

/-- Two simultaneous authorized proposals cannot *both* win, even with
different tickets and identical replies. Restricting replay of each
individual ticket would not suffice. -/
theorem exclude_competitor {s t u v : State (Cell Wire)}
    {p p' : Offer (Cell Wire) (Delivery Wire)} {g k g' k' h : ℕ} {pick other x}
    (left : prepare pick s g k = some p) (right : prepare other s g' k' = some p')
    (won : publish t h p = some (x,u)) (later : Later u v) (offered : ℕ) :
    publish v offered p' = none := by
  have cut := (prepared left).2.2.1
  have cut' := (prepared right).2.2.1
  obtain ⟨stamp, _, _, _, _, rfl⟩ := (publish_iff ..).mp won
  cases hx : publish v offered p' with
  | none => rfl
  | some pair =>
    obtain ⟨y,z⟩ := pair
    have stamp' := ((publish_iff ..).mp hx).1
    have mono : t.clock + 1 ≤ v.clock := (evolution later).1
    omega

/-- Reusing an accepted message after an interpretation change. Compare
only what can be observed through *receiving* programs, not code equality. -/
def Preserves (source : Decoder Wire R) (target : Decoder Wire S)
    (send : (q : Q) → R q → S q) : Prop :=
  ∀ (q : Q) (w : Wire) (x : R q), source q w = .ok x →
    ∀ (A : Type) (k : S q → Program Q S A) (serve : Server S),
      dispatch (fun y => observe serve (k y)) (target q w) =
        observe serve (k (send q x))

theorem preserves_iff (source : Decoder Wire R) (target : Decoder Wire S)
    (send : (q : Q) → R q → S q) :
    Preserves source target send ↔
      ∀ q w x, source q w = .ok x → target q w = .ok (send q x) := by
  constructor
  · intro h q w x ok
    have test := h q w x ok (S q) .ret (fun _ => 0)
    cases e : target q w <;> simp [e, dispatch, observe] at test ⊢
    exact test
  · intro h q w x ok A k serve
    rw [h q w x ok]
    rfl

variable {I : Type} {F : I → Q → Type}

/-- Local vocabularies and witnesses may differ, but each translation
lands in the fibre of the same receiving question. No choice of a
particular local perspective is required. Only successful messages
constrain the common interpretation. -/
theorem common_iff (localView : (i : I) → Decoder Wire (F i))
    (route : (i : I) → (q : Q) → F i q → S q) :
    (∃ interpreter, ∀ i, Preserves (localView i) interpreter (route i)) ↔
      ∀ i j q w x y, localView i q w = .ok x → localView j q w = .ok y →
        route i q x = route j q y := by
  constructor
  · rintro ⟨decoder, h⟩ i j q w x y a b
    exact Verdict.ok.inj ((((preserves_iff ..).mp (h i) q w x a).symm).trans
      ((preserves_iff ..).mp (h j) q w y b))
  · intro agree
    classical
    let visible := fun (q : Q) (w : Wire) (v : S q) =>
      ∃ (i : I) (x : F i q), localView i q w = .ok x ∧ v = route i q x
    refine ⟨fun q w => if h : ∃ v, visible q w v then .ok h.choose else .waiting, ?_⟩
    intro i
    apply (preserves_iff ..).mpr
    intro q w x ok
    have seen : ∃ v, visible q w v := ⟨_,i,x,ok,rfl⟩
    rw [dite_eq_left seen]
    obtain ⟨j,y,found,eq⟩ := seen.choose_spec
    exact congrArg Verdict.ok (eq.trans (agree j i q w y x found ok))

/-- Executable finite view. This list keeps every successful participant
and its transported reply. Repetition and order need not be forgotten by
the client that diagnoses a conflict. -/
def gather (localView : (i : I) → Decoder Wire (F i))
    (route : (i : I) → (q : Q) → F i q → S q)
    (q : Q) (w : Wire) (members : List I) : List (I × S q) :=
  members.filterMap fun i =>
    match localView i q w with
    | .ok x => some (i, route i q x)
    | _ => none

theorem mem_gather (localView : (i : I) → Decoder Wire (F i))
    (route : (i : I) → (q : Q) → F i q → S q)
    (q : Q) (w : Wire) (members : List I) (i : I) (y : S q) :
    (i,y) ∈ gather localView route q w members ↔
      i ∈ members ∧ ∃ x, localView i q w = .ok x ∧ route i q x = y := by
  rw [gather, List.mem_filterMap]
  constructor
  · rintro ⟨j,h,e⟩
    cases t : localView j q w with
    | bad | waiting => simp [t] at e
    | ok x =>
      simp only [t, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl,rfl⟩ := e
      exact ⟨h,x,t,rfl⟩
  · rintro ⟨h,x,t,rfl⟩
    exact ⟨i,h,by simp [t]⟩

inductive Reading (A : Type) where
  | none
  | agrees (x : A)
  | disagreement
  deriving DecidableEq

def read {A : Type} [DecidableEq A] : List (I × A) → Reading A
  | [] => .none
  | (_,x) :: others => if others.all (fun r => decide (r.2 = x)) then
      .agrees x else .disagreement

theorem read_agrees_iff {A : Type} [DecidableEq A] (rows : List (I × A)) (x : A) :
    read rows = .agrees x ↔ rows ≠ [] ∧ ∀ r ∈ rows, r.2 = x := by
  cases rows with
  | nil => simp [read]
  | cons r rs =>
    simp [read, List.all_eq_true, Prod.forall, ite_eq_iff]
    grind

theorem read_conflict_iff {A : Type} [DecidableEq A] (rows : List (I × A)) :
    read rows = .disagreement ↔ ∃ r ∈ rows, ∃ t ∈ rows, r.2 ≠ t.2 := by
  cases rows with
  | nil => simp [read]
  | cons r rs =>
    constructor
    · intro h
      by_contra no
      have yes : read (r::rs) = .agrees r.2 :=
        (read_agrees_iff ..).mpr ⟨by simp, fun t m =>
          Classical.byContradiction fun neq => no ⟨t,m,r,List.mem_cons_self,neq⟩⟩
      rw [h] at yes
      contradiction
    · rintro ⟨a,ma,b,mb,diff⟩
      cases eq : read (r::rs) with
      | none => simp [read, ite_eq_iff] at eq
      | agrees x =>
        have same := ((read_agrees_iff ..).mp eq).2
        exact False.elim (diff ((same a ma).trans (same b mb).symm))
      | disagreement => rfl

/-- A finite family can find a separating pair without ranging over
receiving programs. The test is exact for each message; it need not
decide the (possibly infinite) set of messages to be tested. -/
theorem finite_common_iff [(q : Q) → DecidableEq (S q)]
    (localView : (i : I) → Decoder Wire (F i)) (route : (i : I) → (q : Q) → F i q → S q)
    (members : List I) (complete : ∀ i, i ∈ members) :
    (∃ interpreter, ∀ i, Preserves (localView i) interpreter (route i)) ↔
      ∀ q w, read (gather localView route q w members) ≠ .disagreement := by
  rw [common_iff]
  constructor
  · intro h q w conflict
    obtain ⟨⟨i,x⟩,mi,⟨j,y⟩,mj,diff⟩ := (read_conflict_iff ..).mp conflict
    obtain ⟨_,u,a,rfl⟩ := (mem_gather ..).mp mi
    obtain ⟨_,v,b,rfl⟩ := (mem_gather ..).mp mj
    exact diff (h i j q w u v a b)
  · intro h i j q w u v hi hj
    by_contra diff
    apply h q w
    exact (read_conflict_iff ..).mpr
      ⟨(i,_),(mem_gather ..).mpr ⟨complete i,u,hi,rfl⟩,
       (j,_),(mem_gather ..).mpr ⟨complete j,v,hj,rfl⟩,diff⟩

def resolve {A : Type} : Reading A → Verdict A
  | .agrees x => .ok x
  | .none => .waiting
  | .disagreement => .bad

/-- On a compatible family, scanning the finite list really implements
a common interpretation, including for higher-order consumers. -/
theorem effective [(q : Q) → DecidableEq (S q)]
    (localView : (i : I) → Decoder Wire (F i)) (route : (i : I) → (q : Q) → F i q → S q)
    (members : List I) (complete : ∀ i, i ∈ members)
    (possible : ∃ interpreter, ∀ i, Preserves (localView i) interpreter (route i)) (i : I) :
    Preserves (localView i) (fun q w => resolve (read (gather localView route q w members)))
      (route i) := by
  apply (preserves_iff ..).mpr
  intro q w x ok
  have mi := (mem_gather localView route q w members i (route i q x)).mpr
    ⟨complete i,x,ok,rfl⟩
  have h := (common_iff localView route).mp possible
  have same : read (gather localView route q w members) = .agrees (route i q x) := by
    apply (read_agrees_iff ..).mpr
    refine ⟨fun empty => ?_, ?_⟩
    · simp [empty] at mi
    · rintro ⟨j,y⟩ m
      obtain ⟨_,v,act,rfl⟩ := (mem_gather ..).mp m
      exact h j i q w v x act ok
  rw [same]
  rfl

namespace Controls

local instance (n : ℕ) : DecidableEq (Evidence n) := inferInstanceAs (DecidableEq (Fin (n+1)))

def decode (flip : Bool) : Decoder ℕ Evidence := fun n x =>
  if h : x ≤ n then
    .ok (if flip then ⟨n - x, Nat.lt_succ_of_le (Nat.sub_le ..)⟩ else ⟨x, Nat.lt_succ_of_le h⟩)
  else .bad

def align (flip : Bool) (n : ℕ) (x : Evidence n) : Evidence n :=
  if flip then ⟨n - x.val, Nat.lt_succ_of_le (Nat.sub_le ..)⟩ else x

theorem aligned (i : Bool) : Preserves (decode i) (decode false) (align i) := by
  apply (preserves_iff ..).mpr
  intro n x y ok
  by_cases h : x ≤ n
  · cases i <;> simp [decode, h] at ok <;> cases ok <;> simp [decode, align, h, Evidence, Fin.ext_iff]
    omega
  · simp [decode, h] at ok

theorem wrong_route :
    ¬ ∃ decoder, ∀ i, Preserves (decode i) decoder (fun _ x => x) := by
  rintro ⟨decoder,ok⟩
  have a := (preserves_iff ..).mp (ok false) 1 0 ⟨0, by decide⟩ (by decide)
  have b := (preserves_iff ..).mp (ok true) 1 0 ⟨1, by decide⟩ (by decide)
  exact (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val (Verdict.ok.inj (a.symm.trans b)))

theorem served :
    read (gather decode align 3 2 [true,false,true]) = .agrees ⟨2,by decide⟩ ∧
    read (gather decode align 1 2 [true,false]) = .none ∧
    read (gather decode (fun _ _ x => x) 3 2 [true,false]) = .disagreement := by
  decide

end Controls

/-! ## Ordered delivery

The recipient keeps a queue of receipts. Interrupting a computation
after a successful transfer can lose its return value. The recipient
can still read the occurrence from its own queue. -/

namespace FIFO

open Mettapedia.Languages.MeTTa.SpaceKindContracts Mettapedia.Coalgebra.StreamFinality

structure Queues (α : Type) where
  pending : List α
  received : List α

variable {α : Type}

def move (q : Queues α) : Option (α × Queues α) :=
  (peekAt queue.access q.pending).map fun x =>
    (x, ⟨popAt queue.access q.pending, q.received ++ [x]⟩)

theorem move_iff (q r : Queues α) (x : α) :
    move q = some (x, r) ↔
      q.pending = x :: r.pending ∧ r.received = q.received ++ [x] := by
  obtain ⟨_ | ⟨y, ys⟩, old⟩ := q <;> cases r <;>
    simp [move, queue, peekAt, popAt, eq_comm, and_assoc]
  grind

/-- At the moment of transfer, the grant, unused ticket and actual
head suffice. An equal payload at a different position is no substitute. -/
theorem authorized_iff (s : State (Queues α)) (g k : ℕ) (x : α) (r : Queues α) :
    (∃ p t, prepare move s g k = some p ∧ publish s g p = some (x,t) ∧ t.data = r) ↔
      g ∉ s.revoked ∧ k ∉ s.spent ∧
      s.data.pending = x :: r.pending ∧ r.received = s.data.received ++ [x] := by
  rw [at_cut, move_iff]

section Network

open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.FootprintedSpaceTransactions

variable {L : Type} [DecidableEq L] (a b : L) (x : α)

/-- Reading a particular head touches one queue and writes nothing. -/
def Peek (s t : L → List α) : Prop := peekAt queue.access (s a) = some x ∧ t = s

theorem peek_footprint : EffectFootprinted (Peek a x) {a} ∅ where
  preserves := by rintro _ _ ⟨_,rfl⟩ _ _; rfl
  frame := by
    rintro s _ ⟨read,rfl⟩ u agree
    rw [agree a (by simp)] at read
    exact ⟨u, ⟨read,rfl⟩, fun _ h => by simp at h, fun _ _ => rfl⟩

/-- Updating the tail of a buffer consults only that buffer. The tuple
of sample and next cursor is determined by the old producer state. -/
def Emit (cursor next : α) (s t : L → List α) : Prop :=
  ∃ pending, s a = pending ++ [cursor] ∧
    t = Function.update s a (pending ++ [x, next])

theorem emit_footprint (cursor next : α) :
    EffectFootprinted (Emit a x cursor next) ∅ {a} where
  preserves := by
    rintro s _ ⟨p, _, rfl⟩ l outside
    simp at outside
    simp [outside]
  frame := by
    rintro s _ ⟨p, tail, rfl⟩ u agree
    rw [agree a (by simp)] at tail
    refine ⟨_, ⟨p, tail, rfl⟩, ?_, ?_⟩
    · intro l written
      simp at written
      simp [written]
    · intro l outside
      simp at outside
      simp [outside]

/-- One transaction installs the pending suffix and the extended receipt
queue. No user continuation runs between the two writes. -/
def Transfer (s t : L → List α) : Prop :=
  a ≠ b ∧ ∃ q, move ⟨s a, s b⟩ = some (x, q) ∧
    t = Function.update (Function.update s a q.pending) b q.received

theorem transfer_footprint : EffectFootprinted (Transfer a b x) ∅ {a,b} where
  preserves := by
    rintro s _ ⟨_, q, _, rfl⟩ l outside
    simp at outside
    simp [Function.update, outside.1, outside.2]
  frame := by
    rintro s _ ⟨ne, q, step, rfl⟩ u agree
    rw [agree a (by simp), agree b (by simp)] at step
    refine ⟨_, ⟨ne, q, step, rfl⟩, ?_, ?_⟩
    · intro l written
      simp at written
      rcases written with rfl | rfl <;> simp [Function.update, ne]
    · intro l outside
      simp at outside
      simp [Function.update, outside.1, outside.2]

/-- The two writes realize exactly the successor required by the local
queue rule. Identifying sender and receiver would invalidate this law. -/
theorem transfer_move {s t : L → List α} (step : Transfer a b x s t) :
    move ⟨s a, s b⟩ = some (x, ⟨t a, t b⟩) := by
  obtain ⟨ne, q, act, rfl⟩ := step
  simpa [Function.update, ne] using act

end Network

/-- A finite interleaving of production, revocation and delayed transfers.
The source assigns each emission its position, starting at one. -/
inductive Run (values : Stream α) : ℕ → State (Queues (ℕ × α)) → Prop
  | start : Run values 0 ⟨⟨[], []⟩, 0, ∅, ∅⟩
  | emit {n s} : Run values n s →
      Run values (n+1) {s with
        clock := s.clock + 1
        data := {s.data with pending := s.data.pending ++ [(n+1, values n)]}}
  | revoke {n s} (g : ℕ) : Run values n s →
      Run values n {s with revoked := insert g s.revoked}
  | transfer {n s t u g k h p x} : Run values n t →
      prepare move s g k = some p → Later s t →
      publish t h p = some (x, u) → Run values n u

/-- At every cut the two queues reconstruct the emitted prefix in
order. This covers losing the return value just after publication. -/
theorem Run.conserved {v : Stream α} {n s} (run : Run v n s) :
    s.data.received ++ s.data.pending = (List.range n).map (fun i => (i+1, v i)) := by
  induction run with
  | start => rfl
  | emit _ ih => simp only [List.range_succ, List.map_append, ← ih, List.map_cons,
      List.map_nil, List.append_assoc]
  | revoke _ _ ih => exact ih
  | transfer _ issued later won ih =>
    obtain ⟨_, _, _, step, _⟩ := current issued later won
    obtain ⟨head, receipt⟩ := (move_iff ..).mp step
    rw [receipt, List.append_assoc, ← ih, head]
    rfl

theorem Run.no_loss {v : Stream α} {n s} (run : Run v n s) :
    s.data.received.length + s.data.pending.length = n := by
  simpa using congrArg List.length run.conserved

/-- A destructive read with no receipt can lose even the first emission. -/
theorem lost_return (v : Stream α) (s : State (Queues (ℕ × α)))
    (empty : s.data = ⟨[], []⟩) : ¬ Run v 1 s := by
  intro run
  have size := run.no_loss
  simp [empty] at size

end FIFO

namespace Waiting

variable {α β : Type}

/-- Check permission and prepare an offer at the next visit only if
the source has moved. The saved observation was an unsuccessful read. -/
def revisit (pick : α → Option (β × α)) (seen : ℕ) (s : State α) (g k : ℕ) :=
  if seen = s.clock then none else prepare pick s g k

/-- For a fixed grant and ticket, which changes allow skipping every
previously unsuccessful read? If publication is still possible, a
single test for the new datum distinguishes any two different stores. -/
theorem skip_iff (s t : State α) (g k : ℕ) :
    (∀ pick : α → Option (α × α), pick s.data = none → prepare pick t g k = none) ↔
      g ∈ t.revoked ∨ k ∈ t.spent ∨ s.data = t.data := by
  classical
  constructor
  · intro skip
    by_contra! h
    let read : α → Option (α × α) := fun a => if a = t.data then some (a, a) else none
    have test := skip read (by simp [read, h.2.2])
    simp [prepare, read, h.1, h.2.1] at test
  · rintro (off | used | same) pick quiet
    · simp [prepare, off]
    · simp [prepare, used]
    · simp [prepare, ← same, quiet]

theorem revisit_eq {s t : State α} {pick : α → Option (β × α)}
    (quiet : pick s.data = none) (edits : Later s t) (g k : ℕ) :
    revisit pick s.clock t g k = prepare pick t g k := by
  unfold revisit
  split
  · rename_i eq
    simp [prepare, ← (evolution edits).2.1 eq, quiet]
  · rfl

/-- Edits may coalesce between visits. An offer made at the visit
survives until commit exactly under the publication conditions below.
The observation and the entire new store must agree. -/
theorem deliver_iff {s t u : State α} {pick : α → Option (β × α)}
    (quiet : pick s.data = none) (visits : Later s t) (delay : Later t u)
    (g k : ℕ) (x : β) (d : α) :
    (∃ p v, revisit pick s.clock t g k = some p ∧ publish u g p = some (x, v) ∧ v.data = d) ↔
      t.clock = u.clock ∧ g ∉ u.revoked ∧ k ∉ u.spent ∧ pick u.data = some (x, d) := by
  rw [revisit_eq quiet visits]
  constructor
  · rintro ⟨p, v, issued, committed, rfl⟩
    obtain ⟨_, auth, unused, result, _⟩ := current issued delay committed
    exact ⟨(prepared issued).2.2.1.symm.trans ((publish_iff ..).mp committed).1,
           auth, unused, result⟩
  · rintro ⟨clock, auth, unused, result⟩
    obtain ⟨_, stable, revocations, spending⟩ := evolution delay
    have g₀ : g ∉ t.revoked := fun h => auth (revocations h)
    have k₀ : k ∉ t.spent := fun h => unused (spending h)
    refine ⟨⟨g, k, t.clock, x, d⟩, ⟨d, u.clock + 1, u.revoked, insert k u.spent⟩, ?_,
      (publish_iff ..).mpr ⟨clock, rfl, auth, unused, rfl, rfl⟩, rfl⟩
    simp [prepare, g₀, k₀, stable clock, result]

/-- Two workers may hold distinct tickets. The first publication
invalidates a rival offer at that cut even under another grant. -/
theorem excludes_rival {s t u : State α} {p q : Offer α β} {x : β} {g : ℕ}
    (same : q.cut = p.cut) (won : publish s g p = some (x, t))
    (later : Later t u) (other : ℕ) : publish u other q = none := by
  obtain ⟨stamp, _, _, _, _, rfl⟩ := (publish_iff ..).mp won
  cases h : publish u other q with
  | none => rfl
  | some pair =>
    obtain ⟨_, _⟩ := pair
    have eq := (same.trans stamp).symm.trans ((publish_iff ..).mp h).1
    exact False.elim (Nat.ne_of_lt (Nat.lt_of_succ_le (evolution later).1) eq)

/-- A changing epoch cannot recover a message removed between visits. -/
theorem fleeting (a b : α) (pick : α → Option (β × α)) (x : β)
    (quiet : pick a = none) (ready : pick b = some (x, a)) :
    ∃ s t u : State α, Later s t ∧ Later t u ∧ s.clock ≠ u.clock ∧
      (∃ p, revisit pick s.clock t 0 0 = some p) ∧ revisit pick s.clock u 0 0 = none := by
  refine ⟨⟨a, 0, ∅, ∅⟩, ⟨b, 1, ∅, ∅⟩, ⟨a, 2, ∅, ∅⟩,
    Relation.ReflTransGen.single (Edit.rewrite _ _),
    Relation.ReflTransGen.single (Edit.rewrite _ _), Nat.zero_ne_add_one 1, ?_, ?_⟩
  · simp [revisit, prepare, ready]
  · simp [revisit, prepare, quiet]

#print axioms deliver_iff
#print axioms excludes_rival

end Waiting

end Mettapedia.Languages.MeTTa.Relay.Channel
