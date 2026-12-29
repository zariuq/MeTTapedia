module

public import Mettapedia.Machines.Step.AdmissionOrder

/-!
# Preparing proof obligations over immutable library revisions

A value is an immutable reference to a closed declaration. Its
meaning is fixed for the duration of a publication. Checking that
two references agree requires no comparison of higher-order terms.
Different references can have the same meaning.

A proposal names an earlier snapshot and a search for positions in
the authored page. The searches can choose their next lookup using
the answers so far. The proof obligations are about the selected
positions and the declarations actually read. They do not presuppose
that the full library accepts the article.

Preparation checks name availability, scope support, positive and
negative dependencies, and the range of the proposed inference
positions. It makes no claim that the proposed statement follows.
-/

@[expose] public section

set_option autoImplicit false
set_option smartUnfolding false

namespace Mettapedia.Machines.Step.ArticleSchedule

open Mettapedia.Machines.ReadOnlyQuery
open Mettapedia.Machines.Step.AdmissionOrder

abbrev Library (N V : Type) := List (N × V)
abbrev Log (N V : Type) := Reads N (Option V)

variable {N V R : Type}

/-- An anonymous request checks a statement without issuing it. -/
structure Offer (N V R : Type) where
  origin : Library N V
  name : Option N
  statement : V
  visible : V
  mentions : List N
  plan : Search N (Option V) (List Nat) R
  diagnostic : Explain N (Option V) R
  cap : Nat
  budget : Nat

structure Obligation (N V : Type) where
  statement : V
  visible : V
  mentions : List N
  sites : List Nat
  inputs : Library N V

/-- Missing names are observations, never mathematical premises. -/
def inputs : Log N V → Library N V
  | [] => []
  | (_, none) :: log => inputs log
  | (n, some s) :: log => (n,s) :: inputs log

variable [DecidableEq N]

def lookup (before : Library N V) (n : N) : Option V :=
  before.lookup n

theorem lookup_mem {before : Library N V} {n : N} {s : V} (hit : lookup before n = some s) :
    (n,s) ∈ before := by
  induction before with
  | nil => cases hit
  | cons row rest ih =>
    obtain ⟨k,S⟩ := row
    by_cases same : n = k
    · subst k
      simp [lookup] at hit
      subst S
      simp
    · have h : lookup rest n = some s := by
        unfold lookup at hit ⊢
        rw [List.lookup_cons, show (n == k) = false from beq_eq_false_iff_ne.mpr same] at hit
        exact hit
      exact List.mem_cons_of_mem _ (ih h)

theorem inputs_available {before : Library N V} {log : Log N V} (same : Agrees (lookup before) log) :
    ∀ e ∈ inputs log, e ∈ before := by
  induction log with
  | nil => simp [inputs]
  | cons row rest ih =>
    obtain ⟨n,_|s⟩ := row
    · exact ih (fun q mem => same q (List.mem_cons_of_mem _ mem))
    · intro e mem
      obtain rfl | later := List.mem_cons.mp mem
      · exact lookup_mem (same (n,some s) List.mem_cons_self)
      · exact ih (fun q h => same q (List.mem_cons_of_mem _ h)) _ later

def Offer.script (w : Offer N V R) := planning w.cap w.budget w.plan w.diagnostic

def Offer.observation (w : Offer N V R) :=
  Mettapedia.Machines.ReadOnlyQuery.run (lookup w.origin) w.script

def Offer.reads (w : Offer N V R) := w.observation.reads

theorem charged (w : Offer N V R) :
    w.reads.length = work (lookup w.origin) w.cap w.budget w.plan w.diagnostic :=
  planning_exact.2

omit [DecidableEq N] in
def Offer.next (w : Offer N V R) (before : Library N V) : Library N V :=
  match w.name with
  | some n => (n,w.visible) :: before
  | none => before

def Offer.unused (w : Offer N V R) (before : Library N V) : Bool :=
  match w.name with
  | some n => !(before.map Prod.fst).contains n
  | none => true

/-- Only the winning search may request an obligation. -/
def selected (decision : Mettapedia.Machines.Step.AdmissionOrder.Record (List Nat) R) :
    Option (List Nat) :=
  match decision.outcome with
  | .established (.ok sites) => some sites
  | _ => none

def Offer.candidate (w : Offer N V R) := selected w.observation.answer

theorem from_search_at (before : Library N V) (w : Offer N V R) {sites : List Nat}
    (proposed : selected (Mettapedia.Machines.ReadOnlyQuery.run (lookup before) w.script).answer =
      some sites) :
    (Mettapedia.Machines.ReadOnlyQuery.run (lookup before) w.plan).answer = some (.ok sites) := by
  unfold Offer.script at proposed
  rw [planning_exact.1] at proposed
  unfold selected at proposed
  split at proposed
  · rename_i chosen
    cases proposed
    exact attempt_sound (primary chosen)
  · contradiction

theorem from_search {w : Offer N V R} {sites : List Nat} (proposed : w.candidate = some sites) :
    (Mettapedia.Machines.ReadOnlyQuery.run (lookup w.origin) w.plan).answer = some (.ok sites) :=
  from_search_at w.origin w proposed

variable [DecidableEq V]

variable (limit : Nat)

def validate (before : Library N V) (w : Offer N V R) (outcome : Option (List Nat))
    (reads : Log N V) : Option (Obligation N V) := do
  let sites ← outcome
  if w.unused before && w.mentions.all (before.map Prod.fst).contains &&
      sites.all (· < limit) && checkReads (lookup before) reads then
    some ⟨w.statement,w.visible,w.mentions,sites,inputs reads⟩
  else none

/-- Selection and validation use a single observation. Its support
includes exactly those diagnostic reads that the search performed. -/
def request (before : Library N V) (w : Offer N V R) : Option (Obligation N V) :=
  let receipt := w.observation
  validate limit before w (selected receipt.answer) receipt.reads

def prepare (before : Library N V) : List (Offer N V R) → Option (List (Obligation N V))
  | [] => some []
  | w :: rest => do
    let need ← request limit before w
    let later ← prepare (w.next before) rest
    some (need :: later)

variable {limit : Nat} {w : Offer N V R} {before : Library N V} {need : Obligation N V}

theorem request_iff :
    request limit before w = some need ↔
      ∃ sites, w.candidate = some sites ∧ w.unused before ∧
        (∀ n ∈ w.mentions, n ∈ before.map Prod.fst) ∧ (∀ i ∈ sites, i < limit) ∧
        Agrees (lookup before) w.reads ∧
        need = ⟨w.statement,w.visible,w.mentions,sites,inputs w.reads⟩ := by
  change validate limit before w w.candidate w.reads = some need ↔ _
  unfold validate
  cases h : w.candidate with
  | none => simp
  | some xs =>
    simp only [Option.bind_some, Option.some.injEq, exists_eq_left', Bind.bind]
    split
    · rename_i ready
      simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
        decide_eq_true_eq, checkReads_iff] at ready
      obtain ⟨⟨⟨fresh, scope⟩, bounded⟩, same⟩ := ready
      exact ⟨fun h => ⟨fresh,scope,bounded,same,(Option.some.inj h).symm⟩,
        fun h => congrArg some h.2.2.2.2.symm⟩
    · rename_i no
      simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
        decide_eq_true_eq, checkReads_iff] at no
      constructor
      · intro failed; cases failed
      · rintro ⟨fresh,scope,bounded,same,_⟩
        exact False.elim (no ⟨⟨⟨fresh,scope⟩,bounded⟩,same⟩)

theorem same_receipt (ok : request limit before w = some need) :
    Mettapedia.Machines.ReadOnlyQuery.run (lookup before) w.script = w.observation := by
  obtain ⟨_,_,_,_,_,agree,_⟩ := request_iff.mp ok
  exact run_eq_of_agrees _ _ _ agree

theorem same_selection (ok : request limit before w = some need) :
    (Mettapedia.Machines.ReadOnlyQuery.run (lookup before) w.plan).answer = some (.ok need.sites) := by
  apply from_search_at before w
  rw [same_receipt ok]
  obtain ⟨_,chosen,_,_,_,_,rfl⟩ := request_iff.mp ok
  exact chosen

/-- A new entry must neither pre-empt the proposed name nor change
a lookup used by the proposal. This includes negative lookups. -/
def Spares (first second : Offer N V R) : Prop :=
  ∀ c, first.name = some c → second.name ≠ some c ∧
    ∀ q ∈ second.reads, q.1 ≠ c

/-- An unrelated publication preserves the exact obligation, including
the order of the inference positions and the cited declarations. -/
theorem independent {other : Offer N V R} (ok : request limit before w = some need)
    (apart : Spares other w) : request limit (other.next before) w = some need := by
  obtain ⟨sites,ready,free,scope,bound,agree,payload⟩ := request_iff.mp ok
  cases h : other.name with
  | none => simpa [Offer.next,h] using ok
  | some c =>
    obtain ⟨fresh,unread⟩ := apart c h
    rw [Offer.next,h]
    refine request_iff.mpr ⟨sites,ready,?_,?_,bound,?_,payload⟩
    · cases hw : w.name with
      | none => simp [Offer.unused,hw]
      | some n =>
        have different : n ≠ c := fun eq => fresh (by rw [hw,eq])
        simpa [Offer.unused,hw,different,Ne.symm different] using free
    · exact fun n mem => List.mem_cons_of_mem _ (scope n mem)
    · intro q mem
      change lookup ((c,other.visible) :: before) q.1 = q.2
      unfold lookup
      rw [List.lookup_cons, show (q.1 == c) = false from beq_eq_false_iff_ne.mpr (unread q mem)]
      exact agree q mem

theorem two_orders {first second : Offer N V R} {A B : Obligation N V}
    (left : request limit before first = some A) (right : request limit before second = some B)
    (lr : Spares first second) (rl : Spares second first) :
    prepare limit before [first,second] = some [A,B] ∧ prepare limit before [second,first] = some [B,A] ∧
    (second.next (first.next before)).Perm (first.next (second.next before)) := by
  constructor
  · rw [prepare,left]
    simp only [Bind.bind, Option.bind_some]
    rw [prepare,independent right lr]
    simp [prepare]
  constructor
  · rw [prepare,right]
    simp only [Bind.bind, Option.bind_some]
    rw [prepare,independent left rl]
    simp [prepare]
  · cases h : first.name <;> cases k : second.name <;>
      simp only [Offer.next,h,k] <;> first | exact .refl _ | exact .swap _ _ _

theorem changed_reply {n : N} {answer : Option V}
    (used : (n,answer) ∈ w.reads) (changed : lookup before n ≠ answer) :
    request limit before w = none := by
  cases reply : request limit before w with
  | none => rfl
  | some ticket =>
    obtain ⟨_,_,_,_,_,agree,_⟩ := request_iff.mp reply
    exact False.elim (changed (agree (n,answer) used))

/-- A new binding can invalidate an offer without shadowing any name
in its positive support. A discarded negative observation would miss it. -/
theorem stale_absence {n : N} (used : (n,none) ∈ w.reads) (new : V) :
    request limit ((n,new) :: before) w = none :=
  changed_reply used (by simp [lookup])

theorem duplicate {n : N} (publishes : w.name = some n) (old : n ∈ before.map Prod.fst) :
    request limit before w = none := by
  cases reply : request limit before w with
  | none => rfl
  | some ticket =>
    obtain ⟨_,_,free,_⟩ := request_iff.mp reply
    simp [Offer.unused,publishes,old] at free

/-- Anonymous requests do not change the library for later requests. -/
theorem no_issuance {jobs : List (Offer N V R)} (anonymous : w.name = none)
    (ok : request limit before w = some need) :
    prepare limit before (w :: jobs) = (prepare limit before jobs).map (need :: ·) := by
  rw [prepare,ok]
  simp [Offer.next,anonymous]
  cases prepare limit before jobs <;> rfl

/-! ## Concurrent preparation and dependent continuation -/

/-- The library at the end of the proposed prefix, before its obligations
are discharged. A reference here cannot serve as proof of the prefix. -/
def finish (initial : Library N V) : List (Offer N V R) → Library N V
  | [] => initial
  | w :: rest => finish (w.next initial) rest

theorem append {jobs : List (Offer N V R)} {tasks : List (Obligation N V)}
    (ok : prepare limit before jobs = some tasks) (rest : List (Offer N V R)) :
    prepare limit before (jobs ++ rest) =
      (prepare limit (finish before jobs) rest).map (tasks ++ ·) := by
  induction jobs generalizing before tasks with
  | nil =>
    simp [prepare] at ok
    subst tasks
    simp [finish]
  | cons w jobs ih =>
    rw [prepare] at ok
    simp only [Bind.bind, Option.bind_eq_some_iff] at ok
    obtain ⟨task, here, more, tail, done⟩ := ok
    cases done
    rw [List.cons_append, prepare, here, finish]
    simp only [Bind.bind, Option.bind_some, ih tail]
    cases prepare limit (finish (w.next before) jobs) rest <;> rfl

omit [DecidableEq V] in
/-- Name availability and the lookup agree even if the input library
itself contained repeated entries. The first occurrence is visible. -/
theorem named {k : N} :
    k ∈ before.map Prod.fst ↔ (lookup before k).isSome := by
  simp only [List.mem_map, lookup, List.lookup_isSome_iff, beq_iff_eq, eq_comm (a := k)]

omit [DecidableEq V] in
theorem next_lookup (w : Offer N V R) (fresh : w.unused before)
    (k : N) (v : V) :
    lookup (w.next before) k = some v ↔ lookup before k = some v ∨
      w.name = some k ∧ w.visible = v := by
  cases h : w.name with
  | none => simp [Offer.next,h]
  | some n =>
    by_cases same : k = n
    · subst k
      have free : n ∉ before.map Prod.fst := by simpa [Offer.unused,h] using fresh
      have missing : lookup before n = none := by
        cases e : lookup before n with
        | none => rfl
        | some a => exact (free (named.mpr (by rw [e]; rfl))).elim
      rw [missing]
      simp [lookup,Offer.next,h]
    · simp [lookup,Offer.next,h,List.lookup_cons,show (k == n) = false from beq_eq_false_iff_ne.mpr same, Ne.symm same]

theorem finish_lookup {jobs : List (Offer N V R)} {tasks : List (Obligation N V)}
    (ok : prepare limit before jobs = some tasks) (k : N) (v : V) :
    lookup (finish before jobs) k = some v ↔ lookup before k = some v ∨
      ∃ w ∈ jobs, w.name = some k ∧ w.visible = v := by
  induction jobs generalizing before tasks with
  | nil => simp [finish]
  | cons w jobs ih =>
    rw [prepare] at ok
    simp only [Bind.bind, Option.bind_eq_some_iff] at ok
    obtain ⟨task, here, more, tail, _⟩ := ok
    rw [finish,ih tail,next_lookup w (request_iff.mp here).choose_spec.2.1]
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left, or_assoc]

theorem same_library {jobs others : List (Offer N V R)} {a b : List (Obligation N V)}
    (left : prepare limit before jobs = some a)
    (right : prepare limit before others = some b)
    (order : jobs.Perm others) :
    lookup (finish before jobs) = lookup (finish before others) := by
  funext k
  apply Option.ext
  intro v
  rw [finish_lookup left,finish_lookup right]
  simp only [order.mem_iff]

theorem request_congr {other : Library N V} (same : lookup before = lookup other) :
    request limit before w = request limit other w := by
  apply Option.ext
  intro task
  have mem : ∀ k, k ∈ before.map Prod.fst ↔ k ∈ other.map Prod.fst :=
    fun k => by rw [named, named, same]
  have unused : w.unused before = w.unused other := by
    cases h : w.name with
    | none => simp [Offer.unused,h]
    | some k =>
      have present : (before.map Prod.fst).contains k = (other.map Prod.fst).contains k := by
        apply Bool.eq_iff_iff.mpr
        simpa only [List.contains_iff_mem] using mem k
      simp only [Offer.unused,h,present]
  simp only [request_iff, same, mem, unused]

theorem prepare_congr {other : Library N V} (same : lookup before = lookup other)
    (rest : List (Offer N V R)) :
    prepare limit before rest = prepare limit other rest := by
  induction rest generalizing before other with
  | nil => rfl
  | cons w rest ih =>
    have next : lookup (w.next before) = lookup (w.next other) := by
      funext k
      have reply := congrFun same k
      cases h : w.name <;> simp only [Offer.next,h,lookup,List.lookup_cons] at * <;> rw [reply]
    rw [prepare,prepare,request_congr same, ih next]

/-- Every permutation of a finite independent batch makes the same
requests in the corresponding order, with exactly the same support. -/
abbrev Packet (N V R : Type) := Offer N V R × Obligation N V

def Apart (x y : Packet N V R) : Prop := Spares x.1 y.1 ∧ Spares y.1 x.1

theorem together {batch : List (Packet N V R)}
    (individual : ∀ e ∈ batch, request limit before e.1 = some e.2)
    (apart : batch.Pairwise Apart) :
    prepare limit before (batch.map Prod.fst) = some (batch.map Prod.snd) := by
  induction batch generalizing before with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp apart
    have later := ih (before := e.1.next before)
      (fun f mem => independent (individual f (List.mem_cons_of_mem _ mem)) (head f mem).1) tail
    rw [List.map_cons, prepare, individual _ List.mem_cons_self]
    simp only [Bind.bind,Option.bind_some,later,List.map_cons]

theorem arrival {batch alternate : List (Packet N V R)}
    (individual : ∀ e ∈ batch, request limit before e.1 = some e.2)
    (apart : batch.Pairwise Apart) (perm : batch.Perm alternate)
    (rest : List (Offer N V R)) :
    prepare limit before (alternate.map Prod.fst ++ rest) =
      (prepare limit (finish before (batch.map Prod.fst)) rest).map (alternate.map Prod.snd ++ ·) := by
  have ready := together individual apart
  have reordered := together (batch := alternate)
    (fun e mem => individual e (perm.mem_iff.mpr mem))
    (apart.perm perm (fun ok => ⟨ok.2,ok.1⟩))
  rw [append reordered, prepare_congr (same_library reordered ready (perm.symm.map Prod.fst))]

namespace Examples

def base : Library Nat Nat := [(0,7)]

/-- Check position one if the support is present. If the short attempt
was cut, a diagnostic first asks whether name one is occupied. -/
def write (key cap : Nat) : Offer Nat Nat Nat where
  origin := base
  name := some key
  statement := key + 10
  visible := key + 20
  mentions := [0]
  plan := .read 0 fun
    | some 7 => .pure (some (.ok [1]))
    | _ => .pure none
  diagnostic := .read 1 fun answer => .pure answer
  cap := cap
  budget := 1

def useBoth : Offer Nat Nat Nat where
  origin := [(2,22),(3,23)]
  name := none
  statement := 44
  visible := 44
  mentions := [2,3]
  plan := .read 2 fun
    | some 22 => .read 3 fun
      | some 23 => .pure (some (.ok [0,1,1]))
      | _ => .pure none
    | _ => .pure none
  diagnostic := .pure none
  cap := 2
  budget := 2

def task (key : Nat) : Obligation Nat Nat := ⟨key + 10,key + 20,[0],[1],base⟩
def joint : Obligation Nat Nat := ⟨44,44,[2,3],[0,1,1],[(2,22),(3,23)]⟩

/-- Two agents can arrive in either order. The dependent check sees
the same two declarations. Scheduling that check too soon fails. -/
theorem interleaving :
    prepare 2 base [write 2 0,write 3 1,useBoth] = some [task 2,task 3,joint] ∧
    prepare 2 base [write 3 1,write 2 0,useBoth] = some [task 3,task 2,joint] ∧
    prepare 2 base [write 3 1,useBoth,write 2 0] = none := ⟨rfl,rfl,rfl⟩

theorem absent_once :
    (write 2 0).reads = [(1,none),(0,some 7)] ∧
    request 2 ((1,9) :: base) (write 2 0) = none ∧
    (write 2 1).reads = [(0,some 7)] ∧
    request 2 ((1,9) :: base) (write 2 1) = some (task 2) := ⟨rfl,rfl,rfl,rfl⟩

theorem controls :
    request 2 [(0,8)] (write 2 1) = none ∧
    request 2 base {write 2 1 with mentions := [0,5]} = none ∧
    request 1 base (write 2 1) = none ∧
    request 2 base {write 2 1 with budget := 0} = none ∧
    prepare 2 base [write 2 0,write 2 1] = none := ⟨rfl,rfl,rfl,rfl,rfl⟩

end Examples

end Mettapedia.Machines.Step.ArticleSchedule
