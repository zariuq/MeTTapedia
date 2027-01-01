module

public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.SharedFilter

/-!
# When a matched expression may be returned as data or run

A row supplies a datum and a program for interpreting it. The client
sees a projection of every answer and the state at delivery. It can
change that state before the next answer. A producer which fails can
still have made a request. Effects of interest belong in the state.

First characterize replacement by data, then ask which dispatch keys
permit a local choice of demand for a whole family of rows. These laws
are for completed visits. Observing an intermediate cut is stronger.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.LocalDemand

open Handler Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.SharedFilter

variable {Q A S V B J K : Type} {R : Q → Type} (h : Host R S) (see : A → V)

/-- Record each projected reply and its incoming world. Always give
the producer back the same world t. -/
def probe (p : Program Q R A) (s t : S) :=
  drive h (fun a u => ([(see a,u)],t)) p s

/-- Only the client's state changes along this observation matter.
Keep the order and multiplicity of the outputs of each visit. -/
theorem replay (p : Program Q R A) (s t : S) (k : V → Visit S B)
    (same : ∀ row ∈ (probe h see p s t).1, (k row.1 row.2).2 = t) :
    drive h (fun a => k (see a)) p s =
      ((probe h see p s t).1.flatMap (fun row => (k row.1 row.2).1), (probe h see p s t).2) := by
  induction p generalizing s with
  | fail => rfl
  | ret a =>
    have step : (k (see a) s).2 = t := same (see a,s) (by simp [probe,drive])
    simp [probe,drive,← step]
  | ask q f ih => exact ih _ _ same
  | choose p q ip iq =>
    have join : probe h see (.choose p q) s t =
        thenVisit (fun u => probe h see p u t) (fun u => probe h see q u t) s := rfl
    rw [join] at same ⊢
    simp only [thenVisit,List.mem_append] at same
    have left := ip s (fun a ha => same a (.inl ha))
    have right := iq (probe h see p s t).2 (fun a ha => same a (.inr ha))
    simp only [drive,thenVisit,left,right,List.flatMap_append]

structure Task (R : Q → Type) (A : Type) where
  data : A
  run : Program Q R A

/-- A local test, quantified over states, independent of client code. -/
def Inert (job : Task R A) (s : S) :=
  ∀ t, probe h see job.run s t = ([(see job.data,s)],t)

theorem data_iff (job : Task R A) (s : S) :
    Inert h see job s ↔ ∀ (Z : Type) (k : V → Visit S Z),
      drive h (fun a => k (see a)) job.run s = k (see job.data) s := by
  constructor
  · intro test Z k
    let t := (k (see job.data) s).2
    rw [replay h see job.run s t k, test t]
    · simp [t]
    · simp [test t,t]
  · intro all t
    exact all (V × S) (fun v u => ([(v,u)],t))

theorem forget {W : Type} (project : V → W) {job : Task R A} {s : S}
    (ok : Inert h see job s) : Inert h (project ∘ see) job s :=
  (data_iff _ _ _ _).mpr fun Z k => (data_iff h see job s).mp ok Z (k ∘ project)

inductive Use where
  | data
  | eval
  deriving DecidableEq

def openWith (job : Task R A) : Use → Program Q R A
  | .data => .ret job.data
  | .eval => job.run

/-- A dispatch decision can differ from the requested one exactly
at the points where this client interface cannot see the difference. -/
theorem switch_iff (job : Task R A) (s : S) (want use : Use) :
    (∀ (Z : Type) (k : V → Visit S Z),
      drive h (fun a => k (see a)) (openWith job want) s =
        drive h (fun a => k (see a)) (openWith job use) s) ↔
      want = use ∨ Inert h see job s := by
  cases want <;> cases use <;> simp [openWith,drive,data_iff,eq_comm]

variable (tasks : J → Task R A) (want : J → Use) (key : J → K)

/-- Each request j can include its lexical environment and the local
type of the result position. A cache or compiled slot sees only key j. -/
def Serves (choose : K → Use) :=
  ∀ j s (Z : Type) (k : V → Visit S Z),
    drive h (fun a => k (see a)) (openWith (tasks j) (want j)) s =
    drive h (fun a => k (see a)) (openWith (tasks j) (choose (key j))) s

/-- A request needs evaluation at this interface if data would be
observable as a change in some world. The common decision must work
in all worlds. This is a specification, not a decision procedure. -/
def Needs (j : J) :=
  want j = .eval ∧ ¬ ∀ s, Inert h see (tasks j) s

noncomputable def least (x : K) : Use := by
  classical
  exact if ∃ j, key j = x ∧ Needs h see tasks want j then .eval else .data

theorem least_eval (x : K) :
    least h see tasks want key x = .eval ↔ ∃ j, key j = x ∧ Needs h see tasks want j := by
  classical
  simp [least]

theorem mandatory (choose : K → Use) (ok : Serves h see tasks want key choose)
    (j : J) (required : Needs h see tasks want j) : choose (key j) = .eval := by
  by_contra no
  apply required.2
  intro s
  exact ((switch_iff h see _ _ _ _).mp (ok j s)).resolve_left
    (by rw [required.1]; exact Ne.symm no)

theorem least_serves
    (separates : ∀ i j, key i = key j → want i ≠ want j →
        (∀ s, Inert h see (tasks i) s) ∨ ∀ t, Inert h see (tasks j) t) :
    Serves h see tasks want key (least h see tasks want key) := by
  classical
  intro i s
  apply (switch_iff h see _ _ _ _).mpr
  by_cases quiet : ∀ t, Inert h see (tasks i) t
  · exact .inr (quiet s)
  left
  cases policy : want i with
  | eval => exact ((least_eval _ _ _ _ _ _).mpr ⟨i,rfl,policy,quiet⟩).symm
  | data =>
    by_contra diff
    have e : least h see tasks want key (key i) = .eval := by
      cases hi : least h see tasks want key (key i) <;> simp [hi] at diff ⊢
    obtain ⟨j,same,eval,loud⟩ := (least_eval _ _ _ _ _ _).mp e
    exact loud ((separates i j same.symm (by rw [eval,policy]; decide)).resolve_left quiet)

/-- Exactly which requests need different entries? The same code can
serve two demands except where both requests expose a real difference. -/
theorem key_iff :
    (∃ choose, Serves h see tasks want key choose) ↔
      ∀ i j, key i = key j → want i ≠ want j →
        (∀ s, Inert h see (tasks i) s) ∨ ∀ t, Inert h see (tasks j) t := by
  classical
  constructor
  · rintro ⟨choose,ok⟩ i j same different
    have forced (r) (no : want r ≠ choose (key r)) (s : S) :=
      ((switch_iff h see _ s _ _).mp (ok r s)).resolve_left no
    by_cases hit : want i = choose (key i)
    · exact .inr (forced j (by rw [← same,← hit]; exact Ne.symm different))
    · exact .inl (forced i hit)
  · exact fun sep => ⟨_,least_serves h see tasks want key sep⟩

/-- Charge an externally supplied incremental price per forced call.
Include preparation and dispatch separately when comparing policies.
The list counts occurrences, including repeated identical requests. -/
def cost (price : J → Nat) (use : J → Use) (xs : List J) :=
  (xs.map fun i => if use i = .eval then price i else 0).sum

theorem minimal (price : J → Nat) (xs : List J) (choose : K → Use)
    (ok : Serves h see tasks want key choose) :
    cost price (least h see tasks want key ∘ key) xs ≤ cost price (choose ∘ key) xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons i xs ih =>
    simp only [cost,List.map_cons,List.sum_cons,Function.comp_apply] at ih ⊢
    apply Nat.add_le_add _ ih
    by_cases run : least h see tasks want key (key i) = .eval
    · obtain ⟨j,same,why⟩ := (least_eval _ _ _ _ _ _).mp run
      have forced := mandatory h see tasks want key choose ok j why
      rw [same] at forced
      simp [run,forced]
    · simp [run]

/-- With one decision per request, only genuinely required calls
remain. A coarser key can force otherwise avoidable work. -/
noncomputable def extra (price : J → Nat) (xs : List J) :=
  cost price (least h see tasks want key ∘ key)
    (xs.filter fun j => least h see tasks want id j == .data)

theorem tax (price : J → Nat) (xs : List J) :
    cost price (least h see tasks want key ∘ key) xs =
      cost price (least h see tasks want id) xs + extra h see tasks want key price xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    cases solo : least h see tasks want id i with
    | data =>
      simp only [cost,extra,List.filter_cons,solo,Function.comp_apply,List.map_cons,
        List.sum_cons] at ih ⊢
      simp [ih, Nat.add_left_comm]
    | eval =>
      obtain ⟨j,same,why⟩ := (least_eval _ _ _ _ _ _).mp solo
      change j = i at same
      subst j
      have together := (least_eval h see tasks want key (key i)).mpr ⟨i,rfl,why⟩
      simp only [cost,extra,List.filter_cons,solo,Function.comp_apply,List.map_cons,
        List.sum_cons] at ih ⊢
      simp [ih,together,Nat.add_assoc]

/-- Refinement earns its added dispatch cost exactly at this threshold. -/
theorem cheaper_iff (price : J → Nat) (xs : List J) (overhead : Nat) :
    overhead + cost price (least h see tasks want id) xs <
        cost price (least h see tasks want key ∘ key) xs ↔
      overhead < extra h see tasks want key price xs := by
  rw [tax h see tasks want key price xs]
  omega


section Finite

variable [DecidableEq S] [DecidableEq V] [DecidableEq K]

/-- Search for a client which could distinguish running a particular
row from returning it. No completeness assumption is needed to use
a found distinction. -/
def detect (worlds : List S) (job : Task R A) : Bool :=
  worlds.any fun s => worlds.any fun t =>
    decide (probe h see job.run s t ≠ ([(see job.data,s)],t))

theorem detected (worlds : List S) (job : Task R A) (hit : detect h see worlds job) :
    ¬ ∀ s, Inert h see job s := by
  obtain ⟨s,_,seen⟩ := List.any_eq_true.mp hit
  obtain ⟨t,_,diff⟩ := List.any_eq_true.mp seen
  exact fun valid => of_decide_eq_true diff (valid s t)

/-- For a finite signature and complete state space this computes
the least choice. As with least, a key collision between incompatible
requests still has to be ruled out before using the choice. -/
def compile (rows : List J) (worlds : List S) (x : K) : Use :=
  if rows.any (fun j => decide (key j = x ∧ want j = .eval) &&
      detect h see worlds (tasks j)) then .eval else .data

theorem finite_least (rows : List J) (worlds : List S)
    (enumerated : ∀ j, j ∈ rows) (covered : ∀ s, s ∈ worlds) :
    compile h see tasks want key rows worlds = least h see tasks want key := by
  funext x
  have found : compile h see tasks want key rows worlds x = .eval ↔
      least h see tasks want key x = .eval := by
    rw [least_eval]
    simp only [compile,ite_eq_left_iff,reduceCtorEq,imp_false,not_not,
      List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨j,_,⟨same,yes⟩,diff⟩
      exact ⟨j,same,yes,detected h see worlds _ diff⟩
    · rintro ⟨j,same,yes,diff⟩
      obtain ⟨s,bad⟩ := not_forall.mp diff
      obtain ⟨t,hit⟩ := not_forall.mp bad
      exact ⟨j,enumerated j,⟨same,yes⟩,List.any_eq_true.mpr ⟨s,covered s,
        List.any_eq_true.mpr ⟨t,covered t,decide_eq_true hit⟩⟩⟩
  cases a : compile h see tasks want key rows worlds x <;>
    cases b : least h see tasks want key x <;> simp [a,b] at found ⊢

/-- The computed policy is valid and cheapest among all policies
with this key whenever any such policy is valid. -/
theorem finite_best (rows : List J) (worlds : List S)
    (enumerated : ∀ j, j ∈ rows) (covered : ∀ s, s ∈ worlds)
    (choose : K → Use) (ok : Serves h see tasks want key choose)
    (price : J → Nat) (xs : List J) :
    let table := compile h see tasks want key rows worlds
    Serves h see tasks want key table ∧ cost price (table ∘ key) xs ≤ cost price (choose ∘ key) xs := by
  rw [finite_least _ _ _ _ _ _ _ enumerated covered]
  exact ⟨least_serves h see tasks want key ((key_iff _ _ _ _ _).mp ⟨choose,ok⟩),
         minimal h see tasks want key price xs choose ok⟩

end Finite

/-- Use a mode selected by the local key after each actual match.
The client can write, branch or decline to produce any answer. -/
theorem on_matches (choose : K → Use) (ok : Serves h see tasks want key choose)
    (rows : Program Q R J) (s : S) (k : V → Visit S B) :
    drive h (fun a => k (see a))
        (continueWith (fun j => openWith (tasks j) (want j)) rows) s =
    drive h (fun a => k (see a))
        (continueWith (fun j => openWith (tasks j) (choose (key j))) rows) s := by
  rw [drive_bind,drive_bind]
  exact Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.SharedFilter.replace h _ _ _ _ (fun _ j t _ => ok j t B k)

/-- A client allowed to stop and resume may use a different number
of visits in the two runs. This states equality on draining the rest,
including the already delivered prefix. It makes no claim that the
prefix available at an intermediate deadline has the same length. -/
theorem resumed (choose : K → Use) (ok : Serves h see tasks want key choose)
    (rows : Program Q R J) (s : S) (k : V → Visit S B) (m n : Nat) :
    let start := fun policy : J → Use =>
      (⟨[continueWith (fun j => openWith (tasks j) (policy j)) rows],s,[]⟩ : Cursor R A S B)
    let out := fun a => k (see a)
    complete h out (resume h out m (start want)) =
      complete h out (resume h out n (start (choose ∘ key))) := by
  dsimp only
  rw [interrupt,interrupt]
  simp only [complete,drain,thenVisit,List.nil_append,List.append_nil,Function.comp_apply,
    on_matches h see tasks want key choose ok rows s k]

namespace Controls

/-- Two bases for one answer. A relied-on source names the assumption.
Only the checked branch contains a witness of the actual claim. -/
inductive Basis (P : A → Type) (a : A) where
  | relied (source : String)
  | checked (evidence : P a)

abbrev Answer (P : A → Type) := Σ a, Basis P a

def knows {P : A → Type} : Answer P → Bool
  | ⟨_,.relied _⟩ => false
  | ⟨_,.checked _⟩ => true

def audit (P : A → Type) (a : A) (proof : P a) : Task R (Answer P) :=
  ⟨⟨a,.relied "provider"⟩,.ret ⟨a,.checked proof⟩⟩

theorem same_value (P : A → Type) (a : A) (proof : P a) (s : S) :
    Inert h Sigma.fst (audit P a proof) s ∧ ¬ Inert h knows (audit P a proof) s := by
  refine ⟨fun _ => rfl, fun no => ?_⟩
  have mismatch := no s
  simp [probe,audit,drive,knows] at mismatch

inductive Request where
  | read
  | write

def Response : Request → Type
  | .read => Bool
  | .write => Nat

def service : Host Response Nat
  | .read, s => (decide (s > 0),s)
  | .write, s => (s,s+1)

def write : Task Response Nat := ⟨7,.ask .write (fun _ => .ret 7)⟩
def look : Task Response Nat := ⟨7,.ask .read (fun _ => .ret 7)⟩
def twice : Task Response Nat := ⟨7,.choose (.ret 7) (.ret 7)⟩

theorem effect_and_count (s : Nat) :
    ¬ Inert service id write s ∧ ¬ Inert service id twice s := by
  constructor <;> intro ok <;> have wrong := ok s <;>
    simp [write,twice,probe,drive,service,thenVisit] at wrong

/-- A change to the context of use can force a different mode even
for two occurrences of identical syntax in the same store. -/
theorem coarse_key_fails :
    ¬ ∃ choose, Serves service id (fun _ : Use => write) id
        (fun _ => write.data) choose := by
  intro serves
  have required := (key_iff _ _ _ _ _).mp serves .data .eval rfl (by decide)
  rcases required with yes | yes <;> exact (effect_and_count 0).1 (yes 0)

/-- A silent read preserves all completed answers. A one-turn
reader distinguishes it from just passing back the datum. -/
theorem deadline (s : Nat) :
    Inert service id look s ∧
    (step service output (⟨[look.run],s,[]⟩ : Cursor Response Nat Nat Nat)).sent = [] ∧
    (step service output (⟨[.ret look.data],s,[]⟩ : Cursor Response Nat Nat Nat)).sent = [7] :=
  ⟨fun _ => rfl,rfl,rfl⟩

/-- A reader and a writer can both deliver 7. A payer who sees
the bit in the store must run the writer. Remembering only the
common datum therefore incurs the cost of the reader as well. -/
def bit : Host Response Bool
  | .read, b => (b,b)
  | .write, b => ((if b then 1 else 0 : Nat),false)

def jobs : Bool → Task Response Nat
  | false => look
  | true => write

theorem finite_bill :
    let rows := [false,true]
    let price := fun b : Bool => if b then 5 else 2
    let requests := [false,true,false]
    let dataKey := fun j => (jobs j).data
    let forced := fun _ : Bool => Use.eval
    let coarse := compile bit id jobs forced dataKey rows rows
    let fine := compile bit id jobs forced id rows rows
    Serves bit id jobs forced dataKey coarse ∧ Serves bit id jobs forced id fine ∧
      cost price (coarse ∘ dataKey) requests = 9 ∧ cost price fine requests = 5 := by
  intro rows price requests dataKey forced coarse fine
  have covers (b : Bool) : b ∈ rows := by cases b <;> simp [rows]
  have ok {K : Type} (key : Bool → K) : Serves bit id jobs forced key (fun _ => .eval) :=
    fun _ _ _ _ => rfl
  refine ⟨(finite_best _ _ _ _ _ rows rows covers covers _ (ok dataKey) price requests).1,
          (finite_best _ _ _ _ _ rows rows covers covers _ (ok id) price requests).1, ?_⟩
  clear covers ok
  decide +revert

/-- An empty tail can undo the client's write. Testing the entry
state alone misses this change when the bit starts clear. -/
def rollback : Task Response Nat :=
  ⟨7,.choose (.ret 7) (.ask .write (fun _ => .fail))⟩

theorem sample_misses :
    detect bit id [false] rollback = false ∧
    probe bit id rollback.run false true = ([(7,false)],false) ∧
    ¬ Inert bit id rollback false := by
  refine ⟨rfl,rfl,fun ok => ?_⟩
  have diff := ok true
  simp [probe,rollback,drive,thenVisit,bit] at diff

end Controls

end Mettapedia.Languages.MeTTa.Relay.LocalDemand
