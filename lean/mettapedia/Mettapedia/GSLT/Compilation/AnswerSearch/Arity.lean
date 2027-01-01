module

public import Mettapedia.GSLT.Compilation.AnswerSearch.Equations
public import Mettapedia.GSLT.Compilation.AnswerSearch.Specialization
public import Mettapedia.GSLT.Compilation.AnswerSearch.DataBoundary
public import Mathlib.Data.List.Dedup

/-!
# Specializing dynamic application after a supplied argument prefix

An arity fact is an occurrence. Every exact witness enters the call
relation, but a larger arity supplies at most one waiting value. An
undeclared name makes data. Excess arguments at a declared name have
no derivation in this fragment of Expressions.

The residual table remembers whether the head was declared before
discarding slots below the known prefix. The observation theorem
characterizes exactly which facts matter to all continuations of a
dynamic application. Arguments here are already values. In particular
saving an argument must not run it a second time.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.Arity

universe u v w
variable {H : Type u} {V : Type v} {W : Type w}

/-- The two inductive list tests, in executable form. -/
def exactSize : List V → Nat → Bool
  | [], 0 => true
  | _ :: xs, n+1 => exactSize xs n
  | _, _ => false

def fewer : List V → Nat → Bool
  | [], _+1 => true
  | _ :: xs, n+1 => fewer xs n
  | _, _ => false

theorem exactSize_iff (xs : List V) (n : Nat) :
    exactSize xs n = true ↔ xs.length = n := by
  induction xs generalizing n with
  | nil => cases n <;> simp [exactSize]
  | cons _ xs ih => cases n <;> simp [exactSize, ih]

theorem fewer_iff (xs : List V) (n : Nat) :
    fewer xs n = true ↔ xs.length < n := by
  induction xs generalizing n with
  | nil => cases n <;> simp [fewer]
  | cons _ xs ih => cases n <;> simp [fewer, ih]

/-- These are alternatives at the application site, before the body of
any selected function is evaluated. -/
inductive Action where
  | invoke
  | wait
  | data
  deriving DecidableEq, Repr

/-- A direct reading of callable, once-awaits and non-function data.
Exact application has priority even if the body later has no answers. -/
def dispatch (arities : List Nat) (xs : List V) : List Action :=
  let hits := arities.filter (exactSize xs)
  if hits.isEmpty then
    if arities.any (fewer xs) then [.wait]
    else if arities.isEmpty then [.data] else []
  else List.replicate hits.length .invoke

private theorem matching_count (arities : List Nat) (xs : List V) :
    (arities.filter (exactSize xs)).length = arities.count xs.length := by
  rw [List.count_eq_length_filter]
  have e : exactSize xs = fun n => n == xs.length := by
    funext n
    exact Bool.eq_iff_iff.mpr ((exactSize_iff xs n).trans (eq_comm.trans beq_iff_eq.symm))
  rw [e]

theorem dispatch_eq (arities : List Nat) (xs : List V) :
    dispatch arities xs =
      if arities.count xs.length = 0 then
        if arities.any (fewer xs) then [.wait]
        else if arities = [] then [.data] else []
      else List.replicate (arities.count xs.length) .invoke := by
  simp only [dispatch, ← matching_count, List.length_eq_zero_iff, List.isEmpty_iff]

theorem invoke_count (arities : List Nat) (xs : List V) :
    (dispatch arities xs).count .invoke = arities.count xs.length := by
  rw [dispatch_eq]
  split
  · rename_i h
    split
    · simp [h]
    · split <;> simp [h]
  · exact List.count_replicate_self

theorem data_iff (arities : List Nat) (xs : List V) :
    Action.data ∈ dispatch arities xs ↔ arities = [] := by
  cases arities with
  | nil => simp [dispatch]
  | cons n ns =>
    rw [dispatch_eq]
    split <;> simp [List.mem_replicate]

theorem wait_iff (arities : List Nat) (xs : List V) :
    dispatch arities xs = [.wait] ↔
      xs.length ∉ arities ∧ ∃ n ∈ arities, xs.length < n := by
  rw [dispatch_eq]
  split
  · rename_i h
    simp only [List.count_eq_zero] at h
    by_cases bigger : arities.any (fewer xs) = true
    · simp [bigger, h, show ∃ n ∈ arities, xs.length < n from by
        simpa [List.any_eq_true, fewer_iff] using bigger]
    · have none : ¬∃ n ∈ arities, xs.length < n := by
        simpa [List.any_eq_true, fewer_iff] using bigger
      rw [ite_eq_right bigger]
      simp only [none, and_false]
      split <;> simp
  · rename_i h
    have mem : xs.length ∈ arities := List.count_pos_iff.mp (Nat.pos_of_ne_zero h)
    have impossible : List.replicate (arities.count xs.length) Action.invoke ≠ [.wait] := by
      intro eq
      have count := congrArg (List.count Action.invoke) eq
      simp at count
      exact h count
    simp [mem, impossible]

theorem excess_iff (arities : List Nat) (xs : List V) :
    dispatch arities xs = [] ↔ arities ≠ [] ∧ ∀ n ∈ arities, n < xs.length := by
  constructor
  · intro empty
    have known : arities ≠ [] := fun eq => by
      have mem := (data_iff arities xs).mpr eq
      simp [empty] at mem
    have miss : xs.length ∉ arities := List.count_eq_zero.mp (by
      rw [← invoke_count arities xs, empty]
      rfl)
    refine ⟨known, ?_⟩
    intro n occ
    rcases lt_trichotomy n xs.length with h | h | h
    · exact h
    · exact (miss (h ▸ occ)).elim
    · have waiting := (wait_iff arities xs).mpr ⟨miss, n, occ, h⟩
      simp [empty] at waiting
  · rintro ⟨known, small⟩
    have miss : xs.length ∉ arities := fun h => (Nat.lt_irrefl _) (small _ h)
    have none : ¬ arities.any (fewer xs) = true := by
      rw [List.any_eq_true]
      rintro ⟨n,occ,h⟩
      exact (small n occ).not_gt ((fewer_iff xs n).mp h)
    simp [dispatch_eq, List.count_eq_zero.mpr miss, none, known]

/-! ## Building the residual table -/

/-- Increment a bin, inserting zeroes only up to the largest declaration. -/
def bump : Nat → List Nat → List Nat
  | 0, [] => [1]
  | 0, c :: cs => (c+1) :: cs
  | n+1, [] => 0 :: bump n []
  | n+1, c :: cs => c :: bump n cs

def bins (arities : List Nat) := arities.foldr bump []

private theorem bump_slot (n : Nat) (cs : List Nat) (k : Nat) :
    (bump n cs)[k]?.getD 0 = cs[k]?.getD 0 + if n == k then 1 else 0 := by
  induction n generalizing cs k with
  | zero => cases cs <;> cases k <;> simp [bump]
  | succ n ih =>
    cases cs <;> cases k <;> simp [bump, ih]

theorem slot_count (arities : List Nat) (k : Nat) :
    (bins arities)[k]?.getD 0 = arities.count k := by
  induction arities with
  | nil => rfl
  | cons n ns ih =>
    change (bump n (bins ns))[k]?.getD 0 = _
    rw [bump_slot, ih, List.count_cons]

private theorem bump_length (n : Nat) (cs : List Nat) :
    (bump n cs).length = max (n+1) cs.length := by
  induction n generalizing cs with
  | zero => cases cs <;> simp [bump]
  | succ n ih =>
    cases cs <;> simp only [bump, List.length_cons, List.length_nil, ih] <;> omega

theorem has_larger (arities : List Nat) (k : Nat) :
    k+1 < (bins arities).length ↔ ∃ n ∈ arities, k < n := by
  induction arities with
  | nil => simp [bins]
  | cons n ns ih =>
    change k+1 < (bump n (bins ns)).length ↔ _
    rw [bump_length]
    simp [lt_max_iff, ih]

/-- A missing head and a head whose arities were all too small both have
no slots left. Only the former is data. -/
structure Entry (V : Type v) where
  absent : Bool
  saved : List V
  slots : List Nat

/-- The two clauses joining a partial application's saved values to its
new arguments. The right input is passed through at the empty left list. -/
inductive Joined : List V → List V → List V → Prop where
  | nil (ys) : Joined [] ys ys
  | cons {xs ys zs} (x) : Joined xs ys zs → Joined (x :: xs) ys (x :: zs)

theorem joined_iff (xs ys zs : List V) : Joined xs ys zs ↔ zs = xs ++ ys := by
  constructor
  · intro h
    induction h <;> simp_all
  · rintro rfl
    induction xs with
    | nil => exact .nil _
    | cons x _ ih => exact .cons x ih

def prepare (arities : List Nat) (saved : List V) : Entry V :=
  ⟨arities.isEmpty, saved, (bins arities).drop saved.length⟩

def Entry.supply (e : Entry V) (more : List V) : Entry V :=
  ⟨e.absent, e.saved ++ more, e.slots.drop more.length⟩

/-- A saved application receives the new operands on the right, exactly once. -/
theorem supply_prepare (arities : List Nat) (saved more : List V) :
    (prepare arities saved).supply more = prepare arities (saved ++ more) := by
  simp [Entry.supply, prepare]

theorem Entry.supply_assoc (e : Entry V) (ys zs : List V) :
    (e.supply ys).supply zs = e.supply (ys ++ zs) := by
  simp [supply]

def Entry.actions (e : Entry V) : List Action :=
  let hits := e.slots.head?.getD 0
  if hits = 0 then
    if 1 < e.slots.length then [.wait]
    else if e.absent then [.data] else []
  else List.replicate hits .invoke

theorem prepare_correct (arities : List Nat) (xs : List V) :
    (prepare arities xs).actions = dispatch arities xs := by
  have bigger : 1 < (bins arities).length - xs.length ↔
      arities.any (fewer xs) = true := by
    rw [List.any_eq_true]
    simp only [fewer_iff, ← has_larger]
    omega
  simp only [Entry.actions, prepare, List.head?_drop, slot_count, List.length_drop,
    bigger, List.isEmpty_iff, dispatch_eq]

theorem resume (arities : List Nat) (saved more : List V) :
    ((prepare arities saved).supply more).actions = dispatch arities (saved ++ more) := by
  rw [supply_prepare, prepare_correct]

theorem supply_iff (as : List Nat) (xs ys zs : List V) (plan : List Action) :
    Joined xs ys zs ∧ dispatch as zs = plan ↔
      ((prepare as xs).supply ys).saved = zs ∧ ((prepare as xs).supply ys).actions = plan := by
  rw [joined_iff, resume]
  change _ ↔ xs ++ ys = zs ∧ _
  constructor
  · rintro ⟨rfl,h⟩
    exact ⟨rfl,h⟩
  · rintro ⟨e,h⟩
    exact ⟨e.symm, e ▸ h⟩

/-! ## Exactly the observations needed at an application boundary -/

/-- Revealing all applications of a prefix cannot distinguish arities
strictly below it, except for the distinction between absent and present. -/
structure Compatible (k : Nat) (as bs : List Nat) : Prop where
  absent : as = [] ↔ bs = []
  slots : ∀ n, k ≤ n → as.count n = bs.count n

/-- Combining modules adds the occurrences declared by each. -/
theorem Compatible.append {k : Nat} {as bs cs ds : List Nat}
    (left : Compatible k as bs) (right : Compatible k cs ds) :
    Compatible k (as ++ cs) (bs ++ ds) := by
  refine ⟨by simp [left.absent, right.absent], ?_⟩
  intro n hn
  rw [List.count_append, List.count_append, left.slots n hn, right.slots n hn]

theorem compatible_zero (as bs : List Nat) :
    Compatible 0 as bs ↔ as.Perm bs := by
  constructor
  · intro h
    exact List.perm_iff_count.mpr fun n => h.slots n (Nat.zero_le _)
  · intro h
    refine ⟨?_, fun n _ => List.perm_iff_count.mp h n⟩
    rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff, h.length_eq]

theorem Compatible.dispatch_eq {k : Nat} {as bs : List Nat} (h : Compatible k as bs)
    (xs : List V) (size : k ≤ xs.length) :
    dispatch as xs = dispatch bs xs := by
  have bigger : as.any (fewer xs) = bs.any (fewer xs) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, fewer_iff]
    apply exists_congr
    intro n
    by_cases large : xs.length < n
    · rw [← List.count_pos_iff, ← List.count_pos_iff, h.slots n (size.trans large.le)]
    · simp [large]
  simp only [Arity.dispatch_eq, bigger, h.slots _ size, h.absent]

private theorem detect {as bs : List Nat} (seed : V) (saved : List V)
    (same : ∀ more, (dispatch as (saved ++ more)).Perm (dispatch bs (saved ++ more))) :
    Compatible saved.length as bs := by
  constructor
  · exact (data_iff as (saved ++ [])).symm.trans
      ((same []).mem_iff.trans (data_iff bs (saved ++ [])))
  · intro n hn
    have facts := List.perm_iff_count.mp (same (List.replicate (n - saved.length) seed)) .invoke
    simpa only [invoke_count, List.length_append, List.length_replicate, Nat.add_sub_of_le hn]
      using facts

/-- A body receives the actual name and all saved and newly supplied
values. It can itself make recursive calls or yield multiple results. -/
abbrev Body (H : Type u) (V : Type v) (W : Type w) :=
  H → List V → Action → Code (H × List V) W

def emit {Q : Type u} (k : Action → Code Q W) : List Action → Code Q W
  | [] => .empty
  | a :: rest => .superpose (k a) (emit k rest)

def direct (table : H → List Nat) (saved : H → List V) (body : Body H V W) :
    Equations (H × List V) W
  | (f, more) =>
    let xs := saved f ++ more
    emit (body f xs) (dispatch (table f) xs)

def indexed (cache : H → Entry V) (body : Body H V W) : Equations (H × List V) W
  | (f, more) =>
    let e := (cache f).supply more
    emit (body f e.saved) e.actions

def specialize (table : H → List Nat) (saved : H → List V) : H → Entry V :=
  fun f => prepare (table f) (saved f)

theorem index_correct (table : H → List Nat) (saved : H → List V) (body : Body H V W) :
    indexed (specialize table saved) body = direct table saved body := by
  funext ⟨f, more⟩
  simp only [indexed, specialize, supply_prepare, prepare_correct, direct]
  rfl

/-- Sufficiency holds before observations are projected to bags. Hence
the order, interruptions and occurrences seen by a recursive client,
including one using first success, agree as well. -/
theorem replace {as bs : H → List Nat} {saved : H → List V}
    (h : ∀ f, Compatible (saved f).length (as f) (bs f)) (body : Body H V W) :
    direct as saved body = indexed (specialize bs saved) body := by
  rw [index_correct]
  funext ⟨f, more⟩
  simp only [direct, (h f).dispatch_eq (saved f ++ more) (by simp)]

private theorem inspect_done {Q : Type u} (ρ : Replies Q Action) (xs ys : List Action) :
    (emit Code.quote xs).eval .written ρ (.done ys) ↔ ys = xs := by
  induction xs generalizing ys with
  | nil => simp [emit, Code.eval, Search.start, Search.exactList]
  | cons x xs ih =>
    simp [emit, Code.eval, Search.choice, Search.append, Search.start, Search.exactList, ih]

private theorem inspect_returns (as : H → List Nat) (saved : H → List V)
    (f : H) (more : List V) (b : Multiset Action) :
    (direct as saved (fun _ _ => Code.quote)).Returns .written (f,more) b ↔
      (dispatch (as f) (saved f ++ more) : Multiset Action) = b := by
  rw [Equations.Returns, Equations.unfold_at]
  simp [Search.ends, direct, inspect_done]

/-- Sharpness needs just one available operand to test each remaining
length. The detecting body returns the branch it was asked to execute.
There is no claim of necessity for a *fixed* body that hides outcomes. -/
theorem replace_iff (as bs : H → List Nat) (saved : H → List V) (seed : V) :
    (∀ (body : Body H V Action) q b,
      (direct as saved body).Returns .written q b ↔
      (indexed (specialize bs saved) body).Returns .written q b) ↔
    ∀ f, Compatible (saved f).length (as f) (bs f) := by
  constructor
  · intro same f
    apply detect seed
    intro more
    have h := same (fun _ _ => Code.quote) (f,more)
      (dispatch (bs f) (saved f ++ more))
    rw [index_correct, inspect_returns, inspect_returns] at h
    exact Multiset.coe_eq_coe.mp (h.mpr rfl)
  · intro h body q b
    rw [replace h body]

/-- Before any operands have been supplied, equality of all dispatch
observations is exactly equality of the arity bag at each name. -/
theorem dynamic_iff (as bs : H → List Nat) (seed : V) :
    (∀ (body : Body H V Action) q b,
      (direct as (fun _ => []) body).Returns .written q b ↔
      (indexed (specialize bs (fun _ => [])) body).Returns .written q b) ↔
    ∀ f, (as f).Perm (bs f) := by
  rw [replace_iff _ _ _ seed]
  exact forall_congr' fun f => compatible_zero _ _

/-! ## Authored PeTTa heads

The arity interface of ordinary program equations contains one declaration
per distinct number of operands. This is different from the list of
equations. Matching the latter retains all duplicate bodies.
-/

namespace PeTTa

open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
open SpaceSemantics (Program)
open CompletedEquations

def recorded (p : Program) (f : String) : List Nat := (Eval.arities p f).dedup

def selected (p : Program) (f : String) (saved more : List Atom) : List Action :=
  ((prepare (recorded p f) saved).supply more).actions

theorem exact_iff (p : Program) (f : String) (saved more : List Atom) :
    selected p f saved more = [.invoke] ↔
      (saved ++ more).length ∈ Eval.arities p f := by
  rw [selected, resume]
  constructor
  · intro eq
    have count := invoke_count (recorded p f) (saved ++ more)
    rw [eq, recorded] at count
    exact List.mem_dedup.mp (List.count_pos_iff.mp (by rw [← count]; decide))
  · intro hit
    rw [dispatch_eq, recorded, List.count_dedup, ite_eq_left hit]
    rfl

variable {p : Program} {f : String} {saved more : List Atom}

/-- Once arity selects a call, the full program still checks every
operand pattern. In particular an exact call can give no answers. -/
theorem exact_call (hit : selected p f saved more = [.invoke])
    (plain : DeclarativeSpec.controlForm
      (.expression (.symbol f :: supplyAll p f 0 (saved ++ more))) = false)
    (user : StdLib.known f = false) (quiet : Eval.ioHead f = false)
    (w z : World) (out : Answers) :
    Completes p (call p f (saved ++ more)) w out z ↔
      Batch p ((Specialization.candidates p f saved).filterMap (Specialization.applyRow more))
        w out z :=
  Specialization.specialize ⟨plain,user,quiet,(exact_iff p f saved more).mp hit⟩

theorem waiting (hit : selected p f saved more = [.wait]) :
    Eval.application p f (saved ++ more) = .returned [Eval.partialValue f (saved ++ more)] := by
  rw [selected, resume, wait_iff, recorded] at hit
  obtain ⟨miss,n,occ,large⟩ := hit
  have absent := mt List.mem_dedup.mpr miss
  have later : ¬ (Eval.arities p f).all (· < (saved ++ more).length) = true := by
    intro done
    have small := List.all_eq_true.mp done n (List.mem_dedup.mp occ)
    exact large.not_gt (of_decide_eq_true small)
  rw [Eval.application_classified, ite_eq_right absent]
  apply ite_eq_right
  intro fault
  rw [Bool.and_eq_true] at fault
  exact later fault.1

/-- The value-only module has no answer in this case. The PeTTa control
has a distinct fault, which a surrounding handler could observe. -/
theorem excess (hit : selected p f saved more = []) :
    Eval.application p f (saved ++ more) =
      .fault (.overApplication f (Eval.knownArities p f) (saved ++ more).length) := by
  rw [selected, resume, excess_iff, recorded] at hit
  obtain ⟨known,small⟩ := hit
  have present : Eval.arities p f ≠ [] := fun eq => known (by simp [eq])
  have miss : (saved ++ more).length ∉ Eval.arities p f :=
    fun h => (Nat.lt_irrefl _) (small _ (List.mem_dedup.mpr h))
  have all : (Eval.arities p f).all (· < (saved ++ more).length) = true :=
    List.all_eq_true.mpr fun n h => decide_eq_true (small n (List.mem_dedup.mpr h))
  rw [Eval.application_classified, ite_eq_right miss]
  apply ite_eq_left
  rw [all]
  simp [present]

/-- The data branch is safe at an ordinary head when no equation owns
the name and no other evaluator or I/O operation owns it either. -/
theorem inert (hit : Action.data ∈ selected p f saved more)
    {env : Subst} {syntaxList : List Atom}
    (plain : DeclarativeSpec.controlForm (.expression (.symbol f :: syntaxList)) = false)
    (user : StdLib.known f = false) (quiet : Eval.ioHead f = false)
    (args : DataBoundary.Components p env syntaxList (saved ++ more)) :
    Yields p (.evaluate env (.expression (.symbol f :: syntaxList)))
      [.expression (.symbol f :: (saved ++ more))] := by
  rw [selected, resume, data_iff, recorded] at hit
  have absent : p.equations.any (·.head == f) = false := by
    by_contra no
    obtain ⟨row,occ,head⟩ := List.any_eq_true.mp (Bool.eq_true_of_not_eq_false no)
    have mem : row.arguments.length ∈ (Eval.arities p f).dedup :=
      List.mem_dedup.mpr (List.mem_map.mpr ⟨row, List.mem_filter.mpr ⟨occ, head⟩, rfl⟩)
    simp [hit] at mem
  exact DataBoundary.data ⟨plain, by simp [user,quiet,absent]⟩ args

end PeTTa

namespace Controls

/-- The zero-length suffix alone cannot distinguish data from excess. -/
theorem missing_head :
    (prepare [] [true]).slots = (prepare [0] [true]).slots ∧
    (prepare [] [true]).actions = [.data] ∧ (prepare [0] [true]).actions = [] ∧
    (prepare [2] [true]).actions = [.wait] := by decide

/-- Two exact declarations preserve both occurrences, whereas any number
of larger declarations yields just one waiting result. -/
theorem repeated :
    dispatch [1,1,3] [true] = [.invoke,.invoke] ∧
    dispatch [1,3] [true] = [.invoke] ∧
    dispatch [1,1,3] ([] : List Bool) = [.wait] := by decide

theorem wrong_arity :
    dispatch [2] [true,false] = [.invoke] ∧
    dispatch [3] [true,false] = [.wait] ∧
    dispatch [1] [true,false] = [] := by decide

/-- Bodies can distinguish a transposition even if every arity agrees. -/
def project (x : Bool) : Equations (Bool × List Bool) Bool :=
  indexed (fun _ => prepare [2] [x]) fun _ xs a =>
    match a, xs with
    | .invoke, first :: _ => .quote first
    | _, _ => .empty

theorem projection (x y : Bool) (b : Multiset Bool) :
    (project x).Returns .written (false,[y]) b ↔ {x} = b := by
  have code : project x (false,[y]) = .superpose (.quote x) .empty := by rfl
  rw [Equations.Returns, Equations.unfold_at, code]
  simp [Search.ends, Code.eval, Search.choice, Search.append, Search.start, Search.exactList]

theorem wrong_order :
    (project true).Returns .written (false,[false]) {true} ∧
    ¬ (project false).Returns .written (false,[true]) {true} := by
  simp [projection]

/-- Below the prefix the two tables disagree, yet every continuation of
this prefix gives the same answer. -/
theorem hidden :
    Compatible 2 [0,2] [1,2] ∧ ¬ ([0,2] : List Nat).Perm [1,2] := by
  refine ⟨⟨by simp, ?_⟩, ?_⟩
  · intro n hn
    simp [List.count_cons, show 0 ≠ n by omega, show 1 ≠ n by omega]
  · intro h
    have := h.mem_iff (a := 0)
    simp at this

/-- Without even one available operand the arity bag cannot be recovered. -/
theorem no_operands :
    (∀ xs : List Empty, dispatch [1] xs = dispatch [2] xs) ∧
    ¬ ([1] : List Nat).Perm [2] := by
  constructor
  · rintro (_ | ⟨x,_⟩)
    · rfl
    · exact x.elim
  · simp

end Controls

end Mettapedia.GSLT.Compilation.AnswerSearch.Arity
