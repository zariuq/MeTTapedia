module

public import Mettapedia.TypeTheory.Calculi.SingleBaseSTLC.ObserverRealization
public import Mathlib.Logic.Equiv.Nat

/-!
# Asking one program to answer every numbered question

One observer has input address `n`. The available operations are precisely
zero, successor, reading an addressed bit and testing for zero. At arbitrary
simple types this permits an absolute and a moving window, but not every
family of individually realizable questions.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.SingleBaseSTLC.IntrinsicSTT.Observer.Uniform

open Mettapedia.Logic.Metaphysics.Ultrainfinite

/-- Absolute addresses and addresses relative to the argument. -/
abbrev Address := ℕ ⊕ ℕ

def address (n : ℕ) : Address → ℕ := Sum.elim id (n + ·)

/-- One bit tests the input for zero. The remaining probes are interleaved
absolute and relative addresses. The transcript does not reveal `n` itself. -/
def view (n : ℕ) (x : ℕ → Bool) : ℕ → Bool
  | 0 => decide (n = 0)
  | j+1 => x (address n (Equiv.natSumNatEquivNat.symm j))

variable {W : Type*}

def choose (a : Address) (yes no : DecisionTree W) : DecisionTree W :=
  match a with
  | .inl 0 => yes
  | .inr 0 => .query 0 no yes
  | _ => no

theorem run_choose (a : Address) (yes no : DecisionTree W) (n : ℕ) (x : ℕ → Bool) :
    (choose a yes no).run (view n x) =
      if address n a = 0 then yes.run (view n x) else no.run (view n x) := by
  rcases a with (_|i) | (_|i) <;> simp [address, choose, DecisionTree.run, view]

def symbolic : Environment (DecisionTree Address) Interface :=
  environment (.answer (.inl 0))
    (fun d => d.bind fun a => .answer (Sum.map Nat.succ Nat.succ a))
    (fun d => d.bind fun a => .query (Equiv.natSumNatEquivNat a + 1)
      (.answer (.inl 0)) (.answer (.inl 1)))
    (fun d yes no => d.bind fun a => choose a yes no)

def Reads (n : ℕ) (x : ℕ → Bool) (d : DecisionTree Address) (i : ℕ) : Prop :=
  address n (d.run (view n x)) = i

theorem primitives (n : ℕ) (x : ℕ → Bool) :
    Environment.Lifts (Reads n x) symbolic (values x) := by
  apply environment_lifts
  · rfl
  · intro d j hj
    unfold Reads at *
    rw [DecisionTree.run_bind, DecisionTree.run, ← hj]
    cases d.run (view n x) <;> rfl
  · intro d j hj
    unfold Reads at *
    rw [DecisionTree.run_bind, DecisionTree.run, view, Equiv.symm_apply_apply, hj]
    cases x j <;> rfl
  · intro d j hj l a hl r b hr
    unfold Reads at *
    rw [DecisionTree.run_bind, run_choose, hj]
    split <;> assumption

abbrev Program := Term Interface (.arr .atom .atom)

def result (t : Program) (x : ℕ → Bool) (n : ℕ) : ℕ := t.denote (values x) n

def observe (t : Program) (x : ℕ → Bool) (n : ℕ) : Bool :=
  decide (result t x n ≠ 0)

def ask (t : Program) : DecisionTree Address := t.denote symbolic (.answer (.inr 0))

def residual (t : Program) : DecisionTree Bool :=
  (ask t).bind fun a => choose a (.answer false) (.answer true)

theorem run_residual (t : Program) (x : ℕ → Bool) (n : ℕ) :
    (residual t).run (view n x) = observe t x n := by
  have rel : Reads n x (ask t) (result t x n) :=
    t.preserves (primitives n x) (.answer (.inr 0)) n rfl
  unfold Reads at rel
  rw [residual, DecisionTree.run_bind, run_choose, rel, observe]
  split <;> simp_all [DecisionTree.run]

abbrev Body := Term (.atom :: Interface) .atom

def eval (t : Body) (n : ℕ) (x : ℕ → Bool) : ℕ :=
  t.denote (Environment.extend (A := .atom) n (values x))

def plus : ℕ → Body → Body
  | 0, t => t
  | k+1, t => .app (.var (.succ (.succ .zero))) (plus k t)

def location : Address → Body
  | .inl k => plus k (.var (.succ .zero))
  | .inr k => plus k (.var .zero)

theorem eval_plus (k : ℕ) (t : Body) (n : ℕ) (x : ℕ → Bool) :
    eval (plus k t) n x = eval t n x + k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

theorem eval_location (a : Address) (n : ℕ) (x : ℕ → Bool) :
    eval (location a) n x = address n a := by
  cases a with
  | inl k =>
    rw [location, eval_plus]
    exact Nat.zero_add _
  | inr k => exact eval_plus k _ _ _

def branch (check yes no : Body) : Body :=
  .app (.app (.app (.var (.succ (.succ (.succ (.succ .zero))))) check) yes) no

theorem eval_branch (check yes no : Body) (n : ℕ) (x : ℕ → Bool) :
    eval (branch check yes no) n x =
      if eval check n x = 0 then eval yes n x else eval no n x := rfl

def splitAt : ℕ → Body → Body → Body
  | 0, l, r => branch (.var .zero) r l
  | i+1, l, r =>
    branch (.app (.var (.succ (.succ (.succ .zero))))
      (location (Equiv.natSumNatEquivNat.symm i))) l r

theorem eval_splitAt (i : ℕ) (l r : Body) (n : ℕ) (x : ℕ → Bool) :
    eval (splitAt i l r) n x = cond (view n x i) (eval r n x) (eval l n x) := by
  cases i with
  | zero =>
    rw [splitAt, eval_branch, view]
    change (if n = 0 then _ else _) = _
    simp
  | succ i =>
    rw [splitAt, eval_branch, view]
    change (if (x (eval (location (Equiv.natSumNatEquivNat.symm i)) n x)).toNat = 0
      then _ else _) = _
    rw [eval_location]
    cases x (address n (Equiv.natSumNatEquivNat.symm i)) <;> rfl

def body : DecisionTree Bool → Body
  | .answer b => location (.inl b.toNat)
  | .query i l r => splitAt i (body l) (body r)

theorem eval_body (d : DecisionTree Bool) (n : ℕ) (x : ℕ → Bool) :
    eval (body d) n x = (d.run (view n x)).toNat := by
  induction d with
  | answer b =>
    rw [body, eval_location]
    rfl
  | query i l r hl hr =>
    rw [body, eval_splitAt, hl, hr, DecisionTree.run]
    cases view n x i <;> rfl

theorem observe_body (d : DecisionTree Bool) (x : ℕ → Bool) (n : ℕ) :
    observe (.lam (body d)) x n = d.run (view n x) := by
  change decide (eval (body d) n x ≠ 0) = _
  rw [eval_body]
  cases d.run (view n x) <;> rfl

/-- All indices must share a *single* finite rule, not just a width.
The indices and worlds on the two sides can differ. -/
theorem uniform_iff {X : Type*} (m f : X → ℕ → Bool) :
    (∃ t : Program, ∀ x n, observe t (m x) n = f x n) ↔
      ∃ k, ∀ x n y j, depth k (view n (m x)) = depth k (view j (m y)) → f x n = f y j := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨(residual t).reach, fun x n y j eq => ?_⟩
    rw [← ht, ← ht, ← run_residual, ← run_residual]
    exact (residual t).run_eq_of_agree (depth_eq_depth_iff.mp eq)
  · rintro ⟨k, hk⟩
    obtain ⟨d, hd⟩ := Reports.of_menu (m := fun p : X × ℕ => view p.2 (m p.1))
      (f := fun p => f p.1 p.2) (n := k) (fun p q => hk p.1 p.2 q.1 q.2)
    exact ⟨.lam (body d), fun x n => (observe_body d (m x) n).trans (hd (x, n))⟩

/-- An arbitrary but fixed address remains expressible. -/
theorem per_question (g : ℕ → ℕ) (n : ℕ) :
    ∃ t : Term Interface .atom, ∀ x, t.denote (values x) = (x (g n)).toNat := by
  refine ⟨probe (numeral (g n)), fun x => ?_⟩
  rw [← run_compile, compile_probe, DecisionTree.run]
  cases x (g n) <;> rfl

theorem outside_window {k n j : ℕ} (fixed : k ≤ j) (moving : j < n ∨ n+k ≤ j) :
    depth k (view n (fun _ => false)) = depth k (view n (fun i => decide (i = j))) := by
  refine depth_eq_depth_iff.mpr fun i hi => ?_
  cases i with
  | zero => rfl
  | succ i =>
    have miss : address n (Equiv.natSumNatEquivNat.symm i) ≠ j := by
      obtain ⟨a, rfl⟩ := Equiv.natSumNatEquivNat.surjective i
      rw [Equiv.symm_apply_apply]
      rw [Equiv.natSumNatEquivNat_apply] at hi
      cases a <;> simp only [address, Sum.elim_inl, Sum.elim_inr, id_eq] at hi ⊢ <;> omega
    exact (decide_eq_false miss).symm

theorem no_double :
    ¬ ∃ t : Program, ∀ x n, observe t x n = x (2*n) := by
  intro h
  obtain ⟨k, hk⟩ := (uniform_iff id (fun x n => x (2*n))).mp h
  let z : ℕ → Bool := fun _ => false
  let y : ℕ → Bool := fun i => decide (i = 2*k)
  have he : depth k (view k z) = depth k (view k y) :=
    outside_window (j := 2*k) (by omega) (by omega)
  have e : z (2*k) = y (2*k) := hk z k y k he
  simp [z, y] at e

/-- Abstract over the addressing operation, rather than silently giving
every observer a new primitive. -/
def along : Term Interface (.arr (.arr .atom .atom) (.arr .atom .atom)) :=
  .lam (.lam (.app (.var (.succ (.succ (.succ (.succ .zero)))))
    (.app (.var (.succ .zero)) (.var .zero))))

theorem along_correct (g : ℕ → ℕ) (x : ℕ → Bool) (n : ℕ) :
    (along.denote (values x) g n : ℕ) = (x (g n)).toNat := rfl

/-- A supplied address computation can itself produce dialogue. -/
theorem along_runs (g : DecisionTree ℕ → DecisionTree ℕ) (f : ℕ → ℕ)
    (x : ℕ → Bool) (n : ℕ)
    (realizer : ∀ d i, d.run x = i → (g (d : DecisionTree ℕ)).run x = f i) :
    (along.denote dialogues g (.answer n) : DecisionTree ℕ).run x =
      (x (f n)).toNat :=
  (show Realizes x _ _ from adequacy along x g f realizer (.answer n) n rfl).trans
    (along_correct f x n)

/-- A finite dialogue realizer is available for any *supplied* index
function. This does not constitute a source program for that function. -/
theorem supplied_index (f : ℕ → ℕ) (x : ℕ → Bool) (n : ℕ) :
    (along.denote dialogues (fun d : DecisionTree ℕ => d.bind (fun i => .answer (f i)))
      (.answer n) : DecisionTree ℕ).run x = (x (f n)).toNat :=
  along_runs _ f x n (fun d i h => by simp [h, DecisionTree.run])

/-- Install a typed observer at the read port, converting its numerical
answer into a bit. Other free variables retain their meaning. -/
def wire (p : Program) : Substitution Interface Interface := fun v =>
  match v with
  | .zero => .var .zero
  | .succ .zero => .var (.succ .zero)
  | .succ (.succ .zero) => .lam
      (branch (.app (p.rename weakening) (.var .zero))
        (location (.inl 0)) (location (.inl 1)))
  | .succ (.succ (.succ .zero)) => .var (.succ (.succ (.succ .zero)))

theorem wired_environment (p : Program) (x : ℕ → Bool) :
    substitutionEnvironment (wire p) (values x) = values (observe p x) := by
  apply Environment.ext
  intro _ v
  rcases v with _ | (_ | (_ | (_ | v)))
  · rfl
  · rfl
  · funext i
    change ℕ at i
    change eval (branch (.app (p.rename weakening) (.var .zero))
      (location (.inl 0)) (location (.inl 1))) i x = (observe p x i).toNat
    rw [eval_branch, eval_location, eval_location]
    have he : eval (.app (p.rename weakening) (.var .zero)) i x = result p x i := by
      unfold eval
      rw [Term.denote, Term.denote_rename]
      rfl
    rw [he, observe]
    by_cases h : result p x i = 0 <;> simp [h, address]
  · rfl
  · cases v

/-- Observer-relative reindexing at arbitrary result type. -/
theorem wired {A : Ty} (client : Term Interface A) (p : Program) (x : ℕ → Bool) :
    (client.substitute (wire p)).denote (values x) =
      client.denote (values (observe p x)) := by
  rw [Term.denote_substitute, wired_environment]

theorem observe_substitute (client p : Program) (x : ℕ → Bool) :
    observe (client.substitute (wire p)) x = observe client (observe p x) := by
  funext n
  unfold observe result
  rw [wired]
  rfl

/-! ## When does installation agree with relaying a compiled client? -/

def askIndex (p : Program) (d : DecisionTree ℕ) : DecisionTree ℕ :=
  p.denote dialogues d

def messages (p : Program) (i : ℕ) : DecisionTree Bool :=
  (askIndex p (.answer i)).bind fun a => .answer (decide (a ≠ 0))

theorem messages_implement (p : Program) (x : ℕ → Bool) :
    DecisionTree.reports (messages p) x = observe p x := by
  funext i
  have act : (askIndex p (.answer i)).run x = result p x i :=
    adequacy p x (.answer i) i rfl
  simp [DecisionTree.reports, messages, observe, act, DecisionTree.run]

theorem same_answers (p : Program) (t : Term Interface .atom) (x : ℕ → Bool) :
    (compile (t.substitute (wire p))).run x =
      (DecisionTree.relay (messages p) (compile t)).run x := by
  rw [DecisionTree.run_relay, messages_implement, run_compile, run_compile, wired]

def readThrough (p : Program) (d : DecisionTree ℕ) : DecisionTree ℕ :=
  (askIndex p d).bind fun i => if i = 0 then .answer 0 else .answer 1

theorem installed (p : Program) :
    substitutionEnvironment (wire p) dialogues =
      environment (.answer 0 : DecisionTree ℕ)
        (fun d => d.bind fun i => .answer i.succ)
        (readThrough p) (fun d a b => d.bind fun i => if i = 0 then a else b) := by
  apply Environment.ext
  intro _ v
  rcases v with _ | (_ | (_ | (_ | v)))
  · rfl
  · rfl
  · funext d
    change DecisionTree ℕ at d
    have app : (.app (p.rename weakening) (.var .zero) : Body).denote
        (Environment.extend (A := .atom) d dialogues) = askIndex p d := by
      rw [Term.denote, Term.denote_rename]
      rfl
    change (DecisionTree.bind _ _) = readThrough p d
    exact congrArg (fun e : DecisionTree ℕ => e.bind fun i =>
      if i = 0 then .answer 0 else .answer 1) app
  · rfl
  · cases v

def alwaysFirst : Program := .lam ((probe (numeral 0)).rename weakening)

def nestedRead : Term Interface .atom := probe (probe (numeral 0))

/-- The outer observer ignores the address it is given. Source wiring
therefore asks once, but relaying the already compiled program asks twice. -/
theorem one_read_or_two :
    let once : DecisionTree ℕ := .query 0 (.answer 0) (.answer 1)
    compile (nestedRead.substitute (wire alwaysFirst)) = once ∧
    DecisionTree.relay (messages alwaysFirst) (compile nestedRead) = .query 0 once once :=
  ⟨rfl, rfl⟩

def lookupBit (i : ℕ) : DecisionTree ℕ := .query i (.answer 0) (.answer 1)

theorem relay_bit (p : Program) (i : ℕ) :
    DecisionTree.relay (messages p) (lookupBit i) = readThrough p (.answer i) := by
  rw [lookupBit, DecisionTree.relay, messages, DecisionTree.bind_bind, readThrough]
  apply congrArg (askIndex p (.answer i)).bind
  funext n
  cases n <;> rfl

/-- It is enough to check the single read port, and only on argument
dialogues which can be delivered through this very observer. -/
def PreservesDemand (p : Program) : Prop :=
  ∀ d : DecisionTree ℕ, readThrough p (DecisionTree.relay (messages p) d) =
    (DecisionTree.relay (messages p) d).bind fun i => readThrough p (.answer i)

theorem lifts_relay {p : Program} (h : PreservesDemand p) :
    Environment.Lifts (fun d e => DecisionTree.relay (messages p) d = e)
      dialogues (substitutionEnvironment (wire p) dialogues) := by
  rw [installed]
  apply environment_lifts
  · rfl
  · rintro d _ rfl
    exact DecisionTree.relay_bind _ _ _
  · rintro d _ rfl
    change DecisionTree.relay (messages p) (d.bind lookupBit) = _
    rw [DecisionTree.relay_bind, h]
    exact congrArg (DecisionTree.relay (messages p) d).bind (funext (relay_bit p))
  · rintro d _ rfl a _ rfl b _ rfl
    rw [DecisionTree.relay_bind]
    apply congrArg (DecisionTree.relay (messages p) d).bind
    funext i
    split <;> rfl

private theorem compile_wire_probe (p : Program) (t : Term Interface .atom) :
    compile ((probe t).substitute (wire p)) =
      readThrough p (compile (t.substitute (wire p))) := by
  unfold compile
  rw [Term.denote_substitute, Term.denote_substitute, installed]
  rfl

theorem fusion_iff (p : Program) :
    (∀ t : Term Interface .atom, compile (t.substitute (wire p)) =
      DecisionTree.relay (messages p) (compile t)) ↔ PreservesDemand p := by
  constructor
  · intro fuse d
    have test := fuse (probe (reify d))
    rw [compile_wire_probe, fuse, compile_reify] at test
    have he : compile (probe (reify d)) = d.bind lookupBit :=
      congrArg (fun q : DecisionTree ℕ => q.bind lookupBit) (compile_reify d)
    simpa only [he, DecisionTree.relay_bind, relay_bit] using test
  · intro h t
    unfold compile
    rw [Term.denote_substitute]
    exact Eq.symm (t.preserves (lifts_relay h))

def shift : Program := .app along (.var (.succ .zero))

theorem shift_demand : PreservesDemand shift := by
  intro d
  let next (q : DecisionTree ℕ) := q.bind fun i => DecisionTree.answer (i+1)
  have he (q : DecisionTree ℕ) :
      askIndex shift q = (next q).bind lookupBit := rfl
  simp only [readThrough, he, next, DecisionTree.bind_bind, DecisionTree.bind]

theorem ignored_index_changes_demand : ¬ PreservesDemand alwaysFirst := by
  intro h
  have eq := (fusion_iff _).mpr h nestedRead
  rw [one_read_or_two.1, one_read_or_two.2] at eq
  cases eq

end Mettapedia.TypeTheory.Calculi.SingleBaseSTLC.IntrinsicSTT.Observer.Uniform
