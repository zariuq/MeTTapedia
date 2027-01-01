module

public import Mettapedia.Machines.TIsa.EquationCompiler.Stack.Packed

/-!
# Execution using a stack of words

The target has no saved closures. A nonzero destination dispatches
through the return table. On entry to a continuation the stack end
moves back one record. The saved prefix is still in place, so only
new names need to be written if another continuation is pushed there.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Stack

variable {m d : Nat}

inductive Event (m : Nat) where
  | answer (value : Word)
  | handoff
  | full
  | next (bank : Bank m)

def send (z : Bank m) (v : Word) : Event m :=
  if z.next = 0 then .answer v
  else .next {z with dest := z.data (z.next-1), value := v}

def save (r : Route) (f : FunctionBody m) (z : Bank m) (p : Path) (x : Env d) (old : Nat) :
    Bank m :=
  {z with
    data := push z.data z.next (capacity f) old x (r.tag f p)
    next := z.next + stride f}

def execute (r : Route) (f : FunctionBody m) (limit : Nat) :
    {d : Nat} → Phrase m d → Path → Env d → Nat → Bank m → Event m
  | _, .answer e, _, x, _, z =>
    match e.eval x with
    | none => .handoff
    | some v => send z v
  | _, .other, _, _, _, _ => .handoff
  | _, .choose test truth a b, p, x, old, z =>
    match test.eval x with
    | none => .handoff
    | some v => if truth v then execute r f limit a (false::p) x old z
        else execute r f limit b (true::p) x old z
  | _, .assign a b, p, x, old, z =>
    match a.eval x with
    | none => .handoff
    | some v => execute r f limit b (true::p) (extend x v) old z
  | _, .again args, _, x, _, z =>
    match operands args x with
    | none => .handoff
    | some y => .next {z with params := y, dest := 0}
  | _, .wait a _, p, x, old, z =>
    if z.next + stride f ≤ limit then
      execute r f limit a (false::p) x 0 (save r f z p x old)
    else .full

def tick (r : Route) (f : FunctionBody m) (limit : Nat) (z : Bank m) : Event m :=
  if z.dest = 0 then execute r f limit f [] z.params 0 z
  else match r.jump f z.dest with
    | none => .handoff
    | some (p,k) =>
      let base := z.next - stride f
      let x := load z.data base k.depth
      execute r f limit k.body (true::p) (extend x z.value) k.depth {z with next := base}

inductive Corresponds (r : Route) (f : FunctionBody m) : Exit m → Event m → Prop where
  | answer (v) : Corresponds r f (.answer v) (.answer v)
  | handoff : Corresponds r f .handoff .handoff
  | next {job z} : Holds r f job z → Corresponds r f (.next job) (.next z)

variable {r : Route} {f : FunctionBody m} {z : Bank m} {job : Job m} {limit : Nat}

theorem send_correct (v : Word) {ks : List (Pending m)} (stored : Packed r f ks z.next z.data) :
    Corresponds r f (deliver v ks) (send z v) := by
  cases ks with
  | nil =>
    have zero := stored.height
    rw [send,ite_eq_left (show z.next = 0 by simpa using zero)]
    exact .answer _
  | cons k ks =>
    have pos : 0 < z.next := by
      rw [stored.height,List.length_cons,Nat.succ_mul,stride]
      omega
    rw [send,ite_eq_right (Nat.ne_of_gt pos)]
    exact .next (.resume stored stored.address rfl)

theorem execute_ok (limit : Nat) (b : Phrase m d) (p : Path) (x : Env d)
    (ks : List (Pending m)) (z : Bank m) (old : Nat)
    (stored : Packed r f ks z.next z.data) (located : Located f p b)
    (prior : Saved x z.data z.next old) (inside : old ≤ d) :
    execute r f limit b p x old z = .full ∨
      Corresponds r f (turn b p x ks) (execute r f limit b p x old z) := by
  induction b generalizing p ks z old with
  | answer e =>
    rw [execute,turn]
    cases e.eval x with
    | none => exact .inr .handoff
    | some v => exact .inr (send_correct v stored)
  | other => exact .inr .handoff
  | choose test truth a b yes no =>
    rw [execute,turn]
    cases test.eval x with
    | none => exact .inr .handoff
    | some v =>
      cases h : truth v
      · simp only [h,Bool.false_eq_true,↓reduceIte]
        exact no _ _ _ _ _ stored located.right prior inside
      · simp only [h,↓reduceIte]
        exact yes _ _ _ _ _ stored located.left prior inside
  | assign a b more =>
    rw [execute,turn]
    cases a.eval x with
    | none => exact .inr .handoff
    | some v =>
      exact more _ _ _ _ _ stored located.body (prior.extend inside v) (Nat.le_succ_of_le inside)
  | again args =>
    rw [execute,turn]
    cases operands args x with
    | none => exact .inr .handoff
    | some y => exact .inr (.next (.call stored rfl rfl))
  | wait a b first _ =>
    rw [execute,turn]
    split
    · exact first _ _ _ _ _ (stored.advance located prior) located.producer (initial _ _ _)
        (Nat.zero_le _)
    · exact .inl rfl

theorem tick_ok (safe : Admitted r f) (current : Holds r f job z) (limit : Nat) :
    tick r f limit z = .full ∨ Corresponds r f (step f job) (tick r f limit z) := by
  cases current with
  | call stored dest args =>
    rw [tick,ite_eq_left dest,← args,step]
    exact execute_ok _ _ _ _ _ _ _ stored (root f) (initial _ _ _) (Nat.zero_le _)
  | @resume k v ks z stored dest val =>
    obtain ⟨_,nz,whereTo,older,there,prior⟩ := stored.pop safe
    simp only [tick,dest,nz,↓reduceIte,whereTo,read_entry prior,val,step]
    exact execute_ok _ _ _ _ _ {z with dest := r.tag f k.place, value := v, next := z.next-stride f} _ older there
      (prior.extend le_rfl v) (Nat.le_succ _)

end Mettapedia.Machines.TIsa.EquationCompiler.Stack
