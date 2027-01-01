module

public import Mettapedia.Machines.TIsa.EquationCompiler.Groups.Frames
public import Mettapedia.Machines.TIsa.EquationCompiler.Stack.Execution

/-!
# One paid turn of a group on words

The destination distinguishes entering a function from continuing
after a call. Entry changes the visible prefix of the parameter bank
without popping. A continuation instead restores the saved slots,
introduces the returned value and releases one frame. A short stack
is the only extra outcome of this implementation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Groups

open Stack (Env Path Saved Located Bank Event operands)

variable {F : Type} [DecidableEq F] {sig : Signature F} {code : Family sig}
    {d : Nat} {f : F} {p : Path}

def save (table : Table code) (z : Bank (width sig)) (f : F) (p : Path) (x : Env d)
    (old : Nat) : Bank (width sig) :=
  {z with data := Stack.push z.data z.next (depth code) old x (table.word (.resume f p))
          next := z.next + stride code}

def execute (table : Table code) (limit : Nat) (f : F) :
    {d : Nat} → Code sig d → Path → Env d → Nat → Bank (width sig) → Event (width sig)
  | _, .answer e, _, x, _, z =>
    match e.eval x with
    | none => .handoff
    | some v => Stack.send z v
  | _, .other, _, _, _, _ => .handoff
  | _, .choose test truth a b, p, x, old, z =>
    match test.eval x with
    | none => .handoff
    | some v => if truth v then execute table limit f a (false::p) x old z
        else execute table limit f b (true::p) x old z
  | _, .assign a b, p, x, old, z =>
    match a.eval x with
    | none => .handoff
    | some v => execute table limit f b (true::p) (Stack.extend x v) old z
  | _, .again c, _, x, _, z =>
    match operands c.args x with
    | none => .handoff
    | some y => .next {z with params := install sig c.target y z.params,
                              dest := table.word (.start c.target)}
  | _, .wait a _, p, x, old, z =>
    if z.next + stride code ≤ limit then
      execute table limit f a (false::p) x 0 (save table z f p x old)
    else .full

def tick (table : Table code) (limit : Nat) (z : Bank (width sig)) : Event (width sig) :=
  match table.jump z.dest with
  | none => .handoff
  | some (.start f) => execute table limit f (code f) [] (params sig f z.params) 0 z
  | some (.resume f p) =>
    match Stack.lookup (code f) p.reverse with
    | none => .handoff
    | some k =>
      let base := z.next - stride code
      let x := Stack.load z.data base k.depth
      execute table limit f k.body (true::p) (Stack.extend x z.value) k.depth {z with next := base}

inductive Simulates (table : Table code) : Exit sig → Event (width sig) → Prop where
  | answer (v) : Simulates table (.answer v) (.answer v)
  | handoff : Simulates table .handoff .handoff
  | pause {job z} : Represents table job z → Simulates table (.pause job) (.next z)

variable {table : Table code} {z : Bank (width sig)} {job : Job sig}

theorem send_correct (v : Word) {ks : List (Waiting sig)}
    (stored : Stored table ks z.next z.data) :
    Simulates table (deliver v ks) (Stack.send z v) := by
  cases ks with
  | nil =>
    have zero := stored.height
    rw [Stack.send,ite_eq_left (show z.next = 0 by simpa using zero)]
    exact .answer _
  | cons k ks =>
    have pos : 0 < z.next := by
      rw [stored.height,List.length_cons,Nat.succ_mul,stride]
      omega
    rw [Stack.send,ite_eq_right (Nat.ne_of_gt pos)]
    exact .pause (.resume stored rfl rfl)

theorem execute_ok (limit : Nat) (b : Code sig d) (p : Path) (x : Env d)
    (ks : List (Waiting sig)) (z : Bank (width sig)) (old : Nat)
    (stored : Stored table ks z.next z.data) (located : Located (code f) p b)
    (prior : Saved x z.data z.next old) (inside : old ≤ d) :
    execute table limit f b p x old z = .full ∨
      Simulates table (turn b x ks) (execute table limit f b p x old z) := by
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
  | again c =>
    rw [execute,turn]
    cases operands c.args x with
    | none => exact .inr .handoff
    | some y => exact .inr (.pause (.start stored rfl (receives ..)))
  | wait a b first _ =>
    rw [execute,turn]
    split
    · exact first _ _ _ _ _ (stored.advance located prior) located.producer (Stack.initial _ _ _)
        (Nat.zero_le _)
    · exact .inl rfl

theorem tick_ok (current : Represents table job z) (limit : Nat) :
    tick table limit z = .full ∨ Simulates table (step code job) (tick table limit z) := by
  cases current with
  | @start c ks z stored dst args =>
    rcases c with ⟨callee,values⟩
    simp only [tick,dst,table.dispatch (entry code callee),step] at *
    rw [← args]
    exact execute_ok (f := callee) limit _ [] (params sig callee z.params) ks z 0 stored
      (Stack.root _) (Stack.initial _ _ _) (Nat.zero_le _)
  | @resume k v ks z stored dst value =>
    obtain ⟨owner,path,hit,name,older,there,prior⟩ := stored.pop
    simp only [tick,dst,hit,name,Stack.read_entry prior,value,step]
    exact execute_ok _ _ _ _ _
      {z with dest := z.data (z.next-1), value := v, next := z.next-stride code} _ older there (prior.extend le_rfl v) (Nat.le_succ _)

end Mettapedia.Machines.TIsa.EquationCompiler.Groups
