module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Plan

/-!
# An executable fragment shared by two PeTTa evaluations

The depth bounds recursion, independently of the transition budgets on the two
machines. A returned answer certifies exact outcomes on both machines. Stops
denote missing certificates. In particular a stop is never the empty search.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Serial

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open SpaceSemantics (Program)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)
open EagerDFS (World Control Frame Branch pending closed controlImage LocalTransition)

abbrev Result := Except Stop (State × List Atom)
abbrev Compute := Use → State → Control → Result

def sequence (compute : Compute) : Use → State → List Control → Result
  | _, s, [] => .ok (s, [])
  | m, s, [c] => compute m s c
  | .argument, _, _ :: _ :: _ => .error .competingClauses
  | .collect, s, c :: d :: rest =>
    match compute .collect s c with
    | .error reason => .error reason
    | .ok (u, xs) =>
      match sequence compute .collect u (d :: rest) with
      | .error reason => .error reason
      | .ok (t, ys) => .ok (t, xs ++ ys)

def dispatch (compute : Compute) (m : Use) (f : Frame) (u : State) (xs : List Atom) : Result :=
  match resume u f xs with
  | some cs => sequence compute m u cs
  | none => .error (if xs.length > 1 then .competingValues else .invalidSpace)

def execute {p : Program} {s : State} {c : Control} (compute : Compute) (m : Use) :
    Plan p s c → Result
  | .stop why => .error why
  | .result after xs _ => .ok (after, xs)
  | .jump d _ => compute m s d
  | .push d f _ =>
    match compute .argument s d with
    | .error reason => .error reason
    | .ok (u, xs) => dispatch compute m f u xs
  | .choose cs _ => sequence compute m s cs
  | .collect b e _ =>
    match compute .collect s (.evaluate b e) with
    | .error reason => .error reason
    | .ok (t, xs) => .ok (t, [.expression xs])

def eval (p : Program) : Nat → Compute
  | 0 => fun _ _ _ => .error .depth
  | n+1 => fun m s c => execute (eval p n) m (plan p s c)

def Sound (p : Program) (compute : Compute) : Prop :=
  ∀ {m s c t xs}, compute m s c = .ok (t, xs) → Agrees p m s c t xs

variable {p : Program} {compute : Compute} {s t : State} {m : Use}
  {c : Control} {xs : List Atom}

theorem sequence_sound (h : Sound p compute) :
    ∀ {m s cs t xs}, sequence compute m s cs = .ok (t, xs) → Sequence p m s cs t xs
  | _, _, [], _, _, eq => by
    cases eq
    exact .nil _ _ _
  | _, _, [_], _, _, eq => .one (h eq)
  | .argument, _, _ :: _ :: _, _, _, eq => by contradiction
  | .collect, _, c :: d :: cs, _, _, eq => by
    rw [sequence] at eq
    split at eq
    · contradiction
    · rename_i u ys head
      split at eq
      · contradiction
      · rename_i t zs tail
        cases eq
        exact .cons (h head) (sequence_sound h tail)

theorem execute_sound (h : Sound p compute) (a : Plan p s c)
    (eq : execute compute m a = .ok (t, xs)) : Agrees p m s c t xs := by
  cases a with
  | stop => contradiction
  | result _ _ ready => cases eq; exact ready.forUse _
  | jump _ move => exact move.agrees (h eq)
  | choose _ select => exact select.agrees (sequence_sound h eq)
  | collect b e source =>
    subst c
    rw [execute] at eq
    split at eq
    · contradiction
    · rename_i u ys inner
      cases eq
      exact (h inner).collapse.forUse _
  | push d f enter =>
    rw [execute] at eq
    split at eq
    · contradiction
    · rename_i u ys early
      rw [dispatch] at eq
      split at eq
      · rename_i cs hand
        exact enter.agrees (h early) hand (sequence_sound h eq)
      · contradiction

theorem eval_sound (p : Program) (n : Nat) : Sound p (eval p n) := by
  induction n with
  | zero => intro m s c t xs h; contradiction
  | succ n ih =>
    intro m s c t xs eq
    exact execute_sound ih (plan _ _ _) eq

def evaluate (p : Program) (depth : Nat) (s : State) (e : Atom) : Result :=
  eval p depth .collect s (.evaluate [] e)

/-- Both source machines finish. Their entire stores, answer occurrences and
I/O agree. The two budgets are existentially quantified separately. -/
theorem evaluate_exact {n : Nat} {e : Atom} (run : evaluate p n s e = .ok (t, xs)) :
    (∀ state values input output, DeclarativeSpec.Runs p (Eval.start s e)
      (.complete state values input output) ↔
      state = t ∧ values = xs ∧ input = [] ∧ output = []) ∧
    (∀ target, (∃ k, EagerDFS.run p k (EagerDFS.start s e) = .complete target) ↔
      target = closed (world t) xs) :=
  (eval_sound p n run).exact

theorem evaluate_deterministic {m n : Nat} {e : Atom} {u : State} {ys : List Atom}
    (a : evaluate p n s e = .ok (t, xs)) (b : evaluate p m s e = .ok (u, ys)) :
    t = u ∧ xs = ys := by
  obtain ⟨eq, same, _, _⟩ :=
    (evaluate_exact b).1 t xs [] [] |>.mp (((evaluate_exact a).1 t xs [] []).mpr
      ⟨rfl, rfl, rfl, rfl⟩)
  exact ⟨eq, same⟩

end Mettapedia.Languages.MeTTa.PeTTa.Serial
