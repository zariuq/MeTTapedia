module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Invocation

/-!
# Completeness for serial calls

A prospective caller may have its own work after an expression. If this
whole search finishes within a finite transition budget, every reached
subexpression can be assigned a budget. A pending fault prevents completion.
These facts allow induction on the transition budget even for recursive
programs with writes and unsuccessful alternatives.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Serial

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open SpaceSemantics (Program)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)
open EagerDFS (World Control Frame Branch pending closed controlImage LocalTransition)

open EagerDFS (Context Configuration)

variable {p : Program} {n : Nat} {x y : Configuration} {s t : State}
  {m : Use} {c d : Control} {f : Frame} {fs : List Frame} {ctx : Context}
  {cs : List Control} {xs : List Atom} {b : Subst} {e : Atom}

def Live (p : Program) (n : Nat) (x : Configuration) : Prop :=
  ∃ final, EagerDFS.run p n x = .complete final

theorem Live.more (h : Live p n x) : Live p (n + 1) x := by
  obtain ⟨final, r⟩ := h
  exact ⟨final, by rw [← EagerDFS.resume_run, r]; rfl⟩

theorem Live.next (h : Live p (n + 1) x) (t : EagerDFS.Transition p x y) :
    Live p n y := by
  obtain ⟨final, r⟩ := h
  rw [EagerDFS.run, EagerDFS.transition_step t] at r
  exact ⟨final, r⟩

theorem Live.after (h : Live p n x) (path : EagerDFS.Path p x y) : Live p n y := by
  obtain ⟨_, run⟩ := path
  induction run with
  | refl _ => exact h
  | next t _ ih => exact ih (h.more.next t)

abbrev placed (ctx : Context) (s : State) (branches : List Branch) :=
  ctx.plug (pending (world s) branches)

theorem no_zero (b : Branch) (bs : List Branch) :
    ¬ Live p 0 (placed ctx s (b :: bs)) := by
  rintro ⟨final, r⟩
  simp only [placed, Context.plug, pending, Context.place, Context.extend,
    EagerDFS.run, EagerDFS.observe, EagerDFS.completed, List.cons_append] at r
  split at r <;> contradiction

theorem no_fault (reason : Effects.Fault) :
    ¬ Live p n (placed ctx s [⟨.fault reason, fs⟩]) := by
  rintro ⟨final, r⟩
  rw [EagerDFS.run_stopped _ _ _ (by rfl)] at r
  contradiction

def Reached (p : Program) (n : Nat) (m : Use) (s : State) (cs : List Control) : Prop :=
  ∃ (ctx : Context) (fs : List Frame), (m = .collect → fs = []) ∧
    Live p n (placed ctx s (calls cs fs))

theorem Reached.enter (h : Reached p (n+1) m s [c]) (step : Jump p s c d) :
    Reached p n m s [d] := by
  obtain ⟨ctx, fs, eligible, live⟩ := h
  have move := EagerDFS.Transition.branch (scope := ⟨[⟨c, fs⟩], [], none⟩)
    (parents := []) (pending := []) rfl (step.scalar fs)
  exact ⟨ctx, fs, eligible, live.next (move.plug ctx)⟩

theorem Reached.select (h : Reached p (n+1) m s [c]) (step : Select p s c cs) :
    Reached p n m s cs := by
  obtain ⟨ctx, fs, eligible, live⟩ := h
  have move := EagerDFS.Transition.branch (scope := ⟨[⟨c, fs⟩], [], none⟩)
    (parents := []) (pending := []) rfl (step.scalar fs)
  simp only [EagerDFS.install, List.append_nil] at move
  exact ⟨ctx, fs, eligible, live.next (move.plug ctx)⟩

theorem Reached.collect
    (h : Reached p (n+1) m s [.evaluate b (form "collapse" [e])]) :
    Reached p n .collect s [.evaluate b e] := by
  obtain ⟨ctx, fs, _, live⟩ := h
  refine ⟨{caller := some fs, parents := ⟨ctx.pending, ctx.delivered, ctx.caller⟩ :: ctx.parents},
    [], fun _ => rfl, ?_⟩
  have move := EagerDFS.Transition.branch (program := p) (world := world s)
    (scope := ⟨[⟨.evaluate b (form "collapse" [e]), fs⟩], [], none⟩)
    (parents := []) (pending := []) rfl .collapse_enter
  simpa only [placed, pending, Context.plug, Context.place, Context.extend, calls, EagerDFS.install,
    List.map_singleton, List.append_nil, List.nil_append] using live.next (move.plug ctx)

theorem Reached.first (h : Reached p n .collect s (c :: cs)) :
    Reached p n .collect s [c] := by
  obtain ⟨ctx, fs, eligible, live⟩ := h
  rw [eligible rfl] at live
  exact ⟨{ctx with pending := calls cs [] ++ ctx.pending}, [], fun _ => rfl, live⟩

theorem Reached.rest (h : Reached p n .collect s (c :: cs))
    (head : Agrees p .collect s c t xs) : Reached p n .collect t cs := by
  obtain ⟨ctx, fs, eligible, live⟩ := h
  rw [eligible rfl] at live
  have child := EagerDFS.Path.plug {ctx with pending := calls cs [] ++ ctx.pending}
    head.scalar.search
  refine ⟨{ctx with delivered := ctx.delivered ++ xs}, [], fun _ => rfl, ?_⟩
  simpa only [placed, pending, closed, Context.plug, Context.place, Context.extend,
    List.append_nil, List.nil_append] using live.after child

theorem Push.reaches (h : Live p (n+1) (placed ctx s [⟨c, fs⟩])) (push : Push p s c d f) :
    Live p n (placed ctx s [⟨d, f :: fs⟩]) :=
  h.next ((EagerDFS.Transition.branch (scope := ⟨[⟨c, fs⟩], [], none⟩)
    (parents := []) (pending := []) rfl (push.scalar fs)).plug ctx)

/-- Reaching a fault is incompatible with finishing the surrounding search. -/
structure Faults (p : Program) (s : State) (c : Control) : Prop where
  batch : ∃ reason, DeclarativeSpec.Transition p {state := s, control := controlImage c}
    {state := s, control := .fault reason}
  scalar : ∀ fs, ∃ reason, EagerDFS.Path p (pending (world s) [⟨c, fs⟩])
    (pending (world s) [⟨.fault reason, fs⟩])

theorem Faults.unreachable (fault : Faults p s c) (live : Reached p n m s [c]) : False := by
  obtain ⟨ctx, fs, _, done⟩ := live
  obtain ⟨reason, path⟩ := fault.scalar fs
  exact no_fault reason (done.after (path.plug ctx))

/-- Only collected calls may branch in a serial program. -/
def Fits {α : Type} (m : Use) (xs : List α) := m = .argument → xs.length ≤ 1

/-- Capability of a branch to occur in an argument or a collection. -/
abbrev Region := Use → Control → Prop

structure Admissible (R : Region) (m : Use) (cs : List Control) : Prop where
  fits : Fits m cs
  inside : ∀ c ∈ cs, R m c

/-- These conditions are local. They constrain the step selected by a call,
including hypothetical inputs to its caller, without assuming anything about
the eventual result or termination of the program. -/
def Preserves (R : Region) (m : Use) {p : Program} {s : State} {c : Control} :
    Plan p s c → Prop
  | .stop _ => Faults p s c
  | .result _ values _ => Fits m values
  | .jump d _ => R m d
  | .push d f _ => R .argument d ∧ ∀ u a cs, resumeOne u a f = some cs → Admissible R m cs
  | .choose cs _ => Admissible R m cs
  | .collect b e _ => R .collect (.evaluate b e)

def Stable (p : Program) (R : Region) :=
  ∀ m c, R m c → ∀ s, Preserves R m (plan p s c)

variable {R : Region}

theorem resume_exists {u : State}
    (h : Live p n (placed ctx u (EagerDFS.returnedBranches xs (f :: fs))))
    (small : Fits .argument xs) :
    ∃ cs, resume u f xs = some cs := by
  match xs with
  | [] => exact ⟨[], rfl⟩
  | [x] =>
    cases f with
    | bind | branch | argument | select => exact ⟨_, rfl⟩
    | query b pat body =>
      cases space : Effects.readHandle x >>= u.read with
      | some rows =>
        exact ⟨query b rows pat body, by rw [resume, resumeOne, space]; rfl⟩
      | none =>
        have bad : LocalTransition p (world u)
            ⟨.returned x, .query b pat body :: fs⟩ (world u) (.next ⟨.fault .invalidSpace, fs⟩) :=
          .query_fault space
        exact (no_fault .invalidSpace (h.after ((EagerDFS.Path.next bad).plug ctx))).elim
  | a :: b :: more =>
    have := small rfl
    simp at this

theorem admissible_resume (caller : ∀ u a cs, resumeOne u a f = some cs → Admissible R m cs)
    {u : State} (moved : resume u f xs = some cs) : Admissible R m cs := by
  match xs with
  | [] =>
    cases moved
    exact ⟨fun _ => Nat.zero_le _, by simp⟩
  | [a] => exact caller u a cs moved
  | _ :: _ :: _ => contradiction

/-- Operations on finite successful executions. The induction below only
uses these facts about a scheduler. The two instances construct them from
the concrete transition rules and account for their different step counts. -/
abbrev Visit := Nat → Use → State → List Control → Prop

structure Schedule (p : Program) (V : Visit) : Prop where
  positive : ∀ {m s c}, ¬ V 0 m s [c]
  normal : ∀ {n m s c}, Faults p s c → V n m s [c] → False
  jump : ∀ {n m s c d}, V (n+1) m s [c] → Jump p s c d → V n m s [d]
  select : ∀ {n m s c cs}, V (n+1) m s [c] → Select p s c cs → V n m s cs
  collect : ∀ {n m s b e}, V (n+1) m s [.evaluate b (form "collapse" [e])] →
    V n .collect s [.evaluate b e]
  first : ∀ {n s c cs}, V n .collect s (c :: cs) → V n .collect s [c]
  rest : ∀ {n s t c cs xs}, V n .collect s (c :: cs) → Agrees p .collect s c t xs →
    V n .collect t cs
  child : ∀ {n m s c d f}, V (n+1) m s [c] → Push p s c d f → V n .argument s [d]
  hand : ∀ {n m s c d f u xs}, V (n+1) m s [c] → Push p s c d f →
    Agrees p .argument s d u xs → Fits .argument xs →
    ∃ cs, resume u f xs = some cs ∧ V n m u cs

theorem scalarSchedule (p : Program) : Schedule p (Reached p) where
  positive := by
    rintro m s c ⟨ctx, fs, _, done⟩
    exact no_zero (ctx := ctx) ⟨c, fs⟩ [] done
  normal := Faults.unreachable
  jump := Reached.enter
  select := Reached.select
  collect := Reached.collect
  first := Reached.first
  rest := Reached.rest
  child := by
    rintro n m s c d f ⟨ctx, fs, _, live⟩ push
    exact ⟨ctx, f :: fs, by intro impossible; contradiction, Push.reaches live push⟩
  hand := by
    rintro n m s c d f u xs ⟨ctx, fs, eligible, live⟩ push early small
    have child := Push.reaches (ctx := ctx) (fs := fs) live push
    have ready := child.after ((early.delivers (f :: fs)).plug ctx)
    obtain ⟨cs, moved⟩ := resume_exists ready small
    exact ⟨cs, moved, ctx, fs, eligible, ready.after ((resume_scalar p fs moved).plug ctx)⟩

variable {V : Visit}

def Covers (p : Program) (R : Region) (V : Visit) (n : Nat) :=
  ∀ {m s c}, R m c → V n m s [c] →
    ∃ t xs, eval p n m s c = .ok (t, xs) ∧ Fits m xs

theorem sequence_complete (visit : Schedule p V) (h : Covers p R V n) :
    ∀ {m s cs}, Admissible R m cs → V n m s cs →
      ∃ t xs, sequence (eval p n) m s cs = .ok (t, xs) ∧ Fits m xs
  | _, s, [], _, _ => ⟨s, [], rfl, fun _ => Nat.zero_le _⟩
  | _, _, [c], safe, done => h (safe.inside c List.mem_cons_self) done
  | .argument, _, _ :: _ :: _, safe, _ => by
    have := safe.fits rfl
    simp at this
  | .collect, _, c :: d :: rest, safe, done => by
    obtain ⟨u, xs, first, _⟩ := h (safe.inside _ List.mem_cons_self) (visit.first done)
    have tail : Admissible R .collect (d :: rest) :=
      ⟨by intro impossible; contradiction,
        fun a ha => safe.inside a (List.mem_cons_of_mem _ ha)⟩
    obtain ⟨t, ys, last, _⟩ := sequence_complete visit h tail (visit.rest done (eval_sound p n first))
    exact ⟨t, xs ++ ys, by rw [sequence, first]; simp only [last],
      by intro impossible; contradiction⟩

theorem execute_complete (visit : Schedule p V) (h : Covers p R V n) (a : Plan p s c)
    (safe : Preserves R m a) (done : V (n+1) m s [c]) :
    ∃ t xs, execute (eval p n) m a = .ok (t, xs) ∧ Fits m xs := by
  cases a with
  | stop _ => exact (visit.normal safe done).elim
  | result t xs _ => exact ⟨t, xs, rfl, safe⟩
  | jump _ move => exact h safe (visit.jump done move)
  | choose _ select => exact sequence_complete visit h safe (visit.select done select)
  | collect b e source =>
    subst c
    obtain ⟨u, xs, first, _⟩ := h safe (visit.collect done)
    exact ⟨u, [.expression xs], by rw [execute, first], fun _ => Nat.le_refl _⟩
  | push d f push =>
    obtain ⟨u, xs, first, small⟩ := h safe.1 (visit.child done push)
    obtain ⟨cs, moved, next⟩ := visit.hand done push (eval_sound p n first) small
    obtain ⟨t, ys, rest, fits⟩ := sequence_complete visit h (admissible_resume safe.2 moved) next
    exact ⟨t, ys, by simp only [execute, first, dispatch, moved, rest], fits⟩

theorem covers (visit : Schedule p V) (stable : Stable p R) (n : Nat) : Covers p R V n := by
  induction n with
  | zero =>
    intro m s c _ done
    exact (visit.positive done).elim
  | succ n ih =>
    intro m s c safe done
    exact execute_complete visit ih (plan p s c) (stable m c safe s) done

/-- Completeness for every terminating scalar source run in the region,
including searches that return zero answers. -/
theorem complete {target : Configuration} (stable : Stable p R) (inside : R .collect (.evaluate [] e))
    (done : EagerDFS.run p n (EagerDFS.start s e) = .complete target) :
    ∃ t xs, evaluate p n s e = .ok (t, xs) ∧ target = closed (world t) xs := by
  have reached : Reached p n .collect s [.evaluate [] e] := ⟨{}, [], fun _ => rfl, target, done⟩
  obtain ⟨t, xs, result, _⟩ := covers (scalarSchedule p) stable n inside reached
  exact ⟨t, xs, result, ((evaluate_exact (n := n) result).2 target).mp ⟨n, done⟩⟩

theorem completed_agreement {target : Configuration} (stable : Stable p R)
    (inside : R .collect (.evaluate [] e))
    (done : EagerDFS.run p n (EagerDFS.start s e) = .complete target) :
    DeclarativeSpec.Runs p (Eval.start s e)
      (.complete target.world.state (EagerDFS.answers target) target.world.input target.world.output) := by
  obtain ⟨t, xs, result, rfl⟩ := complete stable inside done
  exact ((evaluate_exact result).1 _ _ _ _).mpr ⟨rfl, rfl, rfl, rfl⟩

end Mettapedia.Languages.MeTTa.PeTTa.Serial
