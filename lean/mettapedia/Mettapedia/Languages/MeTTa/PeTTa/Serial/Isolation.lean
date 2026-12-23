module

public import Mettapedia.Languages.MeTTa.PeTTa.EagerDFS

/-!
# Isolating a PeTTa computation from its caller

A complete search may be placed under a collector. The collector saves the
pending alternatives and the answers already delivered to its caller, while
the state, input and output flow through the search. In contrast, a scalar
computation can be used without a collector if it reaches its return value
*before* handing control to any caller and leaves no pending alternatives.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.EagerDFS

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open SpaceSemantics (Program)

variable {p : Program} {x y z : Configuration}

def Path (p : Program) (x y : Configuration) := ∃ n, SourceRun p n x y

theorem Path.refl (x : Configuration) : Path p x x := ⟨0, .refl _⟩

theorem Path.prepend (t : Transition p x y) (tail : Path p y z) : Path p x z := by
  obtain ⟨n, h⟩ := tail
  exact ⟨n+1, .next t h⟩

theorem Path.trans (first : Path p x y) (second : Path p y z) : Path p x z := by
  obtain ⟨_, first⟩ := first
  induction first with
  | refl _ => exact second
  | next t _ ih => exact .prepend t (ih second)

theorem Path.toMultiStep (h : Path p x y) : (theory p).MultiStep x y := by
  obtain ⟨n, exactRun⟩ := h
  rw [← source_run_advances exactRun]
  exact advance_path _ _ _

theorem Path.ofAdvance (p : Program) (fuel : Nat) (x : Configuration) :
    Path p x (advance p fuel x) := by
  obtain ⟨n, _, exactRun⟩ := advance_has_source_run p fuel x
  exact ⟨n, exactRun⟩

theorem Path.unique (a : Path p x y) (b : Path p x z)
    (hy : step p y = none) (hz : step p z = none) : y = z := by
  obtain ⟨m, a⟩ := a
  obtain ⟨n, b⟩ := b
  have ay := source_run_advances a
  have bz := source_run_advances b
  calc
    y = advance p n (advance p m x) := by rw [ay, advance_stopped _ _ _ hy]
    _ = advance p m (advance p n x) := by rw [advance_split, Nat.add_comm, advance_split]
    _ = z := by rw [bz, advance_stopped _ _ _ hz]

/-- Only the last (outermost) scope receives the additional context. -/
structure Context where
  pending : List Branch := []
  delivered : List Atom := []
  caller : Option (List Frame) := none
  parents : List Scope := []

def Context.extend (ctx : Context) (s : Scope) : Scope :=
  ⟨s.frontier ++ ctx.pending, ctx.delivered ++ s.collected, ctx.caller⟩

def Context.place (ctx : Context) : List Scope → List Scope
  | [] => []
  | [s] => ctx.extend s :: ctx.parents
  | s :: t :: more => s :: ctx.place (t :: more)

def Context.plug (ctx : Context) (x : Configuration) : Configuration :=
  ⟨x.world, ctx.place x.scopes⟩

theorem Transition.plug (ctx : Context) (h : Transition p x y) :
    Transition p (ctx.plug x) (ctx.plug y) := by
  cases h with
  | @branch w w' s parents b pending m front localRule =>
    rcases s with ⟨frontier, rows, caller⟩
    change frontier = _ at front
    subst frontier
    cases parents with
    | nil =>
      have t := Transition.branch (scope := ctx.extend ⟨b :: pending, rows, caller⟩)
        (parents := ctx.parents) (pending := pending ++ ctx.pending) rfl localRule
      cases m <;> simpa only [Context.plug, Context.place, install, Context.extend,
        List.append_assoc, List.cons_append] using t
    | cons hd tail =>
      have t := Transition.branch (scope := ⟨b :: pending, rows, caller⟩)
        (parents := ctx.place (hd :: tail)) rfl localRule
      cases m <;> exact t
  | @collapse_return w rows frames parent parents =>
    cases parents with
    | nil => exact .collapse_return
    | cons _ _ => exact .collapse_return

theorem Path.plug (ctx : Context) (h : Path p x y) :
    Path p (ctx.plug x) (ctx.plug y) := by
  obtain ⟨n, run⟩ := h
  refine ⟨n, ?_⟩
  induction run with
  | refl _ => exact .refl _
  | next t _ ih => exact .next (Transition.plug ctx t) ih

/-- The order and multiplicity of the collected answers are observable. -/
def closed (world : World) (values : List Atom) : Configuration :=
  ⟨world, [⟨[], values, none⟩]⟩

def pending (world : World) (work : List Branch) : Configuration :=
  ⟨world, [⟨work, [], none⟩]⟩

abbrev Search (p : Program) (w : World) (work : List Branch) (w' : World) (xs : List Atom) :=
  Path p (pending w work) (closed w' xs)

variable {u v w : World} {bs cs : List Branch} {xs ys : List Atom}

theorem Search.append (a : Search p u bs v xs) (b : Search p v cs w ys) :
    Search p u (bs ++ cs) w (xs ++ ys) := by
  have ha := Path.plug {pending := cs} a
  have hb := Path.plug {delivered := xs} b
  simp only [Context.plug, Context.place, Context.extend, closed, pending,
    List.append_nil, List.nil_append] at ha hb
  exact Path.trans ha hb

theorem closed_stops (p : Program) (w : World) (xs : List Atom) :
    step p (closed w xs) = none := rfl

theorem Path.complete_iff (h : Path p x (closed w xs)) (target : Configuration) :
    (∃ n, run p n x = .complete target) ↔ target = closed w xs := by
  constructor
  · rintro ⟨n, runs⟩
    rw [← run_advance, run, observe] at runs
    split at runs
    · contradiction
    · split at runs
      · rename_i done
        cases runs
        exact Path.unique (Path.ofAdvance p n x) h (stopped_of_completed p _ done)
          (closed_stops _ _ _)
      · contradiction
  · rintro rfl
    obtain ⟨n, exactRun⟩ := h
    exact ⟨n, by rw [← run_advance, source_run_advances exactRun]; rfl⟩

variable {c d : Control} {f fs : List Frame} {b : Subst} {e a r : Atom}

theorem Path.next {first next : Branch}
    (t : LocalTransition p u first v (.next next)) :
    Path p (pending u [first]) (pending v [next]) :=
  .prepend (.branch (scope := ⟨[first], [], none⟩) (pending := []) rfl t) (.refl _)

theorem Path.alternatives {first : Branch}
    (t : LocalTransition p u first v (.alternatives bs)) :
    Path p (pending u [first]) (pending v bs) := by
  have h := Transition.branch (scope := ⟨[first], [], none⟩) (parents := [])
    (pending := []) rfl t
  simp only [install, List.append_nil] at h
  exact .prepend h (.refl _)

theorem Search.answer (p : Program) (u : World) (a : Atom) :
    Search p u [⟨.returned a, []⟩] u [a] :=
  .prepend (.branch (scope := ⟨[⟨.returned a, []⟩], [], none⟩) (pending := [])
    rfl .answer) (.refl _)

theorem Search.all (p : Program) (u : World) (xs : List Atom) :
    Search p u (returnedBranches xs []) u xs := by
  induction xs with
  | nil => exact .refl _
  | cons a xs ih => exact Search.append (Search.answer p u a) ih

/-- A computation may expose a list only when *all* its return branches are
ready together, with no outstanding computation between them. The case of
one value is the scalar calling convention. Zero values is failure by search. -/
def Delivers (p : Program) (u : World) (c : Control) (v : World) (xs : List Atom) : Prop :=
  ∀ fs : List Frame, Path p (pending u [⟨c, fs⟩]) (pending v (returnedBranches xs fs))

abbrev Single (p : Program) (u : World) (c : Control) (v : World) (x : Atom) :=
  Delivers p u c v [x]

theorem Delivers.search (h : Delivers p u c v xs) : Search p u [⟨c, []⟩] v xs :=
  Path.trans (h []) (Search.all p v xs)

/-- A stateful computation can only be inlined after all its alternatives
have been accounted for. The suspended frames are arbitrary. -/
theorem Delivers.thenFrame {out : World} {frame : Frame} (first : Single p u c v a)
    (resume : ∀ fs, LocalTransition p v ⟨.returned a, frame :: fs⟩ w (.next ⟨d, fs⟩))
    (rest : Delivers p w d out xs) :
    ∀ fs, Path p (pending u [⟨c, frame :: fs⟩]) (pending out (returnedBranches xs fs)) :=
  fun fs => Path.trans (first (frame :: fs)) (Path.trans (.next (resume fs)) (rest fs))

theorem Search.collapse (h : Search p u [⟨.evaluate b e, []⟩] v xs) :
    Single p u (.evaluate b (.expression [.symbol "collapse", e])) v (.expression xs) := by
  intro fs
  have child := Path.plug {caller := some fs, parents := [⟨[], [], none⟩]} h
  refine Path.prepend (.branch (pending := []) rfl .collapse_enter) ?_
  exact Path.trans child (.prepend .collapse_return (.refl _))

theorem Delivers.exact (h : Delivers p u c v xs) (target : Configuration) :
    (∃ n, run p n (pending u [⟨c, []⟩]) = .complete target) ↔ target = closed v xs :=
  Path.complete_iff h.search target

theorem Delivers.deterministic (h : Delivers p u c v xs) (k : Delivers p u c w ys) :
    v = w ∧ xs = ys := by
  have eq := Path.unique h.search k.search (closed_stops _ _ _) (closed_stops _ _ _)
  exact ⟨congrArg (fun cfg : Configuration => cfg.world) eq, congrArg answers eq⟩

end Mettapedia.Languages.MeTTa.PeTTa.EagerDFS
