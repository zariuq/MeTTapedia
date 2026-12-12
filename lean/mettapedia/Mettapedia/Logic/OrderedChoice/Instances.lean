module

public import Mettapedia.Logic.OrderedChoice
public import Mettapedia.GSLT.Dynamics.GuardedResolution
public import Mettapedia.GSLT.Control.Dispatch
public import Mettapedia.CognitiveArchitecture.Agent.InstructionScope

/-!
# Four ordered choices, one law

Each of these is `firstExit` over its own stages, so its append, authorization and reordering laws are corollaries of
`Logic.OrderedChoice`:

* **Guarded resolution with effects** (`GuardedResolution.resolve`): stages carry the world; a pending guard or a
  commitment exits, a definite no or a failed attempt passes the world on (`resolve_eq_firstExit`). Its append law
  (`resolve_append'`) and its authorization law (`commit_authorized'`) follow.
* **First-match dispatch** (`Control.firstMatch`): pure stages; a dispatched or pending arm exits
  (`firstMatch_eq_firstExit`). The append law, which `Dispatch` does not state, follows (`firstMatch_append`), and the
  reordering of exclusive groups is the general reordering of exclusive pure stages (`firstMatch_perm'`).
* **Premises in order** (`Control.sequential`, the sequential point of a dispatch arm's premises): the dual reading,
  where `yes` passes with its bindings and `no` or a missing answer exits (`sequential_eq_firstExit`,
  `sequential_append'`). The arm's own verdict combines its premises in parallel and is not an ordered choice.
* **Scoped lookup** (`InstructionScope.resolve`): the nearest layer defining the key exits with its provenance
  (`scope_resolve_eq_firstExit`, `scope_resolve_append`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.OrderedChoice.Instances

open Mettapedia.Logic.OrderedChoice

/-! ## Guarded resolution with effects -/

section Guarded

open Mettapedia.GSLT.GuardedResolution

variable {N W A : Type*}

/-- An arm as a stage on the world. -/
def armStage (i : Isolation) (arm : Arm N W A) (w : W) : Except (Outcome N A × W) W :=
  match arm.guard w with
  | .pending => .error (.pending arm.name, w)
  | .no => .ok w
  | .yes =>
      match arm.attempt i w with
      | (some a, v) => .error (.commit arm.name a, v)
      | (none, v) => .ok (i.afterFailure w v)

/-- Read a run of stages back as an outcome: passing every stage is exhaustion. -/
def exhaust : Except (Outcome N A × W) W → Outcome N A × W
  | .error r => r
  | .ok v => (.exhausted, v)

/-- **Guarded resolution is ordered choice** of its arms' stages. -/
theorem resolve_eq_firstExit (i : Isolation) (xs : List (Arm N W A)) (w : W) :
    resolve i xs w = exhaust (firstExit (xs.map (armStage i)) w) := by
  induction xs generalizing w with
  | nil => rfl
  | cons arm rest ih =>
      simp only [List.map_cons, firstExit]
      cases g : arm.guard w with
      | pending => simp [resolve, armStage, g, exhaust]
      | no => simp only [resolve, armStage, g]; exact ih w
      | yes =>
          obtain ⟨answer, v, hit⟩ : ∃ a v, arm.attempt i w = (a, v) := ⟨_, _, rfl⟩
          cases answer with
          | some a => simp [resolve, armStage, g, hit, exhaust]
          | none => simp only [resolve, armStage, g, hit]; exact ih _

theorem armStage_exit {i : Isolation} {arm : Arm N W A} {w : W} {r : Outcome N A × W}
    (exited : armStage i arm w = .error r) :
    (arm.guard w = .pending ∧ r = (.pending arm.name, w)) ∨
      ∃ a, arm.guard w = .yes ∧ arm.attempt i w = (some a, r.2) ∧ r.1 = .commit arm.name a := by
  unfold armStage at exited
  cases g : arm.guard w with
  | pending => rw [g] at exited; cases exited; exact .inl ⟨rfl, rfl⟩
  | no => rw [g] at exited; cases exited
  | yes =>
      rw [g] at exited
      obtain ⟨answer, v, hit⟩ : ∃ a v, arm.attempt i w = (a, v) := ⟨_, _, rfl⟩
      rw [hit] at exited
      cases answer with
      | some a => cases exited; exact .inr ⟨a, rfl, hit, rfl⟩
      | none => cases exited

/-- **The append law of guarded resolution**, from Kleisli composition. -/
theorem resolve_append' (i : Isolation) (xs ys : List (Arm N W A)) (w : W) :
    resolve i (xs ++ ys) w = match resolve i xs w with
      | (.exhausted, v) => resolve i ys v
      | result => result := by
  rw [resolve_eq_firstExit, resolve_eq_firstExit i xs, List.map_append, firstExit_append]
  cases run : firstExit (xs.map (armStage i)) w with
  | ok v => simp only [exhaust]; rw [resolve_eq_firstExit]; rfl
  | error r =>
      obtain ⟨f, member, u, hu⟩ := exit_authorized run
      obtain ⟨arm, _, rfl⟩ := List.mem_map.mp member
      rcases armStage_exit hu with ⟨_, rfl⟩ | ⟨a, _, _, first⟩
      · rfl
      · obtain ⟨o, v⟩ := r
        simp only at first
        subst first
        rfl

/-- **Every commitment is authorized**: a member arm whose guard passed produced it. -/
theorem commit_authorized' (i : Isolation) (xs : List (Arm N W A)) (w v : W) (name : N) (a : A)
    (committed : resolve i xs w = (.commit name a, v)) :
    ∃ arm ∈ xs, ∃ before, arm.name = name ∧ arm.guard before = .yes ∧ arm.attempt i before = (some a, v) := by
  rw [resolve_eq_firstExit] at committed
  cases run : firstExit (xs.map (armStage i)) w with
  | ok u => rw [run] at committed; cases committed
  | error r =>
      rw [run] at committed
      cases committed
      obtain ⟨f, member, u, hu⟩ := exit_authorized run
      obtain ⟨arm, inside, rfl⟩ := List.mem_map.mp member
      rcases armStage_exit hu with ⟨_, same⟩ | ⟨b, g, hit, same⟩
      · cases same
      · cases same
        exact ⟨arm, inside, u, rfl, g, hit⟩

end Guarded

/-! ## First-match dispatch and premises in order -/

section Dispatch

open Mettapedia.GSLT.Control

variable {V : TermView} [DecidableEq V.Con] {sig : SortedSignature V} {Label Question Result : Type}
  (answer : Question → Option V.Term)

/-- An arm as a pure stage on a fixed input. -/
def dispatchStage (t : V.Term) (arm : Arm sig Label Question Result) (_ : Unit) :
    Except (Resolution Label Result) Unit :=
  match arm.shape.binds t with
  | none => .ok ()
  | some σ =>
      match run answer arm.premises σ with
      | .fires σ' => .error (.dispatched arm.label (arm.result σ'))
      | .fails => .ok ()
      | .waits => .error (.pending arm.label)

/-- Passing every arm is exhaustion. -/
def exhausted : Except (Resolution Label Result) Unit → Resolution Label Result
  | .error r => r
  | .ok () => .exhausted

/-- **First match is ordered choice** of its arms' stages. -/
theorem firstMatch_eq_firstExit (arms : List (Arm sig Label Question Result)) (t : V.Term) :
    firstMatch answer arms t = exhausted (firstExit (arms.map (dispatchStage answer t)) ()) := by
  induction arms with
  | nil => rfl
  | cons arm rest ih =>
      simp only [List.map_cons, firstExit]
      cases bound : arm.shape.binds t with
      | none => simp only [dispatchStage, bound]; rw [firstMatch_skip answer bound]; exact ih
      | some σ =>
          cases ran : run answer arm.premises σ with
          | fires σ' => simp only [dispatchStage, bound, ran]; exact firstMatch_fire answer bound ran
          | fails => simp only [dispatchStage, bound, ran]; rw [firstMatch_pass answer bound ran]; exact ih
          | waits => simp only [dispatchStage, bound, ran]; exact firstMatch_wait answer bound ran

theorem dispatchStage_exit {t : V.Term} {arm : Arm sig Label Question Result} {r : Resolution Label Result}
    (exited : dispatchStage answer t arm () = .error r) : r ≠ .exhausted := by
  unfold dispatchStage at exited
  cases bound : arm.shape.binds t with
  | none => simp [bound] at exited
  | some σ =>
      simp only [bound] at exited
      cases ran : run answer arm.premises σ <;> simp only [ran] at exited <;> cases exited <;> nofun

/-- **The append law of first match**: a group resumes on its second part exactly where its first part is exhausted. -/
theorem firstMatch_append (xs ys : List (Arm sig Label Question Result)) (t : V.Term) :
    firstMatch answer (xs ++ ys) t = match firstMatch answer xs t with
      | .exhausted => firstMatch answer ys t
      | r => r := by
  rw [firstMatch_eq_firstExit, firstMatch_eq_firstExit answer xs, List.map_append, firstExit_append]
  cases run : firstExit (xs.map (dispatchStage answer t)) () with
  | ok u => cases u; simp only [exhausted]; rw [firstMatch_eq_firstExit]; rfl
  | error r =>
      obtain ⟨f, member, u, hu⟩ := exit_authorized run
      obtain ⟨arm, _, rfl⟩ := List.mem_map.mp member
      cases u
      have := dispatchStage_exit answer hu
      cases r with
      | exhausted => exact (this rfl).elim
      | dispatched l x => rfl
      | pending l => rfl

theorem dispatchStage_pure (t : V.Term) (arm : Arm sig Label Question Result) : Pure (dispatchStage answer t arm) :=
  fun _ _ _ => rfl

theorem dispatchStage_exits {t : V.Term} {arm : Arm sig Label Question Result}
    (exits : Exits (dispatchStage answer t arm) ()) : arm.shape.fits t = true := by
  obtain ⟨r, exited⟩ := exits
  unfold dispatchStage at exited
  cases bound : arm.shape.binds t with
  | none => simp [bound] at exited
  | some σ => exact fits_of_binds bound

/-- **Exclusive groups need no order**, as exclusive pure stages. -/
theorem firstMatch_perm' {arms arms' : List (Arm sig Label Question Result)} (exclusive : Exclusive arms)
    (perm : arms.Perm arms') (t : V.Term) : firstMatch answer arms t = firstMatch answer arms' t := by
  rw [firstMatch_eq_firstExit, firstMatch_eq_firstExit]
  congr 1
  refine firstExit_perm_of_exclusive (perm.map _) ?_ ?_ ()
  · intro f member
    obtain ⟨arm, _, rfl⟩ := List.mem_map.mp member
    exact dispatchStage_pure answer t arm
  · intro f hf g hg different u ⟨ef, eg⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hf
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hg
    have distinct : a ≠ b := fun same => different (same ▸ rfl)
    have symm : Std.Symm fun x y : Arm sig Label Question Result => Apart x.shape y.shape :=
      ⟨fun _ _ h s both => h s ⟨both.2, both.1⟩⟩
    have apart : Apart a.shape b.shape := List.Pairwise.forall (R := fun x y : Arm sig Label Question Result =>
      Apart x.shape y.shape) exclusive ha hb distinct
    cases u
    exact apart t ⟨dispatchStage_exits answer ef, dispatchStage_exits answer eg⟩

/-- A premise as a stage on the known bindings: an answer fitting its shape passes with its bindings; a misfit, a
missing answer or a binding it reads that is not known exits. -/
def premiseStage (p : Premise sig Question) (known : List (Option V.Term)) :
    Except (Option Bool) (List (Option V.Term)) :=
  match stepPremise answer p known with
  | (some true, added) => .ok (known ++ added)
  | (v, _) => .error v

/-- Passing every premise is yes. -/
def settle {W : Type} : Except (Option Bool) W → Option Bool
  | .error v => v
  | .ok _ => some true

theorem runStaged_singletons_eq_firstExit (ps : List (Premise sig Question)) (known : List (Option V.Term)) :
    (runStaged answer (ps.map fun p => [p]) known).1 = settle (firstExit (ps.map (premiseStage answer)) known) := by
  induction ps generalizing known with
  | nil => rfl
  | cons p ps ih =>
      simp only [List.map_cons, firstExit, runStaged, runKnown, kleeneAnd_true_right, premiseStage]
      rcases stepPremise answer p known with ⟨_ | (_ | _), added⟩
      · rfl
      · rfl
      · exact ih _

/-- **Premises in order are ordered choice** with yes as passing: the sequential point of the premises. -/
theorem sequential_eq_firstExit (ps : List (Premise sig Question)) (σ : List V.Term) :
    sequential answer ps σ = settle (firstExit (ps.map (premiseStage answer)) (σ.map some)) :=
  runStaged_singletons_eq_firstExit answer ps (σ.map some)

/-- **The append law of premises in order**. -/
theorem sequential_append' (qs rs : List (Premise sig Question)) (known : List (Option V.Term)) :
    settle (firstExit ((qs ++ rs).map (premiseStage answer)) known) =
      match firstExit (qs.map (premiseStage answer)) known with
      | .ok known' => settle (firstExit (rs.map (premiseStage answer)) known')
      | .error v => v := by
  rw [List.map_append, firstExit_append]
  cases firstExit (qs.map (premiseStage answer)) known <;> rfl

end Dispatch

/-! ## Scoped lookup -/

section Scope

open Mettapedia.CognitiveArchitecture.Agent.InstructionScope

variable {Key Value Directory : Type*} [DecidableEq Key]

/-- A layer as a stage: defining the key exits with its provenance. -/
def layerStage (key : Key) (layer : Scope Directory Key Value) (_ : Unit) : Except (Directory × Value) Unit :=
  match lookup key layer.rules with
  | some value => .error (layer.directory, value)
  | none => .ok ()

/-- An exit is a found definition. -/
def found {X : Type*} : Except X Unit → Option X
  | .error x => some x
  | .ok () => none

/-- **Scoped lookup is ordered choice** of its layers. -/
theorem scope_resolve_eq_firstExit (key : Key) (layers : List (Scope Directory Key Value)) :
    resolve key layers = found (firstExit (layers.map (layerStage key)) ()) := by
  induction layers with
  | nil => rfl
  | cons layer rest ih =>
      simp only [List.map_cons, firstExit, resolve, layerStage]
      cases lookup key layer.rules with
      | some value => rfl
      | none => exact ih

/-- **The append law of scoped lookup**, from Kleisli composition. -/
theorem scope_resolve_append (key : Key) (inner outer : List (Scope Directory Key Value)) :
    resolve key (inner ++ outer) = (resolve key inner).orElse fun _ => resolve key outer := by
  rw [scope_resolve_eq_firstExit, scope_resolve_eq_firstExit key inner, List.map_append, firstExit_append]
  cases firstExit (inner.map (layerStage key)) () with
  | ok u => cases u; rw [scope_resolve_eq_firstExit]; rfl
  | error x => rfl

end Scope

end Mettapedia.Logic.OrderedChoice.Instances
