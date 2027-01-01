module

public import Mettapedia.Machines.ConstraintPropagation.PrivateEquations
public import Mettapedia.Machines.ReadOnlyQuerySupport

/-!
# Constructing a private result after the calls that supply its fields

The result equation determines a graph over the remaining coordinates.
Propagating it through every answer of each call and constructing it once
at the end have the same ordered answers when the calls cannot read or
write the output. The coordinates here are identities after alias resolution.
A call can have no answers or several, including repeated ones.

For constructors that preserve their arguments, there is an exact bound on
the distinct input reads needed to build a final result. Both the motion law
and the read bound concern pure construction. Private allocation failures,
suspension, observing an intermediate output and destructive assignment
require separate treatment.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.DelayedResult

open ConstraintPropagation.PrivateEquations ReadOnlyQuery

variable {Q V : Type}

abbrev Store (Q V : Type) := Q → V

/-- A call reads a tuple of arguments and supplies new values on a list of
coordinates. The answers are ordered. -/
structure Call (Q V : Type) where
  args : List (Template Q V)
  outputs : List Q
  answers : List V → List (Store Q V)

inductive Body (Q V : Type) where
  | invoke (op : Call Q V)
  | seq (first second : Body Q V)
  | alt (left right : Body Q V)
  | once (part : Body Q V)

variable [DecidableEq Q]

def install (out : Q) (t : Template Q V) (w : Store Q V) : Store Q V :=
  Function.update w out (eval w t)

def Call.outside (out : Q) (c : Call Q V) : Prop :=
  out ∉ c.outputs ∧ ∀ arg ∈ c.args, occurrences out arg = 0

def Body.outside (out : Q) : Body Q V → Prop
  | .invoke c => c.outside out
  | .seq a b | .alt a b => a.outside out ∧ b.outside out
  | .once b => b.outside out

def Call.write (c : Call Q V) (w values : Store Q V) (i : Q) : V :=
  if i ∈ c.outputs then values i else w i

def Call.run (c : Call Q V) (w : Store Q V) : List (Store Q V) :=
  (c.answers (c.args.map (eval w))).map (c.write w)

/-- The propagator maintains the equation between calls. An absent
propagator is the identity on stores. -/
def execute (propagate : Store Q V → Store Q V) : Body Q V → Store Q V → List (Store Q V)
  | .invoke c, w => (c.run w).map propagate
  | .seq a b, w => (execute propagate a w).flatMap (execute propagate b)
  | .alt a b, w => execute propagate a w ++ execute propagate b w
  | .once b, w => (execute propagate b w).take 1

variable {out : Q} {t : Template Q V} {c : Call Q V}

theorem agrees (t : Template Q V) (w : Store Q V) (i : Q) (h : i ≠ out) :
    install out t w i = w i :=
  Function.update_of_ne h _ _

theorem install_iff (fresh : occurrences out t = 0) (a b : Store Q V) :
    install out t a = install out t b ↔ ∀ i, i ≠ out → a i = b i := by
  constructor
  · intro eq i ne
    rw [← agrees (out := out) t a i ne, eq, agrees t b i ne]
  · intro same
    funext i
    by_cases h : i = out
    · simpa [install, h] using independent same fresh
    · rw [agrees t a i h, agrees t b i h, same i h]

/-- Every input assignment extends to exactly one meeting the equation and
agreeing on the visible coordinates. -/
theorem unique (fresh : occurrences out t = 0) (w : Store Q V) :
    ∃! v : Store Q V, v out = eval v t ∧ ∀ i, i ≠ out → v i = w i := by
  refine ⟨install out t w, ⟨?_, agrees t w⟩, ?_⟩
  · have eq := independent (agrees (out := out) t w) fresh
    simp [install] at eq ⊢
    exact eq.symm
  · rintro v ⟨at_out,same⟩
    have eq := (install_iff fresh v w).mpr same
    rw [← eq, install, ← at_out, Function.update_eq_self]

theorem arguments (outside : c.outside out) (w : Store Q V) (t : Template Q V) :
    c.args.map (eval (install out t w)) = c.args.map (eval w) := by
  exact List.map_inj_left.mpr fun arg mem =>
    independent (agrees t w) (outside.2 arg mem)

theorem preserves (outside : c.outside out) {w v : Store Q V}
    (appears : v ∈ c.run w) : v out = w out := by
  obtain ⟨values, _, rfl⟩ := List.mem_map.mp appears
  simp [Call.write, outside.1]

theorem commute (outside : c.outside out) (fresh : occurrences out t = 0) (w : Store Q V) :
    (c.run (install out t w)).map (install out t) = (c.run w).map (install out t) := by
  simp only [Call.run, arguments outside w t, List.map_map]
  apply List.map_inj_left.mpr
  intro values _
  apply (install_iff fresh _ _).mpr
  intro i ne
  simp only [Call.write, agrees t w i ne]

theorem delay (b : Body Q V) (outside : b.outside out) (fresh : occurrences out t = 0)
    (w : Store Q V) :
    execute (install out t) b (install out t w) = (execute id b w).map (install out t) := by
  induction b generalizing w with
  | invoke op => simpa [execute] using commute (c := op) outside fresh w
  | alt a b ia ib =>
    simp only [Body.outside] at outside
    simp only [execute, ia outside.1, ib outside.2, List.map_append]
  | once b ih =>
    simp only [execute, ih outside, List.map_take]
  | seq a b ia ib =>
    simp only [Body.outside] at outside
    rw [execute, execute, ia outside.1, List.flatMap_map, List.map_flatMap]
    exact congrArg (fun f => (execute id a w).flatMap f) (funext (ib outside.2))

/-- The order of the holes, before any repeated occurrences are removed. -/
def fields : Template Q V → List Q
  | .slot i => [i]
  | .constant _ => []
  | .combine _ a b => fields a ++ fields b

def faithful : Template Q V → Prop
  | .slot _ | .constant _ => True
  | .combine f a b => Function.Injective (Function.uncurry f) ∧ faithful a ∧ faithful b

omit [DecidableEq Q] in
theorem fields_exact (h : faithful t) :
    ExactSupport (fun w => eval w t) (fields t) := by
  intro a b
  induction t with
  | slot i => simp [eval, fields]
  | constant x => simp [eval, fields]
  | combine f l r il ir =>
    simp only [faithful] at h
    have inj (x y z u : V) : f x y = f z u ↔ x = z ∧ y = u := by
      constructor
      · intro same
        have pair : (x,y) = (z,u) := h.1 same
        exact Prod.mk.inj pair
      · rintro ⟨rfl,rfl⟩
        rfl
    simp [eval, fields, inj, il h.2.1, ir h.2.2, or_imp, forall_and]

theorem read_correct (h : faithful t) (start w : Store Q V) :
    (run w (ExactSupport.query (fun u => eval u t) (fields t) start)).answer = eval w t :=
  (fields_exact h).correct w start

theorem read_minimum [Nontrivial V] (h : faithful t) (start w : Store Q V)
    (q : Program Q V V) (right : ∀ u, (run u q).answer = eval u t) :
    (run w (ExactSupport.query (fun u => eval u t) (fields t) start)).reads.length ≤
      (run w q).reads.length :=
  (fields_exact h).optimal q right w start

/-- A call that can see the output distinguishes the two schedules. -/
def sees : Body Unit Bool :=
  .invoke ⟨[.slot ()], [], fun args => if args == [true] then [fun _ => false] else []⟩

theorem visible_changes_answers :
    let w : Store Unit Bool := fun _ => false
    let fill := install () (.constant true)
    (execute fill sees (fill w)).length = 1 ∧
      (execute id sees w).isEmpty = true := by
  decide +kernel

/-- A self-reference no longer has a unique completion. -/
theorem self_reference :
    let t : Template Unit Bool := .slot ()
    let a : Store Unit Bool := fun _ => true
    let b : Store Unit Bool := fun _ => false
    a () = eval a t ∧ b () = eval b t ∧ a ≠ b := by
  exact ⟨rfl, rfl, fun h => Bool.noConfusion (show true = false from congrFun h ())⟩

/-- A projection forgets its second operand, so the syntactic field list
can overstate the minimum when a constructor fails to reflect its inputs. -/
theorem projection :
    ¬ ExactSupport (fun w : Bool → Bool =>
      eval w (.combine (fun a _ => a) (.slot false) (.slot true))) [false,true] := by
  intro h
  have wrong := (h (fun _ => false) id).mp rfl true (by simp)
  exact Bool.false_ne_true wrong

end Mettapedia.Machines.DelayedResult
