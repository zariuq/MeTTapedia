module

public import Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTaInvocation
public import Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTaCollection

/-!
# Ordinary reductions between collector operations

A computation offers a family of replacements for one ready alternative.
A replacement publishes a world and a bag of continuations together.
Selection is nondeterministic. A bag with no continuations implements
failure. An empty family of offers leaves the computation waiting.

Invocation reads an opened equation head through the fixed contextual
Transform rule. Its body address selects the continuation in the program
at entry. The scheduler retains the other alternatives, including their
unresolved equations, until it can decide them. Reading a space, running
syntax and observation of answer spaces have separate frontier rules.
-/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTa.Transitions

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open SourceLanguage Collection

abbrev Knowledge := List (Constraint keys [] ())
abbrev Store := World keys [] ()
abbrev Alternative (T : Type) := Branch keys [] () T
abbrev Offer (T : Type) := Store → Multiset (Alternative T) → Prop

variable {T : Type} (p : Program keys [] () T) (w : Store) (K : Knowledge)

/-- Position within the entered program. Each position owns its body,
even when two bodies or two heads agree. -/
def selectable (arg : Datum) (i : Fin p.equations.length) : Prop :=
  Invocation.Admitted runtimeNodes Finset.univ i K arg
    (fun j => instantiate (copyAt keys w.scope) (p.equations.get j).lhs)
    (fun j => token j.val)

theorem some_selectable (arg : Datum) :
    (∃ i, selectable p w K arg i) ↔
      ∃ e ∈ p.equations, Solvable (K ++ [(instantiate (copyAt keys w.scope) e.lhs, arg)]) := by
  simp only [selectable, Invocation.read_iff, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, ok⟩
    exact ⟨_, List.get_mem _ i, ok⟩
  · rintro ⟨e, mem, ok⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp mem
    exact ⟨i, ok⟩

/-- A removal can use a row after the row's private knowledge has
been opened alongside its atom. -/
def removable (pattern : Datum) (r : Row keys [] ()) : Prop :=
  Invocation.Admitted runtimeNodes {()} () (K ++ copyStore w.scope r.store)
    (instantiate (copyAt keys w.scope) r.atom) (fun _ => pattern) (fun _ => r.atom)

theorem removable_iff (pattern : Datum) (r : Row keys [] ()) :
    removable w K pattern r ↔ Solvable (K ++ rowUse w.scope r pattern) := by
  simp [removable, Invocation.read_iff, rowUse, List.append_assoc]

def emit (next : Store) (bs : Multiset (Alternative T)) : Offer T :=
  fun world branches => world = next ∧ branches = bs

def resume (focus : Focus keys [] () T) (fs : List (Frame keys [] () T))
    (ps : List (Datum × Comp keys [] () T)) : Offer T :=
  emit w {⟨K, focus, fs, ps⟩}

variable (fs : List (Frame keys [] () T)) (ps : List (Datum × Comp keys [] () T))

/-- Dispatch enumerates continuations by position. Tentative branches
carry the head constraint, including when its solution is pending. -/
def alternatives (arg : Datum) : List (Alternative T) :=
  List.ofFn fun i : Fin p.equations.length =>
    let e := p.equations.get i
    let fresh := copyAt keys w.scope
    ⟨K ++ [(instantiate fresh e.lhs, arg)], .eval (e.rhs.inst fresh), fs, ps⟩

theorem alternatives_eq (D : Discipline RuntimeSig [] ()) (p : Program keys [] () D.Ty)
    (fs : List (Frame keys [] () D.Ty)) (ps : List (Datum × Comp keys [] () D.Ty))
    (arg : Datum) :
    alternatives p w K fs ps arg = p.equations.map (callBranch D w.scope K arg fs ps) := by
  apply List.ext_get
  · simp [alternatives]
  · intro i hi hj
    simp [alternatives, callBranch]

def dispatch (arg : Datum) : Offer T :=
  fun dest out =>
    ((∃ i, selectable p w K arg i) ∧ emit w.fresh (alternatives p w K fs ps arg) dest out) ∨
    ((¬ ∃ i, selectable p w K arg i) ∧ resume w K (.value arg) fs ps dest out)

/-- A force consumes one pending cell and installs its memo continuation.
When no such cell remains, dereferencing is through the branch knowledge. -/
def demand (x : Datum) : Offer T :=
  fun dest out =>
    (∃ left cell suspended right, ps = left ++ (cell, suspended) :: right ∧
      EntailsEq K x cell ∧ resume w K (.eval suspended) (.memo cell :: fs) (left ++ right) dest out) ∨
    ((¬ ∃ e ∈ ps, EntailsEq K x e.1) ∧ resume w K (.value x) fs ps dest out)

/-- Once the selected cell has returned, reading it needs no further
lookup in the world's program. At every future model of the branch
the handle reads as the value that was memoized. -/
theorem reuse (cell v : Datum) (extra : Knowledge)
    (consumed : ∀ e ∈ ps, ¬ EntailsEq (K ++ [(cell,v)] ++ extra) cell e.1) :
    let later := K ++ [(cell,v)] ++ extra
    (∀ dest out, demand w later fs ps cell dest out ↔
      dest = w ∧ out = {⟨later, .value cell, fs, ps⟩}) ∧
      EntailsEq later cell v := by
  constructor
  · intro dest out
    constructor
    · rintro (⟨left, x, c, right, split, bound, _⟩ | ⟨_, result⟩)
      · exact (consumed (x,c) (by rw [split]; simp) bound).elim
      · exact result
    · exact fun h => .inr ⟨fun ⟨e, mem, bound⟩ => consumed e mem bound, h⟩
  · intro V d θ solves
    exact (models_singleton ..).mp ((models_append ..).mp ((models_append ..).mp solves).1).2

def withdraw (sp pat : Datum) (k : Comp keys [] () T) : Offer T :=
  fun dest out => ∃ h, Determines K sp h ∧
    ((∃ r rest, w.spaces h = r ::ₘ rest ∧ removable w K pat r ∧
      resume {w.fresh with spaces := setSpace w.spaces h rest}
        (K ++ rowUse w.scope r pat) (.eval k) fs ps dest out) ∨
    ((¬ ∃ r ∈ w.spaces h, removable w K pat r) ∧ resume w K (.eval k) fs ps dest out))

variable (D : Discipline RuntimeSig [] ()) (p' : Program keys [] () D.Ty) (supply : Nat → Region)

/-- The ordinary part of a frontier turn, by decomposition of its focus. -/
def offers (b : Alternative D.Ty) : Offer D.Ty :=
  let k := b.store
  let stack := b.frames
  let cells := b.pending
  match b.focus with
  | .eval (.apply t) => dispatch p' w k stack cells t
  | .eval (.ret v) => resume w k (.value v) stack cells
  | .eval (.choice c d) => emit w { {b with focus := .eval c}, {b with focus := .eval d} }
  | .eval .fail => emit w 0
  | .eval (.let_ site x c body) =>
      resume w k (.eval c) (.bindTo site x body :: stack) cells
  | .eval (.check ty c) => resume w k (.eval c) (.checkAt ty :: stack) cells
  | .eval (.new site x body) =>
      let fresh := openAt keys site w.scope
      resume {w.fresh with handles := w.handles + 1}
        (k ++ [(instantiate fresh x, Rigid.includeTerm (fam keys) (supply w.handles))])
        (.eval (body.inst fresh)) stack cells
  | .eval (.add sp t body) => fun dest out => ∃ h, Determines k sp h ∧
      resume {w with spaces := setSpace w.spaces h (w.spaces h + {⟨t, k⟩})} k
        (.eval body) stack cells dest out
  | .eval (.remove sp pat body) => withdraw w k stack cells sp pat body
  | .eval (.delay site x c body) =>
      let fresh := openAt keys site w.scope
      resume w.fresh k (.eval (body.inst fresh)) stack ((instantiate fresh x, c) :: cells)
  | .eval (.force cell) => demand w k stack cells cell
  | .value v =>
      match stack with
      | .bindTo site x body :: more =>
        let fresh := openAt keys site w.scope
        resume w.fresh (k ++ [(instantiate fresh x, v)]) (.eval (body.inst fresh)) more cells
      | .checkAt ty :: more => fun dest out =>
        ((∀ g, Reads k v g → D.admits ty g) ∧ resume w k (.value v) more cells dest out) ∨
        ((∀ g, Reads k v g → ¬ D.admits ty g) ∧ resume w k (.refused v ty) [] cells dest out)
      | .memo cell :: more => resume w (k ++ [(cell, v)]) (.value v) more cells
      | [] => fun _ _ => False
  | _ => fun _ _ => False

variable {D p' supply w} {b : Alternative D.Ty} {dest : Store} {out : Multiset (Alternative D.Ty)}

/-- Completeness under the frontier's division of work. The collector
handles the two special requests excluded here. -/
theorem of_move {root : Prop} (allowed : permitsMove (D := D) root b.focus)
    (step : Move D p' supply w b dest out) :
    offers w D p' supply b dest out := by
  cases step with
  | apply k t fs ps hit =>
    exact .inl ⟨(some_selectable ..).mpr hit, rfl, by rw [alternatives_eq]⟩
  | unmatched k t fs ps miss =>
    exact .inr ⟨fun hit => by
      obtain ⟨e, mem, solves⟩ := (some_selectable ..).mp hit
      exact miss e mem solves, rfl, rfl⟩
  | run _ t => exact (allowed.1 ⟨t, .inr (.inr rfl)⟩).elim
  | query => exact Bool.noConfusion allowed.2.1
  | add _ _ _ _ _ _ h addr => exact ⟨h, addr, rfl, rfl⟩
  | remove k _ pat _ _ _ h addr r rest split fits =>
    exact ⟨h, addr, .inl ⟨r, rest, split, (removable_iff ..).mpr fits, rfl, rfl⟩⟩
  | removeAbsent k _ pat _ _ _ h addr none =>
    exact ⟨h, addr, .inr ⟨fun ⟨r, mem, fits⟩ =>
      none r mem ((removable_iff ..).mp fits), rfl, rfl⟩⟩
  | admitted _ _ _ _ _ yes => exact .inl ⟨yes, rfl, rfl⟩
  | refused _ _ _ _ _ no => exact .inr ⟨no, rfl, rfl⟩
  | forcePending _ _ cell c _ left right eq =>
    exact .inl ⟨left, cell, c, right, rfl, eq, rfl, rfl⟩
  | forceDone _ _ _ _ none => exact .inr ⟨fun ⟨e, mem, eq⟩ => none e mem eq, rfl, rfl⟩
  | ret | letStart | letBind | choice | fail | new | checkStart | delay | memo => exact ⟨rfl, rfl⟩

/-- Reflection does not require the scheduler to pick any particular
order among enabled alternatives. -/
theorem to_move (step : offers w D p' supply b dest out) :
    Move D p' supply w b dest out := by
  rcases b with ⟨k, focus, stack, cells⟩
  cases focus with
  | refused => exact False.elim step
  | value v =>
    cases stack with
    | nil => exact False.elim step
    | cons top more =>
      cases top with
      | bindTo => rcases step with ⟨rfl, rfl⟩; exact .letBind ..
      | memo => rcases step with ⟨rfl, rfl⟩; exact .memo ..
      | checkAt =>
        rcases step with (⟨yes, rfl, rfl⟩ | ⟨no, rfl, rfl⟩)
        · exact .admitted _ _ _ _ _ _ yes
        · exact .refused _ _ _ _ _ _ no
  | eval c =>
    cases c with
    | apply arg =>
      rcases step with (⟨some, rfl, rfl⟩ | ⟨none, rfl, rfl⟩)
      · rw [alternatives_eq]
        exact .apply _ _ _ _ _ ((some_selectable ..).mp some)
      · exact .unmatched _ _ _ _ _ fun e inside fit =>
          none ((some_selectable ..).mpr ⟨e, inside, fit⟩)
    | ret => rcases step with ⟨rfl, rfl⟩; exact .ret ..
    | choice => rcases step with ⟨rfl, rfl⟩; exact .choice ..
    | fail => rcases step with ⟨rfl, rfl⟩; exact .fail ..
    | let_ => rcases step with ⟨rfl, rfl⟩; exact .letStart ..
    | new => rcases step with ⟨rfl, rfl⟩; exact .new ..
    | check => rcases step with ⟨rfl, rfl⟩; exact .checkStart ..
    | delay => rcases step with ⟨rfl, rfl⟩; exact .delay ..
    | add =>
      rcases step with ⟨h, addr, rfl, rfl⟩
      exact .add _ _ _ _ _ _ _ h addr
    | remove =>
      rcases step with ⟨h, addr, ⟨r, rest, split, hit, rfl, rfl⟩ | ⟨none, rfl, rfl⟩⟩
      · exact .remove _ _ _ _ _ _ _ h addr r rest split ((removable_iff ..).mp hit)
      · exact .removeAbsent _ _ _ _ _ _ _ h addr fun r mem fits =>
          none ⟨r, mem, (removable_iff ..).mpr fits⟩
    | force =>
      rcases step with (⟨left, cell, c, right, rfl, eq, rfl, rfl⟩ | ⟨none, rfl, rfl⟩)
      · exact .forcePending _ _ _ cell c _ left right eq
      · exact .forceDone _ _ _ _ _ fun e mem bound => none ⟨e, mem, bound⟩
    | query | run => exact False.elim step

end Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTa.Transitions
