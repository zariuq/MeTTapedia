module

public import Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTaExecution

/-!
# Installing and entering equations in the shared world

A program is read from the addressed space, with one clause for each
visible equation. The source space is a multiset, so every enumeration is
allowed. A caller that observes order must also supply an itinerary.
Each stored schema is read in its principal environment. This reading
requires those environments to exist. It does not silently omit a row
whose constraints are still unresolved.

The program selected at a turn is used to prepare its alternatives.
Subsequent calls consult the changed space, including after a withdrawal.
-/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTa.Live

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open SourceLanguage Collection

abbrev Record := Row keys [] ()
abbrev Space := Multiset Record

def write (lhs rhs : Datum) : Datum :=
  .op (.inl (.inl (.tup 3))) (.cons (runtimeSymbol "=") (.cons lhs (.cons rhs .nil)))

def parts (t : Datum) :
    Option { e : Datum × Datum // t = write e.1 e.2 } :=
  match t with
  | .op (.inl (.inl (.tup 3))) (.cons (.op (.inl (.inl (.sym name))) .nil)
      (.cons l (.cons r .nil))) =>
    if h : name = "=" then some ⟨(l,r), by subst name; rfl⟩ else none
  | _ => none

def read (t : Datum) := (parts t).map Subtype.val

@[simp] theorem read_write (l r : Datum) : read (write l r) = some (l,r) := by
  rfl

theorem read_iff (t l r : Datum) : read t = some (l,r) ↔ t = write l r := by
  constructor
  · intro h
    obtain ⟨⟨⟨x,y⟩, eq⟩, _, same⟩ := Option.map_eq_some_iff.mp h
    cases same
    exact eq
  · rintro rfl
    exact read_write _ _

def Materializes (r : Record) (text : Datum) :=
  ∃ θ, Principal r.store θ ∧ instantiate θ r.atom = text

theorem materializes_empty (text : Datum) : Materializes ⟨text, []⟩ text := by
  refine ⟨fun n => generator (fam keys) n, ⟨?_, ?_⟩, ?_⟩
  · intro e h
    contradiction
  · exact fun _ σ _ n => instantiate_generator σ n
  · exact instantiate_identity _

variable {T : Type} (activate : Datum → Comp keys [] () T)

/-- Clause sites within one reading are distinct, including for
duplicates. Neither an atom's position nor its spelling is a persistent
identity across edits. -/
inductive Installed : Space → List (Equation keys [] () T) → Prop where
  | empty : Installed 0 []
  | data {r text rows es} (known : Materializes r text) (other : read text = none)
      (rest : Installed rows es) : Installed (r ::ₘ rows) es
  | equation {r l b rows es} (known : Materializes r (write l b))
      (rest : Installed rows es) :
      Installed (r ::ₘ rows) (⟨[es.length], l, activate b⟩ :: es)

def library (self : Region) (w : World keys [] ()) (p : Program keys [] () T) : Prop :=
  p.reflect = activate ∧ Installed activate (w.spaces self) p.equations

variable {activate} {self : Region} {w : World keys [] ()} {p : Program keys [] () T}

theorem other_space (atEntry : library activate self w p) (h : Region) (apart : self ≠ h)
    (changed : Space) :
    library activate self {w with spaces := setSpace w.spaces h changed} p := by
  exact ⟨atEntry.1, by simpa only [setSpace_other _ _ apart] using atEntry.2⟩

theorem add_equation (atEntry : library activate self w p) (r : Record) (l b : Datum)
    (known : Materializes r (write l b)) :
    library activate self {w with spaces := setSpace w.spaces self (w.spaces self + {r})}
      {p with equations := ⟨[p.equations.length], l, activate b⟩ :: p.equations} := by
  refine ⟨atEntry.1, ?_⟩
  simp only [setSpace_same, add_comm _ ({r} : Space), Multiset.singleton_add]
  exact .equation known atEntry.2

theorem installed_total (activate : Datum → Comp keys [] () T) (rows : Space)
    (known : ∀ r ∈ rows, ∃ t, Materializes r t) : ∃ es, Installed activate rows es := by
  induction rows using Multiset.induction_on with
  | empty => exact ⟨[], .empty⟩
  | cons r rs ih =>
    obtain ⟨t, ready⟩ := known r (Multiset.mem_cons_self ..)
    obtain ⟨es, rest⟩ := ih (fun s mem => known s (Multiset.mem_cons_of_mem mem))
    cases h : read t with
    | none => exact ⟨es, .data ready h rest⟩
    | some pair =>
      obtain ⟨l,b⟩ := pair
      rw [(read_iff ..).mp h] at ready
      exact ⟨_, .equation ready rest⟩

theorem entered_then_installed (atEntry : library activate self w p)
    (arg l b : Datum) (r : Record) (known : Materializes r (write l b))
    (K : Transitions.Knowledge) (frames : List (Frame keys [] () T))
    (pending : List (Datum × Comp keys [] () T)) :
    let later := {w with spaces := setSpace w.spaces self (w.spaces self + {r})}
    let added : Equation keys [] () T := ⟨[p.equations.length], l, activate b⟩
    let updated := {p with equations := added :: p.equations}
    library activate self later updated ∧
      Transitions.alternatives updated later K frames pending arg =
        ⟨K ++ [(instantiate (copyAt keys w.scope) l, arg)],
          .eval ((activate b).inst (copyAt keys w.scope)), frames, pending⟩ ::
          Transitions.alternatives p w K frames pending arg := by
  refine ⟨add_equation atEntry r l b known, ?_⟩
  simp [Transitions.alternatives, List.ofFn_succ]

theorem no_equations {rows : Space} {es : List (Equation keys [] () T)}
    (compiled : Installed activate rows es)
    (inert : ∀ r ∈ rows, ∀ text, Materializes r text → read text = none) :
    es = [] := by
  induction compiled with
  | empty => rfl
  | data _ _ _ ih => exact ih fun r mem => inert r (Multiset.mem_cons_of_mem mem)
  | equation known _ _ =>
    have h := inert _ (Multiset.mem_cons_self ..) _ known
    rw [read_write] at h
    contradiction

/-- At first dispatch after removing the last equation the original
expression is the unique continuation. Any caller stack is retained. -/
theorem last_removed (atEntry : library activate self w p)
    (inert : ∀ r ∈ w.spaces self, ∀ text, Materializes r text → read text = none)
    (K : Transitions.Knowledge) (frames : List (Frame keys [] () T))
    (pending : List (Datum × Comp keys [] () T)) (arg : Datum)
    (dest : World keys [] ()) (out : Multiset (Transitions.Alternative T)) :
    Transitions.dispatch p w K frames pending arg dest out ↔
      dest = w ∧ out = {⟨K, .value arg, frames, pending⟩} := by
  unfold Transitions.dispatch
  rw [Transitions.some_selectable]
  simp [no_equations atEntry.2 inert, Transitions.resume, Transitions.emit]

/-- Every solution of a stored row is also a solution after reading its
principal image. This includes occurrences underneath binders. -/
theorem reading {r : Record} {text : Datum} (readable : Materializes r text)
    {V : Type} {decl : V → MetaArity RuntimeSig} (point : Assignment (fam keys) decl)
    (solves : Models point r.store) :
    instantiate point text = instantiate point r.atom := by
  obtain ⟨θ, primary, rfl⟩ := readable
  have comp : Assignment.compose point θ = point := funext (primary.2 decl point solves)
  rw [← Assignment.instantiate_compose, comp]

/-- Every newly admitted head contributes an additional dispatch option.
Any option previously selected remains present, even when the new head
is an exact duplicate. -/
theorem selection_after_add (atEntry : library activate self w p)
    (arg l b : Datum) (r : Record) (known : Materializes r (write l b))
    (K : Transitions.Knowledge) :
    let later := {w with spaces := setSpace w.spaces self (w.spaces self + {r})}
    let updated := {p with equations := ⟨[p.equations.length], l, activate b⟩ :: p.equations}
    library activate self later updated ∧
      ((∃ i, Transitions.selectable updated later K arg i) ↔
        Solvable (K ++ [(instantiate (copyAt keys w.scope) l, arg)]) ∨
          ∃ i, Transitions.selectable p w K arg i) := by
  refine ⟨add_equation atEntry r l b known, ?_⟩
  rw [Transitions.some_selectable, Transitions.some_selectable]
  simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]

variable {D : Discipline RuntimeSig [] ()}

/-- Source reductions and contextual offers consult the same current
space on each turn. The program itself may change along the path. -/
theorem executions_iff (activate : Datum → Comp keys [] () D.Ty) (self : Region)
    (supply : Nat → Region) (permit : Nat → Frontier.State D → Frontier.State D → Prop)
    (s t : Execution.Session D) (actions : List (Execution.Action D)) :
    (Execution.system (library activate self) supply permit .source).Exec s actions t ↔
      (Execution.system (library activate self) supply permit .transform).Exec s actions t :=
  Execution.executions_iff ..

end Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTa.Live
