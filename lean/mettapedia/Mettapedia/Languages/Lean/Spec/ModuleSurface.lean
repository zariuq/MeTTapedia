module

public import Mettapedia.Languages.Lean.Spec.ConstantRenaming
public import Mettapedia.Languages.Lean.Spec.Check

/-!
# Importing a checked module

A client can lack a name, see only its statement, or also see its body.
Giving a statement the wrong access bit can let an ordinary term use a
partial definition. A body can change conversion even when lookup of the
type gives the same answer. These are separate observations.

The meaning of the statement comes from the declaration that supplies it.
Names inside a dependent type travel with the type, including constants
under binders and projection labels. Literal names must be fixed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.ModuleSurface

open _root_.Lean (Name DefinitionSafety)
open Lean4Lean (VLevel)

inductive Access where
  | absent
  | statement
  | body
  deriving DecidableEq

def statement (c : ConstInfo) (restricted : Bool) : ConstInfo :=
  .axiomInfo c.name c.uvars c.type restricted

/-- Among one-bit headers the least restriction preserving every
caller permission hides a partial value behind the unsafe bit. -/
theorem restriction_iff (c : ConstInfo) (b : Bool) :
    (∀ s, constAllowed s (statement c b) → constAllowed s c) ↔
      ((c.isUnsafe || c.isPartial) = true → b = true) := by
  constructor
  · intro admits marked
    cases b with
    | true => rfl
    | false =>
      have ok := admits .safe (by simp [constAllowed, statement, ConstInfo.isUnsafe, ConstInfo.isPartial])
      rcases Bool.or_eq_true_iff.mp marked with h | h
      · cases ok.1 h
      · exact (ok.2 h rfl).elim
  · intro enough s use
    constructor
    · exact fun h => use.1 (enough (Bool.or_eq_true_iff.mpr (.inl h)))
    · intro h eq
      have forced := use.1 (enough (Bool.or_eq_true_iff.mpr (.inr h)))
      exact (by cases eq; cases forced)

def header (c : ConstInfo) : ConstInfo :=
  statement c (c.isUnsafe || c.isPartial)

theorem shown (c : ConstInfo) : (header c).ShownOf c :=
  .statement c.name _ ((restriction_iff c _).mpr id)

def read (a : Access) (c : ConstInfo) : Option ConstInfo :=
  match a with
  | .absent => none
  | .statement => some (header c)
  | .body => some c

/-- Re-export through a second boundary cannot recover information. -/
def through : Access → Access → Access
  | .absent, _ | _, .absent => .absent
  | .body, .body => .body
  | _, _ => .statement

theorem read_twice (a b : Access) (c : ConstInfo) :
    (read a c).bind (read b) = read (through a b) c := by
  cases a <;> cases b <;> first | rfl | simp [read, through, header, statement,
    ConstInfo.isUnsafe, ConstInfo.isPartial, ConstInfo.name, ConstInfo.uvars, ConstInfo.type]

def view (p : Name → Access) (e : Env) : Env :=
  { e with lookup := fun n => (e.lookup n).bind (read (p n)) }

theorem compose (p q : Name → Access) (e : Env) :
    view q (view p e) = view (fun n => through (p n) (q n)) e := by
  unfold view
  congr 1
  funext n
  change ((e.lookup n).bind (read (p n))).bind (read (q n)) =
    (e.lookup n).bind (read (through (p n) (q n)))
  cases h : e.lookup n with
  | none => rfl
  | some c => exact read_twice (p n) (q n) c

theorem included (p : Name → Access) (e : Env) : (view p e).View e := by
  intro n x h
  simp only [view, Option.bind_eq_some_iff] at h
  obtain ⟨c, hit, readHere⟩ := h
  refine ⟨c, hit, ?_⟩
  cases a : p n <;> rw [a] at readHere
  · contradiction
  · cases readHere; exact shown c
  · cases readHere; exact .all _

variable {p : Name → Access} {e : Env} {n : Name} {c : ConstInfo}
    {U : Nat} {s : DefinitionSafety} {ls ls' : List VLevel}
    {ext : Bool} {pg : ProjGuardPolicy} {eqs : Equation → Prop}
    {Γ : List LocalDecl} {t u A : Expr}

theorem no_body (hidden : p n ≠ .body) :
    Check.deltaJ (view p e) U s n ls = none := by
  unfold Check.deltaJ
  cases a : p n <;> first | exact (hidden a).elim | cases h : e.lookup n <;>
    simp [view, h, a, read, header, statement, ConstInfo.deltaValue?]

theorem lookup_statement (found : e.lookup n = some c)
    (visible : p n = .statement) (permitted : constAllowed s (header c)) :
    Check.constJ (view p e) U s n ls ls' = Check.constJ e U s n ls ls' := by
  have ok := (restriction_iff c _).mpr id s permitted
  have seen : (view p e).lookup n = some (header c) := by simp [view, found, visible, read]
  simp only [Check.constJ, seen, found, permitted, ok, true_and]
  rfl

/-- A client may be linked under fresh names. First undo that change
on every type, term and equation, then transport to the implementation. -/
theorem accepted (π : Equiv.Perm Name)
    (fixed : ∀ c ∈ natLitNames ++ strLitNames, π c = c)
    (client : TypedDefEq ext pg ((view p e).rename π)
      (fun r => eqs (r.rename π.symm)) U s (Γ.map (·.rename π))
      (t.rename π) (u.rename π) (A.rename π)) :
    TypedDefEq ext pg e eqs U s Γ t u A :=
  ((TypedDefEq.rename_iff π fixed).mp client).ofView (included p e) (fun _ h => h)

/-- A declaration under the same name can be absent, even when the
universe instantiation and type would be valid. -/
theorem missing (hidden : p n = .absent) :
    Check.constJ (view p e) U s n ls ls' = none := by
  cases h : e.lookup n <;> simp [Check.constJ, view, hidden, h, read]

theorem no_unmarked_partial (n : Name) (k : Nat) (A v : Expr) :
    ¬ ∀ s, constAllowed s (statement (.defnInfo n k A v .partial) false) →
      constAllowed s (.defnInfo n k A v .partial) := by
  rw [restriction_iff]
  simp [ConstInfo.isPartial]

end Mettapedia.Languages.Lean.Spec.ModuleSurface
