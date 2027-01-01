module

public import Mettapedia.Machines.SharedPrefixPublication
public import Mettapedia.Languages.Lean.Spec.SourceExpressions

/-!
# Delaying the components of a Lean name

An entry can hold an entire name or extend an earlier one. Numeric
and textual extensions are different constructors, including when a
printed component would look like a decimal numeral. Exact readback
observes both kinds. The reading for typed conversion, in contrast,
never inspects binder labels at all. Projection labels are significant.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Source.NameParts

open _root_.Lean (Name)
open Mettapedia.Machines
open SharedPrefixes
open VariableCells (answer addresses)

inductive Part where
  | text (s : String)
  | number (n : Nat)
  deriving DecidableEq

def extend (p : Name) : Part → Name
  | .text t => p.str t
  | .number n => p.num n

theorem faithful : Faithful extend := by
  intro u v a b same
  cases a <;> cases b <;> simp_all [extend]

theorem alternative (a : Part) : ∃ b, a ≠ b := by
  cases a with
  | text _ => exact ⟨.number 0, by simp⟩
  | number _ => exact ⟨.text "", by simp⟩

/-- An even payload denotes a number and needs no string lookup.
An odd payload addresses a whole component, of any length. -/
def unpack (bank : Nat → String) (payload : Nat) : Part :=
  if payload % 2 = 0 then .number (payload / 2) else .text (bank (payload / 2))

theorem even (bank : Nat → String) (n : Nat) :
    unpack bank (2 * n) = .number n := by
  simp [unpack]

theorem odd (bank : Nat → String) (i : Nat) :
    unpack bank (2 * i + 1) = .text (bank i) := by
  have div : (2 * i + 1) / 2 = i := by omega
  simp [unpack, div]

/-- At the tag-width boundary either kind can instead be supplied
as a root. No bound on a numeral in a Lean name is required. -/
theorem tag_fits (width i flag : Nat) (bit : flag < 2) :
    2 * i + flag < 2 ^ (width + 1) ↔ i < 2 ^ width := by
  rw [Nat.pow_succ]
  omega

variable {s : Shape Name} {data : Nat → Part} {m : Cache Name}

theorem shared_and_private (ok : Valid s extend data m) (key : Nat) :
    (answer data (publish s extend m key)).1 = value s extend data key ∧
    answer data (resolve s extend m key []) = value s extend data key ∧
    addresses data (publish s extend m key) = addresses data (resolve s extend m key []) := by
  exact ⟨(publishes s extend data m ok key).1, correct s extend data m ok key [],
    same_reads s extend data m key⟩

/-- Exact, relative to a fixed visible collection of previously
resolved names and one independent component per extending row. -/
theorem minimal (ok : Valid s extend data m) :
    (∀ i (q : ReadOnlyQuery.Program Nat Part Name),
      (∀ d, Valid s extend d m → answer d q = value s extend d i) →
      (addresses data (resolve s extend m i [])).length ≤ (addresses data q).length)
      ↔ Closed s m :=
  optimal_iff s extend data m faithful ok alternative

/-- Change just the names on binding occurrences. This also reaches
binders under metadata, projections, and the type and value of a let. -/
def relabel (f : Name → Name) : _root_.Lean.Expr → _root_.Lean.Expr
  | .app x y => .app (relabel f x) (relabel f y)
  | .lam n A b bi => .lam (f n) (relabel f A) (relabel f b) bi
  | .forallE n A b bi => .forallE (f n) (relabel f A) (relabel f b) bi
  | .letE n A x b flag => .letE (f n) (relabel f A) (relabel f x) (relabel f b) flag
  | .mdata md b => .mdata md (relabel f b)
  | .proj n i x => .proj n i (relabel f x)
  | e => e

theorem skips_labels (f : Name → Name) (us : List Name) (k : Nat) (e : _root_.Lean.Expr) :
    read us k (relabel f e) = read us k e := by
  induction e generalizing k <;> simp_all only [relabel, read]

theorem anonymous (us : List Name) (k : Nat) (e : _root_.Lean.Expr) :
    read us k (relabel (fun _ => .anonymous) e) = read us k e :=
  skips_labels _ _ _ _

/-- A comparison of Lean expressions by their erased core cannot
in general serve a request for the original binder. -/
theorem distinct_spelling (p : Name) (s : String) (n : Nat) :
    let a := _root_.Lean.Expr.lam (extend p (.text s)) (.sort .zero) (.bvar 0) .default
    let b := _root_.Lean.Expr.lam (extend p (.number n)) (.sort .zero) (.bvar 0) .default
    a ≠ b ∧ read [] 0 a = read [] 0 b := by
  simp [extend, read]

theorem projection_reads_name {u v : Name} (ne : u ≠ v) :
    read [] 1 (.proj u 0 (.bvar 0)) ≠ read [] 1 (.proj v 0 (.bvar 0)) := by
  simp [read, bind, ne]

end Mettapedia.Languages.Lean.Spec.Source.NameParts
