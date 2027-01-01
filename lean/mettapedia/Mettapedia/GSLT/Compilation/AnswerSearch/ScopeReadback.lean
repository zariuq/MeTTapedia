module

public import Mettapedia.GSLT.Compilation.AnswerSearch.ScopeSyntax

/-!
# Reading back numbered binding syntax

An index is a nonnegative integer. A node begins with a constructor
number and stores a chain of fields. Each field records its own binder
width, the body under those binders, and the remaining fields.
The decoder checks this representation and the constructor table.
Open terms keep their free indices. Scope and sort checking belong
to the language that supplies the signature.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.Scoped.Syntax

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Term Fields)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)

variable {K : Type}

mutual
  def read (lookup : Nat → Option K) : Atom → Option (Term K)
    | .grounded (.int (.ofNat i)) => some (.idx i)
    | .expression (.grounded (.int (.ofNat n)) :: fields) =>
        (lookup n).bind fun k => Term.node k <$> readFields lookup fields
    | _ => none
  termination_by a => sizeOf a

  def readFields (lookup : Nat → Option K) : List Atom → Option (Fields K)
    | [] => some .nil
    | [.grounded (.int (.ofNat width)), body, .expression rest] =>
        (read lookup body).bind fun t => Fields.cons width t <$> readFields lookup rest
    | _ => none
  termination_by fields => sizeOf fields
end

variable {index : K → Nat} {lookup : Nat → Option K}

/-- Every field and index is recovered, with no bound on nesting. -/
theorem read_numbered (law : ∀ a, lookup (index a) = some a) (a : Term K) :
    read lookup (numbered index a) = some a := by
  unfold numbered
  induction a using Term.rec
    (motive_2 := fun fs =>
      readFields lookup (encodeFields (fun k args => numeral (index k) :: args) fs) = some fs) with
  | idx i => rw [encode,numeral,read]
  | node k fs ih => rw [encode,numeral,read,law]; simp [ih]
  | nil => rw [encodeFields,readFields]
  | cons n t ts body rest => rw [encodeFields,numeral,readFields,body]; simp [rest]

/-- A successful read recovers the original atom when the table
accepts only canonical constructor numbers. -/
theorem numbered_read (canonical : ∀ {n k}, lookup n = some k → index k = n)
    {a : Atom} {t : Term K} (hit : read lookup a = some t) : numbered index t = a := by
  unfold numbered
  induction t using Term.rec
    (motive_2 := fun fs => ∀ {xs}, readFields lookup xs = some fs →
      encodeFields (fun k args => numeral (index k) :: args) fs = xs) generalizing a with
  | idx i =>
    rw [read.eq_def] at hit
    split at hit
    · cases hit
      rfl
    · simp [Option.bind_eq_some_iff] at hit
    · cases hit
  | node k fs ih =>
    rw [read.eq_def] at hit
    split at hit
    · cases hit
    · obtain ⟨_,tag,children⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨_,decoded,eq⟩ := Option.map_eq_some_iff.mp children
      cases eq
      rw [encode,canonical tag,ih decoded]
      rfl
    · cases hit
  | nil =>
    rename_i xs decoded
    rw [readFields.eq_def] at decoded
    split at decoded
    · rfl
    · simp [Option.bind_eq_some_iff] at decoded
    · cases decoded
  | cons n t ts body rest =>
    rename_i xs decoded
    rw [readFields.eq_def] at decoded
    split at decoded
    · cases decoded
    · obtain ⟨_,first,more⟩ := Option.bind_eq_some_iff.mp decoded
      obtain ⟨_,others,eq⟩ := Option.map_eq_some_iff.mp more
      cases eq
      rw [encodeFields,body first,rest others]
      rfl
    · cases decoded

theorem read_iff (law : ∀ a, lookup (index a) = some a)
    (canonical : ∀ {n k}, lookup n = some k → index k = n) (a : Atom) (t : Term K) :
    read lookup a = some t ↔ numbered index t = a := by
  constructor
  · exact numbered_read canonical
  · rintro rfl
    exact read_numbered law t

/-- Under both table laws, failure characterizes precisely the atoms
outside the range of the encoder. -/
theorem read_none_iff (law : ∀ a, lookup (index a) = some a)
    (canonical : ∀ {n k}, lookup n = some k → index k = n) (a : Atom) :
    read lookup a = none ↔ ∀ t, numbered index t ≠ a := by
  constructor
  · intro fail t eq
    have hit := (read_iff law canonical a t).mpr eq
    rw [fail] at hit
    cases hit
  · intro outside
    cases hit : read lookup a with
    | none => rfl
    | some t => exact (outside t (numbered_read canonical hit)).elim

/-- Even a nullary node detects an alias in the constructor table. -/
theorem canonical_iff :
    (∀ {n k}, lookup n = some k → index k = n) ↔
      ∀ {a t}, read lookup a = some t → numbered index t = a := by
  constructor
  · exact fun canonical _ _ hit => numbered_read canonical hit
  · intro roundTrip n k tag
    have leaf : read lookup (.expression [numeral n]) = some (.node k .nil) := by
      rw [numeral,read,tag,readFields]
      rfl
    have eq := roundTrip leaf
    exact numeral_injective (List.cons.inj (Atom.expression.inj eq)).1

namespace ReadbackControls

/-- The two sibling fields bind two and zero variables respectively.
The nested node binds one and retains a reference to an outer scope. -/
theorem nested {n : Nat} {k : K} (tag : lookup n = some k) :
    read lookup (.expression [numeral n,numeral 2,numeral 1,
      .expression [numeral 0,.expression [numeral n,numeral 1,numeral 4,.expression []],
        .expression []]]) =
      some (.node k (.cons 2 (.idx 1) (.cons 0 (.node k (.cons 1 (.idx 4) .nil)) .nil))) := by
  simp only [numeral,read,readFields,tag]
  rfl

theorem unknown {n : Nat} (miss : lookup n = none) (fields : List Atom) :
    read lookup (.expression (numeral n :: fields)) = none := by
  rw [numeral,read,miss]
  rfl

theorem negative_index (lookup : Nat → Option K) (n : Nat) :
    read lookup (.grounded (.int (.negSucc n))) = none := by
  rw [read.eq_def]

/-- A missing field tail, a scalar tail, a negative width and a host
variable in place of a body are all rejected under a known tag. -/
theorem malformed {n : Nat} {k : K} (tag : lookup n = some k) (t : Atom) :
    read lookup (.expression [numeral n,numeral 1,t]) = none ∧
    read lookup (.expression [numeral n,numeral 1,t,numeral 0]) = none ∧
    read lookup (.expression [numeral n,.grounded (.int (.negSucc 0)),t,.expression []]) = none ∧
    read lookup (.expression [numeral n,numeral 1,.var "x",.expression []]) = none := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    simp only [numeral,read,readFields,tag]
    rfl

end ReadbackControls

end Mettapedia.GSLT.Compilation.AnswerSearch.Scoped.Syntax
