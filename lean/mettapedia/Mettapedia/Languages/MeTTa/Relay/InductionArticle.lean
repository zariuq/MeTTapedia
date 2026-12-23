module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyPaths

/-!
# Checking an induction path readout

A row includes the constructor's entire scoped telescope and the
proposed paths for its nonparameter fields. The receiver checks the
parameter prefix, the full target, and the paths. This is not a
checker for universe formation or an authority to add declarations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.InductionArticle

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Declaration.IndexedFamily Paths

abbrev Term (n : ℕ) := Tm ℕ n

def arity : {n : ℕ} → Term n → Option ℕ
  | _, .pi _ t => (arity t).map Nat.succ
  | _, .head _ => some 0
  | _, _ => none

def agrees : ℕ → {n : ℕ} → Term n → Term n → Bool
  | 0, _, _, _ => true
  | k+1, _, .pi a b, .pi c d => decide (a = c) && agrees k b d
  | _+1, _, _, _ => false

structure Entry where
  label : DeclName
  body : Term 0
  printed : List Shape
  deriving DecidableEq

structure Article where
  name : DeclName
  params : ℕ
  kind : Term 0
  constructors : List Entry
  deriving DecidableEq

def checkRow (d : Article) (width : ℕ) (e : Entry) : Bool :=
  if agrees d.params d.kind e.body then
    match fields d.name width d.params e.body with
    | some qs => decide (qs = List.replicate d.params .data ++ e.printed)
    | none => false
  else false

def verify (d : Article) : Bool :=
  match arity d.kind with
  | none => false
  | some width =>
      d.params ≤ width && absent d.name d.kind &&
        decide (d.name :: d.constructors.map Entry.label).Nodup &&
        d.constructors.all (checkRow d width)

inductive Common : ℕ → {n : ℕ} → Term n → Term n → Prop where
  | zero {n : ℕ} (a b : Term n) : Common 0 a b
  | more {k n : ℕ} (a : Term n) {b c : Term (n+1)} :
      Common k b c → Common (k+1) (.pi a b) (.pi a c)

theorem agrees_iff {k n : ℕ} {a b : Term n} :
    agrees k a b = true ↔ Common k a b := by
  constructor
  · intro h
    induction k generalizing n with
    | zero => exact .zero _ _
    | succ k ih =>
      cases a <;> try simp [agrees] at h
      cases b <;> simp [agrees] at h
      obtain ⟨rfl,more⟩ := h
      exact .more _ (ih more)
  intro h
  induction h <;> simp_all [agrees]

def Valid (d : Article) : Prop :=
  ∃ width, arity d.kind = some width ∧ d.params ≤ width ∧ FreeOf d.name d.kind ∧
    (d.name :: d.constructors.map Entry.label).Nodup ∧
    ∀ e ∈ d.constructors, Common d.params d.kind e.body ∧
      Telescope d.name width d.params e.body (List.replicate d.params .data ++ e.printed)

theorem row_iff (d : Article) (width : ℕ) (e : Entry) :
    checkRow d width e = true ↔ Common d.params d.kind e.body ∧
      Telescope d.name width d.params e.body (List.replicate d.params .data ++ e.printed) := by
  rw [← agrees_iff, ← fields_iff]
  unfold checkRow
  cases agrees d.params d.kind e.body <;> cases fields d.name width d.params e.body <;> simp

theorem verify_iff (d : Article) : verify d = true ↔ Valid d := by
  unfold verify Valid
  cases arity d.kind <;> simp [List.all_eq_true, row_iff, absent_iff,and_assoc]

theorem verify_positive {d : Article} (yes : verify d = true) :
    ∃ width, arity d.kind = some width ∧ ∀ e ∈ d.constructors,
      Nonempty (ConstructorType d.name width e.body) := by
  obtain ⟨width,h,_,_,_,rows⟩ := (verify_iff d).mp yes
  exact ⟨width,h,fun e he => constructor_positive _ _ _
    ((fields_iff ..).mpr (rows e he).2)⟩

/-- Two accepted reports cannot claim different paths for the same
body in the same context. This includes unused ordinary fields. -/
theorem deterministic {d : Article} {w : ℕ} {a b : Entry}
    (eq : a.body = b.body) (ha : checkRow d w a = true) (hb : checkRow d w b = true) :
    a.printed = b.printed := by
  have x := (fields_iff ..).mpr ((row_iff ..).mp ha).2
  have y := (fields_iff ..).mpr ((row_iff ..).mp hb).2
  rw [eq,y] at x
  exact (List.append_cancel_left (Option.some.inj x)).symm

end Mettapedia.Languages.MeTTa.Relay.InductionArticle
