module

public import Mettapedia.GSLT.LanguageDef.SignatureIndexedABT

/-! # Scoped edits at a binding-tree position

A replacement written at the focus may use the binders crossed on the way
there. A replacement imported from the root must pass *over* those binders.
Both operations preserve the constructor's other fields. -/

@[expose] public section
namespace Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
namespace Position
variable {H : Type}

def prepend : List (Nat × Term H) → Fields H → Fields H
  | [], rest => rest
  | (d,t) :: xs, rest => .cons d t (prepend xs rest)

/-- A field position keeps the binding arities of the constructor, not the
number of constructor edges as a proxy for the number of binders. -/
inductive Context (H : Type) where
  | hole
  | child (head : H) (before : List (Nat × Term H)) (binders : Nat)
      (inside : Context H) (after : Fields H)

def Context.fill : Context H → Term H → Term H
  | .hole,t => t
  | .child h xs d c ys,t => .node h (prepend xs (.cons d (c.fill t) ys))

def Context.depth : Context H → Nat
  | .hole => 0
  | .child _ _ d c _ => d + c.depth

def Context.importTerm (c : Context H) (t : Term H) := Term.lift 0 c.depth t

mutual
theorem lift_scope (t : Term H) (n k a : Nat) (hk : k ≤ n) :
    Term.supportedAt (n+a) (Term.lift k a t) = Term.supportedAt n t := by
  cases t with
  | idx i =>
    by_cases h : i < k <;> simp [Term.lift, Term.supportedAt, h] <;> omega
  | node h fs => exact lift_fields_scope fs n k a hk

theorem lift_fields_scope (fs : Fields H) (n k a : Nat) (hk : k ≤ n) :
    Term.Fields.supportedAt (n+a) (Term.Fields.lift k a fs) =
      Term.Fields.supportedAt n fs := by
  cases fs with
  | nil => rfl
  | cons d t fs =>
    simp only [Term.Fields.supportedAt, Term.Fields.lift]
    rw [show n+a+d = n+d+a by omega, lift_scope t (n+d) (k+d) a (by omega),
      lift_fields_scope fs n k a hk]
end

mutual
/-- Removing the nearest newly crossed binder succeeds, including below the inserted
term's own binders. A captured index would instead make `dropAt?` fail. -/
theorem drop_lift (t : Term H) (k a : Nat) :
    Term.dropAt? k (Term.lift k (a+1) t) = some (Term.lift k a t) := by
  cases t with
  | idx i =>
    by_cases h : i < k
    · simp [Term.lift, Term.dropAt?, h]
    · have h₁ : ¬ i + (a+1) < k := by omega
      have h₂ : i + (a+1) ≠ k := by omega
      simp [Term.lift, Term.dropAt?, h,h₁,h₂]
  | node h fs => simp [Term.lift, Term.dropAt?, drop_fields_lift fs k a]

theorem drop_fields_lift (fs : Fields H) (k a : Nat) :
    Term.Fields.dropAt? k (Term.Fields.lift k (a+1) fs) = some (Term.Fields.lift k a fs) := by
  cases fs with
  | nil => rfl
  | cons d t fs => simp [Term.Fields.lift, Term.Fields.dropAt?, drop_lift t (k+d) a,
      drop_fields_lift fs k a]
end

mutual
theorem lift_zero (t : Term H) (k : Nat) : Term.lift k 0 t = t := by
  cases t with
  | idx i => simp [Term.lift]
  | node h fs => simp [Term.lift, lift_fields_zero fs k]
theorem lift_fields_zero (fs : Fields H) (k : Nat) : Term.Fields.lift k 0 fs = fs := by
  cases fs with
  | nil => rfl
  | cons d t fs => simp [Term.Fields.lift,lift_zero t (k+d),lift_fields_zero fs k]
end

/-- Return to the outer scope, refusing a term that uses any of the
crossed binders. This is a partial inverse, not unchecked subtraction. -/
def exportTerm? (k : Nat) : Nat → Term H → Option (Term H)
  | 0,t => some t
  | a+1,t => (Term.dropAt? k t).bind (exportTerm? k a)

theorem export_lift (t : Term H) (k a : Nat) :
    exportTerm? k a (Term.lift k a t) = some t := by
  induction a with
  | zero => simp [exportTerm?,lift_zero]
  | succ a ih => simp [exportTerm?,drop_lift,ih]

private theorem prefix_scope (xs : List (Nat × Term H)) (fs : Fields H) (n : Nat) :
    Term.Fields.supportedAt n (prepend xs fs) =
      (Term.Fields.supportedAt n (prepend xs .nil) && Term.Fields.supportedAt n fs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨d,t⟩
    simp [prepend, Term.Fields.supportedAt, ih, Bool.and_assoc]

def Context.surrounds : Context H → Nat → Bool
  | .hole,_ => true
  | .child _ xs d c ys,n =>
    Term.Fields.supportedAt n (prepend xs .nil) && c.surrounds (n+d) &&
      Term.Fields.supportedAt n ys

theorem Context.scope_fill (c : Context H) (t : Term H) (n : Nat) :
    Term.supportedAt n (c.fill t) = (c.surrounds n && Term.supportedAt (n+c.depth) t) := by
  induction c generalizing n with
  | hole => simp [Context.fill,Context.surrounds,Context.depth]
  | child h xs d c ys ih =>
    rw [Context.fill, Term.supportedAt, prefix_scope]
    simp only [Context.surrounds, Context.depth, Term.Fields.supportedAt, ih, Nat.add_assoc]
    ac_rfl

theorem Context.import_scope (c : Context H) (t : Term H) (n : Nat) :
    Term.supportedAt n (c.fill (c.importTerm t)) = (c.surrounds n && Term.supportedAt n t) := by
  rw [c.scope_fill, Context.importTerm, lift_scope t n 0 c.depth (Nat.zero_le _)]

private theorem conform_replace (xs : List (Nat × Term H)) (d : Nat) (ys : Fields H)
    (sig : H → List Nat) (ds : List Nat) (u v : Term H) (good : Term.conforms sig v = true)
    (old : Term.Fields.conforms sig ds (prepend xs (.cons d u ys)) = true) :
    Term.Fields.conforms sig ds (prepend xs (.cons d v ys)) = true := by
  induction xs generalizing ds with
  | nil =>
    cases ds with
    | nil => contradiction
    | cons hd tl =>
      simp only [prepend, Term.Fields.conforms, Bool.and_eq_true] at old ⊢
      exact ⟨⟨old.1.1,good⟩,old.2⟩
  | cons x xs ih =>
    rcases x with ⟨k,t⟩
    cases ds with
    | nil => contradiction
    | cons hd tl =>
      simp only [prepend, Term.Fields.conforms, Bool.and_eq_true] at old ⊢
      exact ⟨old.1, ih tl old.2⟩

private theorem focus_conforms (xs : List (Nat × Term H)) (d : Nat) (ys : Fields H)
    (sig : H → List Nat) (ds : List Nat) (t : Term H)
    (old : Term.Fields.conforms sig ds (prepend xs (.cons d t ys)) = true) :
    Term.conforms sig t = true := by
  induction xs generalizing ds with
  | nil =>
    cases ds with
    | nil => contradiction
    | cons hd tl =>
      simp only [prepend, Term.Fields.conforms, Bool.and_eq_true] at old
      exact old.1.2
  | cons x xs ih =>
    rcases x with ⟨k,s⟩
    cases ds with
    | nil => contradiction
    | cons hd tl =>
      simp only [prepend, Term.Fields.conforms, Bool.and_eq_true] at old
      exact ih tl old.2

theorem Context.conforms_fill (c : Context H) (sig : H → List Nat) (u v : Term H)
    (old : Term.conforms sig (c.fill u) = true) (new : Term.conforms sig v = true) :
    Term.conforms sig (c.fill v) = true := by
  induction c with
  | hole => exact new
  | child h xs d c ys ih =>
    apply conform_replace xs d ys sig (sig h) (c.fill u) (c.fill v) _ old
    exact ih (focus_conforms xs d ys sig (sig h) (c.fill u) old)

end Position
end Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
