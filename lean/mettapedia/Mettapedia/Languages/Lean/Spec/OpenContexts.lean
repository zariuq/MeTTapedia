module

public import Mettapedia.Languages.Lean.Spec.OpenRenaming

/-!
# A common registry for open terms

The name of a binder records its already opened domain, its optional
definition and how many identical binders were introduced earlier.
A registry stores each meaning in the scope of its older dependencies.
The code assigned to an occurrence need not be the same in all runs.
Here it is the position of its row, counted from the newest row.

Sound reuse needs a function from live names to meanings. Two distinct
names carrying the same meaning are harmless. Within a context even two
identical declarations must have different names.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.OpenTerms

open Check

variable {Γ Δ : List LocalDecl} {ρ : Nat → Nat}

def both (ρ : Nat → Nat) (p : Expr × Expr) := (ren ρ p.1, ren ρ p.2)

/-- A placement of all possible local queries, including missing indices. -/
structure Embeds (ρ : Nat → Nat) (Γ Δ : List LocalDecl) : Prop where
  inj : Function.Injective ρ
  type : ∀ i, localTy? Δ (ρ i) = (localTy? Γ i).map (ren ρ)
  value : ∀ i, localVal? Δ (ρ i) = (localVal? Γ i).map (both ρ)

def move (ρ : Nat → Nat) : LocalDecl → LocalDecl
  | .cdecl A => .cdecl (ren ρ A)
  | .ldecl A v => .ldecl (ren ρ A) (ren ρ v)

theorem Embeds.push (w : Embeds ρ Γ Δ) (d : LocalDecl) :
    Embeds (up ρ) (d :: Γ) (move ρ d :: Δ) where
  inj := up_injective w.inj
  type i := by
    cases i with
    | zero => cases d <;> simp only [up, localTy?, move, Option.map_some, ren_lift]
    | succ i =>
      rw [up, localTy?, localTy?, w.type]
      cases localTy? Γ i <;> simp only [Option.map_none, Option.map_some, ren_lift]
  value i := by
    cases i with
    | zero =>
      cases d <;> simp only [up, localVal?, move, Option.map_none, Option.map_some, both, ren_lift]
    | succ i =>
      rw [up, localVal?, localVal?, w.value]
      cases localVal? Γ i <;> simp only [Option.map_none, Option.map_some, both, ren_lift]

theorem Embeds.binder (w : Embeds ρ Γ Δ) (A : Expr) :
    Embeds (up ρ) (.cdecl A :: Γ) (.cdecl (ren ρ A) :: Δ) := w.push _

theorem Embeds.definition (w : Embeds ρ Γ Δ) (A v : Expr) :
    Embeds (up ρ) (.ldecl A v :: Γ) (.ldecl (ren ρ A) (ren ρ v) :: Δ) := w.push _

/-- A missing definition and a definition whose body happens to be
a variable are different observations. -/
abbrev Meaning := Expr × Option Expr

def meaning (ρ : Nat → Nat) : LocalDecl → Meaning
  | .cdecl A => (ren ρ A, none)
  | .ldecl A v => (ren ρ A, some (ren ρ v))

/-- The raw declaration at index i lives outside itself and all i
more recent binders. Number its free variables in the enclosing table. -/
def opened (ρ : Nat → Nat) (Γ : List LocalDecl) (i : Nat) : Option Meaning :=
  Γ[i]?.map (meaning (fun j => ρ (i+1+j)))

theorem opened_eq (ρ : Nat → Nat) (Γ : List LocalDecl) (i : Nat) :
    opened ρ Γ i =
      (localTy? Γ i).map fun A => (ren ρ A, (localVal? Γ i).map fun p => ren ρ p.1) := by
  induction Γ generalizing i ρ with
  | nil => simp [opened, localTy?]
  | cons d Γ ih =>
    cases i with
    | zero =>
      have inc : (fun j => ρ (0+1+j)) = ρ ∘ Nat.succ := by
        funext j
        simp [Nat.add_comm]
      cases d <;> simp only [opened, List.getElem?_cons_zero, Option.map_some, meaning, localTy?,
        localVal?, Option.map_none, lift_eq, compose, inc]
    | succ i =>
      have shift : opened ρ (d :: Γ) (i+1) = opened (ρ ∘ Nat.succ) Γ i := by
        unfold opened
        rw [List.getElem?_cons_succ]
        congr 2
        funext j
        simp only [Function.comp_apply]
        congr 1
        omega
      rw [shift, ih, localTy?, localVal?]
      cases localTy? Γ i <;> cases localVal? Γ i <;>
        simp only [Option.map_some, Option.map_none, lift_eq, compose]

theorem opened_type (ρ : Nat → Nat) (Γ : List LocalDecl) (i : Nat) :
    (opened ρ Γ i).map Prod.fst = (localTy? Γ i).map (ren ρ) := by
  rw [opened_eq]
  cases localTy? Γ i <;> rfl

theorem opened_value (ρ : Nat → Nat) (Γ : List LocalDecl) (i : Nat) :
    (opened ρ Γ i).bind (fun p => p.2.map (fun v => (v, p.1))) =
      (localVal? Γ i).map (both ρ) := by
  rw [opened_eq]
  cases h : localVal? Γ i with
  | none => cases localTy? Γ i <;> rfl
  | some p =>
    have together : localTy? Γ i = some p.2 := by
      clear ρ
      induction Γ generalizing i p with
      | nil => cases h
      | cons d Γ ih =>
        cases i with
        | zero => cases d <;> cases h; rfl
        | succ i =>
          rw [localVal?] at h
          obtain ⟨q, found, rfl⟩ := Option.map_eq_some_iff.mp h
          rw [localTy?, ih i q found]
          rfl
    rw [together]
    rfl

/-- Count older copies, including definitions only on equality of
both their domains and their bodies. -/
def copies (rows : Nat → Option Meaning) (i : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => copies rows i j + if i < j ∧ rows i = rows j then 1 else 0

theorem earlier {rows : Nat → Option Meaning} {i j : Nat}
    (lt : i < j) (same : rows i = rows j) (n : Nat) :
    copies rows j n ≤ copies rows i n ∧ (j < n → copies rows j n < copies rows i n) := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    rw [copies, copies, same]
    by_cases h : j = n
    · subst n
      simp only [lt, and_self, Nat.lt_irrefl, false_and, ite_true, ite_false]
      omega
    split <;> split <;> simp_all only [not_and] <;> grind

/-- A name is a row of a single table. Stored domains and values may
themselves refer to older rows. -/
structure Registry where
  context : List LocalDecl
  ordinal : Nat → Nat

/-- The table is shared. Each occurrence must find its two fields and
its ordinal there. There is no injectivity assumption on the encoding. -/
structure Assigned (table : Registry) (Γ : List LocalDecl) (ρ : Nat → Nat) : Prop where
  entry : ∀ i, opened id table.context (ρ i) = opened ρ Γ i
  number : ∀ i, i < Γ.length → table.ordinal (ρ i) = copies (opened ρ Γ) i Γ.length
  outside : ∀ i, Γ.length ≤ i → ρ i = table.context.length + (i - Γ.length)

private theorem present (ρ : Nat → Nat) (Γ : List LocalDecl) (i : Nat) :
    (opened ρ Γ i).isSome = true ↔ i < Γ.length := by
  simp [opened]

variable {r : Registry}

theorem Assigned.unique (w : Assigned r Γ ρ) : Function.Injective ρ := by
  have separate : ∀ i j, i < j → ρ i ≠ ρ j := by
    intro i j lt equal
    have same := (w.entry i).symm.trans ((congrArg (opened id r.context) equal).trans (w.entry j))
    by_cases inside : j < Γ.length
    · have h := (earlier lt same Γ.length).2 inside
      rw [← w.number _ inside, ← w.number _ (Nat.lt_trans lt inside), equal] at h
      exact Nat.lt_irrefl _ h
    · have first : ¬ i < Γ.length := by
        rw [← present ρ, same, present]
        exact inside
      rw [w.outside i (by omega), w.outside j (by omega)] at equal
      omega
  intro i j equal
  rcases Nat.lt_trichotomy i j with before | same | later
  · exact (separate _ _ before equal).elim
  · exact same
  · exact (separate _ _ later equal.symm).elim

/-- A raw entry read at its offset gives both local lookup laws. -/
theorem Embeds.of_opened (inj : Function.Injective ρ)
    (entries : ∀ i, opened id Δ (ρ i) = opened ρ Γ i) :
    Embeds ρ Γ Δ where
  inj := inj
  type i := by
    have hit := congrArg (Option.map Prod.fst) (entries i)
    simp only [opened_type, show ren id = id from funext ren_id, Option.map_id] at hit
    exact hit
  value i := by
    have hit := congrArg (fun t : Option Meaning =>
      t.bind (fun p => p.2.map (fun v => (v, p.1)))) (entries i)
    have fixed : both id = id := by funext p; simp [both, ren_id]
    simp only [opened_value, fixed, Option.map_id] at hit
    exact hit

theorem Assigned.embedding (w : Assigned r Γ ρ) : Embeds ρ Γ r.context :=
  .of_opened w.unique w.entry

open Lean4Lean

/-- An insertion anywhere is one particular renaming. -/
theorem lift_eq_ren (n k : Nat) :
    ren (fun i => liftVar n i k) = (fun e : Expr => e.liftN n k) := by
  funext e
  rw [ren, NatWeakHead.liftN_eq_esubst]
  apply NatWeakHead.esubst_congr
  intro i
  simp only [NatWeakHead.Subst.liftAt, NatWeakHead.Subst.shift, liftVar]
  split
  · rfl
  · rw [Expr.liftN_bvar, ite_eq_right (Nat.not_lt_zero _)]
    congr 1
    omega

theorem insertion {n k : Nat} (w : LiftCtx n k Γ Δ) :
    Embeds (fun i => liftVar n i k) Γ Δ := by
  induction w with
  | @zero Γ ds len =>
    subst n
    apply Embeds.of_opened
    · intro i j
      simp only [liftVar_base']
      omega
    · intro i
      simp only [opened, liftVar_base', List.getElem?_append_right (Nat.le_add_left _ _),
        Nat.add_sub_cancel]
      have h : (fun j => id (i + ds.length + 1 + j)) =
          (fun j => i + 1 + j + ds.length) := by
        funext j
        simp only [id]
        omega
      rw [h]
  | @succ k Γ Δ d w ih =>
    have up_eq : (fun i => liftVar n i (k+1)) = up (fun i => liftVar n i k) := by
      funext i
      cases i <;> simp only [up, liftVar_zero, liftVar_succ]
    have m : move (fun i => liftVar n i k) d = d.liftN n k := by
      cases d <;> simp only [move, LocalDecl.liftN, lift_eq_ren]
    rw [up_eq, ← m]
    exact ih.push d

/-- Every context supplies a registry. An additional scope may use a
subset of its rows if the same names still describe the right variables. -/
def register (Γ : List LocalDecl) : Registry :=
  ⟨Γ, fun i => copies (opened id Γ) i Γ.length⟩

theorem registered (Γ : List LocalDecl) : Assigned (register Γ) Γ id where
  entry _ := rfl
  number _ _ := rfl
  outside i h := by change i = Γ.length + (i - Γ.length); omega

end Mettapedia.Languages.Lean.Spec.OpenTerms
