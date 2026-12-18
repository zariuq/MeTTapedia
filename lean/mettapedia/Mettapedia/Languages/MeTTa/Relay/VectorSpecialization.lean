module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.FamilyVectorComputations
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.ContextualSubstitutionEquality

/-!
# Specializing induction over vector literals
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.VectorSpecialization

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open TypedEquality TypedEquality.Normalization
open FamilyExamples FamilyVectors FamilyVectorsEliminatorExamples VectorComputations

variable {n : ℕ} {Γ : Ctx Tower.Head n}
abbrev Term (n : ℕ) := Tm Tower.Head n

def number : ℕ → Term n
  | 0 => .const zero
  | i + 1 => .app (.const succ) (number i)

def literal (a : Term n) : List (Term n) → Term n
  | [] => .app (.const vnil) a
  | x :: xs => appSpine (.const vcons) [a, number xs.length, x, literal a xs]

theorem number_typed (i : ℕ) :
    Typed rulesElim Γ (number i) (.const FamilyExpressions.num) := by
  induction i with
  | zero => exact Derivable.mono included zero_typed
  | succ k ih =>
    have h := Derivable.mono included (succ_typed (Γ := Γ))
    exact .appElim h ih

variable {σ : Sub Tower.Head 4 n}

abbrev index (a i : Term n) := Tm.app (.app (.const vec) a) i
abbrev Inputs (Γ : Ctx Tower.Head n) (a : Term n) (xs : List (Term n)) :=
  ∀ x ∈ xs, Typed rulesElim Γ x a

/-- A suffix together with the code retained for its recursive result.
The suffix may be a literal, a variable, or any other typed computation. -/
structure Cut (n : ℕ) where
  len : Term n
  value : Term n
  code : Term n

def Cut.input (v : Cut n) (σ : Sub Tower.Head 4 n) :=
  call (σ 3) (σ 2) (σ 1) (σ 0) v.len v.value

def Cut.output (v : Cut n) (σ : Sub Tower.Head 4 n) :=
  goal (σ 2) v.len v.value

def Cut.push (v : Cut n) (σ : Sub Tower.Head 4 n) (x : Term n) : Cut n :=
  ⟨.app (.const succ) v.len, appSpine (.const vcons) [σ 3, v.len, x, v.value],
    appSpine (σ 0) [v.len, x, v.value, v.code]⟩

structure Valid (σ : Sub Tower.Head 4 n) (Γ : Ctx Tower.Head n) (v : Cut n) : Prop where
  len : Typed rulesElim Γ v.len (.const FamilyExpressions.num)
  value : Typed rulesElim Γ v.value (index (σ 3) v.len)
  result : Equal rulesElim Γ (v.input σ) v.code (v.output σ)

abbrev applyFold (σ : Sub Tower.Head 4 n) (xs : List (Term n)) :=
  call (σ 3) (σ 2) (σ 1) (σ 0) (number xs.length) (literal (σ 3) xs)

abbrev returns (σ : Sub Tower.Head 4 n) (xs : List (Term n)) :=
  goal (σ 2) (number xs.length) (literal (σ 3) xs)

def specialize (σ : Sub Tower.Head 4 n) : List (Term n) → Term n
  | [] => σ 1
  | x :: xs => appSpine (σ 0)
      [number xs.length, x, literal (σ 3) xs, specialize σ xs]

abbrev partialMethod : Term 7 := appSpine (.var 3) [.var 2,.var 1,.var 0]
abbrev ihType : Term 7 := goal (.var 5) (.var 2) (.var 0)

set_option maxHeartbeats 900000 in
theorem prefix_typed :
    Typed rulesElim fields partialMethod (.pi ihType (rename wk consT)) := by
  apply Derivable.mono included
  have mc : Typed rules fields (.var 3) (Ctx.lookup fields 3) := .var 3
  have i := Derivable.appElim mc (.var 2)
  have h := Derivable.appElim i (.var 1)
  exact .appElim h (.var 0)

set_option maxHeartbeats 1300000 in
theorem Valid.push (ok : SubstMor rulesElim C4 Γ σ) {v : Cut n} (tail : Valid σ Γ v)
    {x : Term n} (head : Typed rulesElim Γ x (σ 3)) : Valid σ Γ (v.push σ x) := by
  let τ := consSub v.value (consSub x (consSub v.len σ))
  have i := TypedEquality.SubstMor.cons ok (.const FamilyExpressions.num) tail.len
  have h := TypedEquality.SubstMor.cons i (.var 4) head
  have inst : SubstMor rulesElim fields Γ τ :=
    TypedEquality.SubstMor.cons h (.app (.app (.const vec) (.var 5)) (.var 1)) tail.value
  refine ⟨?_, Typed.substitute (Derivable.mono included consValue_typed) inst, ?_⟩
  · have s := Derivable.mono included (succ_typed (Γ := Γ))
    exact .appElim s tail.len
  have step := (consSchema.instantiate inst).2
  have mp := Typed.substitute prefix_typed inst
  have method : Typed rulesElim Γ (subst τ partialMethod)
      (.pi (v.output σ) (rename wk ((v.push σ x).output σ))) := by
    simp only [subst, subst_liftSub_wk] at mp
    exact mp
  have folded := Derivable.appCong (.refl method) tail.result
  rw [inst0_rename_wk] at folded
  exact .trans step folded

def compile (σ : Sub Tower.Head 4 n) (tail : Cut n) (xs : List (Term n)) : Cut n :=
  xs.foldr (fun x v => v.push σ x) tail

theorem Valid.compile (ok : SubstMor rulesElim C4 Γ σ) {v : Cut n} (tail : Valid σ Γ v)
    (xs : List (Term n)) (entries : Inputs Γ (σ 3) xs) :
    Valid σ Γ (VectorSpecialization.compile σ v xs) := by
  induction xs with
  | nil => exact tail
  | cons x xs ih =>
    exact Valid.push ok (ih fun y hy => entries y (.tail x hy)) (entries x (.head xs))

def live (σ : Sub Tower.Head 4 n) (i xs : Term n) : Cut n :=
  ⟨i, xs, call (σ 3) (σ 2) (σ 1) (σ 0) i xs⟩

set_option maxHeartbeats 900000 in
theorem live_valid (ok : SubstMor rulesElim C4 Γ σ)
    {i xs : Term n} (len : Typed rulesElim Γ i (.const FamilyExpressions.num))
    (v : Typed rulesElim Γ xs (index (σ 3) i)) : Valid σ Γ (live σ i xs) := by
  refine ⟨len, v, .refl ?_⟩
  have hi := TypedEquality.SubstMor.cons ok (.const FamilyExpressions.num) len
  have inst : SubstMor rulesElim C6 Γ (consSub xs (consSub i σ)) :=
    TypedEquality.SubstMor.cons hi (.app (.app (.const vec) (.var 4)) (.var 0)) v
  have a := Derivable.appElim (vecElim_typed (Γ := C6)) (.var 5)
  have b := Derivable.appElim a (.var 4)
  have c := Derivable.appElim b (.var 3)
  have d := Derivable.appElim c (.var 2)
  have e := Derivable.appElim d (.var 1)
  have f := Derivable.appElim e (.var 0)
  exact Typed.substitute (Derivable.mono included f) inst

/-- A compiler can stop with a live call at an arbitrary, even open, index.
The known part is unrolled. The remaining call need not terminate at
specialization time. -/
theorem open_tail (ok : SubstMor rulesElim C4 Γ σ)
    {i ys : Term n} (len : Typed rulesElim Γ i (.const FamilyExpressions.num))
    (v : Typed rulesElim Γ ys (index (σ 3) i))
    (xs : List (Term n)) (entries : Inputs Γ (σ 3) xs) :
    let r := compile σ (live σ i ys) xs
    Equal rulesElim Γ (r.input σ) r.code (r.output σ) :=
  (Valid.compile ok (live_valid ok len v) xs entries).result

def known (σ : Sub Tower.Head 4 n) (xs : List (Term n)) : Cut n :=
  ⟨number xs.length, literal (σ 3) xs, specialize σ xs⟩

theorem known_valid (ok : SubstMor rulesElim C4 Γ σ) (xs : List (Term n))
    (entries : Inputs Γ (σ 3) xs) : Valid σ Γ (known σ xs) := by
  induction xs with
  | nil =>
    have t : Typed rules C4 nilValue (index (.var 3) (.const zero)) :=
      .appElim vnil_typed (.var 3)
    exact ⟨number_typed 0, Typed.substitute (Derivable.mono included t) ok,
      (nilSchema.instantiate ok).2⟩
  | cons x xs ih =>
    exact Valid.push ok (ih fun y hy => entries y (.tail x hy)) (entries x (.head xs))

/-- The motive is not required to be constant. Every unrolled application
receives the original suffix and a result at precisely its dependent type. -/
theorem sound (ok : SubstMor rulesElim C4 Γ σ) (xs : List (Term n))
    (entries : Inputs Γ (σ 3) xs) :
    Equal rulesElim Γ (applyFold σ xs) (specialize σ xs) (returns σ xs) :=
  (known_valid ok xs entries).result

/-- Extending a specialized segment need not revisit the compiled suffix. -/
theorem stages (σ : Sub Tower.Head 4 n) (v : Cut n) (xs ys : List (Term n)) :
    compile σ (compile σ v ys) xs = compile σ v (xs ++ ys) := by
  simp only [compile, List.foldr_append]

/-- In a context containing the four arguments of the eliminator, the
empty vector specializes to the nil branch without needing any inhabitant
of the parameter type. -/
theorem open_empty :
    Equal rulesElim C4 (applyFold ids []) (.var 1) (returns ids []) :=
  sound (TypedEquality.SubstMor.identity C4) [] (by simp [Inputs])

abbrev openCtx : Ctx Tower.Head 5 := .snoc C4 (.var 3)
abbrev shift : Sub Tower.Head 4 5 := renSub wk

/-- An open program with a genuinely dependent motive and arbitrary
method. Typed equality suffices for its mathematical result. It does
not entitle a compiler to replace the quoted syntax. -/
theorem observation_boundary (xs : List (Term 5)) (entries : Inputs openCtx (.var 4) xs) :
    Equal rulesElim openCtx (applyFold shift (.var 0 :: xs))
      (specialize shift (.var 0 :: xs)) (returns shift (.var 0 :: xs)) ∧
    applyFold shift (.var 0 :: xs) ≠ specialize shift (.var 0 :: xs) := by
  constructor
  · have ok : SubstMor rulesElim C4 openCtx shift := by
      intro i
      rw [shift, subst_renSub]
      exact .var i.succ
    apply sound ok
    intro x h
    rcases List.mem_cons.mp h with rfl | hx
    · exact .var 0
    · exact entries x hx
  · intro he
    rw [specialize] at he
    have root := (Tm.app.inj (Tm.app.inj (Tm.app.inj (Tm.app.inj he).1).1).1).1
    cases root

theorem concrete_boundary :
    Equal rulesElim openCtx (applyFold shift [.var 0]) (specialize shift [.var 0])
      (returns shift [.var 0]) ∧
    applyFold shift [.var 0] ≠ specialize shift [.var 0] :=
  observation_boundary [] (by simp [Inputs])

end Mettapedia.Languages.MeTTa.Relay.VectorSpecialization
