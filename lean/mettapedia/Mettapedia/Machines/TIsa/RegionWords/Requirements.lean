module

public import Mettapedia.Machines.TIsa.RegionWords.Scratch

/-!
# Register demand after substituting arguments

One free register is kept for the entire scope of a local binding.
Branches can reuse the same scratch names, and a call specializes
its body under the actual arguments. Writing through an argument
requires that this substitution still names a place.

Regardless of the numbering of the registers, these two tests
characterize exactly when the scoped compiler produces a program.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.RegionWords

open SourceSyntax WordExecution FundedLoop


namespace Pressure

variable {m n : ℕ} {tail : Bool}

/-- Number of temporaries in addition to the live lexical locations. -/
def need {m n : ℕ} {tail : Bool} (σ : Subst m n) : Cmd m tail → ℕ
  | .skip | .leave => 0
  | .apply body args => need (fun i => (args i).bind σ) body
  | .letCell e b => max (scratch (e.bind σ)) (need σ.under b) + 1
  | .set _ e | .ret e => scratch (e.bind σ) + 1
  | .put a i e => storage a (i.bind σ) (e.bind σ)
  | .seq x y | .paid _ x y => max (need σ x) (need σ y)
  | .branch test x y => max (scratch (test.bind σ)+1) (max (need σ x) (need σ y))

/-- The syntax of assignment has an additional condition independent
of scratch pressure. An unused parameter need not be a location. -/
def assignable {m n : ℕ} {tail : Bool} (σ : Subst m n) : Cmd m tail → Bool
  | .skip | .leave | .ret _ | .put .. => true
  | .apply body args => assignable (fun i => (args i).bind σ) body
  | .letCell _ b => assignable σ.under b
  | .set i _ => (σ i).place.isSome
  | .seq x y | .branch _ x y | .paid _ x y => assignable σ x && assignable σ y

private theorem map_ok {A B : Type} {x : Option A} {P : Prop} (f : A → B)
    (one : x.isSome = true ↔ P) :
    (x.bind fun a => some (f a)).isSome = true ↔ P := by
  cases x <;> simpa using one

theorem command (c : Cmd m tail) (σ : Subst m n) (ρ : Places n) (free : List Reg) :
    (c.compile σ ρ free).isSome = true ↔
      assignable σ c = true ∧ need σ c ≤ free.length := by
  induction c generalizing n free with
  | skip | leave => simp [Cmd.compile,assignable,need]
  | apply body args ih =>
    rw [Cmd.compile, assignable,need]
    exact ih _ _ _
  | ret e =>
    cases free with
    | nil => simp [Cmd.compile,need]
    | cons d rest =>
      simp only [Cmd.compile,Option.bind_eq_bind,assignable,need,List.length_cons,
        Nat.add_le_add_iff_right, true_and]
      exact map_ok _ (expression _ _ _ _)
  | set i e =>
    cases free with
    | nil => simp [Cmd.compile,need]
    | cons d rest =>
      simp only [Cmd.compile,Option.bind_eq_bind,assignable,need,List.length_cons,
        Nat.add_le_add_iff_right]
      exact built Iff.rfl fun _ => map_ok _ (expression _ _ _ _)
  | put a i e =>
    simp only [Cmd.compile,Option.bind_eq_bind,assignable,need,true_and]
    exact map_ok _ (store _ _ _ _ _)
  | letCell e body ih =>
    cases free with
    | nil => simp [Cmd.compile,need]
    | cons d rest =>
      simp only [Cmd.compile, Option.bind_eq_bind, assignable, need,List.length_cons,
        Nat.add_le_add_iff_right,max_le_iff]
      rw [and_left_comm]
      exact built (expression _ _ _ _) fun _ => map_ok _ (ih _ _ _)
  | seq first rest i j =>
    simp only [Cmd.compile,Option.bind_eq_bind,assignable,need,Bool.and_eq_true,max_le_iff]
    rw [and_and_and_comm]
    exact built (i _ _ _) fun _ => map_ok _ (j _ _ _)
  | paid price first pause i j =>
    simp only [Cmd.compile,Option.bind_eq_bind,assignable,need,Bool.and_eq_true,max_le_iff]
    rw [and_and_and_comm]
    exact built (i _ _ _) fun _ => map_ok _ (j _ _ _)
  | branch test yes no i j =>
    cases free with
    | nil => simp [Cmd.compile,need]
    | cons d rest =>
      simp only [Cmd.compile,Option.bind_eq_bind,assignable,need,Bool.and_eq_true,
        max_le_iff,List.length_cons,Nat.add_le_add_iff_right]
      rw [and_left_comm, and_and_and_comm]
      exact built (expression _ _ _ _) fun _ =>
        built (i _ _ _) fun _ => map_ok _ (j _ _ _)

end Pressure

end Mettapedia.Machines.TIsa.RegionWords

