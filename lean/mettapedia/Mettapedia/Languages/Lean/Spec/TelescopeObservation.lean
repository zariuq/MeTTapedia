module

public import Mettapedia.Languages.Lean.Spec.TelescopeBeta

/-!
# Observing an equality at dependent inputs

A test of two functions uses one list of arguments, typed from left
to right. Every later type can depend on all preceding arguments.
The two evaluations therefore have a common result type.

Testing at the bound variables themselves recovers the open judgment.
This experiment takes place in an extended context. Testing only at
closed values need not detect every difference.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.TelescopeObservation

open Expr

variable {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {U : Nat} {safety : Lean.DefinitionSafety}
    {Γ Δ As as : List Expr} {x y T : Expr}

local notation "J" => TypedDefEq ext pg E eqs U safety

/-- De Bruijn positions in substitution order, starting at `i`. -/
def positions (i n : Nat) : List Expr := (List.range' i n).map Expr.bvar

theorem restore (m n : Nat) (e : Expr) (j : Nat) :
    e.substAll (positions m n) (m + n) j = e.liftN m j := by
  induction e generalizing j with
  | bvar i =>
    rw [substAll_bvar, liftN_bvar]
    by_cases small : i < j
    · simp [small]
    rw [ite_eq_right small, ite_eq_right small]
    by_cases inside : i - j < n
    · have h : i - j < (positions m n).length := by simpa [positions] using inside
      rw [List.getElem?_eq_getElem h]
      simp only [positions, List.getElem_map, List.getElem_range',
        Option.map_some, Option.getD_some, liftN_bvar]
      simp only [Nat.not_lt_zero, ↓reduceIte]
      congr 1
      omega
    · have h : (positions m n).length ≤ i - j := by simpa [positions] using Nat.le_of_not_gt inside
      rw [List.getElem?_eq_none h]
      simp only [positions, List.length_map, List.length_range', Option.map_none, Option.getD_none]
      congr 1
      omega
  | app _ _ ihf iha => simp only [substAll, liftN, ihf, iha]
  | lam _ _ ihA ihb | forallE _ _ ihA ihb => simp only [substAll, liftN, ihA, ihb]
  | letE _ _ _ ihA ihv ihb => simp only [substAll, liftN, ihA, ihv, ihb]
  | proj _ _ _ ihs => simp only [substAll, liftN, ihs]
  | sort | const | lit => rfl

theorem positions_last (n : Nat) :
    positions 0 (n+1) = positions 0 n ++ [.bvar n] := by
  unfold positions
  rw [← List.range'_append_1]
  simp [List.range'_succ]

/-- At the next argument, `m` earlier inputs have been supplied.
Their positions are precisely those just outside the remaining binders. -/
theorem generic (Γ As : List Expr) (m : Nat) :
    Arguments ext pg E eqs U safety (As.reverse ++ Γ) (As.length + m)
      (positions As.length m) As (positions 0 As.length).reverse := by
  induction As generalizing Γ m with
  | nil => exact .nil
  | cons A As ih =>
    rw [List.length_cons, positions_last, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.reverse_cons, List.append_assoc, List.singleton_append]
    apply Arguments.cons
    · rw [restore, List.map_append, List.map_cons]
      apply TypedDefEq.bvar
      have h := (LocalTyLookup.zeroC (ty := A) (Γ := Γ.map .cdecl)).prepend (As.reverse.map .cdecl)
      rw [List.length_map, List.length_reverse, Nat.zero_add, lift,
        liftN_liftN_merge A 1 As.length 0 0 (Nat.le_refl _) (Nat.zero_le _), Nat.add_comm 1] at h
      exact h
    · rw [show As.length+1+m = As.length+(m+1) by omega]
      exact ih (A::Γ) (m+1)

theorem body_context (D : Domains ext pg E eqs U safety Γ As Δ) :
    Δ = As.reverse ++ Γ := by
  induction D with
  | nil => rfl
  | cons _ _ ih => rw [ih, List.reverse_cons, List.append_assoc, List.singleton_append]

/-- Supply the same typed arguments to both functions. Each step opens
the domain of the next argument and the eventual observation type. -/
theorem observe (closed : EnvClosed E eqs)
    (D : Domains ext pg E eqs U safety Γ As Δ)
    (hx : J (Δ.map .cdecl) x x T) (hy : J (Δ.map .cdecl) y y T)
    (h : J (Γ.map .cdecl) (lamTel As x) (lamTel As y) (forallTel As T))
    (Θ : List Expr)
    (args : Arguments ext pg E eqs U safety (Θ ++ Γ) Θ.length [] As as) :
    J ((Θ ++ Γ).map .cdecl) (x.substAll as.reverse Θ.length)
      (y.substAll as.reverse Θ.length) (T.substAll as.reverse Θ.length) := by
  have fit : Θ.length ≤ (Θ ++ Γ).length := by simp
  have dom : Domains ext pg E eqs U safety ((Θ ++ Γ).drop Θ.length) As Δ := by simpa
  have lhs := TypedDefEq.betas closed fit dom hx args
  have rhs := TypedDefEq.betas closed fit dom hy args
  have pair := h.weakN closed (LiftCtx.zero (Θ.map .cdecl) (n := Θ.length) (by simp))
  rw [← List.map_append] at pair
  have applied := args.congr (T := T) (by simpa only [substAll_nil] using pair)
  rw [List.append_nil] at applied
  exact lhs.symm.trans (applied.trans rhs)

/-- A common set of typed experiments characterizes the open judgment.
Any context extension is allowed. The empty extension suffices to find
some counterexamples but cannot replace the bound-variable experiment. -/
theorem tests_iff (closed : EnvClosed E eqs)
    (D : Domains ext pg E eqs U safety Γ As Δ) :
    J (Δ.map .cdecl) x y T ↔
      ∀ (Θ args : List Expr),
        Arguments ext pg E eqs U safety (Θ ++ Γ) Θ.length [] As args →
        J ((Θ ++ Γ).map .cdecl) (x.substAll args.reverse Θ.length)
          (y.substAll args.reverse Θ.length) (T.substAll args.reverse Θ.length) := by
  constructor
  · intro h Θ _ args
    exact observe closed D (h.trans h.symm) (h.symm.trans h) (D.lam h) Θ args
  · intro h
    have vars := generic (ext := ext) (pg := pg) (E := E) (eqs := eqs)
      (U := U) (safety := safety) Γ As 0
    have ob := h As.reverse (positions 0 As.length).reverse (by simpa [positions] using vars)
    rw [List.reverse_reverse, List.length_reverse, ← body_context D] at ob
    have keep (e : Expr) : e.substAll (positions 0 As.length) As.length = e := by
      simpa [liftN_zero] using restore 0 As.length e 0
    rwa [keep, keep, keep] at ob

/-- In particular, testing at all the bound variables recovers the open
equality without an injectivity or uniqueness-of-typing postulate. -/
theorem abstraction_iff (closed : EnvClosed E eqs)
    (D : Domains ext pg E eqs U safety Γ As Δ)
    (hx : J (Δ.map .cdecl) x x T) (hy : J (Δ.map .cdecl) y y T) :
    J (Γ.map .cdecl) (lamTel As x) (lamTel As y) (forallTel As T) ↔
      J (Δ.map .cdecl) x y T := by
  refine ⟨fun h => ?_, D.lam⟩
  apply (tests_iff closed D).2
  exact fun Θ _ args => observe closed D hx hy h Θ args

/-- Two reductions at *one* vector of correctly typed inputs. A failure
of search does not supply the last premise. A disjointness argument for
the observed data must come from the theory of that data. -/
theorem separates (closed : EnvClosed E eqs)
    (D : Domains ext pg E eqs U safety Γ As Δ)
    (hx : J (Δ.map .cdecl) x x T) (hy : J (Δ.map .cdecl) y y T)
    {Θ : List Expr} (args : Arguments ext pg E eqs U safety (Θ ++ Γ) Θ.length [] As as)
    {v w : Expr}
    (left : J ((Θ ++ Γ).map .cdecl) (x.substAll as.reverse Θ.length)
      v (T.substAll as.reverse Θ.length))
    (right : J ((Θ ++ Γ).map .cdecl) (y.substAll as.reverse Θ.length)
      w (T.substAll as.reverse Θ.length))
    (apart : ¬ J ((Θ ++ Γ).map .cdecl) v w (T.substAll as.reverse Θ.length)) :
    ¬ J (Γ.map .cdecl) (lamTel As x) (lamTel As y) (forallTel As T) := by
  intro h
  exact apart (left.symm.trans ((observe closed D hx hy h Θ args).trans right))

namespace Controls

/-- The second argument has type given by the first. -/
def dependent : List Expr := [.sort (.succ (.succ .zero)), .bvar 0]

theorem arguments : Arguments ext pg E eqs U safety [] 0 [] dependent
    [.sort (.succ .zero), .sort .zero] := by
  refine .cons (.sortDF trivial trivial rfl) (.cons ?_ .nil)
  exact .sortDF trivial trivial rfl

theorem needs_value :
    ¬ Arguments ext pg E eqs U safety [] 0 [] dependent [.sort (.succ .zero)] := by
  intro args
  cases args with
  | cons _ rest => cases rest

/-- The result has the supplied type. The arguments occur in reverse
order in the simultaneous substitution, including in the codomain. -/
theorem dependent_result (closed : EnvClosed E eqs) :
    J [] ((lamTel dependent (.bvar 0)).appN [.sort (.succ .zero), .sort .zero])
      (.sort .zero) (.sort (.succ .zero)) := by
  have D : Domains ext pg E eqs U safety [] dependent [.bvar 0, .sort (.succ (.succ .zero))] :=
    .cons (.sortDF trivial trivial rfl) (.cons (.bvar .zeroC) .nil)
  have body : J [.cdecl (.bvar 0), .cdecl (.sort (.succ (.succ .zero)))]
      (.bvar 0) (.bvar 0) (.bvar 1) := .bvar .zeroC
  have eq := TypedDefEq.betas closed (Nat.le_refl 0) D body arguments
  simpa [substAll_bvar, liftN_zero] using eq

end Controls

end Mettapedia.Languages.Lean.Spec.TelescopeObservation
