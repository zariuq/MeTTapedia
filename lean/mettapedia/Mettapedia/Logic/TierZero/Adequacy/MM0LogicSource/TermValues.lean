module

public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Evaluation
public import Mettapedia.OSLF.Syntax.OpenAssignment
public import Mettapedia.OSLF.Syntax.SignatureMorphism

/-!
# The values of terms over a binding signature

The terms of a page are terms over a binding signature. Given what each operation makes of the values of its
arguments, `value` reads a term as a value. An argument below binders is read as a function of the values of the
bound variables. The values are those that MM0 expressions have (`Value`), unless another type is given.

The value does not depend on how a term came about: `value_rename`, `value_bind`, `value_mapTerm` and
`value_act` compute the value after a renaming, a substitution, a change of the signature, and after terms are
supplied for the unknowns of a scheme.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (signature OpenAssignment)
open Mettapedia.OSLF.Binding.ContextualFamily.OpenAssignment (act actArgs)
open Mettapedia.OSLF.Binding.ContextualAssignment (joinSub weakenSub)

/-! ## Values for the variables of a context -/

/-- A value for every variable of a context. -/
abbrev Valuation {Srt : Type} (Γ : List Srt) (M : Type := Value) := (s : Srt) → Var Γ s → M

/-- Values for new variables, which stand in front. -/
def under {Srt M : Type} {Γ : List Srt} : (bs : List Srt) → (Nat → M) → Valuation Γ M → Valuation (bs ++ Γ) M
  | [], _, ν => ν
  | _ :: _, vs, _ => fun _ v => match v with
    | .zero => vs 0
    | .succ v => under _ (fun i => vs (i + 1)) ‹Valuation Γ M› _ v

section
variable {Srt M : Type} {Γ Δ : List Srt}

theorem under_liftRen (ρ : (s : Srt) → Var Γ s → Var Δ s) (ν : Valuation Δ M) :
    ∀ (bs : List Srt) (vs : Nat → M) (s : Srt) (v : Var (bs ++ Γ) s),
      under bs vs ν s (liftRen ρ bs s v) = under bs vs (fun s v => ν s (ρ s v)) s v
  | [], _, _, _ => rfl
  | _ :: _, _, _, .zero => rfl
  | _ :: bs, vs, s, .succ v => under_liftRen ρ ν bs (fun i => vs (i + 1)) s v

theorem under_liftVarMap {Srt' : Type} {Δ : List Srt'} (f : Srt → Srt') (μ : VarMap f Γ Δ) (ν : Valuation Δ M) :
    ∀ (bs : List Srt) (vs : Nat → M) (s : Srt) (v : Var (bs ++ Γ) s),
      under (bs.map f) vs ν (f s) (liftVarMap f μ bs s v) = under bs vs (fun s v => ν (f s) (μ s v)) s v
  | [], _, _, _ => rfl
  | _ :: _, _, _, .zero => rfl
  | _ :: bs, vs, s, .succ v => under_liftVarMap f μ ν bs (fun i => vs (i + 1)) s v
end

/-! ## Terms -/

section
variable {S T : Signature} {M : Type}

/-- What each operation makes of the values of its arguments. -/
abbrev Algebra (S : Signature) (M : Type := Value) := {s : S.Srt} → S.Op s → List ((Nat → M) → M) → M

mutual
/-- **The value of a term.** -/
def value (A : Algebra S M) : {Γ : Ctx S} → {s : S.Srt} → Term S Γ s → Valuation Γ M → M
  | _, _, .var v, ν => ν _ v
  | _, _, .op o xs, ν => A o (values A xs ν)

/-- The values of arguments, as functions of the values of their bound variables. -/
def values (A : Algebra S M) : {as : List (List S.Srt × S.Srt)} → {Γ : Ctx S} → Args S as Γ → Valuation Γ M →
    List ((Nat → M) → M)
  | _, _, .nil, _ => []
  | _, _, .cons (bs := bs) x xs, ν => (fun vs => value A x (under bs vs ν)) :: values A xs ν
end

mutual
theorem value_rename (A : Algebra S M) : ∀ {Γ Δ : Ctx S} {s : S.Srt} (ρ : Ren S Γ Δ) (t : Term S Γ s)
    (ν : Valuation Δ M), value A (rename ρ t) ν = value A t (fun s v => ν s (ρ s v))
  | _, _, _, _, .var _, _ => rfl
  | _, _, _, ρ, .op o xs, ν => congrArg (A o) (values_rename A ρ xs ν)

theorem values_rename (A : Algebra S M) : ∀ {as : List (List S.Srt × S.Srt)} {Γ Δ : Ctx S} (ρ : Ren S Γ Δ)
    (xs : Args S as Γ) (ν : Valuation Δ M),
    values A (renameArgs ρ xs) ν = values A xs (fun s v => ν s (ρ s v))
  | _, _, _, _, .nil, _ => rfl
  | _, _, _, ρ, .cons (bs := bs) x xs, ν => congrArg₂ List.cons
      (funext fun vs => (value_rename A (liftRen ρ bs) x _).trans
        (congrArg (value A x) (funext fun s => funext fun v => under_liftRen ρ ν bs vs s v)))
      (values_rename A ρ xs ν)
end

theorem under_liftSub (A : Algebra S M) {Γ Δ : Ctx S} (σ : Sub S Γ Δ) (ν : Valuation Δ M) :
    ∀ (bs : List S.Srt) (vs : Nat → M) (s : S.Srt) (v : Var (bs ++ Γ) s),
      value A (liftSub σ bs s v) (under bs vs ν) = under bs vs (fun s v => value A (σ s v) ν) s v
  | [], _, _, _ => rfl
  | _ :: _, _, _, .zero => rfl
  | _ :: bs, vs, s, .succ v =>
      (value_rename A _ (liftSub σ bs s v) _).trans (under_liftSub A σ ν bs (fun i => vs (i + 1)) s v)

mutual
/-- **The value after a substitution** is the value with the values of what is substituted. -/
theorem value_bind (A : Algebra S M) : ∀ {Γ Δ : Ctx S} {s : S.Srt} (σ : Sub S Γ Δ) (t : Term S Γ s)
    (ν : Valuation Δ M), value A (bind σ t) ν = value A t (fun s v => value A (σ s v) ν)
  | _, _, _, _, .var _, _ => rfl
  | _, _, _, σ, .op o xs, ν => congrArg (A o) (values_bind A σ xs ν)

theorem values_bind (A : Algebra S M) : ∀ {as : List (List S.Srt × S.Srt)} {Γ Δ : Ctx S} (σ : Sub S Γ Δ)
    (xs : Args S as Γ) (ν : Valuation Δ M),
    values A (bindArgs σ xs) ν = values A xs (fun s v => value A (σ s v) ν)
  | _, _, _, _, .nil, _ => rfl
  | _, _, _, σ, .cons (bs := bs) x xs, ν => congrArg₂ List.cons
      (funext fun vs => (value_bind A (liftSub σ bs) x _).trans
        (congrArg (value A x) (funext fun s => funext fun v => under_liftSub A σ ν bs vs s v)))
      (values_bind A σ xs ν)
end

theorem values_castArgsArity (A : Algebra S M) {as bs : List (List S.Srt × S.Srt)} (h : as = bs) {Γ : Ctx S}
    (xs : Args S as Γ) (ν : Valuation Γ M) : values A (castArgsArity (T := S) h xs) ν = values A xs ν := by
  subst h; rfl

mutual
/-- The value after a change of the signature that preserves what the operations mean. -/
theorem value_mapTerm (F : SigMor S T) {A : Algebra S M} {B : Algebra T M}
    (same : ∀ {s : S.Srt} (o : S.Op s) gs, B (F.opMap o) gs = A o gs) :
    ∀ {Γ : Ctx S} {Δ : Ctx T} (μ : VarMap F.sortMap Γ Δ) {s : S.Srt} (t : Term S Γ s) (ν : Valuation Δ M),
      value B (mapTerm F μ t) ν = value A t (fun s v => ν (F.sortMap s) (μ s v))
  | _, _, _, _, .var _, _ => rfl
  | _, _, μ, _, .op o xs, ν =>
      (same o _).trans (congrArg (A o)
        ((values_castArgsArity B (F.carriesArity o).symm (mapArgs F μ xs) ν).trans (values_mapArgs F same μ xs ν)))

theorem values_mapArgs (F : SigMor S T) {A : Algebra S M} {B : Algebra T M}
    (same : ∀ {s : S.Srt} (o : S.Op s) gs, B (F.opMap o) gs = A o gs) :
    ∀ {Γ : Ctx S} {Δ : Ctx T} (μ : VarMap F.sortMap Γ Δ) {as : List (List S.Srt × S.Srt)} (xs : Args S as Γ)
      (ν : Valuation Δ M), values B (mapArgs F μ xs) ν = values A xs (fun s v => ν (F.sortMap s) (μ s v))
  | _, _, _, _, .nil, _ => rfl
  | _, _, μ, _, .cons (bs := bs) x xs, ν => congrArg₂ List.cons
      (funext fun vs => (value_mapTerm F same (liftVarMap F.sortMap μ bs) x _).trans
        (congrArg (value A x) (funext fun s => funext fun v => under_liftVarMap F.sortMap μ ν bs vs s v)))
      (values_mapArgs F same μ xs ν)
end
end

/-! ## Unknowns -/

section
variable {S : Signature} {V W : Type} {d : V → MetaArity S} {e : W → MetaArity S}

/-- A type of values has a value that is never used. -/
class Unused (M : Type) where
  value : M

instance : Unused Value := ⟨fun _ => .index 0⟩

variable {M : Type} [Unused M]

/-- A value that is never used. -/
def junk : M := Unused.value

omit [Unused M] in
theorem junk_apply (n : Nat) : (junk : Value) n = .index 0 := rfl

/-- The operations of a signature together with names, whose arguments bind nothing. -/
def withNames (A : Algebra S M) (names : V → List M → M) : Algebra (signature S d) M
  | _, .inl o, gs => A o gs
  | _, .inr (.mk i), gs => names i (gs.map fun g => g fun _ => junk)

/-- The names of a scheme as what is supplied for them: the terms `θ`, with the values of the arguments for
their own variables. -/
def suppliedNames (A : Algebra S M) (names : W → List M → M) {Γ : Ctx S} (θ : OpenAssignment d e Γ)
    (μ : Valuation Γ M) (i : V) (vs : List M) : M :=
  value (withNames (d := e) A names) (θ i) (under (d i).1 (fun j => vs.getD j junk) μ)

omit [Unused M] in
theorem under_weakenVar {Γ : Ctx S} (ν : Valuation Γ M) : ∀ (bs : List S.Srt) (vs : Nat → M) (s : S.Srt)
    (v : Var Γ s), under bs vs ν s (weakenVar bs v) = ν s v
  | [], _, _, _ => rfl
  | _ :: bs, vs, s, v => under_weakenVar ν bs (fun i => vs (i + 1)) s v

theorem value_joinSub (A : Algebra S M) {Γ Δ : Ctx S} (ρ : Sub S Γ Δ) (ν : Valuation Δ M) :
    ∀ (bs : Ctx S) (xs : Args S (bs.map fun b => ([], b)) Δ) (s : S.Srt) (v : Var (bs ++ Γ) s),
      value A (joinSub (argsToSub xs) ρ s v) ν =
        under bs (fun j => ((values A xs ν).map fun g => g fun _ => junk).getD j junk)
          (fun s v => value A (ρ s v) ν) s v
  | [], _, _, _ => rfl
  | _ :: _, .cons _ _, _, .zero => rfl
  | _ :: bs, .cons _ xs, s, .succ v => value_joinSub A ρ ν bs xs s v

mutual
/-- **The value after terms are supplied for the unknowns of a scheme.** -/
theorem value_act (A : Algebra S M) (names : W → List M → M) {Γ : Ctx S} (θ : OpenAssignment d e Γ) :
    ∀ {Ξ Δ : Ctx S} {s : S.Srt} (ρ : Sub (signature S e) Γ Δ) (κ : Sub (signature S e) Ξ Δ)
      (t : Term (signature S d) Ξ s) (ν : Valuation Δ M),
      value (withNames A names) (act θ ρ κ t) ν =
        value (withNames A (suppliedNames A names θ fun s v => value (withNames A names) (ρ s v) ν)) t
          (fun s v => value (withNames A names) (κ s v) ν)
  | _, _, _, _, _, .var _, _ => rfl
  | _, _, _, ρ, κ, .op (.inl o) xs, ν => congrArg (A o) (values_act A names θ ρ κ xs ν)
  | _, _, _, ρ, κ, .op (.inr (.mk i)) xs, ν => by
    simp only [act, value_bind, value, withNames, suppliedNames, ← values_act A names θ ρ κ xs ν]
    exact congrArg (value (withNames A names) (θ i))
      (funext fun s => funext fun v => value_joinSub (withNames A names) ρ ν (d i).1 _ s v)

theorem values_act (A : Algebra S M) (names : W → List M → M) {Γ : Ctx S} (θ : OpenAssignment d e Γ) :
    ∀ {as : List (MetaArity S)} {Ξ Δ : Ctx S} (ρ : Sub (signature S e) Γ Δ) (κ : Sub (signature S e) Ξ Δ)
      (xs : Args (signature S d) as Ξ) (ν : Valuation Δ M),
      values (withNames A names) (actArgs θ ρ κ xs) ν =
        values (withNames A (suppliedNames A names θ fun s v => value (withNames A names) (ρ s v) ν)) xs
          (fun s v => value (withNames A names) (κ s v) ν)
  | _, _, _, _, _, .nil, _ => rfl
  | _, _, _, ρ, κ, .cons (bs := bs) x xs, ν => by
    simp only [actArgs, values, values_act A names θ ρ κ xs ν, List.cons.injEq, and_true]
    funext vs
    rw [value_act A names θ (weakenSub (S := signature S e) bs ρ) (liftSub κ bs) x (under bs vs ν)]
    have first : (fun s v => value (withNames A names) (weakenSub (S := signature S e) bs ρ s v) (under bs vs ν)) =
        fun s v => value (withNames A names) (ρ s v) ν := by
      funext s v
      refine (value_rename _ _ _ _).trans (congrArg _ (funext fun s => funext fun v => ?_))
      exact under_weakenVar (S := signature S e) ν bs vs s v
    have second : (fun s v => value (withNames A names) (liftSub κ bs s v) (under bs vs ν)) =
        under bs vs (fun s v => value (withNames A names) (κ s v) ν) :=
      funext fun s => funext fun v => under_liftSub (S := signature S e) (withNames A names) κ ν bs vs s v
    rw [first, second]
end
end

end Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
