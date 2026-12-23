module

public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.Examples
public import Mettapedia.Languages.Megalodon.MathdataMixedSubstitutionBoundary

/-!
# A false statement that the kernel does not prove

`MathdataMixedSubstitutionBoundary` gives a proposition, `claim (.base 0)`, that a kernel would prove if its
substitution captured type variables below type binders. It says: for every type `α` that has at most two elements, and
for which extensionality holds at the constantly true predicates on `α` and on `α → Prop`, the first base type has at
most two elements.

It is false in the model in which `α` has two elements and `Set` has three. So the kernel proves it with no proof and
no bound (`claim_not_proved`). This uses that the page is the logic of the kernel: the page's inferences are true in
every model.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.Capture
open Mettapedia.Languages.Megalodon MathdataKernel
open MathdataMixedSubstitutionBoundary.Capture (claim)
open Mettapedia.Logic.HOL (Ctx ClosedTerm)

variable {Γ : Ctx (Fin 1 ⊕ Nat)} {a : Simple 1}

/-! ## The proposition as a simply typed term -/

abbrev P (Γ : Ctx (Fin 1 ⊕ Nat)) := STerm (d := 1) {} Γ .prop

def truth : P Γ := .all (.imp (.var .vz) (.var .vz))
def falsity : P Γ := .all (.var .vz)

/-- Two of `x`, `y`, `z` are related by `E`. -/
def related (E : STerm {} Γ (.arr a (.arr a .prop))) (x y z : STerm {} Γ a) : P Γ :=
  .imp (.imp (.app (.app E x) y) falsity)
    (.imp (.imp (.app (.app E y) z) falsity) (.imp (.imp (.app (.app E x) z) falsity) falsity))

def atMostTwo (E : STerm {} (a :: a :: a :: Γ) (.arr a (.arr a .prop))) : P Γ :=
  .all (.all (.all (related E (.var (.vs (.vs .vz))) (.var (.vs .vz)) (.var .vz))))

/-- Every reflexive relation relates two of any three elements of the type. -/
def small (a : Simple 1) : P Γ :=
  .all (σ := .arr a (.arr a .prop)) (.imp (.all (.app (.app (.var (.vs .vz)) (.var .vz)) (.var .vz)))
    (atMostTwo (.var (.vs (.vs (.vs .vz))))))

/-- A predicate on predicates that holds of the constantly true one holds of every predicate that is true everywhere. -/
def extensional (a : Simple 1) : P Γ :=
  .all (σ := .arr (.arr a .prop) .prop) (.all (σ := .arr a .prop) (.imp (.app (.var (.vs .vz)) (.lam truth))
    (.imp (.all (.app (.var (.vs .vz)) (.var .vz))) (.app (.var (.vs .vz)) (.var .vz)))))

def equal (a : Simple 1) : STerm {} Γ (.arr a (.arr a .prop)) :=
  .lam (.lam (.all (σ := .arr a .prop)
    (.imp (.app (.var .vz) (.var (.vs (.vs .vz)))) (.app (.var .vz) (.var (.vs .vz))))))

/-- The proposition for the type variable `α` and the base type `Set`. -/
def statement : ClosedTerm (Constant (d := 1) {}) .prop :=
  .imp (small (.base (.inl 0))) (.imp (extensional (.base (.inl 0)))
    (.imp (extensional (.arr (.base (.inl 0)) .prop)) (atMostTwo (equal (.base (.inr 0))))))

/-- The body of the kernel's proposition. -/
def body : Tm :=
  match claim (.base 0) with
  | .typeAll q => q
  | q => q

theorem claim_eq : claim (.base 0) = typeAlls 1 body := rfl

theorem statement_reads : Reads {} (generic 1) [] body statement := by
  have α : TypeAt (generic 1) [] (.var 0) (.base (.inl 0)) := .var rfl
  have β : TypeAt (generic 1) [] (.base 0) (.base (.inr 0)) := .base
  have toProp : ∀ {τ : Tp} {b : Simple 1}, TypeAt (generic 1) [] τ b →
      TypeAt (generic 1) [] (.arr τ .prop) (.arr b .prop) := fun h => .arr (S := []) h .prop
  have toRelation : ∀ {τ : Tp} {b : Simple 1}, TypeAt (generic 1) [] τ b →
      TypeAt (generic 1) [] (.arr τ (.arr τ .prop)) (.arr b (.arr b .prop)) := fun h => .arr (S := []) h (toProp h)
  have app : ∀ {Γ : Ctx (Fin 1 ⊕ Nat)} {f u : Tm} {a b : Simple 1} {s : STerm {} Γ (.arr a b)} {r : STerm {} Γ a},
      Reads {} (generic 1) [] f s → Reads {} (generic 1) [] u r → Reads {} (generic 1) [] (.app f u) (.app s r) :=
    fun h k => .app (S := []) h k
  have lam : ∀ {Γ : Ctx (Fin 1 ⊕ Nat)} {τ : Tp} {t : Tm} {a b : Simple 1} {s : STerm {} (a :: Γ) b},
      TypeAt (generic 1) [] τ a → Reads {} (generic 1) [] t s → Reads {} (generic 1) [] (.lam τ t) (.lam s) :=
    fun h k => .lam (S := []) h k
  have falsity : ∀ {Γ : Ctx (Fin 1 ⊕ Nat)}, Reads {} (generic 1) [] (.all .prop (.db 0)) (falsity : P Γ) :=
    .all .prop (.db .vz rfl)
  have truth : ∀ {Γ : Ctx (Fin 1 ⊕ Nat)}, Reads {} (generic 1) [] (.all .prop (.imp (.db 0) (.db 0))) (truth : P Γ) :=
    .all .prop (.imp (.db .vz rfl) (.db .vz rfl))
  have related : ∀ {Γ : Ctx (Fin 1 ⊕ Nat)} {a : Simple 1} {E x y z : Tm} {E' : STerm {} Γ (.arr a (.arr a .prop))}
      {x' y' z' : STerm {} Γ a}, Reads {} (generic 1) [] E E' → Reads {} (generic 1) [] x x' →
        Reads {} (generic 1) [] y y' → Reads {} (generic 1) [] z z' → Reads {} (generic 1) []
          (.imp (.imp (.app (.app E x) y) (.all .prop (.db 0))) (.imp (.imp (.app (.app E y) z) (.all .prop (.db 0)))
            (.imp (.imp (.app (.app E x) z) (.all .prop (.db 0))) (.all .prop (.db 0))))) (related E' x' y' z') :=
    fun e x y z => .imp (.imp (app (app e x) y) falsity) (.imp (.imp (app (app e y) z) falsity)
      (.imp (.imp (app (app e x) z) falsity) falsity))
  have extensional : ∀ {Γ : Ctx (Fin 1 ⊕ Nat)} {τ : Tp} {a : Simple 1}, TypeAt (generic 1) [] τ a →
      Reads {} (generic 1) [] (.all (.arr (.arr τ .prop) .prop) (.all (.arr τ .prop) (.imp (.app (.db 1)
        (.lam τ (.all .prop (.imp (.db 0) (.db 0))))) (.imp (.all τ (.app (.db 1) (.db 0))) (.app (.db 1) (.db 0))))))
          (extensional a : P Γ) :=
    fun h => .all (toProp (toProp h)) (.all (toProp h) (.imp (app (.db (.vs .vz) rfl) (lam h truth))
      (.imp (.all h (app (.db (.vs .vz) rfl) (.db .vz rfl))) (app (.db (.vs .vz) rfl) (.db .vz rfl)))))
  refine .imp (.all (toRelation α) (.imp (.all α (app (app (.db (.vs .vz) rfl) (.db .vz rfl)) (.db .vz rfl)))
    (.all α (.all α (.all α (related (.db (.vs (.vs (.vs .vz))) rfl) (.db (.vs (.vs .vz)) rfl) (.db (.vs .vz) rfl)
      (.db .vz rfl)))))))
    (.imp (extensional α) (.imp (extensional (toProp α)) (.all β (.all β (.all β
      (related (lam β (lam β (.all (toProp β) (.imp (app (.db .vz rfl) (.db (.vs (.vs .vz)) rfl))
        (app (.db .vz rfl) (.db (.vs .vz) rfl)))))) (.db (.vs (.vs .vz)) rfl) (.db (.vs .vz) rfl) (.db .vz rfl)))))))

/-! ## The model -/

/-- The type variable has two elements, and `Set` has three. -/
def twoAndThree : Interpretation {} 1 := standard fun
  | .inl _ => ULift Bool
  | .inr _ => ULift (Fin 3)

theorem extensional_true {A : Type 1} (F : (A → ULift.{1, 0} Prop) → ULift.{1, 0} Prop) (S : A → ULift.{1, 0} Prop)
    (h : (F fun _ => .up (∀ p : ULift.{1, 0} Prop, True → p.down → p.down)).down) (all : ∀ u, True → (S u).down) :
    (F S).down := by
  have same : S = fun _ => .up (∀ p : ULift.{1, 0} Prop, True → p.down → p.down) :=
    funext fun u => ULift.ext (propext ⟨fun _ _ _ h => h, fun _ => all u trivial⟩)
  exact same ▸ h

/-- **The proposition is false** in this model. -/
theorem statement_false : ¬ twoAndThree.models statement := by
  intro holds
  have two : ∀ (E : ULift.{1, 0} Bool → ULift.{1, 0} Bool → ULift.{1, 0} Prop), True → (∀ u, True → (E u u).down) →
      ∀ x, True → ∀ y, True → ∀ z, True → ((E x y).down → ∀ p : ULift.{1, 0} Prop, True → p.down) →
        ((E y z).down → ∀ p : ULift.{1, 0} Prop, True → p.down) →
          ((E x z).down → ∀ p : ULift.{1, 0} Prop, True → p.down) → ∀ p : ULift.{1, 0} Prop, True → p.down := by
    rintro E - refl ⟨x⟩ - ⟨y⟩ - ⟨z⟩ - one two three
    cases x <;> cases y <;> cases z <;>
      first
        | exact one (refl _ trivial)
        | exact two (refl _ trivial)
        | exact three (refl _ trivial)
  have distinct : ∀ i j : Fin 3, i ≠ j → (∀ R : ULift.{1, 0} (Fin 3) → ULift.{1, 0} Prop, True →
      (R ⟨i⟩).down → (R ⟨j⟩).down) → ∀ p : ULift.{1, 0} Prop, True → p.down := fun i j other same =>
    absurd (same (fun k => ⟨i = k.down⟩) trivial rfl) other
  exact holds two (fun F _ S _ => extensional_true F S) (fun F _ S _ => extensional_true F S) ⟨0⟩ trivial ⟨1⟩ trivial
    ⟨2⟩ trivial (distinct 0 1 (by decide)) (distinct 1 2 (by decide)) (distinct 0 2 (by decide)) (.up False) trivial

/-- **The kernel accepts no proof of it**, with any bound. -/
theorem claim_not_proved : ¬ HasProof {} (claim (.base 0)) := fun proved =>
  statement_false ((standard_interprets _).of_proved empty_admitted.checked statement_reads (claim_eq ▸ proved))

end Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.Capture
