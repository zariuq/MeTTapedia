module

public import Mettapedia.Logic.SaturatedModels.ObservedTypes.Plans

/-! # Exact transport and its limits
A change of representation may identify old states, but may not
silently change the observations advertised at its interface.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.ObservedTypes

open Mettapedia.Logic.LP
open Mettapedia.Logic.LP.FirstOrderBridge
open Mettapedia.Logic.LP.FirstOrderRewriting
open Mettapedia.Logic.SaturatedModels.Regular

universe u v w

section Maps
variable {σ : LPSignature.{u,u,v,u}} {Q R S I : Type*}

/-- The square for each constructor includes nullary generators. Predicates
are parameters: forgetting an unlisted test is permitted. -/
structure Transport (A : DTA σ Q) (B : DTA σ R) (readA : I → Q → Bool)
    (readB : I → R → Bool) where
  send : Q → R
  point : ∀ c, send (A.constState c) = B.constState c
  square : ∀ f xs, send (A.funState f xs) = B.funState f (send ∘ xs)
  read : ∀ i x, readB i (send x) = readA i x

namespace Transport

variable {A : DTA σ Q} {B : DTA σ R} {C : DTA σ S}
  {a : I → Q → Bool} {b : I → R → Bool} {c : I → S → Bool}

def comp (p : Transport A B a b) (q : Transport B C b c) : Transport A C a c where
  send := q.send ∘ p.send
  point x := (congrArg q.send (p.point x)).trans (q.point x)
  square f xs := (congrArg q.send (p.square f xs)).trans (q.square f _)
  read i x := (q.read i _).trans (p.read i x)

theorem natural (p : Transport A B a b) (t : GroundTerm σ) :
    p.send (A.evalGround t) = B.evalGround t := by
  induction t with
  | const x => exact p.point x
  | app f ts ih => exact (p.square f _).trans (congrArg (B.funState f) (funext ih))

theorem onto (p : Transport A B a b) (h : Function.Surjective p.send)
    (all : ∀ x, Reached A x) : ∀ y, Reached B y := by
  intro y
  obtain ⟨x, rfl⟩ := h y
  obtain ⟨t, rfl⟩ := all x
  exact ⟨t, (p.natural t).symm⟩

theorem preserves (p : Transport A B a b) {s t : GroundTerm σ}
    (h : A.evalGround s = A.evalGround t) : B.evalGround s = B.evalGround t :=
  (p.natural s).symm.trans ((congrArg p.send h).trans (p.natural t))

theorem reflects_apart (p : Transport A B a b) {s t : GroundTerm σ}
    (h : B.evalGround s ≠ B.evalGround t) : A.evalGround s ≠ A.evalGround t :=
  fun eq => h (p.preserves eq)

theorem descend (p : Transport A B a b) {E : Set (Equation σ)} (ok : Lawful A E) :
    Lawful B E := by
  apply (lawful_iff B E).2
  exact fun s t h => p.preserves ((lawful_iff A E).1 ok s t h)

theorem experiments (p : Transport A B a b) (i : I) (t : GroundTerm σ) (ctx : GroundCtx σ) :
    b i (B.evalGround (ctx.fill t)) = a i (A.evalGround (ctx.fill t)) := by
  rw [← p.natural, p.read]

/-- The receiving side of a minimal image: every retained state has
a ground representative; every pair has a one-hole experiment. -/
structure Basis (B : DTA σ R) (b : I → R → Bool) where
  word : R → GroundTerm σ
  names : ∀ i, B.evalGround (word i) = i
  edges : ∀ i j, i ≠ j → ∃ (ctx : GroundCtx σ) (t : I),
    b t (B.evalGround (ctx.fill (word i))) ≠ b t (B.evalGround (ctx.fill (word j)))

def certifiedKeep (p : Transport A B a b) (cert : Basis B b) :
    Keep A (fun i => {x | a i x}) R where
  kind := p.send
  step f xs ys h := by
    simp only [DTA.evalGround, p.square]
    exact congrArg (B.funState f) (funext h)
  answers i x y h := by
    change a i (A.evalGround x) = true ↔ a i (A.evalGround y) = true
    rw [← p.read, ← p.read, h]
  example_ := cert.word
  exemplary x := (p.natural _).trans (cert.names _)
  told i j hij := by
    obtain ⟨ctx,t,ne⟩ := cert.edges i j hij
    refine ⟨ctx,t,fun same => ne ?_⟩
    rw [p.experiments, p.experiments]
    exact Bool.eq_iff_iff.mpr same

/-- All merges are safe and all remaining distinctions necessary,
including under arbitrarily nested constructor contexts. -/
theorem certified_exact (p : Transport A B a b) (cert : Basis B b)
    (x y : GroundTerm σ) :
    B.evalGround x = B.evalGround y ↔
      Alike (asked A fun i => {z | a i z}) x y := by
  rw [← p.natural, ← p.natural]
  exact (certifiedKeep p cert).exact x y

theorem certified_least [Finite R] (p : Transport A B a b) (cert : Basis B b)
    {M : Type*} [Finite M] (m : Memory (asked A fun i => {z | a i z}) M) :
    Nat.card R ≤ Nat.card M :=
  (certifiedKeep p cert).least (fun i => ⟨cert.word i, (p.natural _).trans (cert.names _)⟩) m

end Transport
end Maps

section Families

variable {σ : LPSignature.{u,u,v,u}} {I J A B : Type*}
  {L : I → Set (GroundTerm σ)} {R : J → Set (GroundTerm σ)}

/-- Admitting future observations takes the intersection of kernels,
not the intersection of accepted languages. -/
theorem alike_sum {x y : GroundTerm σ} :
    Alike (Sum.elim L R) x y ↔ Alike L x y ∧ Alike R x y := by
  constructor
  · intro h
    exact ⟨fun c i => h c (.inl i), fun c j => h c (.inr j)⟩
  · rintro ⟨l,r⟩ c (i | j)
    · exact l c i
    · exact r c j

def Memory.pair (p : Memory L A) (q : Memory R B) :
    Memory (Sum.elim L R) (A × B) where
  keep t := (p.keep t, q.keep t)
  step f xs ys h :=
    Prod.ext (p.step f xs ys fun i => congrArg Prod.fst (h i))
             (q.step f xs ys fun i => congrArg Prod.snd (h i))
  answers
    | .inl i, x, y, h => p.answers i x y (congrArg Prod.fst h)
    | .inr j, x, y, h => q.answers j x y (congrArg Prod.snd h)

end Families

namespace Plans

/-- Rebuild the three-state algebra on the chosen representatives. Only
Consented is promised; the other coordinate below is deliberately tested. -/
def compact : DTA sig (Fin 3) where
  constState k := keep.kind (see.constState k)
  funState f xs :=
    keep.kind (see.funState f fun i => see.evalGround (keep.example_ (xs i)))
  relState r xs := see.relState r fun i => see.evalGround (keep.example_ (xs i))

def safe : Transport see compact (fun _ : Unit => Consented)
    (fun _ i => !(i == 2)) where
  send := keep.kind
  point _ := rfl
  square := by decide +kernel
  read := by decide +kernel

def safeBasis : Transport.Basis compact (fun _ : Unit => fun i => !(i == 2)) where
  word := ![done,ask,act]
  names := by decide +kernel
  edges i j ne := by
    refine ⟨if i = 2 ∨ j = 2 then .hole else .app .next ![done,act] 0 .hole, (), ?_⟩
    revert ne
    revert i j
    decide +kernel

theorem no_asks_transport :
    ¬ ∃ decode : Fin 3 → Bool, ∀ t, decode (compact.evalGround t) = Asks (see.evalGround t) := by
  rintro ⟨decode,h⟩
  have same : compact.evalGround act = compact.evalGround (both act ask) := by decide +kernel
  have ne : Asks (see.evalGround act) ≠ Asks (see.evalGround (both act ask)) := by decide
  exact ne ((h act).symm.trans ((congrArg decode same).trans (h (both act ask))))

theorem compact_lawful : Lawful compact Laws := safe.descend see_lawful

theorem compact_exact (s t : Plan) :
    compact.evalGround s = compact.evalGround t ↔
      Alike (asked see fun _ : Unit => {q | Consented q}) s t :=
  safe.certified_exact safeBasis s t

def future : Test → Set (Bool × Bool)
  | .consented => {q | Consented q}
  | .asks => {q | Asks q}

def name : Bool × Bool → Plan
  | (false,false) => done
  | (false,true) => ask
  | (true,false) => act
  | (true,true) => both act ask

/-- Anticipating Asks costs exactly one additional class compared to
the minimal safety observer. No assumption on how the memory is built. -/
theorem four_kinds_needed {M : Type*} [Finite M] (m : Memory (asked see future) M) :
    4 ≤ Nat.card M := by
  have represents : ∀ q, see.evalGround (name q) = q := by decide +kernel
  have distinguish : ∀ x y, (∀ i, x ∈ future i ↔ y ∈ future i) → x = y := by
    rintro ⟨x,a⟩ ⟨y,b⟩ h
    have fst := h .consented
    have snd := h .asks
    cases x <;> cases a <;> cases y <;> cases b <;>
      simp [future, Asks, Consented] at fst snd ⊢
  have inj : Function.Injective (fun q => m.keep (name q)) := by
    intro x y heq
    apply distinguish
    intro i
    have same := m.answers i _ _ heq
    change see.evalGround (name x) ∈ future i ↔ see.evalGround (name y) ∈ future i at same
    simpa only [represents] using same
  simpa using Nat.card_le_card_of_injective _ inj



/-- Count acts positively and requests negatively. Being balanced is Boolean;
an exact contextual observer for this predicate needs infinitely many states. -/
def balance : DTA sig ℤ where
  constState
    | .done => 0
    | .act => 1
    | .ask => -1
  funState _ q := q 0 + q 1
  relState _ _ := false

theorem balance_lawful : Lawful balance Laws := by
  intro e he ρ _
  simp only [Laws, laws, List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [DTA.evalTerm, balance] <;> omega

def balanced : Set Model := meaning balance_lawful {0}

def actions : ℕ → Plan
  | 0 => done
  | n+1 => both (actions n) act

def pad : ℕ → GroundCtx sig
  | 0 => .hole
  | n+1 => .app .next ![done,ask] 0 (pad n)

theorem padded (m n : ℕ) :
    balance.evalGround ((pad m).fill (actions n)) = (n : ℤ) - m := by
  induction m with
  | zero =>
    simp only [pad, GroundCtx.fill_hole, Nat.cast_zero, sub_zero]
    induction n with
    | zero => rfl
    | succ n ih =>
      change balance.evalGround (actions n) + 1 = _
      rw [ih, Nat.cast_succ]
  | succ m ih =>
    change balance.evalGround ((pad m).fill (actions n)) + -1 = _
    rw [ih]
    omega

theorem contextual_balance (m n : ℕ) :
    (⟦(pad m).fill (actions n)⟧ : Model) ∈ balanced ↔ m = n := by
  change balance.evalGround ((pad m).fill (actions n)) = 0 ↔ _
  rw [padded]
  omega

theorem infinite_balance_kinds : Infinite (Kind (valuesOf Laws balanced)) := by
  apply Infinite.of_injective (fun n => (kinds (valuesOf Laws balanced)).keep (actions n))
  intro i j eq
  have h := (kinds (valuesOf Laws balanced)).alike eq (pad i) ()
  exact (contextual_balance i j).mp (h.mp ((contextual_balance i i).mpr rfl))

theorem no_finite_balance :
    ¬ ∃ (Q : Type) (_ : Finite Q) (A : DTA sig Q) (ok : Lawful A Laws) (S : Set Q),
        meaning ok S = balanced :=
  fun h => infinite_balance_kinds.not_finite ((isType_iff_finite_kinds Laws balanced).1 h)

theorem finite_safety :
    Finite (Kind (valuesOf Laws (meaning see_lawful {q | Consented q}))) :=
  (isType_iff_finite_kinds _ _).1 ⟨_, inferInstance, see, see_lawful, _, rfl⟩

theorem balanced_respects :
    ∀ e ∈ Laws, ∀ γ : Grounding sig,
      Alike (valuesOf Laws balanced) (γ.groundTerm e.left) (γ.groundTerm e.right) := by
  apply (respects_iff_alike Laws _).1
  intro s t h _
  change (⟦s⟧ : Model) ∈ balanced ↔ (⟦t⟧ : Model) ∈ balanced
  rw [show (⟦s⟧ : Model) = ⟦t⟧ from Quotient.sound h]

end Plans

#print axioms alike_sum
#print axioms Plans.compact_exact
#print axioms Plans.no_asks_transport
#print axioms Plans.four_kinds_needed
#print axioms Transport.certified_exact
#print axioms Transport.certified_least
#print axioms Transport.descend
#print axioms Transport.experiments
#print axioms Plans.no_finite_balance
#print axioms Plans.balanced_respects
#print axioms Plans.finite_safety

end Mettapedia.Logic.SaturatedModels.ObservedTypes
