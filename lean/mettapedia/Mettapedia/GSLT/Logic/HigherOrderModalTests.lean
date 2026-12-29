module

public import Mettapedia.GSLT.Logic.HigherOrderBisimulation

/-!
# Finitary tests of the result and payloads of one firing

A test names a label shape and finitely many positions in a single
reply. Each position can ask another question at its own interface.
The result is a position too. The shape can have infinitely many slots.

The syntax uses only the vocabulary and the atomic observations.
In particular a question does not need the behavioral class of a label.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.HigherOrderModal

open HigherOrderBisimulation

universe uI uX uV uA

variable {I : Type uI} {X : I → Type uX} {V : Vocabulary.{uI,uV} I} {i j : I}

/-- The absent index denotes the successor. Each present index denotes
one of the label's own payload positions. -/
abbrev Port (shape : V.Skeleton i j) := Option (V.Slot shape)

def atPort (shape : V.Skeleton i j) : Port shape → I
  | none => j
  | some p => V.interface shape p

abbrev Reply (X : I → Type uX) (shape : V.Skeleton i j) :=
  (p : Port shape) → X (atPort shape p)

def reply (shape : V.Skeleton i j)
    (payload : (p : V.Slot shape) → X (V.interface shape p)) (target : X j) :
    Reply X shape
  | none => target
  | some p => payload p

theorem reply_eta {shape : V.Skeleton i j} (r : Reply X shape) :
    reply (X := X) shape (fun p => r (some p)) (r none) = r := by
  funext p; cases p <;> rfl

variable (M : System.{uI,uX,uV,uA} V X)

def responds (shape : V.Skeleton i j) (x : X i) (a : Reply X shape) : Prop :=
  M.act ⟨shape,fun p => a (some p)⟩ x (a none)

def agree (R : RelationFamily X) {shape : V.Skeleton i j} (a b : Reply X shape) :=
  ∀ p : Port shape, R (atPort shape p) (a p) (b p)

theorem respond_match {x y : X i} (related : M.Bisimilar i x y)
    {shape : V.Skeleton i j} {a : Reply X shape} (step : responds M shape x a) :
    ∃ b : Reply X shape, responds M shape y b ∧ agree M.Bisimilar a b := by
  obtain ⟨label,z,fires,payloads,result⟩ := (M.bisimilar_unfold.mp related).1 _ _ step
  cases payloads with
  | mk _ _ args pairs =>
    refine ⟨reply (X := X) shape args z,fires,?_⟩
    intro p
    cases p with
    | none => exact result
    | some q => exact pairs q

/-- A proof by matching replies keeps the successor and every payload
of one firing together, even across a change of interface. -/
theorem coinduction (R : RelationFamily X)
    (symm : ∀ {i} {x y : X i}, R i x y → R i y x)
    (atoms : ∀ {i} {x y : X i}, R i x y → ∀ t, M.observes t x ↔ M.observes t y)
    (forth : ∀ {i j} {x y : X i}, R i x y →
      ∀ (k : V.Skeleton i j) (a : Reply X k), responds M k x a →
        ∃ b : Reply X k, responds M k y b ∧ agree R a b) :
    R ≤ M.Bisimilar := by
  apply M.coinduction
  intro i x y related
  refine ⟨?_,?_,atoms related⟩
  · rintro j ⟨k,args⟩ z fires
    obtain ⟨b,matchStep,h⟩ := forth related k (reply (X := X) k args z) fires
    exact ⟨⟨k,fun p => b (some p)⟩,b none,matchStep,
      .mk k _ _ (fun p => h (some p)),h none⟩
  · rintro j ⟨k,args⟩ z fires
    obtain ⟨b,matchStep,h⟩ := forth (symm related) k (reply (X := X) k args z) fires
    exact ⟨⟨k,fun p => b (some p)⟩,b none,matchStep,
      .mk k _ _ (fun p => symm (h (some p))),symm (h none)⟩

inductive Formula (V : Vocabulary.{uI,uV} I) (Atom : I → Type uA) : I → Type (max uI uV uA) where
  | top {i : I} : Formula V Atom i
  | atom {i : I} (a : Atom i) : Formula V Atom i
  | neg {i : I} (f : Formula V Atom i) : Formula V Atom i
  | conj {i : I} (f g : Formula V Atom i) : Formula V Atom i
  | event {i j : I} (shape : V.Skeleton i j) {n : ℕ} (position : Fin n → Port shape)
      (test : (r : Fin n) → Formula V Atom (atPort shape (position r))) : Formula V Atom i

def Holds : {i : I} → Formula V M.Atom i → X i → Prop
  | _,.top,_ => True
  | _,.atom a,x => M.observes a x
  | _,.neg f,x => ¬ Holds f x
  | _,.conj f g,x => Holds f x ∧ Holds g x
  | _,.event k pos test,x =>
    ∃ a : Reply X k, responds M k x a ∧ ∀ r, Holds (test r) (a (pos r))

def Equivalent (i : I) (x y : X i) :=
  ∀ q : Formula V M.Atom i, Holds M q x ↔ Holds M q y

theorem invariant (q : Formula V M.Atom i) {x y : X i} (h : M.Bisimilar i x y) :
    Holds M q x ↔ Holds M q y := by
  induction q with
  | top => exact Iff.rfl
  | atom a => exact (M.bisimilar_unfold.mp h).2.2 a
  | neg f ih => exact not_congr (ih h)
  | conj f g ih jh => exact and_congr (ih h) (jh h)
  | event k pos test ih =>
    constructor
    · rintro ⟨a,step,seen⟩
      obtain ⟨b,next,together⟩ := respond_match M h step
      exact ⟨b,next,fun r => (ih r (together (pos r))).mp (seen r)⟩
    · rintro ⟨b,step,seen⟩
      obtain ⟨a,next,together⟩ := respond_match M (M.bisimilar_symm h) step
      exact ⟨a,next,fun r => (ih r (together (pos r))).mp (seen r)⟩

theorem necessary : M.Bisimilar ≤ Equivalent M :=
  fun _ _ _ h q => invariant M q h

end Mettapedia.GSLT.HigherOrderModal
