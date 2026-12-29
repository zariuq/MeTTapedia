module

public import Mettapedia.OSLF.Syntax.ScopedBindingSortedSignature
public import Mettapedia.OSLF.Syntax.BindingArgumentSlotPositions
public import Mettapedia.OSLF.Syntax.BindingEquationQuotientSubstitution
public import Mettapedia.GSLT.Logic.HigherOrderModalTests

/-!
# Constructor instruments at an arbitrary binding scope

The arguments of an operation may have different sorts and bind different
telescope prefixes. A single opening returns all of them at the requested
instantiations. It leaves the inspected term available. Ordinary labelled
dynamics remain a separate action. A test of a binding field can request
its body in the extended context, without supplying any closed witness.

The semantics opens representatives of the whole subject class. Its
replies retain the joint choice of representative. Equations can create
many such replies or allow the same class to open at different heads.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.ScopedObservers

open ArgumentSlots ScopedEncoding
open Mettapedia.GSLT.HigherOrderBisimulation
open Mettapedia.GSLT.HigherOrderModal

variable {S : Signature} {K : List (MetaArity S)} {E : List (EqAxiom S K)}
  {Γ Δ : Ctx S} {s : S.Srt} {o : S.Op s} {i j : Scope S}

abbrev Value (E : List (EqAxiom S K)) (i : Scope S) := TermQ E i.1 i.2

abbrev Fields (o : S.Op s) := ArgumentSlots.Slot (S := S) (S.arity o)

/-- Each slot accepts its own simultaneous substitution over the field's
binders and the ambient variables. There is no global choice of fresh name. -/
structure Request (S : Signature) (i : Scope S) where
  head : S.Op i.2
  target : Fields head → Ctx S
  supply : (f : Fields head) → Sub S (f.1.1 ++ i.1) (target f)

def fresh (Γ : Ctx S) (o : S.Op s) : Request S (Γ,s) where
  head := o
  target f := f.1.1 ++ Γ
  supply _ _ v := .var v

/-- An observer may have restricted powers, e.g. only closed probes. -/
abbrev Policy (S : Signature) := ∀ i, Request S i → Prop

def Exposes (allow : Policy S) : Prop :=
  ∀ Γ {s : S.Srt} (o : S.Op s), allow (Γ,s) (fresh Γ o)

/-- The dynamics need only be defined on classes. The probes impose no
image-finiteness assumption or constraint on the authored actions. -/
structure Dynamics (E : List (EqAxiom S K)) where
  Action : Scope S → Scope S → Type
  runs : ∀ {i j}, Action i j → Value E i → Value E j → Prop

inductive Shape (D : Dynamics E) : Scope S → Scope S → Type where
  | inspect {i : Scope S} (r : Request S i) : Shape D i i
  | step {i j : Scope S} (a : D.Action i j) : Shape D i j

variable {D : Dynamics E}

def fields : {i j : Scope S} → Shape D i j → Type
  | _, _, .inspect r => Fields r.head
  | _, _, .step _ => Empty

def kind : {i j : Scope S} → (k : Shape D i j) → fields k → Scope S
  | _, _, .inspect r, f => (r.target f, f.1.2)
  | _, _, .step _, f => nomatch f

def vocabulary (D : Dynamics E) : Vocabulary (Scope S) where
  Skeleton := Shape D
  Slot := fields
  interface := kind

abbrev Atoms (S : Signature) (i : Scope S) := Var i.1 i.2

def deliver (r : Request S i) (a : Args S (S.arity r.head) i.1) (f : Fields r.head) :
    TermQ E (r.target f) f.1.2 :=
  Quotient.mk _ (bind (r.supply f) (get a f.1 f.2))

theorem deliver_fresh (a : Args S (S.arity o) Γ) (f : Fields o) :
    deliver (E := E) (fresh Γ o) a f = Quotient.mk _ (get a f.1 f.2) :=
  congrArg (Quotient.mk _) (bind_id _)

/-- The subject read determines a correlated tuple of replies, with each
coordinate instantiated in its own requested target context. -/
def act (allow : Policy S) : {i j : Scope S} → (k : Shape D i j) →
    ((f : fields k) → Value E (kind k f)) → Value E i → Value E j → Prop
  | i, _, .inspect r, payload, x, y =>
      allow i r ∧ y = x ∧ ∃ a : Args S (S.arity r.head) i.1,
        Quotient.mk _ (.op r.head a) = x ∧ ∀ f, payload f = deliver r a f
  | _, _, .step action, _, x, y => D.runs action x y

def system (D : Dynamics E) (allow : Policy S) : System (vocabulary D) (Value E) where
  Atom := Atoms S
  observes v x := Quotient.mk _ (.var v) = x
  act l := act allow l.skeleton l.payload

def opening (D : Dynamics E) (r : Request S i) :
    (vocabulary D).Skeleton i i := Shape.inspect r

def bundle (D : Dynamics E) (r : Request S i) (x : Value E i)
    (a : Args S (S.arity r.head) i.1) : Reply (Value E) (opening D r) :=
  reply (X := Value E) (opening D r) (deliver r a) x

theorem responds_iff (allow : Policy S) (r : Request S i) (x : Value E i)
    (z : Reply (Value E) (opening D r)) :
    responds (system D allow) (opening D r) x z ↔
      allow i r ∧ ∃ a : Args S (S.arity r.head) i.1,
        Quotient.mk _ (.op r.head a) = x ∧ z = bundle D r x a := by
  constructor
  · rintro ⟨perm, residual, a, head, contents⟩
    refine ⟨perm, a, head, ?_⟩
    funext p
    cases p with
    | none => exact residual
    | some f => exact contents f
  · rintro ⟨perm, a, hs, rfl⟩
    exact ⟨perm, rfl, a, hs, fun _ => rfl⟩

/-- The projections of one joint opening determine an equation class of
arguments, including beneath arbitrary binding prefixes. -/
theorem args_of_fields :
    ∀ {arities : List (MetaArity S)} (a b : Args S arities Γ),
      (∀ f : ArgumentSlots.Slot (S := S) arities,
        (Quotient.mk _ (get a f.1 f.2) : TermQ E (f.1.1 ++ Γ) f.1.2) =
          Quotient.mk _ (get b f.1 f.2)) → EqArgs E a b
  | _, .nil, .nil, _ => .nil
  | _, .cons _ a, .cons _ b, h =>
    .cons (Quotient.exact (h ⟨_, .zero⟩))
      (args_of_fields a b fun f => h ⟨_, .succ f.2⟩)

theorem fields_of_args :
    ∀ {arities : List (MetaArity S)} {a b : Args S arities Γ},
      EqArgs E a b → ∀ f : ArgumentSlots.Slot (S := S) arities,
        EqClosure E (get a f.1 f.2) (get b f.1 f.2)
  | _, _, _, .nil, ⟨_, v⟩ => nomatch v
  | _, _, _, .cons h _, ⟨_, .zero⟩ => h
  | _, _, _, .cons _ h, ⟨_, .succ v⟩ => fields_of_args h ⟨_, v⟩

/-- Substitution by equal inputs into equivalent bodies yields equal answers.
This handles both sides of the binding interface, including substitutions
that identify different parameters. -/
theorem deliver_congr (head : S.Op s) (target : Fields head → Ctx S)
    (σ τ : (f : Fields head) → Sub S (f.1.1 ++ Γ) (target f))
    (agree : ∀ f r v, EqClosure E (σ f r v) (τ f r v))
    {a b : Args S (S.arity head) Γ} (args : EqArgs E a b) (f : Fields head) :
    deliver (E := E) (i := (Γ,s)) ⟨head,target,σ⟩ a f =
      deliver (E := E) (i := (Γ,s)) ⟨head,target,τ⟩ b f :=
  Quotient.sound ((eqClosure_bind (σ f) (fields_of_args args f)).trans
    (eqClosure_bind_pointwise _ _ (agree f) _))

end Mettapedia.OSLF.Binding.ScopedObservers

