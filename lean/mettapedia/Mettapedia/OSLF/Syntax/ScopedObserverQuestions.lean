module

public import Mettapedia.OSLF.Syntax.ScopedObserverInstruments

/-!
# Finite joint observations of all arguments

Each binding argument can be read in its own extended context. More
generally a policy may move it to any context via a renaming that reflects
equations. A retraction by substitutions modulo the equations suffices.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.ScopedObservers

open ArgumentSlots ScopedEncoding
open Mettapedia.GSLT.HigherOrderBisimulation
open Mettapedia.GSLT.HigherOrderModal

variable {S : Signature} {K : List (MetaArity S)} {E : List (EqAxiom S K)}
  {Γ Δ : Ctx S} {s : S.Srt} {o : S.Op s} {i j : Scope S}

variable {D : Dynamics E} {allow : Policy S}

abbrev Test (D : Dynamics E) (i : Scope S) := Formula (vocabulary D) (Atoms S) i

/-- Issue one event request with a separate postcondition for each field. -/
def inspect (r : Request S i)
    (test : (f : Fields r.head) → Test D (r.target f, f.1.2)) : Test D i :=
  .event (opening D r) (n := (S.arity r.head).length)
    (fun n => some ((indexEquiv (S := S) _).symm n))
    (fun n => test ((indexEquiv (S := S) _).symm n))

theorem inspect_iff (r : Request S i)
    (test : (f : Fields r.head) → Test D (r.target f, f.1.2)) (x : Value E i) :
    Holds (system D allow) (inspect r test) x ↔
      allow i r ∧ ∃ a : Args S (S.arity r.head) i.1,
        Quotient.mk _ (.op r.head a) = x ∧
        ∀ f, Holds (system D allow) (test f) (deliver r a f) := by
  constructor
  · rintro ⟨z, hz, h⟩
    obtain ⟨permission, a, head, rfl⟩ := (responds_iff _ _ _ _).mp hz
    refine ⟨permission, a, head, ?_⟩
    intro f
    obtain ⟨n, rfl⟩ := (indexEquiv (S := S) (S.arity r.head)).symm.surjective f
    exact h n
  · rintro ⟨permission, a, head, h⟩
    exact ⟨bundle D r x a, (responds_iff _ _ _ _).mpr ⟨permission, a, head, rfl⟩,
      fun n => h ((indexEquiv (S := S) _).symm n)⟩

/-- An observer selects the contexts and names at which bodies are read.
All choices below can be computed without inspecting a term's arguments. -/
structure Probe (S : Signature) where
  target : Ctx S → {s : S.Srt} → (o : S.Op s) → Fields o → Ctx S
  rename : (Γ : Ctx S) → {s : S.Srt} → (o : S.Op s) → (f : Fields o) →
    Ren S (f.1.1 ++ Γ) (target Γ o f)

namespace Probe

variable (B : Probe S)

def request (Γ : Ctx S) (o : S.Op s) : Request S (Γ,s) where
  head := o
  target := B.target Γ o
  supply f r v := .var (B.rename Γ o f r v)

def Admitted (allow : Policy S) : Prop :=
  ∀ Γ {s : S.Srt} (o : S.Op s), allow (Γ,s) (B.request Γ o)

def Reflects (E : List (EqAxiom S K)) : Prop :=
  ∀ Γ {s : S.Srt} (o : S.Op s) (f : Fields o) (x y : Term S (f.1.1 ++ Γ) f.1.2),
    EqClosure E (Binding.rename (B.rename Γ o f) x)
      (Binding.rename (B.rename Γ o f) y) → EqClosure E x y

theorem reflects_of_retract
    (undo : ∀ Γ {s : S.Srt} (o : S.Op s) (f : Fields o),
      ∃ σ : Sub S (B.target Γ o f) (f.1.1 ++ Γ),
        ∀ r v, EqClosure E (σ r (B.rename Γ o f r v)) (.var v)) :
    B.Reflects E := by
  intro Γ s o f x y eq
  obtain ⟨σ, hσ⟩ := undo Γ o f
  have inv (t : Term S (f.1.1 ++ Γ) f.1.2) :
      EqClosure E (bind σ (Binding.rename (B.rename Γ o f) t)) t := by
    rw [bind_rename]
    exact (eqClosure_bind_pointwise _ _ hσ t).trans
      (by rw [bind_id]; exact .refl _)
  exact (inv x).symm.trans ((eqClosure_bind σ eq).trans (inv y))

def localNames (S : Signature) : Probe S where
  target Γ _ _ f := f.1.1 ++ Γ
  rename _ _ _ _ _ v := v

theorem localNames_reflects (E : List (EqAxiom S K)) : (localNames S).Reflects E :=
  (localNames S).reflects_of_retract fun _ _ _ _ =>
    ⟨fun _ v => .var v, fun _ _ => .refl _⟩

theorem delivered (a : Args S (S.arity o) Γ) (f : Fields o) :
    deliver (E := E) (B.request Γ o) a f =
      Quotient.mk _ (Binding.rename (B.rename Γ o f) (get a f.1 f.2)) :=
  congrArg (Quotient.mk _) (bind_var_eq_rename _ _)

end Probe

theorem field_bound :
    ∀ {arities : List (MetaArity S)} (a : Args S arities Γ)
      (f : ArgumentSlots.Slot (S := S) arities),
      termSize (get a f.1 f.2) ≤ argsSize a
  | _, .nil, ⟨_, v⟩ => nomatch v
  | _, .cons _ _, ⟨_, .zero⟩ => Nat.le_add_right _ _
  | _, .cons _ tail, ⟨_, .succ v⟩ =>
    (field_bound tail ⟨_, v⟩).trans (Nat.le_add_left _ _)

end Mettapedia.OSLF.Binding.ScopedObservers

