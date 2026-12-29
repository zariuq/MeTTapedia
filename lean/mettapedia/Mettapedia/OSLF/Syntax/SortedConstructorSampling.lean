module

public import Mettapedia.OSLF.Syntax.SortedConstructorCongruences
public import Mathlib.Data.Finset.Card

/-!
# Bounded representatives of a compositional observation

A bucket is indexed by a sort and an algebra value. A local closure test
checks just constructors on tuples of retained arguments. If such a node
is absent, its bucket must already contain at least k distinct terms.

The theorem propagates this test from retained tuples to all well-founded
constructor trees. Varying one missing argument through its full bucket
gives k distinct parent terms of the same value. This step uses freeness.
The proof needs neither finiteness of constructor trees nor finiteness of
the collection of sorts.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.SortedConstructors.Sampling

universe u v w

variable {S : Signature.{u,v}} {A : Algebra.{u,v,w} S} {k j : ℕ}

abbrev Key (A : Algebra.{u,v,w} S) := Σ s : S.Srt, A.Carrier s

abbrev Table (A : Algebra.{u,v,w} S) := (i : Key A) → Finset (Term S i.1)

abbrev key (A : Algebra.{u,v,w} S) {s : S.Srt} (t : Term S s) : Key A := ⟨s,A.evaluate t⟩

def Kept (T : Table A) {s : S.Srt} (t : Term S s) : Prop := t ∈ T (key A t)

def Valid (T : Table A) : Prop := ∀ i, ∀ t ∈ T i, A.evaluate t = i.2

def Bounded (T : Table A) (k : ℕ) : Prop := ∀ i, (T i).card ≤ k

def Covered (T : Table A) (k : ℕ) {s : S.Srt} (t : Term S s) : Prop :=
  Kept T t ∨ k ≤ (T (key A t)).card

def Closed (T : Table A) (k : ℕ) : Prop :=
  ∀ c : S.Constructor, ∀ a : (r : Fin (S.arity c)) → Term S (S.input c r),
    (∀ r, Kept T (a r)) → Covered T k (.node c a)

variable {T : Table A} {s : S.Srt} {p q : Term S s}

theorem Valid.kept (valid : Valid T) {b : A.Carrier s}
    (h : p ∈ T ⟨s,b⟩) : Kept T p := by
  have e : A.evaluate p = b := valid _ _ h
  subst b
  exact h

theorem Valid.peer (valid : Valid T) (positive : 0 < k) (h : Covered T k p) :
    ∃ t, Kept T t ∧ A.evaluate t = A.evaluate p := by
  rcases h with kept | full
  · exact ⟨p,kept,rfl⟩
  · obtain ⟨t,m⟩ := Finset.card_pos.mp (positive.trans_le full)
    exact ⟨t,valid.kept m,valid _ _ m⟩

abbrev Children (S : Signature.{u,v}) (c : S.Constructor) :=
  (r : Fin (S.arity c)) → Term S (S.input c r)

theorem node_injective (c : S.Constructor) :
    Function.Injective (Term.node (signature := S) c) := by
  intro a b h
  simpa only [Term.node.injEq,heq_eq_eq,true_and] using h

/-- All other slots are fixed while one slot varies. -/
def replace {c : S.Constructor} (a : Children S c) (r : Fin (S.arity c)) (x : Term S (S.input c r)) :=
  Term.node c (Function.update a r x)

theorem replace_injective {c : S.Constructor} (a : Children S c) (r : Fin (S.arity c)) :
    Function.Injective (replace a r) := by
  intro x y h
  simpa using congrFun (node_injective c h) r

theorem Valid.propagate (valid : Valid T) (closed : Closed T k) (positive : 0 < k)
    {c : S.Constructor} {a : Children S c} (children : ∀ r, Covered T k (a r)) :
    Covered T k (.node c a) := by
  classical
  by_cases all : ∀ r, Kept T (a r)
  · exact closed c a all
  obtain ⟨r,absent⟩ := not_forall.mp all
  have full := (children r).resolve_left absent
  choose b selected same using fun j => valid.peer positive (children j)
  right
  by_contra small
  refine small (full.trans (Finset.card_le_card_of_injOn (replace b r) ?_
    (replace_injective b r).injOn))
  intro x hx
  have picked (j) : Kept T (Function.update b r x j) := by
    by_cases e : j = r
    · subst j
      rw [Function.update_self]
      exact valid.kept hx
    · rw [Function.update_of_ne e]; exact selected j
  have eval : A.evaluate (replace b r x) = A.evaluate (.node c a) := by
    refine congrArg (A.operation c) (funext fun j => ?_)
    by_cases e : j = r
    · subst j
      rw [Function.update_self]
      exact valid _ _ hx
    · rw [Function.update_of_ne e]; exact same j
  have cover := closed c (Function.update b r x) picked
  change replace b r x ∈ T (key A (.node c a))
  unfold Covered Kept key at cover
  change replace b r x ∈ T ⟨_,A.evaluate (replace b r x)⟩ ∨
    k ≤ (T ⟨_,A.evaluate (replace b r x)⟩).card at cover
  rw [eval] at cover
  exact cover.resolve_right small

theorem Valid.cover (valid : Valid T) (closed : Closed T k) (positive : 0 < k)
    (t : Term S s) : Covered T k t := by
  induction t with
  | node c a ih => exact valid.propagate closed positive ih

theorem closed_iff (valid : Valid T) (positive : 0 < k) :
    Closed T k ↔ ∀ s, ∀ t : Term S s, Covered T k t :=
  ⟨fun h _ => valid.cover h positive,fun h _ _ _ => h _ _⟩

end Mettapedia.OSLF.SortedConstructors.Sampling

