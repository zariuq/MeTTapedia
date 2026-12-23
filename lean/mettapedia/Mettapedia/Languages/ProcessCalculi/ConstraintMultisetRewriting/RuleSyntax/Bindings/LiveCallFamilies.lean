module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.LiveCallInitialization

/-!
# One book for an indexed family of calling conventions

The key can name a different type of state, question, entry parameter
and answer at every index. The evaluator binds the index as part of
the request. Every run in the assembled library stays in the fibre in
which it started. In particular a returned value can never enter a
continuation of another type.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.LiveCalls

open Interface (Frames)
open Worlds.Packages (Term extend)

namespace Family

open Relation (ReflTransGen)

variable {D : Type} {P Q Y S : D → Type}

inductive State (S : D → Type)
  | running (i : D) (x : S i)
  | mismatch (expected received : D)

variable (read : ∀ i, View (Q i) (Y i) (S i)) (code : ∀ i, Book (P i) (Q i) (Y i))

def book : Book (Σ i, P i) (Σ i, Q i) (Σ i, Y i) :=
  fun ⟨i,p⟩ =>
    let e := code i p
    (⟨i,e.1⟩,⟨i,e.2⟩)

variable [DecidableEq D]

def resumeAt (i : D) (k : Y i → S i) : (Σ j, Y j) → State S
  | ⟨j,y⟩ => if h : j = i then .running i (k (h ▸ y)) else .mismatch i j

theorem resume_here (i : D) (k : Y i → S i) (y : Y i) :
    resumeAt i k ⟨i,y⟩ = .running i (k y) := by simp [resumeAt]

def view : View (Σ i, Q i) (Σ i, Y i) (State S)
  | .mismatch _ _ => none
  | .running i x => match read i x with
    | none => none
    | some (.inr y) => some (.inr (.running i y))
    | some (.inl (q,k)) => some (.inl (⟨i,q⟩,resumeAt i k))

theorem step (i : D) (x : S i) (t : State S) :
    Jump (view read) (some (book code)) (.running i x) t ↔
      ∃ z, Jump (read i) (some (code i)) x z ∧ State.running i z = t := by
  constructor
  · rintro (done|⟨_,⟨j,p⟩,k,eq,h,rfl⟩)
    · rw [view] at done
      split at done
      · contradiction
      · rename_i y hit
        cases done
        exact ⟨_,Or.inl hit,rfl⟩
      · cases done
    · cases eq
      rw [view] at h
      split at h
      · contradiction
      · cases h
      · rename_i q f hit
        obtain ⟨same,rfl⟩ := Prod.mk.inj (Sum.inl.inj (Option.some.inj h))
        change (⟨i,q⟩ : Σ l, Q l) = ⟨j,(code j p).1⟩ at same
        have ij := congrArg Sigma.fst same
        change i = j at ij
        subst j
        have chosen : q = (code i p).1 := eq_of_heq (Sigma.mk.inj same).2
        subst q
        exact ⟨_,Or.inr ⟨_,p,f,rfl,hit,rfl⟩,(resume_here i f _).symm⟩
  · rintro ⟨z,h,rfl⟩
    rcases h with done|⟨_,p,k,eq,call,rfl⟩
    · exact Or.inl (by rw [view,done])
    · cases eq
      exact Or.inr ⟨_,⟨i,p⟩,resumeAt i k,rfl,by rw [view,call]; rfl,resume_here i k _⟩

theorem stays (i : D) (x : S i) {t : State S}
    (path : ReflTransGen (Jump (view read) (some (book code))) (.running i x) t) :
    ∃ z, ReflTransGen (Jump (read i) (some (code i))) x z ∧ State.running i z = t := by
  induction path with
  | refl => exact ⟨_,.refl,rfl⟩
  | tail _ edge ih =>
    obtain ⟨v,path,rfl⟩ := ih
    obtain ⟨z,last,rfl⟩ := (step read code i v _).mp edge
    exact ⟨z,path.tail last,rfl⟩

theorem paths (i : D) (x z : S i) :
    ReflTransGen (Jump (view read) (some (book code))) (.running i x) (.running i z) ↔
      ReflTransGen (Jump (read i) (some (code i))) x z := by
  constructor
  · intro path
    obtain ⟨_,run,e⟩ := stays read code i x path
    cases e
    exact run
  · intro path
    induction path with
    | refl => exact .refl
    | tail _ edge ih => exact ih.tail ((step read code i _ _).mpr ⟨_,edge,rfl⟩)

universe u

variable {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
  (X : Frames Tm Hom) (a : Obj) (prior : G)

theorem run (i : D) (x z : S i) :
    Reaches X (view read) a prior (book code) (.running i x) (.running i z) ↔
      Reaches X (read i) a prior (code i) x z := by
  rw [reaches_iff,paths,reaches_iff]

theorem isolated (i : D) (x : S i) (t : State S)
    (path : Reaches X (view read) a prior (book code) (.running i x) t) :
    ∃ z, Reaches X (read i) a prior (code i) x z ∧ State.running i z = t := by
  obtain ⟨z,run,e⟩ := stays read code i x ((reaches_iff ..).mp path)
  exact ⟨z,(reaches_iff ..).mpr run,e⟩

end Family
end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.LiveCalls
