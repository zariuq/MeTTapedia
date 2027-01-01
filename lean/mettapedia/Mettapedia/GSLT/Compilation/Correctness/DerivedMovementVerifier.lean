module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementStack

/-!
# Success, refusal and finite observation of certificate checking

The reader exposes one rule request at a time. The number of nodes
of the submitted forest bounds its work even on a rejection. A
shorter run can leave an outstanding task. Success is equivalent to
a run of the shared Transform machine.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Native.Copying.Converting (Proof)

variable {A B C : Stage} {f g : Pattern → Pattern}

namespace Check

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.Bindings
open Interface (Frames)
open EngineCoded.Schematic.Uniform.Conversion (Claim Label rules dataOf)
open Engine (RelationEnv)
open Relation (ReflTransGen)

inductive Outcome where
  | passed
  | refused
  | pending
  deriving DecidableEq, Repr

variable (env : RelationEnv) (lang : LanguageDef.Source)

/-- Exhaustion leaves the task intact. A missing or malformed rule
result is a final refusal. -/
def status : State → Outcome
  | none => .refused
  | some [] => .passed
  | some (_::_) => .pending

def visit : ℕ → State → State × ℕ
  | 0,x => (x,0)
  | n+1,x =>
    match advance env lang x with
    | none => (x,0)
    | some y =>
      let p := visit n y
      (p.1,p.2+1)

theorem stopped (x : State) : advance env lang x = none ↔ status x ≠ .pending := by
  rcases x with _|⟨_|⟨⟨q,⟨l,ps⟩⟩,xs⟩⟩ <;> simp [status,advance]

theorem worked {x y : State} (jump : Step env lang x y) : work y < work x := by
  have move := (step ..).mp jump
  rcases x with _|⟨_|⟨⟨q,⟨l,ps⟩⟩,xs⟩⟩ <;> try contradiction
  cases move
  cases h : rules env (dataOf lang) q l with
  | none => simp [resume,work,nodesList,nodes]
  | some qs =>
    rw [resume]
    split
    · rename_i len
      simp only [work,List.map_append,List.map_snd_zip (le_of_eq len.symm),nodes_append,List.map_cons,
        nodesList,nodes]
      omega
    · simp [work,nodesList,nodes]

theorem advances (n : ℕ) (x : State) :
    ReflTransGen (Step env lang) x (visit env lang n x).1 := by
  induction n generalizing x with
  | zero => exact .refl
  | succ n ih =>
    rw [visit]
    split
    · exact .refl
    · rename_i y h
      exact .head ((step ..).mpr h) (ih y)

theorem unchanged {x y : State} (run : ReflTransGen (Step env lang) x y) :
    valid env lang y ↔ valid env lang x := by
  induction run with
  | refl => exact Iff.rfl
  | tail _ h ih => exact (invariant _ _ h).trans ih

theorem sufficient (n : ℕ) (x : State) (enough : work x ≤ n) :
    status (visit env lang n x).1 ≠ .pending := by
  induction n generalizing x with
  | zero =>
    rw [visit]
    apply (stopped ..).mp
    cases h : advance env lang x with
    | none => rfl
    | some y =>
      have lt := worked _ _ ((step ..).mpr h)
      omega
  | succ n ih =>
    rw [visit]
    split
    · exact (stopped ..).mp (by assumption)
    · rename_i y h
      have lt := worked _ _ ((step ..).mpr h)
      exact ih y (by omega)

theorem truthful (n : ℕ) (x : State) (enough : work x ≤ n) :
    (visit env lang n x).1 = some [] ↔ valid env lang x := by
  have done := sufficient env lang n x enough
  rw [← unchanged env lang (advances env lang n x)]
  cases result : (visit env lang n x).1 with
  | none => simp [valid]
  | some jobs =>
    rw [result] at done
    cases jobs with
    | nil => simp [valid]
    | cons => exact (done rfl).elim

universe u
variable {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Frames Tm Hom) (a : Obj) (prior : G)

theorem run (x : State) :
    LiveCalls.Reaches X view a prior (book env lang) x (some []) ↔ valid env lang x := by
  rw [LiveCalls.reaches_iff]
  constructor
  · intro h
    exact (unchanged env lang h).mp (by simp [valid])
  · intro ok
    have path := advances env lang (work x) x
    rwa [(truthful _ _ _ _ le_rfl).mpr ok] at path

theorem certificate (q : Claim) (p : Proof) :
    LiveCalls.Reaches X view a prior (book env lang) (some [(q,p)]) (some []) ↔
      p.verify env lang q := by
  rw [run]
  simp [valid]

end Check

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement
