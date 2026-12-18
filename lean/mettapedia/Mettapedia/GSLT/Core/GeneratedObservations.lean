module

public import Mettapedia.GSLT.Core.StepsFromJudgments
public import Mettapedia.GSLT.Core.OperationalColimitGraphs
public import Mettapedia.Logic.Relation.Certificates

/-!
# Replay of paths through a generated operational theory

The inputs to replay can be raw codes for states. Every intermediate
state is decoded before checking the incident judgments. A decoder
may reject an input and may have many codes for the same state.
Surjectivity of successful decodings suffices for completeness.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.IndexedOperational

open Mettapedia.Logic.Relation (Certificates)
open OperationalColimits (Test)

universe u v w z

structure Decoding (Code : Type u) (X : Type v) where
  read : Code → Option X
  covers : ∀ x, ∃ p, read p = some x

namespace Decoding

variable {W : Type u} {X : Type v} {U : Type w} {Y : Type z}

def keep (X : Type v) : Decoding X X := ⟨some,fun x => ⟨x,rfl⟩⟩

def prod (f : Decoding W X) (g : Decoding U Y) : Decoding (W × U) (X × Y) where
  read p := match f.read p.1, g.read p.2 with
    | some x,some y => some (x,y)
    | _,_ => none
  covers z := by
    obtain ⟨x,h⟩ := f.covers z.1
    obtain ⟨y,k⟩ := g.covers z.2
    exact ⟨(x,y),by simp [h,k]⟩

def list (f : Decoding W X) : Decoding (List W) (List X) where
  read := List.mapM f.read
  covers xs := by
    induction xs with
    | nil => exact ⟨[],rfl⟩
    | cons x xs ih =>
      obtain ⟨p,h⟩ := f.covers x
      obtain ⟨q,k⟩ := ih
      exact ⟨p :: q,by simp [List.mapM_cons,h,k]⟩

def certificates {R : Y → Y → Prop} (d : Decoding W X) (c : Certificates R X) : Certificates R W where
  check a b p := (d.read p).any (c.check a b)
  accepts a b := by
    rw [← c.accepts]
    constructor
    · rintro ⟨p,h⟩
      cases read : d.read p with
      | none => simp [read] at h
      | some x => exact ⟨x,by simpa only [read,Option.any_some] using h⟩
    · rintro ⟨x,h⟩
      obtain ⟨p,read⟩ := d.covers x
      exact ⟨p,by simp [read,h]⟩

end Decoding

namespace Generated

variable (W : Type u) (E : Type v) (F : Type w)

abbrev Chain := List (W × Bool × E)
abbrev Firing := W × Chain W E × W × F × Chain W E
abbrev Path := List (W × Firing W E F)

def Receipt : Test → Type (max u v w)
  | .same => PUnit
  | .equivalent => ULift.{w} (Chain W E)
  | .contraction => Firing W E F
  | .reach => Path W E F
  | .modulo => W × Path W E F × Chain W E

variable {W E F} {X : Type z} {law step : X → X → Prop}
  (d : Decoding W X) (r : Certificates law E) (s : Certificates step F)
  [DecidableEq X]

def convert : Certificates (generated law step).Equiv (Chain W E) :=
  (d.prod (.keep _)).list.certificates r.equivalence

def fire : Certificates (generated law step).Step (Firing W E F) :=
  let c := convert (step := step) d r
  let root : Certificates (fun x y => ∃ a b, (generated law step).Equiv x a ∧
      step a b ∧ (generated law step).Equiv b y)
      (X × Chain W E × X × F × Chain W E) :=
    (c.compose (s.compose c)).via fun x y => by
      change (∃ a, (generated law step).Equiv x a ∧ ∃ b, step a b ∧
          (generated law step).Equiv b y) ↔ _
      simp only [exists_and_left]
  (d.prod ((Decoding.keep _).prod (d.prod (.keep _)))).certificates root

def path : Certificates (generated law step).MultiStep (Path W E F) := by
  letI : DecidableEq (generated law step).Term := ‹DecidableEq X›
  refine (d.prod (.keep _)).list.certificates ((fire d r s).paths.via fun x y => ?_)
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl _
    | head edge _ ih => exact .step edge ih
  · intro h
    induction h with
    | refl => exact .refl
    | step edge _ ih => exact ih.head edge

def test (q : Test) :
    Certificates (fun x y => q.holds (generated law step) x y) (Receipt W E F q) := by
  letI : DecidableEq (generated law step).Term := ‹DecidableEq X›
  cases q with
  | same =>
    exact Decoding.certificates (W := PUnit) ⟨fun _ => some (),fun _ => ⟨.unit,rfl⟩⟩
      Certificates.refl
  | equivalent =>
    exact Decoding.certificates (W := ULift.{w} _) ⟨fun p => some p.down,fun x => ⟨⟨x⟩,rfl⟩⟩
      (convert d r)
  | contraction => exact fire d r s
  | reach => exact path d r s
  | modulo =>
    exact (d.prod (.keep _)).certificates ((path d r s).compose (convert d r))

#print axioms test

end Generated
end Mettapedia.GSLT.IndexedOperational
