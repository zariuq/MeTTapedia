module

import all Init.Prelude

public import Mettapedia.GSLT.Compilation.Correctness.FamilyFormation
meta import Mettapedia.GSLT.Compilation.Correctness.FamilyFormation

/-!
# Two formations of one unannotated binder

The empty external context supplies no choice of the domain. Both
sides of the equation must agree. Each choice gives a real call in
the same presentation, at the same declaration position.
-/

@[expose] public section

set_option autoImplicit false
set_option cbv.maxSteps 1000000
set_option maxHeartbeats 1500000

namespace Mettapedia.Validation.GSLT.FamilyFormation

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyFormation
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (Sequent)
open ParametricDecode (Declarations heads)

def signature := heads [⟨.plain "X",[]⟩,⟨.plain "Y",[]⟩]

def declaration : Declarations signature where
  rules := [⟨[],by simp,⟨"Id",[],[],
    .equation (.lambda (some "x") (.bvar 0)) (.lambda (some "y") (.bvar 0)),[],none,[]⟩⟩]

def first : Position declaration := ⟨0,by decide⟩
def x : Ty signature (Variables declaration first) := .con "X" [] (by decide)
def y : Ty signature (Variables declaration first) := .con "Y" [] (by decide)

def simple (ts : Arguments declaration first) :=
  (validate declaration first ts).toOption.any (fun body => body.1.isEmpty)

theorem choices : simple [x,x] ∧ simple [y,y] ∧ ¬ simple [x,y] ∧ ¬ simple [x] := by
  decide +kernel

theorem form {ts : Arguments declaration first} (ok : simple ts) :
    ∃ b, Formed declaration first ts b ∧ b.1 = [] := by
  unfold simple at ok
  cases h : validate declaration first ts with
  | error msg => rw [h] at ok; contradiction
  | ok b =>
    rw [h] at ok
    exact ⟨b,(validate_iff _ _ _ _).mp h,List.isEmpty_iff.mp ok⟩

abbrev closed : Frame (ParametricSource.objects declaration Empty) := ⟨Empty,Empty.elim⟩

theorem issued {ts : Arguments declaration first} (ok : simple ts) :
    ∃ b : Body declaration first ts, ∃ q : Sequent (ParametricSource.arities declaration Empty) closed,
      validate declaration first ts = .ok b ∧
      (((Sequents.program declaration).instances Empty).sequents.firings
        (fun j (_ : Unit) => Sequent.encode j)).calls.leastModel q () := by
  obtain ⟨b,typed,nil⟩ := form ok
  let σ : Variables declaration first → Ty signature Empty :=
    fun p => False.elim (List.not_mem_nil p.property)
  obtain ⟨ps,c⟩ := b
  change ps = [] at nil
  subst ps
  have source := Sequents.Derives.rule (d := declaration) (B := closed) first ts ([],c) typed σ
    (fun i => Fin.elim0 i) [] (by simp)
  exact ⟨([],c),_,(validate_iff _ _ _ _).mpr typed,(Sequents.transform_iff closed _).mpr source⟩

theorem admitted : Admissible declaration := by
  intro i
  have eq : i = first := by
    apply Fin.ext
    have small : i.val < 1 := i.isLt
    exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ small)
  subst i
  obtain ⟨b,h,_⟩ := form choices.1
  exact ⟨_,b,h⟩

theorem no_guess : ParametricSource.admitted declaration = false := by
  by_contra wrongly
  obtain ⟨_,firstSite,_⟩ := form choices.1
  obtain ⟨_,secondSite,_⟩ := form choices.2.1
  have same := unique_if_admitted declaration (by simpa using wrongly) firstSite secondSite
  exact absurd (List.cons.inj same).1 (by decide +kernel)


/-- The same written parameter sits under two binders of a domain
chosen at formation time. Each solution determines its own actual
dependency telescope. -/
def contextual : Declarations signature where
  rules := [⟨[],by simp,⟨"Dependent",[("m",x)],[],
    .equation (.lambda (some "u") (.fvar "m")) (.lambda (some "z") (.fvar "m")),[],none,[]⟩⟩]

def only : Position contextual := ⟨0,by decide⟩

def used (ts : Arguments contextual only) : Option (List (Ty signature (Parameter []))) := do
  let _ ← (validate contextual only ts).toOption
  return (ParametricSource.arity (Scope contextual only ts) ("m",x)).1

def usedNames (ts : Arguments contextual only) : Option (List String) := do
  (← used ts).mapM fun a => match a.expr with
    | .con name [] => some name
    | _ => none

#guard usedNames [x,x] == some ["X"]
#guard usedNames [y,y] == some ["Y"]
#guard (used [x,y]).isNone

/-- A fresh variable is local to the hypothetical premise and cannot
be supplied implicitly to a variable declared outside that premise. -/
def isolated : Declarations signature where
  rules := [⟨[],by simp,⟨"Local",[("m",x)],
    [.fresh "u" y [.proving (.holds .equation) [] none (.fvar "m") (.fvar "m")]],
    .equation (.lambda (some "u") (.fvar "m")) (.lambda (some "z") (.fvar "m")),[],none,[]⟩⟩]

def noEscape : Bool := Id.run do
  let i : Position isolated := ⟨0,by decide⟩
  let ts : Arguments isolated i := [y,y]
  if !(validate isolated i ts).toOption.isSome then return false
  return (ParametricSource.arity (Scope isolated i ts) ("m",x)).1.isEmpty

#guard noEscape

end Mettapedia.Validation.GSLT.FamilyFormation

#print axioms Mettapedia.Validation.GSLT.FamilyFormation.choices
#print axioms Mettapedia.Validation.GSLT.FamilyFormation.issued
#print axioms Mettapedia.Validation.GSLT.FamilyFormation.admitted
