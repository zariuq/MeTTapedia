module

public import Mettapedia.GSLT.Compilation.Correctness.IndexedSourceReplay

/-!
# Reading a higher-order firing at a displayed pair of endpoints

The firing substitutes the actual functions into the open rule.
A caller can display the beta-reduced results, including results
under lambdas. The displayed terms are checked at both types and
every change of type or term has a conversion certificate.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndexedSource.Execution

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open DependentFormation.Standard (Evidence decoder)
open StructuralConversionCode (Code)

local instance : DecidableRel Tower.rules.headEq :=
  fun x y => LevelTower.instDecidableHeadEq x y

variable {n : Nat} (p : Program) (Γ : Tower.Ctx n)

structure Boundary (n : Nat) where
  original : Evidence n
  displayed : Evidence n
  term : Code Tower.Head decoder.Code n
  type : Code Tower.Head decoder.Code n

def Agrees (x y : Point n) :=
  FormationSensitive.Judgment p.entry.rules Γ y.term x.type ∧
    y.Typed p.entry Γ ∧
    Conv p.entry.rules.headEq x.term y.term p.entry.rules.computation ∧
    Conv p.entry.rules.headEq x.type y.type p.entry.rules.computation

def compare (x y : Point n) (h : Boundary n) :=
  p.entry.verify Γ y.term x.type h.original &&
    y.verify p.entry Γ h.displayed &&
    h.term.check Tower.rules.headEq decoder.decode x.term y.term &&
    h.type.check Tower.rules.headEq decoder.decode x.type y.type

theorem compare_iff (x y : Point n) : (∃ h, compare p Γ x y h) ↔ Agrees p Γ x y := by
  constructor
  · rintro ⟨h,ok⟩
    simp only [compare,Bool.and_eq_true] at ok
    exact ⟨p.entry.sound ok.1.1.1,p.entry.sound ok.1.1.2,
      Code.check_sound (headEq := Tower.rules.headEq) decoder ok.1.2,
      Code.check_sound (headEq := Tower.rules.headEq) decoder ok.2⟩
  · rintro ⟨a,b,t,u⟩
    obtain ⟨ha,yes⟩ := (p.entry.verify_iff _ _ _).mpr a
    obtain ⟨hb,ok⟩ := (p.entry.verify_iff _ _ _).mpr b
    obtain ⟨ht,left⟩ := (Code.conversion_iff_checked (headEq := Tower.rules.headEq) decoder).mp t
    obtain ⟨hu,right⟩ := (Code.conversion_iff_checked (headEq := Tower.rules.headEq) decoder).mp u
    refine ⟨⟨ha,hb,ht,hu⟩,?_⟩
    simp only [compare,Point.verify,Bool.and_eq_true]
    exact ⟨⟨⟨yes,ok⟩,left⟩,right⟩

def propose (fuel : Nat) (x y : Point n) : Option (Boundary n) := do
  let conv := StructuralConversionSearch.compare decoder (fun _ => none)
    (headEq := Tower.rules.headEq) fuel (n := n)
  return ⟨← p.entry.prove fuel Γ y.term x.type,← p.entry.prove fuel Γ y.term y.type,
    ← conv x.term y.term,← conv x.type y.type⟩

structure Firing where
  before : Point n
  after : Point n
  left : Boundary n
  right : Boundary n
  log : Record p (n := n)

def fires (x y : Point n) (offer : Firing p (n := n)) :=
  compare p Γ offer.before x offer.left && compare p Γ offer.after y offer.right &&
    check p Γ (.step offer.before offer.after) offer.log

def Step (x y : Point n) :=
  ∃ a b, Derives p Γ (.step a b) ∧ Agrees p Γ a x ∧ Agrees p Γ b y

theorem fires_iff (x y : Point n) : (∃ h, fires p Γ x y h) ↔ Step p Γ x y := by
  constructor
  · rintro ⟨h,ok⟩
    simp only [fires,Bool.and_eq_true] at ok
    exact ⟨h.before,h.after,(check_iff p Γ _).mp ⟨_,ok.2⟩,
      (compare_iff p Γ _ _).mp ⟨_,ok.1.1⟩,(compare_iff p Γ _ _).mp ⟨_,ok.1.2⟩⟩
  · rintro ⟨a,b,step,left,right⟩
    obtain ⟨log,checked⟩ := (check_iff p Γ _).mpr step
    obtain ⟨l,hl⟩ := (compare_iff p Γ _ _).mpr left
    obtain ⟨r,hr⟩ := (compare_iff p Γ _ _).mpr right
    exact ⟨⟨a,b,l,r,log⟩,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hl,hr⟩,checked⟩⟩

theorem boundaries {x y : Point n} {h : Firing p (n := n)} (ok : fires p Γ x y h) :
    h.before.Typed p.entry Γ ∧ h.after.Typed p.entry Γ ∧ x.Typed p.entry Γ ∧ y.Typed p.entry Γ := by
  simp only [fires,Bool.and_eq_true] at ok
  obtain ⟨a,b⟩ := step_typed p Γ ((check_iff p Γ _).mp ⟨_,ok.2⟩)
  exact ⟨a,b,((compare_iff p Γ _ _).mp ⟨_,ok.1.1⟩).2.1,
    ((compare_iff p Γ _ _).mp ⟨_,ok.1.2⟩).2.1⟩

def submit (fuel : Nat) (raw : Query n) (log : Record p (n := n))
    (x y : Point n) : Option (Firing p (n := n)) := do
  let .step a b := raw | none
  let h := Firing.mk a b (← propose p Γ fuel a x) (← propose p Γ fuel b y) log
  if fires p Γ x y h then some h else none

theorem submitted {fuel : Nat} {raw : Query n} {log : Record p (n := n)} {x y : Point n}
    {h : Firing p (n := n)} (ok : submit p Γ fuel raw log x y = some h) :
    raw = .step h.before h.after ∧ h.log = log ∧ fires p Γ x y h := by
  unfold submit at ok
  split at ok
  swap
  · contradiction
  obtain ⟨_,_,later⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp later
  dsimp only at last
  split at last
  · cases last
    exact ⟨rfl,rfl,by assumption⟩
  · contradiction

#print axioms fires_iff
#print axioms boundaries
#print axioms submitted

end Mettapedia.GSLT.Compilation.Correctness.IndexedSource.Execution
