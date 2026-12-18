module

public import Mettapedia.GSLT.Compilation.Correctness.DependentOperational
public import Mettapedia.GSLT.Core.GeneratedObservations

/-!
# Replay of dependent transitions from raw endpoints

Every endpoint, including an intermediate in an equation path, must
come with typing evidence in the chosen open context. The same check
is required for an empty path. A movement record carries one proof of
a selected transition and the two oriented conversion paths.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Public.View

open Mettapedia.Logic.Relation (Certificates)
open IndexedOperational
open IndexedOperational.OperationalColimits (Test)

variable {n : Nat} (A : View n)

abbrev Endpoint (n : Nat) := Term n × DependentFormation.Standard.Evidence n

abbrev endpoint (x : Term n) := Check.field A.profile.context x A.profile.sort

abbrev checks (x : Term n) := Check.verify A.L.entry (A.endpoint x)

def read (p : Endpoint n) : Option A.State :=
  if ok : A.checks p.1 p.2 then
    some ⟨p.1,((DependentFormation.formation (P := DependentJudgments.program A.L.entry) _ _).mp
      ((Check.verify_iff A.L.entry (A.endpoint p.1)).mp ⟨p.2,ok⟩)).typing⟩
  else none

theorem read_sound {p : Endpoint n} {x : A.State} (ok : A.read p = some x) : x.val = p.1 := by
  unfold read at ok
  split at ok
  · exact congrArg Subtype.val (Option.some.inj ok.symm)
  · contradiction

theorem read_complete (x : A.State) : ∃ h, A.read (x.val,h) = some x := by
  obtain ⟨proof,ok⟩ := (Check.verify_iff A.L.entry (A.endpoint x.val)).mpr
    ((DependentFormation.formation (P := DependentJudgments.program A.L.entry) _ _).mpr ⟨A.checked.context,x.property⟩)
  refine ⟨proof,?_⟩
  unfold read
  rw [dite_eq_left (show A.checks (x.val,proof).1 (x.val,proof).2 from ok)]

def endpointsReader : Decoding (Endpoint n) A.State where
  read := A.read
  covers x := by
    obtain ⟨h,ok⟩ := A.read_complete x
    exact ⟨(x.val,h),ok⟩

abbrev Receipt := Generated.Receipt (Endpoint n) (A.Evidence .equation) (A.Evidence .reduction)

def root (k : Role) : Certificates (A.enabled k) (A.Evidence k) :=
  ⟨A.verify k,fun _ _ => Iff.rfl⟩

def test (q : Test) : Certificates (fun x y => q.holds A.program x y) (A.Receipt q) :=
  Generated.test A.endpointsReader (A.root .equation) (A.root .reduction) q

theorem test_iff (q : Test) (x y : A.State) :
    (∃ h, (A.test q).check x y h) ↔ q.holds ((original n).obj A).theory x y :=
  ((A.test q).accepts x y).trans ⟨q.carry A.comparison.inv,q.carry A.comparison.hom⟩

abbrev Submission (q : Test) :=
  DependentFormation.Standard.Evidence n × DependentFormation.Standard.Evidence n × A.Receipt q

def inspect (q : Test) (x y : Term n) (h : A.Submission q) : Bool :=
  match A.read (x,h.1), A.read (y,h.2.1) with
  | some a,some b => (A.test q).check a b h.2.2
  | _,_ => false

theorem inspect_iff (q : Test) (x y : Term n) :
    (∃ h, A.inspect q x y h) ↔ ∃ a b : A.State, a.val = x ∧ b.val = y ∧
      q.holds ((original n).obj A).theory a b := by
  constructor
  · rintro ⟨⟨p,r,z⟩,ok⟩
    unfold inspect at ok
    split at ok
    · rename_i a b left right
      exact ⟨a,b,A.read_sound left,A.read_sound right,(A.test_iff q a b).mp ⟨z,ok⟩⟩
    · contradiction
  · rintro ⟨a,b,rfl,rfl,yes⟩
    obtain ⟨p,left⟩ := A.read_complete a
    obtain ⟨r,right⟩ := A.read_complete b
    obtain ⟨z,test⟩ := (A.test_iff q a b).mpr yes
    exact ⟨(p,r,z),by simp only [inspect,left,right,test]⟩

theorem refuses_unformed (q : Test) {x y : Term n} (no : ∀ a : A.State, a.val ≠ x)
    (h : A.Submission q) : A.inspect q x y h = false := by
  by_contra fail
  obtain ⟨a,_,same,_,_⟩ := (A.inspect_iff q x y).mp ⟨h,Bool.eq_true_of_not_eq_false fail⟩
  exact no a same

#print axioms test_iff
#print axioms inspect_iff
#print axioms refuses_unformed

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Public.View
