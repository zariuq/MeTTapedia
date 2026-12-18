module

public import Mettapedia.GSLT.Compilation.Correctness.TypedProofIndRecovery
public import Mettapedia.GSLT.Core.FilteredEventHistories

/-!
# Declared observations of the ordered typed proof

A value attached to a declaration is read once per use in a proof.
The criterion for transport inspects exactly the used declaration
positions. It applies to arbitrary interpreted operators and survives
permutation of their fields. Missing observations remain distinct
from declared zeroes.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness

open _root_.CategoryTheory
open Mettapedia.OSLF.MeTTaIL ReferenceStep
open AuthoredStages.RuleObservations (chargesAt readings ordered charges_read)

namespace ReplacementInterpretations.Carries

variable {f : Control.OperatorTemplates.Action} {index : Nat → Nat}

open AuthoredStages.RuleObservations (sequence)

mutual
theorem rule_positions {d e : Witness} (ok : Carries f index d e) :
    AuthoredStages.RuleObservations.positions e =
      (AuthoredStages.RuleObservations.positions d).map index := by
  cases ok with
  | base => rfl
  | step _ inner _ _ =>
    rw [AuthoredStages.RuleObservations.positions,AuthoredStages.RuleObservations.positions]
    exact rule_positions inner
  | rule _ _ children =>
    rw [AuthoredStages.RuleObservations.positions,AuthoredStages.RuleObservations.positions,
      List.map_cons,premise_positions children]
  | all children =>
    rw [AuthoredStages.RuleObservations.positions,AuthoredStages.RuleObservations.positions]
    exact premise_positions children
termination_by sizeOf d

theorem premise_positions {ds es : List Witness} (ok : List.Forall₂ (Carries f index) ds es) :
    sequence es = (sequence ds).map index := by
  cases ok with
  | nil => rfl
  | cons first rest =>
    rw [AuthoredStages.RuleObservations.sequence,AuthoredStages.RuleObservations.sequence,
      List.map_append,rule_positions first,premise_positions rest]
termination_by sizeOf ds
end

#print axioms rule_positions

end ReplacementInterpretations.Carries

namespace AuthoredStages.Roots

open RuleObservations (positions)
open Mettapedia.CategoryTheory (IndDiagram)

abbrev Weights := RuleObservations.Table

namespace Weights

variable {V : Type} {A B C : Family}

def used (A : Family) (i : Nat) :=
  ∃ p : A.Original, i ∈ positions (A.entry p.val).proof

def values (a : Weights V) (p : A.Replay) :=
  chargesAt a A.stage (entry p).proof

theorem source (a : Weights V) (p : A.Replay) :
    values a p = readings a A.stage (entry p).sites :=
  charges_read a (entry p) (A.issued.symm p).property

def Keeps (a b : Weights V) (f : A ⟶ B) :=
  ∀ m : Interpretation, Acts m f.pick → ∀ i, used A i →
    b.lookup B.stage (m.index i) = a.lookup A.stage i

theorem keeps_iff (a b : Weights V) (f : A ⟶ B) :
    Keeps a b f ↔ ∀ p : A.Replay, values b (checked.map f p) = values a p := by
  have move (m : Interpretation) (acts : Acts m f.pick) (p : A.Replay) :
      values b (checked.map f p) =
        (positions (entry p).proof).map (fun i => b.lookup B.stage (m.index i)) := by
    have eq : positions (entry (checked.map f p)).proof =
        (positions (entry p).proof).map m.index :=
      (acts (A.issued.symm p)).2.2.1.rule_positions
    unfold values chargesAt
    rw [eq,List.map_map]
    rfl
  constructor
  · intro preserve p
    obtain ⟨m,acts⟩ := f.valid
    rw [move m acts]
    exact List.map_congr_left fun i mem => preserve _ acts i ⟨A.issued.symm p,mem⟩
  · rintro laws m acts i ⟨p,seen⟩
    exact List.map_inj_left.mp ((move m acts (A.issued p)).symm.trans (laws (A.issued p))) i seen

theorem Keeps.comp {a b c : Weights V} {f : A ⟶ B} {g : B ⟶ C}
    (first : Keeps a b f) (last : Keeps b c g) : Keeps a c (f ≫ g) := by
  apply (keeps_iff ..).mpr
  exact fun p => ((keeps_iff ..).mp last (checked.map f p)).trans ((keeps_iff ..).mp first p)

def test [DecidableEq V] (a b : Weights V) {S T : Table.Object} (f : S ⟶ T) :=
  (List.finRange S.size).all fun i =>
    decide (values b (Table.named T (Table.value f i)) = values a (Table.named S i))

theorem test_iff [DecidableEq V] (a b : Weights V) {S T : Table.Object} (f : S ⟶ T) :
    test a b f ↔ Keeps a b f.hom := by
  rw [keeps_iff]
  simp only [test,List.all_eq_true,List.mem_finRange,true_implies,decide_eq_true_eq]
  exact ⟨fun h p => h p.val,fun h i => h (Table.named S i)⟩

#print axioms source
#print axioms keeps_iff
#print axioms Keeps.comp
#print axioms test_iff

end Weights
end AuthoredStages.Roots
end Mettapedia.GSLT.Compilation.Correctness
