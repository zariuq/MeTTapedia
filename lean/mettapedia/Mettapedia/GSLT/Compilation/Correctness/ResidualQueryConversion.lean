module

public import Mettapedia.GSLT.Compilation.Correctness.ResidualQuerySearch
public import Mettapedia.GSLT.Compilation.Correctness.ConditionalSearch

/-!
# Conversion with private relation results

For any equivalence the finite approximations below include each input
first and show that same input only once. Other terms may represent it
as well. The two closed acknowledgement patterns reject every different
presentation. This proves equality of judgments even when the theory
identifies the acknowledgement with another term. No decidable test of
the supplied equivalence is required in the executable program.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ResidualQueries

open Mettapedia.OSLF.MeTTaIL Syntax RuleBinding CoreReduction OrderedQueries

namespace Scoped

open ScopedPremiseCorrespondence
open ToTransform (Image Test Code perform)
open ReferenceStep (Frame Inputs Witness)
open Match (Bindings)
open Control.FairOccurrenceEnumeration (Enumerates)
open ScopedContexts (Place Load Layer Focused converted modulo)
open Mettapedia.OSLF.MeTTaIL.PatternEnumeration (initial covered)
open scoped Mettapedia.OSLF.MeTTaIL.PatternEnumeration

variable (T : Setoid Pattern) (env : Engine.RelationEnv) (l : LanguageDef.Source)

open Classical
private noncomputable def representatives : ScopedSearch.Supply := fun n p =>
  p :: (initial Pattern n).filter (fun x => decide (x ≠ p ∧ T.r p x))

private theorem coverage (p : Pattern) :
    Enumerates (fun n => representatives T n p) (T.r p) := by
  constructor
  · intro n v h
    rcases List.mem_cons.mp h with rfl | m
    · exact T.iseqv.refl _
    · exact (of_decide_eq_true (List.mem_filter.mp m).2).2
  · intro v h
    refine ⟨Encodable.encode v,fun i hi => ?_⟩
    by_cases same : v = p
    · exact List.mem_cons.mpr (.inl same)
    · exact List.mem_cons.mpr (.inr (List.mem_filter.mpr
        ⟨covered v hi,decide_eq_true ⟨same,h⟩⟩))

private theorem single (n : Nat) : Once (representatives T n) := by
  refine ⟨_,rfl,fun mem => ?_⟩
  exact (of_decide_eq_true (List.mem_filter.mp mem).2).1 rfl

private theorem coincide {α : Type} {P Q : α → Prop} {a b : Nat → List α}
    (aSound : Enumerates a P) (bSound : Enumerates b Q) (same : ∀ i, a i = b i) : P = Q := by
  funext x
  apply propext
  constructor
  · intro h
    obtain ⟨n,here⟩ := aSound.complete _ h
    exact bSound.sound n x ((same n) ▸ here n le_rfl)
  · intro h
    obtain ⟨n,here⟩ := bSound.complete _ h
    exact aSound.sound n x ((same n).symm ▸ here n le_rfl)

/-- A finite derivation retains every witness, in either direction. -/
theorem converted_eq :
    converted T (translate env l) = converted T (RequestInputs.translate .schematic env l) := by
  funext s w t
  exact congrFun (coincide
    (ScopedSearch.answers_with (coverage T) (translate env l) [] (.inl s))
    (ScopedSearch.answers_with (coverage T) (RequestInputs.translate .schematic env l) [] (.inl s))
    (fun n => level_exact env l (single T) [] n s)) (answer (w,t))

private theorem finish_replay {k : Nat} {after before : Question → List Response}
    (h : Replay k after before) (sites : Frame) (ps : List Premise) (safe : ∀ p ∈ ps, avoids k p)
    (bs : Bindings) :
    let finish := fun tests call =>
      (Hosting.Premises.CallReturn.Enumeration.bodyAnswers call
        (CallFirings.visit perform tests bs fun _ b => .yield (.inr b))).filterMap Sum.getRight?
    finish (ports k sites (ps.map (lower k))) after =
      finish (RequestInputs.tests .schematic sites ps) before := by
  dsimp only
  apply congrArg (List.filterMap Sum.getRight?)
  exact h.tests bs sites ps safe _ _ (fun _ _ => rfl)

theorem finish_eq (sites : Frame) (ps : List Premise) (safe : ∀ p ∈ ps, avoids (width l) p)
    (bs : Bindings) :
    ConditionalExecution.finish T (translate env l)
        (ports (width l) sites (ps.map (lower (width l)))) bs =
      ConditionalExecution.finish T (RequestInputs.translate .schematic env l)
        (RequestInputs.tests .schematic sites ps) bs := by
  refine coincide (ConditionalSearch.finished (coverage T) (translate env l) []
    (ports (width l) sites (ps.map (lower (width l)))) bs)
    (ConditionalSearch.finished (coverage T) (RequestInputs.translate .schematic env l) []
      (RequestInputs.tests .schematic sites ps) bs) ?_
  exact fun n => finish_replay (level_replay env l (single T) [] n).2 sites ps safe bs

theorem load_eq (k : Nat) (sites : Frame) (ps : List Premise) (p : Layer) (request : Pattern) :
    Load (ports k sites (ps.map (lower k))) p request =
      Load (RequestInputs.tests .schematic sites ps) p request := by
  rcases ps with _ | ⟨q,_|_⟩
  · rfl
  · cases q with
    | relationQuery =>
      simp only [List.map_cons,List.map_nil,ports,lower,port,RequestInputs.tests,RequestInputs.port]
      split <;> rfl
    | freshness => simp [ports,lower,port,read_key,RequestInputs.tests,RequestInputs.port,Load]
    | _ => rfl
  · have many (a b : Test) (ts : List Test) : Load (a::b::ts) p request = False := by
      cases a with
      | solve _ child => cases child <;> rfl
      | _ => rfl
    simp only [ports,List.map_cons,RequestInputs.tests,many]

theorem place_eq : Place (translate env l) = Place (RequestInputs.translate .schematic env l) := by
  funext p s a t
  simp only [Place,rule_at,RequestInputs.rule_at,compile,RequestInputs.encode,rule,load_eq]

theorem modulo_eq : modulo T (translate env l) = modulo T (RequestInputs.translate .schematic env l) := by
  unfold modulo
  rw [place_eq]

theorem focused_eq (select : Nat → Bool) :
    Focused select (converted T (translate env l)) (modulo T (translate env l)) =
    Focused select (converted T (RequestInputs.translate .schematic env l))
      (modulo T (RequestInputs.translate .schematic env l)) := by
  rw [converted_eq,modulo_eq]

#print axioms converted_eq
#print axioms finish_eq
#print axioms focused_eq

end Scoped

end Mettapedia.GSLT.Compilation.Correctness.ResidualQueries
