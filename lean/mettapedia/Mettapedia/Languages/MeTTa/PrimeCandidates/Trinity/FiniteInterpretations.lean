module

public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.Triangle
public import Mettapedia.Languages.MeTTa.Relay.ModelEvidence
import Mathlib.Tactic.FinCases

/-!
# Comparing finite interpretations

The operational face contains a total table of replies on which the
study succeeds. The dependent face contains a natural interpretation
and proofs of its clauses. Reading it back requires a bound on the
*finite* input cells. The set face contains finite models in the ordinary
first-order semantics. The comparison recovers a finite model from the
natural interpretation by choosing its bounded entries.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.FiniteInterpretations

open Mettapedia.Logic.LP.ClauseModels
open Mettapedia.Languages.MeTTa.Relay
open AllResults PartialInterpretation TableRequests GradualModels ModelInterpretation
open Mettapedia.Computability.ComputationalTrinity

variable {σ : TableRequests.Signature} {n : ℕ}

def Bounded (n : ℕ) (I : Interpretation σ) : Prop :=
  ∀ c : Cell σ n, ∃ v, atCell I c = code c v

theorem code_injective (c : Cell σ n) : Function.Injective (code c) := by
  rcases c with k | (a | b)
  · exact Fin.val_injective
  · exact Fin.val_injective
  · intro l r e
    change Bool at l r
    cases l <;> cases r <;> first | rfl | contradiction

theorem bounded (pos : 0 < n) (u : Total σ n) : Bounded n (embed pos u) :=
  fun c => ⟨u c,embed_honors pos u (w := full u) (fun _ _ h => Option.some.inj h) c _ rfl⟩

noncomputable def recover (I : Interpretation σ) (h : Bounded n I) : Total σ n :=
  fun c => (h c).choose

theorem answers (I : Interpretation σ) (h : Bounded n I) :
    Honors (full (recover I h)) I := by
  intro c v read
  obtain rfl : recover I h c = v := Option.some.inj read
  exact (h c).choose_spec

theorem recovers (pos : 0 < n) (u : Total σ n) :
    recover (embed pos u) (bounded pos u) = u := by
  funext c
  apply code_injective
  exact ((bounded pos u c).choose_spec).symm.trans
    (embed_honors pos u (w := full u) (fun _ _ h => Option.some.inj h) c _ rfl)

variable [DecidableEq σ.vars] {pos : 0 < n} {cs : Problem σ}

/-- A bounded interpretation agrees with its recovered table at every
literal. The two need not agree away from the finite argument tuples. -/
def interpret (I : Interpretation σ) (h : Bounded n I)
    (selection : Matrix pos cs I) : Evidence pos cs (recover I h) := by
  intro j a
  let pick := selection j a
  refine ⟨pick.val, (accepts_iff _ _ _).mp ?_⟩
  rw [← literal_value (answers I h) _ (literal_correct _ _ _)]
  exact pick.property

structure Typed (pos : 0 < n) (cs : Problem σ) where
  world : Interpretation σ
  fits : Bounded n world
  instanceProof : Conjunction pos cs world

abbrev ModelsAt (n : ℕ) (cs : Problem σ) :=
  {T : Tables σ n // @Models σ cs (Fin n) T.structureOf}

noncomputable def meaning (v : Typed pos cs) : ModelsAt n cs :=
  ⟨table (recover v.world v.fits),
   (evidence_iff _ pos cs).mp ⟨interpret v.world v.fits ((instances _ _ _) v.instanceProof)⟩⟩

variable [DecidableEq (Cell σ n)] (t : Study (Evidence pos cs) (fun _ => none))

abbrev Success := {u : Total σ n // t.observe u = .yes}

noncomputable def certify (x : Success t) : Typed pos cs :=
  let e := t.prove x.val (extends_nothing _) x.property
  ⟨embed pos x.val,bounded pos x.val,
    (instances _ _ _).symm ((specialize pos cs x.val).symm e)⟩

def direct (x : Success t) : ModelsAt n cs :=
  ⟨table x.val,(evidence_iff _ _ _).mp ⟨t.prove _ (extends_nothing _) x.property⟩⟩

theorem agrees (x : Success t) : meaning (certify t x) = direct t x :=
  Subtype.ext (congrArg (⇑table) (recovers pos x.val))

noncomputable def comparison : Comparison.{0,0,0} Closed :=
  triangleOfThree (certify t) meaning (direct t) (agrees t)

/-- The set comparison loses no successful table once work is
finished. Intermediate proof terms may still discriminate routes. -/
theorem complete (done : t.Finished) : Function.Bijective (direct t) := by
  constructor
  · intro a b eq
    exact Subtype.ext (table.injective (congrArg Subtype.val eq))
  · rintro ⟨T,model⟩
    let u : Total σ n := table.symm T
    have hu : table u = T := table.apply_symm_apply _
    have holds := (evidence_iff u pos cs).mpr (by rw [hu]; exact model)
    have yes := (t.decides u (extends_nothing _) (done u (extends_nothing _))).mpr holds
    exact ⟨⟨u,yes⟩,Subtype.ext hu⟩


section Boundary

/-- A one-element domain fixes the values of both a nullary symbol
and a unary operation. The bare natural telescope fixes neither. -/
abbrev tiny : TableRequests.Signature where
  constants := Unit
  vars := ℕ
  relationSymbols := Empty
  relationArity := Empty.elim
  functionSymbols := Unit
  functionArity _ := 1

abbrev point : Mettapedia.Logic.LP.Term tiny := .const ()
abbrev atPoint : Mettapedia.Logic.LP.Term tiny := .app () (fun _ => point)
def fixedPoint : Problem tiny := [[.pos (.inr (atPoint,point))]]

def outside : Interpretation tiny :=
  ⟨fun _ => 0, fun _ _ => 1, fun p => nomatch p⟩

theorem finite_only :
    (∀ T : Tables tiny 1, @Models tiny fixedPoint (Fin 1) T.structureOf) ∧
    ¬ Nonempty (Accept (by decide : 0 < 1) fixedPoint (fun _ => none)) := by
  constructor
  · intro T row mem ρ
    simp only [fixedPoint, List.mem_singleton] at mem
    subst row
    exact ⟨_,List.mem_singleton_self _,Subsingleton.elim _ _⟩
  · rintro ⟨h⟩
    let j : Fin fixedPoint.length := ⟨0,by decide⟩
    obtain ⟨i,hi⟩ := h outside (fun _ _ impossible => nomatch impossible) j (fun _ => 0)
    have ei : i = ⟨0,by decide⟩ := Subsingleton.elim (α := Fin 1) _ _
    subst i
    exact Bool.noConfusion hi

/-- The order of the two literal positions survives in the dependent
sum even when both hold by exactly the same reflexive equality. -/
def repeated : Problem tiny := [[.pos (.inr (point,point)),.pos (.inr (point,point))]]

def chooseSide (I : Interpretation tiny) (i : Fin 2) :
    ModelInterpretation.Matrix (by decide : 0 < 1) repeated I := by
  intro j a
  have ej : j = ⟨0,by decide⟩ := Subsingleton.elim (α := Fin 1) _ _
  subst j
  refine ⟨i,?_⟩
  fin_cases i <;> simp [repeated,passes,ModelInterpretation.check,value]

theorem two_witnesses :
    ∃ a b : Typed (by decide : 0 < 1) repeated, a ≠ b ∧ meaning a = meaning b := by
  let T : Tables tiny 1 := ⟨fun _ => 0,fun _ _ => 0,fun p => nomatch p⟩
  let u := table.symm T
  let I := embed (by decide) u
  let e := instances I (by decide : 0 < 1) repeated
  let make (i : Fin 2) : Typed (by decide : 0 < 1) repeated :=
    ⟨I, bounded _ _, e.symm (chooseSide I i)⟩
  refine ⟨make 0,make 1,?_,rfl⟩
  let select (x : Typed (by decide : 0 < 1) repeated) : ℕ :=
    ((instances x.world _ repeated x.instanceProof) ⟨0,by decide⟩ (fun _ => 0)).val.val
  intro eq
  have impossible := congrArg select eq
  change ((e (e.symm (chooseSide I 0))) _ _).val.val =
         ((e (e.symm (chooseSide I 1))) _ _).val.val at impossible
  rw [e.apply_symm_apply, e.apply_symm_apply] at impossible
  exact Nat.zero_ne_one impossible

end Boundary

end Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.FiniteInterpretations
