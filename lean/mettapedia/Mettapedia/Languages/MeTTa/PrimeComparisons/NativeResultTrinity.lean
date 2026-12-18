module

public import Mettapedia.Computability.FragmentwiseComputationalTrinityExactness
public import Mettapedia.Languages.MeTTa.PrimeComparisons.NativeActionExecution
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ScopedAnswerGraphs

/-!
# An open comparison for the common native declarations

The logic map collects typed results of the scoped handler. The direct
map observes arbitrary late frontiers of a translated program, without
calling the source evaluator. The mathematical carrier is a set of
indexed occurrences of annotated terms. It remembers order and count
but not all event traces.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.NativeResultTrinity

open _root_.CategoryTheory Opposite
open Mettapedia.Machines.BranchLocalNeed
open Mettapedia.GSLT.Dynamics.ContextualEffectHandlers
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId
open Mettapedia.Languages.MeTTa.PrimeCandidates
open SharedJudgmentFragment
open Presentation FormationSensitiveContextual ScopedComputation ScopedActionTrace
open Mettapedia.Computability.ComputationalTrinity
open Mettapedia.Computability.FragmentwiseComputationalTrinity
open Mettapedia.Computability.FragmentwiseComputationalTrinityExactness
open Mettapedia.CategoryTheory.OccurrenceGraphs
open NativeActionExecution

abbrev C := Context common.rules
abbrev Inputs (Γ : C) := Admitted NativeExamples.signature Γ
abbrev Programs := Admitted.programs common.rules NativeExamples.signature
abbrev Logic := Answers.batches common.rules
abbrev Space := Answers.sets common.rules
abbrev handler : Admitted.Handlers Tower.Head Op Bool ℕ := fun n => (common.execution n).handler

theorem safe : Answers.Safe common.rules NativeExamples.signature handler := by
  intro Γ p s b row mem
  have judge := ImplementationStudy.qualified_interpretation (common.execution Γ.arity)
    (common_execution _) (show Judgment common.rules NativeExamples.signature Γ.raw p.code p.type from
      ⟨Γ.formed,p.typed⟩) Γ.formed (identityTyped Γ.raw) (state := s) (branch := b) (output := row) mem
  simpa only [subst_ids] using judge.typing

theorem stable : Answers.Stable common.rules handler := by
  intro Γ Δ f o x s b
  cases o <;> rfl

def logic : Programs ⟶ Logic := Answers.check handler false [] safe stable

def observed {Γ : C} (p : Inputs Γ) (fuel : ℕ) :=
  let out := run (implementation (F := Empty) (U := Empty) answer)
    ⟨Γ.arity,0,0,compile some p.code,ids,Fin.elim0,Fin.elim0⟩ fuel
  out.map fun state => (decode enact false [] state).map fun row => (p.type,row.answer)

def byExecution {Γ : C} (p : Inputs Γ) : Set (ℕ × Answers.PairAt Γ) :=
  {e | ∃ cut, ∀ fuel ≥ cut, (observed p fuel)[e.1]? = some (some e.2)}

theorem settle {Γ : C} (p : Inputs Γ) :
    ∃ cut, ∀ fuel ≥ cut, observed p fuel =
      ((Answers.collect handler false [] safe p).entries.map some) := by
  obtain ⟨cut, h⟩ := handler_exact p.code ids
  refine ⟨cut, fun fuel enough => ?_⟩
  have eq := congrArg (List.map (Option.map (fun row => (p.type,row.answer))))
    ((h fuel enough).2 false [])
  simp only [List.map_map, Function.comp_def, Option.map_some] at eq
  unfold observed
  rw [eq]
  simp only [Answers.entries, Answers.collect, List.map_map]
  rfl

theorem agrees {Γ : C} (p : Inputs Γ) :
    byExecution p = graph (Answers.collect handler false [] safe p).entries := by
  obtain ⟨cut, h⟩ := settle p
  ext ⟨i,x⟩
  let ys := (Answers.collect handler false [] safe p).entries
  change (∃ start, ∀ n ≥ start, (observed p n)[i]? = some (some x)) ↔ ys[i]? = some x
  constructor
  · rintro ⟨k, ok⟩
    have result := ok (max k cut) (le_max_left ..)
    rw [h _ (le_max_right ..), List.getElem?_map] at result
    obtain ⟨_,mem,eq⟩ := Option.map_eq_some_iff.mp result
    cases Option.some.inj eq
    exact mem
  · intro mem
    refine ⟨cut, fun n hn => ?_⟩
    rw [h n hn, List.getElem?_map]
    exact Option.map_eq_some_iff.mpr ⟨x,mem,rfl⟩

def machine : Programs ⟶ Space where
  app Γ := TypeCat.ofHom byExecution
  naturality {X Y} f := by
    apply ConcreteCategory.hom_ext
    intro x
    change byExecution (Admitted.reindex f.unop x) = Space.map f (byExecution x)
    exact (agrees (Admitted.reindex f.unop x)).trans
      ((NatTrans.naturality_apply (logic ≫ Answers.toSets common.rules) f x).trans
        (congrArg (fun z : Space.obj X => Space.map f z) (agrees x).symm))

def comparison : Comparison C where
  program := Programs
  logic := Logic
  space := Space
  programToLogic := logic
  logicToSpace := Answers.toSets common.rules
  programToSpace := machine
  coherence := by
    apply NatTrans.ext
    funext X
    apply ConcreteCategory.hom_ext
    intro p
    exact (agrees p).symm

def normal : Constraint Programs where
  holds _ p := ∃ x xs, p.code = Answers.listCode x xs
  map_closed := by
    rintro X Y f p ⟨x,xs,h⟩
    refine ⟨subst f.unop.substitution x,xs.map (subst f.unop.substitution),?_⟩
    change p.code.substitute f.unop.substitution = _
    rw [h, Answers.listCode_substitute]

def legal : Constraint Space where
  holds Γ := Answers.Legal Γ.unop
  map_closed := by
    intro X Y f g h
    exact Answers.Legal.map h f.unop

theorem normal_reify {Γ : C} (a : Answers Γ) :
    normal.holds (op Γ) (Answers.reify NativeExamples.signature a) := by
  obtain ⟨_,_ | ⟨x,xs⟩,live,_⟩ := a
  · contradiction
  · exact ⟨x,xs,rfl⟩

theorem reify_normal {Γ : C} {p : Inputs Γ} (h : normal.holds (op Γ) p) :
    Answers.reify NativeExamples.signature (Answers.collect handler false [] safe p) = p := by
  obtain ⟨x,xs,code⟩ := h
  let a := Answers.collect handler false [] safe p
  have eq : a.rows = x :: xs := by
    change (runWorldsAt (Code.interpret _ ids p.code) false []).map WorldResult.answer = _
    rw [code]
    exact Answers.listCode_run ..
  have auxiliary (y : Answers Γ) (same : y.rows = x :: xs) :
      (Answers.reify NativeExamples.signature y).code = Answers.listCode x xs := by
    obtain ⟨A,_ | ⟨z,zs⟩,_,_⟩ := y
    · contradiction
    obtain ⟨rfl,rfl⟩ := List.cons.inj same
    rfl
  have ty (y : Answers Γ) : (Answers.reify NativeExamples.signature y).type = y.type := by
    obtain ⟨_,_ | ⟨_,_⟩,_,_⟩ := y
    · contradiction
    rfl
  exact Admitted.ext ((auxiliary a eq).trans code.symm) (ty a)

theorem programLogicExact : ExactBridge logic normal (Constraint.total Logic) where
  sound := fun _ _ _ => Constraint.total_holds ..
  complete := fun _ a _ => ⟨_,normal_reify a, Answers.collect_reify handler false [] safe a⟩
  faithful := by
    intro Γ p q hp hq same
    exact (reify_normal hp).symm.trans
      ((congrArg (Answers.reify NativeExamples.signature) same).trans (reify_normal hq))

theorem logicSpaceExact : ExactBridge (Answers.toSets common.rules) (Constraint.total Logic) legal where
  sound := by
    rintro Γ g ⟨a,_,rfl⟩
    exact Answers.legal a
  complete := by
    intro Γ g h
    obtain ⟨a,eq,_⟩ := (Answers.legal_iff _).mp h
    exact ⟨a,Constraint.total_holds ..,eq⟩
  faithful := fun _ _ _ _ _ h => Answers.faithful _ _ h

def precise : ExactFragmentwiseComparison comparison where
  programFragment := normal
  logicFragment := Constraint.total Logic
  spaceFragment := legal
  programLogic := programLogicExact
  logicSpace := logicSpaceExact

theorem representable_iff {Γ : C} (g : Set (ℕ × Answers.PairAt Γ)) :
    Answers.Legal Γ g ↔ ∃ p : Inputs Γ, byExecution p = g := by
  constructor
  · intro legal
    obtain ⟨a,eq,_⟩ := (Answers.legal_iff _).mp legal
    exact ⟨Answers.reify NativeExamples.signature a, by
      rw [agrees,Answers.collect_reify,eq]⟩
  · rintro ⟨p,rfl⟩
    rw [agrees]
    exact Answers.legal _

theorem canonical_iff {Γ : C} (g : Set (ℕ × Answers.PairAt Γ)) :
    Answers.Legal Γ g ↔
      ∃! p : Inputs Γ, normal.holds (op Γ) p ∧ byExecution p = g := by
  constructor
  · intro h
    obtain ⟨a,eq,_⟩ := (Answers.legal_iff _).mp h
    refine ⟨_,⟨normal_reify a,?_⟩,?_⟩
    · rw [agrees,Answers.collect_reify,eq]
    · rintro p ⟨hp,run⟩
      rw [agrees] at run
      exact (reify_normal hp).symm.trans (congrArg (Answers.reify NativeExamples.signature)
        (Answers.faithful _ _ (run.trans eq.symm)))
  · rintro ⟨p,⟨_,eq⟩,_⟩
    exact (representable_iff g).mpr ⟨p,eq⟩

section Controls

open DeclarationBased
open NativeExamples (context ground older)

abbrev openContext : C :=
  ⟨2,context,OpaqueRelatorScopedComputation.context_formed common.declarations⟩

def paint (o : Op) (mark : o = .markTrue ∨ o = .markFalse) : Inputs openContext where
  code := .call o older
  type := ground
  typed := by
    rcases mark with rfl | rfl <;>
      exact .call (OpaqueRelatorScopedComputation.operation_formation common.declarations _) (.var 1)

def left := paint .markTrue (.inl rfl)
def right := paint .markFalse (.inr rfl)

theorem lost :
    byExecution left = byExecution right ∧
    Admitted.evaluate common.rules NativeExamples.signature handler openContext left false [] ≠
      Admitted.evaluate common.rules NativeExamples.signature handler openContext right false [] := by
  constructor
  · rw [agrees,agrees]; rfl
  · intro eq
    exact (by decide : true ≠ false) (congrArg WorldResult.state (List.cons.inj eq).1)

theorem loses : comparison.LosesProgramInformation := by
  refine ⟨op openContext,left,right,?_,lost.1⟩
  intro eq
  exact lost.2 (congrArg (fun p =>
      Admitted.evaluate common.rules NativeExamples.signature handler openContext p false []) eq)

end Controls

end Mettapedia.Languages.MeTTa.PrimeComparisons.NativeResultTrinity
