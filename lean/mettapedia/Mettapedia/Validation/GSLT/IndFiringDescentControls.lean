module

public import Mettapedia.GSLT.Compilation.Correctness.IndFiringDescent
public import Mettapedia.Validation.GSLT.IndFiringModalControls

/-!
# Descent across the dependent set equation

The blocked intermediate state and its image denote a single point
of the ind-object. The new firing is visible there. A local terminal
test therefore fails descent. The final declaration does compute the
full future language.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentGuardStageTransport.S7ThreeStage.Change

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.GSLT.LanguageDef (mapPattern_id)
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open ModuleGrammar (Files)
open ModalReceipts (point)
open SharedStage FiringDescent

variable {f₀ f₁ f₂ : Files Atom} (c : Change f₀ f₁ f₂)

noncomputable section

theorem final_lift : Lifts c.growth (2 : Fin 3) := by
  refine FiringDescent.terminal c.growth (i := (2 : Fin 3)) ?_
  change IsTerminal (2 : Fin 3)
  exact IsTerminal.ofUniqueHom
    (fun i : Fin 3 => homOfLE (show i ≤ (2 : Fin 3) by omega)) (fun _ _ => Subsingleton.elim _ _)

theorem intermediate_fails : ¬ Lifts c.growth (1 : Fin 3) := by
  intro lift
  obtain ⟨e,ends⟩ := (Movement.covers ..).mpr c.step
  let a : (1 : Fin 3) ⟶ (2 : Fin 3) := homOfLE (by decide)
  obtain ⟨r,start,_⟩ := lift c.start a e
    (congrArg Prod.fst ends)
  exact c.prior.terminal c.pair r.target ((Movement.covers ..).mp ⟨r,Prod.ext start rfl⟩)

/-- The positive point test holds at the realized term and fails on
its intermediate representative. -/
theorem later_answer :
    let V := point (system c.growth)
    let result := present c.growth (2 : Fin 3) c.finish
    let x := present c.growth (1 : Fin 3) c.start
    (logic V).psat (.dia () (.atom result)) x ∧
    ¬ (logic (restrict c.growth V (1 : Fin 3))).psat (.dia () (.atom result)) c.start := by
  intro V result x
  constructor
  · let a : (1 : Fin 3) ⟶ (2 : Fin 3) := homOfLE (by decide)
    apply (eventual c.growth V (.dia () (.atom result)) (i := (1 : Fin 3)) c.start).mpr
    exact ⟨(2 : Fin 3),a,c.finish,c.step,
      (system c.growth).equations.iseqv.refl _⟩
  · rintro ⟨y,h,_⟩
    exact c.prior.terminal c.pair y h

/-- No invariant predicate can read the immediate terminal test
consistently on all these representatives. -/
theorem no_terminal_readout :
    ¬ ∃ P : EquationPredicate (system c.growth), ∀ i x,
      P (present c.growth i x) ↔
        (logic (restrict c.growth (point (system c.growth)) i)).sat stopped x := by
  rintro ⟨P,read⟩
  have early : P (present c.growth (1 : Fin 3) c.start) :=
    (read _ _).mpr ⟨fun ⟨y,h,_⟩ => c.prior.terminal c.pair y h,
      fun ⟨y,h,_⟩ => c.prior.terminal c.pair y h⟩
  let f : (1 : Fin 3) ⟶ (2 : Fin 3) := homOfLE (by decide)
  erw [along c.growth f c.start] at early
  exact ((read _ _).mp early).2 ⟨c.finish,c.step,trivial⟩

end

/-- Two actual terms of the same dependent type, with a separation
certificate in the intermediate declaration. -/
structure Pair where
  zero : c.stages.S1.State
  other : c.stages.S1.State
  first : zero.term = pZero
  second : other.term = pZeroAlias
  same : zero.ty = other.ty
  apart : HeadSeparation.check (· == "Zero") c.stages.S1.reading.entry.literals
    c.stages.S1.program.signature

def readPair : Decode (Pair c) := do
  let A := c.stages.S1
  let ty : DependentJudgments.Term 0 := .app (.const (.mkSimple "El")) (.const (.mkSimple "Nat"))
  let some shape := DependentJudgments.Objects.shape A.reading.language.entry ty
    | throw "no shape for El Nat"
  let ⟨x,hx,tx⟩ ← mkState A ty pZero shape c.stages.fuel1
  let ⟨y,hy,ty'⟩ ← mkState A ty pZeroAlias shape c.stages.fuel1
  let ⟨ok⟩ ← checkProp (HeadSeparation.check (· == "Zero") A.reading.entry.literals
    A.program.signature = true) "cannot separate the two zero constructors"
  return ⟨x,y,hx,hy,tx.trans ty'.symm,ok⟩

namespace Pair

variable {c} (p : Pair c)

theorem separate : ¬ c.stages.S1.Equiv p.other p.zero := by
  rintro ⟨_,_,_,_,eq⟩
  have clash := HeadSeparation.invariant _ p.apart eq
  rw [p.first,p.second] at clash
  contradiction

theorem merged : c.stages.S2.Equiv (c.next.mapState p.other) (c.next.mapState p.zero) := by
  have sort : p.other.sort = p.zero.sort := by
    have same := p.zero.shape
    rw [p.same] at same
    exact Option.some.inj (p.other.shape.symm.trans same)
  have ty : (c.next.mapState p.other).ty = (c.next.mapState p.zero).ty :=
    congrArg (fun t : DependentJudgments.Term 0 => t.mapConst c.next.templates.names) p.same.symm
  have auth := (c.stages.S2.reading.batch c.stages.S2.caller _).mp
    ⟨c.supply.answers,rfl,c.supply.approved⟩
  refine ⟨congrArg (Mettapedia.GSLT.LanguageDef.mapTypeExpr c.next.symbols) sort,
    ty ▸ .refl _,_,auth,?_⟩
  simp only [Hom.mapState,c.unchanged,mapPattern_id,p.first,p.second]
  have assigned := c.occurrence.members.assigned
  cases assigned with
  | cons _ rest => cases rest with
    | cons h _ => exact h

theorem collapsed :
    ¬ Function.Injective (includeAt c.growth (1 : Fin 3)).equationMap.onClasses ∧
    ∀ P, Coherent c.growth P →
      (P (1 : Fin 3) p.other ↔ P (1 : Fin 3) p.zero) := by
  let f : (1 : Fin 3) ⟶ (2 : Fin 3) := homOfLE (by decide)
  have packet := (Movement.conversion_iff ..).mpr p.merged
  have eq := (comparison_iff c.growth (i := (1 : Fin 3)) p.other p.zero).mpr
    ⟨(2 : Fin 3),f,packet⟩
  refine ⟨?_,(indistinguishable_iff c.growth (i := (1 : Fin 3)) (j := (1 : Fin 3))
    p.other p.zero).mpr ⟨(2 : Fin 3),f,f,packet⟩⟩
  intro inj
  exact p.separate (Quotient.exact (inj (a₁ := Quotient.mk c.stages.S1.toGSLT.equations p.other)
    (a₂ := Quotient.mk c.stages.S1.toGSLT.equations p.zero) (Quotient.sound eq)))

end Pair

#print axioms final_lift
#print axioms intermediate_fails
#print axioms later_answer
#print axioms no_terminal_readout
#print axioms readPair
#print axioms Pair.collapsed

end Mettapedia.GSLT.Compilation.Correctness.DependentGuardStageTransport.S7ThreeStage.Change
