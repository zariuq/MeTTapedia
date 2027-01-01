module

public import Mettapedia.GSLT.Compilation.Correctness.ReplacementEquations

/-!
# Interpreting a rule system and its least generated congruence

The stage of a conversion does not increase. A structural law uses
the transported carrier. A conditional equation carries the actual
derivation of each premise at the preceding stage. This also transfers
a step whose child calls choose representatives independently.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.Program

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match Engine
open LanguageDef.ModuleSource
open Control.OperatorTemplates (term)

variable {old new : GrammarRule} {r : Image old new} {l k : Syntax.LanguageDef.Source}
  (g : Program r l k) {env other : RelationEnv} (provider : Supplies r.action env other)
  {T U : Setoid Pattern} (le : Preserves r.action T U)

open EquationClosure (Theory Instance Edge level)
open ScopedEquationExecution (Orientation orientedRule)
open LanguageDef.ModuleSource.ReplacementTransport (Signature)

structure Laws (r : Image old new) (l k : Syntax.LanguageDef.Source) : Prop where
  signature : Signature l k old new
  algebra : Image.SameAlgebra old new
  declarations : l.equations.all eligible
  issued : ∀ e ∈ l.equations, ∃ ys, DeclarationOrder.check e.typeContext ys ∧
    DeclarationOrder.atLaw (equation r e) ys ∈ k.equations

variable (laws : Laws r l k)

include g laws provider

theorem stratum (n : Nat) :
    Preserves r.action (level .schematic env l n) (level .schematic other k n) := by
  induction n with
  | zero => exact fun {_ _} h => congrArg (term r.action) h
  | succ n ih =>
    intro x y h
    change Relation.EqvGen (Edge .schematic env l (level .schematic env l n)) x y at h
    induction h with
    | rel _ _ edge =>
      cases edge with
      | apply c seed =>
        apply AuthoredStages.HeadRule.contextual
          (AuthoredStages.HeadRule.linear_congruent (r.linear_action g.named)) c
        rcases seed with structural | ⟨eq,member,dir,d,valid⟩
        · exact .rel _ _ (.apply .hole (.inl
            (r.structural g.named laws.signature laws.algebra structural)))
        · obtain ⟨ys,_,present⟩ := laws.issued _ member
          have ok := List.all_eq_true.mp laws.declarations _ member
          exact .rel _ _ (.apply .hole (.inr ⟨_,present,dir,d,
            order (plainEquation r ok) ys (g.enabled provider ih ok valid)⟩))
    | refl => exact .refl _
    | symm _ _ _ a => exact .symm _ _ a
    | trans _ _ _ _ _ a b => exact .trans _ _ _ a b

theorem conversion :
    Preserves r.action (equivalentSetoid env l) (equivalentSetoid other k) := by
  rintro x y ⟨n,h⟩
  exact ⟨n,g.stratum provider laws n h⟩

theorem declared {s t : Pattern} {d : Witness} (ok : StepValid env l s d t (declaredBoundaryPolicy env l)) :
    ∃ e, Carries r.action g.index d e ∧
      StepValid other k (term r.action s) e (term r.action t) (declaredBoundaryPolicy other k) :=
  g.step provider (g.conversion provider laws) d ok

theorem modulo {x y : Pattern} (yes : StepModulo env l x y) :
    StepModulo other k (term r.action x) (term r.action y) := by
  obtain ⟨s,t,before,⟨d,ok⟩,after⟩ := yes
  obtain ⟨e,_,moved⟩ := g.declared provider laws ok
  exact ⟨_,_,g.conversion provider laws before,⟨e,moved⟩,g.conversion provider laws after⟩

#print axioms stratum
#print axioms conversion
#print axioms declared
#print axioms modulo

end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations.Program
