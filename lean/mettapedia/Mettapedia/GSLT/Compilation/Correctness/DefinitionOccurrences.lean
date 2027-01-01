module

public import Mettapedia.GSLT.Compilation.Correctness.NaturalDefinitions
public import Mettapedia.GSLT.Compilation.Correctness.OperatorEquations

/-!
# Conversion levels for definition images

One application of the equation generator suffices for a whole
bottom-up expansion by unconditional definitions. The number of
operations being expanded has no effect on that level. In particular
one can transport both outer annotations of a selected occurrence by
a fixed calculation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Expansion.Family

open _root_.CategoryTheory
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open EquationClosure (Theory level generate)
open Structural (Event)

variable {l : LanguageDef.Source} (F : Family l) (env : Engine.RelationEnv)

theorem justified (U : Theory) : Justified env l (Definition.choose F.entries) U := by
  intro p d op args u y which result
  obtain ⟨entry,atKey,rfl⟩ := Option.map_eq_some_iff.mp which
  have inside := List.mem_of_find?_eq_some atKey
  have verified := (Definition.verify_iff l entry).mp (List.all_eq_true.mp F.checked _ inside)
  obtain ⟨e,decl,distinct,left,unset,plain,scope,_⟩ := verified
  obtain ⟨law,read,valid⟩ := selected env l result
  obtain rfl := Option.some.inj (decl.symm.trans read)
  let shape : HeadRule.Shape (ScopedEquationExecution.orientedRule e .forward) :=
    ⟨entry.operator,entry.parameters,left,distinct,unset,plain,scope,F.tails entry inside e decl⟩
  have output := (HeadRule.instance_iff shape d).mp valid
  exact .rel _ _ (.apply .hole (.inr ⟨e,List.mem_of_getElem? decl,.forward,d,
    (HeadRule.instance_iff shape d).mpr output⟩))

theorem move (n : Nat) (x : Pattern) :
    (level .schematic env l (n+1)).r x (F.render env x) :=
  lift_term env l _ _ (F.justified env (level .schematic env l n)) [] 0 _ (F.anywhere env [] 0 x)

variable {A B : Stage} (f : A ⟶ B) (family : Family B.definition)

def event (e : Event) : Event := (family.interpret f).occurrence e (e.enter+1) (e.leave+1)

theorem carries {e : Event} (yes : Event.source A e) : Event.source B (family.event f e) := by
  let layer := level .schematic B.provider B.definition
  obtain ⟨first,main,last⟩ := Event.carrySource f e yes
  have promote (n : Nat) := EquationClosure.later .schematic B.provider B.definition
    (Nat.le_succ n)
  have change (x : Pattern) (n) :
      (layer (n+1)).r (f.term x) ((family.interpret f).render x) := by
    rw [family.image]
    exact family.move B.provider n (f.term x)
  exact ⟨(layer (e.enter+1)).iseqv.trans
    ((layer (e.enter+1)).iseqv.symm (change _ _)) (promote e.enter _ _ first),
    main,(layer (e.leave+1)).iseqv.trans (promote e.leave _ _ last) (change _ _)⟩

#print axioms move
#print axioms carries

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Expansion.Family
