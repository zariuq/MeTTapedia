module

public import Mettapedia.GSLT.Compilation.Correctness.VisitMenus

/-!
# All admitted frame choices at growing finite bounds

The output of a binding position is a function of its opening
names. Agreement of the two domains is checked before it is issued.
No equality test on functions or infinite contexts is needed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Typed

open Mettapedia.OSLF.MeTTaIL Syntax
open ContextualReduction (Judgment)
open FormationOptions (listed permit)
open OpenTypingSearch (Test)
open OpenTypingSearch.Test (exactTest)
open Holes (inner opened)

variable (A : Stage) (i : Judgment) (c : String) (k : CollType)
  (xs ys : List Pattern) (tail : Option String) (n : Nat)

def pairedIndices {P Q : TypeExpr → Prop} (p : FormationOptions P) (q : FormationOptions Q) :
    FormationOptions (fun j => ∃ a b, P a ∧ Q b ∧ j = inner i a b) := by
  refine ((p.pair q).filterMap fun ab => some (inner i ab.1 ab.2)).via ?_
  intro j
  constructor
  · rintro ⟨⟨a,b⟩,⟨x,y⟩,h⟩
    exact ⟨a,b,x,y,(Option.some.inj h).symm⟩
  · rintro ⟨a,b,x,y,rfl⟩
    exact ⟨(a,b),⟨x,y⟩,rfl⟩

def arguments : FormationOptions ((frames A).argument i c xs ys n) :=
  pairedIndices i (Holes.arguments A.definition i i.input c xs n)
    (Holes.arguments A.definition i i.output c ys n)

def elements : FormationOptions ((frames A).element i k xs ys tail n) :=
  pairedIndices i (Holes.elements A.definition i i.input k xs)
    (Holes.elements A.definition i i.output k ys)

def ports : FormationOptions ((frames A).port i c xs ys n) := by
  let left := Holes.ports A.definition i i.input c xs n
  let right := Holes.ports A.definition i i.output c ys n
  let choices := (left.pair right).filterMap fun ab =>
    if ab.1.1 = ab.2.1 then some (opened i ab.1.1 ab.1.2 ab.2.2) else none
  refine choices.via ?_
  intro p
  constructor
  · rintro ⟨⟨⟨d,a⟩,⟨e,b⟩⟩,⟨first,last⟩,h⟩
    dsimp only at h
    split at h
    · subst e
      exact ⟨d,a,b,first,last,(Option.some.inj h).symm⟩
    · contradiction
  · rintro ⟨d,a,b,first,last,rfl⟩
    exact ⟨((d,a),d,b),⟨first,last⟩,ite_eq_left rfl⟩

def groups (unit : Option String) :
    FormationOptions ((frames A).group i k xs ys tail unit) :=
  permit (Holes.groups A.definition i i.input k xs unit)
    (permit (Holes.groups A.definition i i.output k ys unit)
      ((listed [i]).via (fun _ => List.mem_singleton)))

variable {A} {B : Stage} (f : SymbolMap A B)

/-- A name-dependent continuation, including its whole binder
telescope, occurs again as one of the received choices. -/
theorem mapped_port (units : keepsUnits f) {level o} (hit : o ∈ (ports A i c xs ys n).run level) :
    ∃ start, ∀ m ≥ start, f.question ∘ o ∈
      (ports B (f.question i) (f.presentation.symbols.constructor c)
        (xs.map f.term) (ys.map f.term) n).run m :=
  (ports B _ _ _ _ _).complete ((action f units).port ((ports A _ _ _ _ _).sound level hit))

theorem mapped_group (units : keepsUnits f) {level unit j} (hit : j ∈ (groups A i k xs ys tail unit).run level) :
    ∃ start, ∀ m ≥ start, f.question j ∈
      (groups B (f.question i) k (xs.map f.term) (ys.map f.term) tail
        (unit.map f.presentation.symbols.constructor)).run m :=
  (groups B _ _ _ _ _ _).complete ((action f units).group ((groups A _ _ _ _ _ _).sound level hit))

#print axioms arguments
#print axioms elements
#print axioms mapped_port
#print axioms mapped_group

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Typed
