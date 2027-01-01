module

public import Mettapedia.GSLT.Compilation.Correctness.OperatorCongruence
public import Mettapedia.GSLT.Compilation.Correctness.AuthoredMapReader
public import Mettapedia.GSLT.Control.TemplateOccurrences

/-!
# Operation expressions as maps of authored systems

An entry changes a constructor into a target expression at the written
arity. The rule table chooses target declarations. The equation table
can identify terms or give different paths of declarations at the two
orientations. The checks concern the generic arguments of each rule.

The action on an observed execution changes its address and its proof
using the actual matcher. It retains the fresh openings and conversion
levels. A test of raw semantics does not confer a sort judgment.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.HeadRule

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Control.OperatorTemplates (Action Linear Frames term address retain)
open IndexedOperational (OperationalTranslation)
open Structural (Event)
open Structural.Table (unrestricted)

structure Specification where
  images : Action
  positions : List Nat
  equations : Routes := []

variable {A B : Stage} {f : Specification}

structure Checked (A B : Stage) (f : Specification) : Prop where
  positions : Frames f.images A.places B.places
  rules : reads f.images f.positions A.definition B.definition
  equations : laws f.images f.equations A.definition B.definition
  algebras : Carriers f.images A.definition B.definition

namespace Specification

variable (f)

abbrev image := term f.images

def proof (target : Syntax.LanguageDef.Source) (x : Pattern) : Witness → Option Witness
  | .rule i _ _ => f.positions[i]?.bind fun j => replay target j (f.image x)
  | _ => none

def event (k : Syntax.LanguageDef.Source) (e : Event) : Option Event := do
  let d ← f.proof k e.focus.first e.focus.proof
  return ⟨f.image e.start,f.image e.before,address f.images e.before e.place,
    retain f.images e.focus d,f.image e.after,f.image e.finish,e.enter,e.leave⟩

def groups (l k : Syntax.LanguageDef.Source) : Bool :=
  [CollType.vec,.hashBag,.hashSet].all fun ct =>
    match (ContextualReduction.compatible l).group () ct [] none with
    | none => true
    | some (u,()) =>
      decide ((ContextualReduction.compatible k).group () ct [] none = some (u,())) &&
      Control.OperatorTemplates.compatible f.images ct u

theorem cuts (l k : Syntax.LanguageDef.Source) (good : f.groups l k) :
    ∀ {ct xs r u}, (ContextualReduction.compatible l).group () ct xs r = some (u,()) →
      (ContextualReduction.compatible k).group () ct (xs.map f.image) r = some (u,()) ∧
        Control.OperatorTemplates.compatible f.images ct u := by
  intro ct xs tail u frame
  have ok := List.all_eq_true.mp good ct (by cases ct <;> simp)
  have read : (ContextualReduction.compatible l).group () ct [] none = some (u,()) := frame
  rw [read] at ok
  exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1,(Bool.and_eq_true_iff.mp ok).2⟩

theorem permissions (l k : Syntax.LanguageDef.Source) (linear : Linear f.images) (good : f.groups l k) :
    Frames f.images (ContextualReduction.compatible l) (ContextualReduction.compatible k) :=
  ⟨linear,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ => rfl,f.cuts l k good⟩

/-- The direct reader handles languages without collection equations.
For a language with derived laws, a formation proof can supply the
`algebras` field directly. -/
def verify (l k : Syntax.LanguageDef.Source) :=
  f.images.all Control.OperatorTemplates.linear && f.groups l k &&
  reads f.images f.positions l k && laws f.images f.equations l k && NoAlgebras l

def inspect (A B : Stage) : Option {p : Specification // Checked (unrestricted A) (unrestricted B) p} :=
  if ok : f.verify A.definition B.definition then
    some ⟨f,by
      simp only [verify,Bool.and_eq_true] at ok
      exact ⟨f.permissions _ _ ok.1.1.1.1 ok.1.1.1.2,ok.1.1.2,ok.1.2,noCarriers ok.2⟩⟩
  else none

end Specification

namespace Checked

variable (h : Checked A B f)

include h

theorem root {x y : Pattern} (yes : A.root x y) : B.root (f.image x) (f.image y) :=
  contracts h.rules yes

theorem equivalent {x y : Pattern} (yes : A.source.Equiv x y) :
    B.source.Equiv (f.image x) (f.image y) :=
  conversion (linear_congruent h.positions.linear) h.equations h.algebras yes

theorem event {e : Event} (hit : Event.source A e) :
    ∃ q, f.event B.definition e = some q ∧ Event.source B q := by
  obtain ⟨before,one,after⟩ := hit
  obtain ⟨i,bs,j,out,actual,atSite,output,valid⟩ :=
    occurrence (next := B.provider)
      (last := ScopedContexts.policy B.provider B.definition B.reading) h.rules one.actual
  have yes : f.proof B.definition e.focus.first e.focus.proof = some out := by
    simp [actual,Specification.proof,atSite,Specification.image,output]
  let q := Event.mk (f.image e.start) (f.image e.before) (address f.images e.before e.place)
    (retain f.images e.focus out) (f.image e.after) (f.image e.finish) e.enter e.leave
  exact ⟨q,by simp [Specification.event,yes,q],layer (linear_congruent h.positions.linear) h.equations h.algebras _ before,
    h.positions.selected (P := Event.declared A) (Q := Event.declared B)
      (fun _ _ p => h.root p) one valid,layer (linear_congruent h.positions.linear) h.equations h.algebras _ after⟩

theorem program {e : Event} (hit : Event.program A e) :
    ∃ q, f.event B.definition e = some q ∧ Event.program B q := by
  obtain ⟨q,seen,proof⟩ := h.event ((Event.check_iff _ _).mp hit)
  exact ⟨q,seen,(Event.check_iff _ _).mpr proof⟩

def source : OperationalTranslation A.source B.source where
  mapTerm := f.image
  mapEquiv := h.equivalent
  mapStep := by
    intro x y step
    obtain ⟨a,b,pre,⟨p,hit⟩,post⟩ := (A.source_step _ _).mp step
    exact (B.source_step _ _).mpr ⟨_,_,h.equivalent pre,
      ⟨_,h.positions.addressed (fun _ _ => h.root) hit⟩,h.equivalent post⟩

def issued : OperationalTranslation A.execution B.execution where
  mapTerm := f.image
  mapEquiv := fun eq => (B.converts _ _).mpr (h.equivalent ((A.converts _ _).mp eq))
  mapStep := fun step => (B.fires_iff _ _).mpr (h.source.mapStep ((A.fires_iff _ _).mp step))

#print axioms program
#print axioms issued

end Checked
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.HeadRule
