module

public import Mettapedia.GSLT.Compilation.Correctness.ReplacementWitnesses
public import Mettapedia.GSLT.Compilation.Correctness.ReplacementAdmission
public import Mettapedia.GSLT.Compilation.Correctness.OperatorActions

/-!
# Executable interpretation of a selected occurrence

The address follows the actual argument permutation. Reconstruct the
proof in the receiving order. The result is a checked occurrence with
its original fresh openings and conversion levels. This applies to
raw observations with compatible cuts, and to typed observations
even when the unit of a collection changes its name.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match
open LanguageDef.ModuleSource
open Control.OperatorTemplates (term)


open AuthoredStages (Stage)
open AuthoredStages.Structural (Event)
open AuthoredStages.Structural.Table (unrestricted)
open Control (enabled Selected)
open Control.OperatorTemplates (term Slices)

variable {old new : GrammarRule} {r : Image old new} {l k : Syntax.LanguageDef.Source}
  {A B : Stage} {env other : Engine.RelationEnv}

namespace Program

variable (g : Program r l k) (supply : Supplies r.action env other)

include supply in
theorem replay {x d y} (source : checkStep env l x d = some y) :
    ∃ e, Readback.step r.action g.index k d = some e ∧
      checkStep other k (term r.action x) e = some (term r.action y) := by
  obtain ⟨e,how,target⟩ := g.raw supply ((checkStep_eq_some_iff _ _ d).mp source)
  exact ⟨e,Readback.direct how target,(checkStep_eq_some_iff _ _ e).mpr target⟩

end Program

namespace Link

variable (f : Link r A B)

def send (e : Event) : Option Event :=
  (Readback.step r.action f.rules.index B.definition e.focus.proof).map (carry r e)

theorem aligned {x d e y} (pair : Carries r.action f.rules.index d e) (ok : Actual B x e y) :
    Readback.step r.action f.rules.index B.definition d = some e := by
  have yes := (ScopedContexts.fires_iff B.provider B.definition B.reading B.select x e y).mp ok
  cases h : B.reading <;> rw [h] at yes
  · exact Readback.direct pair yes
  · exact Readback.aligned e pair yes

theorem computed (hit : Slices r.action A.places B.places (enabled (Actual A)))
    {e : Event} (ok : Event.program A e) :
    ∃ output, f.send e = some output ∧ Event.program B output ∧
      Carries r.action f.rules.index e.focus.proof output.focus.proof ∧
      output.start = term r.action e.start ∧ output.finish = term r.action e.finish := by
  obtain ⟨d,how,target⟩ := f.compiled hit ok
  have read : Readback.step r.action f.rules.index B.definition e.focus.proof = some d :=
    f.aligned how target.2.1.actual
  exact ⟨carry r e d,by rw [send,read]; rfl,target,how,rfl,rfl⟩

theorem atSource (hit : Slices r.action A.places B.places (enabled (Actual A)))
    {e : Event} (ok : Event.source A e) :
    ∃ output, f.send e = some output ∧ Event.source B output ∧
      output.start = term r.action e.start ∧ output.finish = term r.action e.finish := by
  obtain ⟨p,h,valid,_,ends⟩ := f.computed hit ((Event.check_iff ..).mpr ok)
  exact ⟨p,h,(Event.check_iff ..).mp valid,ends⟩

end Link

namespace ReplacementMap

variable (m : ReplacementMap A B)

abbrev link := m.checked.link A B

def replay (d : Witness) : Option Witness :=
  Readback.step m.image.action m.checked.rules.index B.definition d

theorem replayed {x d y} (ok : checkStep .empty A.definition x d = some y) :
    ∃ out, m.replay d = some out ∧
      checkStep .empty B.definition (term m.image.action x) out = some (term m.image.action y) :=
  m.checked.rules.replay (.empty _ _) ok

theorem typed {e : Event}
    (ok : Link.event (unrestricted A) (Link.TypedAt (unrestricted A)) e) :
    ∃ out, m.link.send e = some out ∧
      Link.event (unrestricted B) (Link.TypedAt (unrestricted B)) out ∧
      Carries m.image.action m.checked.rules.index e.focus.proof out.focus.proof := by
  obtain ⟨d,how,target⟩ := m.checked.typed A B ok
  have read : Readback.step m.image.action m.link.rules.index (unrestricted B).definition e.focus.proof = some d :=
    m.link.aligned how target.2.1.actual.1
  exact ⟨Link.carry m.image e d,by unfold Link.send;rw [read];rfl,target,how⟩

def rawFrames :=
  AuthoredStages.HeadRule.Specification.groups ⟨m.image.action,m.image.destinations A.definition B.definition,[]⟩
    A.definition B.definition

theorem raw (ok : m.rawFrames) :
    Slices m.image.action (unrestricted A).places (unrestricted B).places
      (enabled (Link.Actual (unrestricted A))) :=
  (AuthoredStages.HeadRule.Specification.permissions
    ⟨m.image.action,m.image.destinations A.definition B.definition,[]⟩ A.definition B.definition
      (m.image.linear_action m.checked.rules.named) ok).slices _

#print axioms replayed
#print axioms typed
#print axioms raw

end ReplacementMap

end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations
