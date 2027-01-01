module

public import Mettapedia.GSLT.Compilation.Correctness.MovementReading

/-!
# Original statement positions in a mixed presentation

A tagged position carries its source instance, block, defining theory
and the actual statement before the action of exports and replacements.
The list of these positions is read in the order chosen by the module
expression. Equal spellings at distinct sites remain distinct.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Movements

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.ModuleSource.Movements (Movement Section action)
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source)
open ParametricDecode (Rule Context)
open Proofs (linked)

theorem label {H : Sorts} (r : Movement) {s : Scheme H Rule}
    (h : prepare H r = .ok s) : s.body.label = r.label := by
  unfold prepare at h
  split at h
  · obtain ⟨_,read,sealed⟩ := linked h
    obtain rfl := Except.ok.inj sealed
    unfold ParametricDeclarations.rule at read
    obtain ⟨_,_,later⟩ := linked read
    obtain ⟨_,_,later⟩ := linked later
    obtain ⟨_,_,done⟩ := linked later
    cases done
    rfl
  · contradiction

structure Position where
  address : Owned.Key
  owner : String
  declaration : Statement

def original (item : Owned.Item Section) : List Position :=
  (contents item.body.written).map (fun r => ⟨item.origin,item.body.owner,r⟩)

def Assembly.origins (s : Assembly) : List Position := s.family.items.flatMap original

theorem carried (p : Owned.Item Section) :
    (contents p.body.current).map Statement.name = (original p).map (·.declaration.name) := by
  obtain ⟨f,acting⟩ := p.body.carried
  change action f p.body.original = _ at acting
  unfold original
  rw [← acting]
  unfold Owned.Record.original
  cases p.body.written with
  | judgments b =>
    change (contents (action f (.judgments (Lexical.statements p.body.visible b)))).map _ = _
    simpa [contents,action,Statement.name,Lexical.statements,Lexical.inference,Function.comp_def]
      using (Change.order f (Lexical.statements p.body.visible b)).1
  | movement r => rfl

end Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Movements

#print axioms Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Movements.carried
