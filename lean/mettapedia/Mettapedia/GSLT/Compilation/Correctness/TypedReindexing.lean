module

public import Mettapedia.GSLT.Compilation.Correctness.TypedOccurrences

/-!
# Relabeling the occurrences of a typed derivation

A map of occurrence families preserves the rule index and the entire
formation. It acts on a derivation by relabeling its rule applications.
The returned terms, witnesses, intermediate substitutions and individual
proofs for a quantified premise keep their original indices.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.TypedOccurrences

open Mettapedia.OSLF.MeTTaIL
open Syntax Match Engine ReferenceStep
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType FreeTypeContext)

variable {l : LanguageDef.Source} {env : RelationEnv} {free : FreeTypeContext}
  {A B C : Sites l}

structure SiteMap (A B : Sites l) where
  send : A.Site → B.Site
  position : ∀ i, B.index (send i) = A.index i
  formation : ∀ i, B.formation (send i) = A.formation i
  body : ∀ i, B.rule (send i) = A.rule i

namespace SiteMap

def identity (A : Sites l) : SiteMap A A := ⟨id,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

def thenMap (f : SiteMap A B) (g : SiteMap B C) : SiteMap A C where
  send := g.send ∘ f.send
  position i := (g.position _).trans (f.position i)
  formation i := (g.formation _).trans (f.formation i)
  body i := (g.body _).trans (f.body i)

/-- Reassemble one rule, retaining the inputs and the child sequence. -/
def rule (j : B.Site) {i : Fin l.rewrites.length} {f : Formation} {r : RewriteRule}
    {Γ : List TypeExpr} {s t : Pattern} {initial final : Bindings} {proofs : List Witness}
    (position : B.index j = i) (formation : B.formation j = f) (body : B.rule j = r)
    (source : HasType l free Γ s f.input)
    (matched : initial ∈ Inputs.schematic.matchLeft r s)
    (initially : Assigned l free Γ f.locals initial)
    (children : Ports env l B free Γ (Inputs.schematic.start r) f.locals
      initial r.premises f.premises proofs final)
    (made : ruleReduct? r final .schematic = some t)
    (target : HasType l free Γ t f.output) :
    Trace env l B free Γ f.input f.output s (.rule i.val initial proofs) t := by
  subst i f r
  exact .rule j source matched initially children made target

variable (f : SiteMap A B)

mutual
def trace {Γ a b s w t} (r : Trace env l A free Γ a b s w t) :
    Trace env l B free Γ a b s w t :=
  match r with
  | .rule i src matched entered ps result tgt =>
    rule (f.send i) (f.position i) (f.formation i) (f.body i) src matched entered (ports ps) result tgt
termination_by structural r

def port {Γ Ω atSite before p d w after} (r : Port env l A free Γ Ω atSite before p d w after) :
    Port env l B free Γ Ω atSite before p d w after :=
  match r with
  | .fresh h => .fresh h
  | .relation h typed => .relation h typed
  | .call ends kind depth sent child received merged =>
    .call ends kind depth sent (trace child) received merged
  | .each found scope children => .each found scope (members children)
termination_by structural r

def members {Γ Ω Λ atSite before x a p d xs ws}
    (r : Members env l A free Γ Ω Λ atSite before x a p d xs ws) :
    Members env l B free Γ Ω Λ atSite before x a p d xs ws :=
  match r with
  | .nil => .nil
  | .cons result typed child tail => .cons result typed (port child) (members tail)
termination_by structural r

def ports {Γ atSite locals before ps ds ws after}
    (r : Ports env l A free Γ atSite locals before ps ds ws after) :
    Ports env l B free Γ atSite locals before ps ds ws after :=
  match r with
  | .nil values => .nil values
  | .cons middle child typed tail => .cons middle (port child) typed (ports tail)
termination_by structural r
end

include f in
theorem step {Γ a b s w t} (h : Step env l A free Γ a b s w t) :
    Step env l B free Γ a b s w t := h.map f.trace

include f in
theorem step_iff (g : SiteMap B A) {Γ a b s w t} :
    Step env l A free Γ a b s w t ↔ Step env l B free Γ a b s w t :=
  ⟨f.step,g.step⟩

end SiteMap

end Mettapedia.GSLT.Compilation.Correctness.TypedOccurrences

#print axioms Mettapedia.GSLT.Compilation.Correctness.TypedOccurrences.SiteMap.step_iff
