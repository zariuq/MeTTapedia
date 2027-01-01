module

public import Mettapedia.Languages.Lean.Spec.Versions.Independent
public import Mettapedia.Languages.Lean.Spec.Versions.MutualReplay

/-!
# One publication at a source boundary

The list of stored constants alone does not distinguish an ordinary
partial definition from a singleton simultaneous block. Keep the
choice of rule with the publication. The two forms use different
permissions and give the body different environments.

This interface concerns ordinary and recursive value declarations.
Inductive blocks and quotients have their own formation rules.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision

open Evidence Theory
open _root_.Lean (DefinitionSafety)

inductive Publication where
  | one (record : ConstInfo)
  | block (levels : Nat) (safety : DefinitionSafety) (members : List MutualDef)

namespace Publication

def records : Publication → List ConstInfo
  | .one c => [c]
  | .block n s ds => mutualInfos n s ds

def simultaneous : Publication → Bool
  | .one _ => false
  | .block .. => true

def mode : Publication → DefinitionSafety
  | .one c => Independent.mode c
  | .block _ s _ => s

/-- All obligations, including derivations of types and bodies. -/
def Checked (p : AxiomPolicy) (t : Theory) : Publication → Prop
  | .one c => t.env.lookup c.name = none ∧ isQuotFamily c.name = false ∧ Single p t c
  | .block n s ds => Mutual p t n s ds

/-- The remaining policy and name tests. For example, a canonical
assumption can require the quotient of the receiving theory. -/
def Available (p : AxiomPolicy) (t : Theory) : Publication → Prop
  | .one c => t.env.lookup c.name = none ∧ Independent.allowed p t c
  | .block n s ds => Mutual.Available p t n s ds

variable {p q : AxiomPolicy} {t u : Theory} {b : Publication}

theorem Checked.available (yes : Checked p t b) : Available p t b := by
  cases b with
  | one => exact ⟨yes.1, Independent.allowed_of_single yes.2.2 yes.2.1⟩
  | block => exact Mutual.available yes

theorem Available.fresh (can : Available p t b) :
    ∀ c ∈ b.records, t.env.lookup c.name = none := by
  cases b with
  | one => exact List.forall_mem_singleton.mpr can.1
  | block => exact Mutual.Available.free can

theorem Checked.distinct (yes : Checked p t b) :
    (b.records.map ConstInfo.name).Nodup := by
  cases b with
  | one => simp [records]
  | block => exact Mutual.distinct yes

theorem Checked.step (yes : Checked p t b) : Step p t (t.append b.records) := by
  cases b with
  | one => exact .single yes.1 yes.2.1 yes.2.2
  | block => exact .mutualDefs yes

theorem Checked.support (yes : Checked p t b) (ok : Valid t) :
    Supports t b.mode (fun u => ∀ q, Checked q u b ↔ Available q u b) := by
  cases b with
  | one c =>
    apply (Independent.support yes.2.2).map
    intro u _ again q
    exact ⟨Checked.available, fun permit =>
      ⟨permit.1, Independent.unreserved permit.2, again q permit.2⟩⟩
  | block => exact Mutual.support yes ok

/-- A list of semantic reads tagged with their actual safety. -/
theorem Checked.reads (yes : Checked p t b) (ok : Valid t) :
    ∃ facts, Independent.keeps t facts ∧
      ∀ u, SameProfile t u → Independent.keeps u facts →
        ∀ q, Checked q u b ↔ Available q u b := by
  obtain ⟨facts, seen, again⟩ := yes.support ok
  refine ⟨facts.map fun d => (b.mode, d), ?_, fun u prof valid => again u prof ?_⟩
  · intro s d found
    obtain ⟨n, mem, eq⟩ := List.mem_map.mp found
    cases eq
    exact seen _ mem
  · intro d m
    exact valid _ _ (List.mem_map_of_mem m)

end Publication

end Mettapedia.Languages.Lean.Spec.Revision
