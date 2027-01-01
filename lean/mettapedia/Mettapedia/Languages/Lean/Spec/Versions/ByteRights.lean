module

public import Mettapedia.Languages.Lean.Spec.Versions.BytePositions
public import Mettapedia.Languages.Lean.Spec.Versions.ProjectionExclusion

/-!
# Necessity of the permissions for nested projection

A declaration can withhold any one of the three projections. An
occurrence anywhere in a computed argument of a well-typed comparison
forces the corresponding permissions. For a represented literal with
the indicated array declarations this gives both directions, including
the result of a selector with its own recursion equations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.Text

open Bytes Check
open NatLitArith (litE)

variable {t : Theory} {Γ : List LocalDecl} {k : Constructors}
    {s : String} {e y T δ f i : Expr}

local notation "J" => Derives t 0 _root_.Lean.DefinitionSafety.safe Γ

/-- Only signature tests. The readiness check for constructing a byte
array already follows from the interpretation of the string. -/
def arrays (t : Theory) (k : Constructors) :=
  foundB (t.visible.lookup `ByteArray) (Bytes.family k) &&
  foundB (t.visible.lookup k.pack) (packInfo k) &&
  decide (atByte t.visible k.arrayName = some kind) &&
  foundB (t.visible.lookup k.arrayName) (arrayHeader k) &&
  foundB (t.visible.lookup `Array.mk) (arrayCtor k) &&
  decide (atByte t.visible listName = some kind)

def projections (t : Theory) (k : Constructors) :=
  t.allow Features.projections stringName && t.allow Features.projections `ByteArray &&
  t.allow Features.projections k.arrayName

theorem read_access (given : render t k s = some e) (installed : arrays t k)
    (access : projections t k) : t.allow Features.projections stringName ∧ sequence t k := by
  obtain ⟨_,d,ready,_⟩ := render_iff.mp given
  simp only [arrays,Bool.and_eq_true,foundB_iff,decide_eq_true_eq,and_assoc] at installed
  obtain ⟨header,ctor,app,arr,mk,item⟩ := installed
  simp only [projections,Bool.and_eq_true] at access
  obtain ⟨⟨text,byte⟩,array⟩ := access
  exact ⟨text,sequence_iff.mpr ⟨⟨d.revision,byte,ready,header,ctor,app⟩,array,arr,mk,item⟩⟩

theorem project_iff (given : render t k s = some e) (history : t.Scoped) (locals : t.locals Γ) :
    J (field e) (expand k (utf8 s)) bytes ↔ t.allow Features.projections stringName := by
  exact ⟨fun h => (Bool.and_eq_true_iff.mp (h.permitted history locals).1).1,direct given⟩

theorem required (history : t.Scoped) (locals : t.locals Γ)
    (checked : J (dataField k e) y T) : projections t k := by
  have p := (checked.permitted history locals).1
  simp only [dataField,field,Theory.permitted,Bool.and_eq_true] at p
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨p.2.2.1,p.2.1⟩,p.1⟩

theorem list_iff (given : render t k s = some e) (installed : arrays t k)
    (history : t.Scoped) (locals : t.locals Γ) :
    J (dataField k e) (elements (utf8 s)) list ↔ projections t k := by
  refine ⟨required history locals,fun yes => ?_⟩
  obtain ⟨first,rest⟩ := read_access given installed yes
  exact read_list given first rest

theorem required_in_call (history : t.Scoped) (locals : t.locals Γ)
    (checked : J (query f (dataField k e) i δ) y T) : projections t k := by
  have p := (checked.permitted history locals).1
  change t.permitted (.app (.app (.app f (dataField k e)) i) δ) at p
  simp only [dataField,field,Theory.permitted,Bool.and_eq_true] at p
  have q := p.1.1.2
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨q.2.2.1,q.2.1⟩,q.1⟩

theorem position_iff (given : render t k s = some e) (installed : arrays t k)
    (history : t.Scoped) (locals : t.locals Γ) (closed : EnvClosed t.visible t.equations)
    (law : Selector t Γ f) (fallback : J δ δ byte) (n : Nat) :
    J (query f (dataField k e) (litE n) δ) (answer (utf8 s) n δ) byte ↔ projections t k := by
  refine ⟨required_in_call history locals,fun yes => ?_⟩
  obtain ⟨first,rest⟩ := read_access given installed yes
  exact position given first rest closed law fallback n

end Mettapedia.Languages.Lean.Spec.Revision.Text
