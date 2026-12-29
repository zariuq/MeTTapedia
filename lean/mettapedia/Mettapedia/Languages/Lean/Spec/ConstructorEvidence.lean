module

public import Mettapedia.Languages.Lean.Spec.FamilyAssignment
public import Mettapedia.Languages.Lean.Spec.Versions.ConstructorTelescopes

/-!
# Evidence for a constructor at the public header stage

The universe of a field is inferred while its type is checked. Keep
that level with its derivation. No constructor, eliminator or equation
of the block is needed to form the displayed constructor type.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.ConstructorEvidence

open Lean4Lean (VLevel)
open Expr Revision ConstructorTelescopes
open FamilyAssignment (headers Source)

def External (d : InductDecl) (f : Field) :=
  match f.kind with
  | .nonrecursive => f.type.mentions d.typeNames = false
  | .recursive xs j is => j < d.ntypes ∧
    (∀ x ∈ xs, x.mentions d.typeNames = false) ∧ (∀ arg ∈ is, arg.mentions d.typeNames = false)

inductive Fields (t : Theory) (d : InductDecl) :
    Nat → List Expr → List Field → List VLevel → Prop
  | empty {k Γ} : Fields t d k Γ [] []
  | next {k : Nat} {Γ : List Expr} {f fs} {u : VLevel} {us} :
      u.WF d.uvars →
      (familyJ t .safe).HasType d.uvars Γ (canonical d k f) (.sort u) →
      (d.resultLevel ≈ VLevel.zero ∨ u ≤ d.resultLevel) →
      External d f →
      Fields t d (k+1) (canonical d k f :: Γ) fs us →
      Fields t d k Γ (f :: fs) (u :: us)

structure Row (t : Theory) (d : InductDecl) (j : Nat) (c : Constructor) (us : List VLevel) : Prop where
  position : j < d.ntypes
  fields : Fields t d 0 d.params.reverse c.fields us
  clean : ∀ i ∈ c.ret, i.mentions d.typeNames = false
  output : (familyJ t .safe).HasType d.uvars
    ((domains d 0 c.fields).reverse ++ d.params.reverse)
    (d.typeApp j c.fields.length c.ret) (.sort d.resultLevel)

variable {t u : Theory} {d : InductDecl} {k j : Nat} {Γ : List Expr}
    {fs : List Field} {us : List VLevel} {c : Constructor}

theorem Fields.tel (h : Fields t d k Γ fs us) :
    (familyJ t .safe).TelWF d.uvars Γ (domains d k fs) := by
  induction h with
  | empty => trivial
  | next _ ty _ _ _ ih => exact ⟨⟨_,ty⟩,ih⟩

theorem Fields.size (h : Fields t d k Γ fs us) : us.length = fs.length := by
  induction h with
  | empty => rfl
  | next _ _ _ _ _ ih => exact congrArg Nat.succ ih

theorem Row.display (h : Row t d j c us) :
    (familyJ t .safe).IsType d.uvars d.params.reverse (displayed d j c) :=
  FamilyDomains.close h.fields.tel ⟨_,h.output⟩

theorem transport (more : Grows t u)
    (wf : (familyJ t .safe).TelWF d.uvars Γ d.params) :
    (familyJ u .safe).TelWF d.uvars Γ d.params :=
  wf.mono fun _ _ _ _ _ h => Derives.weakenTheory more h

theorem Row.signature (src : Source t d) (row : Row (headers t d) d j c us) :
    (familyJ (headers t d) .safe).IsType d.uvars [] (forallTel d.params (displayed d j c)) := by
  apply FamilyDomains.close (transport (d := d) src.growth src.members.1)
  rw [List.append_nil]
  exact row.display

/-- Where the original declaration already spells the generated
telescope, no conversion of field domains is needed. -/
def Literal (d : InductDecl) (c : Constructor) :=
  c.params = d.params ∧ c.fields.map Field.dom = domains d 0 c.fields

theorem Row.written (src : Source t d) (row : Row (headers t d) d j c us) (spelling : Literal d c) :
    (familyJ (headers t d) .safe).IsType d.uvars [] (d.ctorType j c) := by
  have publicPos := row.position
  rw [← src.ordinary] at publicPos
  rw [declared (d.containerOf_of_lt_norig publicPos),spelling.1,spelling.2]
  exact row.signature src

end Mettapedia.Languages.Lean.Spec.ConstructorEvidence
