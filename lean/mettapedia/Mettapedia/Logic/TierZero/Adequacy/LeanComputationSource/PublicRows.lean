module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicAssignment

/-!
# Constructor formation after simultaneous replacement

Each occurrence of a family binder is replaced by the corresponding
public type at the common parameters. The evidence records the chosen
field universes separately from the constructor data, preserving the
bounds used by the feature test.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean
open Spec
open Revision (Theory familyJ)
open Revision.ConstructorTelescopes (canonical domains)
open FamilyAssignment (headers)
open ProductFormation (region)
open ConstructorEvidence (External Fields)
open Lean4Lean (VLevel)

namespace FamilyReading

variable {N : Type} {t : Theory} {d : InductDecl} {U : Nat}
    {us : List VLevel} {Γ before is : List Expr} {fs : List Spec.Field}
    {R : CoreReadback.Book N U} {mark : Nat → Option Bool} {a : Features} {j k : Nat}

def Bounds (a : Features) (d : InductDecl) (us : List VLevel) :=
  ∀ u ∈ us, Permits a u d.resultLevel

theorem Row.bounds (row : Row t d.uvars .safe d a j is k Γ fs us) : Bounds a d us := by
  induction row with
  | result => exact fun _ h => nomatch h
  | field _ _ allowed _ ih => exact List.forall_mem_cons.mpr ⟨allowed,ih⟩

theorem Row.restore (row : Row t d.uvars .safe d a j is k Γ fs us)
    (s : Heading t d) (prop : a.impredicative = true → d.resultLevel ≈ VLevel.zero)
    (position : j < d.ntypes) (external : ∀ f ∈ fs, External d f)
    (atField : Γ = before ++ (binders d).reverse) (count : k = before.length) :
    Fields (headers t d) d k (region d before) fs us ∧
    (familyJ (headers t d) .safe).HasType d.uvars ((domains d k fs).reverse ++ region d before)
      (d.typeApp j (k + fs.length) is) (.sort d.resultLevel) := by
  induction row generalizing before with
  | @result k Γ proof =>
    subst Γ k
    have ready := s.replace (before := before) proof
    rw [localCall.restore position] at ready
    exact ⟨.empty,ready⟩
  | @field k Γ f fs u us wf typed allowed _ ih =>
    subst Γ k
    have outside := external _ List.mem_cons_self
    have first := s.replace (before := before) typed
    rw [localField.restore outside] at first
    have enough : d.resultLevel ≈ VLevel.zero ∨ u ≤ d.resultLevel :=
      allowed.elim Or.inr fun pair => .inl (prop pair.2)
    obtain ⟨tail,final⟩ := ih (before := localField d before.length f :: before)
      (fun _ m => external _ (.tail _ m)) rfl rfl
    rw [preceding d outside] at tail final
    refine ⟨.next wf first enough outside tail,?_⟩
    rw [domains,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      ← Nat.add_assoc,Nat.add_right_comm before.length fs.length]
    exact final

structure Free (d : InductDecl) : Prop where
  fields : ∀ p ∈ d.ctors, ∀ f ∈ p.2.fields, External d f
  indices : ∀ p ∈ d.ctors, ∀ i ∈ p.2.ret, i.mentions d.typeNames = false

theorem Row.reference {p : Nat × Spec.Constructor} (member : p ∈ d.ctors)
    (row : Row t d.uvars .safe d a p.1 p.2.ret 0 (binders d).reverse p.2.fields us)
    (s : Heading t d) (prop : a.impredicative = true → d.resultLevel ≈ VLevel.zero)
    (free : Free d) : ConstructorEvidence.Row (headers t d) d p.1 p.2 us ∧ Bounds a d us := by
  obtain ⟨i,c⟩ := p
  obtain ⟨ty,atType,_⟩ := InductDecl.mem_ctors.mp member
  have pos : i < d.ntypes := (List.getElem?_eq_some_iff.mp atType).1
  obtain ⟨fields,last⟩ := row.restore (before := []) s prop pos (free.fields _ member) rfl rfl
  rw [Nat.zero_add] at last
  exact ⟨⟨pos,fields,free.indices _ member,last⟩,row.bounds⟩

theorem Questions.rows (q : Questions R d mark a)
    (safe : R.safety = .safe) (width : U = d.uvars)
    (s : Heading R.theory d) (prop : a.impredicative = true → d.resultLevel ≈ VLevel.zero)
    (free : Free d) :
    ∀ p ∈ d.ctors, ∃ levels, ConstructorEvidence.Row (headers R.theory d) d p.1 p.2 levels ∧
      Bounds a d levels := by
  subst U
  intro p member
  obtain ⟨us,row⟩ := q.constructors _ member
  rw [safe] at row
  exact ⟨us,row.reference member s prop free⟩

end FamilyReading
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
