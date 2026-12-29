module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicConsequences
public import Mettapedia.Languages.Lean.Spec.DisplayedRecursor

/-!
# Recursor answers at the submitted record positions

For a direct presentation the canonical recursive display has
exactly the same fields as the original declaration. The recursor
signature questions therefore use the type in the published record,
and the direct equation questions use the corresponding member of
the reference computation list.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open CodedDerivations (Places)
open Mettapedia.Languages.Lean
open Spec
open Revision (Theory)
open Revision.Layout (Request)
open Revision.CanonicalRecursion (display)
open ConstructorFormation (Pattern)
open CoreReadback (Book)
open Files (Names Issued)
open Ordinary (From params context)
open PublicPage (Page)
open PublicAnswers (familyScope equationScope destination record)
open ConstructorOrder (Slot)
open SpecializedOutput (ruleQuestion)
open UnseenValues (headSays saying primitive convert)
open EquationRendering (Writes)
open DeclarationOrder (Library)
open IssuedRecursor (update)
open Lean4Lean (VLevel)

namespace FamilyReading

noncomputable section

theorem actual_display {d : InductDecl} (direct : ∀ p ∈ d.ctors, Pattern d p.2) : display d = d :=
  DisplayedRecursor.fixed (fun _ _ m => (direct _ m).direct.1)

variable {N : Type} {r : Request} {M : Places N} {t : Theory} {j : N} {old : Library N}
    {page : Page M t .v438 r} {a : Features} {flags : List Features} {i : Nat} {s : Slot}
    {m : VLevel}

variable (given : PublicExtension.Consequences page j old)
    (direct : ∀ p ∈ r.d.ctors, Pattern r.d p.2)
    (marked : r.explicit = some (a::flags)) (choice : page.flags = a)
include given direct marked choice

theorem at_record (level : m.WF r.d.uvars) (inside : i < r.d.ntypes) :
    ∃ ci, r.recs[i]? = some ci ∧
      ∃! ty, (familyScope page j m).write (ci.type.instL (Revision.MotiveSpecialization.arguments r.d page.policy m)) = some ty ∧
        From (Issued (update page j old)) ⟨params r.d.uvars,context N r.d.uvars,
          headSays (record page j m i) (saying ty primitive)⟩ := by
  obtain ⟨b,rest,first,_,recs⟩ := page.input.shape.2
  cases Option.some.inj (marked.symm.trans first)
  have policy : page.policy = Recursors.declared a := congrArg Recursors.declared choice
  rw [← policy] at recs
  have found := given.typed m level i inside
  rw [PublicAnswers.signature,actual_display direct] at found
  rw [recs,List.getElem?_map,List.getElem?_range inside,Option.map_some]
  exact ⟨_,rfl,found⟩

theorem direct_iff (position : (ConstructorOrder.table r.d)[i]? = some s)
    (out : EquationSteps.Equation (Names N) (params r.d.uvars)) :
    (From (Issued (update page j old)) ⟨params r.d.uvars,context N r.d.uvars,EquationPermission.ask page.mode⟩ ∧
     From (Issued (update page j old)) ⟨params r.d.uvars,context N r.d.uvars,
       ruleQuestion (PublicPage.Page.owner M r j) (destination page m) r.d page.text s out⟩) ↔
      ∃ eq, r.computations[i]? = some eq ∧ Writes (equationScope page j m) eq out := by
  have here : (ConstructorOrder.table (display r.d))[i]? = some s := by rwa [actual_display direct]
  have reads := given.direct m i s here out
  have policy : page.policy = Recursors.declared a := congrArg Recursors.declared choice
  rw [actual_display direct,policy] at reads
  rw [Request.computations,marked]
  exact reads

omit marked choice in
theorem at_computation (plain : r.d.norig = r.d.ntypes) (level : m.WF r.d.uvars)
    (position : (ConstructorOrder.table r.d)[i]? = some s) (enabled : page.policy.computes = true) :
    ∃! out, Writes (equationScope page j m) (page.policy.equation r.d i s.family s.ctor) out ∧
      From (Issued (update page j old)) ⟨params r.d.uvars,context N r.d.uvars,
        convert out.left out.right out.type⟩ := by
  have here : (ConstructorOrder.table (display r.d))[i]? = some s := by rwa [actual_display direct]
  have inside : s.family < r.d.norig := by
    rw [plain]
    obtain ⟨ty,atType,_⟩ := InductDecl.mem_ctors.mp (List.mem_of_getElem? (ConstructorOrder.located position))
    exact (List.getElem?_eq_some_iff.mp atType).1
  have result := given.original page j old level here enabled inside
  rwa [actual_display direct] at result

end
end FamilyReading
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
