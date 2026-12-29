module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MixedReadback
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MixedHeaders
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SignatureScope

/-!
# Naming an arbitrary mixed history

It suffices to check a single address for each accessible name.
Issue it at zero in every universe slot, then read the selected
name through the directory. Address separation identifies that name
with the original. All names in an open comparison, including its
type and the values in the local context, are then covered.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.Languages.Lean.Spec
open CoreReadback (Book)
open FamilyFormation
open FieldIndices (Scope)
open Articles (Judged)
open Files (Names Issued)
open Ordinary (context)
open GuardedPremises (Facts)
open OpenContributions (Extension)
open ReadbackScope (Reads)
open UnseenValues (convert headSays saying)
open SelectedSpine (Host)
open NameCoverage (Active)
open Lean4Lean (VLevel)
open _root_.Lean (Name)

namespace MixedReadback

noncomputable section

def Identifies {N : Type} {U : Nat} (R : Book N U) :=
  ∀ ⦃c ci d ls⦄, R.theory.visible.lookup c = some ci → constAllowed .safe ci → R.names d →
    (∀ l ∈ ls, VLevel.WF U l) →
    R.root.constantAt c (List.replicate ci.uvars .zero) = R.root.constantAt d ls → c = d

namespace Correspondence

variable {N : Type} {U : Nat} {R : Book N U} {p : AxiomPolicy}
    {D : ReadbackScope.Reader N U R.names} {Ω : List (Ty H Empty)}
    {hs : Facts Judged (Names N) Ω} {env : Scope (Names N) Ω}
    {Γ : List LocalDecl} {x y T : Expr} {n : Name}

variable (matching : Correspondence R D) (run : Revision.History p R.theory)
    (protectedEq : TypeFormation.Protected R.theory) (safe : R.safety = .safe)
include matching run protectedEq safe

theorem identifies_iff : Identifies R ↔ ∀ n, Active R.theory n → R.names n := by
  constructor
  · rintro same n ⟨c,hit,allowed⟩
    have entry : IndependentWitnesses.Entry R.theory U R.safety n
        (List.replicate c.uvars .zero) (List.replicate c.uvars .zero) c := by
      rw [safe]
      exact NameCoverage.default_entry run protectedEq hit allowed U
    have ctx := matching.state (.start matching.root) (by simp) trivial .initial
    obtain ⟨a,v,_,seen,_⟩ := MixedHeaders.announce (R := R) run.valid.hidden matching.entries
      (hs := context N U) (.start matching.root) entry
    obtain ⟨d,ls,info,found,active,key⟩ := matching.access.directory.heads matching.start ctx seen
    rw [same hit allowed active found.left key.symm]
    exact active
  · intro spans c ci d ls hit allowed active wf key
    have entry := NameCoverage.default_entry run protectedEq hit allowed U
    exact (matching.distinct.name _ _ _ _ (spans c ⟨_,hit,allowed⟩) active entry.left wf key).1

theorem sources (separate : Identifies R) :
    NameSources R.names R.theory.visible R.theory.equations R.safety := by
  rw [safe]
  exact (NameCoverage.history run protectedEq).mono
    ((matching.identifies_iff run protectedEq safe).mp separate)

variable (separate : Identifies R) (path : Extension R.root env hs Γ)
    (entered : ReadbackTerms.Entered R.rule U R.names R.theory R.safety Γ)
include separate path entered

theorem after_history (F : Host N) :
    (∃ a b w, Reads U R.names env a x ∧ Reads U R.names env b y ∧ Reads U R.names env w T ∧
      ContextualAnswer.Selected F (Issued R.old) ⟨Ω,hs,convert a b w⟩) ↔
      Revision.Derives R.theory U .safe Γ x y T := by
  rw [← safe]
  exact matching.named path entered run.valid.hidden (matching.sources run protectedEq safe separate) F

theorem at_name (F : Host N) (mode : R.rule = .introduced) (active : R.names n) :
    (∃ ls, (∀ l ∈ ls, VLevel.WF U l) ∧ ∃ a v, ContextualAnswer.Selected F (Issued R.old)
      ⟨Ω,hs,headSays (env.constantAt n ls) (saying a v)⟩) ↔ Active R.theory n := by
  have scope := ReadbackContexts.levels (fun _ => run.valid.hidden) entered
  have accepted := ReadbackContexts.names (fun _ => run.valid.hidden)
    (matching.sources run protectedEq safe separate) entered
  have ctx := matching.state path scope accepted entered
  have route := (matching.telescope path scope accepted).1
  have key {ls : List VLevel} (wf : ∀ l ∈ ls, l.WF U) :=
    MixedHeaders.available matching.entries matching.access.directory matching.ordered route ctx
      F safe mode run active wf
  rw [mode,safe] at entered
  rw [← NameCoverage.occurrence run protectedEq entered]
  constructor
  · rintro ⟨ls,wf,answer⟩
    exact ⟨ls,(key wf).mp answer⟩
  · rintro ⟨ls,y,T,proof⟩
    obtain ⟨_,entry⟩ := ConstantArity.entry run entered proof
    exact ⟨ls,entry.left,(key entry.left).mpr ⟨y,T,proof⟩⟩

end Correspondence
end
end MixedReadback
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
