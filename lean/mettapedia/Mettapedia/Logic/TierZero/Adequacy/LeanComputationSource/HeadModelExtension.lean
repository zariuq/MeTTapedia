module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeadPublication
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SignatureRanks

/-!
# A new inert symbol in a ranked model

An entry with only a public type gets a rank above all earlier
names. Formation is required in the earlier signature for every
caller level vector. Existing constructor fields are weakened
between their original and extended lower-rank theories.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory Grows)
open Lean4Lean (VLevel)
open _root_.Lean (Name)

namespace HeadAction

open InertShapeInversion (PropStructTheory)
open NatIffInversion (LargeNatPropStructTheory)
open IndependentSignatures (raise_rank)

variable {t : Theory} {n : Name} {k : Nat} {T : Expr}

def declare (t : Theory) (n : Name) (k : Nat) (T : Expr) :=
  t.append [.axiomInfo n k T false]

theorem declares (free : t.env.lookup n = none) (k : Nat) (T : Expr) : Grows t (declare t n k T) :=
  Theory.grows_append (by simp [ConstInfo.name,free]) (by simp)

theorem declared (valid : t.Valid) (k : Nat) (T : Expr) (n : Name) :
    (declare t n k T).visible.lookup n = some (.axiomInfo n k T false) :=
  posted valid (.axiomInfo n k T false)

theorem declaration_valid (valid : t.Valid) (free : t.env.lookup n = none)
    (k : Nat) (closed : T.ClosedN 0) : (declare t n k T).Valid := by
  refine valid.append (by simp [ConstInfo.name,free]) (by simp) ?_
  intro ci member
  obtain rfl := List.mem_singleton.mp member
  exact ⟨closed,by nofun⟩

theorem declaration_record (valid : t.Valid) {c : Name} {ci : ConstInfo}
    (seen : (declare t n k T).visible.lookup c = some ci) (kind : RecordSymbol ci) :
    t.visible.lookup c = some ci := by
  rcases PrintedNames.original valid seen with ⟨_,rfl⟩ | prior
  · cases kind
  exact prior

theorem declare_model (valid : t.Valid) (free : t.env.lookup n = none) (closed : T.ClosedN 0)
    (formed : ∀ ⦃U⦄ ⦃ls : List VLevel⦄, (∀ l ∈ ls, l.WF U) → ls.length = k →
      RevisionProducts.Formed t .safe U [] (T.instL ls)) (model : PropStructTheory t ∨ LargeNatPropStructTheory t) :
    PropStructTheory (declare t n k T) ∨ LargeNatPropStructTheory (declare t n k T) := by
  have more := declares free k T
  have next := declaration_valid valid free k closed
  have fixed : ∀ ⦃c ci⦄, (declare t n k T).visible.lookup c = some ci → ci.deltaValue? = none := by
    intro c ci seen
    rcases PrintedNames.original valid seen with ⟨_,rfl⟩ | prior
    · rfl
    exact model.elim (fun h => h.no_delta prior) (fun h => h.no_delta prior)
  have missing : t.visible.lookup n = none := by
    rw [Theory.visible,valid.revision]
    change (t.env.lookup n).map ConstInfo.hideProof = none
    rw [free]; rfl
  cases model
  case' inl h =>
    refine .inl ⟨next.revision,next.hidden,fixed,fun _ law =>
      h.no_equations _ (previous valid law),?_⟩
  case' inr h =>
    refine .inr ⟨next.revision,h.grows_nat.trans more,next.hidden,fixed,?_,?_⟩
    · intro df
      exact Iff.trans ⟨fun law => previous valid law,more.laws⟩ (h.equations_iff df)
  all_goals
    obtain ⟨rank,bound,small,types,fields⟩ := h.ranked
    obtain ⟨r,lower,existing,new⟩ := raise_rank valid.revision more small
    refine ⟨r,bound+1,lower,?_,?_⟩
    · first
      | intro c ci U ls seen safe wf size a b d e
      | intro c ci U ls seen safe wf size
      rcases PrintedNames.original valid seen with ⟨rfl,rfl⟩ | prior
      · exact TypeFormation.grow (formed wf size) (new missing)
      apply TypeFormation.grow _ (existing prior)
      apply types prior safe wf size <;> assumption
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ grant head make width i wf size
      have prior := declaration_record valid make .constructorAt
      obtain ⟨scope,kind⟩ := fields grant (declaration_record valid head .family) prior width i wf size
      exact ⟨scope,kind.weakenTheory (existing prior)⟩

end HeadAction
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
