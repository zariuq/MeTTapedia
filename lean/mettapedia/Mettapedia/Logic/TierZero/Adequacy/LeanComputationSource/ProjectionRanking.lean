module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SignatureRanks
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ClosedRowSupport

/-!
# Preserving projection fields while extending a type ranking

Let an earlier signature contain every projectable family. Keep
its ranks, then append the remaining constants in their original
relative order. The earlier field typings survive at the ranks
of their own constructors. The later types can refer to any of
those earlier records, even when the extensions are dependent.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory Grows)
open _root_.Lean (Name)

namespace IndependentSignatures

open InertShapeInversion (belowTheory PropStructTheory)

variable {a t : Theory} {n : Name} {c : ConstInfo}

private theorem origin (more : Grows a t) (known : ∃ ci, a.visible.lookup n = some ci)
    (now : t.visible.lookup n = some c) : a.visible.lookup n = some c := by
  obtain ⟨_,before⟩ := known
  exact before.trans ((more.visible.lookup before).symm.trans now)

theorem shift_bound (t : Theory) (rank : Name → Nat) (base k : Nat) :
    belowTheory t (fun n => base + rank n) (base + k) = belowTheory t rank k := by
  simp only [belowTheory,Nat.add_lt_add_iff_left]

theorem Ranked.proof_fields (ranked : Ranked t) (valid : t.Valid)
    (fixed : ∀ ⦃c ci⦄, t.visible.lookup c = some ci → ci.deltaValue? = none)
    (quiet : ∀ df, ¬ t.equations df)
    (small : PropStructTheory a) (ok : a.Valid) (more : Grows a t)
    (covers : ∀ n, t.allow Features.projections n = true → a.allow Features.projections n = true) :
    PropStructTheory t := by
  obtain ⟨r,b,first,types,fields⟩ := small.ranked
  obtain ⟨q,m,full,later⟩ := ranked
  let next := fun n => if (a.visible.lookup n).isSome then r n else b + q n
  have keep : ∀ ⦃n ci⦄, a.visible.lookup n = some ci → next n = r n := by
    intro n ci hit
    simp [next,hit]
  have add : ∀ ⦃n⦄, a.visible.lookup n = none → next n = b + q n := by
    intro n miss
    simp [next,miss]
  have old := IndependentSignatures.ranked (r := r) (q := next) more ok.revision
    (fun ⦃_ _⦄ hit => Nat.le_of_eq (keep hit))
  have changed : ∀ ⦃n ci⦄, t.visible.lookup n = some ci → next n ≤ b + q n := by
    intro n ci _
    cases hit : a.visible.lookup n with
    | none => exact Nat.le_of_eq (add hit)
    | some =>
      rw [keep hit]
      exact Nat.le_trans (first hit).le (Nat.le_add_right ..)
  have extend := IndependentSignatures.ranked (r := fun n => b + q n) (q := next)
    (Grows.refl t) valid.revision changed
  refine ⟨valid.revision,valid.hidden,fixed,quiet,next,b+m,?_,?_,?_⟩
  · intro n ci hit
    exact Nat.lt_of_le_of_lt (changed hit) (Nat.add_lt_add_left (full hit) b)
  · intro n ci U ls hit legal scope size
    cases prior : a.visible.lookup n with
    | some =>
      have chosen := origin more ⟨_,prior⟩ hit
      rw [keep chosen]
      exact TypeFormation.grow (types chosen legal scope size) (old _)
    | none =>
      have growth := extend (b + q n)
      rw [shift_bound] at growth
      rw [add prior]
      exact TypeFormation.grow (later hit legal scope size) growth
  · intro n _ _ _ _ _ _ _ _ _ ctor _ _ _ _ _ _ _ _ grant head make width i wf size
    have earlier := covers n grant
    obtain ⟨_,issued,_⟩ := (Theory.revised_allow ok.revision _ _).mp earlier
    have family := origin more (permission_name ok issued) head
    have before := origin more (permission_constructor ok issued family) make
    obtain ⟨scope,typed⟩ := fields earlier family before width i wf size
    rw [keep before]
    exact ⟨scope,typed.weakenTheory (old _)⟩

end IndependentSignatures
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
