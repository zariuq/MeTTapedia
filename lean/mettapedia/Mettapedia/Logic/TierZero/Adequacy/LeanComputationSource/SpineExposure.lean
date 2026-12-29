module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypedSpine
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IndependentFamilies

/-!
# Applications exposed by revised declarations

A safe unfolding has its source in an ordinary definition checked
before the name was issued. A simultaneous definition cannot be used
at this safety. All enabled recursor and quotient equations have
outer lambdas on both sides, including the rules for nullary
constructors. These statements refer to the issued records and the
equations that can actually fire.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Revision.Core (Event)
open LeanDeclarations.Revised
open Lean4Lean (VLevel)
open _root_.Lean (Name)

namespace TypedSpine

variable {t u : Theory} {p : AxiomPolicy} {n : Name} {c : ConstInfo} {e : Event}
    {df : Equation} {v : Expr} {U : Nat} {ls : List VLevel}

theorem fresh_body (step : Admits p t e) (member : c ∈ records t e)
    (allowed : constAllowed .safe c.hideProof) (body : c.hideProof.deltaValue? = some v) :
    ∃ n A, e = .constant (.defnInfo n c.hideProof.uvars A v .safe) ∧
      Revision.Derives t c.hideProof.uvars .safe [] v v A := by
  cases e with
  | constant ci =>
    obtain rfl := List.mem_singleton.mp member
    cases (constant_iff.mp step).2.2 with
    | assumption | proof | opaqueValue => cases body
    | @definition n U A w s _ _ _ _ _ _ typed =>
      cases body
      cases s with
      | safe => exact ⟨_,_,rfl,typed⟩
      | «partial» => exact (allowed.2 rfl rfl).elim
      | «unsafe» => cases allowed.1 rfl
  | simultaneous U s ds =>
    have risk := (simultaneous_iff.mp step).safety
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp member
    cases s with
    | safe => exact (risk rfl).elim
    | «partial» => exact (allowed.2 rfl rfl).elim
    | «unsafe» => cases allowed.1 rfl
  | quotient =>
    simp only [records,Revision.quotientConstants,quotInfos,List.tail_cons,List.mem_cons,
      List.mem_nil_iff,or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;> cases body
  | family r =>
    have shape := (family_iff.mp step).1.shape
    rcases List.mem_append.mp member with base | recursor
    · rw [shape.1] at base
      have off := Block.blockInfos_noDelta _ _ c (List.mem_append_left _ base)
      cases c <;> cases off <;> cases body
    · obtain ⟨_,_,_,_,eq⟩ := shape.2
      rw [eq] at recursor
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp recursor
      cases body

theorem origin (valid : t.Valid) (step : Admits p t e)
    (found : (e.commit t).visible.lookup n = some c)
    (allowed : constAllowed .safe c) (body : c.deltaValue? = some v) :
    t.visible.lookup n = some c ∨
      ∃ name A, e = .constant (.defnInfo name c.uvars A v .safe) ∧
        Revision.Derives t c.uvars .safe [] v v A := by
  rw [Theory.visible,(step.step.preserves valid).2.revision] at found
  change ((e.commit t).env.lookup n).map ConstInfo.hideProof = some c at found
  obtain ⟨raw,hit,rfl⟩ := Option.map_eq_some_iff.mp found
  rcases step.lookup_iff.mp hit with ⟨member,_⟩ | prior
  · exact .inr (fresh_body step member allowed body)
  · rw [Theory.visible,valid.revision]
    exact .inl (Option.map_eq_some_iff.mpr ⟨_,prior,rfl⟩)

def Abstracted (df : Equation) :=
  (∃ A x, df.lhs = .lam A x) ∧ (∃ B y, df.rhs = .lam B y)

theorem recursor {d : InductDecl} {q : Recursors.Policy} {risk : Bool}
    (member : df ∈ q.equations d risk) : Abstracted df := by
  obtain ⟨j,m,c,atIndex,rfl,_⟩ := Recursors.backed_by_rule _ member
  have nonempty : q.prefixTel d ≠ [] := by
    cases ctors : d.ctors with
    | nil => simp [ctors] at atIndex
    | cons => simp [Recursors.Policy.prefixTel,ctors]
  unfold Abstracted
  simp only [Recursors.Policy.equation,Recursors.Policy.rhs,Expr.lamTel_append]
  cases starts : q.prefixTel d with
  | nil => exact (nonempty starts).elim
  | cons => exact ⟨⟨_,_,rfl⟩,_,_,rfl⟩

theorem issued_rule (member : df ∈ e.rules t) : Abstracted df := by
  cases e with
  | constant | simultaneous => cases member
  | quotient =>
    obtain rfl := List.mem_singleton.mp member
    exact ⟨⟨_,_,rfl⟩,_,_,rfl⟩
  | family r =>
    obtain ⟨pair,hit,rfl⟩ := List.mem_map.mp member
    have active := Revision.Layout.Request.member hit
    unfold Revision.Layout.Request.computations at active
    split at active
    · exact recursor active
    · cases active

theorem abstracted (run : Revision.History p t) (active : t.equations df) : Abstracted df := by
  induction run with
  | empty => obtain ⟨_,bad,_⟩ := active; cases bad
  | step prior step ih =>
    obtain ⟨_,published,rfl⟩ := step_iff.mp step
    exact ((published.equations_iff prior.valid).mp active).elim issued_rule ih

theorem Abstracted.spines (shape : Abstracted df) :
    Spine t U .safe [] (df.lhs.instL ls) ∧ Spine t U .safe [] (df.rhs.instL ls) := by
  obtain ⟨⟨A,x,l⟩,B,y,r⟩ := shape
  rw [l,r]
  exact ⟨.bare (by nofun),.bare (by nofun)⟩

end TypedSpine
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
