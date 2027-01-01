module

public import Mettapedia.GSLT.Dedukti.CaptureDomains

/-!
# Comparing one assignment at every occurrence of a pattern variable

First compare candidates as functions, with their own domains when
they are independently typed. If the instantiated facts of the rule
already hold and the extracted domains agree with the types given by
those facts, it suffices to compare applications to fresh arguments.
These two hypotheses matter when deciding whether a match can fire.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dedukti.Captures

open Mettapedia.GSLT.LanguageDef LF
open Mettapedia.GSLT.LanguageDef.LFTyping (Ctx)

variable {θ ρ : Theory} {fixed : String → Prop} {L : RuleTypingLaws ρ θ fixed}
    {Γ : Ctx} {σ : Nat → Term} {F : PatternFact} {x f g q : Term} {k : Nat}
    {a b : Site} {rest : List Site}

/-- At an independent site the domain list must be the one from its
own type, up to conversion. The result may use any of the arguments.
A local site need only present an abstraction of the right arity. -/
def Aligned (θ : Theory) (σ : Nat → Term) (F : PatternFact) (x : Term) (k : Nat) (a : Site) :=
  ∃ ds u, ds.length = k ∧ a.value = close ds u ∧
    (a.independent → ∃ A B, (⟨0,x,A⟩ : Occurrence) ∈ occurrences 0 F ∧
      Conv θ (inst σ A) (product ds B))

theorem supplies.applied (closed : θ.ClosedBodies) (h : supplies θ k f a) :
    ConvApplied θ k a.value f := by
  unfold supplies depth at h
  split at h
  · exact at_arity closed h k
  · exact h

theorem at_one_slot (left : ConvApplied θ k f q) (right : ConvApplied θ k g q) :
    ConvApplied θ k f g :=
  (exposed k f g).mpr (.trans _ _ _ ((exposed ..).mp left) (.symm _ _ ((exposed ..).mp right)))

theorem Aligned.upgrade (holds : (F.inst σ).Holds L Γ) (one : Aligned θ σ F x k a)
    (two : Aligned θ σ F x k b) (weak : ConvApplied θ k a.value b.value) :
    checks θ k a b := by
  unfold checks
  split
  · rename_i both
    obtain ⟨ds,u,n,first,exportA⟩ := one
    obtain ⟨es,v,m,second,exportB⟩ := two
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp both
    obtain ⟨A,C,atA,convA⟩ := exportA left
    obtain ⟨B,D,atB,convB⟩ := exportB right
    have same := (at_root.mp atA).2.agree (at_root.mp atB).2 holds
    have agree := Relation.EqvGen.trans _ _ _ (.symm _ _ convA) (.trans _ _ _ same convB)
    have len := n.trans m.symm
    rw [first,second,← n] at weak
    rw [first,second]
    exact functions (products L.products len agree).1 ((bodies L.closed len).mp weak)
  · exact weak

/-- All representatives agree after application if the linear
comparison succeeds. The converse needs independent type evidence. -/
theorem observation_iff (holds : (F.inst σ).Holds L Γ)
    (positions : ∀ site ∈ a :: rest, Aligned θ σ F x k site) :
    compares θ k a rest ↔ ∃ z, ∀ site ∈ a :: rest, ConvApplied θ k site.value z := by
  constructor
  · intro yes
    obtain ⟨v,all⟩ := (one_function L.closed ..).mp yes
    exact ⟨v,fun site present => (all site present).applied L.closed⟩
  · rintro ⟨v,all⟩
    apply (all_pairs L.closed ..).mpr
    intro i hi j hj
    exact (positions i hi).upgrade holds (positions j hj) (at_one_slot (all i hi) (all j hj))

end Mettapedia.GSLT.Dedukti.Captures
