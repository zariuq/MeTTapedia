module

public import Mettapedia.OSLF.Syntax.BalancedQuotient
public import Mettapedia.OSLF.Syntax.DeepPositionUniqueness

/-!
# One-hole decompositions of an equation class

A context and a redex contribute a position of a class if some
representative of the class lists them. For balanced equations this
agrees exactly with plugging a linear class into the quotient algebra.
The witness representative can be formed by plugging any two chosen
representatives of the factors.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.DeepPositions

open Occurrences

variable {S : Signature} {M : List (MetaArity S)} {E : List (EqAxiom S M)}
  {Γ Δ : Ctx S} {c s : S.Srt}

/-- Both factors are required to occur together in the named representative. -/
def ListedAt (t : Term S Γ s) (K : TermQ E (c :: Γ) s) (r : TermQ E Γ c) : Prop :=
  ∃ (L : Term S (c :: Γ) s) (u : Term S Γ c) (plug : inst L u = t) (one : holeCount L = 1),
    ({ carrier := c,ctxt := L,redex := u,plugs := plug,linear := one } :
      LinearRedexPosition S Γ s t) ∈ positions t ∧
    Quotient.mk _ L = K ∧ Quotient.mk _ u = r

def Listed (t : TermQ E Γ s) (K : TermQ E (c :: Γ) s) (r : TermQ E Γ c) : Prop :=
  ∃ rep : Term S Γ s, Quotient.mk _ rep = t ∧ ListedAt rep K r

theorem listedAt_plug (K : Term S (c :: Γ) s) (r : Term S Γ c) (one : holeCount K = 1) :
    ListedAt (E := E) (inst K r) (Quotient.mk _ K) (Quotient.mk _ r) :=
  ⟨K,r,rfl,one,complete _ _,rfl,rfl⟩

theorem listed_iff (h : Balanced E) (t : TermQ E Γ s) (K : TermQ E (c :: Γ) s) (r : TermQ E Γ c) :
    Listed t K r ↔ holeCountQ h K = 1 ∧ instQ K r = t := by
  constructor
  · rintro ⟨rep,rfl,L,u,plug,one,_,rfl,rfl⟩
    exact ⟨one,congrArg (Quotient.mk _) plug⟩
  · induction K using Quotient.inductionOn with
    | _ L =>
      induction r using Quotient.inductionOn with
      | _ u =>
        rintro ⟨one,rfl⟩
        exact ⟨_,rfl,listedAt_plug L u one⟩

/-- All representatives of the two factors work, even if the resulting
representative of the whole term changes. -/
theorem representatives (h : Balanced E) {t : TermQ E Γ s} {K : TermQ E (c :: Γ) s} {r : TermQ E Γ c}
    (listed : Listed t K r) (L : Term S (c :: Γ) s) (u : Term S Γ c)
    (context : Quotient.mk _ L = K) (value : Quotient.mk _ u = r) :
    Quotient.mk _ (inst L u) = t ∧ ListedAt (inst L u) K r := by
  subst K r
  obtain ⟨one,plug⟩ := (listed_iff h _ _ _).mp listed
  exact ⟨plug,listedAt_plug _ _ one⟩

theorem Listed.substitute (h : Balanced E) {t : TermQ E Γ s} {K : TermQ E (c :: Γ) s} {r : TermQ E Γ c}
    (listed : Listed t K r) (σ : Sub S Γ Δ) :
    Listed (bindQ σ t) (bindQ (liftSub σ [c]) K) (bindQ σ r) := by
  obtain ⟨one,rfl⟩ := (listed_iff h _ _ _).mp listed
  exact (listed_iff h _ _ _).mpr ⟨(holeCountQ_lift h σ K).trans one,
    (OneHole.plug_substitute h ⟨K,one⟩ r σ).symm⟩

/-- The accounting law follows the decomposition, regardless of which
representative witnessed it. -/
theorem Listed.count (h : Balanced E) {t : TermQ E Γ s} {K : TermQ E (c :: Γ) s} {r : TermQ E Γ c}
    (listed : Listed t K r) {a : S.Srt} (x : Var Γ a) :
    countVarQ h x t = countVarQ h (.succ x) K + countVarQ h x r := by
  obtain ⟨one,rfl⟩ := (listed_iff h _ _ _).mp listed
  exact OneHole.count_plug h x ⟨K,one⟩ r

end Mettapedia.OSLF.Binding.DeepPositions
