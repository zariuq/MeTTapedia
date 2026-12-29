module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.TermWeakening

/-! # Instantiating a binder before or after changing the vocabulary

The renaming of operation heads can be different in the mathematical
and computational languages. Substitution still uses the same scoped
variables, including beneath further binders. No injectivity of the
change of vocabulary is required here.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.TermInstantiation

open Mettapedia.GSLT.LanguageDef
open SignatureIndexedABT (mapHeads mapHeads_substitute)
open SignatureIndexedABT.Scheme (supplied)
open Mettapedia.OSLF.Binding
open CommonABT (Head Coding lower index)

variable {S : Signature} {Q K : Type} {Γ : Ctx S} {c s : S.Srt}

theorem mapped (φ : Head S → K) (body : Term S (c :: Γ) s) (x : Term S Γ c) :
    mapHeads φ (lower (inst body x)) =
      (mapHeads φ (lower body)).substituteMany (supplied 0 [mapHeads φ (lower x)]) := by
  let ρ : Nat → SignatureIndexedABT.Term (Head S) :=
    fun | 0 => lower x | k+1 => .idx k
  have agrees (u : S.Srt) (y : Var (c :: Γ) u) :
      lower (extend (S := S) x u y) = ρ (index y) := by cases y <;> rfl
  unfold inst
  rw [CommonABT.lower_bind (extend x) ρ agrees body,mapHeads_substitute]
  apply congrArg (fun σ => SignatureIndexedABT.Term.substituteMany σ (mapHeads φ (lower body)))
  funext k
  cases k <;> rfl

theorem encoded (E : Coding S Q K) (body : Term S (c :: Γ) s) (x : Term S Γ c) :
    E.tree (inst body x) = (E.tree body).substituteMany (supplied 0 [E.tree x]) :=
  mapped E.head body x

end Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.TermInstantiation
