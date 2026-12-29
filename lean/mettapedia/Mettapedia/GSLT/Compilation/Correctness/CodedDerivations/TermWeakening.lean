module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Judgments

/-!
# Weakening an encoded binding term

Any list of new variables can be introduced before reading the term
or represented by a lift of the same width after reading it. The
sorts of the variables need not agree.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.CommonABT.Coding

open Mettapedia.GSLT.LanguageDef
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns
  (lift_zero_eq_renameMany)

variable {S : Signature} {Q K : Type} (E : Coding S Q K)
    {Γ : Ctx S} {s : S.Srt}

theorem tree_weaken (bs : Ctx S) (t : Term S Γ s) :
    E.tree (rename (fun _ x => weakenVar bs x) t) = (E.tree t).lift 0 bs.length := by
  unfold tree
  rw [← bind_var_eq_rename,lift_zero_eq_renameMany,
    ← SignatureIndexedABT.Term.substituteMany_renaming]
  have same (r : S.Srt) (x : Var Γ r) :
      lower (Term.var (S := S) (weakenVar bs x)) =
        SignatureIndexedABT.Term.idx (Head := Head S) (bs.length + index x) :=
    congrArg _ ((index_weaken bs x).trans (Nat.add_comm _ _))
  rw [lower_bind _ (fun i => .idx (bs.length + i)) same t]
  exact SignatureIndexedABT.mapHeads_substitute _ _ _

theorem tree_weaken_one (a : S.Srt) (t : Term S Γ s) :
    E.tree (weaken (t := a) t) = (E.tree t).lift 0 1 :=
  E.tree_weaken [a] t

end Mettapedia.OSLF.Binding.CommonABT.Coding
