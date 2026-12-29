module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.OrdinaryAdmission
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.DeclarationOrder

/-!
# Recovering type and body judgments from a Lean file

A proof in a verified article has a proposition for its type and a
body at that very type. The proof may have any number of universe
parameters. Only previously published declarations are available.
In particular, discarding opaque bodies from the stored context
does not discard the obligation to check them on entry.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Fields)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts Local unit empty)
open SuppliedJudgments (moved answer)
open CodedDerivations
open FamilyFormation
open ParametricSource (objects)
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J name scheme issued issuedAt Policy policy admitted checked publishing image)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

open UnseenValues (expr level value assumed defined proved hidden saying forLevels convert sameLevel
  sayingAt assumedAt definedAt provedAt hiddenAt forLevelsAt convertAt sameLevelAt sortAt zeroAt prop
  operationOf firstOf secondOf saysOperation levelsOperation)
open scoped UnseenValues

namespace Ordinary

open DeclarationOrder (Library Allows after)
open Files (Names Issued)
open UnseenValues (forAll)

variable {N : Type}

abbrev params (n : Nat) : List (Ty H Empty) := List.replicate n level ++ []
abbrev Expression (N : Type) (n : Nat) := T (Names N) (params n) expr
abbrev Level (N : Type) (n : Nat) := T (Names N) (params n) level
abbrev context (N : Type) (n : Nat) : Facts Judged (Names N) (params n) :=
  withLevels (hs := ([] : Facts Judged (Names N) [])) n

theorem context_clear (n : Nat) : ∀ a ∈ context N n, Clear a := by
  induction n with
  | zero => exact fun _ none => (List.not_mem_nil none).elim
  | succ _ h => exact level_clear h

variable (C : GuardedPremises.Interpretation (Names N))
  {old : Library N} {p : Policy} {n : Nat} {a v : Expression N n}

def HasType (old : Library N) {n : Nat} (e type : Expression N n) : Prop :=
  DerivesWith (reconstructed logicText) (Names N) C (EqualityLaw ⊔ Lines (Issued old))
    ⟨params n, context N n, convert e e type⟩

theorem open_levels (s : T (Names N) (params n) scheme) :
    Allows C p old (forAll n s) ↔
      From (Issued old) ⟨params n, context N n, admitted p.term s⟩ :=
  (from_iff C _).symm.trans (all_iff issued_clear (fun _ none => (List.not_mem_nil none).elim) p n s)

theorem proof_body :
    Allows C p old (forAll n (saying a (proved v))) ↔
      HasType C old a prop ∧ HasType C old v a :=
  (open_levels C _).trans ((proof_iff issued_clear (context_clear n)).trans
    (and_congr (from_iff C _) (from_iff C _)))

theorem definition_body :
    Allows C p old (forAll n (saying a (defined v))) ↔
      (∃ l : Level N n, HasType C old a (sort l)) ∧ HasType C old v a :=
  (open_levels C _).trans ((definition_iff issued_clear (context_clear n)).trans
    (and_congr (exists_congr fun _ => from_iff C _) (from_iff C _)))

theorem opaque_body :
    Allows C p old (forAll n (saying a (hidden v))) ↔
      (∃ l : Level N n, HasType C old a (sort l)) ∧ HasType C old v a :=
  (open_levels C _).trans ((opaque_iff issued_clear (context_clear n)).trans
    (and_congr (exists_congr fun _ => from_iff C _) (from_iff C _)))

theorem open_formation :
    Allows C .open old (forAll n (saying a assumed)) ↔ ∃ l : Level N n, HasType C old a (sort l) :=
  (open_levels C _).trans ((open_iff issued_clear (context_clear n)).trans
    (exists_congr fun _ => from_iff C _))

theorem no_sealed_assumption :
    ¬ Allows C .sealed old (forAll n (saying a assumed)) :=
  fun h => sealed_forbids issued_clear (context_clear n) a ((open_levels C _).mp h)

variable [DecidableEq N] {F : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N))}
  (M : Places N) {c : N} {xs ys : List (publishing N p).Step}

include M

/-- At any split of a successful selected execution, the recovered type
is a proposition and the supplied proof has that type. -/
theorem proof_in_file (h : Execution.Checks F p []
    (xs ++ .publish c (forAll n (saying a (proved v))) :: ys)) :
    HasType C (after [] xs) a prop ∧ HasType C (after [] xs) v a :=
  (proof_body C).mp (DeclarationOrder.before_publish C M h)

theorem definition_in_file (h : Execution.Checks F p []
    (xs ++ .publish c (forAll n (saying a (defined v))) :: ys)) :
    (∃ l : Level N n, HasType C (after [] xs) a (sort l)) ∧ HasType C (after [] xs) v a :=
  (definition_body C).mp (DeclarationOrder.before_publish C M h)

theorem opaque_in_file (h : Execution.Checks F p []
    (xs ++ .publish c (forAll n (saying a (hidden v))) :: ys)) :
    (∃ l : Level N n, HasType C (after [] xs) a (sort l)) ∧ HasType C (after [] xs) v a :=
  (opaque_body C).mp (DeclarationOrder.before_publish C M h)

include C in
theorem no_sealed_file {as bs : List (publishing N .sealed).Step} :
    ¬ Execution.Checks F .sealed [] (as ++ .publish c (forAll n (saying a assumed)) :: bs) :=
  DeclarationOrder.refused_before C M (no_sealed_assumption C)

end Ordinary
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
