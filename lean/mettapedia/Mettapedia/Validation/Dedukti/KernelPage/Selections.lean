module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiSelection
public import Mettapedia.Validation.Dedukti.KernelPage.RewriteRules

/-!
# Selection controls for the vector document

Both addition rules are checked in the earlier signature. The proof
using them has length two. No choice of inference occurrences or of
earlier inputs can give the same proof at length one. A separate
example isolates the need to check the signature before a rule.
-/

@[expose] public section

set_option autoImplicit false
set_option smartUnfolding false
set_option maxRecDepth 8192

namespace Mettapedia.Validation.Dedukti.KernelPage.Selections

open Mettapedia.GSLT
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.Dedukti (Theory KeepsTypes normal_of_normalTest)
open Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource
open Mettapedia.OSLF.Binding hiding instantiate Ctx
open Vectors (file vec zero succ signature additions)

variable (C : GuardedPremises.Interpretation (names (V := Empty))) (static : String → Prop)

theorem vectors : Programs.Document C static (file.map Entry.written) file := by
  obtain ⟨_, _, _, h⟩ := Vectors.accepted (C := C)
  exact Programs.of_accepts h ((RewriteRules.additions_accepted (C := C) (static := static)).cons (by simp [file]))

theorem changed_length {ws : List WrittenEntry} {c : String} {w v : Written} :
    ¬ Programs.Document C static (.statement c w v :: ws)
      (.statement c (vec (succ zero)) (.con "v") :: file.tail) := by
  intro bad
  let cover : signature.Cover :=
    ⟨fun _ => true, additions, fun c _ => Vectors.nothing_defined c, Vectors.rules_covered⟩
  have good : Programs.Document C static
      (.statement "w" (.full (vec (succ (succ zero)))) (.full (.con "v")) :: (file.tail.map Entry.written))
      (.statement "w" (vec (succ (succ zero))) (.con "v") :: file.tail) := vectors C static
  have wrong := Programs.normal_agreement good bad (RewriteRules.confluent (List.suffix_refl _))
    RewriteRules.headed (normal_of_normalTest cover _ (by decide)) (normal_of_normalTest cover _ (by decide))
  exact absurd wrong (by decide)

/-- Issuing the same rule program against an unchecked signature
does not establish type preservation, even if it returns a proof. -/
theorem unchecked_signature :
    Programs.Rewrite C static Dedukti.UncheckedSignature.signature (.full RewriteRules.escapes) RewriteRules.escapes ∧
    ¬ KeepsTypes LFProfile.standardLF Dedukti.UncheckedSignature.signature RewriteRules.escapes.toRule := by
  obtain ⟨ok, bad⟩ := RewriteRules.accepted_not_kept (C := C) (static := static)
  exact ⟨(Programs.rewrite_iff _ _ _ _ _).mpr ok, bad⟩

end Mettapedia.Validation.Dedukti.KernelPage.Selections
