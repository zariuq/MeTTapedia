module

public import Mettapedia.GSLT.Corpus.CCS
public import Mettapedia.GSLT.Corpus.Pi
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.CCSPartnerAdequacy
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.PiPartnerAdequacy
public import Mettapedia.GSLT.Compilation.RepresentativeSearch

/-! # Authored reactions and restriction-block standard forms

The module reader adds typing declarations for implicit variables of
reaction rules. The executable reaction layer of the imported CCS and π
modules has the same actions, premises and binding application as the
source calculus specifications, at every fuel and source. Their static
equations are compared separately.
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace Mettapedia.GSLT.Compilation.RestrictionQuotientSearch

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.Languages.ProcessCalculi
open Mettapedia.OSLF.NativeTypes.GeneratedLogic
open LanguageDef.WellSorted

abbrev base := engineBasePremises RelationEnv.empty

/-- The executable one-step semantics uses the ordered firing rows.
Equality of their actions under an arbitrary recursive step transfers
the complete fuel-indexed computation. -/
theorem rewriteAt_layers {L K : LanguageDef.Source}
    (same : ∀ (next : Pattern → List Pattern) (s : Pattern),
      L.rewrites.flatMap (fun r => applyRuleUsing base L next r s) =
        K.rewrites.flatMap (fun r => applyRuleUsing base K next r s)) (n : Nat) :
    rewriteAt base L n = rewriteAt base K n := by
  induction n with
  | zero => rfl
  | succ n ih => funext s; simp only [rewriteAt, ih, same]

theorem step_of_layers {L K : LanguageDef.Source}
    (same : ∀ n, rewriteAt base L n = rewriteAt base K n) (s t : Pattern) :
    Step base L s t ↔ Step base K s t := by
  simp only [← exists_mem_rewriteAt_iff_step, same]

namespace FiniteCCS

theorem authored_layers (n : Nat) : rewriteAt base Corpus.ccs n = rewriteAt base CCS.ccsCalc n :=
  rewriteAt_layers (L := Corpus.ccs) (K := CCS.ccsCalc) (fun _ _ => rfl) n

theorem authored_reaction (s t : Pattern) :
    Step base Corpus.ccs s t ↔ CCS.CCSRawStep s t :=
  (step_of_layers authored_layers s t).trans (CCS.step_iff_raw s t)

theorem raw_enumeration (s t : Pattern) :
    t ∈ CCSPartners.rawSuccessors s ↔ Step base Corpus.ccs s t :=
  ⟨fun h => (authored_reaction _ _).mpr (CCSPartners.rawSuccessors_sound _ (Nat.lt_succ_self _) h),
    fun h => CCSPartners.mem_rawSuccessors ((authored_reaction _ _).mp h)⟩

open LanguageDef.RestrictionBlocks (BaseContext canon)
open CCS.Blocks (ccsBlock)

/-- On object processes, each actual module reaction is simulated by
a single reaction from its standard form with the same endpoint class. -/
theorem representative_reacts {free : FreeTypeContext} {bound : List TypeExpr}
    (ctx : BaseContext free bound) {s t : Pattern}
    (step : Step base Corpus.ccs s t)
    (typed : HasType Corpus.ccs free bound s (.base "Proc")) (object : isObjectPattern s = true) :
    ∃ u ∈ CCSPartners.rawSuccessors (canon ccsBlock s), canon ccsBlock u = canon ccsBlock t := by
  have ht : HasType CCS.ccsCalc free bound s (.base "Proc") :=
    typed.of_terms_subset (show Corpus.ccs.terms ⊆ CCS.ccsCalc.terms by rfl)
  obtain ⟨u, move, eq⟩ := CCS.Steps.simulation ctx ((authored_reaction _ _).mp step) ht object
  exact ⟨u, CCSPartners.mem_rawSuccessors move, eq⟩

end FiniteCCS

namespace Pi

open PiCalculus.PiCalcInstance
open LanguageDef.RestrictionBlocks
open PiCalculus.Blocks (piBlock piRepBlock)

theorem authored_layers (n : Nat) : rewriteAt base Corpus.pi n = rewriteAt base piCalc n :=
  rewriteAt_layers (L := Corpus.pi) (K := piCalc) (fun _ _ => rfl) n

theorem authored_reaction (s t : Pattern) : Step base Corpus.pi s t ↔ PiRawStep s t :=
  (step_of_layers authored_layers s t).trans (pi_step_iff_raw s t)

theorem raw_enumeration (s t : Pattern) :
    t ∈ PiPartners.rawSuccessors s ↔ Step base Corpus.pi s t :=
  ⟨fun h => (authored_reaction _ _).mpr (PiPartners.rawSuccessors_sound _ (Nat.lt_succ_self _) h),
    fun h => PiPartners.mem_rawSuccessors ((authored_reaction _ _).mp h)⟩

/-- A visible module communication is found on a bounded unfolding of
the replicated standard form. The resulting endpoint is equivalent in
the π restriction-and-replication theory. -/
theorem unfolded_reacts {free : FreeTypeContext} {bound : List TypeExpr}
    (ctx : BaseContext free bound) {s t : Pattern} (step : Step base Corpus.pi s t)
    (typed : HasType Corpus.pi free bound s (.base "Proc")) (object : isObjectPattern s = true) :
    ∃ shown, UnfoldsWithin piRepBlock (2 * ceilingOf piRepBlock (canonP piRepBlock s))
        (canonP piRepBlock s) shown ∧
      ∃ u ∈ PiPartners.rawSuccessors (shown.toPattern piBlock),
        LanguageDef.EquationSemantics.EquationEquiv base piCalc u t := by
  have ht : HasType piCalc free bound s (.base "Proc") :=
    typed.of_terms_subset (show Corpus.pi.terms ⊆ piCalc.terms by rfl)
  obtain ⟨shown, unfolds, u, move, eq⟩ :=
    PiCalculus.PrenexForm.simulation ctx ((authored_reaction _ _).mp step) ht object
  exact ⟨shown, unfolds, u, PiPartners.mem_rawSuccessors move, eq⟩

end Pi
end Mettapedia.GSLT.Compilation.RestrictionQuotientSearch
