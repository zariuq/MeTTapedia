module

public import Mettapedia.Machines.PairResults
public import Mettapedia.Languages.Megalodon.ConversionEvidence

/-!
# Unordered conversion questions in Megalodon

The result of conversion can be used in reverse for both successful
and negative decisions. The interpretation fixes a definition trie
and a term dictionary over a lifetime. Missing data, capacity limits
and other interruptions yield neither sort of entry.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.PairResults.Megalodon

open Mettapedia.Logic.TierZero
open Mettapedia.Logic.TierZero.ComputedConversion
open Mettapedia.Logic.PolymorphicBetaEtaConfluence
open Mettapedia.Languages.Megalodon.RuleModuleBindings (Tm MBool)
open Mettapedia.Languages.Megalodon.RuleModuleLazyConv
open Mettapedia.Languages.Megalodon.RuleModuleLazyConvComplete
open Mettapedia.Languages.Megalodon.KernelExactAdmission
open Mettapedia.Languages.Megalodon.PlainConversion
open Mettapedia.Languages.Megalodon.ConvLazyDefAcyclic
open Mettapedia.Languages.Megalodon.ConversionEvidence

variable {env : TermEnv} {ts : TpList} {a b : Tm}

structure Domain (env : TermEnv) (ts : TpList) (a b : Tm) : Prop where
  envOK : WellTypedEnv env
  finite : DefAcyclic env.tt
  left : tmBindClosed a = true
  right : tmBindClosed b = true
  pair : SameTypedPair env ts a b

def Proof (env : TermEnv) (a b : Tm) :=
  ∃ (proof : List (Node (conversion (megalodonComp (defsOfTermTrie env.tt))))) (root : Kid),
    check [] proof root (erase a, erase b) = true

namespace Domain

variable (ctx : Domain env ts a b)
include ctx

theorem swap : Domain env ts b a where
  envOK := ctx.envOK
  finite := ctx.finite
  left := ctx.right
  right := ctx.left
  pair := by
    cases ctx.pair with
    | plain x y => exact .plain y x
    | genProp x y => exact .genProp y x

theorem total : ∃ bit, ConvLazy env.tt a b bit := by
  cases ctx.pair with
  | plain x y =>
    exact convLazy_total_plain_defAcyclic ctx.envOK ctx.finite ctx.left ctx.right x y
  | genProp x y =>
    exact convLazy_total_genProp_defAcyclic ctx.envOK ctx.finite ctx.left ctx.right x y

theorem yes : ConvLazy env.tt a b .t ↔ Proof env a b := by
  cases ctx.pair with
  | plain x y =>
    exact convLazy_iff_tier0_proof_plain ctx.envOK ctx.finite ctx.left ctx.right x y
  | genProp x y =>
    exact convLazy_iff_tier0_proof_genProp ctx.envOK ctx.finite ctx.left ctx.right x y

theorem no : ConvLazy env.tt a b .f ↔ ¬ Proof env a b := by
  constructor
  · exact convLazy_false_no_tier0_proof ctx.envOK ctx.finite ctx.left ctx.right ctx.pair
  · intro refute
    obtain ⟨r,h⟩ := ctx.total
    cases r with
    | t => exact absurd (ctx.yes.mp h) refute
    | f => exact h

theorem exact_result (r : MBool) :
    ConvLazy env.tt a b r ↔ (r = .t ↔ Proof env a b) := by
  cases r with
  | t => simpa only [iff_true,true_iff] using ctx.yes
  | f => simpa using ctx.no

omit ctx in
theorem evidence_symm (env : TermEnv) (a b : Tm) : Proof env a b ↔ Proof env b a := by
  unfold Proof
  rw [check_iff_eqvGen (C := megalodonComp (defsOfTermTrie env.tt)),
      check_iff_eqvGen (C := megalodonComp (defsOfTermTrie env.tt))]
  exact ⟨fun h => .symm _ _ h,fun h => .symm _ _ h⟩

theorem exchange (r : MBool) : ConvLazy env.tt a b r ↔ ConvLazy env.tt b a r := by
  rw [ctx.exact_result,ctx.swap.exact_result,evidence_symm]

theorem unique {r s : MBool} (left : ConvLazy env.tt a b r) (right : ConvLazy env.tt b a s) :
    r = s := by
  have eq := ((ctx.exact_result r).mp left).trans
    ((ctx.exact_result s).mp ((ctx.exchange s).mpr right)).symm
  cases r <;> cases s <;> simp_all

end Domain

variable {C : Type} (theory : C → TermEnv) (term : C → Nat → Tm)

/-- A pair may have been established under any legitimate typing context.
No local typing result is stored as a conversion bit. -/
def Licensed (q : Request C) (r : MBool) : Prop :=
  (∃ ts, Domain (theory q.context) ts (term q.context q.left) (term q.context q.right)) ∧
  ConvLazy (theory q.context).tt (term q.context q.left) (term q.context q.right) r

theorem reversible : Reversible (Licensed theory term) id := by
  rintro q _ bit ⟨⟨ts,ctx⟩,done⟩
  exact ⟨⟨ts,ctx.swap⟩,(ctx.exchange bit).mp done⟩

theorem fetched [DecidableEq C] {e : Entry C MBool}
    (stored : Licensed theory term e.origin e.answer) {q : Request C} {bit : MBool}
    (hit : fetch id e q = some bit) :
    ConvLazy (theory q.context).tt (term q.context q.left) (term q.context q.right) bit ∧
    (bit = .t ↔ Proof (theory q.context) (term q.context q.left) (term q.context q.right)) ∧
    (bit = .f ↔ ¬ Proof (theory q.context) (term q.context q.left) (term q.context q.right)) := by
  obtain ⟨⟨ts,ctx⟩,done⟩ :=
    (precise _ _).mpr (reversible theory term) e stored q bit hit
  have eq := (ctx.exact_result bit).mp done
  refine ⟨done,eq,?_⟩
  rw [← eq]
  cases bit <;> simp

end Mettapedia.Machines.PairResults.Megalodon
