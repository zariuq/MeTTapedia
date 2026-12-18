module

public import Mettapedia.Validation.GSLT.FormationProfileInventory
public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementInvariantSlots
public import Mettapedia.GSLT.Compilation.Correctness.FormationLawWitnesses
public import Mettapedia.GSLT.Compilation.Correctness.DependentMapReplay

/-!
# Certifying the sort and product declarations of a selected application

For a present triple, replay an actual judgment at its authored site.
For an absent triple, exclude every instantiated rule conclusion and
every visible assumption. Failure of an evidence proposal cannot certify
an absence. The resulting two tables are the inputs to the pure type
system, including the products that distinguish the extensions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.FormationProfiles

open Mettapedia.GSLT
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open ModuleGrammar (Files)
open LbnfDecode (Decode)
open LanguageDef.LF (Srt)
open LanguageDef.LFProfile (ProductRule Profile typeTypeType typeKindKind kindKindKind)
open FormationLaws.Transport (Stage Plan Arrow Certified)
open FormationLaws.Patterns.Closed (Proposal)
open Compilation.Correctness.DependentJudgments
open Mettapedia.Validation.GSLT.DependentJudgments (allowance leaf)

section Exclusion

variable (L : Language)

def misses (q : Request L.judgments) (r : Inference L.judgments) : Bool :=
  if r.conclusion.index ≠ q.goal.index then true else
    Motion.Slots.test (forward r.conclusion.values) (forward q.goal.values) (fun _ => false)

def absent (q : Request L.judgments) :=
  decide (q.goal ∉ q.assumptions) && L.instructions.all (misses L q)

theorem no_proof {q : Request L.judgments} (ok : absent L q) : ¬ Derives L q := by
  intro derived
  cases derived with
  | premise _ h => exact h
  | hypothesis _ _ _ mem =>
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1 mem
  | rule i Γ hs σ _ _ =>
    let c := (atIndex L i).conclusion
    have test := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _
      (List.get_mem L.instructions i)
    change (if c.index ≠ (c.atSub σ).index then true else
      Motion.Slots.test (forward c.values) (forward (c.atSub σ).values) (fun _ => false)) = true at test
    rw [ite_eq_right (not_not.mpr (show c.index = (c.atSub σ).index from rfl)),Call.forward_atSub] at test
    exact Bool.false_ne_true (Motion.Slots.covers (forward c.values) σ (fun _ => false) test)

end Exclusion

def use (c : Judgments.Call) : RelationReads.Use := ⟨c.head,c.args,c.args⟩

namespace Snapshot

variable (x : Snapshot)

def issuedAt (q : x.shared.Request) (i : Nat) : Bool :=
  if bound : i < x.shared.language.instructions.length then
    (proposeAt x.shared.language (allowance x.shared.language.entry) ⟨i,bound⟩ .nil [] []).any
      fun t => x.shared.check q (leaf x.shared.language t)
  else false

theorem issuedAt_sound {q : x.shared.Request} {i : Nat} (ok : x.issuedAt q i) :
    x.shared.Derives q := by
  unfold issuedAt at ok
  split at ok
  · rw [Option.any_eq_true] at ok
    obtain ⟨_,_,accepted⟩ := ok
    exact (x.shared.checked q).mp ⟨_,accepted⟩
  · contradiction

/-- Each address comes from the full ordinary clause, including its
argument tuple. The dependent reader checks that same position. -/
def fact (c : Judgments.Call) (present : Bool) :=
  (x.shared.request x.shared.empty (use c)).any fun q =>
    if present then
      x.stage.original.zipIdx.any fun (r,i) =>
        r.conclusion == c && x.issuedAt q i
    else
      FormationLaws.Patterns.Exclusion.unsupported x.stage.rules c &&
        absent x.shared.language q

def Answers (c : Judgments.Call) : Prop :=
  ∃ e log, x.shared.replay x.shared.empty (use c) e log

theorem fact_iff (formed : x.shared.Formed) {c : Judgments.Call} {present : Bool}
    (ok : x.fact c present) : x.Answers c ↔ present := by
  rw [fact,Option.any_eq_true] at ok
  obtain ⟨q,read,hit⟩ := ok
  rw [Answers,x.shared.replay_iff,read]
  cases present
  · have no := no_proof _ (Bool.and_eq_true_iff.mp hit).2
    simp [no]
  · obtain ⟨⟨_,i⟩,_,seen⟩ := List.any_eq_true.mp hit
    exact ⟨fun _ => rfl,fun _ => ⟨_,rfl,formed,x.issuedAt_sound (Bool.and_eq_true_iff.mp seen).2⟩⟩

def levels := [Srt.type,.kind]

theorem all_levels (s : Srt) : s ∈ levels := by cases s <;> simp [levels]

def tables (p : Layer) :=
  levels.all fun a => levels.all fun b =>
    x.fact (axiomAt a b) (decide (p.profile.sortAxiom a = some b)) &&
    levels.all fun c => x.fact (product ⟨a,b,c⟩) (decide (⟨a,b,c⟩ ∈ p.profile.products))

def verify (p : Layer) :=
  let L := x.shared.language
  (propose L.entry (allowance L.entry) L.declarations).isSome &&
    x.tables p

theorem exact_profile {p : Layer} (ok : x.verify p) :
    x.shared.Formed ∧
      (∀ a b, x.Answers (axiomAt a b) ↔ p.profile.sortAxiom a = some b) ∧
      ∀ t, x.Answers (product t) ↔ t ∈ p.profile.products := by
  obtain ⟨cert,checked⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_,done⟩ := Option.isSome_iff_exists.mp cert
  have formed : x.shared.Formed := accepted done
  have each (a b : Srt) := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (List.all_eq_true.mp checked a (all_levels a)) b (all_levels b))
  refine ⟨formed,fun a b => (x.fact_iff formed (each a b).1).trans decide_eq_true_iff,?_⟩
  rintro ⟨a,b,c⟩
  exact (x.fact_iff formed (List.all_eq_true.mp (each a b).2 c (all_levels c))).trans
    decide_eq_true_iff

end Snapshot

#print axioms no_proof
#print axioms Snapshot.exact_profile

open Dedukti (PTerm kindTypeType)
open Dedukti.Example (polymorphicIdentity polymorphicIdentityType)
open PureTypeCalls (types types_iff)

def typeOperatorProduct : PTerm :=
  .pi kindKindKind (.sort .type) (.sort .type)

def typeOperator : PTerm := .lam .kind (.sort .type) (.var 0)

namespace Snapshot

variable {x : Snapshot} {p : Layer}

/-- Every product formed by the sorted calculus requires a real
proof of its formation triple in the selected shared language. -/
theorem requires_product (ok : x.verify p) {Γ j rule A B}
    (proof : types p.profile Γ j) (shape : j.subject = .pi rule A B) :
    x.Answers (product rule) :=
  ((x.exact_profile ok).2.2 _).mpr (((types_iff ..).mp proof).pi_rule_mem shape)

theorem no_product (ok : x.verify p) {rule} (rejected : x.fact (product rule) false)
    (Γ : Dedukti.SortedCtx) (A B : PTerm) (s : Srt) :
    ¬ types p.profile Γ (.type (.pi rule A B) s) := by
  intro proof
  exact Bool.false_ne_true ((x.fact_iff (x.exact_profile ok).1 rejected).mp
    (requires_product ok proof rfl))

/-- The extra type-parameter rule is both necessary and sufficient for
the displayed dependent product and a correctly typed inhabitant. -/
theorem polymorphism (ok : x.verify p) :
    x.Answers (product kindTypeType) ↔
      types p.profile [] (.type polymorphicIdentityType .type) ∧
      types p.profile [] (.term polymorphicIdentity polymorphicIdentityType .type) := by
  constructor
  · intro answer
    have productAt := ((x.exact_profile ok).2.2 _).mp answer
    have ax : p.profile.sortAxiom .type = some .kind := by cases p <;> rfl
    have common : typeTypeType ∈ p.profile.products := by cases p <;> decide
    have inner : Dedukti.Derives p.profile [(.sort .type,.kind)] (.type (.var 0) .type) :=
      .ofTerm (.var rfl) ax
    have outer : Dedukti.Derives p.profile [(.var 0,.type),(.sort .type,.kind)]
        (.type (.var 1) .type) := .ofTerm (.var rfl) ax
    exact ⟨(types_iff ..).mpr (.pi (.sort ax) (.pi inner outer common) productAt),
      (types_iff ..).mpr (.lam (.sort ax) (.pi inner outer common) productAt
        (.lam inner outer common (.var rfl)))⟩
  · exact fun both => requires_product ok both.1 rfl

/-- This second query distinguishes the last two stages. -/
theorem operator (ok : x.verify p) :
    x.Answers (product kindKindKind) ↔
      types p.profile [] (.type typeOperatorProduct .kind) ∧
      types p.profile [] (.term typeOperator typeOperatorProduct .kind) := by
  constructor
  · intro answer
    have productAt := ((x.exact_profile ok).2.2 _).mp answer
    have ax : p.profile.sortAxiom .type = some .kind := by cases p <;> rfl
    exact ⟨(types_iff ..).mpr (.pi (.sort ax) (.sort ax) productAt),
      (types_iff ..).mpr (.lam (.sort ax) (.sort ax) productAt (.var rfl))⟩
  · exact fun both => requires_product ok both.1 rfl

end Snapshot

#print axioms Snapshot.requires_product
#print axioms Snapshot.no_product
#print axioms Snapshot.polymorphism
#print axioms Snapshot.operator

end Mettapedia.Validation.GSLT.FormationProfiles
