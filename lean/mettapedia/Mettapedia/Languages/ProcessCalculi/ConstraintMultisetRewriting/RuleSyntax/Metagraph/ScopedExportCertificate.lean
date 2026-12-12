module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedExportOriginal
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedExportGuards
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.NameAlignment

/-! # Check original mixed producer/consumer schedules
The input is two concrete event/scope words, a sequence of adjacent
exchanges and a protected entry interface. The permutation is obtained
from the actual labels after those exchanges, not from either final store.
A negative certificate verdict is not a guest refusal. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpening.Export.Single
open Mettapedia.OSLF.Binding
open Activation (View PublicEvent decl key)
open ScopedEncoding (Scope)
variable {S : Signature} {L C O I : Type} {locals : L → MetaArity S} {captures : C → MetaArity S}
variable {outer : O → Scope (Ext S (decl locals captures))}
local notation "D" => decl locals captures
local notation "R" => ScopedOccurrences.Roots (S:=Ext S (decl locals captures)) outer
local notation "W" => ScopedTransfers.Schedules.World S (decl locals captures) outer (I × Nat)
variable (P : Catalogue locals captures O I)
variable [DecidableEq S.Srt] [DecidableEq L] [DecidableEq C] [DecidableEq O] [DecidableEq I]

def verify (r : R) (F : Finset Nat) (source target : List (I × Nat)) (swaps : List Nat) (rigid : Finset Nat := ∅) := do
  if !(permitted P F source && permitted P F target) then none else
    let sorted ← PrefixExchange.liveCertificate (Activation.readStep (indexed P)) (Activation.certify (indexed P))
      (r,[]) source swaps
    if sorted.map Prod.fst != target.map Prod.fst then none else
      NameAlignment.align (F ∪ rigid) (sorted.map Prod.snd) (target.map Prod.snd)

omit [DecidableEq I] in
private theorem paired (π : Equiv.Perm Nat) (u v : List (I × Nat)) (labels : u.map Prod.fst=v.map Prod.fst)
    (names : (u.map Prod.snd).map π = v.map Prod.snd) : u.map (tag π) = v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons a rest ih =>
    cases v with
    | nil => cases labels
    | cons b tail =>
      obtain ⟨hl,ls⟩ := List.cons.inj labels
      obtain ⟨hn,ns⟩ := List.cons.inj names
      exact congrArg₂ List.cons (Prod.ext hl hn) (ih tail ls ns)

theorem evidence (r : R) (F : Finset Nat) {a b moves swaps rigid}
    (ok : verify P r F a b swaps rigid=some moves) :
    permitted P F a=true ∧ permitted P F b=true ∧ NameAlignment.Fixes (NameAlignment.perm moves) (F ∪ rigid) ∧
    ∃ ordered, PrefixExchange.liveCertificate (Activation.readStep (indexed P)) (Activation.certify (indexed P))
      (r,[]) a swaps=some ordered ∧ ordered.map (tag (NameAlignment.perm moves))=b := by
  unfold verify at ok
  split at ok
  · cases ok
  · rename_i h
    obtain ⟨s,t⟩ : permitted P F a=true ∧ permitted P F b=true := by simpa using h
    obtain ⟨ordered,found,aligned⟩ := Option.bind_eq_some_iff.mp ok
    split at aligned
    · cases aligned
    · rename_i labels
      obtain ⟨scopes,fixes⟩ := NameAlignment.sound (F ∪ rigid) _ _ aligned
      exact ⟨s,t,fixes,ordered,found,paired _ _ _ (by simpa using labels) scopes⟩

/-- Both words run the original, value-authorized matcher and publisher.
Even the target uses its own original rules, not an instrumented evaluator.
Effects visible in chronological order are outside the exchange observer. -/
theorem verified (r : R) (F : Finset Nat) (world : Ledger.Covers F r)
    {a b moves swaps rigid} (ok : verify P r F a b swaps rigid=some moves)
    (law : ∀ z ∈ b, NaturalAt (NameAlignment.perm moves) (P.recipe z.1))
    {last : W} (ran : JointRound.run (ScopedTransfers.Schedules.step (original P)) ⟨r,[]⟩ a = some last) :
    ∃ out, JointRound.run (ScopedTransfers.Schedules.step (original P)) ⟨r,[]⟩ b = some out ∧
      out.roots = roots (NameAlignment.perm moves) last.roots ∧
      (visible P out).2.Perm ((visible P last).2.map (event P (NameAlignment.perm moves))) := by
  obtain ⟨f,g,fixes,ordered,swapped,pair⟩ := evidence P r F ok
  let π := NameAlignment.perm moves
  have actual := word P (⟨r,[]⟩ : W) F a world f
  rw [ran,Option.map_some] at actual
  rw [PrefixExchange.live_certificate_eq] at swapped
  have way := (PrefixExchange.certificate_exact ..).mp ⟨_,swapped⟩
  have same := PrefixExchange.class_preserves (Activation.licence (indexed P)) (Set.mem_univ _) way
  change some (visible P last) = JointRound.run _ (r,[]) a at actual
  rw [← actual] at same
  cases mid : JointRound.run (Activation.readStep (indexed P)) (r,[]) ordered with
  | none => simp [mid] at same
  | some v =>
    have o : Activation.observation (indexed P) (visible P last)=Activation.observation (indexed P) v := by
      simpa only [mid,Option.map_some,Option.some.injEq] using same
    have hist := Multiset.coe_eq_coe.mp (Prod.mk.inj o).2
    have eqR : last.roots = v.1 := (Prod.mk.inj o).1
    have replay := reached P π (outer:=outer) (r,[]) ordered
    have entry : view P π (r,[]) = (r,[]) := Prod.ext (Ledger.initial_fixed r world π (fun n mem => fixes n (Finset.mem_union_left _ mem))) rfl
    rw [entry,pair,mid,Option.map_some] at replay
    have guest := (unchanged_word P π b (r,[]) law).symm.trans replay
    have target := word P (⟨r,[]⟩ : W) F b world g
    obtain ⟨out,run_,eq⟩ := Option.map_eq_some_iff.mp (target.trans guest)
    exact ⟨out,run_,(Prod.mk.inj eq).1.trans (congrArg (roots π) eqR.symm),
      (List.Perm.of_eq (Prod.mk.inj eq).2).trans (hist.symm.map (event P π))⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpening.Export.Single
