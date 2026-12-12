module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedExportRunFutures
public import Mettapedia.OSLF.Syntax.ContextualReindexSupport

/-! # Check only the permission policies selected by this word
A registered policy names the finite set of literal scope numbers it can
observe. Fixing such a number during comparison does not prevent either
execution from allocating it. An unregistered policy declines the
certificate only if the word actually uses it. No permission to execute a
guest operation follows from failure or success of registration alone. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpening.Export.Single
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open ContextualFamily
open Activation (Names decl key)
open ScopedEncoding (Scope)
variable {S : Signature} {L C O I : Type} {locals : L → MetaArity S} {captures : C → MetaArity S}
variable {outer : O → Scope (Ext S (decl locals captures))}
local notation "D" => decl locals captures
local notation "R" => ScopedOccurrences.Roots (S:=Ext S (decl locals captures)) outer
local notation "W" => ScopedTransfers.Schedules.World S (decl locals captures) outer (I × Nat)

private theorem image_mem (π : Equiv.Perm Nat) {Γ : Ctx S} {s : S.Srt} (t : Term (Ext S D) Γ s) (x : Names L C)
    (appears : x ∈ support (instantiate (action π) t)) : ∃ v ∈ support t, mapKey π v=x := by
  apply bounded_instantiate (fun v => ∃ k ∈ support t, mapKey π k=v) (action π) t _ x appears
  intro v mem y hy
  rw [action,support_reindex] at hy
  exact ⟨v,mem,(List.mem_singleton.mp hy).symm⟩

theorem literal (π : Equiv.Perm Nat) (n : Nat) (l : L) (fixed : π n=n) {Γ : Ctx S} {s : S.Srt}
    (t : Term (Ext S D) Γ s) :
    key n l ∈ support (instantiate (action π) t) ↔ key n l ∈ support t := by
  have one (q : Equiv.Perm Nat) (fix_ : q n=n) (v : Term (Ext S D) Γ s)
      (h : key n l ∈ support (instantiate (action q) v)) : key n l ∈ support v := by
    obtain ⟨old,mem,img⟩ := image_mem q v _ h
    cases old with
    | inr _ => cases img
    | inl t =>
      obtain ⟨s',l'⟩ := t
      obtain ⟨scope,name⟩ := Mettapedia.Logic.LP.ScopedVar.mk.inj (Sum.inl.inj img)
      change q s'=n at scope
      change l'=l at name
      exact (show key s' l' = key (C:=C) n l by rw [q.injective (scope.trans fix_.symm),name]) ▸ mem
  constructor
  · exact one π fixed t
  · intro h
    have fixInv : π.symm n=n := by rw [← π.injective.eq_iff,Equiv.apply_symm_apply,fixed]
    exact one π.symm fixInv _ (by rwa [inverse])

variable (P : Catalogue locals captures O I)
structure Licence {l : L} (p : Recipe locals captures O l) where
  fixed : Finset Nat
  respects : ∀ π, NameAlignment.Fixes π fixed → NaturalAt π p

abbrev Registry := (i : I) → Option (Licence (P.recipe i))

def required (policies : Registry P) : List (I × Nat) → Option (Finset Nat)
  | [] => some ∅
  | z::zs => do
    let admitted ← policies z.1
    let more ← required policies zs
    return admitted.fixed ∪ more

theorem included (policies : Registry P) (w : List (I × Nat)) {F : Finset Nat} (ok : required P policies w=some F)
    (π : Equiv.Perm Nat) (fix_ : NameAlignment.Fixes π F) : ∀ z ∈ w, NaturalAt π (P.recipe z.1) := by
  induction w generalizing F with
  | nil => simp
  | cons z zs ih =>
    obtain ⟨lic,_,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨more,tail,eq⟩ := Option.bind_eq_some_iff.mp rest
    have fg : lic.fixed ∪ more=F := Option.some.inj eq
    subst F
    intro item member
    rcases List.mem_cons.mp member with rfl|mem
    · exact lic.respects π (fun n used => fix_ n (Finset.mem_union_left _ used))
    · exact ih tail (fun n used => fix_ n (Finset.mem_union_right _ used)) _ mem

variable [DecidableEq S.Srt] [DecidableEq L] [DecidableEq C] [DecidableEq O] [DecidableEq I]
def check (policies : Registry P) (r : R) (F : Finset Nat) (a b : List (I × Nat)) (swaps : List Nat) := do
  let rigid ← required P policies b
  verify P r F a b swaps rigid

theorem checked (policies : Registry P) (r : R) (F : Finset Nat) (coverage : Ledger.Covers F r)
    {a b moves swaps} (ok : check P policies r F a b swaps=some moves) :
    let run_ := JointRound.run (ScopedTransfers.Schedules.step (original P)) (⟨r,[]⟩ : W)
    (run_ a).isSome=(run_ b).isSome ∧
    ∀ last, run_ a=some last → ∃ out, run_ b=some out ∧ out.roots=roots (NameAlignment.perm moves) last.roots ∧
      (visible P out).2.Perm ((visible P last).2.map (event P (NameAlignment.perm moves))) := by
  obtain ⟨rigid,req,plan⟩ := Option.bind_eq_some_iff.mp ok
  have fix_ := (evidence P r F plan).2.2.1
  have lawful := included P policies b req (NameAlignment.perm moves) (fun n h => fix_ n (Finset.mem_union_right _ h))
  exact ⟨readiness P r F coverage plan lawful,fun _ issued => verified P r F coverage plan lawful issued⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpening.Export.Single
