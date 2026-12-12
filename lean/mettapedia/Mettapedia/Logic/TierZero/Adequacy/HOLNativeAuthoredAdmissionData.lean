module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeDemandFormationAbstraction
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraphIngress
import all Mettapedia.Logic.TierZero.Adequacy.HOLNativePreservationCache
import all Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraphNamedCheck
import all Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraphScopeCheck

/-! # Construction evidence for the frozen syntax banks of an authored HOL image -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeAuthoredAdmission
open Mettapedia.Languages.OpenTheory HOLNativeTermGraph HOLNativeCompleteness HOLNativeDemandFormation

theorem sideBanks (e : Interns g h) : h.scopes = g.scopes ∧ h.uses = g.uses := by
  induction e with
  | refl => exact ⟨rfl,rfl⟩
  | typeRow _ _ _ ih | termRow _ _ ih => exact ih

def frozenGraph (g : Graph) (names : Array NamedNode) : Graph := {g with named := names}

theorem frozen_ext (g : Graph) (names : Array NamedNode) : Extends g (frozenGraph g names) :=
  ⟨rfl,id,id⟩

theorem frozen_health (good : Healthy g) (names : Array NamedNode) : Healthy (frozenGraph g names) :=
  ⟨good.different,⟨good.canonical.types,good.canonical.terms⟩,fun i n r => (good.rows i n r).later (frozen_ext g names),good.prior⟩

/-- After a named primitive has constructed a canonical result, the completed
trace retains the exact prefix visible to that primitive. Later interning
can add unrelated keys. On those bigger banks the same row reuses its result. -/
def StableRow (g : Graph) (prior : Array NamedNode) (row : NamedNode) : Prop :=
  ∀ host : Graph, Extends g host → Healthy host →
    compileNamed (frozenGraph host prior) row.key = some (frozenGraph host prior,row.term)

inductive NameLog (g : Graph) : Array NamedNode → Prop where
  | empty : NameLog g #[]
  | append {prior row} : NameLog g prior → prior.findIdx? (fun n => decide (n.key = row.key)) = none →
      StableRow g prior row → NameLog g (prior.push row)

theorem NameLog.later (n : NameLog g rows) (e : Extends g h) : NameLog h rows := by
  induction n with
  | empty => exact .empty
  | append _ fresh recon ih => exact .append ih fresh (fun target et good => recon target (e.trans et) good)

open Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraph (NamePrefix validateNames frozen)

private theorem names_append {g : Graph} (a : List NamedNode) (b : List NamedNode) (p : NamePrefix g) :
    validateNames g p (a++b) = (validateNames g p a).bind (fun s => validateNames g s b) := by
  induction a generalizing p with
  | nil => rfl
  | cons n ns ih =>
    simp only [List.cons_append,validateNames]
    cases NamePrefix.step g p n <;> simp [ih]

private theorem validates {g : Graph} (good : Healthy g) (log : NameLog g rows) :
    ∃ p, validateNames g (NamePrefix.start g) rows.toList = some p ∧ NamePrefix.rows p = rows := by
  induction log with
  | empty => exact ⟨_,rfl,rfl⟩
  | @append prior row _ fresh stable ih =>
    obtain ⟨p,ran,bank⟩ := ih
    have freeze : compileNamed (frozen g (NamePrefix.rows p)) row.key = some (frozen g (NamePrefix.rows p),row.term) := by
      rw [bank]; exact stable g (.refl _) good
    have written : pushNamed (frozen g (NamePrefix.rows p)) row.key =
        some (frozen g (prior.push row),prior.size) := by
      obtain ⟨key,id⟩ := row
      simp only [pushNamed,freeze,bind,Option.bind_some,pure]
      rw [bank]
      simp [putNamed,frozen,internBy,fresh]
    rw [Array.toList_push,names_append,ran]
    simp only [Option.bind_some,validateNames]
    have next : ∀ opt, NamePrefix.step g p row = opt →
        ∃ q, opt = some q ∧ NamePrefix.rows q = prior.push row := by
      intro opt edge
      unfold NamePrefix.step at edge
      dsimp only at edge
      split at edge
      · rename_i missing
        rw [written] at missing; contradiction
      · rename_i after idx read
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (written.symm.trans read))
        simp [frozen,bank] at edge
        exact ⟨_,edge.symm,rfl⟩
    obtain ⟨q,ok,rows⟩ := next _ rfl
    exact ⟨q,by simp [ok],rows⟩

theorem check_names (good : Healthy g) (log : NameLog g g.named) : checkNamed g = true := by
  obtain ⟨p,ran,bank⟩ := validates good log
  simp [checkNamed,ran,bank]

structure Formation (g : Graph) : Prop where
  checked : (checkTerms g).isSome = true
  named : NameLog g g.named
  scopes : g.scopes = #[]
  uses : g.uses = #[]

theorem Formation.empty (b : Builtins) (sep : b.fnOp ≠ b.boolOp) : Formation {ops := b} :=
  ⟨by simp [checkTerms,checkTypeKeys,sep,SummaryChecker.plainRun],.empty,rfl,rfl⟩

theorem Formation.interns (old : Formation g) (e : Interns g h) (good : Healthy h)
    (fresh : ∀ i, g.terms.size ≤ i → i < h.terms.size → Scoped h i) : Formation h := by
  obtain ⟨s,input⟩ := Option.isSome_iff_exists.mp old.checked
  obtain ⟨out,run⟩ := suffix_checked input e good fresh
  exact ⟨by simp [run],e.names ▸ old.named.later e.grows,(sideBanks e).1.trans old.scopes,(sideBanks e).2.trans old.uses⟩

open private plainRun_later cold_data from Mettapedia.Logic.TierZero.Adequacy.HOLNativePreservationCache

private theorem named_only_check (ok : checkTerms g = some s) (h : Graph) (sameOps : h.ops = g.ops)
    (tys : h.types = g.types) (terms : h.terms = g.terms) : checkTerms h = some s := by
  obtain ⟨keys,prefixRun,size⟩ := cold_data ok
  have e : Extends g h := ⟨sameOps.symm,fun r => tys ▸ r,fun r => terms ▸ r⟩
  have newRun := plainRun_later e _ prefixRun
  have keys' : checkTypeKeys h = true := by simpa [checkTypeKeys,sameOps,tys] using keys
  have distinct := (checkTerms_spec ok).1.terms
  simp [checkTerms,keys',terms,distinct,newRun,size]

theorem Formation.putName (old : Formation g) (key : NamedKey) (id : Id)
    (stable : StableRow g g.named ⟨key,id⟩) : Formation (putNamed g key id).1 := by
  let row : NamedNode := ⟨key,id⟩
  suffices names : NameLog g (internBy NamedNode.key g.named row).1 by
    have e : Extends g (putNamed g key id).1 := ⟨rfl,fun x => x,fun x => x⟩
    obtain ⟨s,ok⟩ := Option.isSome_iff_exists.mp old.checked
    exact ⟨Option.isSome_iff_exists.mpr ⟨_,named_only_check ok _ rfl rfl rfl⟩,names.later e,old.scopes,old.uses⟩
  unfold internBy
  split
  · exact old.named
  · exact .append old.named (by assumption) stable

open Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraph (ScopePrefix.root scopeRows)

theorem Formation.admitted (old : Formation g) (health : Healthy g) : (admitSyntax g).isSome = true := by
  obtain ⟨s,ok⟩ := Option.isSome_iff_exists.mp old.checked
  have uses : checkUses g s = true := by simp [checkUses,old.scopes,old.uses,scopeRows]
  exact Option.isSome_iff_exists.mpr ⟨s,(admitSyntax_iff ..).2 ⟨ok,check_names health old.named,uses⟩⟩

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeAuthoredAdmission
