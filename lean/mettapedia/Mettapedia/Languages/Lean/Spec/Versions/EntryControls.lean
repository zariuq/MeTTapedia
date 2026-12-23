module

public import Mettapedia.Languages.Lean.Spec.Versions.CheckedEntries
public import Mettapedia.Languages.Lean.Spec.Versions.ReuseControls

/-!
# Checked entries across a body change and changes to a rule list

A body edit preserves the signature-only entry. A stored reduction
reads both definitions. A different example checks recursive computation
on Nat, reorders the rule list and tests loss of a required rule.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.EntryControls

open Store ReuseControls CheckControls

def query : Request := ⟨0,[],leaf,leaf,kind⟩
def reduce : Request := ⟨0,[],aliasTerm,original,kind⟩
def types : Inputs := ⟨[.signature `Leaf 0 kind],[]⟩
def aliasAndType : Inputs :=
  ⟨[.declaration `Alias (.defnInfo `Alias 0 kind leaf .safe),.signature `Leaf 0 kind],[]⟩
def both : Inputs := ⟨[.declaration `Alias (.defnInfo `Alias 0 kind leaf .safe),
    .declaration `Leaf (.defnInfo `Leaf 0 kind original .safe)],[]⟩

theorem captured :
    capture old [.signature `Leaf] [] = some types ∧
    capture old [.declaration `Alias,.declaration `Leaf] [] = some both ∧
    capture old [.signature `Missing] [] = none := ⟨rfl,rfl,rfl⟩

def typeEntry : Entry query :=
  ⟨types,16,by rw [search_eq]; apply Check.Res.toOption_eq_some; decide +kernel⟩

def reductionEntry : Entry reduce :=
  ⟨both,16,by rw [search_eq]; apply Check.Res.toOption_eq_some; decide +kernel⟩

theorem body_required : aliasAndType.search reduce 16 = .no := by rw [search_eq]; rfl

theorem stopped : save reduce both 0 = .out := by
  have exhausted : both.search reduce 0 = .out := by rw [search_eq]; rfl
  unfold save
  split <;> first | rfl | contradiction

theorem exact_reuse :
    typeEntry.usable old [] = true ∧ typeEntry.usable edit [] = true ∧
    reductionEntry.usable old [] = true ∧ reductionEntry.usable edit [] = false ∧
    reductionEntry.usable extra [] = true := by decide +kernel

theorem replay_after_edit : Fact edit query :=
  typeEntry.sound (Core.from_empty histories.2.1).2 exact_reuse.2.1

theorem replay_after_unrelated : Fact extra reduce :=
  reductionEntry.sound (Core.from_empty histories.2.2).2 exact_reuse.2.2.2.2

theorem larger_budget (n : Nat) :
    Conversion.ask Theory.empty [] ⟨0,.safe,[],leaf,leaf,kind⟩ (16+n) = .no :=
  Conversion.refused (n := 16) (by rw [Conversion.ask_eq]; rfl) (Nat.le_add_right _ _)

theorem no_is_not_permanent :
    Conversion.ask Theory.empty [] ⟨0,.safe,[],leaf,leaf,kind⟩ 16 = .no ∧
    Conversion.ask old [] ⟨0,.safe,[],leaf,leaf,kind⟩ 16 = .ok () := by
  rw [Conversion.ask_eq,Conversion.ask_eq]
  exact ⟨rfl,rfl⟩

theorem stop_is_not_permanent :
    Conversion.ask old [] ⟨0,.safe,[],leaf,leaf,kind⟩ 0 = .out ∧
    Conversion.ask old [] ⟨0,.safe,[],leaf,leaf,kind⟩ 16 = .ok () := by
  rw [Conversion.ask_eq,Conversion.ask_eq]
  exact ⟨rfl,rfl⟩

open HistoryControls

def natInputs : Inputs :=
  ⟨largeNat.records.map (fun ci => .declaration ci.name ci),largeNat.computations⟩

def natQuery : Request := ⟨0,[],recApp (tS tZ),tS tZ,tNat⟩

def compute : Entry natQuery :=
  ⟨natInputs,48,by rw [search_eq]; apply Check.Res.toOption_eq_some; decide +kernel⟩

def naturals := Core.result Theory.empty [.family largeNat]

theorem tables :
    compute.usable naturals largeNat.computations = true ∧
    compute.usable naturals largeNat.computations.reverse = true ∧
    compute.usable naturals (largeNat.computations.take 1) = false := by decide +kernel

theorem reordered : Fact naturals natQuery := by
  have passed : Core.replay AxiomPolicy.standard 60 Theory.empty [] [.family largeNat] = true :=
    by decide +kernel
  have table := (Core.from_empty passed).2
  have reverse : Core.Complete naturals largeNat.computations.reverse := by
    intro df
    rw [List.mem_reverse]
    exact table df
  exact compute.sound reverse tables.2.1

end Mettapedia.Languages.Lean.Spec.Revision.EntryControls
