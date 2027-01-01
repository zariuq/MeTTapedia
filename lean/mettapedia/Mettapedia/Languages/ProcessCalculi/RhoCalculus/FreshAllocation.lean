module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.ChannelSeparation
public import Mettapedia.Data.FreshString
public import Mettapedia.OSLF.MeTTaIL.ContextualStep

/-! # A fresh-name configuration theory over the authored ρ language

The world records reserved atoms, including the initial public support.
Allocation opens a binder and extends this world. Private atoms are handles:
an observer is admitted with an explicit support. The deterministic choice
of representative supplies symbolic freshness, independently of entropy.
-/


@[expose] public section

set_option maxRecDepth 16384

namespace Mettapedia.Languages.ProcessCalculi.RhoCalculus.FreshAllocation

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
open Mettapedia.OSLF.MeTTaIL.Syntax Mettapedia.OSLF.MeTTaIL.Engine
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

#module_tree "../../../../artifacts/oslf-languages/RhoWithNew.module" as Authored

def language : LanguageDef.Source := module_language_view% Authored.language.toOption

theorem valid : language.validate = [] := by decide_cbv

def emptyWorld : Pattern := .apply "World0" []
def reserve (world : Pattern) (atom : String) : Pattern := .apply "WorldExtend" [world, .fvar atom]
def config (world process : Pattern) : Pattern := .apply "Config" [world, process]
def restrict (body : Pattern) : Pattern := .apply "PNew" [.lambda none body]

def support? : Pattern → Option (Finset String)
  | .apply "World0" [] => some ∅
  | .apply "WorldExtend" [world, .fvar atom] => do
    let held ← support? world
    if atom ∈ held then none else some (insert atom held)
  | _ => none

def ofNames : List String → Pattern
  | [] => emptyWorld
  | a :: rest => reserve (ofNames rest) a

private theorem read_names {names : List String} (distinct : names.Nodup) :
    support? (ofNames names) = some names.toFinset := by
  induction names with
  | nil => rfl
  | cons a rest ih =>
    obtain ⟨absent, tail⟩ := List.nodup_cons.mp distinct
    simp [ofNames, reserve, support?, ih tail, absent]

/-- Reserve the free handles of the entire composed process and any
additional handles the surrounding environment already holds. -/
def initialWorld (publicAtoms : List String) (process : Pattern) : Pattern :=
  ofNames (publicAtoms ++ process.freeFvarNames).dedup

theorem initial_support (publicAtoms : List String) (process : Pattern) :
    support? (initialWorld publicAtoms process) =
      some (publicAtoms.toFinset ∪ process.freeFvarNames.toFinset) := by
  unfold initialWorld
  rw [read_names (List.nodup_dedup _)]
  congr 1
  ext a
  simp

def allocator : RelationEnv where
  tuples
    | "FreshAtom", [world, _] =>
      match support? world with
      | none => []
      | some reserved => [[world, .fvar (Mettapedia.FreshString.fresh reserved)]]
    | _, _ => []

theorem allocation_fresh {world : Pattern} {reserved : Finset String} (known : support? world = some reserved)
    (request : Pattern) :
    let atom := Mettapedia.FreshString.fresh reserved
    allocator.tuples "FreshAtom" [world, request] = [[world, .fvar atom]] ∧
      atom ∉ reserved ∧ support? (reserve world atom) = some (insert atom reserved) := by
  have fresh := Mettapedia.FreshString.fresh_not_mem reserved
  simp [allocator, known, reserve, support?, fresh]

/-- Every alternative fresh choice differs from the executable choice by a
permutation fixing each reserved atom. -/
theorem choice_up_to_renaming (reserved : Finset String) {alternative : String}
    (fresh : alternative ∉ reserved) :
    ∃ rename : Equiv.Perm String, rename (Mettapedia.FreshString.fresh reserved) = alternative ∧
      ∀ atom ∈ reserved, rename atom = atom := by
  refine ⟨Equiv.swap (Mettapedia.FreshString.fresh reserved) alternative, Equiv.swap_apply_left .., ?_⟩
  intro atom held
  exact Equiv.swap_apply_of_ne_of_ne
    (fun eq => Mettapedia.FreshString.fresh_not_mem reserved (eq ▸ held)) (fun eq => fresh (eq ▸ held))

/-- A name expression may mention only atoms the observer holds. -/
def Authorized (held : Finset String) (term : Pattern) : Prop :=
  ∀ atom, 0 < Reduction.nameCount [atom] term → atom ∈ held

theorem cannot_quote_allocated {held reserved : Finset String} (included : held ⊆ reserved)
    {expression : Pattern} (admitted : Authorized held expression) :
    ¬ StructuralCongruence expression (.fvar (Mettapedia.FreshString.fresh reserved)) := by
  intro congruent
  let atom := Mettapedia.FreshString.fresh reserved
  have count := Reduction.nameCount_SC [atom] congruent
  have occurs : 0 < Reduction.nameCount [atom] expression := by
    rw [count]
    simp [Reduction.nameCount, atom]
  exact Mettapedia.FreshString.fresh_not_mem reserved (included (admitted atom occurs))

theorem fresh_after_composition (publicAtoms : List String) (process : Pattern) :
    let held := publicAtoms.toFinset ∪ process.freeFvarNames.toFinset
    let a := Mettapedia.FreshString.fresh held
    allocator.tuples "FreshAtom" [initialWorld publicAtoms process, .fvar "output"] =
      [[initialWorld publicAtoms process, .fvar a]] ∧
      a ∉ publicAtoms ∧ a ∉ process.freeFvarNames := by
  obtain ⟨answer, fresh, _⟩ := allocation_fresh (initial_support publicAtoms process) (.fvar "output")
  exact ⟨answer, fun h => fresh (Finset.mem_union_left _ (List.mem_toFinset.mpr h)),
    fun h => fresh (Finset.mem_union_right _ (List.mem_toFinset.mpr h))⟩

/-- Disclosure permits even a quote/drop expression to denote the same atom. -/
theorem after_disclosure {held : Finset String} {atom : String} (haveAtom : atom ∈ held) :
    let spelling : Pattern := .apply "NQuote" [.apply "PDrop" [.fvar atom]]
    Authorized held spelling ∧ StructuralCongruence spelling (.fvar atom) := by
  refine ⟨?_, .quote_drop _⟩
  intro a occurs
  by_cases same : atom = a
  · simpa [← same] using haveAtom
  · simp [Reduction.nameCount, same] at occurs

def useChannel (channel : Pattern) : Pattern := .apply "PDrop" [channel]

/-- The authored restriction opens its body at the fresh channel. -/
theorem root_replay :
    let atom := Mettapedia.FreshString.fresh ∅
    config (reserve emptyWorld atom) (useChannel (.fvar atom)) ∈
      rewriteStepWithPremisesUsing allocator language
        (config emptyWorld (restrict (useChannel (.bvar 0)))) := by decide_cbv

/-- A sibling process survives allocation in the active parallel frame. -/
theorem parallel_replay :
    let atom := Mettapedia.FreshString.fresh ∅
    let other : Pattern := .apply "PZero" []
    config (reserve emptyWorld atom) (.collection .hashBag [useChannel (.fvar atom), other] none) ∈
      rewriteStepWithPremisesUsing allocator language (config emptyWorld
        (.collection .hashBag [restrict (useChannel (.bvar 0)), other] none)) := by decide_cbv

def communicatingPair (channel : Pattern) : Pattern :=
  let zero := Pattern.apply "PZero" []
  .collection .hashBag [.apply "PInput" [channel, .lambda none zero],
    .apply "POutput" [channel, zero]] none

open Mettapedia.OSLF.MeTTaIL.ContextualStep in
/-- Allocate once, then run the inherited ρ COMM on that channel. Both
judgments concern the elaboration of the imported authored module. -/
theorem allocated_pair_communicates :
    let atom := Mettapedia.FreshString.fresh ∅
    let after := reserve emptyWorld atom
    let start := config emptyWorld (restrict (communicatingPair (.bvar 0)))
    let opened := config after (communicatingPair (.fvar atom))
    let final := config after (.collection .hashBag [.apply "PZero" []] none)
    StepAt (engineBasePremises allocator) language 1 start opened ∧
      StepAt (engineBasePremises allocator) language 2 opened final := by
  constructor <;> apply mem_rewriteAt_iff_stepAt.mp <;> decide_cbv

end Mettapedia.Languages.ProcessCalculi.RhoCalculus.FreshAllocation
