module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ReferenceSpecification.PatternAnswers
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Contextual

/-!
# The canonical firing of the calculus, read through erasure

A firing of the calculus at declaration frames (`RuleSyntax.Contextual`) extends the state's frame
`F` by the rule's own declarations `N`: the extended frame declares `F`'s names and `N`'s, and the
canonical opening sends each of the rule's unknowns to its own new name. The reference
specification keeps the same split in its unknowns: frame variables and a firing's locals. Read
through a key map that sends `F`'s names to frame variables and `N`'s to locals (`extendKey`),
the weakening and the canonical opening change no erasure (`erase_weakenNames`,
`erase_canonicalOpening`): the state's labels and the rule's terms, read at the extended frame,
erase as the specification writes them. So the store of a canonical firing (`firingStore`: each
opened take and read pattern with the label it selects, then the opened tells) erases to the
specification's equations of the firing (`eraseStore_firingStore`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ReferenceSpecification

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open TCalcSpec.HigherOrder
open Interface.Frames (Frame)
open RuleSyntax (Contextual.extend Contextual.weakenNames Contextual.canonicalOpening)

/-! ## Instantiating by generators changes no erasure -/

section Generators

variable {V W : Type} {source : V → MetaArity tcalcSignature} {target : W → MetaArity tcalcSignature}

/-- The solution that gives no unknown a value. -/
def emptySolution : HOSolution := fun _ => none

/-- Writing an erasure out under the empty solution leaves it as it is. -/
theorem hoSW_empty_erase (key : V → TCalcSpec.VarKey) {Γ : Ctx tcalcSignature} {s : Unit}
    (t : Term (signature tcalcSignature source) Γ s) :
    hoSW emptySolution Γ.length (erase key t) = erase key t := by
  have through := erase_instantiate_of_stands (keySource := key) (keyTarget := key)
    (generator source) emptySolution t (fun v _ =>
      stands_of_unknown v (selfArgs (T := signature tcalcSignature source) (source v).1) rfl
        (eraseArgs_selfArgs key (source v).1))
  rw [instantiate_identity] at through
  exact through.symm

/-- **Instantiating each metavariable by a metavariable of the target applied to its parameters
is reading it under another key**: where the empty solution's unknown `key v` stands for `σ v`
under the target's keys, the instance erases as the term does. -/
theorem erase_instantiate_generators (key : V → TCalcSpec.VarKey)
    (keyTarget : W → TCalcSpec.VarKey) (σ : Assignment source target)
    (stands : ∀ v, Stands keyTarget emptySolution (key v) (σ v))
    {Γ : Ctx tcalcSignature} {s : Unit} (t : Term (signature tcalcSignature source) Γ s) :
    erase keyTarget (instantiate σ t) = erase key t := by
  rw [erase_instantiate_of_stands σ emptySolution t (fun v _ => stands v), hoSW_empty_erase]

end Generators

/-! ## The extended frame and its keys -/

section Extended

variable (F N : Frame tcalcSignature) (keyF : F.Names → TCalcSpec.VarKey)
  (keyN : N.Names → TCalcSpec.VarKey)

/-- **The key map of the extended frame**: the state's names through `keyF`, the rule's through
`keyN`. -/
def extendKey : (Contextual.extend tcalcSignature F N).Names → TCalcSpec.VarKey :=
  Sum.elim keyF keyN

variable {F N keyF keyN}

theorem extendKey_injective (injectiveF : Function.Injective keyF)
    (injectiveN : Function.Injective keyN) (apart : ∀ i j, keyF i ≠ keyN j) :
    Function.Injective (extendKey F N keyF keyN) := by
  rintro (i | j) (i' | j') same
  · exact congrArg Sum.inl (injectiveF same)
  · exact absurd same (apart i j')
  · exact absurd same.symm (apart i' j)
  · exact congrArg Sum.inr (injectiveN same)

/-- **The weakening changes no erasure**: the state's terms read at the extended frame erase as
they did. -/
theorem erase_weakenNames {Γ : Ctx tcalcSignature} {s : Unit}
    (t : Term (signature tcalcSignature F.arity) Γ s) :
    erase (extendKey F N keyF keyN) (instantiate (Contextual.weakenNames tcalcSignature F N) t) =
      erase keyF t :=
  erase_instantiate_generators keyF (extendKey F N keyF keyN) _
    (fun v => stands_of_unknown (Sum.inl v)
      (selfArgs (T := signature tcalcSignature (Contextual.extend tcalcSignature F N).arity)
        (F.arity v).1) rfl (eraseArgs_selfArgs _ (F.arity v).1)) t

/-- **The canonical opening changes no erasure**: the rule's terms opened at the extended frame
erase as they did. -/
theorem erase_canonicalOpening {Γ : Ctx tcalcSignature} {s : Unit}
    (t : Term (signature tcalcSignature N.arity) Γ s) :
    erase (extendKey F N keyF keyN)
        (instantiate (Contextual.canonicalOpening tcalcSignature F N) t) =
      erase keyN t :=
  erase_instantiate_generators keyN (extendKey F N keyF keyN) _
    (fun v => stands_of_unknown (Sum.inr v)
      (selfArgs (T := signature tcalcSignature (Contextual.extend tcalcSignature F N).arity)
        (N.arity v).1) rfl (eraseArgs_selfArgs _ (N.arity v).1)) t

end Extended

/-! ## The information of a canonical firing, erased -/

section Information

variable {F N : Frame tcalcSignature} {keyF : F.Names → TCalcSpec.VarKey}
  {keyN : N.Names → TCalcSpec.VarKey} {O : Type}

/-- Closed terms of a frame. -/
abbrev Closed (G : Frame tcalcSignature) : Type := Term (signature tcalcSignature G.arity) [] ()

/-- **The store of a canonical firing**: each take and read pattern opened at the extended frame,
with the label of the occurrence it selects read there, then the opened tells. -/
def firingStore (takes reads : List (Closed N)) (tells : List (Closed N × Closed N))
    (label : O → Closed F) (taken readIds : List O) :
    List (Closed (Contextual.extend tcalcSignature F N) ×
      Closed (Contextual.extend tcalcSignature F N)) :=
  takes.zipWith (fun p o => (instantiate (Contextual.canonicalOpening tcalcSignature F N) p,
      instantiate (Contextual.weakenNames tcalcSignature F N) (label o))) taken ++
    reads.zipWith (fun p o => (instantiate (Contextual.canonicalOpening tcalcSignature F N) p,
      instantiate (Contextual.weakenNames tcalcSignature F N) (label o))) readIds ++
    tells.map fun e => (instantiate (Contextual.canonicalOpening tcalcSignature F N) e.1,
      instantiate (Contextual.canonicalOpening tcalcSignature F N) e.2)

/-- **The store of a canonical firing erases to the specification's equations of the firing**:
each take and read pattern with the label it selects, then the told equations, as the rule and the
state write them. -/
theorem eraseStore_firingStore (takes reads : List (Closed N)) (tells : List (Closed N × Closed N))
    (label : O → Closed F) (taken readIds : List O) :
    eraseStore (extendKey F N keyF keyN) (firingStore takes reads tells label taken readIds) =
      takes.zipWith (fun p o => (erase keyN p, erase keyF (label o))) taken ++
        reads.zipWith (fun p o => (erase keyN p, erase keyF (label o))) readIds ++
        tells.map fun e => (erase keyN e.1, erase keyN e.2) := by
  have opened : ∀ p : Closed N, erase (extendKey F N keyF keyN)
      (instantiate (Contextual.canonicalOpening tcalcSignature F N) p) = erase keyN p :=
    fun p => erase_canonicalOpening p
  have weakened : ∀ t : Closed F, erase (extendKey F N keyF keyN)
      (instantiate (Contextual.weakenNames tcalcSignature F N) t) = erase keyF t :=
    fun t => erase_weakenNames t
  unfold eraseStore firingStore
  simp only [List.map_append, List.map_zipWith, List.map_map, Function.comp_def, opened,
    weakened]

end Information

#print axioms hoSW_empty_erase
#print axioms erase_instantiate_generators
#print axioms extendKey_injective
#print axioms erase_weakenNames
#print axioms erase_canonicalOpening
#print axioms eraseStore_firingStore

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ReferenceSpecification
