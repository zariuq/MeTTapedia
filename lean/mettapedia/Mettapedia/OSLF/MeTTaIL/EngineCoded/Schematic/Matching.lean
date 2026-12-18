module

public import Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Decoding
public import Mettapedia.OSLF.MeTTaIL.EngineCoded.Matching
public import Mettapedia.OSLF.MeTTaIL.PremiseQueries

/-!
# Agreement and merging by an equivalence, on codes

The public reading compares repeated values up to binder display names (`ReferenceStep.Frame.agrees`), keeping
the value of the first occurrence. Erasing binder display names is computable on codes
(`eraseBinderMetadata_computable`), hence so is agreement (`agrees_computable`), and so is merging bindings by any
equivalence computable on codes (`mergeBindingsWith_computable`). Matching through a reading with a parameter, with
the pattern an input as well, is computed on codes in `Uniform.matchReading_computable`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic

open Mettapedia.Computability
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.PatternCode
open Mettapedia.OSLF.MeTTaIL.PatternCode.CodeComputable'
open Mettapedia.OSLF.MeTTaIL.EngineCoded (partCalls partCalls_computable partCalls_smaller
  fvar_computable stringBEq patternBEq foldlM_option)
open CodeComputable

/-! ## Agreement up to binder display names -/

/-- Erasure at a node from the erasures of its parts. -/
def eraseCombine (pattern : Pattern) (values : List Pattern) : Pattern :=
  @Pattern.casesOn (fun _ => Pattern) pattern (fun index => .bvar index) (fun name => .fvar name)
    (fun label _ => .apply label values) (fun _ _ => .lambda none (values.getD 0 (.bvar 0)))
    (fun arity _ _ => .multiLambda arity [] (values.getD 0 (.bvar 0)))
    (fun _ _ => .subst (values.getD 0 (.bvar 0)) (values.getD 1 (.bvar 0)))
    (fun kind _ rest => .collection kind values rest)

theorem eraseBinderMetadataList_eq : ∀ patterns : List Pattern,
    Pattern.eraseBinderMetadataList patterns = patterns.map Pattern.eraseBinderMetadata
  | [] => by simp [Pattern.eraseBinderMetadataList]
  | pattern :: patterns => by
      rw [Pattern.eraseBinderMetadataList, eraseBinderMetadataList_eq patterns, List.map_cons]

theorem erase_node (pattern : Pattern) :
    pattern.eraseBinderMetadata = eraseCombine pattern ((parts pattern).map Pattern.eraseBinderMetadata) := by
  cases pattern <;> simp [Pattern.eraseBinderMetadata, eraseCombine, parts]

theorem eraseBinderMetadata_computable : CodeComputable Pattern.eraseBinderMetadata := by
  have values : CodeComputable fun input : ℕ × Pattern × List Pattern => input.2.2 := snd.comp snd
  have part : ∀ index : ℕ, CodeComputable fun input : ℕ × Pattern × List Pattern => input.2.2.getD index (.bvar 0) :=
    fun index => list_getD _ values (const index)
  have combine : CodeComputable fun input : ℕ × Pattern × List Pattern => eraseCombine input.2.1 input.2.2 :=
    (casesOn (pattern := fun input : ℕ × Pattern × List Pattern => input.2.1)
      (onBVar := fun _ index => Pattern.bvar index) (onFVar := fun _ name => Pattern.fvar name)
      (onApply := fun input label _ => Pattern.apply label input.2.2)
      (onLambda := fun input _ _ => Pattern.lambda none (input.2.2.getD 0 (.bvar 0)))
      (onMultiLambda := fun input arity _ _ => Pattern.multiLambda arity [] (input.2.2.getD 0 (.bvar 0)))
      (onSubst := fun input _ _ => Pattern.subst (input.2.2.getD 0 (.bvar 0)) (input.2.2.getD 1 (.bvar 0)))
      (onCollection := fun input kind _ rest => Pattern.collection kind input.2.2 rest) (fst.comp snd)
      (bvar snd) (fvar_computable.comp snd) (apply (fst.comp snd) (values.comp fst))
      (lambda (const none) ((part 0).comp fst)) (multiLambda (fst.comp snd) (const []) ((part 0).comp fst))
      (subst ((part 0).comp fst) ((part 1).comp fst))
      (collection (fst.comp snd) (values.comp fst) (snd.comp (snd.comp snd)))).of_eq fun _ => rfl
  have structured := structural (value := fun (_ : ℕ) pattern => pattern.eraseBinderMetadata)
    (calls := partCalls) (combine := fun _ pattern values => eraseCombine pattern values)
    (fun _ pattern => by rw [erase_node, partCalls, List.map_map]; rfl)
    partCalls_smaller partCalls_computable combine
  exact structured.comp ((const 0).pair CodeComputable.id)

/-- **Agreement up to binder display names is computable on codes.** -/
theorem agrees_computable : CodeComputable₂ ReferenceStep.Frame.agrees :=
  (patternBEq.comp (pair (eraseBinderMetadata_computable.comp fst) (eraseBinderMetadata_computable.comp snd))).of_eq
    fun _ => rfl

/-! ## Merging bindings by an equivalence -/

/-- Merge one entry into accumulated bindings by an equivalence. -/
def mergeEntryWith (equivalent : Pattern → Pattern → Bool) (acc : Bindings) (entry : String × Pattern) :
    Option Bindings :=
  match acc.find? (·.1 == entry.1) with
  | none => some (entry :: acc)
  | some found => if equivalent found.2 entry.2 then some acc else none

theorem mergeBindingsWith_eq (equivalent : Pattern → Pattern → Bool) (first second : Bindings) :
    mergeBindingsWith equivalent first second =
      second.foldl (fun acc entry => acc.bind fun a => mergeEntryWith equivalent a entry) (some first) := by
  unfold mergeBindingsWith
  rw [foldlM_option]
  congr 1
  funext acc entry
  congr 1
  funext a
  obtain ⟨name, value⟩ := entry
  unfold mergeEntryWith
  dsimp only
  cases a.find? (·.1 == name) with
  | none => rfl
  | some found => obtain ⟨_, existing⟩ := found; rfl

theorem mergeEntryWith_computable {equivalent : Pattern → Pattern → Bool} (hEquivalent : CodeComputable₂ equivalent) :
    CodeComputable₂ (mergeEntryWith equivalent) := by
  have found : CodeComputable fun input : Bindings × (String × Pattern) => input.1.find? (·.1 == input.2.1) :=
    list_find? fst (stringBEq.comp (pair (fst.comp snd) (fst.comp (snd.comp fst))))
  refine (option_casesOn (onNone := fun input : Bindings × (String × Pattern) => some (input.2 :: input.1))
    (onSome := fun input found => if equivalent found.2 input.2.2 then some input.1 else none) found
    (option_some (list_cons snd fst))
    (CodeComputable.ite (hEquivalent.comp (pair (snd.comp snd) (snd.comp (snd.comp fst))))
      (option_some (fst.comp fst)) (const none))).of_eq fun input => ?_
  unfold mergeEntryWith
  cases input.1.find? (·.1 == input.2.1) <;> rfl

/-- **Merging bindings by an equivalence computable on codes is computable on codes.** -/
theorem mergeBindingsWith_computable {equivalent : Pattern → Pattern → Bool}
    (hEquivalent : CodeComputable₂ equivalent) : CodeComputable₂ (mergeBindingsWith equivalent) := by
  have step : CodeComputable fun input : (Bindings × Bindings) × Option Bindings × (String × Pattern) =>
      input.2.1.bind fun a => mergeEntryWith equivalent a input.2.2 :=
    (option_casesOn (onNone := fun _ => (none : Option Bindings))
      (onSome := fun input a => mergeEntryWith equivalent a input.2.2) (fst.comp snd) (const none)
      ((mergeEntryWith_computable hEquivalent).comp (pair snd (snd.comp (snd.comp fst))))).of_eq fun input => by
        cases input.2.1 <;> rfl
  exact (list_foldl snd (option_some fst) step).of_eq fun input => (mergeBindingsWith_eq equivalent input.1 input.2).symm

/-! ## Comparing kinds and numbers -/

variable {γ : Type} [Coded γ]

theorem collTypeBEq : CodeComputable₂ fun left right : CollType => left == right :=
  (beq_of_injective collectionCode_injective).of_eq fun input => by
    cases input.1 <;> cases input.2 <;> rfl

theorem natBEq {left right : γ → ℕ} (hLeft : CodeComputable left) (hRight : CodeComputable right) :
    CodeComputable fun argument => left argument == right argument :=
  (nat_eq hLeft hRight).of_eq fun _ => Bool.eq_iff_iff.mpr (by simp)

#print axioms agrees_computable
#print axioms mergeBindingsWith_computable

end Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic
