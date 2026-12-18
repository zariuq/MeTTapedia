module

public import Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform.Matching

/-!
# Values moved between occurrences, on codes, with every datum an input

A value crosses from one occurrence of its metavariable to another along a passage: kept, moved across binders, or
recovered through the arguments written at one occurrence and instantiated at the arguments of another. Here the
dependencies, binder depths and arguments are inputs, not constants.

Substituting by an assignment read from a decoded parameter is computable on codes in the parameter and the pattern
(`substituteBy_computable`); the assignments of an occurrence and of a recovery are such
(`occurrenceSubstitute_computable`, `recoverySubstitute_computable`). So the instance of a value at an occurrence
(`instantiateValue_computable`), the spine of an occurrence (`variableSpine_computable`), recovery
(`recoveredBody_computable'`), and every passage with the arguments it is supplied (`act_computable'`,
`supply_computable`) are computable on codes in all their data.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform

open Mettapedia.Computability
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.PatternCode
open Mettapedia.OSLF.MeTTaIL.PatternCode.CodeComputable'
open Mettapedia.OSLF.MeTTaIL.RuleBinding (recoveryAssignment occurrenceAssignment variableSpine? ContextualValue
  instantiateValue? recoverValue?)
open Mettapedia.OSLF.MeTTaIL.ContextSubstitution (substitute Assignment)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (Passage extraScope moveBVars)
open Mettapedia.OSLF.MeTTaIL.EngineCoded (substitute_computable isWellScopedAt_computable looseBVarRange_computable
  optionBEqSome nat_max nat_le lowerBVars?_computable)
open CodeComputable

variable {α σ : Type} [Coded α] [Coded σ]

/-! ## Substituting by an assignment read from a parameter -/

/-- The codes of a family of patterns computable on codes, as a computable function of numbers. -/
theorem images_of {image : ℕ → ℕ → Pattern} (hImage : CodeComputable fun x : ℕ × ℕ => image x.1 x.2) :
    Computable₂ fun member index => patternCode (image member index) := by
  obtain ⟨track, computable, tracks⟩ := hImage
  refine Computable.of_eq (computable.comp Primrec₂.natPair.to_comp) fun input => ?_
  have tracked := tracks input
  simp only [code_pair, code_nat, code_pattern] at tracked
  exact tracked

/-- **Substituting by an assignment read from a decoded parameter is computable on codes**, in the parameter and the
pattern, when the images of the assignment are. -/
theorem substituteBy_computable (decoder : Decoder σ) {assignment : σ → Assignment}
    (hImages : CodeComputable fun x : σ × ℕ => assignment x.1 x.2) :
    CodeComputable fun x : σ × Pattern => substitute (assignment x.1) x.2 :=
  ((substitute_computable (assignment := fun member => assignment (decoder.read member))
    (images_of (image := fun member index => assignment (decoder.read member) index)
      (hImages.comp (pair (decoder.computable.comp fst) snd)))).comp (pair (code'.comp fst) snd)).of_eq
    fun x => by simp only [decoder.read_code]

theorem occurrenceAssignment_images :
    CodeComputable fun x : (ℕ × ℕ × List Pattern) × ℕ => occurrenceAssignment x.1.1 x.1.2.1 x.1.2.2 x.2 :=
  (CodeComputable.ite (nat_lt snd (fst.comp fst)) (list_getD (.bvar 0) (snd.comp (snd.comp fst)) snd)
    (bvar (nat_add (fst.comp (snd.comp fst)) (nat_sub snd (fst.comp fst))))).of_eq fun x => by
    by_cases inside : x.2 < x.1.1 <;> simp [occurrenceAssignment, inside]

/-- **Substituting by the arguments of an occurrence**, with the dependency count, the depth and the arguments as
inputs. -/
theorem occurrenceSubstitute_computable :
    CodeComputable fun x : (ℕ × ℕ × List Pattern) × Pattern =>
      substitute (occurrenceAssignment x.1.1 x.1.2.1 x.1.2.2) x.2 :=
  substituteBy_computable (Decoder.pair Decoder.nat (Decoder.pair Decoder.nat patterns))
    (assignment := fun p => occurrenceAssignment p.1 p.2.1 p.2.2) occurrenceAssignment_images

theorem idxOf_computable : CodeComputable fun x : List ℕ × ℕ => x.1.idxOf x.2 :=
  ⟨fun n => List.idxOf n.unpair.2 (Denumerable.ofNat (List ℕ) n.unpair.1),
    Primrec.list_idxOf.to_comp.comp (Primrec.snd.to_comp.comp Primrec.unpair.to_comp)
      ((Primrec.ofNat (List ℕ)).to_comp.comp (Primrec.fst.to_comp.comp Primrec.unpair.to_comp)),
    fun x => by simp [code_pair, code_list]⟩

theorem recoveryAssignment_images :
    CodeComputable fun x : (ℕ × ℕ × ℕ × List ℕ) × ℕ => recoveryAssignment x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2 := by
  have indices : CodeComputable fun x : (ℕ × ℕ × ℕ × List ℕ) × ℕ => x.1.2.2.2 := snd.comp (snd.comp (snd.comp fst))
  refine (CodeComputable.ite (nat_lt snd (fst.comp fst))
    (CodeComputable.ite (list_contains (fun _ _ same => same) indices snd)
      (bvar (idxOf_computable.comp (pair indices snd)))
      (bvar (nat_add (fst.comp (snd.comp fst)) (fst.comp (snd.comp (snd.comp fst))))))
    (bvar (nat_add (fst.comp (snd.comp fst)) (nat_sub snd (fst.comp fst))))).of_eq fun x => by
    by_cases inside : x.2 < x.1.1
    · by_cases member : x.2 ∈ x.1.2.2.2 <;> simp [recoveryAssignment, inside, member]
    · simp [recoveryAssignment, inside]

/-- **Substituting by the inverse spine of an occurrence**, with the depth, the dependency count, the ambient context
and the spine as inputs. -/
theorem recoverySubstitute_computable :
    CodeComputable fun x : (ℕ × ℕ × ℕ × List ℕ) × Pattern =>
      substitute (recoveryAssignment x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2) x.2 :=
  substituteBy_computable
    (Decoder.pair Decoder.nat (Decoder.pair Decoder.nat (Decoder.pair Decoder.nat (Decoder.list Decoder.nat))))
    (assignment := fun p => recoveryAssignment p.1 p.2.1 p.2.2.1 p.2.2.2) recoveryAssignment_images

/-! ## The instance of a value at an occurrence -/

/-- What an instance reads: the dependencies, ambient context and body of the value, then the ambient context, the
binders above the occurrence and its arguments. -/
abbrev InstanceInput := (List TypeExpr × ℕ × Pattern) × ℕ × ℕ × List Pattern

/-- **The instance of a value at an occurrence is computable on codes in all its data.** -/
theorem instantiateValue_computable :
    CodeComputable fun x : InstanceInput => instantiateValue? ⟨x.1.1, x.1.2.1, x.1.2.2⟩ x.2.1 x.2.2.1 x.2.2.2 := by
  have count : CodeComputable fun x : InstanceInput => x.1.1.length := list_length (fst.comp fst)
  have valueAmbient : CodeComputable fun x : InstanceInput => x.1.2.1 := fst.comp (snd.comp fst)
  have body : CodeComputable fun x : InstanceInput => x.1.2.2 := snd.comp (snd.comp fst)
  have ambient : CodeComputable fun x : InstanceInput => x.2.1 := fst.comp snd
  have depth : CodeComputable fun x : InstanceInput => x.2.2.1 := fst.comp (snd.comp snd)
  have arguments : CodeComputable fun x : InstanceInput => x.2.2.2 := snd.comp (snd.comp snd)
  have result : CodeComputable fun x : InstanceInput =>
      substitute (occurrenceAssignment x.1.1.length x.2.2.1 x.2.2.2) x.1.2.2 :=
    occurrenceSubstitute_computable.comp (pair (pair count (pair depth arguments)) body)
  refine (CodeComputable.ite (CodeComputable.not (EngineCoded.natBEq.comp (pair valueAmbient ambient))) option_none
    (CodeComputable.ite (CodeComputable.not (EngineCoded.natBEq.comp (pair (list_length arguments) count))) option_none
      (CodeComputable.ite (CodeComputable.not (isWellScopedAt_computable.comp (pair (nat_add count ambient) body)))
        option_none
        (CodeComputable.ite (CodeComputable.not (list_all (test := fun x argument =>
            argument.isWellScopedAt (x.2.2.1 + x.2.1)) arguments
            (isWellScopedAt_computable.comp (pair (nat_add (depth.comp fst) (ambient.comp fst)) snd))))
          option_none
          (CodeComputable.ite (isWellScopedAt_computable.comp (pair (nat_add depth ambient) result))
            (option_some result) option_none))))).of_eq fun _ => rfl

/-! ## Recovery at an occurrence -/

/-- Whether a list of numbers has no repetition, read by a right fold that keeps the numbers seen. -/
def distinctStep (member : ℕ) (seen : Bool × List ℕ) : Bool × List ℕ :=
  (seen.1 && !seen.2.contains member, member :: seen.2)

theorem distinct_fold : ∀ members : List ℕ, members.foldr distinctStep (true, []) = (decide members.Nodup, members)
  | [] => by simp
  | member :: members => by
      rw [List.foldr_cons, distinct_fold members]
      simp only [distinctStep, List.nodup_cons, Prod.mk.injEq, and_true]
      by_cases inside : member ∈ members <;> simp [inside]

theorem nodup_computable : CodeComputable fun members : List ℕ => decide members.Nodup :=
  (fst.comp (list_foldr (start := fun _ => ((true, []) : Bool × List ℕ))
    (step := fun _ member seen => distinctStep member seen) CodeComputable.id (const _)
    (pair (CodeComputable.and (fst.comp (snd.comp snd))
      (CodeComputable.not (list_contains (fun _ _ same => same) (snd.comp (snd.comp snd)) (fst.comp snd))))
      (list_cons (fst.comp snd) (snd.comp (snd.comp snd)))))).of_eq fun members => by
    simp only [distinct_fold]

/-- A monadic map into options succeeds exactly when every member does, with the members it maps to. -/
theorem mapM_option_eq {β δ : Type} (image : β → Option δ) : ∀ members : List β,
    members.mapM image = if members.all fun member => (image member).isSome then some (members.filterMap image)
      else none
  | [] => rfl
  | member :: members => by
      rw [List.mapM_cons, mapM_option_eq image members]
      cases found : image member with
      | none => simp [found]
      | some value =>
          by_cases every : (members.all fun member => (image member).isSome) = true
          · simp [found, every]
          · simp [found, every, Option.bind_eq_bind]

/-- The local variable a written argument names, when it names one below the depth. -/
def spineIndex (depth : ℕ) (argument : Pattern) : Option ℕ :=
  match argument with
  | .bvar index => if index < depth then some index else none
  | _ => none

theorem spineIndex_computable : CodeComputable₂ spineIndex :=
  (casesOn (pattern := fun x : ℕ × Pattern => x.2)
    (onBVar := fun x index => if index < x.1 then some index else none) (onFVar := fun _ _ => none)
    (onApply := fun _ _ _ => none) (onLambda := fun _ _ _ => none) (onMultiLambda := fun _ _ _ _ => none)
    (onSubst := fun _ _ _ => none) (onCollection := fun _ _ _ _ => none) snd
    ((CodeComputable.ite (nat_lt snd (fst.comp fst)) (option_some snd) option_none).of_eq fun x => by
      by_cases below : x.2 < x.1.1 <;> simp [below])
    option_none option_none option_none option_none option_none option_none).of_eq fun x => by
    rcases x with ⟨depth, argument⟩
    cases argument <;> rfl

theorem variableSpine_eq (depth : ℕ) (arguments : List Pattern) :
    variableSpine? depth arguments =
      if arguments.all fun argument => (spineIndex depth argument).isSome then
        if (arguments.filterMap (spineIndex depth)).Nodup then some (arguments.filterMap (spineIndex depth)) else none
      else none := by
  show (arguments.mapM (spineIndex depth)).bind (fun indices => if indices.Nodup then some indices else none) = _
  rw [mapM_option_eq]
  by_cases every : (arguments.all fun argument => (spineIndex depth argument).isSome) = true
  · simp only [every, ↓reduceIte, Option.bind_some]
  · simp only [every, Bool.false_eq_true, ↓reduceIte, Option.bind_none]

/-- **The spine of an occurrence is computable on codes** in the depth and the arguments. -/
theorem variableSpine_computable : CodeComputable fun x : ℕ × List Pattern => variableSpine? x.1 x.2 := by
  have indices : CodeComputable fun x : ℕ × List Pattern => x.2.filterMap (spineIndex x.1) :=
    list_filterMap snd (spineIndex_computable.comp (pair (fst.comp fst) snd))
  refine (CodeComputable.ite (list_all (test := fun x argument => (spineIndex x.1 argument).isSome) snd
      (option_isSome (spineIndex_computable.comp (pair (fst.comp fst) snd))))
    (CodeComputable.ite (nodup_computable.comp indices) (option_some indices) option_none) option_none).of_eq
    fun x => by
    rw [variableSpine_eq]
    by_cases distinct : (x.2.filterMap (spineIndex x.1)).Nodup <;> simp [distinct]

/-- The body recovered at a spine, when its instance there is the term met. -/
def recoverStep (dependencies : List TypeExpr) (ambient depth : ℕ) (arguments : List Pattern) (target : Pattern)
    (indices : List ℕ) : Option Pattern :=
  if indices.length != dependencies.length then none
  else if instantiateValue? ⟨dependencies, ambient, substitute (recoveryAssignment depth dependencies.length ambient
      indices) target⟩ ambient depth arguments == some target then
    some (substitute (recoveryAssignment depth dependencies.length ambient indices) target)
  else none

theorem recoveredBody_eq (dependencies : List TypeExpr) (depth : ℕ) (arguments : List Pattern) (ambient : ℕ)
    (target : Pattern) :
    recoveredBody dependencies depth arguments ambient target =
      if target.isWellScopedAt (depth + ambient) then
        (variableSpine? depth arguments).bind (recoverStep dependencies ambient depth arguments target)
      else none := by
  unfold recoveredBody recoverValue?
  by_cases wellScoped : target.isWellScopedAt (depth + ambient) = true
  · simp only [wellScoped, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind]
    cases variableSpine? depth arguments with
    | none => rfl
    | some indices =>
        simp only [Option.bind_some, recoverStep]
        split_ifs <;> simp_all
  · simp [wellScoped]

/-- What a recovery reads: the dependencies, the depth and the arguments of the occurrence, the ambient context and
the term met. -/
abbrev RecoveryInput := (List TypeExpr × ℕ × List Pattern) × ℕ × Pattern

/-- **Recovery at an occurrence is computable on codes in all its data.** -/
theorem recoveredBody_computable' :
    CodeComputable fun x : RecoveryInput => recoveredBody x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2 := by
  have dependencies : CodeComputable fun x : RecoveryInput => x.1.1 := fst.comp fst
  have depth : CodeComputable fun x : RecoveryInput => x.1.2.1 := fst.comp (snd.comp fst)
  have arguments : CodeComputable fun x : RecoveryInput => x.1.2.2 := snd.comp (snd.comp fst)
  have ambient : CodeComputable fun x : RecoveryInput => x.2.1 := fst.comp snd
  have target : CodeComputable fun x : RecoveryInput => x.2.2 := snd.comp snd
  have body : CodeComputable fun y : RecoveryInput × List ℕ =>
      substitute (recoveryAssignment y.1.1.2.1 y.1.1.1.length y.1.2.1 y.2) y.1.2.2 :=
    recoverySubstitute_computable.comp (pair (pair (depth.comp fst) (pair (list_length (dependencies.comp fst))
      (pair (ambient.comp fst) snd))) (target.comp fst))
  have instance' : CodeComputable fun y : RecoveryInput × List ℕ =>
      instantiateValue? ⟨y.1.1.1, y.1.2.1, substitute (recoveryAssignment y.1.1.2.1 y.1.1.1.length y.1.2.1 y.2)
        y.1.2.2⟩ y.1.2.1 y.1.1.2.1 y.1.1.2.2 :=
    instantiateValue_computable.comp (pair (pair (dependencies.comp fst) (pair (ambient.comp fst) body))
      (pair (ambient.comp fst) (pair (depth.comp fst) (arguments.comp fst))))
  have step : CodeComputable fun y : RecoveryInput × List ℕ =>
      recoverStep y.1.1.1 y.1.2.1 y.1.1.2.1 y.1.1.2.2 y.1.2.2 y.2 :=
    (CodeComputable.ite (CodeComputable.not (EngineCoded.natBEq.comp (pair (list_length snd)
        (list_length (dependencies.comp fst))))) option_none
      (CodeComputable.ite (optionBEqSome.comp (pair instance' (target.comp fst))) (option_some body)
        option_none)).of_eq fun _ => rfl
  refine (CodeComputable.ite (isWellScopedAt_computable.comp (pair (nat_add depth ambient) target))
    (bindOf (fun x indices => recoverStep x.1.1 x.2.1 x.1.2.1 x.1.2.2 x.2.2 indices)
      (variableSpine_computable.comp (pair depth arguments)) step) option_none).of_eq fun x => by
    rw [recoveredBody_eq]

/-! ## Passages -/

/-- **A move of bound variables is computable on codes** in the depths and the value. -/
theorem moveBVars_computable' : CodeComputable fun x : ℕ × ℕ × Pattern => moveBVars x.1 x.2.1 x.2.2 :=
  (CodeComputable.ite (nat_le fst (fst.comp snd))
    (option_some (liftBVars'.comp (pair (const 0) (pair (nat_sub (fst.comp snd) fst) (snd.comp snd)))))
    (lowerBVars?_computable.comp (pair (pair (const 0) (nat_sub fst (fst.comp snd))) (snd.comp snd)))).of_eq
    fun x => by
      by_cases le : x.1 ≤ x.2.1 <;> simp [moveBVars, le]

/-- What a relocation reads, besides the value. -/
abbrev ApplyFields := List TypeExpr × ℕ × List Pattern × ℕ × List Pattern × ℕ

/-- A relocation through two occurrences: recovery at the first, instance at the second. -/
def applyAct (fields : ApplyFields) (value : Pattern) : Option Pattern :=
  (recoveredBody fields.1 fields.2.1 fields.2.2.1 (max fields.2.2.2.2.2 (value.looseBVarRange - fields.2.1)) value).bind
    fun body => instantiateValue? ⟨fields.1, max fields.2.2.2.2.2 (value.looseBVarRange - fields.2.1), body⟩
      (max fields.2.2.2.2.2 (value.looseBVarRange - fields.2.1)) fields.2.2.2.1 fields.2.2.2.2.1

theorem applyAct_eq (fields : ApplyFields) (value : Pattern) :
    (Passage.apply fields.1 fields.2.1 fields.2.2.1 fields.2.2.2.1 fields.2.2.2.2.1 fields.2.2.2.2.2).act value =
      applyAct fields value := by
  simp only [Passage.act, recoverValue?_eq, Option.bind_eq_bind, Option.bind_map, applyAct]
  rfl

theorem applyAct_computable' : CodeComputable₂ applyAct := by
  have fields : CodeComputable fun x : ApplyFields × Pattern => x.1 := fst
  have ambient : CodeComputable fun x : ApplyFields × Pattern =>
      max x.1.2.2.2.2.2 (x.2.looseBVarRange - x.1.2.1) :=
    nat_max (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp fields)))))
      (nat_sub (looseBVarRange_computable.comp snd) (fst.comp (snd.comp fields)))
  have target : CodeComputable fun y : (ApplyFields × Pattern) × Pattern => y.1.1.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp (snd.comp (fst.comp fst))))
  have parameters : CodeComputable fun y : (ApplyFields × Pattern) × Pattern => y.1.1.2.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (fst.comp fst)))))
  have value : CodeComputable fun y : (ApplyFields × Pattern) × Pattern =>
      (y.1.1.1, max y.1.1.2.2.2.2.2 (y.1.2.looseBVarRange - y.1.1.2.1), y.2) :=
    pair (fst.comp (fst.comp fst)) (pair (ambient.comp fst) snd)
  exact bindOf (fun x body => instantiateValue? ⟨x.1.1, max x.1.2.2.2.2.2 (x.2.looseBVarRange - x.1.2.1), body⟩
      (max x.1.2.2.2.2.2 (x.2.looseBVarRange - x.1.2.1)) x.1.2.2.2.1 x.1.2.2.2.2.1)
    (recoveredBody_computable'.comp (pair (pair (fst.comp fields) (pair (fst.comp (snd.comp fields))
      (fst.comp (snd.comp (snd.comp fields))))) (pair ambient snd)))
    (instantiateValue_computable.comp (pair value (pair (ambient.comp fst) (pair target parameters))))

/-- **Every passage acts computably on codes**, in the passage and the value. -/
theorem act_computable' : CodeComputable₂ Passage.act :=
  (passage_cases (passage := fun x : Passage × Pattern => x.1) (onKeep := fun x => some x.2)
    (onMove := fun x capture use => moveBVars capture use x.2)
    (onApply := fun x dependencies depth arguments target parameters outer =>
      applyAct (dependencies, depth, arguments, target, parameters, outer) x.2)
    (onBlocked := fun _ => none) fst (option_some snd)
    (moveBVars_computable'.comp (pair (fst.comp snd) (pair (snd.comp snd) (snd.comp fst))))
    (applyAct_computable'.comp (pair snd (snd.comp fst))) option_none).of_eq fun x => by
    rcases x with ⟨passage, value⟩
    cases passage with
    | keep => rfl
    | move => rfl
    | apply dependencies depth arguments target parameters outer =>
        exact (applyAct_eq (dependencies, depth, arguments, target, parameters, outer) value).symm
    | blocked => rfl

theorem extraScope_computable' : CodeComputable₂ extraScope :=
  (list_foldr (start := fun _ => 0) (step := fun x p n => max (p.looseBVarRange - x.1) n) snd (const 0)
    (nat_max (nat_sub (looseBVarRange_computable.comp (fst.comp snd)) (fst.comp fst)) (snd.comp snd))).of_eq
    fun _ => rfl

theorem isEmpty_computable' {β : Type} [Coded β] : CodeComputable fun members : List β => members.isEmpty :=
  (nat_eq (list_length CodeComputable.id) (const 0)).of_eq fun members => by cases members <;> rfl

/-- **Supplying arguments to a passage is computable on codes**, in the passage and the arguments. -/
theorem supply_computable : CodeComputable₂ Passage.supply :=
  (passage_cases (passage := fun x : Passage × List Pattern => x.1)
    (onKeep := fun x => if x.2.isEmpty then Passage.keep else .blocked)
    (onMove := fun x capture use => if x.2.isEmpty then Passage.move capture use else .blocked)
    (onApply := fun x dependencies depth arguments target _ _ =>
      Passage.apply dependencies depth arguments target x.2 (extraScope target x.2))
    (onBlocked := fun x => if x.2.isEmpty then Passage.blocked else .blocked) fst
    (CodeComputable.ite (isEmpty_computable'.comp snd) passage_keep passage_blocked)
    (CodeComputable.ite (isEmpty_computable'.comp (snd.comp fst)) (passage_move.comp snd) passage_blocked)
    (passage_apply.comp (pair (fst.comp snd) (pair (fst.comp (snd.comp snd)) (pair (fst.comp (snd.comp (snd.comp snd)))
      (pair (fst.comp (snd.comp (snd.comp (snd.comp snd)))) (pair (snd.comp fst)
        (extraScope_computable'.comp (pair (fst.comp (snd.comp (snd.comp (snd.comp snd)))) (snd.comp fst)))))))))
    (CodeComputable.ite (isEmpty_computable'.comp snd) passage_blocked passage_blocked)).of_eq fun x => by
    rcases x with ⟨passage, arguments⟩
    cases passage <;> rfl

#print axioms act_computable'
#print axioms supply_computable

end Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform
