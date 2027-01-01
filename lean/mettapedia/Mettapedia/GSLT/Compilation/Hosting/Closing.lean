module

public import Mettapedia.GSLT.LanguageDef.RestrictionBlocks.Completeness
public import Mettapedia.GSLT.LanguageDef.RestrictionBlocks.Labels
public import Mettapedia.GSLT.LanguageDef.RestrictionBlocks.Closing
public import Mettapedia.OSLF.MeTTaIL.NameSubstitutionLaws

/-!
# Closing the names of a store

A store's atoms hold its issued names free; its read-back restricts them, each name closed to the variable of its
restriction (`closeNamesAt`, the last name innermost). Closing keeps names apart (`closeNamesAt_fvar_injective`),
commutes with restrictions around the closed pattern (`closeFVar_restricts`), with lifting (`liftBVars_closeFVar`) and
with instantiation one level deeper (`instantiateBVarAt_closeFVar`, `instantiate_closeNamesAt`).

Closing names a pattern does not hold leaves it (`closeNamesAt_of_not_mem`), closing a concatenation closes the
inner names first (`closeNamesAt_append`), and closing keeps types, objects and labels (`closeNamesAt_typed`,
`isObject_closeNamesAt`, `labels_closeNamesAt`). Closing commutes with renaming, the closed variable renamed
(`rename_closeFVar`), and closings of different names commute (`closeFVar_comm`, `closeFVar_closeNamesAt`). So closing the names of a closed pattern in another order renames their variables by an
order (`closeNamesAt_perm`), and a name closed outside them, such as a root, keeps its variable
(`closeNamesAt_outer_perm`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern CollType TypeExpr LanguageDef.Source)
open Mettapedia.OSLF.MeTTaIL.Substitution (closeFVar liftBVars instantiateBVar instantiateBVarAt freeVars)
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType FreeTypeContext isObjectPattern)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks (Block Prenex mentions mentionsList mentionsList_eq_any labels
  labels_closeFVar isObject_closeFVar size sizeList sizeList_eq_sum)

/-! ## Closing a list of names -/

/-- **Close a list of names** past `depth` binders, the last name innermost. -/
def closeNamesAt (depth : ℕ) : List String → Pattern → Pattern
  | [], pattern => pattern
  | name :: names, pattern => closeFVar (depth + names.length) name (closeNamesAt depth names pattern)

theorem closeNamesAt_apply (depth : ℕ) (names : List String) (label : String) (arguments : List Pattern) :
    closeNamesAt depth names (.apply label arguments) =
      .apply label (arguments.map fun argument => closeNamesAt depth names argument) := by
  induction names with
  | nil => simp [closeNamesAt]
  | cons name names ih => simp only [closeNamesAt, ih, closeFVar, List.map_map, Function.comp_def]

theorem closeNamesAt_lambda (depth : ℕ) (names : List String) (binder : Option String) (body : Pattern) :
    closeNamesAt depth names (.lambda binder body) = .lambda binder (closeNamesAt (depth + 1) names body) := by
  induction names with
  | nil => rfl
  | cons name names ih =>
      simp only [closeNamesAt, ih, closeFVar]
      rw [Nat.add_right_comm depth names.length 1]

/-- Closing names leaves a bound variable. -/
theorem closeNamesAt_bvar (depth : ℕ) (names : List String) (index : ℕ) :
    closeNamesAt depth names (.bvar index) = .bvar index := by
  induction names with
  | nil => rfl
  | cons name names ih => simp only [closeNamesAt, ih, closeFVar]

/-- Closing names in a collection closes them in its elements. -/
theorem closeNamesAt_collection (depth : ℕ) (names : List String) (kind : CollType) (elements : List Pattern)
    (rest : Option String) :
    closeNamesAt depth names (.collection kind elements rest) =
      .collection kind (elements.map (closeNamesAt depth names)) rest := by
  induction names with
  | nil => simp [closeNamesAt]
  | cons name names ih => simp only [closeNamesAt, ih, closeFVar, List.map_map, Function.comp_def]

/-- **Closing two lists of names**, the second inside, is closing their concatenation. -/
theorem closeNamesAt_append (depth : ℕ) (pattern : Pattern) : ∀ first second : List String,
    closeNamesAt depth (first ++ second) pattern =
      closeNamesAt (depth + second.length) first (closeNamesAt depth second pattern)
  | [], _ => rfl
  | name :: first, second => by
      simp only [List.cons_append, closeNamesAt, closeNamesAt_append depth pattern first second, List.length_append]
      rw [Nat.add_assoc, Nat.add_comm first.length]

/-- **Closing a name a pattern does not hold leaves the pattern.** -/
theorem closeFVar_of_not_mem (name : String) (pattern : Pattern) :
    ∀ level, name ∉ freeVars pattern → closeFVar level name pattern = pattern := by
  induction pattern using Pattern.inductionOn with
  | hbvar _ => intro _ _; simp only [closeFVar]
  | hfvar other =>
      intro _ absent
      have apart : other ≠ name := fun same => absent (by simp [freeVars, same])
      simp [closeFVar, apart]
  | happly label arguments recurse =>
      intro level absent
      simp only [closeFVar]
      congr 1
      refine (List.map_congr_left fun argument member => recurse argument member level fun inside =>
        absent ?_).trans (List.map_id _)
      simp only [freeVars, List.mem_flatMap]
      exact ⟨argument, member, inside⟩
  | hlambda binder body recurse =>
      intro level absent
      simp only [closeFVar]
      rw [recurse (level + 1) (by simpa [freeVars] using absent)]
  | hmultiLambda arity binders body recurse =>
      intro level absent
      simp only [closeFVar]
      rw [recurse (level + arity) (by simpa [freeVars] using absent)]
  | hsubst body replacement recurseBody recurseReplacement =>
      intro level absent
      simp only [freeVars, List.mem_append, not_or] at absent
      simp only [closeFVar]
      rw [recurseBody (level + 1) absent.1, recurseReplacement level absent.2]
  | hcollection kind elements rest recurse =>
      intro level absent
      simp only [closeFVar]
      congr 1
      refine (List.map_congr_left fun element member => recurse element member level fun inside =>
        absent ?_).trans (List.map_id _)
      simp only [freeVars, List.mem_flatMap]
      exact ⟨element, member, inside⟩

/-- **Closing names a pattern does not hold leaves it.** -/
theorem closeNamesAt_of_not_mem {depth : ℕ} {pattern : Pattern} :
    ∀ {names : List String}, (∀ name ∈ names, name ∉ freeVars pattern) → closeNamesAt depth names pattern = pattern
  | [], _ => rfl
  | name :: names, absent => by
      simp only [closeNamesAt]
      rw [closeNamesAt_of_not_mem fun other member => absent other (List.mem_cons_of_mem _ member)]
      exact closeFVar_of_not_mem name pattern _ (absent name List.mem_cons_self)

/-- **A name closed among names the later ones avoid** is the variable past the later ones. -/
theorem closeNamesAt_fvar_split (depth : ℕ) {name : String} (first : List String) {second : List String}
    (absent : name ∉ second) :
    closeNamesAt depth (first ++ name :: second) (.fvar name) = .bvar (depth + second.length) := by
  rw [closeNamesAt_append, closeNamesAt]
  rw [closeNamesAt_of_not_mem (pattern := .fvar name) fun other member same => by
    simp only [freeVars, List.mem_singleton] at same
    exact absent (same ▸ member)]
  simp only [closeFVar, beq_self_eq_true, ite_true]
  exact closeNamesAt_of_not_mem fun _ _ inside => by simp [freeVars] at inside

/-- **Closed names become variables of the context**: closing names of one sort keeps the type of a pattern over free
names, the last name innermost. -/
theorem closeNamesAt_typed {language : LanguageDef.Source} {free : FreeTypeContext} {pattern : Pattern}
    {type : TypeExpr} (typed : HasType language free [] pattern type) {sort : TypeExpr}
    (sorted : ∀ name, free name = some sort) :
    ∀ names : List String, HasType language free (List.replicate names.length sort) (closeNamesAt 0 names pattern) type
  | [] => typed
  | name :: names => by
      have closed := (closeNamesAt_typed typed sorted names).closeFVar name sort (sorted name)
      simpa [closeNamesAt, List.replicate_succ'] using closed

/-- Closing names keeps an object an object. -/
theorem isObject_closeNamesAt (depth : ℕ) : ∀ (names : List String) (pattern : Pattern),
    isObjectPattern (closeNamesAt depth names pattern) = isObjectPattern pattern
  | [], _ => rfl
  | name :: names, pattern => by
      rw [closeNamesAt, isObject_closeFVar, isObject_closeNamesAt depth names pattern]

/-- Closing names keeps the labels. -/
theorem labels_closeNamesAt (depth : ℕ) (pattern : Pattern) :
    ∀ names : List String, labels (closeNamesAt depth names pattern) = labels pattern
  | [] => rfl
  | name :: names => by
      rw [closeNamesAt, labels_closeFVar, labels_closeNamesAt depth pattern names]

/-- A closed name is a variable of the block, and any other name stays free. -/
theorem closeNamesAt_fvar (depth : ℕ) : ∀ (names : List String) (name : String),
    (name ∉ names ∧ closeNamesAt depth names (.fvar name) = .fvar name) ∨
      ∃ index < names.length, closeNamesAt depth names (.fvar name) = .bvar (depth + index)
  | [], _ => .inl ⟨List.not_mem_nil, rfl⟩
  | first :: names, name => by
      rcases closeNamesAt_fvar depth names name with ⟨absent, same⟩ | ⟨index, below, same⟩
      · by_cases equal : name = first
        · subst equal
          refine .inr ⟨names.length, Nat.lt_succ_self _, ?_⟩
          simp [closeNamesAt, same, closeFVar]
        · refine .inl ⟨by simp [equal, absent], ?_⟩
          simp [closeNamesAt, same, closeFVar, equal]
      · refine .inr ⟨index, Nat.lt_succ_of_lt below, ?_⟩
        simp [closeNamesAt, same, closeFVar]

/-- **Closing distinct names keeps names apart.** -/
theorem closeNamesAt_fvar_injective (depth : ℕ) : ∀ {names : List String}, names.Nodup →
    ∀ {first second : String}, closeNamesAt depth names (.fvar first) = closeNamesAt depth names (.fvar second) →
      first = second
  | [], _, _, _, same => by simpa [closeNamesAt] using same
  | head :: names, nodup, first, second, same => by
      have headOut : head ∉ names := (List.nodup_cons.mp nodup).1
      have inner := closeNamesAt_fvar_injective depth (List.nodup_cons.mp nodup).2 (first := first) (second := second)
      simp only [closeNamesAt] at same
      rcases closeNamesAt_fvar depth names first with ⟨firstOut, firstIs⟩ | ⟨i, iBelow, firstIs⟩ <;>
        rcases closeNamesAt_fvar depth names second with ⟨secondOut, secondIs⟩ | ⟨j, jBelow, secondIs⟩ <;>
        rw [firstIs, secondIs] at same
      · by_cases firstHead : first = head <;> by_cases secondHead : second = head
        · exact firstHead.trans secondHead.symm
        · simp [closeFVar, firstHead, secondHead] at same
        · simp [closeFVar, firstHead, secondHead] at same
        · simpa [closeFVar, firstHead, secondHead] using same
      · by_cases firstHead : first = head
        · simp [closeFVar, firstHead] at same
          omega
        · simp [closeFVar, firstHead] at same
      · by_cases secondHead : second = head
        · simp [closeFVar, secondHead] at same
          omega
        · simp [closeFVar, secondHead] at same
      · exact inner (by rw [firstIs, secondIs]; simpa [closeFVar] using same)

/-- A name outside the list stays free in the closed pattern. -/
theorem mem_freeVars_closeNamesAt {depth : ℕ} {name : String} : ∀ {names : List String} {pattern : Pattern},
    name ∉ names → name ∈ freeVars pattern → name ∈ freeVars (closeNamesAt depth names pattern)
  | [], _, _, free => free
  | head :: names, pattern, absent, free => by
      simp only [List.mem_cons, not_or] at absent
      exact (Mettapedia.OSLF.MeTTaIL.Substitution.freeVars_closeFVar_iff _ _ _ _).mpr
        ⟨absent.1, mem_freeVars_closeNamesAt absent.2 free⟩

/-- **The free names of a closed pattern** are free in the pattern. -/
theorem mem_freeVars_of_closeNamesAt {depth : ℕ} {pattern : Pattern} {name : String} :
    ∀ {names : List String}, name ∈ freeVars (closeNamesAt depth names pattern) → name ∈ freeVars pattern
  | [], inside => inside
  | _ :: _, inside => mem_freeVars_of_closeNamesAt
      ((Mettapedia.OSLF.MeTTaIL.Substitution.freeVars_closeFVar_iff _ _ _ _).mp inside).2

/-! ## Mentions of the closed names -/

/-- **Closing a free name mentions its variable.** -/
theorem mentions_closeFVar_self (name : String) (pattern : Pattern) :
    ∀ level, name ∈ freeVars pattern → mentions level (closeFVar level name pattern) = true := by
  induction pattern using Mettapedia.OSLF.MeTTaIL.Syntax.Pattern.inductionOn with
  | hbvar _ => intro _ free; simp [freeVars] at free
  | hfvar other =>
      intro level free
      simp only [freeVars, List.mem_singleton] at free
      simp [closeFVar, mentions, free]
  | happly label arguments ih =>
      intro level free
      simp only [freeVars, List.mem_flatMap] at free
      obtain ⟨argument, member, inside⟩ := free
      simp only [closeFVar, mentions, mentionsList_eq_any, List.any_map, List.any_eq_true, Function.comp_apply]
      exact ⟨argument, member, ih argument member level inside⟩
  | hlambda _ body ih =>
      intro level free
      simp only [freeVars] at free
      simp only [closeFVar, mentions]
      exact ih (level + 1) free
  | hmultiLambda arity _ body ih =>
      intro level free
      simp only [freeVars] at free
      simp only [closeFVar, mentions]
      exact ih (level + arity) free
  | hsubst body replacement ihBody ihReplacement =>
      intro level free
      simp only [freeVars, List.mem_append] at free
      simp only [closeFVar, mentions, Bool.or_eq_true]
      rcases free with inBody | inReplacement
      · exact .inl (ihBody (level + 1) inBody)
      · exact .inr (ihReplacement level inReplacement)
  | hcollection _ elements _ ih =>
      intro level free
      simp only [freeVars, List.mem_flatMap] at free
      obtain ⟨element, member, inside⟩ := free
      simp only [closeFVar, mentions, mentionsList_eq_any, List.any_map, List.any_eq_true, Function.comp_apply]
      exact ⟨element, member, ih element member level inside⟩

/-- **Closing a name keeps every variable mentioned.** -/
theorem mentions_closeFVar_of_mentions (name : String) (pattern : Pattern) :
    ∀ index level, mentions index pattern = true → mentions index (closeFVar level name pattern) = true := by
  induction pattern using Mettapedia.OSLF.MeTTaIL.Syntax.Pattern.inductionOn with
  | hbvar _ => intro _ _ mentioned; simpa [closeFVar] using mentioned
  | hfvar _ => intro _ _ mentioned; simp [mentions] at mentioned
  | happly label arguments ih =>
      intro index level mentioned
      simp only [mentions, mentionsList_eq_any, List.any_eq_true] at mentioned
      obtain ⟨argument, member, inside⟩ := mentioned
      simp only [closeFVar, mentions, mentionsList_eq_any, List.any_map, List.any_eq_true, Function.comp_apply]
      exact ⟨argument, member, ih argument member index level inside⟩
  | hlambda _ body ih =>
      intro index level mentioned
      simp only [mentions] at mentioned
      simp only [closeFVar, mentions]
      exact ih (index + 1) (level + 1) mentioned
  | hmultiLambda arity _ body ih =>
      intro index level mentioned
      simp only [mentions] at mentioned
      simp only [closeFVar, mentions]
      exact ih (index + arity) (level + arity) mentioned
  | hsubst body replacement ihBody ihReplacement =>
      intro index level mentioned
      simp only [mentions, Bool.or_eq_true] at mentioned
      simp only [closeFVar, mentions, Bool.or_eq_true]
      rcases mentioned with inBody | inReplacement
      · exact .inl (ihBody (index + 1) (level + 1) inBody)
      · exact .inr (ihReplacement index level inReplacement)
  | hcollection _ elements _ ih =>
      intro index level mentioned
      simp only [mentions, mentionsList_eq_any, List.any_eq_true] at mentioned
      obtain ⟨element, member, inside⟩ := mentioned
      simp only [closeFVar, mentions, mentionsList_eq_any, List.any_map, List.any_eq_true, Function.comp_apply]
      exact ⟨element, member, ih element member index level inside⟩

/-! ## Closing under restrictions -/

/-- **Closing a name under restrictions** closes it past them. -/
theorem closeFVar_restricts {block : Block} (name : String) : ∀ (count level : ℕ) (body : Pattern),
    closeFVar level name (Prenex.restricts block count body) =
      Prenex.restricts block count (closeFVar (level + count) name body)
  | 0, level, body => rfl
  | count + 1, level, body => by
      have inner := closeFVar_restricts (block := block) name count (level + 1) body
      rw [Prenex.restricts_succ, Prenex.restricts_succ]
      simp only [closeFVar, List.map_cons, List.map_nil, inner]
      rw [show level + 1 + count = level + (count + 1) by omega]

/-- **Closing names under restrictions** closes them past the restrictions. -/
theorem closeNamesAt_restricts {block : Block} (count : ℕ) (body : Pattern) :
    ∀ (depth : ℕ) (names : List String), closeNamesAt depth names (Prenex.restricts block count body) =
      Prenex.restricts block count (closeNamesAt (depth + count) names body)
  | _, [] => rfl
  | depth, name :: names => by
      simp only [closeNamesAt]
      rw [closeNamesAt_restricts count body depth names, closeFVar_restricts,
        show depth + names.length + count = depth + count + names.length by omega]

/-! ## Closing commutes with lifting and instantiation -/

theorem liftBVars_closeFVar (name : String) (pattern : Pattern) :
    ∀ cutoff shift level, cutoff ≤ level →
      liftBVars cutoff shift (closeFVar level name pattern) =
        closeFVar (level + shift) name (liftBVars cutoff shift pattern) := by
  induction pattern using Mettapedia.OSLF.MeTTaIL.Syntax.Pattern.inductionOn with
  | hbvar index =>
      intro cutoff shift level _
      simp only [closeFVar, liftBVars]
      split <;> simp [closeFVar]
  | hfvar other =>
      intro cutoff shift level below
      by_cases same : other = name
      · simp [closeFVar, liftBVars, same, below]
      · simp [closeFVar, liftBVars, same]
  | happly label arguments ih =>
      intro cutoff shift level below
      simp only [closeFVar, liftBVars, Mettapedia.OSLF.MeTTaIL.Substitution.liftBVarsList_eq_map, List.map_map]
      congr 1
      exact List.map_congr_left fun argument member => ih argument member cutoff shift level below
  | hlambda binder body ih =>
      intro cutoff shift level below
      simp only [closeFVar, liftBVars]
      rw [ih (cutoff + 1) shift (level + 1) (by omega), Nat.add_right_comm level 1 shift]
  | hmultiLambda arity binders body ih =>
      intro cutoff shift level below
      simp only [closeFVar, liftBVars]
      rw [ih (cutoff + arity) shift (level + arity) (by omega), Nat.add_right_comm level arity shift]
  | hsubst body replacement ihBody ihReplacement =>
      intro cutoff shift level below
      simp only [closeFVar, liftBVars]
      rw [ihBody (cutoff + 1) shift (level + 1) (by omega), ihReplacement cutoff shift level below,
        Nat.add_right_comm level 1 shift]
  | hcollection kind elements rest ih =>
      intro cutoff shift level below
      simp only [closeFVar, liftBVars, Mettapedia.OSLF.MeTTaIL.Substitution.liftBVarsList_eq_map, List.map_map]
      congr 1
      exact List.map_congr_left fun element member => ih element member cutoff shift level below

/-- **Lifting commutes with closing**, the closed names moving with the lifted variables. -/
theorem liftBVars_closeNamesAt (shift : ℕ) (pattern : Pattern) : ∀ names : List String,
    liftBVars 0 shift (closeNamesAt 0 names pattern) = closeNamesAt shift names (liftBVars 0 shift pattern)
  | [] => rfl
  | name :: names => by
      simp only [closeNamesAt]
      rw [liftBVars_closeFVar name _ 0 shift (0 + names.length) (Nat.zero_le _),
        liftBVars_closeNamesAt shift pattern names, Nat.zero_add, Nat.add_comm]

/-- **Instantiating after closing one level deeper** is closing after instantiating. -/
theorem instantiateBVarAt_closeFVar (name : String) (replacement : Pattern) (level : ℕ) (body : Pattern) :
    ∀ depth, instantiateBVarAt depth (closeFVar level name replacement) (closeFVar (level + depth + 1) name body) =
      closeFVar (level + depth) name (instantiateBVarAt depth replacement body) := by
  induction body using Mettapedia.OSLF.MeTTaIL.Syntax.Pattern.inductionOn with
  | hbvar index =>
      intro depth
      simp only [closeFVar, instantiateBVarAt]
      split_ifs
      · simp [closeFVar]
      · exact liftBVars_closeFVar name replacement 0 depth level (Nat.zero_le _)
      · simp [closeFVar]
  | hfvar other =>
      intro depth
      by_cases same : other = name
      · subst same
        have outside : instantiateBVarAt depth (closeFVar level other replacement) (.bvar (level + depth + 1)) =
            .bvar (level + depth) := by
          have notBelow : ¬ (level + depth + 1 < depth) := by omega
          have notEqual : ¬ (level + depth + 1 = depth) := by omega
          simp only [instantiateBVarAt, ite_eq_right notBelow, ite_eq_right notEqual, Nat.add_sub_cancel]
        have kept : instantiateBVarAt depth replacement (.fvar other) = .fvar other := by
          simp only [instantiateBVarAt]
        have closed : ∀ k, closeFVar k other (.fvar other) = .bvar k := fun k => by simp [closeFVar]
        rw [closed, outside, kept, closed]
      · have apart : ∀ k, closeFVar k name (.fvar other) = .fvar other := fun k => by simp [closeFVar, same]
        have kept : ∀ r, instantiateBVarAt depth r (.fvar other) = .fvar other := fun r => by
          simp only [instantiateBVarAt]
        rw [apart, kept, kept, apart]
  | happly label arguments ih =>
      intro depth
      simp only [closeFVar, instantiateBVarAt, List.map_map]
      congr 1
      exact List.map_congr_left fun argument member => ih argument member depth
  | hlambda binder body ih =>
      intro depth
      have inner : instantiateBVarAt (depth + 1) (closeFVar level name replacement)
          (closeFVar (level + depth + 1 + 1) name body) =
          closeFVar (level + depth + 1) name (instantiateBVarAt (depth + 1) replacement body) := by
        have := ih (depth + 1)
        rwa [show level + (depth + 1) = level + depth + 1 by omega] at this
      simp only [closeFVar, instantiateBVarAt, inner]
  | hmultiLambda arity binders body ih =>
      intro depth
      have inner : instantiateBVarAt (depth + arity) (closeFVar level name replacement)
          (closeFVar (level + depth + 1 + arity) name body) =
          closeFVar (level + depth + arity) name (instantiateBVarAt (depth + arity) replacement body) := by
        have := ih (depth + arity)
        rwa [show level + (depth + arity) + 1 = level + depth + 1 + arity by omega,
          show level + (depth + arity) = level + depth + arity by omega] at this
      simp only [closeFVar, instantiateBVarAt, inner]
  | hsubst body replacement' ihBody ihReplacement =>
      intro depth
      have inner : instantiateBVarAt (depth + 1) (closeFVar level name replacement)
          (closeFVar (level + depth + 1 + 1) name body) =
          closeFVar (level + depth + 1) name (instantiateBVarAt (depth + 1) replacement body) := by
        have := ihBody (depth + 1)
        rwa [show level + (depth + 1) = level + depth + 1 by omega] at this
      simp only [closeFVar, instantiateBVarAt, inner, ihReplacement depth]
  | hcollection kind elements rest ih =>
      intro depth
      simp only [closeFVar, instantiateBVarAt, List.map_map]
      congr 1
      exact List.map_congr_left fun element member => ih element member depth

/-- **Closing names commutes with communication**: the datum closed, received by the body closed one level deeper,
is the reception closed. -/
theorem instantiate_closeNamesAt (datum body : Pattern) : ∀ names : List String,
    instantiateBVar (closeNamesAt 0 names datum) (closeNamesAt 1 names body) =
      closeNamesAt 0 names (instantiateBVar datum body)
  | [] => rfl
  | name :: names => by
      have step := instantiateBVarAt_closeFVar name (closeNamesAt 0 names datum) names.length
        (closeNamesAt 1 names body) 0
      simp only [Nat.add_zero] at step
      simp only [closeNamesAt, instantiateBVar, Nat.zero_add]
      rw [show 1 + names.length = names.length + 1 by omega, step]
      congr 1
      exact instantiate_closeNamesAt datum body names

/-! ## Closing names in another order -/

/-! ## Instantiating a variable by a name -/

/-- **Instantiating a variable by a name** adds at most that name. -/
theorem mem_freeVars_instantiateBVarAt_fvar {name other : String} (pattern : Pattern) :
    ∀ depth, other ∈ freeVars (instantiateBVarAt depth (.fvar name) pattern) → other ∈ freeVars pattern ∨ other = name := by
  induction pattern using Pattern.inductionOn with
  | hbvar index =>
      intro depth inside
      simp only [instantiateBVarAt] at inside
      split_ifs at inside
      · simp [freeVars] at inside
      · simp only [liftBVars, freeVars, List.mem_singleton] at inside
        exact .inr inside
      · simp [freeVars] at inside
  | hfvar _ => intro _ inside; exact .inl (by simpa [instantiateBVarAt] using inside)
  | happly _ arguments recurse =>
      intro depth inside
      simp only [instantiateBVarAt, freeVars, List.mem_flatMap, List.mem_map] at inside
      obtain ⟨_, ⟨argument, member, rfl⟩, inArgument⟩ := inside
      exact (recurse argument member depth inArgument).imp_left fun inside => by
        simp only [freeVars, List.mem_flatMap]
        exact ⟨argument, member, inside⟩
  | hlambda _ body recurse =>
      intro depth inside
      simp only [instantiateBVarAt, freeVars] at inside
      simpa [freeVars] using recurse (depth + 1) inside
  | hmultiLambda arity _ body recurse =>
      intro depth inside
      simp only [instantiateBVarAt, freeVars] at inside
      simpa [freeVars] using recurse (depth + arity) inside
  | hsubst body replacement recurseBody recurseReplacement =>
      intro depth inside
      simp only [instantiateBVarAt, freeVars, List.mem_append] at inside
      rcases inside with inside | inside
      · exact (recurseBody (depth + 1) inside).imp_left fun inside => by simp [freeVars, inside]
      · exact (recurseReplacement depth inside).imp_left fun inside => by simp [freeVars, inside]
  | hcollection _ elements _ recurse =>
      intro depth inside
      simp only [instantiateBVarAt, freeVars, List.mem_flatMap, List.mem_map] at inside
      obtain ⟨_, ⟨element, member, rfl⟩, inElement⟩ := inside
      exact (recurse element member depth inElement).imp_left fun inside => by
        simp only [freeVars, List.mem_flatMap]
        exact ⟨element, member, inside⟩

/-- **Instantiating a variable by a name keeps the size.** -/
theorem size_instantiateBVarAt_fvar (name : String) (pattern : Pattern) :
    ∀ depth, size (instantiateBVarAt depth (.fvar name) pattern) = size pattern := by
  induction pattern using Pattern.inductionOn with
  | hbvar index =>
      intro depth
      simp only [instantiateBVarAt]
      split_ifs <;> simp [size, liftBVars]
  | hfvar _ => intro _; simp [instantiateBVarAt, size]
  | happly _ arguments recurse =>
      intro depth
      simp only [instantiateBVarAt, size, sizeList_eq_sum, List.map_map]
      congr 2
      exact List.map_congr_left fun argument member => recurse argument member depth
  | hlambda _ body recurse =>
      intro depth
      simp only [instantiateBVarAt, size, recurse (depth + 1)]
  | hmultiLambda arity _ body recurse =>
      intro depth
      simp only [instantiateBVarAt, size, recurse (depth + arity)]
  | hsubst body replacement recurseBody recurseReplacement =>
      intro depth
      simp only [instantiateBVarAt, size, recurseBody (depth + 1), recurseReplacement depth]
  | hcollection _ elements _ recurse =>
      intro depth
      simp only [instantiateBVarAt, size, sizeList_eq_sum, List.map_map]
      congr 2
      exact List.map_congr_left fun element member => recurse element member depth

section Orders

open Mettapedia.OSLF.MeTTaIL.CanonicalBags (FreeIn freeIn_bvar freeIn_apply freeIn_lambda freeIn_multiLambda
  freeIn_subst freeIn_collection liftIndex)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks (rename rename_bvar rename_fvar rename_apply rename_lambda
  rename_multiLambda rename_subst rename_collection rename_congr rename_id rename_comp IsOrder permute_comp swapAt)

/-- **The variables of a pattern with a name closed**: its own, and the closed name's. -/
theorem freeIn_closeFVar (name : String) (pattern : Pattern) : ∀ {level index : ℕ},
    FreeIn index (closeFVar level name pattern) → FreeIn index pattern ∨ index = level := by
  induction pattern using Pattern.inductionOn with
  | hbvar other =>
      intro level index free
      simp only [closeFVar] at free
      exact .inl free
  | hfvar other =>
      intro level index free
      by_cases same : other = name
      · subst same
        simp only [closeFVar, beq_self_eq_true, ite_true] at free
        exact .inr (freeIn_bvar.mp free)
      · simp only [closeFVar, beq_iff_eq, same, ite_false] at free
        exact .inl free
  | happly label arguments recurse =>
      intro level index free
      simp only [closeFVar] at free
      obtain ⟨argument, member, inArgument⟩ := freeIn_apply.mp free
      obtain ⟨original, inOriginal, rfl⟩ := List.mem_map.mp member
      exact (recurse original inOriginal inArgument).imp_left fun inside =>
        freeIn_apply.mpr ⟨original, inOriginal, inside⟩
  | hlambda binder body recurse =>
      intro level index free
      simp only [closeFVar] at free
      exact (recurse (freeIn_lambda.mp free)).imp freeIn_lambda.mpr fun same => by omega
  | hmultiLambda arity binders body recurse =>
      intro level index free
      simp only [closeFVar] at free
      exact (recurse (freeIn_multiLambda.mp free)).imp freeIn_multiLambda.mpr fun same => by omega
  | hsubst body replacement recurseBody recurseReplacement =>
      intro level index free
      simp only [closeFVar] at free
      rcases freeIn_subst.mp free with inBody | inReplacement
      · exact (recurseBody inBody).imp (fun inside => freeIn_subst.mpr (.inl inside)) fun same => by omega
      · exact (recurseReplacement inReplacement).imp_left fun inside => freeIn_subst.mpr (.inr inside)
  | hcollection kind elements rest recurse =>
      intro level index free
      simp only [closeFVar] at free
      obtain ⟨element, member, inElement⟩ := freeIn_collection.mp free
      obtain ⟨original, inOriginal, rfl⟩ := List.mem_map.mp member
      exact (recurse original inOriginal inElement).imp_left fun inside =>
        freeIn_collection.mpr ⟨original, inOriginal, inside⟩

/-- **The variables of a pattern with names closed** past `depth` binders: its own, and the closed names'. -/
theorem freeIn_closeNamesAt {depth : ℕ} {pattern : Pattern} : ∀ {names : List String} {index : ℕ},
    FreeIn index (closeNamesAt depth names pattern) →
      FreeIn index pattern ∨ depth ≤ index ∧ index < depth + names.length
  | [], _, free => .inl free
  | name :: names, index, free => by
      simp only [closeNamesAt] at free
      rcases freeIn_closeFVar name _ free with inside | same
      · rcases freeIn_closeNamesAt inside with original | ⟨low, high⟩
        · exact .inl original
        · exact .inr ⟨low, by simp only [List.length_cons]; omega⟩
      · exact .inr ⟨by omega, by simp only [List.length_cons]; omega⟩

/-- **Renaming a pattern with a name closed** renames the pattern and the closed name's variable. -/
theorem rename_closeFVar (name : String) (pattern : Pattern) : ∀ (relabel : ℕ → ℕ) (level : ℕ),
    rename relabel (closeFVar level name pattern) = closeFVar (relabel level) name (rename relabel pattern) := by
  induction pattern using Pattern.inductionOn with
  | hbvar index =>
      intro relabel level
      simp only [closeFVar, rename_bvar]
  | hfvar other =>
      intro relabel level
      by_cases same : other = name
      · subst same
        simp only [closeFVar, beq_self_eq_true, ite_true, rename_bvar, rename_fvar]
      · simp only [closeFVar, beq_iff_eq, same, ite_false, rename_fvar]
  | happly label arguments recurse =>
      intro relabel level
      simp only [closeFVar, rename_apply, List.map_map]
      congr 1
      exact List.map_congr_left fun argument member => recurse argument member relabel level
  | hlambda binder body recurse =>
      intro relabel level
      have shifted : liftIndex 1 relabel (level + 1) = relabel level + 1 := by simp [liftIndex]
      simp only [closeFVar, rename_lambda]
      rw [recurse, shifted]
  | hmultiLambda arity binders body recurse =>
      intro relabel level
      have shifted : liftIndex arity relabel (level + arity) = relabel level + arity := by
        simp only [liftIndex, ite_eq_right (show ¬ level + arity < arity by omega), Nat.add_sub_cancel]
      simp only [closeFVar, rename_multiLambda]
      rw [recurse, shifted]
  | hsubst body replacement recurseBody recurseReplacement =>
      intro relabel level
      have shifted : liftIndex 1 relabel (level + 1) = relabel level + 1 := by simp [liftIndex]
      simp only [closeFVar, rename_subst]
      rw [recurseBody, shifted, recurseReplacement]
  | hcollection kind elements rest recurse =>
      intro relabel level
      simp only [closeFVar, rename_collection, List.map_map]
      congr 1
      exact List.map_congr_left fun element member => recurse element member relabel level

/-- **Closing two different names commutes.** -/
theorem closeFVar_comm {first second : String} (apart : first ≠ second) (pattern : Pattern) :
    ∀ firstLevel secondLevel : ℕ, closeFVar firstLevel first (closeFVar secondLevel second pattern) =
      closeFVar secondLevel second (closeFVar firstLevel first pattern) := by
  induction pattern using Pattern.inductionOn with
  | hbvar _ =>
      intro _ _
      simp only [closeFVar]
  | hfvar other =>
      intro firstLevel secondLevel
      by_cases isFirst : other = first
      · subst isFirst
        simp [closeFVar, apart]
      · by_cases isSecond : other = second
        · subst isSecond
          simp [closeFVar, isFirst]
        · simp [closeFVar, isFirst, isSecond]
  | happly _ arguments recurse =>
      intro firstLevel secondLevel
      simp only [closeFVar, List.map_map]
      congr 1
      exact List.map_congr_left fun argument member => recurse argument member _ _
  | hlambda _ body recurse =>
      intro firstLevel secondLevel
      simp only [closeFVar]
      rw [recurse]
  | hmultiLambda _ _ body recurse =>
      intro firstLevel secondLevel
      simp only [closeFVar]
      rw [recurse]
  | hsubst body replacement recurseBody recurseReplacement =>
      intro firstLevel secondLevel
      simp only [closeFVar]
      rw [recurseBody, recurseReplacement]
  | hcollection _ elements _ recurse =>
      intro firstLevel secondLevel
      simp only [closeFVar, List.map_map]
      congr 1
      exact List.map_congr_left fun element member => recurse element member _ _

/-- **Closing a name commutes with closing names apart from it.** -/
theorem closeFVar_closeNamesAt {name : String} {level depth : ℕ} {pattern : Pattern} :
    ∀ {names : List String}, name ∉ names →
      closeFVar level name (closeNamesAt depth names pattern) = closeNamesAt depth names (closeFVar level name pattern)
  | [], _ => rfl
  | other :: names, absent => by
      simp only [List.mem_cons, not_or] at absent
      simp only [closeNamesAt]
      rw [closeFVar_comm absent.1, closeFVar_closeNamesAt absent.2]

/-- An order on `count + 1` variables keeping the last in place reads the others as the order on `count` does. -/
theorem permute_append_last {count : ℕ} {order : List ℕ} (isOrder : IsOrder count order) :
    Prenex.permute (count + 1) (order ++ [count]) = Prenex.permute count order := by
  have length := isOrder.length
  funext index
  simp only [Prenex.permute]
  by_cases inside : index < count
  · rw [ite_eq_left (by omega), ite_eq_left inside, List.getD_append _ _ _ _ (by omega)]
  · rw [ite_eq_right inside]
    by_cases last : index = count
    · subst last
      rw [ite_eq_left (by omega), List.getD_append_right _ _ _ _ (by omega)]
      simp [length]
    · rw [ite_eq_right (by omega)]

/-- **The order exchanging the variables `count` and `count + 1`.** -/
theorem permute_exchange (count : ℕ) :
    Prenex.permute (count + 2) (List.range count ++ [count + 1, count]) = swapAt count := by
  funext index
  simp only [Prenex.permute, swapAt]
  by_cases inside : index < count
  · rw [ite_eq_left (by omega), List.getD_append _ _ _ _ (by simpa using inside), ite_eq_right (by omega), ite_eq_right (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_range inside]
  · by_cases exchanged : index < count + 2
    · rw [ite_eq_left exchanged, List.getD_append_right _ _ _ _ (by simpa using inside)]
      by_cases low : index = count
      · subst low
        simp
      · have high : index = count + 1 := by omega
        subst high
        simp
    · rw [ite_eq_right exchanged, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- **Closing the names of a closed pattern in another order renames their variables by an order.** -/
theorem closeNamesAt_perm {names names' : List String} (permutation : names.Perm names') :
    names.Nodup → ∃ order, IsOrder names.length order ∧ ∀ pattern : Pattern, (∀ index, ¬ FreeIn index pattern) →
      closeNamesAt 0 names' pattern = rename (Prenex.permute names.length order) (closeNamesAt 0 names pattern) := by
  induction permutation with
  | nil =>
      intro _
      refine ⟨[], List.Perm.refl _, fun pattern _ => ?_⟩
      have identity : Prenex.permute 0 [] = id := funext fun index => by simp [Prenex.permute]
      rw [List.length_nil, identity, rename_id]
  | @cons name first second permutation recurse =>
      intro distinct
      obtain ⟨order, isOrder, renames⟩ := recurse (List.nodup_cons.mp distinct).2
      refine ⟨order ++ [first.length], ?_, fun pattern closed => ?_⟩
      · show (order ++ [first.length]).Perm (List.range (first.length + 1))
        rw [List.range_succ]
        exact isOrder.append_right _
      · have length : second.length = first.length := permutation.length_eq.symm
        simp only [closeNamesAt, Nat.zero_add, List.length_cons]
        rw [renames pattern closed, length, permute_append_last isOrder, rename_closeFVar]
        congr 1
        simp [Prenex.permute]
  | swap later earlier rest =>
      intro distinct
      have apart : later ≠ earlier := by
        intro same
        subst same
        simp at distinct
      refine ⟨List.range rest.length ++ [rest.length + 1, rest.length], ?_, fun pattern closed => ?_⟩
      · show (List.range rest.length ++ [rest.length + 1, rest.length]).Perm (List.range (rest.length + 1 + 1))
        rw [List.range_succ, List.range_succ, List.append_assoc]
        exact (List.Perm.swap rest.length (rest.length + 1) []).append_left _
      · have inner : rename (swapAt rest.length) (closeNamesAt 0 rest pattern) = closeNamesAt 0 rest pattern := by
          conv_rhs => rw [← rename_id (closeNamesAt 0 rest pattern)]
          refine rename_congr _ fun index free => ?_
          rcases freeIn_closeNamesAt free with original | ⟨-, below⟩
          · exact absurd original (closed index)
          · simp only [swapAt, id]
            rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        simp only [closeNamesAt, Nat.zero_add, List.length_cons]
        rw [show rest.length + 1 + 1 = rest.length + 2 by omega, permute_exchange, rename_closeFVar,
          rename_closeFVar, inner]
        simp only [swapAt, ite_eq_right (show rest.length + 1 ≠ rest.length by omega)]
        exact closeFVar_comm apart _ _ _
  | trans first second recurseFirst recurseSecond =>
      intro distinct
      obtain ⟨order, isOrder, renames⟩ := recurseFirst distinct
      obtain ⟨order', isOrder', renames'⟩ := recurseSecond (first.nodup_iff.mp distinct)
      rw [← first.length_eq] at isOrder' renames'
      refine ⟨order.map (Prenex.permute _ order'), isOrder'.comp isOrder, fun pattern closed => ?_⟩
      rw [renames' pattern closed, renames pattern closed, rename_comp, permute_comp order' isOrder]

/-- **A name closed outside names closed in another order keeps its variable**, past theirs. -/
theorem closeNamesAt_outer_perm (outer : String) {names names' : List String} {order : List ℕ}
    (length : names'.length = names.length)
    (renames : ∀ pattern : Pattern, (∀ index, ¬ FreeIn index pattern) →
      closeNamesAt 0 names' pattern = rename (Prenex.permute names.length order) (closeNamesAt 0 names pattern))
    {pattern : Pattern} (closed : ∀ index, ¬ FreeIn index pattern) :
    closeNamesAt 0 (outer :: names') pattern =
      rename (Prenex.permute names.length order) (closeNamesAt 0 (outer :: names) pattern) := by
  simp only [closeNamesAt, Nat.zero_add]
  rw [renames pattern closed, length, rename_closeFVar]
  congr 1
  simp [Prenex.permute]

end Orders

#print axioms closeNamesAt_fvar_injective
#print axioms closeFVar_restricts
#print axioms instantiate_closeNamesAt
#print axioms closeNamesAt_perm

end Mettapedia.GSLT.Compilation.Hosting
