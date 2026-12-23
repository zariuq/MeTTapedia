module

public import Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform.Bindings
public import Mettapedia.OSLF.MeTTaIL.DerivedContexts
public import Mettapedia.OSLF.Framework.RedexPosition

/-!
# Positions in a pattern, on codes

Positions are those of `RedexPosition`: lists of indices into the children of a pattern, read from the top. The
children of a pattern are its parts on codes (`children_eq_parts`), and plugging at a position splices the plugged
child into each node above it (`plug_cons`). The subterm at a position and plugging at a position are computable on
codes (`subtermAt_computable`, `plug_computable`). Filling one-hole contexts is plugging at positions: two patterns
are the fills of one context at two patterns exactly when, at some position, the first has the first pattern and
plugging the second there gives the second (`fill_iff_position`). So a position names the context of an equation
step without coding contexts.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform

open Mettapedia.Computability
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.PatternCode
open Mettapedia.OSLF.MeTTaIL.DerivedContexts (OneHoleContext)
open Mettapedia.OSLF.MeTTaIL.EngineCoded (parts_computable withParts_computable)
open Mettapedia.OSLF.Framework
open CodeComputable

/-! ## Children are parts -/

theorem children_eq_parts (pattern : Pattern) : RedexPosition.children pattern = parts pattern := by
  cases pattern <;> rfl

/-- The parts of a node with the one at an index replaced. -/
def spliced (pattern : Pattern) (index : ℕ) (replaced : Pattern) : Pattern :=
  withParts pattern ((parts pattern).take index ++ replaced :: (parts pattern).drop (index + 1))

/-- Replacing a child that is there splices the replacement into the parts. -/
theorem withChildAt_eq_spliced : ∀ (pattern : Pattern) (index : ℕ) (replaced : Pattern),
    index < (parts pattern).length →
      RedexPosition.withChildAt pattern index replaced = some (spliced pattern index replaced)
  | .bvar _, _, _, inside => by simp [parts] at inside
  | .fvar _, _, _, inside => by simp [parts] at inside
  | .apply label arguments, index, replaced, inside => by
    simp only [parts] at inside
    simp only [RedexPosition.withChildAt, inside, ite_true, spliced, parts, withParts,
      List.set_eq_take_append_cons_drop]
  | .lambda _ _, 0, _, _ => rfl
  | .lambda _ _, _ + 1, _, inside => by simp [parts] at inside
  | .multiLambda _ _ _, 0, _, _ => rfl
  | .multiLambda _ _ _, _ + 1, _, inside => by simp [parts] at inside
  | .subst _ _, 0, _, _ => rfl
  | .subst _ _, 1, _, _ => rfl
  | .subst _ _, _ + 2, _, inside => by simp [parts] at inside
  | .collection kind elements rest, index, replaced, inside => by
    simp only [parts] at inside
    simp only [RedexPosition.withChildAt, inside, ite_true, spliced, parts, withParts,
      List.set_eq_take_append_cons_drop]

theorem subtermAt_cons (pattern : Pattern) (index : ℕ) (path : List ℕ) :
    RedexPosition.subtermAt pattern (index :: path) =
      (parts pattern)[index]?.bind fun part => RedexPosition.subtermAt part path := by
  rw [RedexPosition.subtermAt, RedexPosition.childAt, children_eq_parts]

/-- **Plugging below a child is plugging into the child, spliced into the node.** -/
theorem plug_cons (pattern : Pattern) (index : ℕ) (path : List ℕ) (replacement : Pattern) :
    RedexPosition.plug pattern (index :: path) replacement =
      (parts pattern)[index]?.bind fun part =>
        (RedexPosition.plug part path replacement).map (spliced pattern index) := by
  rw [RedexPosition.plug, RedexPosition.childAt, children_eq_parts]
  cases found : (parts pattern)[index]? with
  | none => rfl
  | some part =>
    have inside : index < (parts pattern).length := (List.getElem?_eq_some_iff.mp found).1
    simp only [Option.bind_some]
    cases RedexPosition.plug part path replacement with
    | none => rfl
    | some replaced =>
      simp only [Option.bind_some, Option.map_some, withChildAt_eq_spliced pattern index replaced inside]

/-- A position in the pattern `F(x, G(y))` and one outside it. -/
theorem subtermAt_example :
    RedexPosition.subtermAt (.apply "F" [.fvar "x", .apply "G" [.fvar "y"]]) [1, 0] = some (.fvar "y") ∧
      RedexPosition.subtermAt (.apply "F" [.fvar "x"]) [1] = none := by
  decide

/-- Plugging at a position in `F(x, G(y))`, and at a position outside it. -/
theorem plug_example :
    RedexPosition.plug (.apply "F" [.fvar "x", .apply "G" [.fvar "y"]]) [1, 0] (.fvar "z") =
        some (.apply "F" [.fvar "x", .apply "G" [.fvar "z"]]) ∧
      RedexPosition.plug (.fvar "x") [0] (.fvar "z") = none := by
  decide

/-! ## Contexts are positions -/

/-- The position of the hole of a context. -/
def holePosition : OneHoleContext → List ℕ
  | .hole => []
  | .apply _ before inner _ => before.length :: holePosition inner
  | .lambda _ inner => 0 :: holePosition inner
  | .multiLambda _ _ inner => 0 :: holePosition inner
  | .substBody inner _ => 0 :: holePosition inner
  | .substReplacement _ inner => 1 :: holePosition inner
  | .collection _ before inner _ _ => before.length :: holePosition inner

theorem getElem?_middle {α : Type} (before after : List α) (middle : α) :
    (before ++ middle :: after)[before.length]? = some middle := by
  simp

theorem take_middle {α : Type} (before after : List α) (middle : α) :
    (before ++ middle :: after).take before.length = before := by
  simp

theorem drop_middle {α : Type} (before after : List α) (middle : α) :
    (before ++ middle :: after).drop (before.length + 1) = after := by
  simp

/-- **The fill of a context has the filled pattern at the hole's position.** -/
theorem subtermAt_fill : ∀ (context : OneHoleContext) (pattern : Pattern),
    RedexPosition.subtermAt (context.fill pattern) (holePosition context) = some pattern
  | .hole, _ => rfl
  | .apply _ before inner after, pattern => by
      simp only [OneHoleContext.fill, holePosition, subtermAt_cons, parts, getElem?_middle, Option.bind_some]
      exact subtermAt_fill inner pattern
  | .lambda _ inner, pattern => by
      simp only [OneHoleContext.fill, holePosition, subtermAt_cons, parts, List.getElem?_cons_zero,
        Option.bind_some]
      exact subtermAt_fill inner pattern
  | .multiLambda _ _ inner, pattern => by
      simp only [OneHoleContext.fill, holePosition, subtermAt_cons, parts, List.getElem?_cons_zero,
        Option.bind_some]
      exact subtermAt_fill inner pattern
  | .substBody inner _, pattern => by
      simp only [OneHoleContext.fill, holePosition, subtermAt_cons, parts, List.getElem?_cons_zero,
        Option.bind_some]
      exact subtermAt_fill inner pattern
  | .substReplacement _ inner, pattern => by
      simp only [OneHoleContext.fill, holePosition, subtermAt_cons, parts, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.bind_some]
      exact subtermAt_fill inner pattern
  | .collection _ before inner after _, pattern => by
      simp only [OneHoleContext.fill, holePosition, subtermAt_cons, parts, getElem?_middle, Option.bind_some]
      exact subtermAt_fill inner pattern

/-- **Plugging at the hole's position fills the context with the plugged pattern.** -/
theorem plug_fill : ∀ (context : OneHoleContext) (pattern replacement : Pattern),
    RedexPosition.plug (context.fill pattern) (holePosition context) replacement = some (context.fill replacement)
  | .hole, _, _ => rfl
  | .apply _ before inner after, pattern, replacement => by
      simp only [OneHoleContext.fill, holePosition, plug_cons, parts, getElem?_middle, Option.bind_some,
        plug_fill inner pattern replacement, Option.map_some, spliced, take_middle, drop_middle, withParts]
  | .lambda _ inner, pattern, replacement => by
      simp only [OneHoleContext.fill, holePosition, plug_cons, parts, List.getElem?_cons_zero, Option.bind_some,
        plug_fill inner pattern replacement, Option.map_some, spliced, withParts]
      rfl
  | .multiLambda _ _ inner, pattern, replacement => by
      simp only [OneHoleContext.fill, holePosition, plug_cons, parts, List.getElem?_cons_zero, Option.bind_some,
        plug_fill inner pattern replacement, Option.map_some, spliced, withParts]
      rfl
  | .substBody inner _, pattern, replacement => by
      simp only [OneHoleContext.fill, holePosition, plug_cons, parts, List.getElem?_cons_zero, Option.bind_some,
        plug_fill inner pattern replacement, Option.map_some, spliced, withParts]
      rfl
  | .substReplacement _ inner, pattern, replacement => by
      simp only [OneHoleContext.fill, holePosition, plug_cons, parts, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.bind_some, plug_fill inner pattern replacement, Option.map_some, spliced,
        withParts]
      rfl
  | .collection _ before inner after _, pattern, replacement => by
      simp only [OneHoleContext.fill, holePosition, plug_cons, parts, getElem?_middle, Option.bind_some,
        plug_fill inner pattern replacement, Option.map_some, spliced, take_middle, drop_middle, withParts]

theorem take_append_getElem_drop {α : Type} (items : List α) (index : ℕ) (inside : index < items.length) :
    items.take index ++ items[index] :: items.drop (index + 1) = items := by
  rw [List.getElem_cons_drop]
  exact List.take_append_drop index items

/-- **A subterm at a position and the pattern plugged there are the fills of one context.** -/
theorem context_of_position : ∀ (path : List ℕ) (pattern part replacement replaced : Pattern),
    RedexPosition.subtermAt pattern path = some part → RedexPosition.plug pattern path replacement = some replaced →
      ∃ context : OneHoleContext, context.fill part = pattern ∧ context.fill replacement = replaced
  | [], pattern, part, replacement, replaced, found, made => by
      simp only [RedexPosition.subtermAt, Option.some.injEq] at found
      simp only [RedexPosition.plug, Option.some.injEq] at made
      exact ⟨.hole, found.symm, made⟩
  | index :: path, pattern, part, replacement, replaced, found, made => by
      rw [subtermAt_cons] at found
      rw [plug_cons] at made
      obtain ⟨child, atIndex, below⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨child', atIndex', rebuilt⟩ := Option.bind_eq_some_iff.mp made
      rw [atIndex, Option.some.injEq] at atIndex'
      subst atIndex'
      obtain ⟨replacedChild, childMade, rfl⟩ := Option.map_eq_some_iff.mp rebuilt
      obtain ⟨inner, innerFill, innerMade⟩ :=
        context_of_position path child part replacement replacedChild below childMade
      obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp atIndex
      cases pattern with
      | bvar _ => simp [parts] at inside
      | fvar _ => simp [parts] at inside
      | apply label arguments =>
          refine ⟨.apply label (arguments.take index) inner (arguments.drop (index + 1)), ?_, ?_⟩
          · simp only [OneHoleContext.fill, innerFill]
            exact congrArg _ (take_append_getElem_drop arguments index inside)
          · simp only [OneHoleContext.fill, innerMade, spliced, parts, withParts]
      | lambda binder body =>
          have zero : index = 0 := by simp [parts] at inside; omega
          subst zero
          exact ⟨.lambda binder inner, by simp [OneHoleContext.fill, innerFill, parts],
            by simp [OneHoleContext.fill, innerMade, spliced, parts, withParts]⟩
      | multiLambda arity binders body =>
          have zero : index = 0 := by simp [parts] at inside; omega
          subst zero
          exact ⟨.multiLambda arity binders inner, by simp [OneHoleContext.fill, innerFill, parts],
            by simp [OneHoleContext.fill, innerMade, spliced, parts, withParts]⟩
      | subst body replacement' =>
          have small : index < 2 := by simpa [parts] using inside
          match index, small with
          | 0, _ =>
              exact ⟨.substBody inner replacement', by simp [OneHoleContext.fill, innerFill, parts],
                by simp [OneHoleContext.fill, innerMade, spliced, parts, withParts]⟩
          | 1, _ =>
              exact ⟨.substReplacement body inner, by simp [OneHoleContext.fill, innerFill, parts],
                by simp [OneHoleContext.fill, innerMade, spliced, parts, withParts]⟩
      | collection kind elements rest =>
          refine ⟨.collection kind (elements.take index) inner (elements.drop (index + 1)) rest, ?_, ?_⟩
          · simp only [OneHoleContext.fill, innerFill]
            exact congrArg (fun items => Pattern.collection kind items rest)
              (take_append_getElem_drop elements index inside)
          · simp only [OneHoleContext.fill, innerMade, spliced, parts, withParts]

/-- **Fills of one context are plugs at one position.** -/
theorem fill_iff_position (part replacement pattern replaced : Pattern) :
    (∃ context : OneHoleContext, context.fill part = pattern ∧ context.fill replacement = replaced) ↔
      ∃ path, RedexPosition.subtermAt pattern path = some part ∧
        RedexPosition.plug pattern path replacement = some replaced := by
  constructor
  · rintro ⟨context, rfl, rfl⟩
    exact ⟨holePosition context, subtermAt_fill context part, plug_fill context part replacement⟩
  · rintro ⟨path, found, made⟩
    exact context_of_position path pattern part replacement replaced found made

/-! ## Positions on codes -/

/-- One step down a position: the part at the index, with the node and the index recorded. -/
def descend (state : Option (Pattern × List (Pattern × ℕ))) (index : ℕ) : Option (Pattern × List (Pattern × ℕ)) :=
  state.bind fun current => (parts current.1)[index]?.map fun part => (part, current.2 ++ [(current.1, index)])

/-- The part at a position with the nodes above it, by recursion on the position. -/
def walk : Pattern → List ℕ → Option (Pattern × List (Pattern × ℕ))
  | pattern, [] => some (pattern, [])
  | pattern, index :: path => (parts pattern)[index]?.bind fun part =>
      (walk part path).map fun found => (found.1, (pattern, index) :: found.2)

/-- Rebuild the nodes above a position around a replacement. -/
def rebuild (nodes : List (Pattern × ℕ)) (replacement : Pattern) : Pattern :=
  nodes.foldr (fun node replaced => spliced node.1 node.2 replaced) replacement

theorem descend_none : ∀ path : List ℕ, path.foldl descend none = none
  | [] => rfl
  | _ :: path => descend_none path

theorem foldl_descend : ∀ (path : List ℕ) (pattern : Pattern) (above : List (Pattern × ℕ)),
    path.foldl descend (some (pattern, above)) =
      (walk pattern path).map fun found => (found.1, above ++ found.2)
  | [], pattern, above => by simp [walk]
  | index :: path, pattern, above => by
      simp only [List.foldl_cons, descend, Option.bind_some, walk]
      cases (parts pattern)[index]? with
      | none => simpa using descend_none path
      | some part =>
          simp only [Option.map_some, Option.bind_some]
          rw [foldl_descend path part (above ++ [(pattern, index)])]
          cases walk part path <;> simp

theorem walk_subterm : ∀ (pattern : Pattern) (path : List ℕ),
    (walk pattern path).map Prod.fst = RedexPosition.subtermAt pattern path
  | pattern, [] => rfl
  | pattern, index :: path => by
      simp only [walk, subtermAt_cons]
      cases (parts pattern)[index]? with
      | none => rfl
      | some part =>
          simp only [Option.bind_some, ← walk_subterm part path]
          cases walk part path <;> rfl

theorem walk_plug : ∀ (pattern : Pattern) (path : List ℕ) (replacement : Pattern),
    (walk pattern path).map (fun found => rebuild found.2 replacement) =
      RedexPosition.plug pattern path replacement
  | pattern, [], replacement => rfl
  | pattern, index :: path, replacement => by
      simp only [walk, plug_cons]
      cases (parts pattern)[index]? with
      | none => rfl
      | some part =>
          simp only [Option.bind_some, ← walk_plug part path replacement]
          cases walk part path <;> rfl

theorem descend_computable :
    CodeComputable fun x : Option (Pattern × List (Pattern × ℕ)) × ℕ => descend x.1 x.2 :=
  (bindOf (fun (x : Option (Pattern × List (Pattern × ℕ)) × ℕ) (current : Pattern × List (Pattern × ℕ)) =>
      (parts current.1)[x.2]?.map fun part => (part, current.2 ++ [(current.1, x.2)])) fst
    (option_map (getElem?_computable (parts_computable.comp (fst.comp snd)) (snd.comp fst))
      (pair snd (list_append (snd.comp (snd.comp fst)) (list_cons (pair (fst.comp (snd.comp fst)) (snd.comp (fst.comp fst)))
        (const [])))))).of_eq fun _ => rfl

theorem walk_computable : CodeComputable₂ walk :=
  ((option_map (image := fun (_ : Pattern × List ℕ) (found : Pattern × List (Pattern × ℕ)) => (found.1, found.2))
      (list_foldl (members := fun x : Pattern × List ℕ => x.2) (start := fun x => some (x.1, []))
        (step := fun _ state index => descend state index) snd (option_some (pair fst (const [])))
        (descend_computable.comp (pair (fst.comp snd) (snd.comp snd))))
      (pair (fst.comp snd) (snd.comp snd))).of_eq fun x => by
    rw [foldl_descend x.2 x.1 []]
    cases walk x.1 x.2 <;> rfl)

theorem spliced_computable : CodeComputable fun x : Pattern × ℕ × Pattern => spliced x.1 x.2.1 x.2.2 :=
  withParts_computable.comp (pair fst (list_append (list_take (fst.comp snd) (parts_computable.comp fst))
    (list_cons (snd.comp snd) (list_drop (nat_add (fst.comp snd) (const 1)) (parts_computable.comp fst)))))

theorem rebuild_computable : CodeComputable₂ rebuild :=
  list_foldr (members := fun x : List (Pattern × ℕ) × Pattern => x.1) (start := fun x => x.2)
    (step := fun _ node replaced => spliced node.1 node.2 replaced) fst snd
    (spliced_computable.comp (pair (fst.comp (fst.comp snd)) (pair (snd.comp (fst.comp snd)) (snd.comp snd))))

/-- **The subterm at a position is computable on codes.** -/
theorem subtermAt_computable : CodeComputable₂ RedexPosition.subtermAt :=
  (option_map (image := fun _ (found : Pattern × List (Pattern × ℕ)) => found.1) walk_computable
    (fst.comp snd)).of_eq fun x => walk_subterm x.1 x.2

/-- **Plugging at a position is computable on codes.** -/
theorem plug_computable :
    CodeComputable fun x : Pattern × List ℕ × Pattern => RedexPosition.plug x.1 x.2.1 x.2.2 :=
  (option_map (image := fun (x : Pattern × List ℕ × Pattern) (found : Pattern × List (Pattern × ℕ)) =>
      rebuild found.2 x.2.2) (walk_computable.comp (pair fst (fst.comp snd)))
    (rebuild_computable.comp (pair (snd.comp snd) (snd.comp (snd.comp fst))))).of_eq fun x =>
    walk_plug x.1 x.2.1 x.2.2

#print axioms fill_iff_position
#print axioms subtermAt_computable
#print axioms plug_computable

end Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform
