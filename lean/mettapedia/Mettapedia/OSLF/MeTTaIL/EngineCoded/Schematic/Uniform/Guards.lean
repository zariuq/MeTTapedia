module

public import Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform.Frames

/-!
# Base premises at a frame, on codes, with the frame and the premise as inputs

A base premise is a freshness condition or a relation query. A freshness condition reads its subject at the frame,
after opening the parameters its metavariables are declared to depend on (`ReferenceStep.Guard.Support`); a query
offers its instantiated arguments to the relations and reads the returned tuples back through the frame. With the
frame, the bindings and the premise as inputs, and a family of environments whose tuples are computable on codes,
both are computable on codes (`fresh_computable'`, `query_computable'`, `observe_computable'`). The free names of a
pattern (`freeFvarNames_computable`) and the places of its occurrences (`places_computable`) are computable on codes,
and the places do not depend on the capture the occurrences are given (`places_capture`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform

open Mettapedia.Computability
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match (Bindings captureDepth mergeBindings)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.PatternCode
open Mettapedia.OSLF.MeTTaIL.PatternCode.CodeComputable'
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (Frame Address moveBVars)
open Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec (SpineOccurrence spineOccurrences spineOccurrencesList)
open Mettapedia.OSLF.MeTTaIL.EngineCoded (stringBEq lookup_computable mergeBindings_computable captureDepth_computable
  optionString_casesOn nat_max)
open CodeComputable

/-! ## Free names -/

/-- The free names of a node from those of its parts. -/
def namesCombine (pattern : Pattern) (values : List (List String)) : List String :=
  @Pattern.casesOn (fun _ => List String) pattern (fun _ => []) (fun name => [name]) (fun _ _ => values.flatten)
    (fun _ _ => values.flatten) (fun _ _ _ => values.flatten) (fun _ _ => values.flatten)
    (fun _ _ rest => values.flatten ++ rest.toList)

theorem names_node (p : ℕ × List ℕ × ℕ) (pattern : Pattern) :
    pattern.freeFvarNames = namesCombine pattern ((placeCalls p pattern).map fun call => call.2.freeFvarNames) := by
  have mapped : (placeCalls p pattern).map (fun call => call.2.freeFvarNames) =
      (parts pattern).map Pattern.freeFvarNames := by
    simp only [placeCalls, List.map_map, Function.comp_def]
    exact map_range_getD Pattern.freeFvarNames (parts pattern) (.bvar 0)
  rw [mapped]
  cases pattern <;> simp [Pattern.freeFvarNames, namesCombine, parts, List.flatMap_def]

theorem optionStringToList : CodeComputable fun rest : Option String => rest.toList :=
  (optionString_casesOn (onNone := fun _ => ([] : List String)) (onSome := fun _ name => [name]) CodeComputable.id
    (const []) (list_cons snd (const []))).of_eq fun rest => by cases rest <;> rfl

theorem namesCombine_computable :
    CodeComputable fun x : (ℕ × List ℕ × ℕ) × Pattern × List (List String) => namesCombine x.2.1 x.2.2 := by
  have flat : CodeComputable fun x : (ℕ × List ℕ × ℕ) × Pattern × List (List String) => x.2.2.flatten :=
    list_flatten (snd.comp snd)
  exact (casesOn (pattern := fun x : (ℕ × List ℕ × ℕ) × Pattern × List (List String) => x.2.1)
    (onBVar := fun _ _ => ([] : List String)) (onFVar := fun _ name => [name])
    (onApply := fun x _ _ => x.2.2.flatten) (onLambda := fun x _ _ => x.2.2.flatten)
    (onMultiLambda := fun x _ _ _ => x.2.2.flatten) (onSubst := fun x _ _ => x.2.2.flatten)
    (onCollection := fun x _ _ rest => x.2.2.flatten ++ rest.toList) (fst.comp snd) (const [])
    (list_cons snd (const [])) (flat.comp fst) (flat.comp fst) (flat.comp fst) (flat.comp fst)
    (list_append (flat.comp fst) (optionStringToList.comp (snd.comp (snd.comp snd))))).of_eq fun _ => rfl

/-- **The free names of a pattern are computable on codes.** -/
theorem freeFvarNames_computable : CodeComputable Pattern.freeFvarNames :=
  ((structural (value := fun (_ : ℕ × List ℕ × ℕ) (pattern : Pattern) => pattern.freeFvarNames)
    (calls := placeCalls) (combine := fun _ pattern values => namesCombine pattern values) names_node
    placeCalls_smaller placeCalls_computable namesCombine_computable).comp
    (pair (const ((0 : ℕ), ([] : List ℕ), (0 : ℕ))) CodeComputable.id)).of_eq fun _ => rfl

/-! ## The places of the occurrences of a pattern -/

/-- The name, child address and depth of an occurrence. -/
def placeOf (entry : SpineOccurrence) : String × List ℕ × ℕ :=
  (entry.occurrence.name, entry.occurrence.path, entry.depth)

theorem spineOccurrencesList_eq (capture : String → ℕ) (site : RulePatternSite) (path : List ℕ) (depth : ℕ) :
    ∀ (i : ℕ) (patterns : List Pattern), spineOccurrencesList capture site path depth i patterns =
      ((List.range patterns.length).map fun j =>
        spineOccurrences capture site (path ++ [i + j]) depth (patterns.getD j (.bvar 0))).flatten
  | _, [] => by simp [spineOccurrencesList]
  | i, pattern :: patterns => by
      rw [spineOccurrencesList, spineOccurrencesList_eq capture site path depth (i + 1) patterns, List.length_cons,
        List.range_succ_eq_map, List.map_cons, List.flatten_cons]
      simp only [Nat.add_zero, List.getD_cons_zero, List.map_map, Function.comp_def, List.getD_cons_succ]
      have shifted : ∀ j : ℕ, i + 1 + j = i + (j + 1) := fun j => by omega
      simp only [shifted]

/-- The places of the occurrences of a node from those of its parts. -/
def placesCombine (p : RulePatternSite × List ℕ × ℕ) (pattern : Pattern)
    (values : List (List (String × List ℕ × ℕ))) : List (String × List ℕ × ℕ) :=
  @Pattern.casesOn (fun _ => List (String × List ℕ × ℕ)) pattern (fun _ => []) (fun name => [(name, p.2.1, p.2.2)])
    (fun _ _ => values.flatten) (fun _ _ => values.flatten) (fun _ _ _ => values.flatten) (fun _ _ => values.flatten)
    (fun _ elements rest => values.flatten ++ rest.toList.map fun name => (name, p.2.1 ++ [elements.length], p.2.2))

theorem places_node (capture : String → ℕ) (p : RulePatternSite × List ℕ × ℕ) (pattern : Pattern) :
    (spineOccurrences capture p.1 p.2.1 p.2.2 pattern).map placeOf = placesCombine p pattern
      ((placeCalls p pattern).map fun call => (spineOccurrences capture call.1.1 call.1.2.1 call.1.2.2 call.2).map
        placeOf) := by
  rcases p with ⟨site, path, depth⟩
  cases pattern with
  | bvar => simp [spineOccurrences, placesCombine]
  | fvar => simp [spineOccurrences, placesCombine, placeOf]
  | apply label arguments =>
      simp only [spineOccurrences, spineOccurrencesList_eq, placesCombine, placeCalls, parts, partBinders,
        getD_map_const, Nat.add_zero, Nat.zero_add, List.map_flatten, List.map_map, Function.comp_def]
  | lambda binder body =>
      simp [spineOccurrences, placesCombine, placeCalls, parts, partBinders]
  | multiLambda arity binders body =>
      simp [spineOccurrences, placesCombine, placeCalls, parts, partBinders]
  | subst body replacement =>
      simp only [spineOccurrences, placesCombine, placeCalls, parts, partBinders, List.length_cons,
        List.length_nil, List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
        List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero, List.cons_append, List.map_append,
        List.flatten_cons, List.flatten_nil, List.append_nil]
  | collection kind elements rest =>
      simp only [spineOccurrences, spineOccurrencesList_eq, placesCombine, placeCalls, parts, partBinders,
        getD_map_const, Nat.add_zero, Nat.zero_add, List.map_append, List.map_flatten, List.map_map,
        Function.comp_def]
      cases rest <;> rfl

/-- **The places of the occurrences of a pattern do not depend on the capture they are given.** -/
theorem places_capture (first second : String → ℕ) : ∀ (n : ℕ) (p : RulePatternSite × List ℕ × ℕ) (pattern : Pattern),
    patternCode pattern < n →
      (spineOccurrences first p.1 p.2.1 p.2.2 pattern).map placeOf =
        (spineOccurrences second p.1 p.2.1 p.2.2 pattern).map placeOf
  | 0, _, _, below => absurd below (Nat.not_lt_zero _)
  | n + 1, p, pattern, below => by
      rw [places_node first, places_node second]
      congr 1
      apply List.map_congr_left
      intro call member
      exact places_capture first second n call.1 call.2
        (Nat.lt_of_lt_of_le (placeCalls_smaller p pattern call member) (Nat.lt_succ_iff.mp below))

theorem placesCombine_computable :
    CodeComputable fun x : (RulePatternSite × List ℕ × ℕ) × Pattern × List (List (String × List ℕ × ℕ)) =>
      placesCombine x.1 x.2.1 x.2.2 := by
  have flat : CodeComputable fun x : (RulePatternSite × List ℕ × ℕ) × Pattern × List (List (String × List ℕ × ℕ)) =>
      x.2.2.flatten := list_flatten (snd.comp snd)
  exact (casesOn (pattern := fun x : (RulePatternSite × List ℕ × ℕ) × Pattern × List (List (String × List ℕ × ℕ)) =>
      x.2.1)
    (onBVar := fun _ _ => ([] : List (String × List ℕ × ℕ))) (onFVar := fun x name => [(name, x.1.2.1, x.1.2.2)])
    (onApply := fun x _ _ => x.2.2.flatten) (onLambda := fun x _ _ => x.2.2.flatten)
    (onMultiLambda := fun x _ _ _ => x.2.2.flatten) (onSubst := fun x _ _ => x.2.2.flatten)
    (onCollection := fun x _ elements rest => x.2.2.flatten ++ rest.toList.map fun name =>
      (name, x.1.2.1 ++ [elements.length], x.1.2.2))
    (fst.comp snd) (const [])
    (list_cons (pair snd (pair (fst.comp (snd.comp (fst.comp fst))) (snd.comp (snd.comp (fst.comp fst))))) (const []))
    (flat.comp fst) (flat.comp fst) (flat.comp fst) (flat.comp fst)
    (list_append (flat.comp fst) (list_map (optionStringToList.comp (snd.comp (snd.comp snd)))
      (pair snd (pair (list_append (fst.comp (snd.comp (fst.comp (fst.comp fst))))
        (list_cons (list_length (fst.comp (snd.comp (snd.comp fst)))) (const [])))
        (snd.comp (snd.comp (fst.comp (fst.comp fst))))))))).of_eq fun _ => rfl

/-- **The places of the occurrences of a pattern are computable on codes** in the site, the address, the depth and
the pattern. -/
theorem places_computable :
    CodeComputable fun x : (RulePatternSite × List ℕ × ℕ) × Pattern =>
      (spineOccurrences (fun _ => 0) x.1.1 x.1.2.1 x.1.2.2 x.2).map placeOf :=
  structural (value := fun (p : RulePatternSite × List ℕ × ℕ) pattern =>
      (spineOccurrences (fun _ => 0) p.1 p.2.1 p.2.2 pattern).map placeOf)
    (calls := placeCalls) (combine := placesCombine) (places_node _) placeCalls_smaller placeCalls_computable
    placesCombine_computable

/-! ## The support of a subject -/

theorem takeWhile_eq_foldr {β : Type} (test : β → Bool) : ∀ members : List β,
    members.takeWhile test = members.foldr (fun member kept => if test member then member :: kept else []) []
  | [] => rfl
  | member :: members => by
      rw [List.takeWhile_cons, List.foldr_cons, takeWhile_eq_foldr test members]

theorem lookup_eq_find {β : Type} (name : String) : ∀ entries : List (String × β),
    entries.lookup name = (entries.find? fun entry => name == entry.1).map Prod.snd
  | [] => rfl
  | (key, value) :: entries => by
      simp only [List.lookup, List.find?_cons]
      cases same : name == key <;> simp [lookup_eq_find name entries]

theorem lookupNat_computable : CodeComputable fun x : List (String × ℕ) × String => x.1.lookup x.2 :=
  (option_map (image := fun (_ : List (String × ℕ) × String) (entry : String × ℕ) => entry.2)
    (list_find? (test := fun (x : List (String × ℕ) × String) (entry : String × ℕ) => x.2 == entry.1) fst
      (stringBEq.comp (pair (snd.comp fst) (fst.comp snd)))) (snd.comp snd)).of_eq fun x =>
    (lookup_eq_find x.2 x.1).symm

theorem total_computable : CodeComputable ReferenceStep.Guard.Support.total :=
  list_sum (list_map CodeComputable.id (snd.comp snd))

theorem offset_computable : CodeComputable₂ ReferenceStep.Guard.Support.offset :=
  (total_computable.comp (list_foldr (start := fun _ => ([] : List (String × ℕ)))
    (step := fun (x : List (String × ℕ) × String) (member : String × ℕ) (kept : List (String × ℕ)) =>
      if (member.1 != x.2) = true then member :: kept else []) fst (const [])
    (CodeComputable.ite (CodeComputable.not (stringBEq.comp (pair (fst.comp (fst.comp snd)) (snd.comp fst))))
      (list_cons (fst.comp snd) (snd.comp snd)) (const [])))).of_eq fun x => by
    simp only [ReferenceStep.Guard.Support.offset]
    rw [takeWhile_eq_foldr]

theorem slot_computable :
    CodeComputable fun x : ℕ × ℕ × ℕ × ℕ => ReferenceStep.Guard.Support.slot x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  (CodeComputable.ite (nat_lt (snd.comp (snd.comp snd)) (nat_sub fst (fst.comp (snd.comp snd))))
    (nat_add (nat_add (fst.comp (snd.comp snd)) (fst.comp snd)) (snd.comp (snd.comp snd)))
    (nat_sub (nat_add (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd))) fst)).of_eq fun x => by
    by_cases inside : x.2.2.2 < x.1 - x.2.2.1 <;> simp [ReferenceStep.Guard.Support.slot, inside]

theorem supportArguments_computable :
    CodeComputable fun x : List (String × ℕ) × String × ℕ =>
      ReferenceStep.Guard.Support.arguments x.1 x.2.1 x.2.2 := by
  have width : CodeComputable fun x : List (String × ℕ) × String × ℕ => (x.1.lookup x.2.1).getD 0 :=
    option_getD (lookupNat_computable.comp (pair fst (fst.comp snd))) (const 0)
  exact (list_map (image := fun (x : List (String × ℕ) × String × ℕ) (i : ℕ) =>
      Pattern.bvar (ReferenceStep.Guard.Support.slot ((x.1.lookup x.2.1).getD 0)
        (ReferenceStep.Guard.Support.offset x.1 x.2.1) x.2.2 i))
    (list_range width)
    (bvar (slot_computable.comp (pair (width.comp fst) (pair (offset_computable.comp (pair (fst.comp fst)
      (fst.comp (snd.comp fst)))) (pair (snd.comp (snd.comp fst)) snd)))))).of_eq fun _ => rfl

theorem supplied_computable :
    CodeComputable fun x : RuleBindingSpec × RulePatternSite × String × List ℕ =>
      ReferenceStep.Guard.Support.supplied x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  list_any (test := fun (x : RuleBindingSpec × RulePatternSite × String × List ℕ) (o : MetavariableOccurrence) =>
      o.site == x.2.1 && o.name == x.2.2.1 && o.path == x.2.2.2) (spec_occurrences.comp fst)
    (CodeComputable.and (CodeComputable.and (siteBEq.comp (pair (occurrence_site.comp snd) (fst.comp (snd.comp fst))))
      (stringBEq.comp (pair (occurrence_name.comp snd) (fst.comp (snd.comp (snd.comp fst))))))
      (natListBEq.comp (pair (occurrence_path.comp snd) (snd.comp (snd.comp (snd.comp fst))))))

theorem layout_computable : CodeComputable₂ ReferenceStep.Guard.Support.layout := by
  have entry : CodeComputable fun y : (Address × List String) × String × List TypeExpr =>
      if (y.1.2.contains y.2.1 && !y.1.1.locals.contains y.2.1) = true then some (y.2.1, y.2.2.length)
      else none :=
    CodeComputable.ite (CodeComputable.and (list_contains stringCode_injective' (snd.comp fst) (fst.comp snd))
        (CodeComputable.not (list_contains stringCode_injective' (address_locals.comp (fst.comp fst)) (fst.comp snd))))
      (option_some (pair (fst.comp snd) (list_length (snd.comp snd)))) option_none
  refine (list_filterMap (image := fun (x : Address × List String) (d : String × List TypeExpr) =>
      if (x.2.contains d.1 && !x.1.locals.contains d.1) = true then some (d.1, d.2.length) else none)
    (spec_dependencies.comp (address_spec.comp fst)) entry).of_eq fun x => ?_
  simp only [ReferenceStep.Guard.Support.layout]

/-- What a support extension reads: the address, the layout, the places and the extension. -/
abbrev ExtendInput := Address × List (String × ℕ) × List (String × List ℕ × ℕ) × ℕ

/-- The site of the first argument of the premise at an address. -/
theorem premiseSite_computable : CodeComputable fun x : ℕ × ℕ × ℕ => RulePatternSite.premise x.1 x.2.1 x.2.2 :=
  ⟨fun n => Nat.pair 2 n, Primrec₂.natPair.to_comp.comp (Computable.const 2) Computable.id, fun _ => rfl⟩

/-- The depth recorded for an occurrence among the places of a subject. -/
def placeDepth (places : List (String × List ℕ × ℕ)) (o : MetavariableOccurrence) : ℕ :=
  ((places.find? fun p => p.1 == o.name && p.2.1 == o.path).map fun p => p.2.2).getD 0

/-- An occurrence given at the subject's site, its arguments weakened under the new block. -/
def weakened (x : ExtendInput) (o : MetavariableOccurrence) : MetavariableOccurrence :=
  if o.site == RulePatternSite.premise x.1.index x.1.nested 0 then
    ⟨o.name, o.site, o.path, o.arguments.map (Substitution.liftBVars (placeDepth x.2.2.1 o) x.2.2.2)⟩
  else o

/-- An implicit occurrence added at a place not yet supplied. -/
def added (x : ExtendInput) (place : String × List ℕ × ℕ) : Option MetavariableOccurrence :=
  if ((x.2.1.lookup place.1).isSome && !ReferenceStep.Guard.Support.supplied x.1.spec
      (.premise x.1.index x.1.nested 0) place.1 place.2.1) = true then
    some ⟨place.1, .premise x.1.index x.1.nested 0, place.2.1,
      ReferenceStep.Guard.Support.arguments x.2.1 place.1 place.2.2⟩
  else none

theorem extend_eq (x : ExtendInput) :
    ReferenceStep.Guard.Support.extend x.1 x.2.1 x.2.2.1 x.2.2.2 =
      ⟨x.1.rule, ⟨x.1.spec.dependencies, x.1.spec.occurrences.map (weakened x) ++ x.2.2.1.filterMap (added x)⟩,
        x.1.index, x.1.nested, x.1.locals, x.1.place⟩ := by
  rcases x with ⟨a, slots, places, extension⟩
  unfold ReferenceStep.Guard.Support.extend
  congr 3

theorem weakened_computable : CodeComputable₂ weakened := by
  have site : CodeComputable fun y : ExtendInput × MetavariableOccurrence =>
      RulePatternSite.premise y.1.1.index y.1.1.nested 0 :=
    premiseSite_computable.comp (pair (address_index.comp (fst.comp fst)) (pair (address_nested.comp (fst.comp fst))
      (const 0)))
  have depth : CodeComputable fun y : ExtendInput × MetavariableOccurrence => placeDepth y.1.2.2.1 y.2 :=
    (option_getD (option_map (image := fun (_ : ExtendInput × MetavariableOccurrence) (p : String × List ℕ × ℕ) => p.2.2)
      (list_find? (test := fun (y : ExtendInput × MetavariableOccurrence) (p : String × List ℕ × ℕ) =>
          p.1 == y.2.name && p.2.1 == y.2.path) (fst.comp (snd.comp (snd.comp fst)))
        (CodeComputable.and (stringBEq.comp (pair (fst.comp snd) (occurrence_name.comp (snd.comp fst))))
          (natListBEq.comp (pair (fst.comp (snd.comp snd)) (occurrence_path.comp (snd.comp fst))))))
      (snd.comp (snd.comp snd))) (const 0)).of_eq fun _ => rfl
  have lifted : CodeComputable fun y : ExtendInput × MetavariableOccurrence =>
      (⟨y.2.name, y.2.site, y.2.path, y.2.arguments.map (Substitution.liftBVars (placeDepth y.1.2.2.1 y.2) y.1.2.2.2)⟩ :
        MetavariableOccurrence) :=
    (occurrence_mk.comp (pair (occurrence_name.comp snd) (pair (occurrence_site.comp snd) (pair
      (occurrence_path.comp snd) (list_map (occurrence_arguments.comp snd)
        (liftBVars'.comp (pair (depth.comp fst) (pair (snd.comp (snd.comp (snd.comp (fst.comp fst)))) snd)))))))).of_eq
      fun _ => rfl
  exact (CodeComputable.ite (siteBEq.comp (pair (occurrence_site.comp snd) site)) lifted snd).of_eq fun _ => rfl

theorem added_computable : CodeComputable₂ added := by
  have site : CodeComputable fun y : ExtendInput × (String × List ℕ × ℕ) =>
      RulePatternSite.premise y.1.1.index y.1.1.nested 0 :=
    premiseSite_computable.comp (pair (address_index.comp (fst.comp fst)) (pair (address_nested.comp (fst.comp fst))
      (const 0)))
  exact CodeComputable.ite (CodeComputable.and (option_isSome (lookupNat_computable.comp (pair
      (fst.comp (snd.comp fst)) (fst.comp snd))))
      (CodeComputable.not (supplied_computable.comp (pair (address_spec.comp (fst.comp fst)) (pair site
        (pair (fst.comp snd) (fst.comp (snd.comp snd))))))))
    (option_some (occurrence_mk.comp (pair (fst.comp snd) (pair site (pair (fst.comp (snd.comp snd))
      (supportArguments_computable.comp (pair (fst.comp (snd.comp fst)) (pair (fst.comp snd)
        (snd.comp (snd.comp snd))))))))))
    option_none

/-- **Extending an address by the support of a subject is computable on codes.** -/
theorem extend_computable :
    CodeComputable fun x : ExtendInput => ReferenceStep.Guard.Support.extend x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  (address_mk.comp (pair (address_rule.comp fst) (pair (spec_mk.comp (pair (spec_dependencies.comp (address_spec.comp fst))
    (list_append (list_map (spec_occurrences.comp (address_spec.comp fst)) weakened_computable)
      (list_filterMap (fst.comp (snd.comp snd)) added_computable))))
    (pair (address_index.comp fst) (pair (address_nested.comp fst) (pair (address_locals.comp fst)
      (address_place.comp fst))))))).of_eq fun x => (extend_eq x).symm

theorem supportCapture_computable : CodeComputable₂ ReferenceStep.Guard.Support.capture :=
  list_foldr (start := fun _ => 0)
    (step := fun (x : Pattern × List String) (name : String) (n : ℕ) => max ((captureDepth name 0 x.1).getD 0) n)
    snd (const 0)
    (nat_max (option_getD (captureDepth_computable.comp (pair (pair (fst.comp snd) (const 0)) (fst.comp fst))) (const 0))
      (snd.comp snd))

/-- The prepared frame of a subject at an address. -/
def preparedAt (f : Frame) (p : Pattern) (a : Address) : ℕ × Frame :=
  (ReferenceStep.Guard.Support.total (ReferenceStep.Guard.Support.layout a p.freeFvarNames) +
      (ReferenceStep.Guard.Support.capture f.sites (p.freeFvarNames.filter fun x =>
        ((ReferenceStep.Guard.Support.layout a p.freeFvarNames).lookup x).isNone) - f.depth),
    { sites := f.sites, address := some (ReferenceStep.Guard.Support.extend a
        (ReferenceStep.Guard.Support.layout a p.freeFvarNames)
        (ReferenceStep.Guard.Support.positions (.premise a.index a.nested 0) p)
        (ReferenceStep.Guard.Support.total (ReferenceStep.Guard.Support.layout a p.freeFvarNames) +
          (ReferenceStep.Guard.Support.capture f.sites (p.freeFvarNames.filter fun x =>
            ((ReferenceStep.Guard.Support.layout a p.freeFvarNames).lookup x).isNone) - f.depth))),
      depth := f.depth })

theorem prepare_eq (f : Frame) (p : Pattern) :
    ReferenceStep.Guard.Support.prepare f p = Option.casesOn (motive := fun _ => ℕ × Frame) f.address
      (ReferenceStep.Guard.Support.capture f.sites p.freeFvarNames - f.depth, f) (preparedAt f p) := by
  unfold ReferenceStep.Guard.Support.prepare
  cases f.address <;> rfl

theorem preparedAt_computable :
    CodeComputable fun x : (Frame × Pattern) × Address => preparedAt x.1.1 x.1.2 x.2 := by
  have names : CodeComputable fun x : (Frame × Pattern) × Address => x.1.2.freeFvarNames :=
    freeFvarNames_computable.comp (snd.comp fst)
  have slots : CodeComputable fun x : (Frame × Pattern) × Address =>
      ReferenceStep.Guard.Support.layout x.2 x.1.2.freeFvarNames := layout_computable.comp (pair snd names)
  have vars : CodeComputable fun x : (Frame × Pattern) × Address =>
      x.1.2.freeFvarNames.filter fun name => ((ReferenceStep.Guard.Support.layout x.2 x.1.2.freeFvarNames).lookup name).isNone :=
    list_filter (test := fun (x : (Frame × Pattern) × Address) (name : String) =>
        ((ReferenceStep.Guard.Support.layout x.2 x.1.2.freeFvarNames).lookup name).isNone) names
      ((CodeComputable.not (option_isSome (lookupNat_computable.comp (pair (slots.comp fst) snd)))).of_eq fun y => by
        beta_reduce
        cases (ReferenceStep.Guard.Support.layout y.1.2 y.1.1.2.freeFvarNames).lookup y.2 <;> rfl)
  have extension : CodeComputable fun x : (Frame × Pattern) × Address =>
      ReferenceStep.Guard.Support.total (ReferenceStep.Guard.Support.layout x.2 x.1.2.freeFvarNames) +
        (ReferenceStep.Guard.Support.capture x.1.1.sites (x.1.2.freeFvarNames.filter fun name =>
          ((ReferenceStep.Guard.Support.layout x.2 x.1.2.freeFvarNames).lookup name).isNone) - x.1.1.depth) :=
    nat_add (total_computable.comp slots) (nat_sub (supportCapture_computable.comp (pair (frame_sites.comp (fst.comp fst))
      vars)) (frame_depth.comp (fst.comp fst)))
  have places : CodeComputable fun x : (Frame × Pattern) × Address =>
      ReferenceStep.Guard.Support.positions (.premise x.2.index x.2.nested 0) x.1.2 :=
    places_computable.comp (pair (pair (premiseSite_computable.comp (pair (address_index.comp snd)
      (pair (address_nested.comp snd) (const 0)))) (pair (const []) (const 0))) (snd.comp fst))
  exact (pair extension (frame_mk.comp (pair (frame_sites.comp (fst.comp fst)) (pair
    (option_some (extend_computable.comp (pair snd (pair slots (pair places extension)))))
    (frame_depth.comp (fst.comp fst)))))).of_eq fun _ => rfl

theorem prepare_computable :
    CodeComputable fun x : Frame × Pattern => ReferenceStep.Guard.Support.prepare x.1 x.2 :=
  (option_casesOn (frame_address.comp fst)
    (pair (nat_sub (supportCapture_computable.comp (pair (frame_sites.comp fst) (freeFvarNames_computable.comp snd)))
      (frame_depth.comp fst)) fst)
    preparedAt_computable).of_eq fun x => (prepare_eq x.1 x.2).symm

theorem read_computable :
    CodeComputable fun x : Frame × Bindings × Pattern × ℕ => ReferenceStep.Guard.Support.read x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have atDepth : CodeComputable fun x : Frame × Bindings × Pattern × ℕ =>
      x.1.instantiate 0 x.2.1 [] x.1.depth x.2.2.1 :=
    instantiate_computable'.comp (pair fst (pair (const 0) (pair (fst.comp snd) (pair (const [])
      (pair (frame_depth.comp fst) (fst.comp (snd.comp snd)))))))
  have opened : CodeComputable fun x : Frame × Bindings × Pattern × ℕ =>
      (x.1.instantiate 0 x.2.1 [] (x.1.depth + x.2.2.2) (Substitution.liftBVars 0 x.2.2.2 x.2.2.1)).map
        (Pattern.multiLambda x.2.2.2 []) :=
    option_map (image := fun (x : Frame × Bindings × Pattern × ℕ) body => Pattern.multiLambda x.2.2.2 [] body)
      (instantiate_computable'.comp (pair fst (pair (const 0) (pair (fst.comp snd) (pair (const [])
        (pair (nat_add (frame_depth.comp fst) (snd.comp (snd.comp snd)))
          (liftBVars'.comp (pair (const 0) (pair (snd.comp (snd.comp snd)) (fst.comp (snd.comp snd)))))))))))
      (multiLambda (snd.comp (snd.comp (snd.comp fst))) (const []) snd)
  refine (CodeComputable.ite (nat_eq (snd.comp (snd.comp snd)) (const 0)) atDepth opened).of_eq fun x => ?_
  rcases x with ⟨f, bs, p, n⟩
  cases n with
  | zero => rfl
  | succ n => simp [ReferenceStep.Guard.Support.read]

/-! ## Freshness -/

/-- **The subject of a freshness condition at a frame is computable on codes** in the frame, the bindings and the
term. -/
theorem subject_computable' :
    CodeComputable fun x : Frame × Bindings × Pattern => ReferenceStep.Guard.subject (some x.1) x.2.1 x.2.2 :=
  (read_computable.comp (pair (snd.comp (prepare_computable.comp (pair fst (snd.comp snd)))) (pair (fst.comp snd)
    (pair (snd.comp snd) (fst.comp (prepare_computable.comp (pair fst (snd.comp snd)))))))).of_eq fun _ => rfl

theorem nameAt_computable' :
    CodeComputable fun x : Frame × Bindings × String => ReferenceStep.Guard.nameAt (some x.1) x.2.1 x.2.2 :=
  (option_casesOn (onNone := fun (x : Frame × Bindings × String) => some (Pattern.fvar x.2.2))
    (onSome := fun (x : Frame × Bindings × String) (value : Pattern) =>
      moveBVars ((captureDepth x.2.2 0 x.1.sites).getD 0) x.1.depth value)
    (lookup_computable.comp (pair (fst.comp snd) (snd.comp snd)))
    (option_some (EngineCoded.fvar_computable.comp (snd.comp snd)))
    (moveBVars_computable'.comp (pair (option_getD (captureDepth_computable.comp (pair (pair (snd.comp (snd.comp fst))
      (const 0)) (frame_sites.comp (fst.comp fst)))) (const 0)) (pair (frame_depth.comp (fst.comp fst)) snd)))).of_eq
    fun x => by
    simp only [ReferenceStep.Guard.nameAt]
    cases x.2.1.lookup x.2.2 <;> rfl

/-- **A freshness condition at a frame is computable on codes** in the frame, the bindings and the condition. -/
theorem fresh_computable' :
    CodeComputable fun x : Frame × Bindings × FreshnessCondition =>
      ReferenceStep.Guard.fresh (some x.1) x.2.1 x.2.2 := by
  have named : CodeComputable fun y : (Frame × Bindings × FreshnessCondition) × Pattern =>
      Option.casesOn (motive := fun _ => List Bindings)
        (ReferenceStep.Guard.nameAt (some y.1.1) y.1.2.1 y.1.2.2.varName) [] fun name =>
          if ReferenceStep.Guard.independent y.2 name then [y.1.2.1] else [] :=
    option_casesOn (onNone := fun _ => ([] : List Bindings))
      (onSome := fun (y : (Frame × Bindings × FreshnessCondition) × Pattern) (name : Pattern) =>
        if ReferenceStep.Guard.independent y.2 name then [y.1.2.1] else [])
      (nameAt_computable'.comp (pair (fst.comp fst) (pair (fst.comp (snd.comp fst))
        (fst.comp (fresh_fields.comp (snd.comp (snd.comp fst)))))))
      (const [])
      (CodeComputable.ite (independent_computable.comp (pair (snd.comp fst) snd))
        (list_cons (fst.comp (snd.comp (fst.comp fst))) (const [])) (const []))
  refine (option_casesOn (onNone := fun _ => ([] : List Bindings))
    (onSome := fun (x : Frame × Bindings × FreshnessCondition) (value : Pattern) =>
      Option.casesOn (motive := fun _ => List Bindings) (ReferenceStep.Guard.nameAt (some x.1) x.2.1 x.2.2.varName) []
        fun name => if ReferenceStep.Guard.independent value name then [x.2.1] else [])
    (subject_computable'.comp (pair fst (pair (fst.comp snd)
      (snd.comp (fresh_fields.comp (snd.comp snd)))))) (const []) named).of_eq fun x => ?_
  simp only [ReferenceStep.Guard.fresh]
  cases ReferenceStep.Guard.subject (some x.1) x.2.1 x.2.2.term <;>
    cases ReferenceStep.Guard.nameAt (some x.1) x.2.1 x.2.2.varName <;> rfl

/-! ## Relation queries -/

/-- The tuples a language provides itself read nothing of the language, so they are computable on codes for any
family of languages. -/
theorem builtinRelationTuples_computable' {α : Type} [Coded α] (language : α → LanguageDef.Source) :
    CodeComputable fun x : α × String × List Pattern => Engine.builtinRelationTuples (language x.1) x.2.1 x.2.2 := by
  have arguments : CodeComputable fun x : α × String × List Pattern => x.2.2 := snd.comp snd
  have first := list_getD (Pattern.bvar 0) arguments (const 0)
  have second := list_getD (Pattern.bvar 0) arguments (const 1)
  refine (CodeComputable.ite (CodeComputable.and (stringBEq.comp (pair (fst.comp snd) (const "eq")))
      (nat_eq (list_length arguments) (const 2)))
    (list_cons (list_cons first (list_cons first (const [])))
      (list_cons (list_cons second (list_cons second (const []))) (const []))) (const [])).of_eq fun x => ?_
  rcases x with ⟨a, relation, arguments⟩
  by_cases equality : relation = "eq"
  · subst equality
    match arguments with
    | [] => rfl
    | [_] => rfl
    | [_, _] => rfl
    | _ :: _ :: _ :: _ => rfl
  · have differ : (relation == "eq") = false := by simpa using equality
    simp only [differ, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    unfold Engine.builtinRelationTuples
    split
    · exact absurd rfl equality
    · rfl

variable {ι : Type} [Coded ι] {env : ι → RelationEnv}

/-- **The tuples offered to a relation query at a frame are computable on codes** in the index of the environment,
the frame, the bindings, the relation and its arguments. -/
theorem provided_computable' (relations : TuplesComputable env) (language : ι → LanguageDef.Source) :
    CodeComputable fun x : ι × Frame × Bindings × String × List Pattern =>
      ReferenceStep.Guard.provided (some x.2.1) (env x.1) (language x.1) x.2.2.1 x.2.2.2.1 x.2.2.2.2 :=
  (option_casesOn (onNone := fun _ => ([] : List (List Pattern)))
    (onSome := fun (x : ι × Frame × Bindings × String × List Pattern) (request : List Pattern) =>
      Engine.builtinRelationTuples (language x.1) x.2.2.2.1 request ++ (env x.1).tuples x.2.2.2.1 request)
    (offer_computable'.comp (pair (fst.comp snd) (pair (fst.comp (snd.comp snd)) (pair (const 0)
      (snd.comp (snd.comp (snd.comp snd))))))) (const [])
    (list_append ((builtinRelationTuples_computable'
        (fun y : (ι × Frame × Bindings × String × List Pattern) × List Pattern => language y.1.1)).comp
        (pair CodeComputable.id (pair (fst.comp (snd.comp (snd.comp (snd.comp fst)))) snd)))
      (relations.comp (pair (fst.comp fst) (pair (fst.comp (snd.comp (snd.comp (snd.comp fst)))) snd))))).of_eq
    fun x => by
    simp only [ReferenceStep.Guard.provided, ReferenceStep.Guard.offer]
    cases x.2.1.offer x.2.2.1 0 x.2.2.2.2 <;> rfl

/-- **A relation query at a frame is computable on codes** in the index of the environment, the frame, the bindings,
the relation and its arguments. -/
theorem query_computable' (relations : TuplesComputable env) (language : ι → LanguageDef.Source) :
    CodeComputable fun x : ι × Frame × Bindings × String × List Pattern =>
      ReferenceStep.Guard.query (some x.2.1) (env x.1) (language x.1) x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  have provided := provided_computable' relations language
  exact (list_flatMap (image := fun (x : ι × Frame × Bindings × String × List Pattern) (tuple : List Pattern) =>
      (ReferenceStep.Guard.accept (some x.2.1) x.2.2.1 x.2.2.2.2 tuple).filterMap (mergeBindings x.2.2.1)) provided
    (list_filterMap (image := fun (y : (ι × Frame × Bindings × String × List Pattern) × List Pattern) result =>
        mergeBindings y.1.2.2.1 result)
      (readFields_computable'.comp (pair (fst.comp (snd.comp fst)) (pair (fst.comp (snd.comp (snd.comp fst)))
        (pair (const 0) (pair (snd.comp (snd.comp (snd.comp (snd.comp fst)))) snd)))))
      (mergeBindings_computable.comp (pair (fst.comp (snd.comp (snd.comp (fst.comp fst)))) snd)))).of_eq fun _ => rfl

/-- **A base premise at a frame is observed computably on codes** in the index of the environment, the frame, the
bindings and the premise. -/
theorem observe_computable' (relations : TuplesComputable env) (language : ι → LanguageDef.Source) :
    CodeComputable fun x : ι × Frame × Bindings × Premise =>
      ReferenceStep.Guard.observe (some x.2.1) (env x.1) (language x.1) x.2.2.1 x.2.2.2 :=
  (premise_cases (premise := fun x : ι × Frame × Bindings × Premise => x.2.2.2)
    (onFresh := fun x condition => ReferenceStep.Guard.fresh (some x.2.1) x.2.2.1 condition)
    (onCongruence := fun _ _ _ => []) (onScoped := fun _ _ => [])
    (onQuery := fun x name arguments =>
      ReferenceStep.Guard.query (some x.2.1) (env x.1) (language x.1) x.2.2.1 name arguments)
    (onForAll := fun _ _ _ _ => []) (snd.comp (snd.comp snd))
    (fresh_computable'.comp (pair (fst.comp (snd.comp fst)) (pair (fst.comp (snd.comp (snd.comp fst))) snd)))
    (const []) (const [])
    ((query_computable' relations language).comp (pair (fst.comp fst) (pair (fst.comp (snd.comp fst)) (pair
      (fst.comp (snd.comp (snd.comp fst))) snd))))
    (const [])).of_eq fun x => by
    rcases x with ⟨i, f, bs, premise⟩
    cases premise <;> rfl

#print axioms freeFvarNames_computable
#print axioms places_computable
#print axioms fresh_computable'
#print axioms provided_computable'
#print axioms observe_computable'

end Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform
