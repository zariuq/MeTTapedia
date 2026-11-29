import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEReachedRawTypeCycle
import Mettapedia.Languages.MeTTa.HE.RawSingletonCast

/-!
# From the cyclic applicability frame to the reached operand demands

The operator of the selected call is cast at a fresh copy of its arrow.
Returning the operator drops only the private aliases. Returning the pending
argument vector later exposes its retained domains. The successful first
operand refines the second pending demand before the second cast is entered.
-/

set_option autoImplicit false
set_option maxRecDepth 1800
set_option maxHeartbeats 1000000

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEReachedRawTypeReturn

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open HEReachedRawTypeCycle (unary pair firstDomain secondDomain firstType secondType call decl space cyclic)
open Spec.Eval (scopedTypeLookup invocationTypeScope)
open Spec.Eval.Entry (Value)
open Spec.Type
open Spec.Type.Presentation (TypeSubst)
open Spec.Type.Presentation.Exact (TypeCandidateAlphaVariantRel ArgumentAlphaVariantsRel)
open Spec.Type.RuntimeRefinement (renameTypeVars)
open Spec.Match.Merge
open RawBindingScopeExit (Exits graph)

private abbrev matcher := equalityGroundedSemantic
private abbrev selectedArrow := HEReachedRawTypeCycle.arrow

private def f (name : String) := unary "F" (.var name)
private def g (name : String) := unary "G" (.var name)

def copiedArrow : Atom := .expression
  [.symbol "->", pair (.var "hx") (.var "hy"), pair (.var "hy") (.var "hx"), Atom.atomType]
def headRecord : Bindings := (cyclic.addEquality "x" "hx").addEquality "y" "hy"

private def candidateA : Atom := pair (f "au") (.var "au")
private def candidateB : Atom := pair (g "bv") (.var "bv")
def exposedFirst : Atom := pair (f "u") (g "v")
def savedSecond : Atom := pair (g "v") (f "u")
def reachedSecond : Atom := pair (g "v") (unary "F" (g "v"))
def firstCastRecord : Bindings := (Bindings.empty.assign "au" (g "v")).addEquality "u" "au"

private theorem lookup_single_copy {subject template copy expected : Atom} {before : Bindings} {scope : List String}
    (found : StorageTypesRel space subject [template])
    (prepared : TypeCandidateAlphaVariantRel (invocationTypeScope scope [] subject expected before) template copy) :
    scopedTypeLookup scope space before subject expected [copy] :=
  ⟨[template], found, .cons prepared (.nil _)⟩

private theorem scope_append (scope : List String) (subject expected : Atom) (before : Bindings) :
    invocationTypeScope scope [] subject expected before = scope ++ invocationTypeScope [] [] subject expected before := by
  simp only [invocationTypeScope, List.nil_append, List.append_assoc]

private theorem fresh_under_scope {scope : List String} {subject expected : Atom} {before : Bindings} {name : String}
    (outer : name ∉ scope) (localFresh : name ∉ invocationTypeScope [] [] subject expected before) :
    name ∉ invocationTypeScope scope [] subject expected before := by
  rw [scope_append, List.mem_append, not_or]
  exact ⟨outer,localFresh⟩

private theorem actual_head_lookup (scope : List String) (hx : "hx" ∉ scope) (hy : "hy" ∉ scope) :
    scopedTypeLookup scope space cyclic (.symbol "weave") selectedArrow [copiedArrow] := by
  apply lookup_single_copy (template := selectedArrow)
  · exact .symbolKnown (AnnotationTypesRel.complete (.symbol "weave") _) (by simp)
  · let choose := (Equiv.swap "x" "hx").trans (Equiv.swap "y" "hy")
    refine ⟨choose, choose.injective, ?_, ?_⟩
    · dsimp only [choose]; cbv
    · intro name occurs
      have inventory : TypeSubst.typeVars selectedArrow = ["x", "y", "y", "x"] := by decide +kernel
      have just : name ∈ (["x", "y", "y", "x"] : List String) := inventory ▸ occurs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at just
      have freshX : choose "x" ∉ invocationTypeScope scope [] (.symbol "weave") selectedArrow cyclic := by
        have move : choose "x" = "hx" := by dsimp only [choose]; decide +kernel
        rw [move]
        exact fresh_under_scope hx (by decide +kernel)
      have freshY : choose "y" ∉ invocationTypeScope scope [] (.symbol "weave") selectedArrow cyclic := by
        have move : choose "y" = "hy" := by dsimp only [choose]; decide +kernel
        rw [move]
        exact fresh_under_scope hy (by decide +kernel)
      rcases just with rfl | rfl | rfl | rfl <;> assumption

private theorem actual_first_lookup (scope : List String) (fresh : "au" ∉ scope) :
    scopedTypeLookup scope space Bindings.empty (.symbol "a") exposedFirst [candidateA] := by
  apply lookup_single_copy (template := firstType)
  · exact .symbolKnown (AnnotationTypesRel.complete (.symbol "a") _) (by simp)
  · let choose := Equiv.swap "u" "au"
    refine ⟨choose, choose.injective, ?_, ?_⟩
    · simp [choose, candidateA, firstType, f, unary, pair]
    · intro name occurs
      have just : name = "u" := by simpa [firstType, f, unary, pair, TypeSubst.typeVars, TypeSubst.typeVarsList] using occurs
      subst name
      rw [show choose "u" = "au" from Equiv.swap_apply_left _ _]
      exact fresh_under_scope fresh (by decide +kernel)

private theorem stored_second : StorageTypesRel space (.symbol "b") [secondType] :=
  .symbolKnown (AnnotationTypesRel.complete (.symbol "b") _) (by simp)

private theorem actual_second_lookup (scope : List String) (fresh : "bv" ∉ scope) :
    scopedTypeLookup scope space Bindings.empty (.symbol "b") reachedSecond [candidateB] := by
  apply lookup_single_copy (template := secondType)
  · exact stored_second
  · let choose := Equiv.swap "v" "bv"
    refine ⟨choose, choose.injective, ?_, ?_⟩
    · simp [choose, candidateB, secondType, g, unary, pair]
    · intro name occurs
      have just : name = "v" := by simpa [secondType, g, unary, pair, TypeSubst.typeVars, TypeSubst.typeVarsList] using occurs
      subst name
      rw [show choose "v" = "bv" from Equiv.swap_apply_left _ _]
      exact fresh_under_scope fresh (by decide +kernel)

private def aliasPair (x x' y y' : String) : Bindings :=
  (Bindings.empty.addEquality x x').addEquality y y'

private theorem merge_empty (before : Bindings) : MergeRel matcher before Bindings.empty before :=
  .mk (.refl []) .nil

private theorem merge_alias (before : Bindings) (x x' : String)
    (coherent : Bindings.valuesConsistent ((before.addEquality x x').classValues x) = true) :
    MergeRel matcher before (Bindings.empty.addEquality x x') (before.addEquality x x') :=
  .mk (order := [.equality x x']) (.refl _) (.equality (.consistent rfl
    ((RawMatchingSearch.consistent_iff _).mp coherent)) .nil)

private theorem merge_alias_pair (before ordered : Bindings) (x x' y y' : String)
    (shape : ([.equality x x', .equality y y'] : List Constraint).Perm (constraints ordered))
    (one : Bindings.valuesConsistent ((before.addEquality x x').classValues x) = true)
    (two : Bindings.valuesConsistent (((before.addEquality x x').addEquality y y').classValues y) = true) :
    MergeRel matcher before ordered ((before.addEquality x x').addEquality y y') :=
  .mk shape (.equality (.consistent rfl ((RawMatchingSearch.consistent_iff _).mp one))
    (.equality (.consistent rfl ((RawMatchingSearch.consistent_iff _).mp two)) .nil))

private theorem alias_classes_unvalued (frame : Bindings) (empty : frame.assignments = []) (name : String) :
    frame.classValues name = [] := by
  simp [Bindings.classValues, Bindings.lookup, empty]

private theorem pair_aliases (x x' y y' : String) :
    MatchRel matcher (pair (.var x) (.var y)) (pair (.var x') (.var y')) (aliasPair x x' y y') := by
  refine .expression (.cons (.symSym "P" semanticLoopFree_empty) (merge_empty _)
    (.cons (.varVar _ _ (semanticLoopFree_of_assignments_nil rfl)) (merge_alias _ x x' ?_)
      (.cons (.varVar _ _ (semanticLoopFree_of_assignments_nil rfl)) (merge_alias _ y y' ?_) .nil)))
    (semanticLoopFree_of_assignments_nil rfl)
  · rw [alias_classes_unvalued _ rfl]
    rfl
  · rw [alias_classes_unvalued _ rfl]
    rfl

private def arrowAliases : Bindings := ((aliasPair "x" "hx" "y" "hy").addEquality "y" "hy").addEquality "x" "hx"

private theorem head_match : TypeMatchRel selectedArrow copiedArrow cyclic headRecord := by
  have standalone : MatchRel matcher selectedArrow copiedArrow arrowAliases := by
    refine .expression (.cons (.symSym "->" semanticLoopFree_empty) (merge_empty _)
      (.cons (pair_aliases "x" "hx" "y" "hy") (merge_alias_pair _ _ "x" "hx" "y" "hy" (by decide) rfl rfl)
        (.cons (pair_aliases "y" "hy" "x" "hx") (merge_alias_pair _ _ "y" "hy" "x" "hx" (by decide) rfl rfl)
          (.cons (.symSym "Atom" semanticLoopFree_empty) (merge_empty _) .nil))))
      (semanticLoopFree_of_assignments_nil rfl)
  exact .structural (by decide) (by decide) (by decide) (by decide) standalone
    (merge_alias_pair _ _ "x" "hx" "y" "hy" (by decide) (by decide) (by decide))

private theorem first_match : TypeMatchRel exposedFirst candidateA Bindings.empty firstCastRecord := by
  let seed := Bindings.empty.addEquality "u" "au"
  let value := Bindings.empty.assign "au" (g "v")
  have inner : MatchRel matcher (f "u") (f "au") seed :=
    .expression (.cons (.symSym "F" semanticLoopFree_empty) (merge_empty _)
      (.cons (.varVar _ _ (semanticLoopFree_of_assignments_nil rfl)) (merge_alias _ "u" "au" rfl) .nil))
      (semanticLoopFree_of_assignments_nil rfl)
  have written : MatchRel matcher (g "v") (.var "au") value :=
    .nonVarVar rfl ((hasLoop_eq_false_iff_semanticLoopFree (bindings := value)).mp (by decide))
  have standalone : MatchRel matcher exposedFirst candidateA firstCastRecord :=
    .expression (.cons (.symSym "P" semanticLoopFree_empty) (merge_empty _)
      (.cons inner (merge_alias _ "u" "au" rfl)
        (.cons written (.mk (order := [.value "au" (g "v")]) (by decide) (.value (.fresh (by decide)) .nil)) .nil)))
      ((hasLoop_eq_false_iff_semanticLoopFree (bindings := firstCastRecord)).mp (by decide))
  exact .structural (by decide) (by decide) (by decide) (by decide) standalone
    (.mk (order := [.value "au" (g "v"), .equality "u" "au"]) (by decide)
      (.value (.fresh rfl) (.equality (.consistent rfl ((RawMatchingSearch.consistent_iff _).mp (by decide))) .nil)))

theorem selected_head_cast_in_scope (scope : List String) (hx : "hx" ∉ scope) (hy : "hy" ∉ scope) :
    TypeCastBatchRel space (.symbol "weave") selectedArrow cyclic [(.symbol "weave", headRecord)]
      (lookup := scopedTypeLookup scope space) :=
  .success (actualType := copiedArrow) (earlierTypes := []) (laterTypes := []) (actual_head_lookup scope hx hy) rfl
    (fun _ missing => (List.not_mem_nil missing).elim) head_match

theorem selected_head_has_its_fresh_raw_cast :
    TypeCastBatchRel space (.symbol "weave") selectedArrow cyclic [(.symbol "weave", headRecord)]
      (lookup := scopedTypeLookup [] space) :=
  selected_head_cast_in_scope [] (by simp) (by simp)

theorem first_operand_cast_in_scope (scope : List String) (fresh : "au" ∉ scope) :
    TypeCastBatchRel space (.symbol "a") exposedFirst Bindings.empty [(.symbol "a", firstCastRecord)]
      (lookup := scopedTypeLookup scope space) :=
  .success (actualType := candidateA) (earlierTypes := []) (laterTypes := []) (actual_first_lookup scope fresh) rfl
    (fun _ missing => (List.not_mem_nil missing).elim) first_match

theorem first_operand_casts_at_the_exposed_demand :
    TypeCastBatchRel space (.symbol "a") exposedFirst Bindings.empty [(.symbol "a", firstCastRecord)]
      (lookup := scopedTypeLookup [] space) :=
  first_operand_cast_in_scope [] (by simp)

private def headLiteral : Bindings := (headRecord.addEquality "y" "hy").addEquality "x" "hx"

theorem selected_head_covered_singleton (scope : List String) (hx : "hx" ∉ scope) (hy : "hy" ∉ scope) :
    RawSingletonCast space (scopedTypeLookup scope space) (.symbol "weave") selectedArrow cyclic headRecord := by
  refine ⟨selected_head_cast_in_scope scope hx hy,
    [copiedArrow], actual_head_lookup scope hx hy, 16, headLiteral, ?_, ?_, ?_⟩ <;> decide +kernel

theorem first_operand_covered_singleton (scope : List String) (fresh : "au" ∉ scope) :
    RawSingletonCast space (scopedTypeLookup scope space) (.symbol "a") exposedFirst Bindings.empty firstCastRecord := by
  refine ⟨first_operand_cast_in_scope scope fresh,
    [candidateA], actual_first_lookup scope fresh, 16, firstCastRecord, ?_, ?_, rfl⟩ <;> decide +kernel

private theorem only_alias {before result : Bindings} (x y : String)
    (unvalued : (before.addEquality x y).classValues x = [])
    (merged : MergeRel matcher before (Bindings.empty.addEquality x y) result) :
    result = before.addEquality x y := by
  obtain ⟨permitted, combined⟩ := merged
  change List.Perm _ [Constraint.equality x y] at permitted
  cases List.perm_singleton.mp permitted
  cases combined with
  | equality head tail =>
    cases head with
    | consistent _ _ => cases tail; rfl
    | reconcile values _ _ _ => rw [unvalued] at values; cases List.Perm.eq_nil values

private theorem only_assignment {before result : Bindings} (name : String) (value : Atom)
    (unvalued : before.classValues name = [])
    (merged : MergeRel matcher before (Bindings.empty.assign name value) result) :
    result = before.assign name value := by
  obtain ⟨permitted, combined⟩ := merged
  have shape : constraints (Bindings.empty.assign name value) = [.value name value] := by
    simp [constraints, Bindings.assign, Bindings.isBound, Bindings.lookup, Bindings.empty, List.eraseDups_cons]
  rw [shape] at permitted
  cases List.perm_singleton.mp permitted
  cases combined with
  | value head tail =>
    cases head with
    | fresh _ => cases tail; rfl
    | same values _ _ => rw [unvalued] at values; cases List.Perm.eq_nil values
    | conflict values _ _ _ _ => rw [unvalued] at values; cases List.Perm.eq_nil values
    | reconcile values _ _ _ => rw [unvalued] at values; cases List.Perm.eq_nil values

private def lastAlias := Bindings.empty.addEquality "v" "bv"
private def lastLoop := lastAlias.assign "bv" (unary "F" (g "v"))

private theorem last_alias_is_forced {record : Bindings} (found : MatchRel matcher (g "v") (g "bv") record) :
    record = lastAlias := by
  change MatchRel matcher (.expression [.symbol "G", .var "v"]) (.expression [.symbol "G", .var "bv"]) record at found
  cases found with
  | expression items _ =>
    cases items with
    | cons tag concat next =>
      cases tag with
      | symSym =>
        cases mergeRel_empty_right_eq concat
        cases next with
        | cons aliases linked stop =>
          cases aliases with
          | varVar =>
            cases stop
            exact only_alias "v" "bv" (by decide) linked
          | varNonVar notVariable _ => cases notVariable
          | nonVarVar notVariable _ => cases notVariable

/-- The later comparison is rejected by the raw standalone match itself.
The alias forced by the first child and the assignment forced by the second
child create a prohibited dependency loop in every raw structural derivation. -/
theorem second_operand_has_no_raw_match (before output : Bindings) :
    ¬ TypeMatchRel reachedSecond candidateB before output := by
  intro typed
  obtain ⟨record, found, _⟩ := typed.structural_of_nonWildcard (by decide) (by decide) (by decide) (by decide)
  change MatchRel matcher (.expression [.symbol "P", g "v", unary "F" (g "v")])
    (.expression [.symbol "P", g "bv", .var "bv"]) record at found
  have impossible : ¬SemanticLoopFree lastLoop := by
    rw [← hasLoop_eq_false_iff_semanticLoopFree]
    decide +kernel
  cases found with
  | expression items allowed =>
    cases items with
    | cons tag concat next =>
      cases tag with
      | symSym =>
        cases mergeRel_empty_right_eq concat
        cases next with
        | cons first keep remaining =>
          cases last_alias_is_forced first
          cases only_alias "v" "bv" (by decide) keep
          cases remaining with
          | cons second joined stop =>
            change MatchRel matcher (.expression [.symbol "F", g "v"]) (.var "bv") _ at second
            cases second with
            | nonVarVar _ _ =>
              cases stop
              apply impossible
              unfold lastLoop lastAlias
              rw [← only_assignment "bv" (unary "F" (g "v")) (by decide) joined]
              exact allowed

def laterDiagnostic : Atom := mkError (.symbol "b") (.badType reachedSecond candidateB)
def badReply : ResultSet := [(laterDiagnostic, Bindings.empty)]

theorem the_late_error_is_a_completed_cast_in_scope (scope : List String) (fresh : "bv" ∉ scope) :
    TypeCastBatchRel space (.symbol "b") reachedSecond Bindings.empty badReply
      (lookup := scopedTypeLookup scope space) := by
  apply TypeCastBatchRel.failure (actual_second_lookup scope fresh)
  intro actual member record
  obtain rfl := List.mem_singleton.mp member
  exact second_operand_has_no_raw_match _ record

theorem the_late_error_is_a_completed_cast :
    TypeCastBatchRel space (.symbol "b") reachedSecond Bindings.empty badReply
      (lookup := scopedTypeLookup [] space) :=
  the_late_error_is_a_completed_cast_in_scope [] (by simp)

theorem the_refusal_is_invariant_under_coherent_freshening (names : Equiv.Perm String)
    (before output : Bindings) :
    ¬TypeMatchRel (renameTypeVars names reachedSecond) (renameTypeVars names candidateB) before output := by
  intro matched
  exact second_operand_has_no_raw_match _ _ (by
    simpa only [Spec.Bindings.ScopeObservation.renameTypeVars_perm_inverse] using matched.rename names.symm)

private theorem every_scoped_second_type_fails {scope : List String} {types : List Atom}
    (lookup : scopedTypeLookup scope space Bindings.empty (.symbol "b") reachedSecond types) :
    ∀ type_ ∈ types, ∀ output, ¬ TypeMatchRel reachedSecond type_ Bindings.empty output := by
  obtain ⟨raw, stored, variants⟩ := lookup
  cases stored.unique stored_second
  cases variants with
  | cons first later =>
    cases later
    intro type_ present output matched
    obtain ⟨rename, _, identifies, fresh⟩ := first
    have shape := (List.mem_singleton.mp present).trans identifies
    have vn : "v" ∈ TypeSubst.typeVars secondType := by decide +kernel
    have vLive : "v" ∈ invocationTypeScope scope [] (.symbol "b") reachedSecond Bindings.empty := by
      rw [scope_append]
      exact List.mem_append_right _ (by decide +kernel)
    have different : rename "v" ≠ "v" := fun same => fresh "v" vn (same.symm ▸ vLive)
    let names := Equiv.swap "bv" (rename "v")
    have fixed : names "v" = "v" := Equiv.swap_apply_of_ne_of_ne (by decide) different.symm
    have copies : names "bv" = rename "v" := Equiv.swap_apply_left _ _
    have sameDemand : renameTypeVars names reachedSecond = reachedSecond := by
      simp [reachedSecond, g, unary, pair, fixed]
    have sameType : renameTypeVars names candidateB = type_ := by
      rw [shape]
      simp [candidateB, secondType, g, unary, pair, copies, renameTypeVars]
    apply the_refusal_is_invariant_under_coherent_freshening names Bindings.empty output
    rw [sameDemand, sameType]
    exact matched

/-- The ordinary last-operand boundary is licensed for every completed
fresh type-family choice, not only the family exhibited in the trace. -/
theorem every_completed_second_cast_keeps_the_frame_empty {scope : List String} {results : ResultSet}
    (cast : TypeCastBatchRel space (.symbol "b") reachedSecond Bindings.empty results
      (lookup := scopedTypeLookup scope space)) : ∀ report ∈ results, report.2 = Bindings.empty := by
  cases cast with
  | success queried split _ matched =>
    exact ((every_scoped_second_type_fails queried) _ (by rw [split]; simp) _ matched).elim
  | failure _ _ =>
    intro report present
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp present
    rfl

private def reachedFamily : TypeLookup := fun _ _ _ => [candidateB]

theorem the_late_error_is_not_a_budget_artifact (extra : Nat) :
    typeCastCovered (.symbol "b") reachedSecond space Bindings.empty 16 reachedFamily = true ∧
    typeCast (.symbol "b") reachedSecond space Bindings.empty (16 + extra) reachedFamily = badReply := by
  have covered : typeCastCovered (.symbol "b") reachedSecond space Bindings.empty 16 reachedFamily = true := by
    decide +kernel
  refine ⟨covered, (typeCastCovered_stable (.symbol "b") reachedSecond space Bindings.empty 16 extra covered).trans ?_⟩
  decide +kernel

private abbrev Scope := RawBindingScopeExit.Frame
private abbrev ExitOrder := RawBindingScopeExit.Schedule

def beforeHeadReturn : Scope :=
  [⟨["x", "v", "hx"], "x", some (.ofAtom (f "u"))⟩,
   ⟨["y", "u", "hy"], "y", some (.ofAtom (g "v"))⟩]
def afterHeadReturn : Scope :=
  [⟨["x"], "x", some (.ofAtom (f "u"))⟩, ⟨["y"], "y", some (.ofAtom (g "v"))⟩]
def beforeFirstReturn : Scope := [⟨["u", "au"], "au", some (.ofAtom (g "v"))⟩]
def afterFirstReturn : Scope := [⟨["u"], "u", some (.ofAtom (g "v"))⟩]

private theorem member_lookup {sites : RawBindingReadout.Graph} {name : String} {value : RawBindingReadout.Slot}
    (unique : (sites.map Prod.fst).Nodup) (member : (name, value) ∈ sites) : sites.lookup name = some value := by
  induction sites with
  | nil => cases member
  | cons head later ih =>
    rcases List.mem_cons.mp member with rfl | below
    · exact List.lookup_cons_self
    · rcases head with ⟨key, stored⟩
      have sides := List.nodup_cons.mp unique
      have different : name ≠ key := by
        intro same
        have inNames : name ∈ later.map Prod.fst := List.mem_map.mpr ⟨(name, value), below, rfl⟩
        exact sides.1 (same ▸ inNames)
      rw [List.lookup_cons, beq_eq_false_iff_ne.mpr different]
      exact ih sides.2 below

private theorem read_permutation {source ordered : RawBindingReadout.Graph}
    (same : source.Perm ordered) (unique : (source.map Prod.fst).Nodup) (name : String) :
    source.lookup name = ordered.lookup name := by
  cases chosen : source.lookup name with
  | none =>
    apply Eq.symm
    apply List.lookup_eq_none_iff.mpr
    intro found member
    exact (List.lookup_eq_none_iff.mp chosen) found (same.mem_iff.mpr member)
  | some value =>
    obtain ⟨head, tail, found, _⟩ := List.lookup_eq_some_iff.mp chosen
    apply Eq.symm
    exact member_lookup ((same.map Prod.fst).nodup unique) (same.mem_iff.mp (by simp [found]))

theorem head_scope_reads_the_selected_cast_record (name : String) :
    (RawBindingReadout.ofRecord headRecord).lookup name = (graph beforeHeadReturn).lookup name := by
  let x := RawBindingReadout.Slot.assigned (Value.ofAtom (f "u"))
  let y := RawBindingReadout.Slot.assigned (Value.ofAtom (g "v"))
  have original : RawBindingReadout.ofRecord headRecord =
      [("x", x), ("y", y), ("u", y), ("v", x), ("hx", x), ("hy", y)] := by
    dsimp only [x, y]; cbv
  have grouped : graph beforeHeadReturn = [("x", x), ("v", x), ("hx", x), ("y", y), ("u", y), ("hy", y)] := by
    dsimp only [x, y]; cbv
  rw [original, grouped]
  apply read_permutation
  · apply List.Perm.cons
    exact (List.perm_middle (a := ("v", x)) (l₁ := [("y", y), ("u", y)]) (l₂ := [("hx", x), ("hy", y)])).trans
      (.cons _ (List.perm_middle (a := ("hx", x)) (l₁ := [("y", y), ("u", y)]) (l₂ := [("hy", y)])))
  · decide +kernel

theorem first_scope_reads_the_actual_first_cast (name : String) :
    (RawBindingReadout.ofRecord firstCastRecord).lookup name = (graph beforeFirstReturn).lookup name := by
  let stored := RawBindingReadout.Slot.assigned (Value.ofAtom (g "v"))
  have original : RawBindingReadout.ofRecord firstCastRecord = [("au", stored), ("u", stored)] := by
    dsimp only [stored]; cbv
  have grouped : graph beforeFirstReturn = [("u", stored), ("au", stored)] := by
    dsimp only [stored]; cbv
  rw [original, grouped]
  apply read_permutation
  · exact .swap _ _ []
  · decide +kernel

private def keepsDomains (name : String) : Bool := name == "x" || name == "y"
private def keepsTail (name : String) : Bool := name == "u"
private def nothing (_ : String) : Bool := false
private def order (names retiring : List String) : ExitOrder :=
  ⟨names, retiring.map fun name => ⟨name, names⟩⟩

def headReturn : ExitOrder := order ["x", "v", "hx", "y", "u", "hy"] ["hx", "hy", "u", "v"]
def argumentsReturn : ExitOrder := order ["x", "y"] ["x", "y"]
def firstReturn : ExitOrder := order ["u", "au"] ["au"]
def tailReturn : ExitOrder := order ["u"] ["u"]

private def plannedArguments : Value := .ofAtom (.expression [firstDomain, secondDomain, Atom.atomType])
private def exposedArguments : Value := .ofAtom (.expression [exposedFirst, savedSecond, Atom.atomType])
private def pendingTail : Value := .ofAtom (.expression [savedSecond, Atom.atomType])
private def exposedTail : Value := .ofAtom (.expression [reachedSecond, Atom.atomType])

theorem head_return_prunes_the_cycle_before_exposing_the_domains :
    RawBindingReadout.Resolves (RawBindingReadout.ofRecord headRecord) ⟨[], "x"⟩ .cycle ∧
    Exits beforeHeadReturn keepsDomains headReturn (.symbol "weave") (.symbol "weave") afterHeadReturn ∧
    Exits afterHeadReturn nothing argumentsReturn plannedArguments exposedArguments [] := by
  refine ⟨(RawBindingReadout.resolves_iff ..).mpr ?_, (RawBindingScopeExit.exit_exact ..).mpr ?_,
    (RawBindingScopeExit.exit_exact ..).mpr ?_⟩
  · rw [RawBindingReadout.resolve_eq_of_lookup head_scope_reads_the_selected_cast_record]
    cbv
  · cbv
  · cbv

theorem first_return_refines_the_pending_second_demand :
    Exits beforeFirstReturn keepsTail firstReturn (.symbol "a") (.symbol "a") afterFirstReturn ∧
    Exits afterFirstReturn nothing tailReturn pendingTail exposedTail [] := by
  refine ⟨(RawBindingScopeExit.exit_exact ..).mpr ?_, (RawBindingScopeExit.exit_exact ..).mpr ?_⟩ <;> cbv

abbrev TailExit := Exits afterFirstReturn nothing tailReturn pendingTail

theorem tail_exit_projects_the_demand {out : Value} {retained : Scope}
    (exit : TailExit out retained) : retained = [] ∧ out.erase = .expression [reachedSecond, Atom.atomType] := by
  have expected := (RawBindingScopeExit.exit_exact ..).mp first_return_refines_the_pending_second_demand.2
  have actual := (RawBindingScopeExit.exit_exact ..).mp exit
  obtain ⟨sameValue, sameFrame⟩ := Prod.mk.inj (Option.some.inj (actual.symm.trans expected))
  refine ⟨sameFrame, ?_⟩
  rw [sameValue]
  exact Value.erase_ofAtom _

/-- Any completion at this reached parent boundary supplies this argument
type and the resulting diagnostic. The cast does not run with the saved,
unrefined domain or with the initial applicability bindings. -/
theorem the_parent_submits_the_reached_demand {out : Value} {retained : Scope}
    (exit : TailExit out retained) :
    retained = [] ∧ ∃ demand, out.erase = .expression [demand, Atom.atomType] ∧
      TypeCastBatchRel space (.symbol "b") demand Bindings.empty badReply
        (lookup := scopedTypeLookup [] space) := by
  obtain ⟨sameFrame, read⟩ := tail_exit_projects_the_demand exit
  exact ⟨sameFrame, reachedSecond, read, the_late_error_is_a_completed_cast⟩

theorem the_late_diagnostic_stops_the_dependent_call :
    (FirstSuccessRecursiveStrategy.enter space GroundedDispatch.none
      (.argumentHeads (.symbol "b") [] [] 16 badReply [])).1 = .returning badReply ∧
    RecursiveTasks.functionTail (.symbol "weave") (RecursiveTasks.argumentTail (.symbol "a") badReply) = badReply ∧
    Mettapedia.Machines.OrderedProtocol.Completion.SuccessPriorityRel
      (fun report : ResultPair => isErrorAtom report.1) badReply badReply := by
  refine ⟨?_, ?_, .allErrors ?_⟩
  · cbv
  · cbv
  · intro report occurs
    obtain rfl := List.mem_singleton.mp occurs
    cbv

#print axioms selected_head_has_its_fresh_raw_cast
#print axioms first_operand_casts_at_the_exposed_demand
#print axioms selected_head_cast_in_scope
#print axioms first_operand_cast_in_scope
#print axioms selected_head_covered_singleton
#print axioms first_operand_covered_singleton
#print axioms second_operand_has_no_raw_match
#print axioms the_late_error_is_a_completed_cast_in_scope
#print axioms the_late_error_is_a_completed_cast
#print axioms the_refusal_is_invariant_under_coherent_freshening
#print axioms every_completed_second_cast_keeps_the_frame_empty
#print axioms the_late_error_is_not_a_budget_artifact
#print axioms head_scope_reads_the_selected_cast_record
#print axioms first_scope_reads_the_actual_first_cast
#print axioms head_return_prunes_the_cycle_before_exposing_the_domains
#print axioms first_return_refines_the_pending_second_demand
#print axioms tail_exit_projects_the_demand
#print axioms the_parent_submits_the_reached_demand
#print axioms the_late_diagnostic_stops_the_dependent_call

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEReachedRawTypeReturn
