module

public import Mettapedia.Languages.MeTTa.HE.Matching
public import Mettapedia.Languages.MeTTa.HE.Spec.Bindings.ScopeObservation
public import Mettapedia.Machines.ReadOnlyQueryCoordinates

/-!
# Coordinates of the ordered HE matcher

Renaming variables transports the matcher word and the recursive read
word together. In particular a covered empty comparison stays
covered, while a depth-truncated comparison does not certify absence.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.ReadOnlyQuery
open Spec.Type.RuntimeRefinement (renameTypeVars getMetaType_renameTypeVars)
open Spec.Bindings.ScopeObservation (renameBindings renameBindings_empty renameBindings_assign
  renameBindings_addEquality renameBindings_classValues renameTypeVars_perm_injective)
open Spec.Match.Merge (hasLoop_eq_false_iff_semanticLoopFree SemanticLoopFree)

theorem atom_beq_renamed (p : Equiv.Perm String) (left right : Atom) :
    (renameTypeVars p left == renameTypeVars p right) = (left == right) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,(renameTypeVars_perm_injective p).eq_iff]

theorem binding_loop_renamed (p : Equiv.Perm String) (record : Bindings) :
    (renameBindings p record).hasLoop = record.hasLoop := by
  apply Bool.eq_iff_iff.mpr
  have covered := (hasLoop_eq_false_iff_semanticLoopFree (renameBindings p record)).trans
    ((SemanticLoopFree.rename_iff p record).trans (hasLoop_eq_false_iff_semanticLoopFree record).symm)
  simpa only [Bool.not_eq_false, Bool.not_eq_true] using not_congr covered

theorem values_consistent_renamed (p : Equiv.Perm String) (word : List Atom) :
    Bindings.valuesConsistent (word.map (renameTypeVars p)) = Bindings.valuesConsistent word := by
  cases word with
  | nil => rfl
  | cons first later =>
    simp only [List.map_cons, Bindings.valuesConsistent, List.all_map, Function.comp_def, atom_beq_renamed]

def MatchRequest.rename (p : Equiv.Perm String) : MatchRequest → MatchRequest
  | .atoms left right => .atoms (renameTypeVars p left) (renameTypeVars p right)
  | .lists lefts rights acc => .lists (lefts.map (renameTypeVars p)) (rights.map (renameTypeVars p)) (acc.map (renameBindings p))
  | .merge left right => .merge (renameBindings p left) (renameBindings p right)
  | .binding record name value => .binding (renameBindings p record) (p name) (renameTypeVars p value)
  | .equality record left right => .equality (renameBindings p record) (p left) (p right)

namespace MatchDepth

abbrev MatchStore := MatchRequest → List Bindings
abbrev renameWord (p : Equiv.Perm String) : List Bindings → List Bindings := List.map (renameBindings p)

def coordinates (p : Equiv.Perm String) (first second : MatchStore) :
    Coordinates MatchRequest (List Bindings) MatchRequest (List Bindings) :=
  ⟨MatchRequest.rename p,renameWord p,first,second⟩

private abbrev asks (request : MatchRequest) : Query (List Bindings) := .read request .pure

private theorem asks_related (p : Equiv.Perm String) (first second : MatchStore)
    (reads : ∀ request, second (request.rename p) = renameWord p (first request)) (request : MatchRequest) :
    (coordinates p first second).Relates (renameWord p) (asks request) (asks (request.rename p)) :=
  (coordinates p first second).read (renameWord p) request .pure .pure (reads request)
    ((coordinates p first second).pure (renameWord p) (first request))

private theorem raw_atoms_related (p : Equiv.Perm String) (first second : MatchStore)
    (reads : ∀ request, second (request.rename p) = renameWord p (first request)) (left right : Atom) :
    (coordinates p first second).Relates (renameWord p) (rawAtoms left right)
      (rawAtoms (renameTypeVars p left) (renameTypeVars p right)) := by
  unfold rawAtoms
  simp only [getMetaType_renameTypeVars,atom_beq_renamed]
  split
  · exact (coordinates p first second).pure (renameWord p) [Bindings.empty]
  split
  · cases left <;> cases right <;> simp only [renameTypeVars] <;> rfl
  split
  · cases left <;> simp only [renameTypeVars] <;> rfl
  split
  · cases right <;> simp only [renameTypeVars] <;> rfl
  split
  · cases left <;> cases right <;> simp only [renameTypeVars,List.length_map] <;> try rfl
    split
    · exact asks_related p first second reads (.lists _ _ [Bindings.empty])
    · rfl
  split
  · split <;> rfl
  · rfl

private theorem merge_batch_related (p : Equiv.Perm String) (first second : MatchStore)
    (reads : ∀ request, second (request.rename p) = renameWord p (first request))
    (record : Bindings) (word : List Bindings) :
    (coordinates p first second).Relates (renameWord p)
      (flatTraverse word fun hit => asks (.merge record hit))
      (flatTraverse (renameWord p word) fun hit => asks (.merge (renameBindings p record) hit)) := by
  apply (coordinates p first second).traverse word (renameBindings p) (renameBindings p)
  intro item _
  exact asks_related p first second reads (.merge record item)

theorem body_related (p : Equiv.Perm String) (first second : MatchStore)
    (reads : ∀ request, second (request.rename p) = renameWord p (first request)) (request : MatchRequest) :
    (coordinates p first second).Relates (renameWord p) (body request) (body (request.rename p)) := by
  let c := coordinates p first second
  cases request with
  | atoms left right =>
    simp only [body,MatchRequest.rename]
    apply c.map _ _ (raw_atoms_related p first second reads left right)
    intro word
    simp only [renameWord,List.filter_map,Function.comp_def,binding_loop_renamed]
  | lists lefts rights acc =>
    cases lefts <;> cases rights <;> simp only [MatchRequest.rename,List.map_cons,List.map_nil,body]
    all_goals try exact c.pure (renameWord p) _
    case cons.cons left rest right later =>
      apply c.bind _ _ (asks_related p first second reads (.atoms left right))
      intro checked
      apply c.bind _ _
      · apply c.traverse acc (renameBindings p) (renameBindings p)
        intro seed _
        exact merge_batch_related p first second reads seed checked
      · intro rows
        exact asks_related p first second reads (.lists rest later rows)
  | merge left right =>
    simp only [body,MatchRequest.rename]
    change c.Relates (renameWord p)
      (bind (foldQueries right.assignments [left] _) _)
      (bind (foldQueries (right.assignments.map (fun entry => (p entry.1,renameTypeVars p entry.2)))
        [renameBindings p left] _) _)
    apply c.bind (renameWord p) (renameWord p)
    · apply c.fold right.assignments (fun entry => (p entry.1,renameTypeVars p entry.2)) (renameWord p) [left]
      rintro ⟨name,value⟩ _ records
      apply c.traverse records (renameBindings p) (renameBindings p)
      intro seed _
      exact asks_related p first second reads (.binding seed name value)
    · intro records
      apply c.fold right.equalities (fun edge => (p edge.1,p edge.2)) (renameWord p) records
      rintro ⟨a,b⟩ _ word
      apply c.traverse word (renameBindings p) (renameBindings p)
      intro seed _
      exact asks_related p first second reads (.equality seed a b)
  | binding record name value =>
    simp only [body,MatchRequest.rename,renameBindings_classValues]
    cases names : record.classValues name with
    | nil =>
      simp only [List.map_nil, ← renameBindings_assign]
      exact c.pure (renameWord p) [_]
    | cons firstValue rest =>
      have consistency := values_consistent_renamed p (firstValue :: rest)
      simp only [List.map_cons] at consistency
      simp only [List.map_cons,consistency,atom_beq_renamed]
      split
      · split
        · exact c.pure (renameWord p) [record]
        · apply c.bind _ _ (asks_related p first second reads (.atoms firstValue value))
          intro matched
          exact merge_batch_related p first second reads record matched
      · have length : (rest.map (renameTypeVars p) ++ [renameTypeVars p value]).length = (rest ++ [value]).length := by simp
        simp only [List.cons_append, length, ← List.map_replicate]
        have tail : (rest ++ [value]).map (renameTypeVars p) =
            rest.map (renameTypeVars p) ++ [renameTypeVars p value] := by simp
        rw [← tail]
        apply c.bind _ _ (asks_related p first second reads (.lists
          (List.replicate (rest ++ [value]).length firstValue) (rest ++ [value]) [Bindings.empty]))
        intro matched
        exact merge_batch_related p first second reads record matched
  | equality record left right =>
    let joined := record.addEquality left right
    simp only [body,MatchRequest.rename,← renameBindings_addEquality,renameBindings_classValues,values_consistent_renamed]
    split
    · exact c.pure (renameWord p) [joined]
    · cases joined.classValues left with
      | nil =>
        simp only [List.map_nil]
        exact c.pure (renameWord p) []
      | cons firstValue rest =>
        cases rest with
        | nil =>
          simp only [List.map_cons,List.map_nil]
          apply c.bind _ _ (asks_related p first second reads (.lists (List.replicate 0 firstValue) [] [Bindings.empty]))
          intro matched
          exact merge_batch_related p first second reads joined matched
        | cons secondValue tail =>
          cases tail with
          | nil =>
            simp only [List.map_cons,List.map_nil]
            apply c.bind _ _ (asks_related p first second reads (.atoms firstValue secondValue))
            intro matched
            exact merge_batch_related p first second reads joined matched
          | cons thirdValue later =>
            have length : (renameTypeVars p secondValue :: renameTypeVars p thirdValue :: later.map (renameTypeVars p)).length =
                (secondValue :: thirdValue :: later).length := by simp
            simp only [List.map_cons,length, ← List.map_replicate]
            apply c.bind _ _ (asks_related p first second reads (.lists
              (List.replicate (secondValue :: thirdValue :: later).length firstValue) (secondValue :: thirdValue :: later)
              [Bindings.empty]))
            intro matched
            exact merge_batch_related p first second reads joined matched

theorem eval_match_renamed (p : Equiv.Perm String) (depth : Nat) (request : MatchRequest) :
    evalMatch depth (request.rename p) = renameWord p (evalMatch depth request) := by
  induction depth generalizing request with
  | zero => cases request <;> simp [evalMatch,MatchRequest.rename,matchAtoms,matchAtomsList,mergeBindings,addVarBinding,addVarEquality]
  | succ depth rest =>
    rw [unfold_eval,unfold_eval]
    exact congrArg Observation.answer (body_related p (evalMatch depth) (evalMatch depth) rest request)

theorem match_coverage_renamed (p : Equiv.Perm String) (depth : Nat) (request : MatchRequest) :
    matchCovered depth (request.rename p) = matchCovered depth request := by
  induction depth generalizing request with
  | zero => rfl
  | succ depth rest =>
    have executed := body_related p (evalMatch depth) (evalMatch depth) (eval_match_renamed p depth) request
    simp only [Coordinates.Relates,coordinates] at executed
    change (run (evalMatch depth) (body (request.rename p))).reads.all (fun r => matchCovered depth r.1) =
      (run (evalMatch depth) (body request)).reads.all (fun r => matchCovered depth r.1)
    rw [executed]
    simp only [Coordinates.observation,Coordinates.event,List.all_map,Function.comp_def,rest]

private theorem type_wildcards_renamed (p : Equiv.Perm String) (left right : Atom) :
    (renameTypeVars p left == Atom.undefinedType || renameTypeVars p left == Atom.atomType
      || renameTypeVars p right == Atom.undefinedType || renameTypeVars p right == Atom.atomType) =
    (left == Atom.undefinedType || left == Atom.atomType || right == Atom.undefinedType || right == Atom.atomType) := by
  have undef : renameTypeVars p Atom.undefinedType = Atom.undefinedType := by simp [Atom.undefinedType,renameTypeVars]
  have atom : renameTypeVars p Atom.atomType = Atom.atomType := by simp [Atom.atomType,renameTypeVars]
  simpa only [undef,atom] using congrArg₂ (· || ·)
    (congrArg₂ (· || ·) (congrArg₂ (· || ·) (atom_beq_renamed p left Atom.undefinedType)
      (atom_beq_renamed p left Atom.atomType)) (atom_beq_renamed p right Atom.undefinedType))
    (atom_beq_renamed p right Atom.atomType)

theorem types_query_related (p : Equiv.Perm String) (first second : MatchStore)
    (reads : ∀ request, second (request.rename p) = renameWord p (first request))
    (left right : Atom) (record : Bindings) :
    (coordinates p first second).Relates (renameWord p) (typesQuery left right record)
      (typesQuery (renameTypeVars p left) (renameTypeVars p right) (renameBindings p record)) := by
  simp only [typesQuery,type_wildcards_renamed]
  split
  · exact (coordinates p first second).pure (renameWord p) [record]
  · apply (coordinates p first second).bind _ _ (asks_related p first second reads (.atoms left right))
    intro matched
    exact merge_batch_related p first second reads record matched

theorem match_types_renamed (p : Equiv.Perm String) (left right : Atom) (record : Bindings) (depth : Nat) :
    matchTypes (renameTypeVars p left) (renameTypeVars p right) (renameBindings p record) depth =
      renameWord p (matchTypes left right record depth) := by
  rw [← run_typesQuery, ← run_typesQuery]
  exact congrArg Observation.answer
    (types_query_related p (evalMatch depth) (evalMatch depth) (eval_match_renamed p depth) left right record)

theorem type_coverage_renamed (p : Equiv.Perm String) (left right : Atom) (record : Bindings) (depth : Nat) :
    matchTypesCovered (renameTypeVars p left) (renameTypeVars p right) (renameBindings p record) depth =
      matchTypesCovered left right record depth := by
  have ran := types_query_related p (evalMatch depth) (evalMatch depth) (eval_match_renamed p depth) left right record
  simp only [Coordinates.Relates,coordinates] at ran
  unfold matchTypesCovered queryCovered
  rw [ran]
  simp only [Coordinates.observation,Coordinates.event,List.all_map,Function.comp_def,match_coverage_renamed]

#print axioms binding_loop_renamed
#print axioms body_related
#print axioms eval_match_renamed
#print axioms match_coverage_renamed
#print axioms match_types_renamed
#print axioms type_coverage_renamed

end MatchDepth

end Mettapedia.Languages.MeTTa.HE
