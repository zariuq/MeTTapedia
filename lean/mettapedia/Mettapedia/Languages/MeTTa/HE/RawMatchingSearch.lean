module

public import Mathlib.Data.List.Permutation
public import Mettapedia.Languages.MeTTa.HE.Spec.Match.Merge
public import Mettapedia.Machines.ReadOnlyAlternativeClosure

/-! Equality-grounded HE matching with exact binding records. Each legal
permutation is a search alternative. Recursive reads are lowered to the
ordinary read machine; a covered empty poll is a proof of no alternative. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.RawMatchingSearch

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Match.Merge
open Mettapedia.Machines.ReadOnlyAlternatives (Layer)
open Mettapedia.Algorithms.ExhaustiveSearch (Cover)

inductive Request where
  | atoms (left right : Atom)
  | children (left right : List Atom) (seed : Bindings)
  | merge (left right : Bindings)
  | assign (seed : Bindings) (name : String) (value : Atom)
  | equate (seed : Bindings) (left right : String)
  | fold (seed : Bindings) (order : List Constraint)
  deriving DecidableEq

abbrev profile := equalityGroundedSemantic

def Licensed : Request → Bindings → Prop
  | .atoms left right, out => MatchRel profile left right out
  | .children left right seed, out => MatchListAccRel profile left right seed out
  | .merge left right, out => MergeRel profile left right out
  | .assign seed name value, out => AddVarBindingRel profile seed name value out
  | .equate seed left right, out => AddVarEqualityRel profile seed left right out
  | .fold seed order, out => MergeConstraintsRel profile seed order out

abbrev SearchLayer := Layer Request Bindings

def admitted (record : Bindings) : SearchLayer :=
  if record.hasLoop = false then .give record else .reject

theorem admitted_yields (R : Request → Bindings → Prop) (record out : Bindings) :
    (admitted record).Yields R out ↔ out = record ∧ SemanticLoopFree record := by
  by_cases ok : record.hasLoop = false
  · simp [admitted, ok, Layer.Yields, (hasLoop_eq_false_iff_semanticLoopFree (bindings := record)).mp ok]
  · simp [admitted, ok, Layer.Yields]
    exact fun _ safe => ok ((hasLoop_eq_false_iff_semanticLoopFree (bindings := record)).mpr safe)

def atoms : Atom → Atom → SearchLayer
  | .var x, .var y => admitted (Bindings.empty.addEquality x y)
  | .var x, value => admitted (Bindings.empty.assign x value)
  | value, .var y => admitted (Bindings.empty.assign y value)
  | .symbol a, .symbol b => if a = b then admitted Bindings.empty else .reject
  | .grounded a, .grounded b => if a = b then admitted Bindings.empty else .reject
  | .expression left, .expression right => .ask (.children left right Bindings.empty) admitted
  | _, _ => .reject

def assignIn (seed : Bindings) (name : String) (value : Atom) : List Atom → SearchLayer
  | [] => .give (seed.assign name value)
  | first :: rest =>
    if Bindings.valuesConsistent (first :: rest) then
      if value = first then .give seed
      else .ask (.atoms first value) (fun hit => .ask (.merge seed hit) .give)
    else .ask (.children (List.replicate (rest.length + 1) first) (rest ++ [value]) Bindings.empty)
      (fun hit => .ask (.merge seed hit) .give)

def reconcileEquality (candidate : Bindings) : List Atom → SearchLayer
  | [] => .reject
  | first :: rest =>
    if Bindings.valuesConsistent (first :: rest) then .reject
    else .ask (.children (List.replicate rest.length first) rest Bindings.empty)
      (fun hit => .ask (.merge candidate hit) .give)

def equate (seed : Bindings) (left right : String) : SearchLayer :=
  let candidate := seed.addEquality left right
  let values := candidate.classValues left
  .either (if Bindings.valuesConsistent values then .give candidate else .reject)
    (Layer.choose (reconcileEquality candidate) values.permutations)

def body : Request → SearchLayer
  | .atoms left right => atoms left right
  | .children [] [] seed => .give seed
  | .children (left :: lefts) (right :: rights) seed =>
    .ask (.atoms left right) fun matched => .ask (.merge seed matched) fun next =>
      .ask (.children lefts rights next) .give
  | .children _ _ _ => .reject
  | .merge left right => Layer.choose (fun order => .ask (.fold left order) .give) (constraints right).permutations
  | .assign seed name value => Layer.choose (assignIn seed name value) (seed.classValues name).permutations
  | .equate seed left right => equate seed left right
  | .fold seed [] => .give seed
  | .fold seed (.value name atom :: rest) => .ask (.assign seed name atom) fun next => .ask (.fold next rest) .give
  | .fold seed (.equality left right :: rest) => .ask (.equate seed left right) fun next => .ask (.fold next rest) .give

@[simp] theorem consistent_iff (values : List Atom) : Bindings.valuesConsistent values = true ↔ ValuesAgree values := by
  cases values <;> simp [Bindings.valuesConsistent, ValuesAgree, List.all_eq_true]

private theorem atoms_exact (left right : Atom) (out : Bindings) :
    (atoms left right).Yields Licensed out ↔ MatchRel profile left right out := by
  cases left <;> cases right
  all_goals simp only [atoms, Layer.Yields, admitted_yields, Licensed]
  case symbol.symbol a b =>
    by_cases isSame : a = b
    · subst b
      simp only [ite_true, admitted_yields]
      exact ⟨(by rintro ⟨equal, valid⟩; subst out; exact .symSym _ valid),
        fun valid => by cases valid with | symSym _ good => exact ⟨rfl, good⟩⟩
    · simp only [ite_eq_right isSame, Layer.Yields, false_iff]
      intro valid
      cases valid
      exact isSame rfl
  case grounded.grounded a b =>
    by_cases isSame : a = b
    · subst b
      simp only [ite_true, admitted_yields]
      constructor
      · rintro ⟨rfl, ok⟩
        exact .groundedLeftCustom rfl trivial ⟨rfl, rfl⟩ ok
      · intro valid
        cases valid with
        | groundedLeftCustom _ _ matchResult safe => exact ⟨matchResult.2, matchResult.2 ▸ safe⟩
        | groundedRightCustom _ prior _ _ _ => exact (prior trivial).elim
        | groundedFallback prior _ _ => exact (prior trivial).elim
    · simp only [ite_eq_right isSame, Layer.Yields, false_iff]
      intro valid
      cases valid with
      | groundedLeftCustom _ _ matchResult _ => exact isSame (Atom.grounded.inj matchResult.1).symm
      | groundedRightCustom _ prior _ _ _ => exact prior trivial
      | groundedFallback prior _ _ => exact prior trivial
  case expression.expression left right =>
    constructor
    · rintro ⟨candidate, related, same, good⟩
      subst out
      exact .expression related good
    · intro matchResult
      cases matchResult with
      | expression items good => exact ⟨out, items, rfl, good⟩
  case var.var x y =>
    exact ⟨(by rintro ⟨equal, ok⟩; subst out; exact .varVar _ _ ok), fun valid => by
      cases valid with
      | varVar _ _ ok => exact ⟨rfl, ok⟩
      | varNonVar no _ | nonVarVar no _ => cases no⟩
  all_goals
    first
    | exact ⟨(by rintro ⟨equal, ok⟩; subst out; exact .varNonVar rfl ok), fun valid => by
        cases valid <;> simp_all [profile, equalityGroundedSemantic, isVariableB, SemanticLoopFree]⟩
    | exact ⟨(by rintro ⟨equal, ok⟩; subst out; exact .nonVarVar rfl ok), fun valid => by
        cases valid <;> simp_all [profile, equalityGroundedSemantic, isVariableB, SemanticLoopFree]⟩
    | simp only [false_iff]
      intro valid
      cases valid <;> simp_all [profile, equalityGroundedSemantic, Parameters.atomHasCustomMatcher, isVariableB]

private theorem assign_exact (seed : Bindings) (name : String) (value : Atom) (out : Bindings) :
    (body (.assign seed name value)).Yields Licensed out ↔ AddVarBindingRel profile seed name value out := by
  simp only [body, Layer.yields_choose, List.mem_permutations]
  constructor
  · rintro ⟨order, permuted, valid⟩
    cases order with
    | nil =>
      have same : out = seed.assign name value := valid
      subst out
      exact .fresh (List.Perm.eq_nil permuted.symm)
    | cons first rest =>
      by_cases coherent : ValuesAgree (first :: rest)
      · have agrees := (consistent_iff _).mpr coherent
        by_cases equal : value = first
        · simp only [assignIn, agrees, ite_true, equal, Layer.Yields] at valid
          subst out
          exact .same permuted coherent equal
        · simp only [assignIn, agrees, ite_true, ite_eq_right equal, Layer.Yields, Licensed] at valid
          obtain ⟨matched, firstLeg, reached, tailLeg, rfl⟩ := valid
          exact .conflict permuted coherent equal firstLeg tailLeg
      · have notConsistent : ¬ Bindings.valuesConsistent (first :: rest) = true := fun h => coherent ((consistent_iff _).mp h)
        simp only [assignIn, ite_eq_right notConsistent, Layer.Yields, Licensed] at valid
        obtain ⟨matched, firstLeg, reached, tailLeg, rfl⟩ := valid
        exact .reconcile permuted coherent firstLeg tailLeg
  · intro valid
    cases valid with
    | fresh empty => exact ⟨[], empty ▸ List.Perm.refl [], rfl⟩
    | same permuted agrees same =>
      refine ⟨_, permuted, ?_⟩
      simp only [assignIn, (consistent_iff _).mpr agrees, ite_true, same, Layer.Yields]
    | conflict permuted agrees differs firstLeg tailLeg =>
      refine ⟨_, permuted, ?_⟩
      simp only [assignIn, (consistent_iff _).mpr agrees, ite_true, ite_eq_right differs, Layer.Yields, Licensed]
      exact ⟨_, firstLeg, _, tailLeg, rfl⟩
    | reconcile permuted clash firstLeg tailLeg =>
      refine ⟨_, permuted, ?_⟩
      have notConsistent : ¬ Bindings.valuesConsistent _ = true := fun h => clash ((consistent_iff _).mp h)
      simp only [assignIn, ite_eq_right notConsistent, Layer.Yields, Licensed]
      exact ⟨_, firstLeg, _, tailLeg, rfl⟩

private theorem equate_exact (seed : Bindings) (left right : String) (out : Bindings) :
    (equate seed left right).Yields Licensed out ↔ AddVarEqualityRel profile seed left right out := by
  let candidate := seed.addEquality left right
  let values := candidate.classValues left
  change ((if Bindings.valuesConsistent values then Layer.give candidate else Layer.reject).Yields Licensed out ∨
    (Layer.choose (reconcileEquality candidate) values.permutations).Yields Licensed out) ↔ _
  simp only [Layer.yields_choose, List.mem_permutations]
  constructor
  · rintro (flat | ⟨order, permuted, valid⟩)
    · split at flat
      · have same : out = candidate := flat
        subst out
        exact .consistent rfl ((consistent_iff _).mp ‹_›)
      · exact flat.elim
    · cases order with
      | nil => exact valid.elim
      | cons first rest =>
        by_cases coherent : Bindings.valuesConsistent (first :: rest) = true
        · simp [reconcileEquality, coherent, Layer.Yields] at valid
        · simp only [reconcileEquality, ite_eq_right coherent, Layer.Yields, Licensed] at valid
          obtain ⟨matched, firstLeg, reached, tailLeg, rfl⟩ := valid
          exact .reconcile permuted (fun regular => coherent ((consistent_iff _).mpr regular)) firstLeg tailLeg
  · intro valid
    cases valid with
    | consistent reads regular =>
      apply Or.inl
      change values = _ at reads
      have all : Bindings.valuesConsistent values = true := (consistent_iff _).mpr (by rw [reads]; exact regular)
      simp only [all, ite_true, Layer.Yields]
      rfl
    | reconcile permuted irregular firstLeg tailLeg =>
      right
      refine ⟨_, permuted, ?_⟩
      have notConsistent : ¬ Bindings.valuesConsistent _ = true := fun h => irregular ((consistent_iff _).mp h)
      simp only [reconcileEquality, ite_eq_right notConsistent, Layer.Yields, Licensed]
      exact ⟨_, firstLeg, _, tailLeg, rfl⟩

theorem layer_exact (request : Request) (out : Bindings) : (body request).Yields Licensed out ↔ Licensed request out := by
  cases request with
  | atoms left right => exact atoms_exact left right out
  | children left right seed =>
    cases left <;> cases right
    case nil.nil =>
      exact ⟨fun same => by change out = seed at same; cases same; exact .nil,
        fun valid => by cases valid; rfl⟩
    case nil.cons => exact ⟨False.elim, fun valid => by cases valid⟩
    case cons.nil => exact ⟨False.elim, fun valid => by cases valid⟩
    case cons.cons l ls r rs =>
      simp only [body, Layer.Yields, Licensed]
      exact ⟨fun ⟨_, m, _, j, _, k, rfl⟩ => .cons m j k, fun valid => by
        cases valid with | cons m j k => exact ⟨_, m, _, j, _, k, rfl⟩⟩
  | merge left right =>
    simp only [body, Layer.yields_choose, List.mem_permutations, Layer.Yields, Licensed]
    exact ⟨fun ⟨_, order, _, matched, rfl⟩ => .mk order matched,
      fun ⟨order, merged⟩ => ⟨_, order, _, merged, rfl⟩⟩
  | assign seed name value => exact assign_exact seed name value out
  | equate seed left right => exact equate_exact seed left right out
  | fold seed order =>
    cases order with
    | nil => exact ⟨fun same => by change out = seed at same; cases same; exact .nil, fun valid => by cases valid; rfl⟩
    | cons first rest =>
      cases first
      · exact ⟨fun ⟨_, set, _, tail, rfl⟩ => .value set tail, fun valid => by
          cases valid with | value set tail => exact ⟨_, set, _, tail, rfl⟩⟩
      · exact ⟨fun ⟨_, set, _, tail, rfl⟩ => .equality set tail, fun valid => by
          cases valid with | equality set tail => exact ⟨_, set, _, tail, rfl⟩⟩

def search := Mettapedia.Machines.ReadOnlyAlternatives.evaluate body
def covered := Mettapedia.Machines.ReadOnlyAlternatives.covered body

theorem search_sound {fuel : Nat} {request : Request} {out : Bindings} (found : out ∈ search fuel request) :
    Licensed request out := Mettapedia.Machines.ReadOnlyAlternatives.sound body (fun r b => (layer_exact r b).mp) fuel request out found

def check (fuel : Nat) (request : Request) : Option (Cover (Licensed request)) :=
  Mettapedia.Machines.ReadOnlyAlternatives.certify body layer_exact fuel request

open Mettapedia.Machines.ReadOnlyAlternatives (Eventually eventually_of_layer)

abbrev Seen := Eventually body

private theorem witnessed {request : Request} {out : Bindings} (next : (body request).Yields Seen out) : Seen request out :=
  eventually_of_layer body next

mutual

private theorem atoms_seen {left right : Atom} {out : Bindings} (source : MatchRel profile left right out) :
    Seen (.atoms left right) out :=
  match source with
  | .symSym _ _ => witnessed (by simp [body, atoms, admitted_yields, semanticLoopFree_empty])
  | .varVar _ _ good => witnessed ((admitted_yields ..).mpr ⟨rfl, good⟩)
  | .varNonVar nonVar good => by
    apply witnessed
    cases right <;> simp_all [body, atoms, admitted_yields, isVariableB, profile, equalityGroundedSemantic]
  | .nonVarVar nonVar good => by
    apply witnessed
    cases left <;> simp_all [body, atoms, admitted_yields, isVariableB, profile, equalityGroundedSemantic]
  | .expression parts good =>
    witnessed ⟨_, children_seen parts, (admitted_yields ..).mpr ⟨rfl, good⟩⟩
  | .groundedLeftCustom _ _ matchResult _ => by
    obtain ⟨rfl, rfl⟩ := matchResult
    apply witnessed
    simp [body, atoms, admitted_yields, semanticLoopFree_empty]
  | .groundedRightCustom _ missing _ matchResult _ => by
    obtain ⟨rfl, _⟩ := matchResult
    exact (missing trivial).elim
  | .groundedFallback missing _ _ => (missing trivial).elim

private theorem children_seen {left right : List Atom} {seed out : Bindings}
    (source : MatchListAccRel profile left right seed out) : Seen (.children left right seed) out :=
  match source with
  | .nil => witnessed rfl
  | .cons here joined rest => witnessed ⟨_, atoms_seen here, _, merge_seen joined, _, children_seen rest, rfl⟩

private theorem merge_seen {left right out : Bindings} (source : MergeRel profile left right out) :
    Seen (.merge left right) out :=
  match source with
  | .mk permuted folded => by
    apply witnessed
    simp only [body, Layer.yields_choose, List.mem_permutations, Layer.Yields]
    exact ⟨_, permuted, _, fold_seen folded, rfl⟩

private theorem assign_seen {seed : Bindings} {name : String} {value : Atom} {out : Bindings}
    (source : AddVarBindingRel profile seed name value out) : Seen (.assign seed name value) out :=
  match source with
  | .fresh empty => by
    apply witnessed
    simp only [body, Layer.yields_choose, List.mem_permutations]
    exact ⟨[], empty ▸ List.Perm.refl [], rfl⟩
  | .same permuted agree equal => by
    apply witnessed
    simp only [body, Layer.yields_choose, List.mem_permutations]
    refine ⟨_, permuted, ?_⟩
    simp only [assignIn, (consistent_iff _).mpr agree, ite_true, equal, Layer.Yields]
  | .conflict permuted agree differs matching merged => by
    apply witnessed
    simp only [body, Layer.yields_choose, List.mem_permutations]
    refine ⟨_, permuted, ?_⟩
    simp only [assignIn, (consistent_iff _).mpr agree, ite_true, ite_eq_right differs, Layer.Yields]
    exact ⟨_, atoms_seen matching, _, merge_seen merged, rfl⟩
  | .reconcile permuted irregular matching merged => by
    apply witnessed
    simp only [body, Layer.yields_choose, List.mem_permutations]
    refine ⟨_, permuted, ?_⟩
    have conflict : ¬ Bindings.valuesConsistent _ = true := fun yes => irregular ((consistent_iff _).mp yes)
    simp only [assignIn, ite_eq_right conflict, Layer.Yields]
    exact ⟨_, children_seen matching, _, merge_seen merged, rfl⟩

private theorem equate_seen {seed out : Bindings} {left right : String}
    (source : AddVarEqualityRel profile seed left right out) : Seen (.equate seed left right) out :=
  match source with
  | .consistent read agrees => by
    apply witnessed
    apply Or.inl
    have coherent : Bindings.valuesConsistent ((seed.addEquality left right).classValues left) = true :=
      (consistent_iff _).mpr (by rw [read]; exact agrees)
    simp only [coherent, ite_true, Layer.Yields]
  | .reconcile permuted irregular matching merged => by
    apply witnessed
    apply Or.inr
    simp only [Layer.yields_choose, List.mem_permutations]
    refine ⟨_, permuted, ?_⟩
    have conflict : ¬ Bindings.valuesConsistent _ = true := fun yes => irregular ((consistent_iff _).mp yes)
    simp only [reconcileEquality, ite_eq_right conflict, Layer.Yields]
    exact ⟨_, children_seen matching, _, merge_seen merged, rfl⟩

private theorem fold_seen {seed out : Bindings} {order : List Constraint}
    (source : MergeConstraintsRel profile seed order out) : Seen (.fold seed order) out :=
  match source with
  | .nil => witnessed rfl
  | .value value rest => witnessed ⟨_, assign_seen value, _, fold_seen rest, rfl⟩
  | .equality names rest => witnessed ⟨_, equate_seen names, _, fold_seen rest, rfl⟩

end

/-- Every exact raw result with a source derivation appears at all sufficient
depths, even if the complete search has not yet settled. -/
theorem search_eventually {request : Request} {out : Bindings} (licensed : Licensed request out) :
    ∃ lower, ∀ fuel, lower ≤ fuel → out ∈ search fuel request := by
  cases request with
  | atoms _ _ => exact atoms_seen licensed
  | children _ _ _ => exact children_seen licensed
  | merge _ _ => exact merge_seen licensed
  | assign _ _ _ => exact assign_seen licensed
  | equate _ _ _ => exact equate_seen licensed
  | fold _ _ => exact fold_seen licensed

/-- The bounded depth search may discover a closed recursive dependency
table even if unfolding it afresh never covers its whole trace. -/
def checkClosure (fuel : Nat) (request : Request) : Option (Cover (Licensed request)) :=
  Mettapedia.Machines.ReadOnlyAlternatives.certifyClosure body (fun _ _ _ => search_sound)
    (fun _ _ source => by
      obtain ⟨depth, seen⟩ := search_eventually source
      exact ⟨depth, seen depth le_rfl⟩)
    (Mettapedia.Machines.ReadOnlyAlternatives.footprint body fuel request).eraseDups fuel request

def complete (fuel : Nat) (request : Request) : Option (Cover (Licensed request)) :=
  match check fuel request with
  | some solved => some solved
  | none => checkClosure fuel request

end Mettapedia.Languages.MeTTa.HE.RawMatchingSearch
