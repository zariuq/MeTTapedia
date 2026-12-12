module

public import Mettapedia.Languages.MeTTa.HE.RawMatchingInventory
public import Mettapedia.Languages.MeTTa.HE.RawMatchingKeySearch
public import Mettapedia.Machines.ReadOnlyAlternativeDiscovery

/-! Raw matching has a finite search domain after repeated-edge recoding.
Recursive requests can rearrange existing atoms and bind existing names,
but cannot invent atoms, names, or duplicate assignment slots. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.RawMatchingKeySearch

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.ReadOnlyAlternatives
open RawBindingKey (key key_key values_length)
open RawMatchingInventory (Alphabet Within words words_contains)
open RawMatchingSearch (Request SearchLayer body atoms assignIn equate reconcileEquality admitted)
open Spec.Match.Merge (Constraint constraints)

structure Domain where
  alphabet : Alphabet
  arity : Nat
  initialConstraints : Nat
  children : ∀ {args}, Atom.expression args ∈ alphabet.atoms → args ⊆ alphabet.atoms
  fanout : ∀ {args}, Atom.expression args ∈ alphabet.atoms → args.length ≤ arity
  names : ∀ {name}, Atom.var name ∈ alphabet.atoms → name ∈ alphabet.names

def Domain.atomLimit (domain : Domain) : Nat :=
  max domain.arity (2 * (domain.alphabet.edges.length + 1) + 1)

def Domain.constraintLimit (domain : Domain) : Nat :=
  max domain.initialConstraints domain.alphabet.constraints.length

def Domain.AtomWord (domain : Domain) (items : List Atom) : Prop :=
  items ⊆ domain.alphabet.atoms ∧ items.length ≤ domain.atomLimit

def Domain.ConstraintWord (domain : Domain) (items : List Constraint) : Prop :=
  items ⊆ domain.alphabet.constraints ∧ items.length ≤ domain.constraintLimit

def Domain.Fits (domain : Domain) : Request → Prop
  | .atoms left right => left ∈ domain.alphabet.atoms ∧ right ∈ domain.alphabet.atoms
  | .children left right seed => domain.AtomWord left ∧ domain.AtomWord right ∧ Within domain.alphabet seed
  | .merge left right => Within domain.alphabet left ∧ Within domain.alphabet right
  | .assign seed name value =>
    Within domain.alphabet seed ∧ name ∈ domain.alphabet.names ∧ value ∈ domain.alphabet.atoms
  | .equate seed left right =>
    Within domain.alphabet seed ∧ left ∈ domain.alphabet.names ∧ right ∈ domain.alphabet.names
  | .fold seed order => Within domain.alphabet seed ∧ domain.ConstraintWord order

variable {domain : Domain}

theorem Domain.at_expression {args : List Atom} (present : Atom.expression args ∈ domain.alphabet.atoms) :
    domain.AtomWord args :=
  ⟨domain.children present, Nat.le_trans (domain.fanout present) (Nat.le_max_left ..)⟩

theorem Domain.Fits.address {q : Request} (fits : domain.Fits q) : domain.Fits (address q) := by
  cases q with
  | atoms _ _ => exact fits
  | children _ _ _ => exact ⟨fits.1, fits.2.1, fits.2.2.recode⟩
  | merge _ _ => exact ⟨fits.1.recode, fits.2.recode⟩
  | assign _ _ _ | equate _ _ _ | fold _ _ => exact ⟨fits.1.recode, fits.2⟩

private abbrev InDomain (domain : Domain) (layer : SearchLayer) : Prop :=
  layer.Bounded domain.Fits (Within domain.alphabet)

private theorem admitted_in {record : Bindings} (fits : Within domain.alphabet record) :
    InDomain domain (admitted record) := by
  unfold admitted
  split
  · exact fits
  · exact trivial

private theorem atoms_in {left right : Atom} (first : left ∈ domain.alphabet.atoms)
    (second : right ∈ domain.alphabet.atoms) : InDomain domain (atoms left right) := by
  have empty := Within.empty domain.alphabet
  cases left <;> cases right
  all_goals simp only [atoms]
  case expression.expression _ _ =>
    exact ⟨⟨domain.at_expression first, domain.at_expression second, empty⟩, fun _ => admitted_in⟩
  case var.var _ _ => exact admitted_in (empty.addEquality (domain.names first) (domain.names second))
  case symbol.symbol _ _ => split <;> first | exact admitted_in empty | exact trivial
  case grounded.grounded _ _ => split <;> first | exact admitted_in empty | exact trivial
  all_goals
    first
    | exact admitted_in (empty.assign (domain.names first) second)
    | exact admitted_in (empty.assign (domain.names second) first)
    | exact trivial

private theorem merge_reply {seed other : Bindings} (fits : Within domain.alphabet seed)
    (reply : Within domain.alphabet other) :
    InDomain domain (.ask (.merge seed other) .give) := ⟨⟨fits, reply⟩, fun _ good => good⟩

private theorem assign_in {seed : Bindings} {name : String} {value : Atom} {order : List Atom}
    (fits : Within domain.alphabet seed) (named : name ∈ domain.alphabet.names)
    (present : value ∈ domain.alphabet.atoms) (wordsFit : domain.AtomWord order) :
    InDomain domain (assignIn seed name value order) := by
  cases order with
  | nil => exact fits.assign named present
  | cons first rest =>
    have headFits := wordsFit.1 List.mem_cons_self
    simp only [assignIn]
    split
    · split
      · exact fits
      · exact ⟨⟨headFits, present⟩, fun _ => merge_reply fits⟩
    · have left : domain.AtomWord (List.replicate (rest.length + 1) first) :=
        ⟨fun _ member => (List.mem_replicate.mp member).2 ▸ headFits, by
           simpa only [List.length_replicate, List.length_cons] using wordsFit.2⟩
      have right : domain.AtomWord (rest ++ [value]) := by
        refine ⟨?_, by simpa only [List.length_append, List.length_nil, Nat.zero_add, List.length_cons] using wordsFit.2⟩
        intro a found
        rcases List.mem_append.mp found with later | single
        · exact wordsFit.1 (List.mem_cons_of_mem _ later)
        · obtain rfl := List.mem_singleton.mp single
          exact present
      exact ⟨⟨left, right, Within.empty _⟩, fun _ => merge_reply fits⟩

private theorem reconcile_in {seed : Bindings} {order : List Atom}
    (fits : Within domain.alphabet seed) (wordsFit : domain.AtomWord order) :
    InDomain domain (reconcileEquality seed order) := by
  cases order with
  | nil => exact trivial
  | cons first rest =>
    have headFits := wordsFit.1 List.mem_cons_self
    have tailFits : domain.AtomWord rest := ⟨fun _ a => wordsFit.1 (List.mem_cons_of_mem _ a), by
      have bounded := wordsFit.2
      simp only [List.length_cons] at bounded
      omega⟩
    simp only [reconcileEquality]
    split
    · exact trivial
    · have replicated : domain.AtomWord (List.replicate rest.length first) :=
        ⟨fun _ member => (List.mem_replicate.mp member).2 ▸ headFits, by simpa only [List.length_replicate] using tailFits.2⟩
      exact ⟨⟨replicated, tailFits, Within.empty _⟩, fun _ => merge_reply fits⟩

private theorem equate_in {seed : Bindings} {left right : String}
    (fits : Within domain.alphabet seed) (first : left ∈ domain.alphabet.names)
    (second : right ∈ domain.alphabet.names) :
    InDomain domain (equate (key seed) left right) := by
  let candidate := (key seed).addEquality left right
  have next : Within domain.alphabet candidate := fits.recode.addEquality first second
  apply And.intro
  · change InDomain domain (if Bindings.valuesConsistent (candidate.classValues left) then .give candidate else .reject)
    split
    · exact next
    · exact trivial
  · apply Layer.bounded_choose
    intro order listed
    have permutation := List.mem_permutations.mp listed
    apply reconcile_in next
    refine ⟨fun a known => next.classAtoms left ((permutation.mem_iff).mp known), ?_⟩
    rw [permutation.length_eq]
    exact Nat.le_trans (fits.reconcile_limit left right) (Nat.le_max_right ..)

private theorem value_names {name : String} {atom : Atom}
    (member : Constraint.value name atom ∈ domain.alphabet.constraints) :
    name ∈ domain.alphabet.names ∧ atom ∈ domain.alphabet.atoms := by
  simp only [Alphabet.constraints, List.mem_append, List.mem_map] at member
  rcases member with ⟨⟨v, a⟩, seen, same⟩ | ⟨_, _, different⟩
  · obtain ⟨rfl, rfl⟩ := Constraint.value.inj same
    exact List.mem_product.mp seen
  · cases different

private theorem equality_names {first second : String}
    (member : Constraint.equality first second ∈ domain.alphabet.constraints) :
    first ∈ domain.alphabet.names ∧ second ∈ domain.alphabet.names := by
  simp only [Alphabet.constraints, List.mem_append, List.mem_map] at member
  rcases member with ⟨_, _, different⟩ | ⟨⟨v, w⟩, seen, same⟩
  · cases different
  · obtain ⟨rfl, rfl⟩ := Constraint.equality.inj same
    exact List.mem_product.mp seen

private theorem children_in (left right : List Atom) {seed : Bindings}
    (first : domain.AtomWord left) (second : domain.AtomWord right)
    (fits : Within domain.alphabet seed) : InDomain domain (body (.children left right seed)) := by
  have tail {a : Atom} {as : List Atom} (known : domain.AtomWord (a :: as)) : domain.AtomWord as :=
    ⟨fun _ hit => known.1 (List.mem_cons_of_mem _ hit), by
      have count := known.2
      simp only [List.length_cons] at count
      omega⟩
  cases left <;> cases right
  case nil.nil => exact fits
  case cons.cons a as b bs =>
    exact ⟨⟨first.1 List.mem_cons_self, second.1 List.mem_cons_self⟩, fun _ matched =>
      ⟨⟨fits, matched⟩, fun _ merged => ⟨⟨tail first, tail second, merged⟩, fun _ result => result⟩⟩⟩
  all_goals exact trivial

private theorem fold_in {seed : Bindings} {order : List Constraint} (fits : Within domain.alphabet seed)
    (wordsFit : domain.ConstraintWord order) : InDomain domain (body (.fold seed order)) := by
  cases order with
  | nil => exact fits
  | cons first rest =>
    have tail : domain.ConstraintWord rest := ⟨fun _ hit => wordsFit.1 (List.mem_cons_of_mem _ hit), by
      have count := wordsFit.2
      simp only [List.length_cons] at count
      omega⟩
    have head := wordsFit.1 List.mem_cons_self
    cases first with
    | value _ _ => exact ⟨⟨fits, value_names head⟩, fun _ next => ⟨⟨next, tail⟩, fun _ out => out⟩⟩
    | equality _ _ => exact ⟨⟨fits, equality_names head⟩, fun _ next => ⟨⟨next, tail⟩, fun _ out => out⟩⟩

theorem addressed_body_in {q : Request} (fits : domain.Fits q) :
    (body (address q)).Bounded domain.Fits (Within domain.alphabet) := by
  cases q with
  | atoms _ _ => exact atoms_in fits.1 fits.2
  | children left right _ => exact children_in left right fits.1 fits.2.1 fits.2.2.recode
  | merge left right =>
    change InDomain domain
      (Layer.choose (fun order => .ask (.fold (key left) order) .give) (constraints (key right)).permutations)
    apply Layer.bounded_choose
    intro order listed
    have permuted := List.mem_permutations.mp listed
    exact ⟨⟨fits.1.recode, fun _ member => fits.2.recode.constraint_letters (permuted.mem_iff.mp member),
      permuted.length_eq ▸ Nat.le_trans fits.2.recode.constraint_limit (Nat.le_max_right ..)⟩, fun _ out => out⟩
  | assign seed name value =>
    change InDomain domain (Layer.choose (assignIn (key seed) name value) ((key seed).classValues name).permutations)
    apply Layer.bounded_choose
    intro order listed
    have permuted := List.mem_permutations.mp listed
    refine assign_in fits.1.recode fits.2.1 fits.2.2 ⟨fun _ member =>
      fits.1.recode.classAtoms name (permuted.mem_iff.mp member), ?_⟩
    rw [permuted.length_eq]
    have shown := values_length (key seed) name
    have edges := fits.1.key_edge_limit
    exact Nat.le_trans (by omega : ((key seed).classValues name).length ≤ 2 * (domain.alphabet.edges.length + 1) + 1)
      (Nat.le_max_right ..)
  | equate _ _ _ => exact equate_in fits.1 fits.2.1 fits.2.2
  | fold _ _ => exact fold_in fits.1.recode fits.2

def Domain.requests (d : Domain) : List Request :=
  let a := d.alphabet
  let records := a.records
  let children := words a.atoms d.atomLimit
  let orders := words a.constraints d.constraintLimit
  (a.atoms.product a.atoms).map (fun p => .atoms p.1 p.2) ++
    (children.flatMap fun left => children.flatMap fun right => records.map (.children left right)) ++
    (records.product records).map (fun p => .merge p.1 p.2) ++
    (records.flatMap fun s => a.writes.map (fun p => .assign s p.1 p.2)) ++
    (records.flatMap fun s => a.edges.map (fun p => .equate s p.1 p.2)) ++
    (records.flatMap fun s => orders.map (.fold s))

theorem Domain.registered {q : Request} (fits : domain.Fits q) : address q ∈ domain.requests := by
  simp only [Domain.requests, List.mem_append]
  cases q with
  | atoms a b => exact .inl (.inl (.inl (.inl (.inl (List.mem_map.mpr ⟨(a, b), List.mem_product.mpr fits, rfl⟩)))))
  | children left right seed => exact .inl (.inl (.inl (.inl (.inr (List.mem_flatMap.mpr
      ⟨left, words_contains fits.1.2 fits.1.1, List.mem_flatMap.mpr
        ⟨right, words_contains fits.2.1.2 fits.2.1.1,
          List.mem_map.mpr ⟨key seed, fits.2.2.key_registered, rfl⟩⟩⟩)))))
  | merge left right => exact .inl (.inl (.inl (.inr (List.mem_map.mpr
      ⟨(key left, key right), List.mem_product.mpr ⟨fits.1.key_registered, fits.2.key_registered⟩, rfl⟩))))
  | assign seed name atom => exact .inl (.inl (.inr (List.mem_flatMap.mpr
      ⟨key seed, fits.1.key_registered, List.mem_map.mpr ⟨(name, atom), List.mem_product.mpr fits.2, rfl⟩⟩)))
  | equate seed left right => exact .inl (.inr (List.mem_flatMap.mpr
      ⟨key seed, fits.1.key_registered, List.mem_map.mpr ⟨(left, right), List.mem_product.mpr fits.2, rfl⟩⟩))
  | fold seed order => exact .inr (List.mem_flatMap.mpr
      ⟨key seed, fits.1.key_registered, List.mem_map.mpr ⟨order, words_contains fits.2.2 fits.2.1, rfl⟩⟩)

/-- The checked footprint converges even when raw records keep gaining
copies of a directed edge. An arbitrary initial record still has its own
seat; only subsequent queries and answers are recoded. -/
theorem check_eventually_of_domain {root : Request} (fits : domain.Fits root) :
    ∃ bound, ∀ depth, bound ≤ depth → ∃ cover, check depth root = some cover := by
  let req := fun q => domain.Fits q ∧ (address q = q ∨ q = root)
  let ans := fun v => Within domain.alphabet v ∧ key v = v
  have keyBound : ∀ q, req q → q ∈ root :: domain.requests := by
    intro q seen
    rcases seen.2 with canonical | rfl
    · exact List.mem_cons_of_mem _ (canonical ▸ domain.registered seen.1)
    · exact List.mem_cons_self
  have valueBound : ∀ v, ans v → v ∈ domain.alphabet.records :=
    fun _ seen => seen.2 ▸ seen.1.key_registered
  have branches : ∀ q, req q → (keyedBody q).Bounded req ans := by
    intro q known
    exact Layer.bounded_recode address key
      (fun read permitted => ⟨permitted.address, .inl (address_fixed read)⟩)
      (fun value allowed => ⟨allowed.recode, key_key value⟩) (fun _ next => next.1)
      _ (addressed_body_in known.1)
  obtain ⟨bound, stable⟩ := footprint_closed_of_inventory keyedBody (root :: domain.requests)
    domain.alphabet.records keyBound valueBound branches root ⟨fits, .inr rfl⟩
  refine ⟨bound, fun depth enough => ?_⟩
  have rootSeat : root ∈ (footprint keyedBody depth root).eraseDups :=
    List.mem_eraseDups.mpr (mem_footprint ..)
  simp only [check, certifyClosure, rootSeat, stable depth enough, dite_true]
  exact ⟨_, rfl⟩

end Mettapedia.Languages.MeTTa.HE.RawMatchingKeySearch
