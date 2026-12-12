module

public import Mettapedia.Languages.MeTTa.HE.RawBindingKey
public import Mettapedia.Languages.MeTTa.HE.RawMatchingSearch
public import Mettapedia.Machines.ReadOnlyAlternativeQuotient

/-! Compile the raw matching clauses onto repeated-edge keys. All guarded
class reads and every permuted constraint list agree on related records.
The recoded executor checks viability; it does not publish its keys. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.RawMatchingKeySearch

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Match.Merge (Constraint constraints)
open RawMatchingSearch (Request Licensed body atoms assignIn equate reconcileEquality admitted search)
open RawBindingKey (key key_key key_values key_loop key_constraints key_assign_key key_addEquality_key)
open Mettapedia.Machines.ReadOnlyAlternatives
open Mettapedia.Algorithms.ExhaustiveSearch (Cover)

def address : Request → Request
  | .atoms left right => .atoms left right
  | .children left right seed => .children left right (key seed)
  | .merge left right => .merge (key left) (key right)
  | .assign seed name atom => .assign (key seed) name atom
  | .equate seed left right => .equate (key seed) left right
  | .fold seed order => .fold (key seed) order

@[simp] theorem address_fixed (question : Request) : address (address question) = address question := by
  cases question <;> simp [address, key_key]

private abbrev Agree (one two : RawMatchingSearch.SearchLayer) : Prop := Layer.Coupled address key one two

private theorem same_values {one two : Bindings} (same : key one = key two) (name : String) :
    one.classValues name = two.classValues name := by
  simpa only [key_values] using congrArg (fun record : Bindings => record.classValues name) same

private theorem same_constraints {one two : Bindings} (same : key one = key two) : constraints one = constraints two := by
  simpa only [key_constraints] using congrArg constraints same

private theorem same_assignment {one two : Bindings} (same : key one = key two) (name : String) (atom : Atom) :
    key (one.assign name atom) = key (two.assign name atom) := by
  simpa only [key_assign_key] using congrArg (fun record : Bindings => key (record.assign name atom)) same

private theorem same_edge {one two : Bindings} (same : key one = key two) (first second : String) :
    key (one.addEquality first second) = key (two.addEquality first second) := by
  simpa only [key_addEquality_key] using congrArg (fun record : Bindings => key (record.addEquality first second)) same

private theorem admit_coupled {one two : Bindings} (same : key one = key two) : Agree (admitted one) (admitted two) := by
  have loops : one.hasLoop = two.hasLoop := by simpa only [key_loop] using congrArg Bindings.hasLoop same
  unfold admitted
  rw [loops]
  split
  · exact .give same
  · exact .reject

private theorem merge_next {one two left right : Bindings} (seeds : key one = key two) (records : key left = key right) :
    Agree (.ask (.merge one left) .give) (.ask (.merge two right) .give) :=
  .ask (by simp only [address, seeds, records]) (fun _ _ related => .give related)

private theorem atoms_coupled (left right : Atom) : Agree (atoms left right) (atoms left right) := by
  cases left <;> cases right
  all_goals simp only [atoms]
  case symbol.symbol a b =>
    by_cases equal : a = b
    · simp only [equal, ite_true]; exact admit_coupled rfl
    · simp only [equal, ite_false]; exact .reject
  case grounded.grounded a b =>
    by_cases equal : a = b
    · simp only [equal, ite_true]; exact admit_coupled rfl
    · simp only [equal, ite_false]; exact .reject
  case expression.expression _ _ => exact .ask rfl (fun _ _ same => admit_coupled same)
  all_goals first | exact .reject | exact admit_coupled rfl

private theorem assignIn_coupled {one two : Bindings} (seeds : key one = key two)
    (name : String) (value : Atom) (order : List Atom) : Agree (assignIn one name value order) (assignIn two name value order) := by
  cases order with
  | nil => exact .give (same_assignment seeds name value)
  | cons first rest =>
    simp only [assignIn]
    by_cases consistent : Bindings.valuesConsistent (first :: rest) = true
    · simp only [ite_eq_left consistent]
      by_cases same : value = first
      · simp only [ite_eq_left same]; exact .give seeds
      · simp only [ite_eq_right same]; exact .ask rfl (fun _ _ related => merge_next seeds related)
    · simp only [ite_eq_right consistent]; exact .ask rfl (fun _ _ related => merge_next seeds related)

private theorem reconcile_coupled {one two : Bindings} (seeds : key one = key two) (order : List Atom) :
    Agree (reconcileEquality one order) (reconcileEquality two order) := by
  cases order with
  | nil => exact .reject
  | cons first rest =>
    simp only [reconcileEquality]
    split
    · exact .reject
    · exact .ask rfl (fun _ _ related => merge_next seeds related)

private theorem equate_coupled {one two : Bindings} (seeds : key one = key two) (left right : String) :
    Agree (equate one left right) (equate two left right) := by
  have agrees := same_edge seeds left right
  simp only [equate, same_values agrees left]
  apply Layer.Coupled.either
  · split
    · exact .give agrees
    · exact .reject
  · exact Layer.Coupled.choose _ (fun order _ => reconcile_coupled agrees order)

private theorem children_coupled (left right : List Atom) {one two : Bindings} (seeds : key one = key two) :
    Agree (body (.children left right one)) (body (.children left right two)) := by
  cases left <;> cases right
  case nil.nil => exact .give seeds
  case cons.cons left ls right rs =>
    exact .ask rfl (fun _ _ matched => .ask (by simp only [address, seeds, matched]) (fun _ _ merged =>
      .ask (by simp only [address, merged]) (fun _ _ outputs => .give outputs)))
  all_goals exact .reject

private theorem fold_coupled {one two : Bindings} (seeds : key one = key two) (order : List Constraint) :
    Agree (body (.fold one order)) (body (.fold two order)) := by
  cases order with
  | nil => exact .give seeds
  | cons first rest =>
    have tail (a b : Bindings) (same : key a = key b) : Agree (.ask (.fold a rest) .give) (.ask (.fold b rest) .give) :=
      .ask (by simp only [address, same]) (fun _ _ output => .give output)
    cases first
    · exact .ask (by simp only [address, seeds]) tail
    · exact .ask (by simp only [address, seeds]) tail

theorem body_coupled (first second : Request) (same : address first = address second) :
    Layer.Coupled address key (body first) (body second) := by
  cases first <;> cases second <;> simp only [address, reduceCtorEq, Request.atoms.injEq, Request.children.injEq,
    Request.assign.injEq, Request.equate.injEq, Request.merge.injEq, Request.fold.injEq] at same
  case atoms.atoms l r _ _ =>
    obtain ⟨rfl, rfl⟩ := same
    exact atoms_coupled l r
  case children.children l r one _ _ two =>
    obtain ⟨rfl, rfl, seeds⟩ := same
    exact children_coupled l r seeds
  case merge.merge one left two right =>
    obtain ⟨seeds, records⟩ := same
    simp only [body, same_constraints records]
    exact Layer.Coupled.choose _ (fun order _ => .ask (by simp only [address, seeds]) (fun _ _ out => .give out))
  case assign.assign one name value two _ _ =>
    obtain ⟨seeds, rfl, rfl⟩ := same
    simp only [body, same_values seeds name]
    exact Layer.Coupled.choose _ (fun order _ => assignIn_coupled seeds name value order)
  case equate.equate one a b two _ _ =>
    obtain ⟨seeds, rfl, rfl⟩ := same
    exact equate_coupled seeds a b
  case fold.fold one order two _ =>
    obtain ⟨seeds, rfl⟩ := same
    exact fold_coupled seeds order

def keyedBody := recodedBody address key body

theorem keys_exact (depth : Nat) (question : Request) (answer : Bindings) :
    answer ∈ evaluate keyedBody depth question ↔ ∃ original ∈ search depth question, key original = answer :=
  evaluate_recode address key body address_fixed key_key body_coupled depth question answer

def Projected (question : Request) (answer : Bindings) : Prop :=
  ∃ original, Licensed question original ∧ key original = answer

theorem keyed_sound (depth : Nat) (question : Request) (answer : Bindings)
    (returned : answer ∈ evaluate keyedBody depth question) : Projected question answer := by
  obtain ⟨raw, witness, same⟩ := (keys_exact depth question answer).mp returned
  exact ⟨raw, RawMatchingSearch.search_sound witness, same⟩

theorem keyed_eventually (question : Request) (answer : Bindings) (source : Projected question answer) :
    ∃ bound, ∀ depth, bound ≤ depth → answer ∈ evaluate keyedBody depth question := by
  obtain ⟨raw, licensed, same⟩ := source
  obtain ⟨bound, ready⟩ := RawMatchingSearch.search_eventually licensed
  exact ⟨bound, fun depth enough => (keys_exact depth question answer).mpr ⟨raw, ready depth enough, same⟩⟩

theorem projected_congr {first second : Request} (same : address first = address second) (answer : Bindings) :
    Projected first answer ↔ Projected second answer := by
  have reads (depth : Nat) : evaluate keyedBody depth first = evaluate keyedBody depth second := by
    cases depth <;> simp only [evaluate, keyedBody, recodedBody, same]
  constructor
  · intro produced
    obtain ⟨depth, ready⟩ := keyed_eventually first answer produced
    exact keyed_sound depth second answer (reads depth ▸ ready depth le_rfl)
  · intro produced
    obtain ⟨depth, ready⟩ := keyed_eventually second answer produced
    exact keyed_sound depth first answer ((reads depth).symm ▸ ready depth le_rfl)

def check (fuel : Nat) (question : Request) : Option (Cover (Projected question)) :=
  certifyClosure keyedBody keyed_sound (fun q v allowed => by
    obtain ⟨depth, ready⟩ := keyed_eventually q v allowed
    exact ⟨depth, ready depth le_rfl⟩) (footprint keyedBody fuel question).eraseDups fuel question

/-- Unless a closed table is checked, give no decision. A returned key is
used only to prove existence of a source record. -/
def viable (fuel : Nat) (question : Request) : Option (Decidable (∃ raw, Licensed question raw)) :=
  (check fuel question).map fun table =>
    if empty : table.values = [] then isFalse (by
      rintro ⟨raw, legal⟩
      have present := (table.exact (key raw)).mpr ⟨raw, legal, rfl⟩
      rw [empty] at present
      cases present)
    else isTrue (by
      obtain ⟨first, listed⟩ := List.exists_mem_of_ne_nil _ empty
      obtain ⟨witness, legal, _⟩ := (table.exact first).mp listed
      exact ⟨witness, legal⟩)

end Mettapedia.Languages.MeTTa.HE.RawMatchingKeySearch
