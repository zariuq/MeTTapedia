module

public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.TileLayouts
public import Mettapedia.Languages.MeTTa.Relay.RequestRanks
public import Mettapedia.Languages.MeTTa.Relay.ScopedSearch

/-!
# Reading a template with named variables

The syntax of a row has a simultaneous scope of input names. An
output cell either uses a name or denotes the marked input. No
interpretation of elements, equality of elements or choice of user
names enters resolution. Resolution fails on a repeated binder or
an unbound output variable.

The two requirements on the programmer's source are independent.
Every input must admit a matching substitution, and under any
substitution the output must be insertion at the stated position.
We derive both from a single successful reading and positional test,
and conversely recover that reading from the two requirements.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.NamedTemplates

open Mettapedia.TypeTheory.IndexedPolynomial VectorExample VectorRepresentation
open Mettapedia.Languages.MeTTa.Relay
open TileLayouts VectorPositions

variable {K L A : Type} {n : ℕ}

structure Row (K : Type) (n : ℕ) where
  names : Fin n → K
  position : Fin (n+1)
  cells : Fin (n+1) → Option K

variable (r : Row K n)

/-- An environment also supplies the distinguished input. -/
def interpret (mark : A) (env : K → A) : Option K → A
  | none => mark
  | some x => env x

def inputs (r : Row K n) : Fin (n+1) → Option K :=
  Fin.cons none fun i => some (r.names i)

def direct (mark : A) (env : K → A) := interpret mark env ∘ r.cells

def expected (mark : A) (env : K → A) : Fin (n+1) → A :=
  Fin.insertNth r.position mark (env ∘ r.names)

theorem expected_at (mark : A) (env : K → A) (i : Fin (n+1)) :
    expected r mark env i = interpret mark env (inputs r (table r.position i)) := by
  induction i using r.position.succAboveCases <;> simp [table, expected, inputs, interpret]

def Fits (r : Row K n) : Prop :=
  ∀ (X : Type) (v : Fin (n+1) → X), ∃ (mark : X) (env : K → X),
    ∀ i, interpret mark env (inputs r i) = v i

def Acts (r : Row K n) : Prop :=
  ∀ (X : Type) (mark : X) (env : K → X), direct r mark env = expected r mark env

theorem acts_iff :
    Acts r ↔ ∀ i, r.cells i = inputs r (table r.position i) := by
  constructor
  · intro acts i
    have eq := congrFun (acts (Option K) none some) i
    rw [expected_at] at eq
    have ident (x : Option K) : interpret none some x = x := by cases x <;> rfl
    simpa only [direct, Function.comp_apply, ident] using eq
  · intro same X mark env
    funext i
    rw [expected_at, ← same i]
    rfl

variable [DecidableEq K]

/-- Search the written telescope for an occurrence of each free name. -/
def read : Option (Fin (n+1) → Fin (n+1)) :=
  if h : (∀ i j, inputs r i = inputs r j → i = j) ∧ (∀ j, ∃ i, inputs r i = r.cells j) then
    some fun j => Fin.find (fun i => inputs r i = r.cells j) (h.2 j)
  else none

theorem read_iff (s : Fin (n+1) → Fin (n+1)) :
    read r = some s ↔ Function.Injective (inputs r) ∧ ∀ i, r.cells i = inputs r (s i) := by
  unfold read
  split
  next ok =>
    have found (j : Fin (n+1)) :
        inputs r (Fin.find (fun i => inputs r i = r.cells j) (ok.2 j)) = r.cells j :=
      Fin.find_spec (ok.2 j)
    constructor
    · intro same
      obtain rfl := Option.some.inj same
      exact ⟨fun _ _ => ok.1 _ _, fun j => (found j).symm⟩
    · rintro ⟨inj, same⟩
      exact congrArg some (funext fun j => inj ((found j).trans (same j)))
  next no =>
    refine ⟨(fun h => nomatch h), fun ⟨inj, same⟩ => ?_⟩
    exact (no ⟨fun _ _ eq => inj eq, fun j => ⟨s j, (same j).symm⟩⟩).elim

/-- An unrelated name can be sent to the marker. In particular no
inhabitedness assumption on the type of the unmarked tiles is needed. -/
def environment (v : Fin (n+1) → A) (x : K) :=
  if h : ∃ i, inputs r i = some x then v (Fin.find _ h) else v 0

theorem instantiate (inj : Function.Injective (inputs r)) (v : Fin (n+1) → A) (i : Fin (n+1)) :
    interpret (v 0) (environment r v) (inputs r i) = v i := by
  cases h : inputs r i with
  | none =>
    have eq : i = 0 := inj (by simpa [inputs] using h)
    exact congrArg v eq.symm
  | some x =>
    have ex : ∃ j, inputs r j = some x := ⟨i, h⟩
    simp only [interpret, environment, dite_eq_left ex]
    exact congrArg v (inj ((Fin.find_spec ex).trans h.symm))

theorem fits_iff : Fits r ↔ Function.Injective (inputs r) := by
  constructor
  · intro fit i j eq
    obtain ⟨mark, env, action⟩ := fit (Fin (n+1)) id
    exact (action i).symm.trans ((congrArg (interpret mark env) eq).trans (action j))
  · intro inj X v
    exact ⟨v 0, environment r v, instantiate r inj v⟩

theorem source : read r = some (table r.position) ↔ Fits r ∧ Acts r := by
  rw [read_iff, fits_iff, acts_iff]

theorem resolved {s : Fin (n+1) → Fin (n+1)} (ok : read r = some s)
    (v : Fin (n+1) → A) :
    direct r (v 0) (environment r v) = v ∘ s := by
  obtain ⟨inj, e⟩ := (read_iff r s).mp ok
  funext i
  rw [direct, Function.comp_apply, e, instantiate r inj]
  rfl

/-- Independently rename a row, including its whole binding scope. -/
def rename (f : K → L) : Row L n :=
  ⟨f ∘ r.names, r.position, Option.map f ∘ r.cells⟩

omit [DecidableEq K] in
theorem renamed_inputs (f : K → L) (i : Fin (n+1)) :
    inputs (rename r f) i = Option.map f (inputs r i) := by
  induction i using Fin.cases <;> simp [inputs, rename]

theorem alpha [DecidableEq L] (f : K ↪ L) :
    read (rename r f) = read r := by
  have faithful : Function.Injective (Option.map f) := by
    intro x y
    cases x <;> cases y <;> simp
  have same (s) : read (rename r f) = some s ↔ read r = some s := by
    rw [read_iff, read_iff]
    simp only [Function.Injective, renamed_inputs, show (rename r f).cells = Option.map f ∘ r.cells from rfl,
      Function.comp_apply, faithful.eq_iff]
  cases h : read r with
  | none =>
    cases l : read (rename r f) with
    | none => rfl
    | some s => exact nomatch h.symm.trans ((same s).mp l)
  | some s => exact (same s).mpr h

/-- Recognition requires both the correct slot and all the untouched
inputs in order. A successful name lookup by itself is insufficient. -/
theorem acceptance :
    (∃ s, read r = some s ∧
       insert r.position (Fin (n+1)) (numbers (n+1)) = (entries _).symm s) ↔
      Fits r ∧ Acts r := by
  rw [← source]
  have atNumbers : insert r.position (Fin (n+1)) (numbers (n+1)) =
      (entries _).symm (table r.position) :=
    (test r.position _).mp fun _ v => inserted _ v
  constructor
  · rintro ⟨s, ok, eq⟩
    rw [atNumbers] at eq
    rw [(entries _).symm.injective eq]
    exact ok
  · intro ok
    exact ⟨_, ok, atNumbers⟩

/-- Nonlinear heads can compute the right expression for every
substitution and still fail to match arbitrary supplied arguments. -/
def repeated : Row Unit 2 :=
  ⟨fun _ => (), 0, Fin.cons none fun _ => some ()⟩

theorem repeated_head : Acts repeated ∧ ¬Fits repeated ∧ read repeated = none := by
  have clash : ¬Function.Injective (inputs repeated) := by
    intro inj
    have e : inputs repeated 1 = inputs repeated 2 := rfl
    exact (by decide : (1 : Fin 3) ≠ 2) (inj e)
  refine ⟨(acts_iff _).mpr ?_, mt (fits_iff _).mp clash, ?_⟩
  · intro i
    induction i using Fin.cases <;> simp [inputs, repeated, table]
  · cases h : read repeated with
    | none => rfl
    | some s => exact (clash ((read_iff _ _).mp h).1).elim

section Order

open MaterialOccurrence (Position)
open ScopedSearch (Order)
open Mettapedia.TypeTheory.MaterialSets.Hypersets (PresentedType)
open RequestPaths.Rank (rank)

def Valid (rows : List (Row K n)) :=
  ∀ row ∈ rows, read row = some (table row.position)

/-- Execute one join against a fixed assignment. Each head receives
a separate substitution, including for two copies of the same row. -/
def execute (a : Fin n → Fin n) (order : Order) (rows : List (Row K n)) :=
  let v : Fin (n+1) → Fin (n+1) := Fin.cons 0 (fun i => (a i).succ)
  (order.arrange rows).map fun row => direct row (v 0) (environment row v)

def menu (order : Order) (rows : List (Row K n)) :=
  (order.arrange rows).map Row.position

variable {rows next : List (Row K n)}

theorem outputs (ok : Valid rows) (a : Fin n → Fin n) (order : Order) :
    execute a order rows = (menu order rows).map (fun p => board p a) := by
  simp only [execute, menu, List.map_map]
  apply List.map_congr_left
  intro row mem
  have membership : row ∈ rows := by cases order <;> simpa [Order.arrange] using mem
  rw [resolved row (ok row membership)]
  funext i
  induction i using row.position.succAboveCases <;> simp [table, board]

variable (a : Fin n → Fin n) (p : Fin (n+1))

/-- The order on the menu is reflected in the answer positions even
if some of the labels coincide. The marker is distinct from a tile. -/
theorem at_slot (ok : Valid rows) (order : Order) (i : ℕ) :
    (execute a order rows)[i]? = some (board p a) ↔ (menu order rows)[i]? = some p := by
  rw [outputs ok, List.getElem?_map]
  cases (menu order rows)[i]? with
  | none => simp
  | some q =>
    simp only [Option.map_some, Option.some.injEq]
    exact ⟨fun h => (unique h).1, fun h => h ▸ rfl⟩

def address (ok : Valid rows) (order : Order) :
    Position (board p a) (execute a order rows) ≃ Position p (menu order rows) :=
  Equiv.subtypeEquivRight (at_slot a p ok order)

noncomputable def evidence (D : PresentedType (Fin (n+1))) (ok : Valid rows) (order : Order) :
    MaterialOccurrence.Member D p (menu order rows) ≃
      Position (board p a) (execute a order rows) :=
  (MaterialOccurrence.positions D _ _).trans (address a p ok order).symm

def labels (ok : Valid rows) (order : Order) :
    Position (board p a) (execute a order rows) ≃ Fin ((menu order rows).count p) :=
  (address a p ok order).trans (rank p _)

/-- Moving a proof by its rank among equal offers can change the
absolute position. Losing that copy rules out every such transfer. -/
theorem revision (old : Valid rows) (fresh : Valid next) (before after : Order)
    (i : Position (board p a) (execute a before rows)) :
    (∃! j : Position (board p a) (execute a after next),
      (labels a p fresh after j).val = (labels a p old before i).val) ↔
      (labels a p old before i).val < (menu after next).count p := by
  constructor
  · rintro ⟨j,eq,_⟩
    rw [← eq]
    exact (labels a p fresh after j).isLt
  · intro possible
    let toRank := labels a p fresh after
    let target : Fin ((menu after next).count p) := ⟨_,possible⟩
    refine ⟨toRank.symm target, congrArg Fin.val (toRank.apply_symm_apply target), ?_⟩
    intro j same
    exact toRank.injective ((Fin.ext same : toRank j = target).trans
      (toRank.apply_symm_apply target).symm)

/-- A client preserving an ordered prefix needs the same sequence of
blank slots up to that point. Preserving ranks alone does not suffice. -/
theorem prefix_iff (old : Valid rows) (fresh : Valid next) (before after : Order) (k : ℕ) :
    (execute a before rows).take k = (execute a after next).take k ↔
      (menu before rows).take k = (menu after next).take k := by
  rw [outputs old, outputs fresh, ← List.map_take, ← List.map_take]
  have inj : Function.Injective (fun i : Fin (n+1) => board i a) := fun _ _ h => (unique h).1
  exact (List.map_injective_iff.mpr inj).eq_iff

theorem order_changes_first {x y : Row K n} (ok : Valid [x,y])
    (diff : x.position ≠ y.position) :
    (execute a .written [x,y]).Perm (execute a .newest [x,y]) ∧
    (execute a .written [x,y]).take 1 ≠ (execute a .newest [x,y]).take 1 := by
  constructor
  · rw [outputs ok, outputs ok]
    simp only [menu, Order.arrange, List.map_reverse]
    exact (List.reverse_perm _).symm
  · rw [Ne, prefix_iff a ok ok]
    simpa [menu, Order.arrange] using diff

end Order

section Join

variable {R : Type}

/-- Each E fact has its own binder. The variables of the comparison
query share a separate scope. The arguments of the E call in the
query give the order of the input names. -/
structure Question (K R : Type) (n : ℕ) where
  names : Fin n → K
  tests : List (K × K)
  rows : R → Row K n

variable (q : Question K R n)

/-- An unbound name cannot satisfy an inequality. -/
def lookup (a : Fin n → Fin n) (x : K) : Option (Fin n) :=
  if e : ∃ i, q.names i = x then some (a (Fin.find _ e)) else none

def satisfies (a : Fin n → Fin n) : Prop :=
  ∀ pair ∈ q.tests, ∃ x y, lookup q a pair.1 = some x ∧ lookup q a pair.2 = some y ∧ x ≠ y

def edge (i j : Fin n) := (q.names i, q.names j) ∈ q.tests

structure Scope : Prop where
  linear : Function.Injective q.names
  closed : ∀ t ∈ q.tests, ∃ i j, t = (q.names i, q.names j)

theorem at_name (scope : Scope q) (a : Fin n → Fin n) (i : Fin n) :
    lookup q a (q.names i) = some (a i) := by
  have found : ∃ j, q.names j = q.names i := ⟨i,rfl⟩
  rw [lookup, dite_eq_left found, scope.linear (Fin.find_spec found)]

theorem resolution (scope : Scope q) (a : Fin n → Fin n) :
    satisfies q a ↔ ∀ i j, edge q i j → a i ≠ a j := by
  constructor
  · intro pass i j testPair
    obtain ⟨x,y,hx,hy,diff⟩ := pass (q.names i,q.names j) testPair
    simp only [at_name q scope, Option.some.injEq] at hx hy
    exact hx.symm ▸ hy.symm ▸ diff
  · intro different pair mem
    obtain ⟨i,j,rfl⟩ := scope.closed pair mem
    exact ⟨a i, a j, at_name q scope a i, at_name q scope a j, different i j mem⟩

abbrev Witness := R × {a : Fin n → Fin n // satisfies q a}

def result (e : Witness q) : Fin (n+1) → Fin (n+1) :=
  let v : Fin (n+1) → Fin (n+1) := Fin.cons 0 (fun i => (e.2.val i).succ)
  let row := q.rows e.1
  direct row (v 0) (environment row v)

variable (code : R → Fin (n+1) → Fin (n+1))

def lower : Source R n := ⟨edge q, fun r => (q.rows r).position, code⟩

def witnesses (scope : Scope q) : Witness q ≃ (lower q code).Match :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.subtypeEquivRight (resolution q scope))

/-- The semantics of the named output and the application of compiled
cells agree even on a template that places the blank incorrectly. -/
theorem commutes (scope : Scope q) (ready : ∀ i, read (q.rows i) = some (code i))
    (e : Witness q) : result q e = (lower q code).run (witnesses q code scope e) := by
  let v : Fin (n+1) → Fin (n+1) := Fin.cons 0 (fun i => (e.2.val i).succ)
  change direct (q.rows e.1) (v 0) (environment (q.rows e.1) v) =
    entries (n+1) (gather (code e.1) _ (substitution e.2.val))
  rw [resolved _ (ready e.1)]
  funext i
  rw [read_gather]
  simp [substitution, v]

/-- These are tests of the finite source. The quantified consequences
about substitutions and answer occurrences are theorems below. -/
structure Check : Prop extends Scope q where
  loopless : ∀ i, ¬edge q i i
  compares : ∀ i j, i ≠ j → edge q i j ∨ edge q j i
  resolved : ∀ i, read (q.rows i) = some (code i)
  numbered : ∀ i, insert (q.rows i).position (Fin (n+1)) (numbers (n+1)) =
    (entries _).symm (code i)

theorem checked (h : Check q code) : (lower q code).Checked :=
  ⟨h.loopless, h.compares, h.numbered⟩

theorem sound (h : Check q code) (e : Witness q) : Function.Bijective (result q e) := by
  rw [commutes q code h.toScope h.resolved e]
  exact (lower q code).sound (checked q code h) _

/-- All named matches producing this arrangement, including distinct
copies of the same row, correspond to the blank's source occurrences. -/
def fibre (h : Check q code) (p : Fin (n+1)) (a : Equiv.Perm (Fin n)) :
    {e : Witness q // result q e = board p a} ≃ {i // (q.rows i).position = p} :=
  let castMatch : {e : Witness q // result q e = board p a} ≃
      {e : (lower q code).Match // (lower q code).run e = board p a} :=
    (witnesses q code h.toScope).subtypeEquiv fun e => by
      rw [commutes q code h.toScope h.resolved e]
  castMatch.trans ((lower q code).fibre (checked q code h) p a)

theorem exactly_once (h : Check q code) :
    (∀ y : Equiv.Perm (Fin (n+1)), ∃! e : Witness q, result q e = y) ↔
      Function.Bijective (fun i => (q.rows i).position) := by
  refine Iff.trans ?_ ((lower q code).all_boards (checked q code h))
  apply forall_congr'
  intro y
  apply (witnesses q code h.toScope).existsUnique_congr
  intro e
  rw [commutes q code h.toScope h.resolved e]

end Join

end Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.NamedTemplates
