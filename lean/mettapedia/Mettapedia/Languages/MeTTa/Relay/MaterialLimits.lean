module

public import Mettapedia.Languages.MeTTa.Relay.MaterialFormation

/-!
# Countably branching ordinal notation in a material family

These are trees of notation, not ordinals quotiented by order type.
The family is obtained from a scoped constructor telescope. The limit
constructor's domain is a function into the family, not a direct child.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.MaterialLimits

open Mettapedia.TypeTheory
open Calculi.ParameterizedPiSigmaId.Presentation
open Declaration.IndexedFamily Paths IndexedSource MaterialFormation
open MaterialSets.Hypersets

abbrev tree {n} : IndexedSource.Term n := .const `Ord
abbrev num {n} : IndexedSource.Term n := .const `Nat

def source : InductionArticle.Article :=
  ⟨`Ord,0,.head 0,[
    ⟨`start,tree,[]⟩,
    ⟨`next,.pi tree tree,[.child]⟩,
    ⟨`limit,.pi (.pi num tree) tree,[.each .child]⟩]⟩

theorem structural : InductionArticle.verify source = true := by
  simp [InductionArticle.verify,source,InductionArticle.arity,absent,InductionArticle.checkRow,
    InductionArticle.agrees,fields,scan,terminal,full,uniform,spine,tree,num,Shape.pointwise]

theorem negative :
    InductionArticle.verify ⟨`Ord,0,.head 0,[
      ⟨`bad,.pi (.pi tree num) tree,[.each .child]⟩]⟩ = false := by
  simp [InductionArticle.verify,InductionArticle.arity,absent,InductionArticle.checkRow,
    InductionArticle.agrees,fields,scan,tree]

def header : Header 0 := ⟨.endAt,Fin.elim0,.sort 0⟩

def rows : Rows header.roles [] 3
  | ⟨0,_⟩ => .endAt .done
  | ⟨1,_⟩ => .bind (.recursive .done) (.endAt .done)
  | ⟨2,_⟩ => .bind (.each .nat (.recursive .done)) (.endAt .done)

def compiled : Compiled source where
  inputs := header
  rows := rows
  checked := structural
  header := by
    apply written_kind.mpr
    refine ⟨Block.read_iff.mpr ⟨?_,?_⟩,rfl⟩ <;> intro i <;> exact i.elim0
  recovered := by
    intro i
    apply written_roundtrip
    · change Fin 3 at i
      fin_cases i <;> simp [rows,Row.fresh,Argument.fresh,Domain.raw,absent,source]
    · change Fin 3 at i
      fin_cases i <;> unfold Permitted <;> decide
    · change Fin 3 at i
      fin_cases i <;> rfl
  positions := by intro i; change Fin 3 at i; fin_cases i <;> rfl

theorem admitted : compile source = some compiled := complete compiled

noncomputable section
def base : Base.{0} 0 := .plain Fin.elim0 Catalogue.finite
def star : Indices base [] := .unit
abbrev family := Rows.family.{0} compiled.rows
abbrev Tree := compiled.Tree base star
def model := compiled.model base star

def zeroTag : Case source := ⟨0, by decide⟩
def nextTag : Case source := ⟨1, by decide⟩
def limitTag : Case source := ⟨2, by decide⟩
def zeroNode : family.Node base star := ⟨zeroTag,PUnit.unit,rfl⟩
def nextNode : family.Node base star :=
  ⟨nextTag,(⟨PUnit.unit,PUnit.unit⟩ : Σ _ : PUnit.{1}, PUnit.{1}),rfl⟩
def limitNode : family.Node base star :=
  ⟨limitTag,(⟨fun _ => PUnit.unit,PUnit.unit⟩ :
    Σ _ : (ULift.{0} ℕ → PUnit.{1}), PUnit.{1}),rfl⟩

def start : Tree := family.construct zeroNode PUnit.unit
def next (t : Tree) : Tree := family.construct nextNode (ULift.up t,PUnit.unit)
def limit (f : ℕ → Tree) : Tree :=
  family.construct limitNode ((fun i : ULift.{0} ℕ => ULift.up (f i.down)),PUnit.unit)

/-- Count successors, following the selected child at each limit. -/
def motive : ∀ b i, family.polynomial.Fix b i → Type := fun _ _ _ => ℕ

def method (n : ℕ) : family.Method motive := by
  intro b i s parts ih
  rcases s with ⟨j,data,e⟩
  change Fin 3 at j
  rcases j with ⟨_ | _ | _ | j,h⟩ <;> change ℕ
  · exact 0
  · change ULift.{0} ℕ at ih
    exact ih.down + 1
  · change (ULift.{0} ℕ → ULift.{0} ℕ) at ih
    exact (ih ⟨n⟩).down
  · omega

def probe (n : ℕ) (t : Tree) : ℕ := family.evaluate motive (method n) base star t

theorem probe_start (n : ℕ) : probe n start = 0 := by
  unfold probe start
  erw [Field.Family.compute]
  rfl

theorem probe_next (n : ℕ) (t : Tree) : probe n (next t) = probe n t + 1 := by
  unfold probe next
  erw [Field.Family.compute]
  rfl

theorem probe_limit (n : ℕ) (f : ℕ → Tree) : probe n (limit f) = probe n (f n) := by
  unfold probe limit
  erw [Field.Family.compute]

def numeral : ℕ → Tree
  | 0 => start
  | n+1 => next (numeral n)

theorem probe_fan (n : ℕ) : probe n (limit numeral) = n := by
  rw [probe_limit]
  suffices ∀ k, probe n (numeral k) = k from this n
  intro k
  induction k with
  | zero => exact probe_start n
  | succ k ih => rw [numeral, probe_next, ih]

theorem next_ne_start (t : Tree) : next t ≠ start := by
  intro h
  have tags := congrArg (fun s : family.Node base star => s.tag.val)
    (IndexedPolynomial.Fix.roll.inj h).1
  exact Nat.one_ne_zero tags

theorem limit_injective : Function.Injective limit := by
  intro f g h
  have e := (family.order limitNode).injective
    (eq_of_heq (IndexedPolynomial.Fix.roll.inj h).2)
  change ((fun i : ULift.{0} ℕ => ULift.up (f i.down)),PUnit.unit) =
    ((fun i : ULift.{0} ℕ => ULift.up (g i.down)),PUnit.unit) at e
  funext n
  exact congrArg (fun t => (t.1 ⟨n⟩).down) e

theorem material_limit_eq_iff (f g : ℕ → Tree) :
    model.value (limit f) = model.value (limit g) ↔ ∀ n, f n = g n := by
  constructor
  · intro h
    exact congrFun (limit_injective (model.value_injective h))
  · intro h
    rw [funext h]

/-- At every finite collection of inspected positions, some other
material tree looks just like the constant family of start nodes. -/
theorem hidden_branch (seen : Finset ℕ) :
    ∃ f : ℕ → Tree, (∀ n ∈ seen, f n = start) ∧
      model.value (limit f) ≠ model.value (limit fun _ => start) := by
  obtain ⟨n, fresh⟩ := Infinite.exists_notMem_finset seen
  refine ⟨fun i => if i = n then next start else start, ?_, ?_⟩
  · intro i hi
    have ne : i ≠ n := fun h => fresh (h ▸ hi)
    simp [ne]
  · intro h
    have := (material_limit_eq_iff _ _).mp h n
    exact next_ne_start start (by simpa using this)

end

end Mettapedia.Languages.MeTTa.Relay.MaterialLimits
