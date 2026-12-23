module

public import Mettapedia.Languages.MeTTa.Relay.InductionArticle
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyParameters
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyMeaning

/-!
# Material interpretation of an indexed induction article

The field paths are checked against the constructor body first.
Then the scoped reader determines the meaning of each ordinary field
and computes the child and result indices. A structural acceptance
alone does not license this second reading. The model interprets
Nat, Bool and the chosen list basis with their specified meanings.
A name alone does not establish that a previous declaration provides
that basis.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.MaterialFormation

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Declaration.IndexedFamily Paths IndexedSource
open InductionArticle (Article Entry verify)

universe u

abbrev Case (d : Article) := Fin d.constructors.length

def read (d : Article) (k : Header d.params) (i : Case d) :=
  readRow d.name k d.constructors[i].body

structure Compiled (d : Article) where
  inputs : Header d.params
  rows : Rows inputs.roles inputs.axes d.constructors.length
  checked : verify d = true
  header : readKind d.params d.kind = some inputs
  recovered : ∀ i, read d inputs i = some (rows i)
  positions : ∀ i, (rows i).shapes = d.constructors[i].printed

def compile (d : Article) : Option (Compiled d) := do
  if valid : verify d = true then
    match h : readKind d.params d.kind with
    | none => none
    | some k =>
      if all : ∀ i : Case d, (read d k i).isSome then
        let rows := fun i => (read d k i).get (all i)
        if agrees : ∀ i, (rows i).shapes = d.constructors[i].printed then
          some ⟨k,rows,valid,h,fun i => (Option.some_get (all i)).symm,agrees⟩
        else none
      else none
  else none

variable {d : Article}

theorem unique (a b : Compiled d) : a = b := by
  cases a with | mk k rows h hf ha paths =>
    cases b with | mk l more g gf ga printed =>
      obtain rfl := Option.some.inj (hf.symm.trans gf)
      have e : rows = more := funext fun i => Option.some.inj ((ha i).symm.trans (ga i))
      subst more
      rfl

theorem complete (c : Compiled d) : compile d = some c := by
  unfold compile
  split
  · split
    · rename_i h
      rw [c.header] at h
      contradiction
    · rename_i k e
      have eq := Option.some.inj (e.symm.trans c.header)
      subst k
      split
      · dsimp only
        split
        · exact congrArg some (unique _ c)
        · rename_i h missing
          apply (missing ?_).elim
          intro i
          have same := Option.some.inj ((Option.some_get (h i)).trans (c.recovered i))
          rw [same,c.positions]
      · rename_i missing
        exact (missing fun i => by rw [c.recovered]; rfl).elim
  · exact (‹¬ verify d = true› c.checked).elim

theorem compiled_iff (d : Article) : (compile d).isSome = true ↔ Nonempty (Compiled d) := by
  refine ⟨fun h => ⟨(compile d).get h⟩,?_⟩
  rintro ⟨c⟩
  rw [complete c]; rfl

namespace Compiled

open Mettapedia.TypeTheory.MaterialSets.Hypersets

variable (c : Compiled d)

theorem source :
    InductionArticle.Valid d ∧ c.inputs.raw = d.kind ∧ Roles.Valid c.inputs.roles ∧
    ∀ i : Case d, Permitted c.inputs (c.rows i) ∧
      c.inputs.block.wrap ((c.rows i).raw d.name) = d.constructors[i].body ∧
      (c.rows i).shapes = d.constructors[i].printed :=
  ⟨(InductionArticle.verify_iff d).mp c.checked,(written_kind.mp c.header).2,
    (Block.read_iff.mp (written_kind.mp c.header).1).1,
    fun i => ⟨(written (c.recovered i)).1,(written (c.recovered i)).2,c.positions i⟩⟩

theorem plan (i : Case d) :
    Rows.plan c.rows i = Shape.group d.constructors[i].printed :=
  congrArg Shape.group (c.positions i)

abbrev Tree (b : Base.{u} d.params) (i : Indices b c.inputs.axes) :=
  (Rows.family c.rows).polynomial.Fix b i

noncomputable def model (b : Base.{u} d.params) (i : Indices b c.inputs.axes) :
    PresentedType (c.Tree b i) := Rows.carrier c.rows b i

theorem membership {b : Base.{u} d.params} {i : Indices b c.inputs.axes}
    (x : c.Tree b i) (j : Indices b c.inputs.axes) :
    (c.model b i).value x ∈ (c.model b j).carrier ↔ i = j :=
  Rows.index_iff c.rows _ _

theorem injective (b : Base.{u} d.params) (i : Indices b c.inputs.axes) :
    Function.Injective (c.model b i).value :=
  (c.model b i).value_injective

end Compiled

end Mettapedia.Languages.MeTTa.Relay.MaterialFormation
