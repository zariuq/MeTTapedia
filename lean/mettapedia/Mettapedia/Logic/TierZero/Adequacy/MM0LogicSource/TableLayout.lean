module

public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Operations

/-!
# The terms of a table as the operations of a page

A page lists its operations. If the list has one operation without sort parameters for each term of a table,
with the same result sort and the same arguments and bound variables (`Listed`), then the table is laid out on
the page (`Layout.ofList`).

The sorts of the table are named sorts of the page (`SortNames`): different ones for different sorts, none of
them a sort of functions or of collections.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
open Mettapedia.Languages.MM0.Kernel
open Mettapedia.Languages.MM0.GSLTPresentation
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.OSLF.Binding

variable {H : Sorts} {U V : Type}

/-- **Sorts of a page for the sorts of a table**, the same ones whatever the sort parameters are. -/
structure SortNames (H : Sorts) where
  sort : {U : Type} → Nat → Ty H U
  subst : ∀ {U W : Type} (σ : U → Ty H W) (s : Nat), (sort s).subst σ = sort s
  injective : ∀ {U : Type} {s s' : Nat}, (sort s : Ty H U) = sort s' → s = s'
  not_arrow : ∀ {U : Type} (s : Nat) (a b : Ty H U), sort s ≠ .arrow a b
  not_collection : ∀ {U : Type} (s : Nat) (k : Mettapedia.OSLF.MeTTaIL.Syntax.CollType) (a : Ty H U),
    sort s ≠ .collection k a

/-- The sort arguments of an operation without sort parameters, as the reader writes them. -/
abbrev noSorts {ns : List String} (h : 0 = ns.length) : Parameter ns → Ty H U := fun x =>
  ([] : List (Ty H U)).get ⟨ns.idxOf x.val, lt_of_lt_of_eq (List.idxOf_lt_length_of_mem x.property) h.symm⟩

/-- An operation of the page without sort parameters. -/
def declared {cs : List (Scheme H Constructor)} (plain : ∀ i : Fin cs.length, 0 = (cs.get i).names.length)
    (i : Fin cs.length) : Constructor.Operator (Terms cs) (Parameter []) :=
  .declared ⟨Sum.inl i, noSorts (plain i)⟩

/-- **The operations of the page are the terms of the table**, the term `f` at the position `place f`. -/
structure Listed (N : SortNames H) (signature : TermSignature) (cs : List (Scheme H Constructor))
    (place : Nat → Nat) : Prop where
  plain : ∀ i : Fin cs.length, 0 = (cs.get i).names.length
  inside : ∀ {f d}, signature f = some d → place f < cs.length
  apart : ∀ {f f' d d'}, signature f = some d → signature f' = some d' → place f = place f' → f = f'
  onto : ∀ i : Fin cs.length, ∃ f d, signature f = some d ∧ place f = i.val
  result : ∀ {f d} (known : signature f = some d),
    (declared plain ⟨place f, inside known⟩).result = N.sort d.resultSort
  arity : ∀ {f d} (known : signature f = some d), (declared plain ⟨place f, inside known⟩).arity =
    mapArities N.sort ((regularPositions d.arguments).map (argumentArity d.arguments))

namespace Listed
variable {N : SortNames H} {signature : TermSignature} {cs : List (Scheme H Constructor)} {place : Nat → Nat}
  (listed : Listed N signature cs place)

/-- The terms as operations of the page. -/
def map : SigMor (tableSignature signature) (Constructor.signature (Terms cs) (Parameter [])) where
  sortMap := N.sort
  opMap o := ⟨declared listed.plain ⟨place o.symbol, listed.inside o.known⟩,
    (listed.result o.known).trans (congrArg N.sort o.result)⟩
  carriesArity o := listed.arity o.known

theorem operator_eq {i : Fin cs.length} (o : Occurrence (Terms cs) V) (h : o.index = Sum.inl i)
    (σ : Parameter [] → Ty H V) :
    Constructor.Operator.declared o = (declared listed.plain i).change σ := by
  obtain ⟨index, arguments⟩ := o
  subst h
  refine congrArg (fun a => Constructor.Operator.declared (cs := Terms cs) ⟨Sum.inl i, a⟩) (funext fun x => ?_)
  have none : (cs.get i).names = [] := List.eq_nil_of_length_eq_zero (listed.plain i).symm
  have := x.property
  change x.val ∈ (cs.get i).names at this
  rw [none] at this
  exact absurd this List.not_mem_nil

end Listed

/-- **The layout of a table on a page whose operations are its terms**, at any choice of sort parameters. -/
def Layout.ofList {N : SortNames H} {signature : TermSignature} {cs : List (Scheme H Constructor)} {place : Nat → Nat}
    (listed : Listed N signature cs place) (σ : Parameter [] → Ty H V) : Layout signature cs V where
  map := listed.map.comp (Constructor.change (Terms cs) σ)
  sorts {s s'} same := N.injective ((N.subst σ s).symm.trans (Eq.trans same (N.subst σ s')))
  symbols o o' same := by
    refine listed.apart o.known o'.known ?_
    have := congrArg (fun p : Constructor.Operator (Terms cs) V => match p with
      | .declared u => Sum.elim (fun i : Fin cs.length => i.val) (fun _ => 0) u.index
      | _ => 0) same
    exact this
  complete {s} o := by
    obtain ⟨p, sort⟩ := o
    have sort' : p.result = N.sort s := sort.trans (N.subst σ s)
    cases p with
    | declared u =>
      obtain ⟨index, arguments⟩ := u
      cases index with
      | inl i =>
        obtain ⟨f, d, known, at_i⟩ := listed.onto i
        have same := listed.operator_eq (V := V) ⟨Sum.inl i, arguments⟩ rfl σ
        have place_eq : (⟨place f, listed.inside known⟩ : Fin cs.length) = i := Fin.ext at_i
        have result := listed.result known
        rw [place_eq] at result
        have here : N.sort (U := V) d.resultSort = N.sort s := by
          rw [← sort', same, Constructor.Operator.result_change, result, N.subst]
        refine .inl ⟨⟨f, d, known, N.injective here⟩, Subtype.ext ?_⟩
        exact (congrArg (fun i => (declared listed.plain i).change σ) place_eq).trans same.symm
      | inr p => exact absurd sort'.symm (N.not_collection s _ _)
    | lambda a b => exact absurd sort'.symm (N.not_arrow s _ _)
    | multiLambda a b n => exact absurd sort'.symm (N.not_arrow s _ _)
    | substitute a b => exact .inr ⟨a, b, rfl⟩
    | collection k a n => exact absurd sort'.symm (N.not_collection s _ _)

end Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
