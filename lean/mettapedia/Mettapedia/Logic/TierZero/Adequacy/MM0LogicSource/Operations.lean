module

public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Page
public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Representation
public import Mettapedia.OSLF.Syntax.DerivedSignatureMorphismStrict

/-!
# The terms of a specification as operations of its page

A `Layout` says how the sorts and terms of a table are written on a page: every sort of the table is a sort of
the page, different sorts are different, every term of the table is an operation with the same binders, and
the page has no further operations with results in these sorts, except substitution, which every page has.

`Layout.embed` writes a term over the table as a term of the page. `Layout.algebra` gives every term of the
page a value, such that an embedded term keeps its value (`Layout.value_embed`) and substitution is read as
substitution.

Conversely, a term of the page at a sort of the table has the value of a term over the primitive terms of the
table (`Layout.purified`). So whatever is supplied for the unknowns of an axiom can be read as an expression
of MM0.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
open Mettapedia.Languages.MM0.Kernel
open Mettapedia.Languages.MM0.GSLTPresentation
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualAssignment (joinSub)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)

variable {H : Sorts} {V W : Type} {signature : TermSignature} {cs : List (Scheme H Constructor)}

/-- **How the sorts and terms of a table are written on a page.** -/
structure Layout (signature : TermSignature) (cs : List (Scheme H Constructor)) (V : Type) where
  /-- The sorts and operations of the page for the sorts and terms of the table. -/
  map : SigMor (tableSignature signature) (Constructor.signature (Terms cs) V)
  sorts : ∀ {s s' : Nat}, map.sortMap s = map.sortMap s' → s = s'
  symbols : ∀ {s s' : Nat} (o : Operation signature s) (o' : Operation signature s'),
    (map.opMap o).1 = (map.opMap o').1 → o.symbol = o'.symbol
  complete : ∀ {s : Nat} (o : (Constructor.signature (Terms cs) V).Op (map.sortMap s)),
    (∃ o' : Operation signature s, map.opMap o' = o) ∨ ∃ a b, o.1 = .substitute a b

namespace Layout
variable (L : Layout signature cs V)

/-- The sort of the page for a sort of the table. -/
abbrev srt (s : Nat) : Ty H V := L.map.sortMap s

/-- Names of the table's arities, as names of the page. -/
def names (e : W → List Nat × Nat) : Frame (Constructor.signature (Terms cs) V) :=
  ⟨W, L.map.toDerived.mapDeclaration e⟩

/-- **A term over the table, written on the page.** Its variables go to variables of the page. -/
def embed {e : W → List Nat × Nat} {Γ : List Nat} {Ω : List (Ty H V)} (μ : VarMap L.map.sortMap Γ Ω) {s : Nat}
    (t : TableTerm signature e Γ s) : Tm (L.names e) Ω (L.srt s) :=
  mapTerm (L.map.withFamily e) μ t

open Classical in
/-- What the operations of the page make of the values of their arguments. An operation of the table is read as
the table says, and every other operation as substitution. -/
noncomputable def algebra (S : Nat → (Nat → Closure) → Value) : Algebra (Constructor.signature (Terms cs) V) :=
  fun o gs => if h : ∃ s, ∃ o' : Operation signature s, (L.map.opMap o').1 = o.1
    then tableAlgebra S h.choose_spec.choose gs
    else (gs.getD 0 fun _ => junk) fun _ => (gs.getD 1 fun _ => junk) fun _ => junk

theorem algebra_image (S : Nat → (Nat → Closure) → Value) {s : Nat} (o : Operation signature s)
    (gs : List ((Nat → Value) → Value)) : L.algebra S (L.map.opMap o) gs = tableAlgebra S o gs := by
  have found : ∃ s', ∃ o' : Operation signature s', (L.map.opMap o').1 = (L.map.opMap o).1 := ⟨s, o, rfl⟩
  have same := L.symbols _ _ found.choose_spec.choose_spec
  have declared : found.choose_spec.choose.declaration = o.declaration :=
    Option.some.inj ((found.choose_spec.choose.known.symm.trans (congrArg signature same)).trans o.known)
  refine (dite_eq_left found).trans ?_
  simp only [tableAlgebra, same, declared]

theorem algebra_other (S : Nat → (Nat → Closure) → Value) {a : Ty H V}
    (o : (Constructor.signature (Terms cs) V).Op a)
    (other : ¬ ∃ s, ∃ o' : Operation signature s, (L.map.opMap o').1 = o.1) (g x : (Nat → Value) → Value) :
    L.algebra S o [g, x] = g fun _ => x fun _ => junk := dite_eq_right other

/-- **An embedded term keeps its value.** -/
theorem value_embed (S : Nat → (Nat → Closure) → Value) {e : W → List Nat × Nat} (names : Names W)
    {Γ : List Nat} {Ω : List (Ty H V)} (μ : VarMap L.map.sortMap Γ Ω) {s : Nat} (t : TableTerm signature e Γ s)
    (ν : Valuation Ω) :
    value (withNames (d := (L.names e).arity) (L.algebra S) names) (L.embed μ t) ν =
      value (withNames (tableAlgebra S) names) t fun s v => ν (L.srt s) (μ s v) :=
  value_mapTerm (L.map.withFamily e) (fun {s} o gs => match s, o with
    | _, .inl o => L.algebra_image S o gs
    | _, .inr (.mk _) => rfl) μ t ν
end Layout

end Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
