module

public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.LiteralPage
public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.EveryTable

/-!
# A table with a free sort

A specification in which a term binds a variable of a free sort:

    strict provable sort wff;
    free sort nat;
    strict sort set;
    term ab {x: nat} (p: wff x): set;
    term G: wff;
    axiom use (A: set): G;

MM0 allows no dummy variables of a free sort. So the empty context has no expression of the sort `set`, because
`ab x p` needs a variable `x`, and nothing is provable there (`not_provable`). On the page `ab ^x.G` is a closed term.
It can be supplied for `A`, and every page of the table derives `G` (`derived`).

`binders_needed`: the agreement theorem is therefore false for this table. Its condition that the bound arguments of
terms have sorts that are allowed for dummy variables cannot be left out.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.FreeSort
open Mettapedia.Languages.MM0.Kernel hiding Theory
open Mettapedia.Languages.MM0.Kernel.Preterm
open Mettapedia.Languages.MM0 (Kernel.Theory)
open Mettapedia.Languages.MM0.GSLTPresentation
open Mettapedia.Languages.MM0.GSLTCompleteness (DummyAllowedVal)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open FamilyFormation (EqualityLaw DerivesWith)

/-! ## The table -/

/-- The sort of formulas. -/
abbrev wff : Nat := 0
/-- The free sort. -/
abbrev nat : Nat := 1
/-- The sort of `ab x p`. -/
abbrev set : Nat := 2

abbrev G : Preterm := .term 1

/-- `axiom use (A: set): G;` -/
abbrev useAxiom : TheoremDecl := ⟨[.regular set ∅], [], G⟩

/-- **The table**, with the newest declaration first. -/
def table : Kernel.Theory where
  sorts := [(set, { strict := true }), (nat, { free := true }), (wff, { strict := true, provable := true })]
  terms := [(1, ⟨[], wff, ∅⟩), (0, ⟨[.bound nat, .regular wff {0}], set, ∅⟩)]
  definitions := []
  theorems := [(0, useAxiom)]

/-- Its declarations, in their order. -/
def declarations : List Admission :=
  [.sort wff { strict := true, provable := true }, .sort nat { free := true }, .sort set { strict := true },
    .term 0 ⟨[.bound nat, .regular wff {0}], set, ∅⟩, .term 1 ⟨[], wff, ∅⟩, .axiomDecl 0 useAxiom]

/-- **MM0 admits the declarations.** -/
theorem table_runs : Theory.Runs {} declarations table :=
  (Theory.run_eq_some_iff _ _ _).mp (by kernel_reflexivity)

theorem table_independent {f : Nat} {d : TermDecl} (known : table.termSignature f = some d) : d.dependencies = ∅ :=
  (by decide +kernel : ∀ p ∈ table.terms, p.2.dependencies = ∅) _ (lookup_mem known)

theorem table_sound : Sound table := ⟨runs_defined table_runs table_independent, fun _ _ found => nomatch found⟩

/-! ## MM0 does not prove `G` -/

/-- No sort of the table is allowed for dummy variables. -/
theorem no_dummies {s : Nat} : ¬ DummyAllowedVal table s := fun ⟨_, known, strict, free⟩ =>
  (by decide +kernel : ∀ p ∈ table.sorts, p.2.strict = false → p.2.free = false → False) _ (lookup_mem known) strict free

/-- In the empty context there is no expression of the sort `set`. -/
theorem no_set {e : Preterm} (typed : HasType table.termSignature [] e [] set) : False := by
  rcases typed_shape typed with ⟨_, _, _, known, _⟩ | ⟨_, d, _, _, known, sort, fits⟩
  · simp at known
  · have first := (by decide +kernel : ∀ p ∈ table.terms, p.2.resultSort = set → p.2.arguments.head? = some (.bound nat))
      _ (lookup_mem known) sort
    cases h : d.arguments with
    | nil => simp [h] at first
    | cons b bs =>
      rw [h] at fits
      obtain rfl : b = .bound nat := by simpa [h] using first
      cases fits with
      | cons fit _ => cases fit with
        | bound known => simp at known

/-- **Nothing is provable in the empty context.** -/
theorem not_provable {e : Preterm} : ¬ Provable table [] [] e := by
  rintro ⟨ds, allowed, h⟩
  obtain rfl : ds = [] := List.eq_nil_iff_forall_not_mem.mpr fun s mem => no_dummies (allowed s mem)
  suffices ∀ {e : Preterm}, ¬ Proves table [] [] e from this h
  intro e h
  induction h with
  | hypothesis mem => cases mem
  | theoremApp known instantiates _ _ =>
    have typed := instantiates.admissible.typed
    obtain ⟨_, rfl⟩ : _ ∧ _ = useAxiom := by simpa [table] using lookup_mem known
    cases typed with
    | cons fit _ => cases fit with
      | regular typed => exact no_set typed
  | conversion _ _ ih => exact ih
  | alpha _ _ _ _ ih => exact ih

/-! ## The page derives `G` -/

/-- The closed term `ab ^x.G`. -/
def closedSet : TableTerm (primitives table.termSignature table.definitions) (unknowns []) [] set :=
  .op (.inl ⟨0, ⟨[.bound nat, .regular wff {0}], set, ∅⟩, by kernel_rfl, rfl⟩)
    (kernel! (Args.cons (S := ContextualFamily.signature (tableSignature (primitives table.termSignature table.definitions))
      (unknowns [])) (Γ := []) (bs := [nat]) (.op (.inl ⟨1, ⟨[], wff, ∅⟩, by kernel_rfl, rfl⟩) .nil) .nil))

section
variable {H : Sorts} {V : Type} {cs : List (Scheme H Constructor)} {L : Layout table.termSignature cs V} {Ω : List (Ty H V)}

/-- What is supplied for the argument of the axiom. -/
theorem supply_exists (i : Fin (regularPositions useAxiom.arguments).length) :
    ∃ q : Tm (contextNames L []) ((nameArity useAxiom.arguments (regularPositions useAxiom.arguments) i).1.map L.map.sortMap ++ Ω)
      (L.srt (nameArity useAxiom.arguments (regularPositions useAxiom.arguments) i).2), L.Normal table.definitions q := by
  have sort : (nameArity useAxiom.arguments (regularPositions useAxiom.arguments) i).2 = set :=
    (by decide +kernel : ∀ i, (nameArity useAxiom.arguments (regularPositions useAxiom.arguments) i).2 = set) i
  rw [sort]
  exact ⟨L.normal (fun _ v => nomatch (show Var [] _ from v)) closedSet, L.normal_written _ _⟩

variable [DecidableEq V] {R : Specification table.termSignature}

/-- **Every page of the table derives `G`**, with `ab ^x.G` for the argument of the axiom. -/
theorem derived (states : R.States table) {t : Statement table.termSignature []} (said : t.States table.definitions [] G)
    {C : GuardedPremises.Interpretation (contextNames L [])} :
    DerivesWith (FamilyFormation.reconstructed (page cs)) (contextNames L []) C (EqualityLaw ⊔ R.Added L _)
      (t.sequent L) := by
  refine derives_of_complete states table_sound fun D complete => ?_
  obtain ⟨K, _, express⟩ := L.variables_express (ctx := [])
  obtain ⟨a, mem, stated⟩ := states.every_axiom 0 useAxiom rfl
  obtain ⟨arguments, parameters, premises, sort, statement⟩ := a
  obtain ⟨same, _, bound, stated, typed, writes⟩ := stated
  obtain rfl : arguments = useAxiom.arguments := same
  obtain rfl : parameters = [] := List.eq_nil_iff_forall_not_mem.mpr fun x mem =>
    absurd (bound x mem) ((by decide +kernel : boundPositions useAxiom.arguments = []) ▸ List.not_mem_nil)
  obtain rfl : premises = [] := List.forall₂_nil_right_iff.mp stated
  choose θ normal using supply_exists (L := L) (Ω := (sorts [] (boundPositions [])).map L.map.sortMap ++ [])
  obtain ⟨hypotheses, sort', conclusion⟩ := t
  have derived := complete.added _ _ (.axiom mem (Statement.sequent L ⟨hypotheses, sort', conclusion⟩).hypotheses θ
    (fun _ v => nomatch (show Var [] _ from v))
    ⟨fun v => (nomatch (show Var [] _ from v)), fun _ _ v => (nomatch (show Var [] _ from v))⟩) (fun q hq => nomatch hq)
  obtain rfl : sort = sort' := by
    have h := (infer_eq_some_iff _ _ _ _ _).mpr typed
    have h' := (infer_eq_some_iff _ _ _ _ _).mpr said.typed
    exact congrArg (fun r => (r.getD ([], 0)).2) (h.symm.trans h')
  refine complete.replaced (complete.defines.unfolded_embed conclusion _)
    (complete.defines.unfolded_instance θ normal _ _ _) (fun names ν => ?_) derived
  obtain ⟨M, proper, agrees⟩ := K.stack_exists ν
  refine Eq.trans ?_ (express said.writes names ν M proper agrees).symm
  exact (L.value_fill _ names θ _ _ statement ν).trans ((congrArg (value _ statement)
    (funext fun s => funext fun v => nomatch (show Var [] _ from v))).trans (writes _ []).symm)
end

/-! ## A page of the table -/

theorem table_uses (f : Nat) : UsesInScope table.termSignature (symbolValue table.termSignature table.definitions) f :=
  uses_in_scope table_sound.defined (fun _ _ found => nomatch found) f

/-- The clause of the axiom, computed from the table. -/
def specification : Specification table.termSignature where
  definitions := []
  axioms := [(axiomClause table.termSignature useAxiom).get (by kernel_rfl)]

/-- **The clause states the table.** -/
theorem specification_states : specification.States table :=
  Specification.states_of_clauses table_sound.defined table_uses .nil (.cons ⟨rfl, (Option.some_get _).symm⟩ .nil)
    fun c mem x bound _ => absurd bound (List.eq_nil_iff_forall_not_mem.mp
      ((by decide +kernel : ∀ c ∈ specification.axioms, boundPositions c.arguments = []) c mem) x)

/-- **The condition on the sorts of bound arguments is needed in `agreement`.** MM0 admits the table (`table_runs`), and
the table has a page that states it and that derives `G`, which is not provable. -/
theorem binders_needed {V : Type} [DecidableEq V] : ∃ (H : Sorts) (cs : List (Scheme H Constructor))
    (L : Layout table.termSignature cs V) (R : Specification table.termSignature) (t : Statement table.termSignature []),
      R.States table ∧ t.States table.definitions [] G ∧
        (∀ C, DerivesWith (FamilyFormation.reconstructed (page cs)) (contextNames L []) C (EqualityLaw ⊔ R.Added L _)
          (t.sequent L)) ∧ ¬ Provable table [] [] G := by
  obtain ⟨_, _, ⟨L⟩⟩ := layout_exists (V := V) (T := table) (List.cons_ne_nil _ _)
    (name := fun s => String.ofList (List.replicate s 's')) (fun same => by simpa using congrArg String.length same) fun _ => ""
  exact ⟨_, _, L, specification, (literalStatement table.termSignature [] [] G).get (by kernel_rfl), specification_states,
    literalStatement_states table_uses (Option.some_get _).symm,
    fun _ => derived specification_states (literalStatement_states table_uses (Option.some_get _).symm), not_provable⟩

end Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.FreeSort
