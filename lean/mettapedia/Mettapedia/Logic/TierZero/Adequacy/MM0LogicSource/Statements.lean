module

public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Axioms

/-!
# What the page derives is provable in MM0

A theorem of MM0 has a context, hypotheses and a conclusion. `Statement` says them by terms of the table, and
`Statement.sequent` is the corresponding sequent of the page: it has a variable for each bound variable of
the context and a name for each regular variable.

`valid_of_derives`: every sequent that the page of a specification derives holds in MM0. So a theorem
whose sequent is derived is provable (`provable_of_derives`).

What is assumed of the table is what the checker of MM0 imposes, that no term declares a result that depends on a
bound argument, and that the bound arguments of terms have sorts that MM0 allows for dummy variables (`Admitted`).
The regular variables of the theorem do not depend on its bound variables (`GroundRegular`). A page can derive more
than MM0 proves if the bound arguments may have a free sort (`FreeSort.binders_needed`), or if the regular variables
may depend on bound variables (`SmallTable.ground_needed`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
open Mettapedia.Languages.MM0.Kernel hiding Theory
open Mettapedia.Languages.MM0.Kernel.Preterm
open Mettapedia.Languages.MM0 (Kernel.Theory)
open Mettapedia.Languages.MM0.GSLTPresentation
open Mettapedia.Languages.MM0.GSLTCompleteness (DummyAllowedVal GroundRegular)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open GuardedPremises (Query Facts)
open FamilyFormation (Instances EqualityLaw DerivesWith)

/-! ## A theorem as a sequent -/

/-- **The hypotheses and the conclusion of a theorem as terms of the table.** The variables stand for the bound
variables of the context. -/
structure Statement (signature : TermSignature) (ctx : Context) where
  hypotheses : List ((s : Nat) × TableTerm signature (unknowns ctx) (sorts ctx (boundPositions ctx) ++ []) s)
  sort : Nat
  conclusion : TableTerm signature (unknowns ctx) (sorts ctx (boundPositions ctx) ++ []) sort

/-- The terms say what the hypotheses and the conclusion of the theorem say. -/
structure Statement.States {signature : TermSignature} (defs : List (Nat × Definition.Body)) {ctx : Context}
    (t : Statement signature ctx) (hyps : List Preterm) (e : Preterm) : Prop where
  hypotheses : List.Forall₂ (fun t h => HasType signature ctx h [] t.1 ∧
    Writes signature defs ctx (positioned ctx (boundPositions ctx) noPosition) t.2 h) t.hypotheses hyps
  typed : HasType signature ctx e [] t.sort
  writes : Writes signature defs ctx (positioned ctx (boundPositions ctx) noPosition) t.conclusion e

section
variable {H : Sorts} {V : Type} {signature : TermSignature} {cs : List (Scheme H Constructor)}

/-- The variables of the page that stand for the bound variables of a context. -/
abbrev Layout.variables (L : Layout signature cs V) (ctx : Context) :
    VarMap L.map.sortMap (MM0LogicSource.sorts ctx (boundPositions ctx) ++ [])
      ((MM0LogicSource.sorts ctx (boundPositions ctx)).map L.map.sortMap ++ []) :=
  liftVarMap L.map.sortMap noVariables _

/-- **The sequent of a theorem.** -/
def Statement.sequent {ctx : Context} (L : Layout signature cs V) (t : Statement signature ctx) :
    Query Judged (L.names (unknowns ctx)) :=
  ⟨(sorts ctx (boundPositions ctx)).map L.map.sortMap ++ [],
    t.hypotheses.map fun h => theoremOf (L.embed (L.variables ctx) h.2),
    theoremOf (L.embed (L.variables ctx) t.conclusion)⟩
end

/-! ## The conditions on a table and a context -/

/-- **What is assumed of a table**: MM0 admits it, no term declares that its result depends on a bound argument, and
the bound variables of its terms have sorts that are allowed for dummy variables. -/
structure Admitted (T : Kernel.Theory) : Prop where
  runs : ∃ admissions, Theory.Runs {} admissions T
  independent : ∀ {f d}, T.termSignature f = some d → d.dependencies = ∅
  binders : BinderSorts T

theorem Admitted.wellFormed {T : Kernel.Theory} (h : Admitted T) : T.WellFormed :=
  h.runs.elim fun _ runs => runs.wellFormed Theory.empty_wellFormed

theorem Admitted.sound {T : Kernel.Theory} (h : Admitted T) : Sound T where
  defined := h.runs.elim fun _ runs => runs_defined runs h.independent
  dummies f body found s member := by
    obtain ⟨_, _, admitted⟩ := h.wellFormed.definitions f body found
    exact admitted.dummies s member

theorem inside_of_wellFormed {T : Kernel.Theory} {ctx : Context} (h : Context.WellFormed T.sortSignature ctx) :
    Inside ctx := fun _ _ _ known d member => by
  obtain ⟨_, _, found⟩ := (context_wf_getElem? h known).2 _ _ rfl d member
  exact (List.getElem?_eq_some_iff.mp found).1

/-! ## Everything derived holds -/

section
variable {H : Sorts} {V : Type} {T : Kernel.Theory} {cs : List (Scheme H Constructor)}
  (L : Layout T.termSignature cs V) (P : Specification T.termSignature) {ctx : Context} {hyps : List Preterm}

/-- The inferences of a specification hold in MM0. -/
theorem valid_added (admitted : Admitted T) (states : P.States T) (inside : Inside ctx) (ground : GroundRegular ctx) :
    (P.Added L (contextNames L ctx)).Holds (Valid L ctx hyps) := by
  intro ps q rule all
  cases rule with
  | definition mem hs θ => exact valid_definition admitted.sound.defined (states.definitions _ mem) θ
  | «axiom» mem hs θ κ disjoint =>
    obtain ⟨index, decl, known, said⟩ := states.axioms _ mem
    exact valid_axiom admitted.sound admitted.wellFormed inside ground admitted.binders known said
      (states.sorts _ mem) θ κ disjoint fun p hp => all _ (List.mem_map_of_mem hp)
  | dummy allowed hs p => exact valid_dummy allowed p (all _ (List.mem_singleton.mpr rfl))

variable [DecidableEq V] {C : GuardedPremises.Interpretation (contextNames L ctx)}

/-- **What the page of a specification derives holds in MM0.** -/
theorem valid_of_derives (admitted : Admitted T) (states : P.States T) (inside : Inside ctx) (ground : GroundRegular ctx)
    {q : Query Judged (contextNames L ctx)}
    (h : DerivesWith (FamilyFormation.reconstructed (page cs)) (contextNames L ctx) C (EqualityLaw ⊔ P.Added L _) q) :
    Valid L ctx hyps q :=
  (derives_iff _ q).mp h _ (valid_core L ctx hyps) ((Instances.holds_sup _ _ _).mpr
    ⟨(FamilyFormation.equality_iff _).mpr (valid_equality L ctx hyps), valid_added L P admitted states inside ground⟩)

theorem forall₂_exists_right {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' →
    ∀ {a : α}, a ∈ l → ∃ b ∈ l', R a b
  | _, _, .cons h _, _, .head _ => ⟨_, List.mem_cons_self .., h⟩
  | _, _, .cons _ hs, _, .tail _ member =>
    (forall₂_exists_right hs member).elim fun b h => ⟨b, List.mem_cons_of_mem _ h.1, h.2⟩

omit [DecidableEq V] in
/-- **A theorem whose sequent holds in MM0 is provable.** -/
theorem provable_of_valid (admitted : Admitted T) (inside : Inside ctx) {t : Statement T.termSignature ctx} {e : Preterm}
    (said : t.States T.definitions hyps e) (h : Valid L ctx hyps (t.sequent L)) : Provable T ctx hyps e := by
  let none : (a : Ty H V) → Var ([] : List (Ty H V)) a → Nat := fun _ v => nomatch v
  have fits₀ : Fits L (Ω := []) none ctx :=
    ⟨fun _ v => (nomatch (show Var [] _ from v)), fun v => (nomatch (show Var [] _ from v))⟩
  let w : (a : Ty H V) → Var ((sorts ctx (boundPositions ctx)).map L.map.sortMap ++ []) a → Nat :=
    front ((sorts ctx (boundPositions ctx)).map L.map.sortMap) (fun j => (boundPositions ctx).getD j 0) none
  have at_j : ∀ j, j < (sorts ctx (boundPositions ctx)).length →
      ∃ h : j < (boundPositions ctx).length, (boundPositions ctx).getD j 0 = (boundPositions ctx)[j] := fun j hj => by
    have hj' : j < (boundPositions ctx).length := by simpa using hj
    exact ⟨hj', by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']⟩
  have fits : Fits L w ctx := fits₀.front (.refl ctx) (zs := fun j => (boundPositions ctx).getD j 0)
    (fun j hj => by
      obtain ⟨hj', eq⟩ := at_j j hj
      obtain ⟨s, known⟩ := (mem_boundPositions_iff _ _).mp (List.getElem_mem hj')
      simp only [eq, known, List.getElem_map, sortAt_of known]
      rfl)
    (fun i j hi hj same => by
      obtain ⟨hi', eqi⟩ := at_j i hi
      obtain ⟨hj', eqj⟩ := at_j j hj
      exact (List.Nodup.getElem_inj_iff (boundPositions_nodup ctx)).mp (eqi.symm.trans (same.trans eqj)))
    fun _ _ _ v => nomatch (show Var [] _ from v)
  have value : ∀ {s} (p : TableTerm T.termSignature (unknowns ctx) (sorts ctx (boundPositions ctx) ++ []) s) {g : Preterm},
      Writes T.termSignature T.definitions ctx (positioned ctx (boundPositions ctx) noPosition) p g → ∀ M,
        eval (symbolValue T.termSignature T.definitions) (plainReading ctx (regularPositions ctx)) g [] M =
          meaning L ctx (L.embed (L.variables ctx) p) (along w M) := fun p g writes M => by
    refine (writes _ M).trans (Eq.trans (congrArg (value _ p) (funext fun s => funext fun v => ?_))
      (L.value_embed _ _ _ p _).symm)
    refine congrArg (lookup · M) (Eq.trans ?_ (front_liftVarMap L.map.sortMap noVariables none _ _ s v).symm)
    exact congrArg (fun w : (s : Nat) → Var ([] : List Nat) s → Nat => positioned ctx (boundPositions ctx) w s v)
      (funext fun s => funext fun v => (nomatch v))
  obtain ⟨c, more, g, typed, same, proves⟩ := h.2 ctx w
    (.refl ctx) fits (fun j mem => by
      obtain ⟨⟨s', p⟩, member, rfl⟩ := List.mem_map.mp mem
      obtain ⟨g, hg, typed, writes⟩ := forall₂_exists_right said.hypotheses member
      intro s sort ctx₁ ext₁
      obtain rfl := L.sorts sort
      exact ⟨ctx₁, .refl _, g, ext₁.typed typed, value p writes, .hypothesis hg⟩) t.sort rfl ctx (.refl ctx)
  obtain ⟨c', more', proves⟩ := proves.same_value admitted.sound inside more typed (more.typed said.typed)
    ((same []).trans (value t.conclusion said.writes []).symm)
  obtain ⟨ds, allowed, rfl⟩ := more.trans more'
  exact ⟨ds, allowed, proves⟩

/-- **A theorem whose sequent is derived is provable in MM0.** -/
theorem provable_of_derives (admitted : Admitted T) (states : P.States T) (inside : Inside ctx) (ground : GroundRegular ctx)
    {t : Statement T.termSignature ctx} {e : Preterm} (said : t.States T.definitions hyps e)
    (h : DerivesWith (FamilyFormation.reconstructed (page cs)) (contextNames L ctx) C (EqualityLaw ⊔ P.Added L _)
      (t.sequent L)) : Provable T ctx hyps e :=
  provable_of_valid L admitted inside said (valid_of_derives L P admitted states inside ground h)
end

end Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
