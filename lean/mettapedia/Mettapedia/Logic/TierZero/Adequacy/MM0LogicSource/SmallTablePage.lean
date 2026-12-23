module

public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.SmallTable
public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.LiteralPage
public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.EveryTable

/-!
# The page of the small table

What the pages of the table of `SmallTable` derive about its axiom

    axiom pair {x y: nat} (p: wff x) (q: wff y): all x p > all y q > G;

* `renamed_derived`: every page derives `G` from `all x (P x)`. On a page this is the same as `all y (P y)`. MM0 without
  renaming does not derive it (`not_derived`).
* `schematic_derived`: every page whose axioms have no parameters derives `G` from `all x p`, where `p` may depend on
  `x`. On a page `p` is a name with an argument. It can be applied to every variable, and so it can be put for both
  formula variables of the axiom. MM0 does not prove this theorem, also with renaming (`schematic_not_provable`).
* `ground_needed`: the table has such a page (`specification`). So the agreement theorem is false for theorems whose
  regular variables depend on bound variables, and its condition `GroundRegular` cannot be left out.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.SmallTable
open Mettapedia.Languages.MM0.Kernel hiding Theory
open Mettapedia.Languages.MM0.Kernel.Preterm
open Mettapedia.Languages.MM0 (Kernel.Theory)
open Mettapedia.Languages.MM0.GSLTPresentation
open Mettapedia.Languages.MM0.GSLTCompleteness (GroundRegular)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open FamilyFormation (EqualityLaw DerivesWith)

/-! ## Values -/

/-- Values for different new variables are the values that a stack gives to them. -/
theorem stack_of_values {arguments : Context} : ∀ {xs : List Nat}, xs.Nodup → ∀ ν : Valuation (sorts arguments xs ++ []),
    ∃ M : Stack, ∀ s v, lookup (positioned arguments xs noPosition s v) M = ν s v
  | [], _, _ => ⟨[], fun _ v => nomatch (show Var [] _ from v)⟩
  | x :: xs, nodup, ν => by
    obtain ⟨M, values⟩ := stack_of_values (List.nodup_cons.mp nodup).2 fun s v => ν s (.succ v)
    refine ⟨(x, ν _ .zero) :: M, fun s v => ?_⟩
    match s, v with
    | _, .zero => exact (lookup_cons _ _ _).trans (ite_eq_left rfl)
    | _, .succ v =>
      have other : positioned arguments xs noPosition _ v ≠ x := fun same =>
        (List.nodup_cons.mp nodup).1 (same ▸ positioned_mem _ v)
      exact (lookup_cons _ _ _).trans ((ite_eq_right other).trans (values _ v))

/-- The value of `all x p` for a formula variable `p` that depends on `x` only. -/
theorem value_all {c : Context} (names : Names (Fin (regularPositions c).length)) {x y : Nat}
    (regular : y ∈ regularPositions c) (scope : scopeOf c y = [x]) (M : Stack) :
    eval (symbolValue table.termSignature table.definitions) (reading c (regularPositions c) names) (all x (.var y)) [] M =
      fun n => .app (.symbol 0) (.abs (names ⟨(regularPositions c).idxOf y, List.idxOf_lt_length_of_mem regular⟩
        [level n] (n + 1))) := by
  refine (eval_spine 0 [.var x, .var y] M).trans ((symbolValue_primitive rfl _).trans (funext fun n => ?_))
  show Nameless.app (.symbol 0) (.abs (closures (symbolValue table.termSignature table.definitions)
    (reading c (regularPositions c) names) [.var x, .var y] M 1 [(0, level n)] (n + 1))) = _
  rw [closures_at rfl]
  show Nameless.app (.symbol 0) (.abs (reading c (regularPositions c) names y ((x, level n) :: M) (n + 1))) = _
  rw [reading_regular names regular regular, scope]
  simp [lookup_cons]

/-! ## `p` for both formula variables of the axiom -/

/-- Each formula variable of the axiom `pair` depends on one bound variable. -/
theorem pair_variables : ∀ i : Fin (regularPositions pairAxiom.arguments).length,
    scopeOf pairAxiom.arguments (regularPositions pairAxiom.arguments)[i.val] = [i.val] ∧
      sortAt pairAxiom.arguments (regularPositions pairAxiom.arguments)[i.val] = wff ∧
        sortAt pairAxiom.arguments i.val = nat := by decide +kernel

theorem schematic_inside : Inside schematic := inside_of_wellFormed (T := table)
  ((Context.check_iff _ _).mp (by decide +kernel))

section
variable {H : Sorts} {V : Type} {cs : List (Scheme H Constructor)} {L : Layout table.termSignature cs V} {Ω : List (Ty H V)}

/-- What is supplied for a formula variable of the axiom: `p` at the new variable. -/
theorem supply_exists (K : L.Placing schematic Ω) (i : Fin (regularPositions pairAxiom.arguments).length) :
    ∃ q : Tm (contextNames L schematic)
        ((nameArity pairAxiom.arguments (regularPositions pairAxiom.arguments) i).1.map L.map.sortMap ++ Ω)
        (L.srt (nameArity pairAxiom.arguments (regularPositions pairAxiom.arguments) i).2),
      L.Normal table.definitions q ∧ ∀ (names : Names (Fin (regularPositions schematic).length)) (v : Value) (ν : Valuation Ω),
        valueWith L schematic names q (under _ (fun j => [v].getD j junk) ν) = names ⟨0, by decide⟩ [v] := by
  obtain ⟨scope, sort, bound⟩ := pair_variables i
  have only : ∀ u ∈ scopeOf pairAxiom.arguments (regularPositions pairAxiom.arguments)[i.val], u = i.val := fun u hu =>
    List.mem_singleton.mp (scope ▸ hu)
  have typed : HasType table.termSignature schematic (.var 1) []
      (sortAt pairAxiom.arguments (regularPositions pairAxiom.arguments)[i.val]) := by
    rw [sort]
    exact .var (show schematic[1]? = some (.regular wff {0}) from rfl)
  obtain ⟨q, normal, values, _⟩ := L.supply_of table_admitted.sound.defined (allowed := fun _ => True) (.refl schematic)
    schematic_inside typed K (srt := sortAt pairAxiom.arguments) (z := fun _ => 0)
    (xs := scopeOf pairAxiom.arguments (regularPositions pairAxiom.arguments)[i.val])
    (fun u hu => by rw [only u hu, bound]; rfl) fun u hu v hv _ => (only u hu).trans (only v hv).symm
  refine ⟨q, normal, fun names v ν => (values names (fun j => [v].getD j junk) ν [(0, v)] (fun u hu _ => ?_)
    fun y s h occurs other => ?_).trans ?_⟩
  · have first : (scopeOf pairAxiom.arguments (regularPositions pairAxiom.arguments)[i.val]).idxOf u = 0 := by
      rw [scope, only u hu]
      simp
    rw [first]
    rfl
  · cases occurs with
    | bound known => cases known
    | regular known member =>
      cases known
      exact absurd (Finset.mem_singleton.mp member) (other i.val (scope ▸ List.mem_singleton.mpr rfl))
  · exact (reading_regular names (by decide) (by decide) _).trans rfl

/-- **Both premises of the axiom say `all x p`**, if `p` is supplied for its formula variables. -/
theorem premise_value {θ : Supply L pairAxiom.arguments (contextNames L schematic) Ω}
    (given : ∀ i names v ν, valueWith L schematic names (θ i) (under _ (fun j => [v].getD j junk) ν) =
      names ⟨0, by decide⟩ [v])
    {x y : Nat} (regular : y ∈ regularPositions pairAxiom.arguments) (scope : scopeOf pairAxiom.arguments y = [x])
    {p : Premise table.termSignature pairAxiom.arguments []} (said : p.States table.definitions (all x (.var y)))
    (κ : VarMap L.map.sortMap (sorts pairAxiom.arguments [] ++ []) Ω) (names : Names (Fin (regularPositions schematic).length))
    (ν : Valuation ((sorts pairAxiom.arguments p.binders).map L.map.sortMap ++ Ω)) (M : Stack) :
    valueWith L schematic names (L.fill θ (fun _ v => weakenVar (S := Constructor.signature (Terms cs) V) _ v)
        (liftVarMap L.map.sortMap κ (sorts pairAxiom.arguments p.binders)) p.statement) ν =
      readWith table schematic names (all 0 (.var 1)) M := by
  obtain ⟨N, values⟩ := stack_of_values (arguments := pairAxiom.arguments) (xs := p.binders)
    (by simpa using said.distinct) fun s v => ν (L.srt s) (liftVarMap L.map.sortMap κ (sorts pairAxiom.arguments p.binders) s v)
  refine (L.value_fill _ names θ _ _ p.statement ν).trans ((congrArg (value _ p.statement)
    (funext fun s => funext fun v => (values s v).symm)).trans ((said.writes _ N).symm.trans ?_))
  refine (value_all _ regular scope N).trans (Eq.trans (funext fun n => ?_)
    (value_all names (c := schematic) (x := 0) (y := 1) (by decide) rfl M).symm)
  exact congrArg (fun v : Value => Nameless.app (.symbol 0) (.abs (v (n + 1)))) (given _ names (level n) _)
end

/-! ## The pages derive `G` -/

section
variable {H : Sorts} {V : Type} [DecidableEq V] {cs : List (Scheme H Constructor)} (L : Layout table.termSignature cs V)
  {R : Specification table.termSignature} (states : R.States table)
include states

/-- **From `all x (P x)`**: a page does not know the names of bound variables. -/
theorem renamed_derived {t : Statement table.termSignature [.bound nat]}
    (said : t.States table.definitions [all 0 (P (.var 0))] G) {C : GuardedPremises.Interpretation (contextNames L [.bound nat])} :
    DerivesWith (FamilyFormation.reconstructed (page cs)) (contextNames L [.bound nat]) C (EqualityLaw ⊔ R.Added L _)
      (t.sequent L) :=
  (agreement L R table_admitted states ((Context.check_iff _ _).mp (by decide +kernel)) (by simp [GroundRegular]) said
    (List.forall_mem_singleton.mpr ((freeVariables_eq_some_iff _ _ _ _).mp (by decide +kernel)))).mpr provable_with_renaming

/-- **From `all x p`**, where `p` may depend on `x`: the page puts `p` for both formula variables of the axiom `pair`. -/
theorem schematic_derived (plain : ∀ c ∈ R.axioms, c.parameters = []) {t : Statement table.termSignature schematic}
    (said : t.States table.definitions [all 0 (.var 1)] G) {C : GuardedPremises.Interpretation (contextNames L schematic)} :
    DerivesWith (FamilyFormation.reconstructed (page cs)) (contextNames L schematic) C (EqualityLaw ⊔ R.Added L _)
      (t.sequent L) := by
  refine derives_of_complete states table_admitted.sound fun D complete => ?_
  have available := complete.available said
    (List.forall_mem_singleton.mpr ((freeVariables_eq_some_iff _ _ _ _).mp (by decide +kernel)))
  obtain ⟨K, _, express⟩ := L.variables_express (ctx := schematic)
  obtain ⟨a, mem, stated⟩ := states.every_axiom 2 pairAxiom rfl
  have none := plain a mem
  obtain ⟨arguments, parameters, premises, sort, statement⟩ := a
  obtain ⟨same, _, _, stated, typed, writes⟩ := stated
  obtain rfl : arguments = pairAxiom.arguments := same
  obtain rfl : parameters = [] := none
  choose θ normal given using supply_exists (L := L) K
  obtain ⟨hypotheses, sort', conclusion⟩ := t
  obtain rfl : sort = wff := formula_sort typed fun _ h => nomatch h
  obtain rfl : sort' = wff := formula_sort said.typed fun _ h => nomatch h
  have derived := complete.added _ _ (.axiom mem (Statement.sequent L ⟨hypotheses, wff, conclusion⟩).hypotheses θ
    (fun _ v => nomatch (show Var [] _ from v))
    ⟨fun v => (nomatch (show Var [] _ from v)), fun _ _ v => (nomatch (show Var [] _ from v))⟩) (fun q hq => ?_)
  · refine complete.replaced (complete.defines.unfolded_embed conclusion _)
      (complete.defines.unfolded_instance θ normal _ _ _) (fun names ν => ?_) derived
    obtain ⟨M, proper, agrees⟩ := K.stack_exists ν
    refine Eq.trans ?_ (express said.writes names ν M proper agrees).symm
    refine (L.value_fill _ names θ _ _ statement ν).trans ((congrArg (value _ statement)
      (funext fun s => funext fun v => nomatch (show Var [] _ from v))).trans (writes _ []).symm)
  · obtain ⟨premise, hp, rfl⟩ := List.mem_map.mp hq
    obtain ⟨h, hh, here⟩ := forall₂_exists_right stated hp
    obtain ⟨s, typed', q, member, unfolded, values⟩ := available.weakened complete.equality
      ((sorts pairAxiom.arguments premise.binders).map L.map.sortMap) _ (List.mem_singleton.mpr rfl)
    have same : premise.sort = wff ∧ ∀ κ names ν M,
        valueWith L schematic names (L.fill θ (fun _ v => weakenVar (S := Constructor.signature (Terms cs) V) _ v)
          (liftVarMap L.map.sortMap κ (sorts pairAxiom.arguments premise.binders)) premise.statement) ν =
            readWith table schematic names (all 0 (.var 1)) M := by
      rcases List.mem_cons.mp hh with rfl | hh
      · exact ⟨formula_sort here.typed (fun _ h => nomatch h), premise_value given (by decide) rfl here⟩
      · obtain rfl := List.mem_singleton.mp hh
        exact ⟨formula_sort here.typed (fun _ h => nomatch h), premise_value given (by decide) rfl here⟩
    obtain ⟨binders, sort, term⟩ := premise
    obtain ⟨rfl, equal⟩ := same
    obtain rfl : s = wff := formula_sort typed' fun _ h => nomatch h
    exact complete.replaced (complete.defines.unfolded_instance θ normal _ _ _) unfolded
      (fun names ν => (values names ν []).trans (equal _ names ν []).symm) (complete.core.hypothesis member)
end

/-! ## A page of the table -/

/-- The clauses of the three axioms, computed from the table. -/
def specification : Specification table.termSignature where
  definitions := []
  axioms := [(axiomClause table.termSignature pairAxiom).get (by kernel_rfl),
    (axiomClause table.termSignature useAxiom).get (by kernel_rfl),
    (axiomClause table.termSignature someAxiom).get (by kernel_rfl)]

theorem specification_plain : ∀ c ∈ specification.axioms, c.parameters = [] :=
  List.forall_mem_cons.mpr ⟨by kernel_rfl, List.forall_mem_cons.mpr ⟨by kernel_rfl,
    List.forall_mem_singleton.mpr (by kernel_rfl)⟩⟩

theorem specification_sorts : ∀ c ∈ specification.axioms, ∀ x ∈ boundPositions c.arguments, sortAt c.arguments x = nat := by
  decide +kernel

/-- **The clauses state the table.** -/
theorem specification_states : specification.States table :=
  Specification.states_of_clauses table_admitted.sound.defined
    (uses_in_scope table_admitted.sound.defined fun _ _ found => nomatch found) .nil
    (.cons ⟨rfl, (Option.some_get _).symm⟩ (.cons ⟨rfl, (Option.some_get _).symm⟩
      (.cons ⟨rfl, (Option.some_get _).symm⟩ .nil)))
    fun c mem x bound _ => (specification_sorts c mem x bound).symm ▸ nat_allowed

/-- **The condition on the regular variables of the theorem is needed in `agreement`.** The table has a page that states
it and that derives `G` from `all x p`, and this is not provable. -/
theorem ground_needed {V : Type} [DecidableEq V] : ∃ (H : Sorts) (cs : List (Scheme H Constructor))
    (L : Layout table.termSignature cs V) (R : Specification table.termSignature) (t : Statement table.termSignature schematic),
      R.States table ∧ t.States table.definitions [all 0 (.var 1)] G ∧
        (∀ C, DerivesWith (FamilyFormation.reconstructed (page cs)) (contextNames L schematic) C (EqualityLaw ⊔ R.Added L _)
          (t.sequent L)) ∧ ¬ Provable table schematic [all 0 (.var 1)] G := by
  obtain ⟨_, _, ⟨L⟩⟩ := layout_exists (V := V) (T := table) (List.cons_ne_nil _ _)
    (name := fun s => String.ofList (List.replicate s 's')) (fun same => by simpa using congrArg String.length same) fun _ => ""
  obtain ⟨t, said⟩ := statement_exists table_admitted.sound.defined schematic_inside (hyps := [all 0 (.var 1)]) (e := G)
    (List.forall_mem_singleton.mpr ⟨wff, infer_sound (by kernel_rfl)⟩) ⟨wff, infer_sound (by kernel_rfl)⟩
  exact ⟨_, _, L, specification, t, specification_states, said,
    fun _ => schematic_derived L specification_states specification_plain said, schematic_not_provable⟩

end Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.SmallTable
