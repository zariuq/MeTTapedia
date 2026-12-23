module

public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Instances

/-!
# A small table

A specification with the sorts `wff` and `nat`, the terms `all {x: nat} (p: wff x): wff`, `P (a: nat): wff`, `Q: wff`
and `G: wff`, and three axioms:

    axiom some (a: nat): P a;
    axiom use (a: nat): P a > Q;
    axiom pair {x y: nat} (p: wff x) (q: wff y): all x p > all y q > G;

It shows what belongs to `Provable`, and for which theorems.

* **Dummy variables**: `Q` is provable in the empty context with a dummy variable (`provable_with_dummy`), and without
  one nothing is provable there (`nothing_without_dummies`).
* **Renaming of bound variables**: `G` follows from `all x (P x)` if this may be read as `all y (P y)`
  (`provable_with_renaming`). The kernel of MM0 has no such step, and these axioms do not give it either. So it does not
  derive `G`, whatever dummy variables are used (`not_derived`).
* **A formula variable that depends on a bound variable**: in the context `{x: nat} (p: wff x)`, `G` is not provable from
  `all x p`, also with renaming (`schematic_not_provable`). No expression of MM0 says what `p` says with another
  variable in place of `x`.

The page of the table derives `G` in the last two cases (`SmallTablePage`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.SmallTable
open Mettapedia.Languages.MM0.Kernel hiding Theory
open Mettapedia.Languages.MM0.Kernel.Preterm
open Mettapedia.Languages.MM0 (Kernel.Theory Kernel.Derives)
open Mettapedia.Languages.MM0.GSLTPresentation
open Mettapedia.Languages.MM0.GSLTCompleteness (AlphaEq AlphaEqUnder DummyAllowedVal binderSortsNonFree
  binderSortsNonFree_term extractBoundPairs lookupPair)

/-! ## The table -/

/-- The sort of formulas. -/
abbrev wff : Nat := 0
/-- The sort of what `P` is about. -/
abbrev nat : Nat := 1

abbrev all (x : Nat) (p : Preterm) : Preterm := .app (.app (.term 0) (.var x)) p
abbrev P (a : Preterm) : Preterm := .app (.term 1) a
abbrev Q : Preterm := .term 2
abbrev G : Preterm := .term 3

/-- `axiom some (a: nat): P a;` -/
abbrev someAxiom : TheoremDecl := ⟨[.regular nat ∅], [], P (.var 0)⟩
/-- `axiom use (a: nat): P a > Q;` -/
abbrev useAxiom : TheoremDecl := ⟨[.regular nat ∅], [P (.var 0)], Q⟩
/-- `axiom pair {x y: nat} (p: wff x) (q: wff y): all x p > all y q > G;` -/
abbrev pairAxiom : TheoremDecl :=
  ⟨[.bound nat, .bound nat, .regular wff {0}, .regular wff {1}], [all 0 (.var 2), all 1 (.var 3)], G⟩

/-- **The table**, with the newest declaration first. -/
def table : Kernel.Theory where
  sorts := [(nat, {}), (wff, { strict := true, provable := true })]
  terms := [(3, ⟨[], wff, ∅⟩), (2, ⟨[], wff, ∅⟩), (1, ⟨[.regular nat ∅], wff, ∅⟩),
    (0, ⟨[.bound nat, .regular wff {0}], wff, ∅⟩)]
  definitions := []
  theorems := [(2, pairAxiom), (1, useAxiom), (0, someAxiom)]

/-- Its declarations, in their order. -/
def declarations : List Admission :=
  [.sort wff { strict := true, provable := true }, .sort nat {}, .term 0 ⟨[.bound nat, .regular wff {0}], wff, ∅⟩,
    .term 1 ⟨[.regular nat ∅], wff, ∅⟩, .term 2 ⟨[], wff, ∅⟩, .term 3 ⟨[], wff, ∅⟩, .axiomDecl 0 someAxiom,
    .axiomDecl 1 useAxiom, .axiomDecl 2 pairAxiom]

/-- **MM0 admits the declarations.** -/
theorem table_runs : Theory.Runs {} declarations table :=
  (Theory.run_eq_some_iff _ _ _).mp (by kernel_reflexivity)

theorem table_binders : binderSortsNonFree table = true := by decide +kernel

theorem table_independent : ∀ p ∈ table.terms, p.2.dependencies = ∅ := by decide +kernel

/-- **The table satisfies the conditions of the agreement theorem.** -/
theorem table_admitted : Admitted table where
  runs := ⟨_, table_runs⟩
  independent known := table_independent _ (lookup_mem known)
  binders known _ _ here := binderSortsNonFree_term table_binders known _ (List.mem_of_getElem? here)

theorem nat_allowed : DummyAllowedVal table nat := ⟨_, rfl, rfl, rfl⟩

/-- The axioms of the table. -/
theorem axiom_cases {index : Nat} {decl : TheoremDecl} (known : table.theoremSignature index = some decl) :
    decl = pairAxiom ∨ decl = useAxiom ∨ decl = someAxiom := by
  have mem : (index, decl) ∈ table.theorems := lookup_mem known
  simp only [table, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
  rcases mem with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  exacts [.inl rfl, .inr (.inl rfl), .inr (.inr rfl)]

theorem results : ∀ p ∈ table.terms, p.2.resultSort = wff := by decide +kernel

/-- Every expression that is not a variable is a formula. -/
theorem formula_sort {c : Context} {e : Preterm} {s : Nat} (typed : HasType table.termSignature c e [] s)
    (application : ∀ x, e ≠ .var x) : s = wff := by
  rcases typed_shape typed with ⟨x, _, same, _⟩ | ⟨_, _, _, _, known, rfl, _⟩
  exacts [absurd same (application x), results _ (lookup_mem known)]

/-! ## A proof that needs a dummy variable -/

/-- There is no closed expression of the sort `nat`. -/
theorem not_closed {e : Preterm} (typed : HasType table.termSignature [] e [] nat) : False := by
  rcases typed_shape typed with ⟨_, _, _, known, _⟩ | ⟨_, _, _, _, known, sort, _⟩
  · simp at known
  · exact absurd ((results _ (lookup_mem known)).symm.trans sort) (by decide)

/-- **Without dummy variables nothing is provable in the empty context**: every axiom has a variable of the sort `nat`. -/
theorem nothing_without_dummies {e : Preterm} : ¬ Proves table [] [] e := by
  intro h
  induction h with
  | hypothesis mem => cases mem
  | theoremApp known instantiates _ _ =>
    have typed := instantiates.admissible.typed
    rcases axiom_cases known with rfl | rfl | rfl
    · cases typed with
      | cons fit _ => cases fit with
        | bound known => simp at known
    all_goals
      cases typed with
      | cons fit _ => cases fit with
        | regular typed => exact not_closed typed
  | conversion _ _ ih => exact ih
  | alpha _ _ _ _ ih => exact ih

/-- **With a dummy variable `Q` is provable.** -/
theorem provable_with_dummy : Provable table [] [] Q := by
  refine ⟨[nat], List.forall_mem_singleton.mpr nat_allowed, ?_⟩
  have some : Proves table [.bound nat] [] (P (.var 0)) :=
    .theoremApp (index := 0) (as := [.var 0]) (inst := ⟨[], P (.var 0)⟩) rfl
      ((TheoremDecl.instantiate_eq_some_iff _ _ _ _ _).mp (by kernel_reflexivity)) (by simp)
  exact .theoremApp (index := 1) (as := [.var 0]) (inst := ⟨[P (.var 0)], Q⟩) rfl
    ((TheoremDecl.instantiate_eq_some_iff _ _ _ _ _).mp (by kernel_reflexivity)) (List.forall_mem_singleton.mpr some)

/-! ## Expressions of the table up to renaming -/

section
variable {c : Context} {ρ : List (Nat × Nat)}

/-- The table has no definitions, so conversion is identity. -/
theorem converts_same {l r : Preterm} {s : Nat} (h : Converts table.termSignature table.definitionSignature c l r s) :
    l = r := by
  induction h using Converts.rec (motive_2 := fun ls rs _ _ => ls = rs) with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | congruence _ _ ih => rw [ih]
  | unfold _ unfolds _ => cases unfolds with
    | intro _ body => cases body
  | nil => rfl
  | cons _ _ _ _ ih ih' => rw [ih, ih']

/-- Renaming of a quantified variable. -/
theorem alpha_all {x y : Nat} {p q : Preterm} (hx : c[x]? = some (.bound nat)) (hy : c[y]? = some (.bound nat))
    (h : AlphaEqUnder table c ((x, y) :: ρ) p q) : AlphaEqUnder table c ρ (all x p) (all y q) := by
  refine AlphaEqUnder.term (tid := 0) (td := ⟨[.bound nat, .regular wff {0}], wff, ∅⟩) (args₁ := [.var x, p])
    (args₂ := [.var y, q]) rfl rfl rfl (fun u s known => ?_) fun u s deps a₁ a₂ pairs known h₁ h₂ extracted => ?_
  · match u with
    | 0 => cases known; exact ⟨x, y, rfl, rfl, hx, hy⟩
    | 1 => cases known
    | u + 2 => cases known
  · match u with
    | 0 => cases known
    | 1 =>
      cases known; cases h₁; cases h₂; cases extracted
      exact h
    | u + 2 => cases known

theorem alpha_fact {a b : Preterm} (h : AlphaEqUnder table c ρ a b) : AlphaEqUnder table c ρ (P a) (P b) := by
  refine AlphaEqUnder.term (tid := 1) (td := ⟨[.regular nat ∅], wff, ∅⟩) (args₁ := [a]) (args₂ := [b]) rfl rfl rfl
    (fun u s known => ?_) fun u s deps a₁ a₂ pairs known h₁ h₂ extracted => ?_
  · match u with
    | 0 => cases known
    | u + 1 => cases known
  · match u with
    | 0 =>
      cases known; cases h₁; cases h₂; cases extracted
      exact h
    | u + 1 => cases known

/-- A renaming of an application is an application of the same term. -/
theorem alpha_application {f : Nat} {as : List Preterm} {e : Preterm} (h : AlphaEqUnder table c ρ (applyArgs (.term f) as) e) :
    ∃ (d : TermDecl) (as' : List Preterm), table.termSignature f = some d ∧ e = applyArgs (.term f) as' ∧
      as'.length = d.arguments.length ∧
      (∀ u s : Nat, d.arguments[u]? = some (Binder.bound s) →
        ∃ x y : Nat, as[u]? = some (Preterm.var x) ∧ as'[u]? = some (Preterm.var y)) ∧
      ∀ (u s : Nat) (deps : Finset Nat) (a a' : Preterm) (pairs : List (Nat × Nat)),
        d.arguments[u]? = some (Binder.regular s deps) → as[u]? = some a → as'[u]? = some a' →
          extractBoundPairs as as' (boundDeps d.arguments deps) = some pairs →
            AlphaEqUnder table c (pairs ++ ρ) a a' := by
  generalize same : applyArgs (.term f) as = e₀ at h
  cases h with
  | bvar | rvar => exact nomatch congrArg Prod.fst ((spine_applyArgs_term f as).symm.trans (congrArg spine same))
  | term known len len' bound each =>
    cases (spine_applyArgs_term f as).symm.trans ((congrArg spine same).trans (spine_applyArgs_term _ _))
    exact ⟨_, _, known, rfl, len', fun u s h => (bound u s h).imp fun _ h => h.imp fun _ h => ⟨h.1, h.2.1⟩, each⟩

theorem alpha_all_inv {x : Nat} {p e : Preterm} (h : AlphaEqUnder table c ρ (all x p) e) :
    ∃ y q, e = all y q ∧ AlphaEqUnder table c ((x, y) :: ρ) p q := by
  obtain ⟨d, as, known, rfl, len, bound, each⟩ := alpha_application (f := 0) (as := [.var x, p]) h
  cases known
  match as, len with
  | [a, q], _ =>
    obtain ⟨_, y, hx, hy⟩ := bound 0 nat rfl
    cases hx; cases hy
    exact ⟨y, q, rfl, each 1 wff {0} p q [(x, y)] rfl rfl rfl rfl⟩

theorem alpha_fact_inv {a e : Preterm} (h : AlphaEqUnder table c ρ (P a) e) : ∃ b, e = P b := by
  obtain ⟨d, as, known, rfl, len, _⟩ := alpha_application (f := 1) (as := [a]) h
  cases known
  match as, len with
  | [b], _ => exact ⟨b, rfl⟩

theorem alpha_constant_inv {e : Preterm} (h : AlphaEqUnder table c ρ Q e) : e = Q := by
  obtain ⟨d, as, known, rfl, len, _⟩ := alpha_application (f := 2) (as := []) h
  cases known
  match as, len with
  | [], _ => rfl

/-- A renaming of a regular variable is this variable, and the variables on which it depends keep their names. -/
theorem alpha_regular_inv {x s : Nat} {deps : Finset Nat} {e : Preterm} (h : AlphaEqUnder table c ρ (.var x) e)
    (known : c[x]? = some (.regular s deps)) : e = .var x ∧ ∀ d ∈ boundDeps c deps, lookupPair ρ d d := by
  generalize same : Preterm.var x = e₀ at h
  cases h with
  | bvar hi _ _ =>
    cases same
    simp [known] at hi
  | rvar hi related =>
    cases same
    cases hi.symm.trans known
    exact ⟨rfl, related⟩
  | term _ _ _ _ _ =>
    exact nomatch congrArg Prod.fst ((spine_var x).symm.trans ((congrArg spine same).trans (spine_applyArgs_term _ _)))
end

/-! ## A proof that needs renaming -/

/-- What can be proved from a statement about all `x`: this statement, the facts `P a`, and `Q`. -/
inductive Within (p : Preterm) : Preterm → Prop
  | given : Within p (all 0 p)
  | fact (a : Preterm) : Within p (P a)
  | consequence : Within p Q

theorem substitutes_all {σ : Substitution} {x : Nat} {p e : Preterm} (h : Substitutes σ (all x p) e) :
    ∃ y q, e = .app (.app (.term 0) y) q ∧ σ x = some y := by
  cases h with
  | app f _ => cases f with
    | app head var =>
      cases head
      cases var with
      | var found => exact ⟨_, _, rfl, found⟩

/-- **The axioms do not lead further**: `pair` needs statements about two different variables. -/
theorem within_instance {c : Context} {p : Preterm} {index : Nat} {decl : TheoremDecl} {as : List Preterm}
    {inst : TheoremInstance} (known : table.theoremSignature index = some decl)
    (instantiates : TheoremDecl.Instantiates table.termSignature c decl as inst)
    (each : ∀ h ∈ inst.hypotheses, Within p h) : Within p inst.conclusion := by
  obtain ⟨hs, e⟩ := inst
  obtain ⟨admissible, hypotheses, conclusion⟩ := instantiates
  rcases axiom_cases known with rfl | rfl | rfl
  · cases hypotheses with
    | cons first rest => cases rest with
      | cons second _ =>
        obtain ⟨y, _, rfl, hy⟩ := substitutes_all first
        obtain ⟨z, _, rfl, hz⟩ := substitutes_all second
        cases each _ (List.mem_cons_self ..)
        cases each _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have hy : as[0]? = some (.var 0) := hy
        have hz : as[1]? = some (.var 0) := hz
        have same := name_distinct admissible (u := 0) (v := 1) (by decide) (by decide)
          (by simp [nameAt, namesOf, hy, hz])
        exact absurd same (by decide)
  · cases conclusion
    exact .consequence
  · cases conclusion with
    | app head _ =>
      cases head
      exact .fact _

/-- **Without renaming `G` cannot be derived from `all x (P x)`**, whatever dummy variables are used. -/
theorem not_derived (ds : List Nat) : ¬ Kernel.Derives table.termSignature table.definitionSignature
    table.theoremSignature ([.bound nat] ++ ds.map .bound) [all 0 (P (.var 0))] G := by
  suffices ∀ {e : Preterm}, Kernel.Derives table.termSignature table.definitionSignature table.theoremSignature
      ([.bound nat] ++ ds.map .bound) [all 0 (P (.var 0))] e → Within (P (.var 0)) e from
    fun h => nomatch this h
  intro e h
  induction h using Kernel.Derives.rec (motive_2 := fun es _ => ∀ e ∈ es, Within (P (.var 0)) e) with
  | hypothesis member =>
    obtain rfl := List.mem_singleton.mp member
    exact .given
  | theoremApp known instantiates _ ih => exact within_instance known instantiates ih
  | conversion converts _ ih => exact converts_same converts ▸ ih
  | nil => rename_i member; cases member
  | cons _ _ first rest =>
    rename_i member
    rcases List.mem_cons.mp member with rfl | member
    exacts [first, rest _ member]

/-- **With renaming it is provable**: `all x (P x)` gives `all y (P y)` for a dummy variable `y`. -/
theorem provable_with_renaming : Provable table [.bound nat] [all 0 (P (.var 0))] G := by
  refine ⟨[nat], List.forall_mem_singleton.mpr nat_allowed, ?_⟩
  have renamed : AlphaEq table [.bound nat, .bound nat] (all 0 (P (.var 0))) (all 1 (P (.var 1))) :=
    alpha_all rfl rfl (alpha_fact (.bvar rfl rfl (.inl ⟨rfl, rfl⟩)))
  have first : Proves table [.bound nat, .bound nat] [all 0 (P (.var 0))] (all 0 (P (.var 0))) := .hypothesis (.head _)
  exact .theoremApp (index := 2) (as := [.var 0, .var 1, P (.var 0), P (.var 1)])
    (inst := ⟨[all 0 (P (.var 0)), all 1 (P (.var 1))], G⟩) rfl
    ((TheoremDecl.instantiate_eq_some_iff _ _ _ _ _).mp (by kernel_reflexivity))
    (List.forall_mem_cons.mpr ⟨first, List.forall_mem_singleton.mpr
      (.alpha renamed (symbolsWithin_all (fun _ => rfl) _) (symbolsWithin_all (fun _ => rfl) _) first)⟩)

/-! ## A formula variable that depends on a bound variable -/

/-- The variables `{x: nat} (p: wff x)`. -/
abbrev schematic : Context := [.bound nat, .regular wff {0}]

/-- **`G` is not provable from `all x p`**, also with renaming: no expression says what `p` says with another variable in
place of `x`. -/
theorem schematic_not_provable : ¬ Provable table schematic [all 0 (.var 1)] G := by
  rintro ⟨ds, _, h⟩
  suffices ∀ {e : Preterm}, Proves table (schematic ++ ds.map .bound) [all 0 (.var 1)] e → Within (.var 1) e from
    nomatch this h
  intro e h
  induction h with
  | hypothesis member =>
    obtain rfl := List.mem_singleton.mp member
    exact .given
  | theoremApp known instantiates _ ih => exact within_instance known instantiates ih
  | conversion converts _ ih => exact converts_same converts ▸ ih
  | alpha related _ _ _ ih =>
    cases ih with
    | given =>
      obtain ⟨y, q, rfl, below⟩ := alpha_all_inv related
      obtain ⟨rfl, paired⟩ := alpha_regular_inv below (s := wff) (deps := {0}) rfl
      have same : lookupPair [(0, y)] 0 0 := paired 0 ((mem_boundDeps_iff _ _ _).mpr ⟨⟨nat, rfl⟩, by simp⟩)
      obtain rfl : y = 0 := by
        rcases same with ⟨_, same⟩ | ⟨other, _⟩
        exacts [same.symm, absurd rfl other]
      exact .given
    | fact a =>
      obtain ⟨b, rfl⟩ := alpha_fact_inv related
      exact .fact b
    | consequence =>
      obtain rfl := alpha_constant_inv related
      exact .consequence

end Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.SmallTable
