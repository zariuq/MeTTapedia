module

public import Mettapedia.Logic.SaturatedModels.SaturationReadout.Template
public import Mettapedia.Logic.SaturatedModels.SaturationReadout.Unfolding

/-!
# Every program of the monadic family has a finite certificate

`Unfolding` checks a given automaton. This file proves that for a family of programs there always is one
that passes. A program is in the family (`InFamily`) if

* every conclusion is linear, of any depth, with a predicate of any arity;
* every condition is an atom without arguments or `q(x)` for a variable `x`;
* every condition passes the size test of the finite check: it is of lower rank than the conclusion, or of
  equal rank, on variables of the conclusion, and the conclusion contains a constant or function symbol.

The state of a closed term `t` is the set of pairs (clause, subterm of its conclusion) such that `t` is an
instance of the subterm whose values satisfy the conditions of the clause on the variables of the subterm
(`Fits`). There are finitely many pairs. Two facts make this an automaton for the least model:

* an atom is in the least model exactly if some clause has all its arguments in the states of the arguments
  of the conclusion, and its remaining conditions have a common solution (`mem_least_iff`);
* the state of `f(t₁, …, tₙ)` depends only on `f` and the states of the `tᵢ` (`typ_step`). This is where the
  ranks are needed: a conclusion `p(x)` with a bare variable has conditions of lower rank only.

`family_certificate`: this automaton is closed and passes the finite justification check at the depth of the
deepest conclusion, so its accepted atoms are the least model (`family_least`).

The template shows that the family is met and that its restriction on conditions is needed: without the
clause for `pair` the revised program is in the family (`Template.lower_inFamily`); with it the program
violates only this restriction, and no automaton with finitely many states describes its least model
(`Template.revised_no_automaton`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.SaturationReadout

open Mettapedia.Logic.LP
open Mettapedia.Logic.SaturatedModels.Regular

universe u v

section Family

variable {σ : LPSignature.{u, u, v, u}}

/-! ## The family -/

/-- A condition without arguments, or on one variable. -/
def Simple (b : Atom σ) : Prop := σ.relationArity b.symbol ≤ 1 ∧ ∀ i, ∃ x, b.args i = .var x

/-- The size test of the finite check for a condition `b` of `c`. -/
def Smaller [DecidableEq σ.vars] (rank : σ.relationSymbols → ℕ) (c : Clause σ) (b : Atom σ) : Prop :=
  rank b.symbol < rank c.head.symbol ∨
    (rank b.symbol = rank c.head.symbol ∧ subbag (occA b) (occA c.head) = true ∧ nsymA b < nsymA c.head)

/-- Linear conclusions and simple, smaller conditions. -/
structure InFamily [DecidableEq σ.vars] (prog : Program σ) (rank : σ.relationSymbols → ℕ) : Prop where
  linear : ∀ c ∈ prog, (occA c.head).Nodup
  simple : ∀ c ∈ prog, ∀ b ∈ c.body, Simple b
  smaller : ∀ c ∈ prog, ∀ b ∈ c.body, Smaller rank c b

instance decidableIsVar : (t : Term σ) → Decidable (∃ x, t = .var x)
  | .var x => isTrue ⟨x, rfl⟩
  | .const _ => isFalse (by rintro ⟨_, h⟩; cases h)
  | .app _ _ => isFalse (by rintro ⟨_, h⟩; cases h)

instance decidableSimple (b : Atom σ) : Decidable (Simple b) := inferInstanceAs (Decidable (_ ∧ _))

instance decidableSmaller [DecidableEq σ.vars] (rank : σ.relationSymbols → ℕ) (c : Clause σ) (b : Atom σ) :
    Decidable (Smaller rank c b) := inferInstanceAs (Decidable (_ ∨ _))

/-- For given ranks membership in the family is decidable. -/
instance decidableInFamily [DecidableEq σ.vars] (prog : Program σ) (rank : σ.relationSymbols → ℕ) :
    Decidable (InFamily prog rank) :=
  decidable_of_iff ((∀ c ∈ prog, (occA c.head).Nodup) ∧ (∀ c ∈ prog, ∀ b ∈ c.body, Simple b) ∧
      ∀ c ∈ prog, ∀ b ∈ c.body, Smaller rank c b)
    ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.linear, h.simple, h.smaller⟩⟩

theorem Simple.args {b : Atom σ} (h : Simple b) {x : σ.vars} (hx : x ∈ occA b)
    (j : Fin (σ.relationArity b.symbol)) : b.args j = .var x := by
  simp only [occA, List.mem_flatMap] at hx
  obtain ⟨i, _, hi⟩ := hx
  have hij : j = i := by
    have := h.1
    exact Fin.ext (by omega)
  subst hij
  obtain ⟨y, hy⟩ := h.2 j
  rw [hy] at hi ⊢
  simp only [occ, List.mem_singleton] at hi
  rw [hi]

/-- An instance of a condition on `x` depends on the value of `x` only. -/
theorem Simple.ground {b : Atom σ} (h : Simple b) {x : σ.vars} (hx : x ∈ occA b) (g : Grounding σ) :
    g.groundAtom b = ⟨b.symbol, fun _ => g x⟩ := by
  simp only [Grounding.groundAtom]
  congr 1
  funext j
  rw [h.args hx j]
  rfl

theorem groundAtom_congr {g g' : Grounding σ} (b : Atom σ) (h : ∀ x ∈ occA b, g x = g' x) :
    g.groundAtom b = g'.groundAtom b := by
  simp only [Grounding.groundAtom]
  congr 1
  funext i
  exact groundTerm_congr _ fun x hx => h x (mem_occA i hx)

/-! ## Instances of parts of a conclusion -/

/-- `t` is an instance of `s` whose values satisfy the conditions of `c` on the variables of `s`. -/
def Fits (M : Interpretation σ) (c : Clause σ) (s : Term σ) (t : GroundTerm σ) : Prop :=
  ∃ g : Grounding σ, g.groundTerm s = t ∧ ∀ b ∈ c.body, ∀ x ∈ occA b, x ∈ occ s → g.groundAtom b ∈ M

/-- The conditions of `c` without variables of the conclusion have a common solution. -/
def Rest (M : Interpretation σ) (c : Clause σ) : Prop :=
  ∃ g : Grounding σ, ∀ b ∈ c.body, (∀ x ∈ occA b, x ∉ occA c.head) → g.groundAtom b ∈ M

theorem fits_var {M : Interpretation σ} {c : Clause σ} (hs : ∀ b ∈ c.body, Simple b) {x : σ.vars}
    {t : GroundTerm σ} :
    Fits M c (.var x) t ↔ ∀ b ∈ c.body, x ∈ occA b → (⟨b.symbol, fun _ => t⟩ : GroundAtom σ) ∈ M := by
  constructor
  · rintro ⟨g, hg, hb⟩ b hbm hx
    have h := hb b hbm x hx (by simp [occ])
    rw [(hs b hbm).ground hx g] at h
    subst hg
    exact h
  · intro h
    let g : Grounding σ := fun _ => t
    refine ⟨g, rfl, fun b hbm y hy hyx => ?_⟩
    simp only [occ, List.mem_singleton] at hyx
    subst hyx
    rw [(hs b hbm).ground hy g]
    exact h b hbm hy

/-- For a linear term the instances of its parts can be chosen independently. -/
theorem fits_app {M : Interpretation σ} {c : Clause σ} (hs : ∀ b ∈ c.body, Simple b)
    {f : σ.functionSymbols} {ss : Fin (σ.functionArity f) → Term σ} (hl : (occ (.app f ss)).Nodup)
    (ts : Fin (σ.functionArity f) → GroundTerm σ) :
    Fits M c (.app f ss) (.app f ts) ↔ ∀ i, Fits M c (ss i) (ts i) := by
  constructor
  · rintro ⟨g, hg, hb⟩ i
    simp only [Grounding.groundTerm, GroundTerm.app.injEq, heq_eq_eq, true_and] at hg
    exact ⟨g, congrFun hg i, fun b hbm x hx hxi => hb b hbm x hx (mem_occ_app i hxi)⟩
  · intro h
    choose gs hgs hbs using h
    obtain ⟨g, hg⟩ := glue ss hl gs (.app f ts)
    refine ⟨g, ?_, fun b hbm x hx hxs => ?_⟩
    · simp only [Grounding.groundTerm]
      congr 1
      funext i
      rw [groundTerm_congr (ss i) (hg i)]
      exact hgs i
    · simp only [occ, List.mem_flatMap] at hxs
      obtain ⟨i, _, hxi⟩ := hxs
      rw [(hs b hbm).ground hx g, hg i x hxi, ← (hs b hbm).ground hx (gs i)]
      exact hbs i b hbm x hx hxi

/-! ## Finitely many parts -/

/-- The subterms of a term, itself included. -/
def subterms : Term σ → List (Term σ)
  | .var x => [.var x]
  | .const c => [.const c]
  | .app f ts => .app f ts :: (List.finRange _).flatMap fun i => subterms (ts i)

theorem self_mem_subterms (t : Term σ) : t ∈ subterms t := by cases t <;> simp [subterms]

theorem arg_mem_subterms {f : σ.functionSymbols} {ss : Fin (σ.functionArity f) → Term σ}
    (i : Fin (σ.functionArity f)) (t : Term σ) (h : .app f ss ∈ subterms t) : ss i ∈ subterms t := by
  induction t with
  | var _ => simp [subterms] at h
  | const _ => simp [subterms] at h
  | app g ts ih =>
    simp only [subterms, List.mem_cons, List.mem_flatMap] at h ⊢
    rcases h with h | ⟨j, hj, h⟩
    · cases h
      exact Or.inr ⟨i, List.mem_finRange i, self_mem_subterms _⟩
    · exact Or.inr ⟨j, hj, ih j h⟩

theorem nodup_subterms (t : Term σ) (h : (occ t).Nodup) (s : Term σ) (hs : s ∈ subterms t) :
    (occ s).Nodup := by
  induction t with
  | var _ => simp only [subterms, List.mem_singleton] at hs; rwa [hs]
  | const _ => simp only [subterms, List.mem_singleton] at hs; rwa [hs]
  | app f ts ih =>
    simp only [subterms, List.mem_cons, List.mem_flatMap] at hs
    rcases hs with hs | ⟨i, _, hs⟩
    · rwa [hs]
    · exact ih i (nodup_part h i) hs

/-- The pairs of a clause and a subterm of its conclusion. -/
def patterns (prog : Program σ) : List (Clause σ × Term σ) :=
  prog.flatMap fun c => (List.finRange _).flatMap fun i => (subterms (c.head.args i)).map fun s => (c, s)

theorem mem_patterns {prog : Program σ} {c : Clause σ} {s : Term σ} (hc : c ∈ prog)
    (i : Fin (σ.relationArity c.head.symbol)) (hs : s ∈ subterms (c.head.args i)) :
    (c, s) ∈ patterns prog := by
  simp only [patterns, List.mem_flatMap, List.mem_map]
  exact ⟨c, hc, i, List.mem_finRange i, s, hs, rfl⟩

theorem of_mem_patterns {prog : Program σ} {c : Clause σ} {s : Term σ} (h : (c, s) ∈ patterns prog) :
    c ∈ prog ∧ ∃ i, s ∈ subterms (c.head.args i) := by
  simp only [patterns, List.mem_flatMap, List.mem_map] at h
  obtain ⟨c', hc, i, _, s', hs, he⟩ := h
  cases he
  exact ⟨hc, i, hs⟩

/-- The states: sets of pairs. -/
abbrev Types (prog : Program σ) := Set {p : Clause σ × Term σ // p ∈ patterns prog}

instance finite_types (prog : Program σ) : _root_.Finite (Types prog) := by
  classical
  have : _root_.Finite {p : Clause σ × Term σ // p ∈ patterns prog} := (patterns prog).finite_toSet.to_subtype
  exact Set.instFinite

/-- The state of a closed term: the pairs it fits in the least model. -/
def typ (prog : Program σ) (t : GroundTerm σ) : Types prog :=
  {p | Fits (leastHerbrandModel (kbOf prog)) p.1.1 p.1.2 t}

theorem fits_of_typ {prog : Program σ} {t t' : GroundTerm σ} (h : typ prog t = typ prog t') {c : Clause σ}
    {s : Term σ} (hp : (c, s) ∈ patterns prog) (hs : Fits (leastHerbrandModel (kbOf prog)) c s t) :
    Fits (leastHerbrandModel (kbOf prog)) c s t' :=
  (Set.ext_iff.mp h ⟨(c, s), hp⟩).mp hs

/-! ## The least model in terms of states -/

variable {prog : Program σ} {rank : σ.relationSymbols → ℕ}

/-- An atom of the least model is the conclusion of a clause instance with conditions in the least model. -/
theorem least_clause_inv {a : GroundAtom σ} (ha : a ∈ leastHerbrandModel (kbOf prog)) :
    ∃ c ∈ prog, ∃ g : Grounding σ, g.groundAtom c.head = a ∧
      ∀ b ∈ c.body, g.groundAtom b ∈ leastHerbrandModel (kbOf prog) := by
  rw [← leastHerbrandModel_fixpoint] at ha
  rcases ha with h | ⟨c, g, hc, hh, hb⟩
  · exact absurd h (Set.notMem_empty _)
  · exact ⟨c, hc, g, hh, hb⟩

variable [DecidableEq σ.vars]

/-- An atom is in the least model exactly if a clause fits it argument by argument and the remaining
conditions of the clause have a common solution. -/
theorem mem_least_iff (h : InFamily prog rank) (t0 : GroundTerm σ) (a : GroundAtom σ) :
    a ∈ leastHerbrandModel (kbOf prog) ↔
      ∃ c ∈ prog, ∃ ts : Fin (σ.relationArity c.head.symbol) → GroundTerm σ,
        a = ⟨c.head.symbol, ts⟩ ∧ Rest (leastHerbrandModel (kbOf prog)) c ∧
          ∀ i, Fits (leastHerbrandModel (kbOf prog)) c (c.head.args i) (ts i) := by
  constructor
  · intro ha
    obtain ⟨c, hc, g, hh, hb⟩ := least_clause_inv ha
    exact ⟨c, hc, fun i => g.groundTerm (c.head.args i), hh.symm, ⟨g, fun b hbm _ => hb b hbm⟩,
      fun i => ⟨g, rfl, fun b hbm _ _ _ => hb b hbm⟩⟩
  · rintro ⟨c, hc, ts, rfl, ⟨g0, h0⟩, hsat⟩
    choose gs hgs hbs using hsat
    obtain ⟨gh, hgh⟩ := glue c.head.args (h.linear c hc) gs t0
    let g : Grounding σ := fun x => if x ∈ occA c.head then gh x else g0 x
    have hg : ∀ i, ∀ x ∈ occ (c.head.args i), g x = gs i x := by
      intro i x hx
      simp only [g, mem_occA i hx, ↓reduceIte]
      exact hgh i x hx
    have hhead : g.groundAtom c.head = ⟨c.head.symbol, ts⟩ := by
      simp only [Grounding.groundAtom]
      congr 1
      funext i
      rw [groundTerm_congr (c.head.args i) (hg i)]
      exact hgs i
    rw [← hhead]
    refine leastHerbrandModel_clause (kbOf prog) c hc g fun b hbm => ?_
    by_cases hx : ∃ x ∈ occA b, x ∈ occA c.head
    · obtain ⟨x, hxb, hxh⟩ := hx
      simp only [occA, List.mem_flatMap] at hxh
      obtain ⟨i, _, hxi⟩ := hxh
      have hs := h.simple c hc b hbm
      rw [hs.ground hxb g, hg i x hxi, ← hs.ground hxb (gs i)]
      exact hbs i b hbm x hxb hxi
    · have hx' : ∀ x ∈ occA b, x ∉ occA c.head := fun x hxb hxh => hx ⟨x, hxb, hxh⟩
      rw [groundAtom_congr (g' := g0) b fun x hxb => by simp only [g, hx' x hxb, ↓reduceIte]]
      exact h0 b hbm hx'

/-- Atoms with arguments of the same states are both in the least model or both outside. -/
theorem least_of_typ (h : InFamily prog rank) (t0 : GroundTerm σ) {r : σ.relationSymbols}
    {ts ts' : Fin (σ.relationArity r) → GroundTerm σ}
    (hty : ∀ i, typ prog (ts i) = typ prog (ts' i))
    (hm : (⟨r, ts⟩ : GroundAtom σ) ∈ leastHerbrandModel (kbOf prog)) :
    (⟨r, ts'⟩ : GroundAtom σ) ∈ leastHerbrandModel (kbOf prog) := by
  rw [mem_least_iff h t0] at hm ⊢
  obtain ⟨c, hc, us, heq, hrest, hsat⟩ := hm
  cases heq
  exact ⟨c, hc, ts', rfl, hrest, fun i => fits_of_typ (hty i) (mem_patterns hc i (self_mem_subterms _)) (hsat i)⟩

/-! ## The state of an application depends on the states of its arguments -/

/-- One step for a part of a conclusion: for a part `f(s₁, …, sₙ)` the states of the arguments suffice; for a
bare variable the conditions on it have to be transferred. -/
theorem fits_step (h : InFamily prog rank) {f : σ.functionSymbols}
    {ts ts' : Fin (σ.functionArity f) → GroundTerm σ} (hty : ∀ i, typ prog (ts i) = typ prog (ts' i))
    {c : Clause σ} (hc : c ∈ prog) {i : Fin (σ.relationArity c.head.symbol)} {s : Term σ}
    (hsub : s ∈ subterms (c.head.args i))
    (hvar : ∀ x, s = .var x → ∀ b ∈ c.body, x ∈ occA b →
      (⟨b.symbol, fun _ => .app f ts⟩ : GroundAtom σ) ∈ leastHerbrandModel (kbOf prog) →
      (⟨b.symbol, fun _ => .app f ts'⟩ : GroundAtom σ) ∈ leastHerbrandModel (kbOf prog))
    (hsat : Fits (leastHerbrandModel (kbOf prog)) c s (.app f ts)) :
    Fits (leastHerbrandModel (kbOf prog)) c s (.app f ts') := by
  cases s with
  | var x =>
    rw [fits_var (h.simple c hc)] at hsat ⊢
    exact fun b hb hx => hvar x rfl b hb hx (hsat b hb hx)
  | const k =>
    obtain ⟨g, hg, _⟩ := hsat
    cases hg
  | app f' ss =>
    have hf : f' = f := by
      obtain ⟨g, hg, _⟩ := hsat
      exact (GroundTerm.app.inj hg).1
    subst hf
    have hl : (occ (.app f' ss)).Nodup := nodup_subterms _ (nodup_part (h.linear c hc) i) _ hsub
    rw [fits_app (h.simple c hc) hl] at hsat ⊢
    exact fun j => fits_of_typ (hty j) (mem_patterns hc i (arg_mem_subterms j _ hsub)) (hsat j)

/-- A predicate with at most one argument cannot tell the two applications apart: induction on its rank. -/
theorem least_step (h : InFamily prog rank) (t0 : GroundTerm σ) {f : σ.functionSymbols}
    {ts ts' : Fin (σ.functionArity f) → GroundTerm σ}
    (hty : ∀ i, typ prog (ts i) = typ prog (ts' i)) :
    ∀ (n : ℕ) (q : σ.relationSymbols), σ.relationArity q ≤ 1 → rank q = n →
      (⟨q, fun _ => .app f ts⟩ : GroundAtom σ) ∈ leastHerbrandModel (kbOf prog) →
      (⟨q, fun _ => .app f ts'⟩ : GroundAtom σ) ∈ leastHerbrandModel (kbOf prog) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro q hq hr hm
    rw [mem_least_iff h t0] at hm ⊢
    obtain ⟨c, hc, us, heq, hrest, hsat⟩ := hm
    cases heq
    refine ⟨c, hc, _, rfl, hrest, fun i => ?_⟩
    refine fits_step h hty hc (self_mem_subterms _) (fun x hx b hb hxb => ?_) (hsat i)
    refine ih _ ?_ b.symbol (h.simple c hc b hb).1 rfl
    rcases h.smaller c hc b hb with hlt | ⟨_, _, hn⟩
    · omega
    · -- a bare variable as the only argument: the conclusion has no other symbol
      have hz : nsymA c.head = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hji : j = i := Fin.ext (by omega)
        rw [hji, hx]
        rfl
      omega

/-- The state of an application depends only on the function symbol and the states of the arguments. -/
theorem typ_step (h : InFamily prog rank) (t0 : GroundTerm σ) {f : σ.functionSymbols}
    {ts ts' : Fin (σ.functionArity f) → GroundTerm σ}
    (hty : ∀ i, typ prog (ts i) = typ prog (ts' i)) :
    typ prog (.app f ts) = typ prog (.app f ts') := by
  have one : ∀ {us us' : Fin (σ.functionArity f) → GroundTerm σ},
      (∀ i, typ prog (us i) = typ prog (us' i)) →
      typ prog (.app f us) ⊆ typ prog (.app f us') := by
    rintro us us' hu ⟨⟨c, s⟩, hp⟩ hs
    obtain ⟨hc, i, hsub⟩ := of_mem_patterns hp
    exact fits_step h hu hc hsub (fun x _ b hb _ => least_step h t0 hu _ b.symbol (h.simple c hc b hb).1 rfl) hs
  exact Set.Subset.antisymm (one hty) (one fun i => (hty i).symm)

/-! ## The automaton -/

open Classical in
/-- The automaton of the states. Transitions and accepted tuples are read off any terms with these states. -/
noncomputable def typeAutomaton (prog : Program σ) : DTA σ (Types prog) where
  constState c := typ prog (.const c)
  funState f qs :=
    if h : ∀ i, ∃ t, typ prog t = qs i then
      typ prog (.app f fun i => (h i).choose)
    else ∅
  relState r qs := decide (∃ ts : Fin (σ.relationArity r) → GroundTerm σ,
    (∀ i, typ prog (ts i) = qs i) ∧
      (⟨r, ts⟩ : GroundAtom σ) ∈ leastHerbrandModel (kbOf prog))

/-- The automaton computes the states. -/
theorem evalGround_typeAutomaton (h : InFamily prog rank) (t : GroundTerm σ) :
    (typeAutomaton prog).evalGround t = typ prog t := by
  induction t with
  | const c => rfl
  | app f ts ih =>
    have hex : ∀ i, ∃ t, typ prog t = typ prog (ts i) :=
      fun i => ⟨ts i, rfl⟩
    simp only [DTA.evalGround, ih]
    simp only [typeAutomaton, hex, implies_true, ↓reduceDIte]
    exact typ_step h (.app f ts) fun i => (hex i).choose_spec

omit [DecidableEq σ.vars] in
theorem accepts_typeAutomaton (r : σ.relationSymbols) (qs : Fin (σ.relationArity r) → Types prog) :
    (typeAutomaton prog).relState r qs = true ↔ ∃ ts : Fin (σ.relationArity r) → GroundTerm σ,
      (∀ i, typ prog (ts i) = qs i) ∧
        (⟨r, ts⟩ : GroundAtom σ) ∈ leastHerbrandModel (kbOf prog) := by
  simp only [typeAutomaton, decide_eq_true_eq]

/-- The accepted atoms are the least model. -/
theorem family_least (h : InFamily prog rank) :
    leastHerbrandModel (kbOf prog) = (typeAutomaton prog).interp := by
  ext ⟨r, args⟩
  change _ ↔ (typeAutomaton prog).relState r (fun i => (typeAutomaton prog).evalGround (args i)) = true
  rw [accepts_typeAutomaton]
  simp only [evalGround_typeAutomaton h]
  constructor
  · exact fun ha => ⟨args, fun _ => rfl, ha⟩
  · rintro ⟨ts, hty, hm⟩
    by_cases hn : Nonempty (GroundTerm σ)
    · exact least_of_typ h hn.some hty hm
    · have : ts = args := funext fun i => (hn ⟨ts i⟩).elim
      subst this
      exact hm

open Classical in
/-- Every state of a closed term is represented by such a term. -/
noncomputable def typeReps (h : InFamily prog rank) : Reps (typeAutomaton prog) where
  rep q := if hq : ∃ t, typ prog t = q then some hq.choose else none
  rep_state q t ht := by
    split at ht
    · rename_i hq
      cases ht
      rw [evalGround_typeAutomaton h]
      exact hq.choose_spec
    · cases ht
  const_closed c := by
    have hq : ∃ t, typ prog t = (typeAutomaton prog).constState c := ⟨.const c, rfl⟩
    simp only [hq, ↓reduceDIte, Option.isSome_some]
  fun_closed f qs hqs := by
    have hex : ∀ i, ∃ t, typ prog t = qs i := by
      intro i
      by_contra hno
      have := hqs i
      simp only [hno, ↓reduceDIte, Option.isSome_none, Bool.false_eq_true] at this
    have hq : ∃ t, typ prog t = (typeAutomaton prog).funState f qs := by
      refine ⟨.app f fun i => (hex i).choose, ?_⟩
      simp only [typeAutomaton, hex, implies_true, ↓reduceDIte]
    simp only [hq, ↓reduceDIte, Option.isSome_some]

/-! ## Both finite checks succeed -/

theorem typeAutomaton_closed (h : InFamily prog rank) : ClosedUnder (typeAutomaton prog) (typeReps h) prog := by
  intro c hc qρ hq hbody
  obtain ⟨g, e⟩ : ∃ g : Grounding σ, (fun x => (typeAutomaton prog).evalGround (g x)) = qρ := by
    choose g hg using fun x => (typeReps h).witness (hq x)
    exact ⟨g, funext hg⟩
  rw [← e, ← groundAtom_mem_interp, ← family_least h]
  refine leastHerbrandModel_clause (kbOf prog) c hc g fun b hb => ?_
  have hab := hbody b hb
  rwa [← e, ← groundAtom_mem_interp, ← family_least h] at hab

/-- The depth of the deepest conclusion. -/
def headDepth (prog : Program σ) : ℕ :=
  (prog.map fun c => Finset.univ.sup fun i => tdepth (c.head.args i)).foldr max 0

omit [DecidableEq σ.vars] in
theorem le_headDepth (prog : Program σ) : ∀ c ∈ prog, ∀ i, tdepth (c.head.args i) ≤ headDepth prog := by
  induction prog with
  | nil => intro c hc; cases hc
  | cons c' prog ih =>
    intro c hc i
    simp only [headDepth, List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp hc with rfl | hc
    · exact le_max_of_le_left (Finset.le_sup (f := fun i => tdepth (c.head.args i)) (Finset.mem_univ i))
    · exact le_max_of_le_right (ih c hc i)

theorem typeAutomaton_synJustified (h : InFamily prog rank) [DecidableEq (Types prog)] :
    SynJustified (typeAutomaton prog) (typeReps h) prog rank (headDepth prog) := by
  intro a ha
  rw [← family_least h] at ha
  obtain ⟨c, hc, g, hh, hb⟩ := least_clause_inv ha
  refine ⟨c, hc, g, hh, h.linear c hc, le_headDepth prog c hc, List.all_eq_true.mpr fun b hbm => ?_⟩
  simp only [condOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨(groundAtom_mem_interp g b).mp ?_, fun x _ => (typeReps h).reached (g x)⟩, ?_⟩
  · rw [← family_least h]
    exact hb b hbm
  · rcases h.smaller c hc b hbm with hlt | ⟨he, hsub, hn⟩
    · exact Or.inl hlt
    · exact Or.inr ⟨⟨he, hsub⟩, hn⟩

omit [DecidableEq σ.vars] in
/-- For a finite signature with a closed term the finite data that the check runs over exist. -/
theorem nonempty_finite {Q : Type*} [_root_.Finite Q] [_root_.Finite σ.constants]
    [_root_.Finite σ.functionSymbols] [_root_.Finite σ.relationSymbols] (t : GroundTerm σ) :
    Nonempty (Finite σ Q) := by
  classical
  have := Fintype.ofFinite Q
  have := Fintype.ofFinite σ.constants
  have := Fintype.ofFinite σ.functionSymbols
  have := Fintype.ofFinite σ.relationSymbols
  exact ⟨⟨Finset.univ.toList, by simp, Finset.univ.toList, by simp, Finset.univ.toList, by simp,
    Finset.univ.toList, by simp, t⟩⟩

/-- **Relative completeness.** Over a finite signature with a closed term every program of the family has a
finite certificate: an automaton with representatives and finite tables that passes both checks, the
justification check at the depth of the deepest conclusion. -/
theorem family_certificate [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    [DecidableEq σ.relationSymbols] [_root_.Finite σ.constants] [_root_.Finite σ.functionSymbols]
    [_root_.Finite σ.relationSymbols] (h : InFamily prog rank) (t : GroundTerm σ) :
    ∃ (Q : Type (max u v)) (_ : DecidableEq Q) (A : DTA σ Q) (R : Reps A) (F : Finite σ Q),
      ClosedUnder A R prog ∧ JustCheck A R F prog rank (headDepth prog) := by
  classical
  obtain ⟨F⟩ := nonempty_finite (Q := Types prog) t
  exact ⟨Types prog, inferInstance, typeAutomaton prog, typeReps h, F, typeAutomaton_closed h,
    check_of_synJustified (typeAutomaton_synJustified h)⟩

end Family

/-! ## The family is met, and its restriction on conditions is needed -/

namespace Template

/-- The revised template without its last clause, `pair(s(x),s(y)) :- pair(x,y)`, is in the family. -/
theorem lower_inFamily : InFamily (revised.take 6) rank := by decide

/-- With that clause it is not, whatever the ranks: the condition `pair(x,y)` has two variables. -/
theorem revised_not_inFamily (rk : Rel → ℕ) : ¬ InFamily revised rk := by
  intro h
  have h2 := (h.simple ⟨pairA (st xt) (st yt), [pairA xt yt]⟩ (by simp [revised, prog]) _
    (List.mem_singleton_self _)).1
  exact absurd h2 (by decide)

/-- The other two requirements hold for the revised template. -/
theorem revised_linear_smaller : (∀ c ∈ revised, (occA c.head).Nodup) ∧
    ∀ c ∈ revised, ∀ b ∈ c.body, Smaller rank c b := by
  unfold Smaller
  decide

/-- No automaton with finitely many states describes its least model. -/
theorem revised_no_automaton {Q : Type} [_root_.Finite Q] (A : DTA sig Q) :
    leastHerbrandModel (kbOf revised) ≠ A.interp := by
  intro h
  refine no_finite_rectangles A.evalGround (fun p q => A.relState .pair ![p, q] = true) fun a b => ?_
  rw [h]
  change A.relState .pair (fun i => A.evalGround ((![a, b] : Fin 2 → G) i)) = true ↔ _
  have e : (fun i => A.evalGround ((![a, b] : Fin 2 → G) i)) = ![A.evalGround a, A.evalGround b] := by
    funext i
    fin_cases i <;> rfl
  rw [e]

end Template

end Mettapedia.Logic.SaturatedModels.SaturationReadout
