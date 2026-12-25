module

public import Mettapedia.Logic.SaturatedModels.SaturationReadout.RegularLayer
public import Mettapedia.Logic.SaturatedModels.SaturationReadout.Readings
public import Mathlib.Data.Fintype.Pi

/-!
# The parity template

Over the constant `z` and the unary symbol `s`:

    even(z).                      even(s(s(x))) :- even(x).
    odd(s(x)) :- even(x).         fire :- even(y), odd(y).
    pair(z,z) :- fire.            pair(s(x),s(y)) :- pair(x,y).

and the revision that adds `odd(z).`

In the least model of the program `even` and `odd` are infinite, so listing facts does not end; `fire` is
absent although both `even` and `odd` are nonempty: a summary of each predicate on its own would invent
it. A two-state automaton is the least model (`exact_parity`). After the revision `fire` holds and
`pair` is exactly the diagonal (`revised_pair_iff`), which no classification of each argument by finitely
many classes describes (`no_finite_rectangles`); the diagonal is read by descent instead. Every
interpretation making all atoms true is a model, so absence from the least model is not entailment of
the negation (`fire_independent`).

The program is written once, as data (`prog`), and the automaton conditions about it are decided by the
kernel; only the justification of accepted atoms is proved by hand.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.SaturationReadout.Template

open Mettapedia.Logic.LP
open Mettapedia.Logic.SaturatedModels.Regular
open Mettapedia.Logic.SaturatedModels.SaturationReadout

/-- Predicates. -/
inductive Rel where
  | even
  | odd
  | fire
  | pair
  deriving DecidableEq

instance : Fintype Rel := ⟨⟨{.even, .odd, .fire, .pair}, by decide⟩, fun r => by cases r <;> decide⟩

/-- Arities. -/
abbrev Rel.arity : Rel → ℕ
  | .even => 1
  | .odd => 1
  | .fire => 0
  | .pair => 2

/-- Variables. -/
inductive Var where
  | x
  | y
  deriving DecidableEq

instance : Fintype Var := ⟨⟨{.x, .y}, by decide⟩, fun v => by cases v <;> decide⟩

/-- The signature: one constant `z`, one unary symbol `s`. -/
abbrev sig : LPSignature.{0, 0, 0, 0} where
  constants := Unit
  vars := Var
  relationSymbols := Rel
  relationArity := Rel.arity
  functionSymbols := Unit
  functionArity := fun _ => 1

/-! ## Syntax -/

abbrev T := Term sig
abbrev G := GroundTerm sig

def zt : T := .const ()
def st (t : T) : T := .app () ![t]
def xt : T := .var .x
def yt : T := .var .y

def evenA (t : T) : Atom sig := ⟨.even, ![t]⟩
def oddA (t : T) : Atom sig := ⟨.odd, ![t]⟩
def fireA : Atom sig := ⟨.fire, ![]⟩
def pairA (a b : T) : Atom sig := ⟨.pair, ![a, b]⟩

/-- The program. -/
def prog : Program sig :=
  [ ⟨evenA zt, []⟩,
    ⟨evenA (st (st xt)), [evenA xt]⟩,
    ⟨oddA (st xt), [evenA xt]⟩,
    ⟨fireA, [evenA yt, oddA yt]⟩,
    ⟨pairA zt zt, [fireA]⟩,
    ⟨pairA (st xt) (st yt), [pairA xt yt]⟩ ]

/-- The revision: `odd(z)` added. -/
def revised : Program sig := ⟨oddA zt, []⟩ :: prog

/-! ## Closed terms and atoms -/

def gz : G := .const ()
def gs (t : G) : G := .app () ![t]

def evenG (t : G) : GroundAtom sig := ⟨.even, ![t]⟩
def oddG (t : G) : GroundAtom sig := ⟨.odd, ![t]⟩
def fireG : GroundAtom sig := ⟨.fire, ![]⟩
def pairG (a b : G) : GroundAtom sig := ⟨.pair, ![a, b]⟩

/-- `s^n(z)`. -/
def num : ℕ → G
  | 0 => gz
  | n + 1 => gs (num n)

theorem gs_inj {a b : G} (h : gs a = gs b) : a = b := by
  have := congrFun (eq_of_heq (GroundTerm.app.inj h).2) 0
  simpa using this

theorem num_injective : Function.Injective num := by
  intro m n h
  induction m generalizing n with
  | zero => cases n with
    | zero => rfl
    | succ n => cases h
  | succ m ih => cases n with
    | zero => cases h
    | succ n => exact congrArg Nat.succ (ih (gs_inj h))

/-- Every closed term is `z` or `s` of a closed term. -/
theorem G.cases (t : G) : t = gz ∨ ∃ u, t = gs u := by
  rcases t with ⟨⟩ | ⟨⟨⟩, ts⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨ts 0, ?_⟩
    simp only [gs]
    congr 1
    funext i
    fin_cases i
    rfl

theorem gsize_gs (t : G) : gsize (gs t) = 1 + gsize t := by
  simp [gs, gsize]

theorem eta1 {α : Type} (f : Fin 1 → α) : f = ![f 0] := by
  funext i; fin_cases i; rfl

theorem groundTerm_zt (g : Grounding sig) : g.groundTerm zt = gz := rfl

theorem groundTerm_st (g : Grounding sig) (t : T) : g.groundTerm (st t) = gs (g.groundTerm t) := by
  simp only [st, gs, Grounding.groundTerm]
  congr 1
  funext i; fin_cases i; rfl

theorem groundAtom_evenA (g : Grounding sig) (t : T) : g.groundAtom (evenA t) = evenG (g.groundTerm t) := by
  simp only [Grounding.groundAtom, evenA, evenG]
  congr 1
  funext i; fin_cases i; rfl

theorem groundAtom_oddA (g : Grounding sig) (t : T) : g.groundAtom (oddA t) = oddG (g.groundTerm t) := by
  simp only [Grounding.groundAtom, oddA, oddG]
  congr 1
  funext i; fin_cases i; rfl

theorem groundAtom_fireA (g : Grounding sig) : g.groundAtom fireA = fireG := by
  simp only [Grounding.groundAtom, fireA, fireG]
  congr 1
  funext i; exact i.elim0

theorem groundAtom_pairA (g : Grounding sig) (a b : T) :
    g.groundAtom (pairA a b) = pairG (g.groundTerm a) (g.groundTerm b) := by
  simp only [Grounding.groundAtom, pairA, pairG]
  congr 1
  funext i; fin_cases i <;> rfl

theorem aweight_evenG (t : G) : aweight (evenG t) = gsize t := by
  change ∑ i : Fin 1, gsize (![t] i) = gsize t
  rw [Fin.sum_univ_one]; rfl

theorem aweight_pairG (a b : G) : aweight (pairG a b) = gsize a + gsize b := by
  change ∑ i : Fin 2, gsize (![a, b] i) = gsize a + gsize b
  rw [Fin.sum_univ_two]; rfl

/-! ## The automaton for the program -/

/-- `true` for even, `false` for odd. -/
def parity : DTA sig Bool where
  constState _ := true
  funState _ qs := !(qs 0)
  relState
    | .even, qs => qs 0
    | .odd, qs => !(qs 0)
    | .fire, _ => false
    | .pair, _ => false

def parityReps : Reps parity where
  rep q := some (if q then gz else gs gz)
  rep_state q t h := by
    cases q <;> simp only [Option.some.injEq] at h <;> subst h <;> rfl
  const_closed _ := rfl
  fun_closed _ _ _ := rfl

theorem parity_closed : ClosedUnder parity parityReps prog := by
  unfold ClosedUnder
  decide

/-- The rank of a predicate: `even` below `odd` below `fire` below `pair`. -/
def rank : Rel → ℕ
  | .even => 0
  | .odd => 1
  | .fire => 2
  | .pair => 3

theorem parity_gs (t : G) : parity.evalGround (gs t) = !parity.evalGround t := rfl

theorem parity_gz : parity.evalGround gz = true := rfl

/-- A grounding sending `x` and `y` to given terms. -/
def gr (a b : G) : Grounding sig
  | .x => a
  | .y => b

theorem mem_interp_even (t : G) : evenG t ∈ parity.interp ↔ parity.evalGround t = true := Iff.rfl

theorem mem_interp_odd (t : G) : oddG t ∈ parity.interp ↔ parity.evalGround t = false := by
  change (!parity.evalGround t) = true ↔ _
  simp

theorem evenG_args {args : Fin (sig.relationArity Rel.even) → G} :
    (⟨Rel.even, args⟩ : GroundAtom sig) = evenG (args 0) := by
  simp only [evenG]; congr 1; exact eta1 args

theorem oddG_args {args : Fin (sig.relationArity Rel.odd) → G} :
    (⟨Rel.odd, args⟩ : GroundAtom sig) = oddG (args 0) := by
  simp only [oddG]; congr 1; exact eta1 args

theorem parity_justified : Justified parity prog rank := by
  rintro ⟨r, args⟩ ha
  cases r with
  | even =>
    rw [evenG_args] at ha ⊢
    rw [mem_interp_even] at ha
    rcases G.cases (args 0) with h0 | ⟨u, hu⟩
    · refine ⟨⟨evenA zt, []⟩, by simp [prog], gr gz gz, ?_, by simp⟩
      rw [h0, groundAtom_evenA, groundTerm_zt]
    · rw [hu, parity_gs] at ha
      rcases G.cases u with h1 | ⟨v, hv⟩
      · rw [h1, parity_gz] at ha; cases ha
      · rw [hv, parity_gs] at ha
        simp only [Bool.not_not] at ha
        refine ⟨⟨evenA (st (st xt)), [evenA xt]⟩, by simp [prog], gr v v, ?_, ?_⟩
        · rw [hu, hv, groundAtom_evenA, groundTerm_st, groundTerm_st]; rfl
        · intro b hb
          simp only [List.mem_singleton] at hb
          subst hb
          rw [groundAtom_evenA]
          refine ⟨ha, measure_lt_of_weight rfl ?_⟩
          rw [hu, hv, aweight_evenG, aweight_evenG, gsize_gs, gsize_gs]
          change gsize v < 1 + (1 + gsize v)
          omega
  | odd =>
    rw [oddG_args] at ha ⊢
    rw [mem_interp_odd] at ha
    rcases G.cases (args 0) with h0 | ⟨u, hu⟩
    · rw [h0, parity_gz] at ha; cases ha
    · rw [hu, parity_gs] at ha
      simp only [Bool.not_eq_eq_eq_not, Bool.not_false] at ha
      refine ⟨⟨oddA (st xt), [evenA xt]⟩, by simp [prog], gr u u, ?_, ?_⟩
      · rw [hu, groundAtom_oddA, groundTerm_st]; rfl
      · intro b hb
        simp only [List.mem_singleton] at hb
        subst hb
        rw [groundAtom_evenA]
        exact ⟨ha, measure_lt_of_rank (by change rank .even < rank .odd; decide)⟩
  | fire => cases ha
  | pair => cases ha

/-- The automaton is the least model of the program. -/
theorem exact_parity : leastHerbrandModel (kbOf prog) = parity.interp :=
  exact parity_closed parity_justified

theorem even_iff (t : G) : evenG t ∈ leastHerbrandModel (kbOf prog) ↔ parity.evalGround t = true := by
  rw [exact_parity]; rfl

theorem odd_iff (t : G) : oddG t ∈ leastHerbrandModel (kbOf prog) ↔ parity.evalGround t = false := by
  rw [exact_parity]; exact mem_interp_odd t

/-- `fire` is not in the least model. -/
theorem fire_absent : fireG ∉ leastHerbrandModel (kbOf prog) := by
  rw [exact_parity]; exact Bool.false_ne_true

/-- No `pair` atom is in the least model of the program. -/
theorem pair_absent (a b : G) : pairG a b ∉ leastHerbrandModel (kbOf prog) := by
  rw [exact_parity]; exact Bool.false_ne_true

/-- Both conditions of `fire` are satisfiable on their own, but not by one term. -/
theorem marginals_nonempty_join_empty :
    (∃ t, evenG t ∈ leastHerbrandModel (kbOf prog)) ∧ (∃ t, oddG t ∈ leastHerbrandModel (kbOf prog)) ∧
      ¬ ∃ t, evenG t ∈ leastHerbrandModel (kbOf prog) ∧ oddG t ∈ leastHerbrandModel (kbOf prog) := by
  refine ⟨⟨gz, (even_iff gz).mpr rfl⟩, ⟨gs gz, (odd_iff _).mpr rfl⟩, ?_⟩
  rintro ⟨t, he, ho⟩
  rw [even_iff] at he
  rw [odd_iff] at ho
  rw [he] at ho
  cases ho

/-- The even terms are infinite: `even(s^(2n)(z))` for every `n`. -/
theorem even_infinite (n : ℕ) : evenG (num (2 * n)) ∈ leastHerbrandModel (kbOf prog) := by
  rw [even_iff]
  induction n with
  | zero => rfl
  | succ n ih =>
    have : num (2 * (n + 1)) = gs (gs (num (2 * n))) := by
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring]; rfl
    rw [this, parity_gs, parity_gs, Bool.not_not, ih]

/-! ## Readings of `fire` over the Herbrand models -/

/-- Every interpretation containing all atoms is a model of a definite program. -/
theorem univ_isModel (p : Program sig) : isModel (kbOf p) Set.univ :=
  fun _ _ => Set.mem_univ _

/-- The question: is `fire` true, over the Herbrand models of the program. -/
def fireQuestion : Question (Interpretation sig) := ⟨isModel (kbOf prog), (fireG ∈ ·)⟩

theorem fire_independent : (Reading.independent).Meaning fireQuestion :=
  independent_of_witnesses (M := Set.univ) (N := leastHerbrandModel (kbOf prog))
    ⟨univ_isModel prog, Set.mem_univ _⟩ ⟨leastHerbrandModel_isModel _, fire_absent⟩

/-- Absence from the least model does not entail the negation. -/
theorem fire_not_negEntailed : ¬ (Reading.negEntailed).Meaning fireQuestion :=
  (independent_iff.mp fire_independent).2

/-! ## The revision: `odd(z)` -/

/-- States after the revision: `z` itself, odd, even (positive). -/
inductive S3 where
  | zero
  | odd
  | even
  deriving DecidableEq

instance : Fintype S3 := ⟨⟨{.zero, .odd, .even}, by decide⟩, fun q => by cases q <;> decide⟩

def S3.next : S3 → S3
  | .zero => .odd
  | .odd => .even
  | .even => .odd

/-- The lower layer of the revision. `pair` is not read by this automaton. -/
def rauto : DTA sig S3 where
  constState _ := .zero
  funState _ qs := (qs 0).next
  relState
    | .even, qs => qs 0 != .odd
    | .odd, qs => qs 0 != .even
    | .fire, _ => true
    | .pair, _ => false

def rautoReps : Reps rauto where
  rep q := some (match q with | .zero => gz | .odd => gs gz | .even => gs (gs gz))
  rep_state q t h := by
    cases q <;> simp only [Option.some.injEq] at h <;> subst h <;> rfl
  const_closed _ := rfl
  fun_closed _ _ _ := rfl

theorem rauto_gs (t : G) : rauto.evalGround (gs t) = (rauto.evalGround t).next := rfl
theorem rauto_gz : rauto.evalGround gz = .zero := rfl

/-- Only `z` is in the state `zero`. -/
theorem rauto_zero {t : G} (h : rauto.evalGround t = .zero) : t = gz := by
  rcases G.cases t with h0 | ⟨u, rfl⟩
  · exact h0
  · rw [rauto_gs] at h
    cases hq : rauto.evalGround u <;> rw [hq] at h <;> cases h

/-- The diagonal of `pair`, read by descent. -/
def diag : Interpretation sig := {a | ∃ t, a = pairG t t}

/-- The reading of the revision: the automaton below, the diagonal above. -/
def revisedI : Interpretation sig := rauto.interp ∪ diag

theorem pairG_inj {a b c d : G} (h : pairG a b = pairG c d) : a = c ∧ b = d := by
  have h' := eq_of_heq (GroundAtom.mk.inj h).2
  exact ⟨congrFun h' 0, congrFun h' 1⟩

theorem evenG_not_diag (t : G) : evenG t ∉ diag := by
  rintro ⟨u, h⟩; cases h
theorem oddG_not_diag (t : G) : oddG t ∉ diag := by
  rintro ⟨u, h⟩; cases h
theorem fireG_not_diag : fireG ∉ diag := by
  rintro ⟨u, h⟩; cases h

theorem pairG_mem_diag (a b : G) : pairG a b ∈ diag ↔ a = b := by
  constructor
  · rintro ⟨t, h⟩
    obtain ⟨h1, h2⟩ := pairG_inj h
    rw [h1, h2]
  · rintro rfl; exact ⟨a, rfl⟩

theorem pairG_not_rauto (a b : G) : pairG a b ∉ rauto.interp := Bool.false_ne_true

theorem even_revisedI (t : G) : evenG t ∈ revisedI ↔ rauto.evalGround t ≠ .odd := by
  constructor
  · rintro (h | h)
    · change (rauto.evalGround t != .odd) = true at h
      simpa using h
    · exact absurd h (evenG_not_diag t)
  · intro h
    left
    change (rauto.evalGround t != .odd) = true
    simpa using h

theorem odd_revisedI (t : G) : oddG t ∈ revisedI ↔ rauto.evalGround t ≠ .even := by
  constructor
  · rintro (h | h)
    · change (rauto.evalGround t != .even) = true at h
      simpa using h
    · exact absurd h (oddG_not_diag t)
  · intro h
    left
    change (rauto.evalGround t != .even) = true
    simpa using h

theorem fire_revisedI : fireG ∈ revisedI := Or.inl rfl

theorem pair_revisedI (a b : G) : pairG a b ∈ revisedI ↔ a = b := by
  constructor
  · rintro (h | h)
    · exact absurd h (pairG_not_rauto a b)
    · exact (pairG_mem_diag a b).mp h
  · intro h
    right
    exact (pairG_mem_diag a b).mpr h

theorem revisedI_model : isModel (kbOf revised) revisedI := by
  rw [isModel, T_P_LP_le_iff]
  refine ⟨Set.empty_subset _, ?_⟩
  intro c g hc hbody
  have hc' : c = ⟨oddA zt, []⟩ ∨ c = ⟨evenA zt, []⟩ ∨ c = ⟨evenA (st (st xt)), [evenA xt]⟩ ∨
      c = ⟨oddA (st xt), [evenA xt]⟩ ∨ c = ⟨fireA, [evenA yt, oddA yt]⟩ ∨ c = ⟨pairA zt zt, [fireA]⟩ ∨
      c = ⟨pairA (st xt) (st yt), [pairA xt yt]⟩ := by
    simpa [revised, prog, kbOf] using hc
  rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [groundAtom_oddA, groundTerm_zt, odd_revisedI, rauto_gz]; decide
  · rw [groundAtom_evenA, groundTerm_zt, even_revisedI, rauto_gz]; decide
  · have h := hbody _ (List.mem_singleton_self _)
    rw [groundAtom_evenA] at h ⊢
    rw [even_revisedI] at h ⊢
    rw [groundTerm_st, groundTerm_st, rauto_gs, rauto_gs]
    cases hq : rauto.evalGround (g.groundTerm xt) <;> simp_all [S3.next]
  · have h := hbody _ (List.mem_singleton_self _)
    rw [groundAtom_evenA, even_revisedI] at h
    rw [groundAtom_oddA, odd_revisedI, groundTerm_st, rauto_gs]
    cases hq : rauto.evalGround (g.groundTerm xt) <;> simp_all [S3.next]
  · rw [groundAtom_fireA]; exact fire_revisedI
  · rw [groundAtom_pairA, groundTerm_zt, pair_revisedI]
  · have h := hbody _ (List.mem_singleton_self _)
    rw [groundAtom_pairA, pair_revisedI] at h
    rw [groundAtom_pairA, groundTerm_st, groundTerm_st, pair_revisedI, h]

theorem revisedI_justified : JustifiedSet revisedI revised rank := by
  rintro ⟨r, args⟩ ha
  cases r with
  | even =>
    rw [evenG_args] at ha ⊢
    rw [even_revisedI] at ha
    rcases G.cases (args 0) with h0 | ⟨u, hu⟩
    · refine ⟨⟨evenA zt, []⟩, by simp [revised, prog], gr gz gz, ?_, by simp⟩
      rw [h0, groundAtom_evenA, groundTerm_zt]
    · rw [hu, rauto_gs] at ha
      rcases G.cases u with h1 | ⟨v, hv⟩
      · rw [h1, rauto_gz] at ha; exact absurd rfl ha
      · rw [hv, rauto_gs] at ha
        have hv' : rauto.evalGround v ≠ .odd := by
          cases hq : rauto.evalGround v <;> simp_all [S3.next]
        refine ⟨⟨evenA (st (st xt)), [evenA xt]⟩, by simp [revised, prog], gr v v, ?_, ?_⟩
        · rw [hu, hv, groundAtom_evenA, groundTerm_st, groundTerm_st]; rfl
        · intro b hb
          simp only [List.mem_singleton] at hb
          subst hb
          rw [groundAtom_evenA]
          refine ⟨(even_revisedI _).mpr hv', measure_lt_of_weight rfl ?_⟩
          rw [hu, hv, aweight_evenG, aweight_evenG, gsize_gs, gsize_gs]
          change gsize v < 1 + (1 + gsize v)
          omega
  | odd =>
    rw [oddG_args] at ha ⊢
    rw [odd_revisedI] at ha
    rcases G.cases (args 0) with h0 | ⟨u, hu⟩
    · refine ⟨⟨oddA zt, []⟩, by simp [revised], gr gz gz, ?_, by simp⟩
      rw [h0, groundAtom_oddA, groundTerm_zt]
    · rw [hu, rauto_gs] at ha
      have hu' : rauto.evalGround u ≠ .odd := by
        cases hq : rauto.evalGround u <;> simp_all [S3.next]
      refine ⟨⟨oddA (st xt), [evenA xt]⟩, by simp [revised, prog], gr u u, ?_, ?_⟩
      · rw [hu, groundAtom_oddA, groundTerm_st]; rfl
      · intro b hb
        simp only [List.mem_singleton] at hb
        subst hb
        rw [groundAtom_evenA]
        exact ⟨(even_revisedI _).mpr hu', measure_lt_of_rank (by change rank .even < rank .odd; decide)⟩
  | fire =>
    have hf : (⟨Rel.fire, args⟩ : GroundAtom sig) = fireG := by
      simp only [fireG]; congr 1; funext i; exact i.elim0
    rw [hf]
    refine ⟨⟨fireA, [evenA yt, oddA yt]⟩, by simp [revised, prog], gr gz gz, groundAtom_fireA _, ?_⟩
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · rw [groundAtom_evenA]
      exact ⟨(even_revisedI _).mpr (by rw [show (gr gz gz).groundTerm yt = gz from rfl, rauto_gz]; decide),
        measure_lt_of_rank (by change rank .even < rank .fire; decide)⟩
    · rw [groundAtom_oddA]
      exact ⟨(odd_revisedI _).mpr (by rw [show (gr gz gz).groundTerm yt = gz from rfl, rauto_gz]; decide),
        measure_lt_of_rank (by change rank .odd < rank .fire; decide)⟩
  | pair =>
    have hp : (⟨Rel.pair, args⟩ : GroundAtom sig) = pairG (args 0) (args 1) := by
      simp only [pairG]; congr 1; funext i; fin_cases i <;> rfl
    rw [hp] at ha ⊢
    rw [pair_revisedI] at ha
    rw [← ha]
    rcases G.cases (args 0) with h0 | ⟨u, hu⟩
    · refine ⟨⟨pairA zt zt, [fireA]⟩, by simp [revised, prog], gr gz gz, ?_, ?_⟩
      · rw [h0, groundAtom_pairA, groundTerm_zt]
      · intro b hb
        simp only [List.mem_singleton] at hb
        subst hb
        rw [groundAtom_fireA]
        exact ⟨fire_revisedI, measure_lt_of_rank (by change rank .fire < rank .pair; decide)⟩
    · refine ⟨⟨pairA (st xt) (st yt), [pairA xt yt]⟩, by simp [revised, prog], gr u u, ?_, ?_⟩
      · rw [hu, groundAtom_pairA, groundTerm_st, groundTerm_st]; rfl
      · intro b hb
        simp only [List.mem_singleton] at hb
        subst hb
        rw [groundAtom_pairA]
        refine ⟨(pair_revisedI _ _).mpr rfl, measure_lt_of_weight rfl ?_⟩
        rw [hu, aweight_pairG, aweight_pairG, gsize_gs]
        change gsize u + gsize u < (1 + gsize u) + (1 + gsize u)
        omega

/-- The least model of the revision: the automaton below, the diagonal above. -/
theorem revised_least : leastHerbrandModel (kbOf revised) = revisedI :=
  least_eq_of_model_justified revisedI_model revisedI_justified

theorem revised_fire : fireG ∈ leastHerbrandModel (kbOf revised) := by
  rw [revised_least]; exact fire_revisedI

/-- After the revision `pair` holds exactly on the diagonal. -/
theorem revised_pair_iff (a b : G) : pairG a b ∈ leastHerbrandModel (kbOf revised) ↔ a = b := by
  rw [revised_least]; exact pair_revisedI a b

/-- The descent evaluator of `pair`: strip `s` from both sides. -/
def pairEval : G → G → Bool
  | .const (), .const () => true
  | .app () as, .app () bs => pairEval (as 0) (bs 0)
  | _, _ => false

theorem pairEval_gs (a b : G) : pairEval (gs a) (gs b) = pairEval a b := rfl
theorem pairEval_gz_gs (u : G) : pairEval gz (gs u) = false := rfl
theorem pairEval_gs_gz (u : G) : pairEval (gs u) gz = false := rfl
theorem gz_ne_gs (u : G) : gz ≠ gs u := fun h => by cases h

theorem pairEval_iff (a b : G) : pairEval a b = true ↔ a = b := by
  induction a generalizing b with
  | const c =>
    cases c
    change pairEval gz b = true ↔ gz = b
    rcases G.cases b with rfl | ⟨u, rfl⟩
    · exact ⟨fun _ => rfl, fun _ => rfl⟩
    · rw [pairEval_gz_gs]
      exact ⟨fun h => absurd h (by decide), fun h => absurd h (gz_ne_gs u)⟩
  | app f as ih =>
    cases f
    have hA : (GroundTerm.app () as : G) = gs (as 0) := by
      rw [gs]; congr 1; exact eta1 as
    rw [hA]
    rcases G.cases b with rfl | ⟨u, rfl⟩
    · rw [pairEval_gs_gz]
      exact ⟨fun h => absurd h (by decide), fun h => absurd h.symm (gz_ne_gs _)⟩
    · rw [pairEval_gs, ih 0 u]
      exact ⟨fun h => by rw [h], fun h => gs_inj h⟩

/-- The descent evaluator decides `pair` in the least model of the revision. -/
theorem pairEval_decides (a b : G) :
    pairEval a b = true ↔ pairG a b ∈ leastHerbrandModel (kbOf revised) := by
  rw [pairEval_iff, revised_pair_iff]

/-- No classification of each argument into finitely many classes describes `pair`: there would be
two different terms in one class, and the diagonal would contain the pair of them. -/
theorem no_finite_rectangles {K : Type} [Finite K] (κ : G → K) (R : K → K → Prop) :
    ¬ ∀ a b, pairG a b ∈ leastHerbrandModel (kbOf revised) ↔ R (κ a) (κ b) := by
  intro h
  obtain ⟨m, n, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (κ ∘ num)
  have h1 : R (κ (num m)) (κ (num m)) := (h _ _).mp ((revised_pair_iff _ _).mpr rfl)
  have h2 : R (κ (num m)) (κ (num n)) := by
    have : κ (num n) = κ (num m) := heq.symm
    rw [this]; exact h1
  exact hne (num_injective ((revised_pair_iff _ _).mp ((h _ _).mpr h2)))

/-! ## A guarded implication and an existence question -/

/-- `even(x) → ¬ odd(x)` holds for all `x` in the least model of the program. -/
theorem guard_least (t : G) (he : evenG t ∈ leastHerbrandModel (kbOf prog)) :
    oddG t ∉ leastHerbrandModel (kbOf prog) := by
  rw [even_iff] at he
  rw [odd_iff, he]
  exact fun h => absurd h (by decide)

/-- It fails after the revision, at `z`. -/
theorem guard_revised : evenG gz ∈ leastHerbrandModel (kbOf revised) ∧
    oddG gz ∈ leastHerbrandModel (kbOf revised) := by
  rw [revised_least, even_revisedI, odd_revisedI, rauto_gz]
  exact ⟨by decide, by decide⟩

/-- It is not entailed: the interpretation with all atoms is a model of the program. -/
theorem guard_not_entailed : ¬ ∀ I, isModel (kbOf prog) I → ∀ t, evenG t ∈ I → oddG t ∉ I :=
  fun h => h Set.univ (univ_isModel prog) gz (Set.mem_univ _) (Set.mem_univ _)

/-- The existence question `∃ y, even(y) ∧ odd(y)`: negative for the program, with the automaton as the
certificate, and positive after the revision, with the witness `z`. -/
theorem exists_question :
    (¬ ∃ t, evenG t ∈ leastHerbrandModel (kbOf prog) ∧ oddG t ∈ leastHerbrandModel (kbOf prog)) ∧
      (∃ t, evenG t ∈ leastHerbrandModel (kbOf revised) ∧ oddG t ∈ leastHerbrandModel (kbOf revised)) :=
  ⟨marginals_nonempty_join_empty.2.2, ⟨gz, guard_revised⟩⟩

end Mettapedia.Logic.SaturatedModels.SaturationReadout.Template
