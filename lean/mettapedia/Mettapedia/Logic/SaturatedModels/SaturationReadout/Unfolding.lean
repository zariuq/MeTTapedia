module

public import Mettapedia.Logic.SaturatedModels.SaturationReadout.RegularLayer
public import Mathlib.Algebra.BigOperators.Fin

/-!
# A finite check for justification

`Justified A prog rank` (`RegularLayer`) speaks about every closed atom. This file reduces it to a
finite check on the automaton and the program.

Cut a closed term at depth `d`: the subterms at depth `d` are replaced by their states (`trunc`). The cut
terms of a state are finitely many (`unfold`), and the cut of every closed term is among those of its
state (`trunc_mem_unfold`). The check (`JustCheck`) asks, for every accepted tuple of states and every
tuple of cut terms of these states, for a clause and an assignment of states to its variables such that

* the conclusion is linear and fits the cut terms, its variables getting the states of the parts they
  cover (`agrees`);
* every condition is accepted under the assignment, its variables have represented states, and it is
  smaller than the conclusion for every instance: of lower rank, or of equal rank with no variable more
  often than in the conclusion and fewer other symbols (`condOK`).

`justified_of_check`: the check implies `Justified`. Variables that occur only in conditions take the
representatives of their states. With finite data the check is decided by the kernel.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.SaturationReadout

open Mettapedia.Logic.LP
open Mettapedia.Logic.SaturatedModels.Regular

universe u v w

variable {σ : LPSignature.{u, u, v, u}} {Q : Type w}

/-! ## Cut terms -/

/-- A closed term cut at some depth: a hole stands for any closed term of its state. -/
inductive Shape (σ : LPSignature.{u, u, v, u}) (Q : Type w) : Type (max u w) where
  | hole : Q → Shape σ Q
  | const : σ.constants → Shape σ Q
  | app : (f : σ.functionSymbols) → (Fin (σ.functionArity f) → Shape σ Q) → Shape σ Q

/-- The state of a cut term. -/
def Shape.state (A : DTA σ Q) : Shape σ Q → Q
  | .hole q => q
  | .const c => A.constState c
  | .app f ss => A.funState f fun i => (ss i).state A

/-- Cut a closed term at depth `n`. -/
def trunc (A : DTA σ Q) : ℕ → GroundTerm σ → Shape σ Q
  | 0, t => .hole (A.evalGround t)
  | _ + 1, .const c => .const c
  | n + 1, .app f ts => .app f fun i => trunc A n (ts i)

theorem state_trunc (A : DTA σ Q) : ∀ (n : ℕ) (t : GroundTerm σ), (trunc A n t).state A = A.evalGround t
  | 0, _ => rfl
  | _ + 1, .const _ => rfl
  | n + 1, .app f ts => by
      simp only [trunc, Shape.state, DTA.evalGround]
      exact congrArg (A.funState f) (funext fun i => state_trunc A n (ts i))

/-! ## Finite enumeration -/

/-- The functions `Fin k → α` whose values lie in given lists. -/
def piList {α : Type*} : (k : ℕ) → (Fin k → List α) → List (Fin k → α)
  | 0, _ => [Fin.elim0]
  | k + 1, L => (L 0).flatMap fun a => (piList k fun i => L i.succ).map fun g => (Fin.cons a g : Fin (k + 1) → α)

theorem mem_piList {α : Type*} : ∀ {k : ℕ} {L : Fin k → List α} {f : Fin k → α},
    (∀ i, f i ∈ L i) → f ∈ piList k L
  | 0, _, f, _ => by
      have : f = Fin.elim0 := funext fun i => i.elim0
      simp [piList, this]
  | k + 1, L, f, h => by
      simp only [piList, List.mem_flatMap, List.mem_map]
      exact ⟨f 0, h 0, Fin.tail f, mem_piList fun i => h i.succ, Fin.cons_self_tail f⟩

/-- Finite lists of the states and of the symbols, and a closed term. -/
structure Finite (σ : LPSignature.{u, u, v, u}) (Q : Type w) where
  states : List Q
  states_complete : ∀ q, q ∈ states
  consts : List σ.constants
  consts_complete : ∀ c, c ∈ consts
  funs : List σ.functionSymbols
  funs_complete : ∀ f, f ∈ funs
  rels : List σ.relationSymbols
  rels_complete : ∀ r, r ∈ rels
  ground : GroundTerm σ

/-! ## Variable occurrences and sizes -/

/-- The variable occurrences of a term, from left to right. -/
def occ : Term σ → List σ.vars
  | .var x => [x]
  | .const _ => []
  | .app _ ts => (List.finRange _).flatMap fun i => occ (ts i)

/-- The number of symbols of a term other than variables. -/
def nsym : Term σ → ℕ
  | .var _ => 0
  | .const _ => 1
  | .app _ ts => 1 + ∑ i, nsym (ts i)

/-- The variable occurrences of an atom. -/
def occA (a : Atom σ) : List σ.vars := (List.finRange _).flatMap fun i => occ (a.args i)

/-- The number of symbols of the arguments of an atom other than variables. -/
def nsymA (a : Atom σ) : ℕ := ∑ i, nsym (a.args i)

theorem mem_occ_app {f : σ.functionSymbols} {ts : Fin (σ.functionArity f) → Term σ} {x : σ.vars}
    (i : Fin (σ.functionArity f)) (h : x ∈ occ (ts i)) : x ∈ occ (Term.app f ts) := by
  simp only [occ, List.mem_flatMap]
  exact ⟨i, List.mem_finRange i, h⟩

theorem mem_occA {a : Atom σ} {x : σ.vars} (i : Fin (σ.relationArity a.symbol)) (h : x ∈ occ (a.args i)) :
    x ∈ occA a := by
  simp only [occA, List.mem_flatMap]
  exact ⟨i, List.mem_finRange i, h⟩

theorem groundTerm_congr {g g' : Grounding σ} (t : Term σ) (h : ∀ x ∈ occ t, g x = g' x) :
    g.groundTerm t = g'.groundTerm t := by
  induction t with
  | var x => exact h x (by simp [occ])
  | const _ => rfl
  | app f ts ih =>
    simp only [Grounding.groundTerm]
    congr 1
    funext i
    exact ih i fun x hx => h x (mem_occ_app i hx)

theorem evalTerm_congr (A : DTA σ Q) {ρ ρ' : σ.vars → Q} (t : Term σ) (h : ∀ x ∈ occ t, ρ x = ρ' x) :
    A.evalTerm ρ t = A.evalTerm ρ' t := by
  induction t with
  | var x => exact h x (by simp [occ])
  | const _ => rfl
  | app f ts ih =>
    simp only [DTA.evalTerm]
    congr 1
    funext i
    exact ih i fun x hx => h x (mem_occ_app i hx)

theorem acceptsAt_congr (A : DTA σ Q) {ρ ρ' : σ.vars → Q} (a : Atom σ) (h : ∀ x ∈ occA a, ρ x = ρ' x) :
    acceptsAt A ρ a = acceptsAt A ρ' a := by
  simp only [acceptsAt]
  congr 1
  funext i
  exact evalTerm_congr A (a.args i) fun x hx => h x (mem_occA i hx)

theorem sum_map_flatMap {α β : Type*} (l : List α) (g : α → List β) (h : β → ℕ) :
    ((l.flatMap g).map h).sum = (l.map fun a => ((g a).map h).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem gsize_groundTerm (g : Grounding σ) (t : Term σ) :
    gsize (g.groundTerm t) = nsym t + ((occ t).map fun x => gsize (g x)).sum := by
  induction t with
  | var x => simp [Grounding.groundTerm, nsym, occ]
  | const _ => simp [Grounding.groundTerm, gsize, nsym, occ]
  | app f ts ih =>
    simp only [Grounding.groundTerm, gsize, nsym, occ, sum_map_flatMap, ← Fin.sum_univ_def, ih,
      Finset.sum_add_distrib]
    omega

theorem aweight_groundAtom (g : Grounding σ) (a : Atom σ) :
    aweight (g.groundAtom a) = nsymA a + ((occA a).map fun x => gsize (g x)).sum := by
  simp only [aweight, Grounding.groundAtom, gsize_groundTerm, nsymA, occA, sum_map_flatMap,
    ← Fin.sum_univ_def, Finset.sum_add_distrib]
  rfl

/-! ## Linear conclusions -/

/-- `xs` is contained in `l`, counting multiplicities. -/
def subbag {α : Type*} [DecidableEq α] : List α → List α → Bool
  | [], _ => true
  | x :: xs, l => decide (x ∈ l) && subbag xs (l.erase x)

theorem sum_le_of_subbag {α : Type*} [DecidableEq α] (h : α → ℕ) :
    ∀ (xs l : List α), subbag xs l = true → (xs.map h).sum ≤ (l.map h).sum
  | [], _, _ => by simp
  | x :: xs, l, hs => by
      simp only [subbag, Bool.and_eq_true, decide_eq_true_eq] at hs
      have hrest := sum_le_of_subbag h xs (l.erase x) hs.2
      rw [((List.perm_cons_erase hs.1).map h).sum_eq]
      simp only [List.map_cons, List.sum_cons]
      omega

/-- Parts of a linear list of occurrences share no variable. -/
theorem disjoint_parts {k : ℕ} {hs : Fin k → Term σ}
    (h : ((List.finRange k).flatMap fun i => occ (hs i)).Nodup) {i j : Fin k} (hij : i ≠ j) {x : σ.vars}
    (hi : x ∈ occ (hs i)) (hj : x ∈ occ (hs j)) : False := by
  have hp := (List.nodup_flatMap.mp h).2
  change (List.ofFn fun i => i).Pairwise _ at hp
  rw [List.pairwise_ofFn] at hp
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact hp hlt hi hj
  · exact hp hlt hj hi

theorem nodup_part {k : ℕ} {hs : Fin k → Term σ}
    (h : ((List.finRange k).flatMap fun i => occ (hs i)).Nodup) (i : Fin k) : (occ (hs i)).Nodup :=
  (List.nodup_flatMap.mp h).1 i (List.mem_finRange i)

/-- Groundings of the parts of a linear list of terms combine into one. -/
theorem glue {k : ℕ} (hs : Fin k → Term σ) (h : ((List.finRange k).flatMap fun i => occ (hs i)).Nodup)
    (gs : Fin k → Grounding σ) (t0 : GroundTerm σ) :
    ∃ g : Grounding σ, ∀ i, ∀ x ∈ occ (hs i), g x = gs i x := by
  classical
  refine ⟨fun x => if hx : ∃ i, x ∈ occ (hs i) then gs hx.choose x else t0, fun i x hx => ?_⟩
  have hex : ∃ i, x ∈ occ (hs i) := ⟨i, hx⟩
  simp only [hex, ↓reduceDIte]
  by_cases hji : hex.choose = i
  · rw [hji]
  · exact (disjoint_parts h hji hex.choose_spec hx).elim

variable [DecidableEq Q]

/-- The cut terms of depth `n` of a state: a hole for a represented state at depth `0`; above, constants
and transitions into the state. -/
def unfold (A : DTA σ Q) (R : Reps A) (F : Finite σ Q) : ℕ → Q → List (Shape σ Q)
  | 0, q => if R.Inh q then [.hole q] else []
  | n + 1, q =>
      ((F.consts.filter fun c => decide (A.constState c = q)).map .const) ++
      F.funs.flatMap fun f => (piList (σ.functionArity f) fun _ => F.states).flatMap fun qs =>
        if A.funState f qs = q then (piList (σ.functionArity f) fun i => unfold A R F n (qs i)).map (.app f)
        else []

/-- The cut of a closed term is a cut term of its state. -/
theorem trunc_mem_unfold (A : DTA σ Q) (R : Reps A) (F : Finite σ Q) :
    ∀ (n : ℕ) (t : GroundTerm σ), trunc A n t ∈ unfold A R F n (A.evalGround t)
  | 0, t => by simp [trunc, unfold, R.reached t]
  | n + 1, .const c => by
      simp [trunc, unfold, DTA.evalGround, F.consts_complete c]
  | n + 1, .app f ts => by
      simp only [trunc, unfold, DTA.evalGround]
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨f, F.funs_complete f, ?_⟩)
      refine List.mem_flatMap.mpr ⟨fun i => A.evalGround (ts i), mem_piList fun i => F.states_complete _, ?_⟩
      simp only [↓reduceIte]
      exact List.mem_map.mpr ⟨_, mem_piList fun i => trunc_mem_unfold A R F n (ts i), rfl⟩

/-! ## Fitting a conclusion to cut terms -/

variable [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

/-- The term fits the cut term, and each of its variables has the state of the part it covers. -/
def agrees (A : DTA σ Q) (qρ : σ.vars → Q) : Term σ → Shape σ Q → Bool
  | .var x, s => decide (qρ x = s.state A)
  | .const c, .const c' => decide (c = c')
  | .app f ts, .app f' ss =>
      if h : f = f' then
        (List.finRange _).all fun i => agrees A qρ (ts i) (ss (Fin.cast (congrArg σ.functionArity h) i))
      else false
  | _, _ => false

/-- If a linear term fits the cut of a closed term, the closed term is an instance whose variables have
the assigned states. -/
theorem agrees_trunc (A : DTA σ Q) (qρ : σ.vars → Q) (t0 : GroundTerm σ) (h : Term σ) :
    ∀ (n : ℕ) (t : GroundTerm σ), (occ h).Nodup → agrees A qρ h (trunc A n t) = true →
      ∃ g : Grounding σ, g.groundTerm h = t ∧ ∀ x ∈ occ h, A.evalGround (g x) = qρ x := by
  induction h with
  | var x =>
    intro n t _ hag
    simp only [agrees, decide_eq_true_eq, state_trunc] at hag
    exact ⟨fun _ => t, rfl, fun y hy => by simp only [occ, List.mem_singleton] at hy; subst hy; exact hag.symm⟩
  | const c =>
    intro n t _ hag
    cases n with
    | zero => simp [trunc, agrees] at hag
    | succ n =>
      cases t with
      | const c' =>
        simp only [trunc, agrees, decide_eq_true_eq] at hag
        exact ⟨fun _ => t0, by rw [hag]; rfl, by simp [occ]⟩
      | app _ _ => simp [trunc, agrees] at hag
  | app f hs ih =>
    intro n t hnd hag
    cases n with
    | zero => simp [trunc, agrees] at hag
    | succ n =>
      cases t with
      | const _ => simp [trunc, agrees] at hag
      | app f' ts =>
        simp only [trunc, agrees] at hag
        split at hag
        · rename_i hf
          subst hf
          simp only [Fin.cast_refl, id, List.all_eq_true, List.mem_finRange, true_implies] at hag
          have parts := fun i => ih i n (ts i) (nodup_part hnd i) (hag i)
          choose gs hgs using parts
          obtain ⟨g, hg⟩ := glue hs hnd gs t0
          refine ⟨g, ?_, ?_⟩
          · simp only [Grounding.groundTerm]
            congr 1
            funext i
            rw [groundTerm_congr (hs i) (hg i)]
            exact (hgs i).1
          · intro x hx
            simp only [occ, List.mem_flatMap] at hx
            obtain ⟨i, _, hxi⟩ := hx
            rw [hg i x hxi]
            exact (hgs i).2 x hxi
        · cases hag

/-! ## The check -/

variable [DecidableEq σ.vars]

/-- A condition of `c` under the assignment `qρ`: accepted, its variables represented, and smaller than
the conclusion for every instance. -/
def condOK (A : DTA σ Q) (R : Reps A) (rank : σ.relationSymbols → ℕ) (c : Clause σ) (qρ : σ.vars → Q)
    (b : Atom σ) : Bool :=
  acceptsAt A qρ b && (occA b).all (fun x => decide (R.Inh (qρ x))) &&
    (decide (rank b.symbol < rank c.head.symbol) ||
      (decide (rank b.symbol = rank c.head.symbol) && subbag (occA b) (occA c.head) &&
        decide (nsymA b < nsymA c.head)))

variable [DecidableEq σ.relationSymbols]

/-- The clause `c` covers the cut atom with predicate `r` and cut arguments `ss` under `qρ`. -/
def caseOK (A : DTA σ Q) (R : Reps A) (rank : σ.relationSymbols → ℕ) (c : Clause σ)
    (r : σ.relationSymbols) (ss : Fin (σ.relationArity r) → Shape σ Q) (qρ : σ.vars → Q) : Bool :=
  decide (occA c.head).Nodup &&
    (if h : c.head.symbol = r then
      (List.finRange _).all fun i =>
        agrees A qρ (c.head.args i) (ss (Fin.cast (congrArg σ.relationArity h) i))
    else false) &&
    c.body.all (condOK A R rank c qρ)

/-- The finite check: every accepted tuple of states and every tuple of cut terms of depth `d` of these
states is covered by a clause. -/
def JustCheck (A : DTA σ Q) (R : Reps A) (F : Finite σ Q) (prog : Program σ)
    (rank : σ.relationSymbols → ℕ) (d : ℕ) : Prop :=
  ∀ r ∈ F.rels, ∀ qs ∈ piList (σ.relationArity r) (fun _ => F.states), A.relState r qs = true →
    ∀ ss ∈ piList (σ.relationArity r) (fun i => unfold A R F d (qs i)),
      ∃ c ∈ prog, ∃ qρ : σ.vars → Q, caseOK A R rank c r ss qρ = true

/-- The finite check implies justification. -/
theorem justified_of_check {A : DTA σ Q} {R : Reps A} {F : Finite σ Q} {prog : Program σ}
    {rank : σ.relationSymbols → ℕ} {d : ℕ} (hchk : JustCheck A R F prog rank d) :
    Justified A prog rank := by
  classical
  rintro ⟨r, args⟩ ha
  change A.relState r (fun i => A.evalGround (args i)) = true at ha
  obtain ⟨c, hc, qρ, hok⟩ := hchk r (F.rels_complete r) _ (mem_piList fun i => F.states_complete _) ha
    (fun i => trunc A d (args i)) (mem_piList fun i => trunc_mem_unfold A R F d (args i))
  simp only [caseOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hlin, hhead⟩, hbody⟩ := hok
  split at hhead
  · rename_i hsym
    subst hsym
    simp only [Fin.cast_refl, id, List.all_eq_true, List.mem_finRange, true_implies] at hhead
    have parts := fun i => agrees_trunc A qρ F.ground (c.head.args i) d (args i) (nodup_part hlin i) (hhead i)
    choose gs hgs using parts
    obtain ⟨gh, hgh⟩ := glue c.head.args hlin gs F.ground
    let g : Grounding σ := fun x => if x ∈ occA c.head then gh x else (R.rep (qρ x)).getD F.ground
    have hg_head : ∀ i, ∀ x ∈ occ (c.head.args i), g x = gs i x := by
      intro i x hx
      simp only [g, mem_occA i hx, ↓reduceIte]
      exact hgh i x hx
    have hstate : ∀ b ∈ c.body, ∀ x ∈ occA b, A.evalGround (g x) = qρ x := by
      intro b hb x hx
      by_cases hxh : x ∈ occA c.head
      · simp only [occA, List.mem_flatMap] at hxh
        obtain ⟨i, _, hxi⟩ := hxh
        rw [hg_head i x hxi]
        exact (hgs i).2 x hxi
      · have hcond := List.all_eq_true.mp hbody b hb
        simp only [condOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcond
        have hinh : R.Inh (qρ x) := hcond.1.2 x hx
        unfold Reps.Inh at hinh
        obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hinh
        simp only [g, hxh, ↓reduceIte, ht, Option.getD_some]
        exact R.rep_state _ t ht
    have hconcl : g.groundAtom c.head = ⟨c.head.symbol, args⟩ := by
      simp only [Grounding.groundAtom]
      congr 1
      funext i
      rw [groundTerm_congr (c.head.args i) (hg_head i)]
      exact (hgs i).1
    refine ⟨c, hc, g, hconcl, fun b hb => ⟨?_, ?_⟩⟩
    · rw [groundAtom_mem_interp, acceptsAt_congr A b (hstate b hb)]
      have hcond := List.all_eq_true.mp hbody b hb
      simp only [condOK, Bool.and_eq_true] at hcond
      exact hcond.1.1
    · have hcond := List.all_eq_true.mp hbody b hb
      simp only [condOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcond
      rcases hcond.2 with hlt | ⟨⟨heq, hsub⟩, hns⟩
      · exact measure_lt_of_rank hlt
      · rw [← hconcl]
        refine measure_lt_of_weight heq ?_
        rw [aweight_groundAtom, aweight_groundAtom]
        have := sum_le_of_subbag (fun x => gsize (g x)) _ _ hsub
        omega
  · cases hhead

/-! ## Completeness relative to syntactic justification -/

theorem of_mem_piList {α : Type*} : ∀ {k : ℕ} {L : Fin k → List α} {f : Fin k → α},
    f ∈ piList k L → ∀ i, f i ∈ L i
  | 0, _, _, _, i => i.elim0
  | k + 1, L, f, h, i => by
      simp only [piList, List.mem_flatMap, List.mem_map] at h
      obtain ⟨a, ha, g, hg, rfl⟩ := h
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using ha
      · simpa using of_mem_piList hg j

omit [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] [DecidableEq σ.vars]
  [DecidableEq σ.relationSymbols] in
/-- Every cut term of a state is the cut of a closed term of that state. -/
theorem realize_unfold (A : DTA σ Q) (R : Reps A) (F : Finite σ Q) :
    ∀ (n : ℕ) (q : Q) (s : Shape σ Q), s ∈ unfold A R F n q → ∃ t, trunc A n t = s ∧ A.evalGround t = q
  | 0, q, s, h => by
      simp only [unfold] at h
      split at h
      · rename_i hq
        simp only [List.mem_singleton] at h
        subst h
        unfold Reps.Inh at hq
        obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hq
        exact ⟨t, by rw [trunc, R.rep_state q t ht], R.rep_state q t ht⟩
      · cases h
  | n + 1, q, s, h => by
      simp only [unfold, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq,
        List.mem_flatMap] at h
      rcases h with ⟨c, ⟨_, hc⟩, rfl⟩ | ⟨f, _, qs, _, hs⟩
      · exact ⟨.const c, rfl, hc⟩
      · split at hs
        · rename_i hq
          simp only [List.mem_map] at hs
          obtain ⟨ss, hss, rfl⟩ := hs
          have parts := fun i => realize_unfold A R F n (qs i) (ss i) (of_mem_piList hss i)
          choose ts hts using parts
          refine ⟨.app f ts, ?_, ?_⟩
          · simp only [trunc]
            congr 1
            funext i
            exact (hts i).1
          · simp only [DTA.evalGround]
            rw [← hq]
            exact congrArg (A.funState f) (funext fun i => (hts i).2)
        · cases hs

/-- The depth of a term: variables 0, a constant 1, an application one more than its deepest argument. -/
def tdepth : Term σ → ℕ
  | .var _ => 0
  | .const _ => 1
  | .app _ ts => 1 + Finset.univ.sup fun i => tdepth (ts i)

omit [DecidableEq σ.vars] [DecidableEq σ.relationSymbols] in
/-- A conclusion of depth at most `n` fits the cut at depth `n` of each of its instances, with the states
of the instance. -/
theorem agrees_of_depth (A : DTA σ Q) (g : Grounding σ) (h : Term σ) :
    ∀ n, tdepth h ≤ n → agrees A (fun x => A.evalGround (g x)) h (trunc A n (g.groundTerm h)) = true := by
  induction h with
  | var x =>
    intro n _
    simp [agrees, Grounding.groundTerm, state_trunc]
  | const c =>
    intro n hn
    cases n with
    | zero => simp [tdepth] at hn
    | succ n => simp [agrees, Grounding.groundTerm, trunc]
  | app f ts ih =>
    intro n hn
    cases n with
    | zero => simp [tdepth] at hn
    | succ n =>
      simp only [Grounding.groundTerm, trunc, agrees, ↓reduceDIte, Fin.cast_refl, id, List.all_eq_true,
        List.mem_finRange, true_implies]
      intro i
      refine ih i n ?_
      have : tdepth (ts i) ≤ Finset.univ.sup fun j => tdepth (ts j) := Finset.le_sup (f := fun j => tdepth (ts j)) (Finset.mem_univ i)
      simp only [tdepth] at hn
      omega

/-- Syntactic justification: every accepted atom is an instance of the conclusion of a clause whose
conclusion is linear with arguments of depth at most `d` and whose conditions pass `condOK` under the
states of the instance. -/
def SynJustified (A : DTA σ Q) (R : Reps A) (prog : Program σ) (rank : σ.relationSymbols → ℕ) (d : ℕ) : Prop :=
  ∀ a ∈ A.interp, ∃ c ∈ prog, ∃ g : Grounding σ, g.groundAtom c.head = a ∧ (occA c.head).Nodup ∧
    (∀ i, tdepth (c.head.args i) ≤ d) ∧ c.body.all (condOK A R rank c fun x => A.evalGround (g x)) = true

/-- The finite check misses nothing that a syntactic justification provides. -/
theorem check_of_synJustified {A : DTA σ Q} {R : Reps A} {F : Finite σ Q} {prog : Program σ}
    {rank : σ.relationSymbols → ℕ} {d : ℕ} (h : SynJustified A R prog rank d) : JustCheck A R F prog rank d := by
  intro r _ qs _ hacc ss hss
  have parts := fun i => realize_unfold A R F d (qs i) (ss i) (of_mem_piList hss i)
  choose ts hts using parts
  have hmem : (⟨r, ts⟩ : GroundAtom σ) ∈ A.interp := by
    change A.relState r (fun i => A.evalGround (ts i)) = true
    rw [show (fun i => A.evalGround (ts i)) = qs from funext fun i => (hts i).2]
    exact hacc
  obtain ⟨c, hc, g, hconcl, hlin, hdepth, hbody⟩ := h _ hmem
  refine ⟨c, hc, fun x => A.evalGround (g x), ?_⟩
  have hsym : c.head.symbol = r := congrArg GroundAtom.symbol hconcl
  subst hsym
  have hargs : ∀ i, g.groundTerm (c.head.args i) = ts i := by
    intro i
    simp only [Grounding.groundAtom, GroundAtom.mk.injEq, heq_eq_eq, true_and] at hconcl
    exact congrFun hconcl i
  simp only [caseOK, Bool.and_eq_true, decide_eq_true_eq, hlin, true_and, ↓reduceDIte, Fin.cast_refl, id,
    List.all_eq_true, List.mem_finRange, true_implies, hbody]
  refine ⟨fun i => ?_, trivial⟩
  rw [← (hts i).1, ← hargs i]
  exact agrees_of_depth A g _ d (hdepth i)

end Mettapedia.Logic.SaturatedModels.SaturationReadout
