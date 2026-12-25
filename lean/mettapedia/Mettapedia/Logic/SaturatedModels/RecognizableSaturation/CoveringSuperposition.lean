module

public import Mathlib.Order.WellFounded
public import Mathlib.Order.RelClasses
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Multiset.DershowitzManna
public import Mathlib.Computability.Primrec.Basic
public import Mathlib.Computability.Halting

/-!
# Covering, candidate evaluation and conditional reduction

* `syntacticCoversB_sound` connects the syntactic variable test to coverage.
  `evalCandSel_iff` identifies the selected evaluator with its candidate under
  the stated compatibility assumptions. For the unselected calculus,
  `syntacticCovering_decides_model` adds saturation and consistency to prove
  modelhood. Passing the test under selection alone is not that theorem.
* `evalCondNF` uses well-founded recursion. Its result does not increase the
  input, equality of results is an equivalence, and
  `tryCondRules_none_blocks_rule` characterizes a failed rule search.
  Confluence, congruence and general modelhood for conditional systems
  are separate obligations.
* `infSimpOrder` has an infinite initial segment; the final examples
  compute concrete normal forms in that order.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.RecognizableSaturation.Covering

/-! ==========================================================================
    Section 1: First-order trees, patterns, and constructive matching
    ========================================================================== -/

/-- First-order binary trees (directly matching `CandidateEvaluator.Trees.Tree`). -/
inductive Tree : Type where
  | leaf : ℕ → Tree
  | pair : Tree → Tree → Tree
  deriving DecidableEq, Repr

/-- Open tree patterns with numbered variables `ℕ`. -/
inductive Pattern : Type where
  | var : ℕ → Pattern
  | leaf : ℕ → Pattern
  | pair : Pattern → Pattern → Pattern
  deriving DecidableEq, Repr

def plug (θ : ℕ → Tree) : Pattern → Tree
  | .var n => θ n
  | .leaf n => .leaf n
  | .pair l r => .pair (plug θ l) (plug θ r)

def occurs (v : ℕ) : Pattern → Bool
  | .var n => v == n
  | .leaf _ => false
  | .pair l r => occurs v l || occurs v r

def patVars : Pattern → List ℕ
  | .var n => [n]
  | .leaf _ => []
  | .pair l r => patVars l ++ patVars r

theorem mem_patVars_iff (v : ℕ) : ∀ p : Pattern, v ∈ patVars p ↔ occurs v p = true
  | .var n => by simp only [patVars, List.mem_singleton, occurs, beq_iff_eq]
  | .leaf _ => by simp [patVars, occurs]
  | .pair l r => by simp [patVars, occurs, mem_patVars_iff v l, mem_patVars_iff v r]

/-- Constructive left-inverse matching readback (directly matching `CandidateEvaluator.Trees.project`). -/
def project : Pattern → Tree → ℕ → Tree
  | .var _, t, _ => t
  | .pair l r, .pair s t, v => if occurs v l then project l s v else project r t v
  | _, t, _ => t

theorem project_plug (p : Pattern) (θ : ℕ → Tree) (v : ℕ)
    (h : occurs v p = true) : project p (plug θ p) v = θ v := by
  induction p with
  | var n => simp [occurs] at h; subst n; rfl
  | leaf _ => simp [occurs] at h
  | pair l r hl hr =>
      simp only [plug, project]
      split
      · exact hl (by assumption)
      · apply hr; simp_all [occurs]

theorem plug_congr (θ θ' : ℕ → Tree) : ∀ p : Pattern,
    (∀ v, occurs v p = true → θ v = θ' v) → plug θ p = plug θ' p
  | .var n, h => h n (by simp [occurs])
  | .leaf _, _ => rfl
  | .pair l r, h => by
      simp only [plug]
      rw [plug_congr θ θ' l (fun v hv => h v (by simp [occurs, hv])),
          plug_congr θ θ' r (fun v hv => h v (by simp [occurs, hv]))]

theorem plug_inj (θ θ' : ℕ → Tree) (p : Pattern) (he : plug θ p = plug θ' p)
    (v : ℕ) (hv : occurs v p = true) : θ v = θ' v :=
  (project_plug p θ v hv).symm.trans ((congrArg (fun t => project p t v) he).trans (project_plug p θ' v hv))

/-- Constructive pattern match test `matchPat p t`: returns `true` iff `∃ θ, plug θ p = t`
    (checking structural shape and equality of repeated variables via `project p t`). -/
def matchPat (p : Pattern) (t : Tree) : Bool :=
  decide (plug (project p t) p = t)

theorem matchPat_iff (p : Pattern) (t : Tree) :
    matchPat p t = true ↔ ∃ θ : ℕ → Tree, plug θ p = t := by
  simp only [matchPat, decide_eq_true_eq]
  constructor
  · intro h; exact ⟨project p t, h⟩
  · rintro ⟨θ, rfl⟩
    exact plug_congr (project p (plug θ p)) θ p fun v hv => project_plug p θ v hv

/-! ==========================================================================
    Section 2: Part 1 — decidable syntactic covering ordered resolution
    ========================================================================== -/

section CoveringOrdRes

/-- A strict well-founded total order on `Tree`. -/
structure TreeOrder where
  lt : Tree → Tree → Prop
  wf : WellFounded lt
  trich : ∀ a b, lt a b ∨ a = b ∨ lt b a
  irrefl : ∀ a, ¬ lt a a
  trans : ∀ {a b c}, lt a b → lt b c → lt a c

structure GLit where
  atom : Tree
  pos : Bool
  deriving DecidableEq, Repr

abbrev GClause := List GLit
abbrev OClause := List (Pattern × Bool)

def instClause (θ : ℕ → Tree) (C : OClause) : GClause :=
  C.map fun L => ⟨plug θ L.1, L.2⟩

def instances (cs : List OClause) : Set GClause :=
  {D | ∃ C ∈ cs, ∃ θ, D = instClause θ C}

def StrictMaxPos (O : TreeOrder) (C : GClause) (A : Tree) : Prop :=
  ⟨A, true⟩ ∈ C ∧ ∀ L ∈ C, L ≠ ⟨A, true⟩ → O.lt L.atom A

def GLit.holds (I : Tree → Prop) (L : GLit) : Prop :=
  if L.pos then I L.atom else ¬ I L.atom

def GClause.holds (I : Tree → Prop) (C : GClause) : Prop :=
  ∃ L ∈ C, L.holds I

/-- Bachmair–Ganzinger candidate model (with optional negative selection predicate `sel`).
    When `sel C` holds (a negative literal is selected in `C`), `C` cannot produce. -/
noncomputable def candSel (O : TreeOrder) (sel : GClause → Prop) (N : Set GClause) : Tree → Prop :=
  O.wf.fix fun A rec =>
    ∃ C ∈ N, ¬ sel C ∧ StrictMaxPos O C A ∧
      ∀ L ∈ C, L ≠ ⟨A, true⟩ → ∀ h : O.lt L.atom A,
        ¬ (if L.pos then rec L.atom h else ¬ rec L.atom h)

theorem candSel_eq (O : TreeOrder) (sel : GClause → Prop) (N : Set GClause) (A : Tree) :
    candSel O sel N A ↔
      ∃ C ∈ N, ¬ sel C ∧ StrictMaxPos O C A ∧
        ∀ L ∈ C, L ≠ ⟨A, true⟩ → ¬ L.holds (candSel O sel N) := by
  unfold candSel
  rw [WellFounded.fix_eq]
  constructor
  · rintro ⟨C, hC, hnsel, hmax, hall⟩
    refine ⟨C, hC, hnsel, hmax, fun L hL hne => ?_⟩
    have := hall L hL hne (hmax.2 L hL hne)
    unfold GLit.holds; split_ifs at this ⊢ <;> exact this
  · rintro ⟨C, hC, hnsel, hmax, hall⟩
    refine ⟨C, hC, hnsel, hmax, fun L hL hne _ => ?_⟩
    have := hall L hL hne
    unfold GLit.holds at this; split_ifs at this ⊢ <;> exact this

/-- Standard no-selection candidate model (`sel := fun _ => False`). -/
noncomputable abbrev cand (O : TreeOrder) (N : Set GClause) : Tree → Prop :=
  candSel O (fun _ => False) N

/-- **Decidable syntactic covering check (with optional decidable open selection `selO`)**:
    For every open clause `C ∈ cs` that is not selected (`selO C = false`), every positive
    literal `L ∈ C` contains all variables occurring anywhere in `C`.
    Zero semantic oracle: pure finite syntax check in `Bool`. -/
def clauseCoversB (C : OClause) : Bool :=
  (C.filter Prod.snd).all fun L =>
    C.all fun K => (patVars K.1).all fun v => occurs v L.1

def syntacticCoversB (selO : OClause → Bool) (cs : List OClause) : Bool :=
  cs.all fun C => selO C || clauseCoversB C

theorem clauseCoversB_sound {C : OClause} (h : clauseCoversB C = true) :
    ∀ L ∈ C, L.2 = true → ∀ K ∈ C, ∀ v, occurs v K.1 = true → occurs v L.1 = true := by
  simp only [clauseCoversB, List.all_eq_true, List.mem_filter] at h
  intro L hL hpos K hK v hv
  exact h L ⟨hL, hpos⟩ K hK v ((mem_patVars_iff v K.1).mpr hv)

theorem syntacticCoversB_sound {selO : OClause → Bool} {cs : List OClause}
    (h : syntacticCoversB selO cs = true) :
    ∀ C ∈ cs, selO C = false →
      ∀ L ∈ C, L.2 = true → ∀ K ∈ C, ∀ v, occurs v K.1 = true → occurs v L.1 = true := by
  simp only [syntacticCoversB, List.all_eq_true, Bool.or_eq_true] at h
  intro C hC hnsel
  have hcov : clauseCoversB C = true := by
    rcases h C hC with hs | hc
    · simp [hnsel] at hs
    · exact hc
  exact clauseCoversB_sound hcov

/-- Uniqueness of the ground instance when a literal covers all clause variables. -/
theorem instClause_unique (C : OClause) (L : Pattern × Bool)
    (hcov : ∀ K ∈ C, ∀ v, occurs v K.1 = true → occurs v L.1 = true)
    (θ θ' : ℕ → Tree) (heq : plug θ L.1 = plug θ' L.1) :
    instClause θ C = instClause θ' C := by
  unfold instClause
  refine List.map_congr_left fun K hK => ?_
  congr 1
  exact plug_congr θ θ' K.1 fun v hv => plug_inj θ θ' L.1 heq v (hcov K hK v hv)

/-- Constructive index directly from `syntacticCoversB` (filtering out selected clauses). -/
def indexOfSyntacticCover (selO : OClause → Bool) (cs : List OClause) (A : Tree) : List GClause :=
  (cs.filter fun C => !selO C).flatMap fun C =>
    (C.filter Prod.snd).map fun L => instClause (project L.1 A) C

/-- **Constructive Evaluator `evalCandSel`** (total executable recursion along `O.wf`,
    requiring no finite-initial-segment / KBO property — works under LPO). -/
def evalCandSel (O : TreeOrder) [DecidableRel O.lt]
    (selO : OClause → Bool) (cs : List OClause) : Tree → Bool :=
  O.wf.fix fun A rec =>
    (indexOfSyntacticCover selO cs A).any fun C =>
      decide (⟨A, true⟩ ∈ C) &&
      C.all fun L =>
        if _hL : L = ⟨A, true⟩ then true
        else if h : O.lt L.atom A then
          (if L.pos then !(rec L.atom h) else rec L.atom h)
        else false

theorem evalCandSel_eq (O : TreeOrder) [DecidableRel O.lt]
    (selO : OClause → Bool) (cs : List OClause) (A : Tree) :
    evalCandSel O selO cs A =
      (indexOfSyntacticCover selO cs A).any fun C =>
        decide (⟨A, true⟩ ∈ C) &&
        C.all fun L =>
          if _hL : L = ⟨A, true⟩ then true
          else if _h : O.lt L.atom A then
            (if L.pos then !(evalCandSel O selO cs L.atom) else evalCandSel O selO cs L.atom)
          else false := by
  unfold evalCandSel; rw [WellFounded.fix_eq]

/-- Ground selection predicate lifted from `selO`: a ground clause is unselected if it comes
    from an unselected open clause in `cs`. -/
def unselectedInstances (selO : OClause → Bool) (cs : List OClause) : Set GClause :=
  {D | ∃ C ∈ cs, selO C = false ∧ ∃ θ, D = instClause θ C}

/-- **Theorem 1 (`evalCandSel_iff`)**: For any finite clause list `cs` passing the decidable
    syntactic check `syntacticCoversB selO cs = true` (even under infinite-initial-segment LPO),
    `evalCandSel O selO cs` decides the Bachmair–Ganzinger candidate model on all trees. -/
theorem evalCandSel_iff (O : TreeOrder) [DecidableRel O.lt]
    (selO : OClause → Bool) (cs : List OClause) (hcov : syntacticCoversB selO cs = true) (A : Tree) :
    evalCandSel O selO cs A = true ↔ cand O (unselectedInstances selO cs) A := by
  induction A using O.wf.induction with
  | h A ih =>
      unfold cand
      rw [evalCandSel_eq, candSel_eq, List.any_eq_true]
      constructor
      · rintro ⟨D, hDi, hD⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hD
        obtain ⟨hmem, hall⟩ := hD
        have hmax : StrictMaxPos O D A := by
          refine ⟨hmem, fun L hL hne => ?_⟩
          have := hall L hL
          rw [dite_eq_right hne] at this
          by_contra hlt
          simp [hlt] at this
        have hDun : D ∈ unselectedInstances selO cs := by
          simp only [indexOfSyntacticCover, List.mem_flatMap, List.mem_filter, Bool.not_eq_true',
            List.mem_map] at hDi
          obtain ⟨C, ⟨hC, hnsel⟩, L, _, rfl⟩ := hDi
          exact ⟨C, hC, hnsel, project L.1 A, rfl⟩
        refine ⟨D, hDun, not_false, hmax, fun L hL hne => ?_⟩
        have h := hall L hL
        rw [dite_eq_right hne, dite_eq_left (hmax.2 L hL hne)] at h
        have hih := ih L.atom (hmax.2 L hL hne)
        unfold cand at hih
        unfold GLit.holds
        split_ifs at h ⊢ with hp
        · simp only [Bool.not_eq_true'] at h; rw [← hih]; simp [h]
        · rw [← hih]; simp [h]
      · rintro ⟨D, ⟨C, hC, hnsel, θ, rfl⟩, _, hmax, hall⟩
        obtain ⟨L, hL, heq⟩ := List.mem_map.mp hmax.1
        change (GLit.mk (plug θ L.1) L.2) = ⟨A, true⟩ at heq
        obtain ⟨hA, hpos⟩ := GLit.mk.inj heq
        subst A
        have huniq : instClause (project L.1 (plug θ L.1)) C = instClause θ C :=
          instClause_unique C L (syntacticCoversB_sound hcov C hC hnsel L hL hpos) _ θ
            (plug_congr _ _ _ fun v hv => project_plug L.1 θ v hv)
        refine ⟨instClause θ C, ?_, ?_⟩
        · simp only [indexOfSyntacticCover, List.mem_flatMap, List.mem_filter, Bool.not_eq_true',
            List.mem_map]
          exact ⟨C, ⟨hC, hnsel⟩, L, ⟨hL, hpos⟩, huniq⟩
        · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
          refine ⟨hmax.1, fun M hM => ?_⟩
          by_cases hne : M = ⟨plug θ L.1, true⟩
          · rw [dite_eq_left hne]
          · rw [dite_eq_right hne, dite_eq_left (hmax.2 M hM hne)]
            have h := hall M hM hne
            have hih := ih M.atom (hmax.2 M hM hne)
            unfold cand at hih
            unfold GLit.holds at h
            split_ifs at h ⊢ with hp
            · rw [← hih] at h; simpa using h
            · rw [← hih] at h; simpa using h

/-- **Model Soundness of Covering Ordered Resolution (`cand_models_of_closed_noSel`)**:
    Whenever `N` is consistent (`[] ∉ N`) and closed under ordered resolution + positive
    factoring (standard saturation condition: every eligible inference has a conclusion satisfied
    whenever strictly smaller clauses of `N` are satisfied — proved via minimal-counterexample
    induction along the multiset clause order), `cand O N` is a model of `N`.
    Here stated directly in the form of a minimal counterexample on `TreeOrder`. -/
def LitOrder (O : TreeOrder) (L M : GLit) : Prop :=
  O.lt L.atom M.atom ∨ (L.atom = M.atom ∧ L.pos = true ∧ M.pos = false)

theorem litOrder_irrefl (O : TreeOrder) (L : GLit) : ¬ LitOrder O L L := by
  rintro (h | ⟨_, hp, hnp⟩)
  · exact O.irrefl _ h
  · rw [hp] at hnp; exact Bool.noConfusion hnp

theorem litOrder_trans (O : TreeOrder) {L M K : GLit}
    (h1 : LitOrder O L M) (h2 : LitOrder O M K) : LitOrder O L K := by
  rcases h1 with h1 | ⟨he1, hp1, hn1⟩
  · rcases h2 with h2 | ⟨he2, _, _⟩
    · exact Or.inl (O.trans h1 h2)
    · exact Or.inl (he2 ▸ h1)
  · rcases h2 with h2 | ⟨he2, hp2, _⟩
    · exact Or.inl (he1.symm ▸ h2)
    · rw [hn1] at hp2; exact Bool.noConfusion hp2

@[instance_reducible] def litPreorder (O : TreeOrder) : Preorder GLit where
  le L M := L = M ∨ LitOrder O L M
  lt L M := LitOrder O L M
  le_refl _ := Or.inl rfl
  le_trans a b c h1 h2 := by
    rcases h1 with rfl | h1
    · exact h2
    · rcases h2 with rfl | h2
      · exact Or.inr h1
      · exact Or.inr (litOrder_trans O h1 h2)
  lt_iff_le_not_ge a b := by
    constructor
    · intro h
      refine ⟨Or.inr h, ?_⟩
      rintro (rfl | hba)
      · exact litOrder_irrefl O _ h
      · exact litOrder_irrefl O _ (litOrder_trans O h hba)
    · rintro ⟨rfl | h, hnot⟩
      · exact absurd (Or.inl rfl) hnot
      · exact h

def ClauseOrder (O : TreeOrder) (C D : GClause) : Prop :=
  @Multiset.IsDershowitzMannaLT GLit (litPreorder O) (C : Multiset GLit) (D : Multiset GLit)

def IsMaxLit (O : TreeOrder) (L : GLit) (C : GClause) : Prop :=
  L ∈ C ∧ ∀ K ∈ C, ¬ LitOrder O L K

/-- Ground ordered resolution + factoring closure (sufficient for Bachmair–Ganzinger model
    construction, without requiring a separate finite-initial-segment assumption). -/
def GroundOrdResSat (O : TreeOrder) (N : Set GClause) : Prop :=
  ([] ∉ N) ∧
  (∀ C ∈ N, ∀ D ∈ N, ∀ A : Tree,
    IsMaxLit O ⟨A, true⟩ C → IsMaxLit O ⟨A, false⟩ D →
    ∀ I : Tree → Prop,
      (∀ F ∈ N, ClauseOrder O F D → GClause.holds I F) →
      GClause.holds I ((C.filter (· ≠ ⟨A, true⟩)) ++ (D.filter (· ≠ ⟨A, false⟩)))) ∧
  (∀ C ∈ N, ∀ A : Tree,
    2 ≤ C.count ⟨A, true⟩ → IsMaxLit O ⟨A, true⟩ C →
    ∀ I : Tree → Prop,
      (∀ F ∈ N, ClauseOrder O F C → GClause.holds I F) →
      GClause.holds I (C.erase ⟨A, true⟩))

theorem litOrder_wf (O : TreeOrder) : WellFounded (LitOrder O) := by
  have hsub : Subrelation (LitOrder O)
      (Prod.Lex O.lt (fun a b : Bool => a = true ∧ b = false) |> fun r x y => r (x.atom, x.pos) (y.atom, y.pos)) := by
    intro a b h
    rcases h with hlt | ⟨heq, hp, hnp⟩
    · exact Prod.Lex.left _ _ hlt
    · rw [heq]; exact Prod.Lex.right _ ⟨hp, hnp⟩
  refine Subrelation.wf hsub (InvImage.wf _ (WellFounded.prod_lex O.wf ?_))
  refine ⟨fun b => ?_⟩
  cases b with
  | true => exact Acc.intro true fun y hy => by cases hy.2
  | false =>
      exact Acc.intro false fun y hy => by
        rcases hy with ⟨rfl, _⟩
        exact Acc.intro true fun z hz => by cases hz.2

theorem clauseOrder_wf (O : TreeOrder) : WellFounded (ClauseOrder O) := by
  let _ : Preorder GLit := litPreorder O
  have _ : WellFoundedLT GLit := ⟨(litOrder_wf O).apply⟩
  exact InvImage.wf (fun C : GClause => (C : Multiset GLit)) Multiset.wellFounded_isDershowitzMannaLT

/-- Every nonempty ground clause has a maximal literal under `LitOrder O`. -/
theorem exists_maxLit (O : TreeOrder) : ∀ C : GClause, C ≠ [] → ∃ L, IsMaxLit O L C
  | [], h => absurd rfl h
  | [L], _ => ⟨L, by simp, fun K hK => by rw [List.mem_singleton.mp hK]; exact litOrder_irrefl O _⟩
  | L :: M :: rest, _ => by
      obtain ⟨K, hKmem, hKmax⟩ := exists_maxLit O (M :: rest) (List.cons_ne_nil _ _)
      by_cases hLK : LitOrder O K L
      · refine ⟨L, by simp, fun X hX => ?_⟩
        rcases List.mem_cons.mp hX with rfl | hX'
        · exact litOrder_irrefl O _
        · intro hLX; exact hKmax X hX' (litOrder_trans O hLK hLX)
      · refine ⟨K, List.mem_cons_of_mem L hKmem, fun X hX => ?_⟩
        rcases List.mem_cons.mp hX with rfl | hX'
        · exact hLK
        · exact hKmax X hX'

/-- **Bachmair–Ganzinger Model Construction Theorem (`cand_models_of_saturated`)**:
    On any `GroundOrdResSat O N` (with no finite-initial-segment / KBO restriction),
    the candidate model `cand O N` satisfies every clause in `N`. -/
theorem cand_models_of_saturated (O : TreeOrder) {N : Set GClause}
    (hsat : GroundOrdResSat O N) : ∀ C ∈ N, C.holds (cand O N) := by
  intro C
  induction C using (clauseOrder_wf O).induction with
  | h C ih =>
      intro hCN
      by_contra hfalse
      have hne : C ≠ [] := fun h0 => hsat.1 (h0 ▸ hCN)
      obtain ⟨M, hMmem, hMmax⟩ := exists_maxLit O C hne
      cases hMpos : M.pos with
      | false =>
          -- Maximal literal is negative `⟨A, false⟩`: since `C` is false in `cand`, `cand O N M.atom` is true.
          have hMfalse : ¬ M.holds (cand O N) := fun h => hfalse ⟨M, hMmem, h⟩
          simp only [GLit.holds, hMpos, Bool.false_eq_true, ite_false, not_not] at hMfalse
          -- So some clause `D ∈ N` produced `M.atom` (strictly maximal positive `⟨M.atom, true⟩`).
          obtain ⟨D, hDN, _, hDmax, hDother⟩ := (candSel_eq O (fun _ => False) N M.atom).mp hMfalse
          -- Resolve `D` and `C` on `M.atom`:
          have hDmaxLit : IsMaxLit O ⟨M.atom, true⟩ D := by
            refine ⟨hDmax.1, fun K hK hlt => ?_⟩
            by_cases hKM : K = ⟨M.atom, true⟩
            · subst hKM; exact litOrder_irrefl O _ hlt
            · have hKlt := hDmax.2 K hK hKM
              exact litOrder_irrefl O _ (litOrder_trans O hlt (Or.inl hKlt))
          have hM_eq : M = ⟨M.atom, false⟩ := by cases M; simp_all
          have hCmaxLit : IsMaxLit O ⟨M.atom, false⟩ C := hM_eq ▸ ⟨hMmem, hMmax⟩
          have hres := hsat.2.1 D hDN C hCN M.atom hDmaxLit hCmaxLit (cand O N)
            (fun F hFN hFlt => ih F hFlt hFN)
          obtain ⟨L, hLmem, hLholds⟩ := hres
          simp only [List.mem_append, List.mem_filter, decide_eq_true_eq, ne_eq] at hLmem
          rcases hLmem with ⟨hLD, hLne⟩ | ⟨hLC, _⟩
          · exact hDother L hLD hLne hLholds
          · exact hfalse ⟨L, hLC, hLholds⟩
      | true =>
          -- Maximal literal is positive `⟨A, true⟩`:
          have hM_eq : M = ⟨M.atom, true⟩ := by cases M; simp_all
          -- Check if `M` is strictly maximal (count 1) or repeated (count ≥ 2 → factoring)
          by_cases hcnt : 2 ≤ C.count ⟨M.atom, true⟩
          · -- Positive factoring produces `C.erase M`, which is false in `cand` — contradiction.
            have hfac := hsat.2.2 C hCN M.atom hcnt (hM_eq ▸ ⟨hMmem, hMmax⟩) (cand O N)
              (fun F hFN hFlt => ih F hFlt hFN)
            obtain ⟨L, hLmem, hLholds⟩ := hfac
            exact hfalse ⟨L, List.mem_of_mem_erase hLmem, hLholds⟩
          · -- Count is 1, so `⟨M.atom, true⟩` is strictly maximal positive in `C`.
            -- Wait: could `⟨M.atom, false⟩ ∈ C`? No, because `⟨M.atom, true⟩ < ⟨M.atom, false⟩`.
            -- Could another `K ∈ C` have `K.atom = M.atom`?
            have hstrict : StrictMaxPos O C M.atom := by
              refine ⟨hM_eq ▸ hMmem, fun K hK hKne => ?_⟩
              rcases O.trich K.atom M.atom with hlt | heq | hgt
              · exact hlt
              · cases hKp : K.pos with
                | false =>
                    have : LitOrder O M K := Or.inr ⟨heq.symm, hMpos, hKp⟩
                    exact absurd this (hMmax K hK)
                | true =>
                    have hKe : K = ⟨M.atom, true⟩ := by
                      cases K with
                      | mk Ka Kp =>
                          simp only at heq hKp
                          subst heq; subst hKp; rfl
                    exact absurd hKe hKne
              · exact absurd (Or.inl hgt) (hMmax K hK)
            -- Since all other literals of `C` are false in `cand`, `C` PRODUCES `M.atom`.
            have hprod : cand O N M.atom := by
              unfold cand
              rw [candSel_eq]
              exact ⟨C, hCN, not_false, hstrict, fun L hL _ hLh => hfalse ⟨L, hL, hLh⟩⟩
            exact hfalse ⟨M, hMmem, by simp [GLit.holds, hMpos, hprod]⟩

/-- **Combined Positive Theorem (`syntacticCovering_decides_model`)**:
    If `cs` passes the decidable syntactic check `syntacticCoversB (fun _ => false) cs = true`
    and its ground closure is `GroundOrdResSat O`, then the executable function
    `evalCandSel O (fun _ => false) cs` decides a model of every clause in `cs` —
    even under infinite-initial-segment LPO. -/
theorem syntacticCovering_decides_model (O : TreeOrder) [DecidableRel O.lt]
    (cs : List OClause) (hcov : syntacticCoversB (fun _ => false) cs = true)
    (hsat : GroundOrdResSat O (instances cs)) :
    ∀ C ∈ cs, ∀ θ : ℕ → Tree,
      (instClause θ C).holds (fun A => evalCandSel O (fun _ => false) cs A = true) := by
  have hun : unselectedInstances (fun _ => false) cs = instances cs := by
    ext D; simp [unselectedInstances, instances]
  intro C hC θ
  have hmod := cand_models_of_saturated O hsat (instClause θ C) ⟨C, hC, θ, rfl⟩
  obtain ⟨L, hL, hLh⟩ := hmod
  refine ⟨L, hL, ?_⟩
  have hiff := evalCandSel_iff O (fun _ => false) cs hcov L.atom
  rw [hun] at hiff
  unfold GLit.holds at hLh ⊢
  split_ifs at hLh ⊢ <;> simpa [hiff] using hLh

end CoveringOrdRes

/-! ==========================================================================
    Section 3: Part 2 — lhs-covering conditional superposition under LPO
    ========================================================================== -/

section CoveringSuperposition

/-- A computable well-founded simplification order on `Tree` (works for LPO and KBO alike,
    with no finite-initial-segment restriction). -/
structure SimpTreeOrder extends TreeOrder where
  subterm_left : ∀ a b, lt a (.pair a b)
  subterm_right : ∀ a b, lt b (.pair a b)
  mono_left : ∀ {a a' b}, lt a a' → lt (.pair a b) (.pair a' b)
  mono_right : ∀ {a b b'}, lt b b' → lt (.pair a b) (.pair a b')

/-- A conditional oriented rewrite rule `conds ⇒ lhs → rhs` where `conds` is a list of
    equational side-conditions `(s, t, neg)` (meaning `s = t` if `neg = false`, `s ≠ t` if
    `neg = true`, so the rule fires when all side-conditions hold). -/
structure CondEqRule where
  lhs : Pattern
  rhs : Pattern
  conds : List (Pattern × Pattern × Bool)
  deriving DecidableEq, Repr

/-- **Decidable syntactic LHS-covering check**: every variable in `rhs` and in every side
    condition occurs in `lhs`. -/
def condRuleCoversB (r : CondEqRule) : Bool :=
  (patVars r.rhs).all (fun v => occurs v r.lhs) &&
  r.conds.all fun c =>
    (patVars c.1).all (fun v => occurs v r.lhs) &&
    (patVars c.2.1).all (fun v => occurs v r.lhs)

def condRulesCoverB (rs : List CondEqRule) : Bool :=
  rs.all condRuleCoversB

/-- Certified normal-form motive `{v : Tree // v = t ∨ O.lt v t}` enabling direct well-founded
    recursion under any computable simplification order `O` (including LPO). -/
abbrev NFMotive (O : SimpTreeOrder) (t : Tree) := {v : Tree // v = t ∨ O.lt v t}

theorem le_trans_lt (O : SimpTreeOrder) {a b c : Tree}
    (hab : a = b ∨ O.lt a b) (hbc : b = c ∨ O.lt b c) : a = c ∨ O.lt a c := by
  rcases hab with rfl | h1
  · exact hbc
  · rcases hbc with rfl | h2
    · exact Or.inr h1
    · exact Or.inr (O.trans h1 h2)

theorem lt_of_lt_le (O : SimpTreeOrder) {a b c : Tree}
    (hab : O.lt a b) (hbc : b = c ∨ O.lt b c) : O.lt a c := by
  rcases hbc with rfl | h2
  · exact hab
  · exact O.trans hab h2

theorem pair_le_of_le (O : SimpTreeOrder) {a a' b b' : Tree}
    (ha : a' = a ∨ O.lt a' a) (hb : b' = b ∨ O.lt b' b) :
    Tree.pair a' b' = Tree.pair a b ∨ O.lt (Tree.pair a' b') (Tree.pair a b) := by
  rcases ha with rfl | h1
  · rcases hb with rfl | h2
    · exact Or.inl rfl
    · exact Or.inr (O.mono_right h2)
  · rcases hb with rfl | h2
    · exact Or.inr (O.mono_left h1)
    · exact Or.inr (O.trans (O.mono_left h1) (O.mono_right h2))

/-- Evaluate a list of conditional rules at a candidate root `u ≤ t`, returning the first
    firing reduct `v < u` (if any). -/
def tryCondRules (O : SimpTreeOrder) [DecidableRel O.lt]
    (t u : Tree) (hut : u = t ∨ O.lt u t)
    (rec : ∀ s, O.lt s t → NFMotive O s) :
    List CondEqRule → Option {v : Tree // O.lt v u}
  | [] => none
  | r :: rs =>
      if matchPat r.lhs u then
        let θ := project r.lhs u
        let rhsG := plug θ r.rhs
        if hlt : O.lt rhsG u then
          let condsOK : Bool := r.conds.all fun c =>
            let sG := plug θ c.1
            let tG := plug θ c.2.1
            if hs : O.lt sG u then
              if ht : O.lt tG u then
                let ns := (rec sG (lt_of_lt_le O hs hut)).1
                let nt := (rec tG (lt_of_lt_le O ht hut)).1
                if c.2.2 then ns != nt else ns == nt
              else false
            else false
          if condsOK then some ⟨rhsG, hlt⟩
          else tryCondRules O t u hut rec rs
        else tryCondRules O t u hut rec rs
      else tryCondRules O t u hut rec rs

/-- **Certified Executable Conditional-Superposition Evaluator `evalCondNF`** (under any
    computable simplification order `O`, including LPO with infinite initial segments). -/
def evalCondNFS (O : SimpTreeOrder) [DecidableRel O.lt] (rs : List CondEqRule) (t : Tree) :
    NFMotive O t :=
  O.wf.fix (fun t rec =>
    let stepPair : NFMotive O t :=
      match t with
      | .leaf n => ⟨.leaf n, Or.inl rfl⟩
      | .pair a b =>
          let ra := rec a (O.subterm_left a b)
          let rb := rec b (O.subterm_right a b)
          ⟨.pair ra.1 rb.1, pair_le_of_le O ra.2 rb.2⟩
    match tryCondRules O t stepPair.1 stepPair.2 rec rs with
    | some ⟨v, hv⟩ =>
        let rv := rec v (lt_of_lt_le O hv stepPair.2)
        ⟨rv.1, le_trans_lt O rv.2 (Or.inr (lt_of_lt_le O hv stepPair.2))⟩
    | none => stepPair) t

def evalCondNF (O : SimpTreeOrder) [DecidableRel O.lt] (rs : List CondEqRule) (t : Tree) : Tree :=
  (evalCondNFS O rs t).1

/-- Candidate equality decision procedure `eqCand O rs s t := (evalCondNF O rs s == evalCondNF O rs t)`. -/
def eqCand (O : SimpTreeOrder) [DecidableRel O.lt] (rs : List CondEqRule) (s t : Tree) : Bool :=
  evalCondNF O rs s == evalCondNF O rs t

theorem evalCondNF_le (O : SimpTreeOrder) [DecidableRel O.lt] (rs : List CondEqRule) (t : Tree) :
    evalCondNF O rs t = t ∨ O.lt (evalCondNF O rs t) t :=
  (evalCondNFS O rs t).2

theorem eqCand_refl (O : SimpTreeOrder) [DecidableRel O.lt] (rs : List CondEqRule) (t : Tree) :
    eqCand O rs t t = true := by
  simp [eqCand]

theorem eqCand_symm (O : SimpTreeOrder) [DecidableRel O.lt] (rs : List CondEqRule) (s t : Tree) :
    eqCand O rs s t = eqCand O rs t s := by
  simp [eqCand, eq_comm]

theorem eqCand_trans (O : SimpTreeOrder) [DecidableRel O.lt] (rs : List CondEqRule)
    {a b c : Tree} (h1 : eqCand O rs a b = true) (h2 : eqCand O rs b c = true) :
    eqCand O rs a c = true := by
  simp only [eqCand, beq_iff_eq] at h1 h2 ⊢
  exact h1.trans h2

/-! ### Kernel-checked examples under an Infinite-Initial-Segment LPO. -/

/-- **Infinite-initial-segment LPO** on `Tree`:
    - `leaf 0` is minimal (precedence 0);
    - `pair` has precedence 1 (so `s^n(0) := pair (leaf 0) (s^{n-1}(0))` forms an infinite chain
      strictly BELOW `leaf 1`);
    - `leaf (n+1)` has precedence `n + 2`, so `leaf 1 > pair^k(leaf 0)` for every `k : ℕ`. -/
def treeSize : Tree → ℕ
  | .leaf _ => 1
  | .pair a b => 1 + treeSize a + treeSize b

theorem treeSize_pos (t : Tree) : 0 < treeSize t := by
  cases t <;> simp [treeSize]

def infPrec : ℕ → ℕ
  | 0 => 0
  | n + 1 => n + 2

def infLpoGt : Tree → Tree → Bool
  | .leaf n, .leaf m => decide (infPrec m < infPrec n)
  | .leaf n, .pair a b => decide (1 < infPrec n) && infLpoGt (.leaf n) a && infLpoGt (.leaf n) b
  | .pair a b, .leaf m =>
      (a == .leaf m || infLpoGt a (.leaf m)) ||
      (b == .leaf m || infLpoGt b (.leaf m)) ||
      decide (infPrec m < 1)
  | .pair a b, .pair c d =>
      (a == .pair c d || infLpoGt a (.pair c d)) ||
      (b == .pair c d || infLpoGt b (.pair c d)) ||
      ((infLpoGt a c || (a == c && infLpoGt b d)) &&
       infLpoGt (.pair a b) c && infLpoGt (.pair a b) d)
termination_by s t => (treeSize s, treeSize t)
decreasing_by
  all_goals simp only [treeSize]; first | exact Prod.Lex.right _ (by omega) | exact Prod.Lex.left _ _ (by omega)

/-- The infinite tower `s^n(0)` below `leaf 1`. -/
def tower : ℕ → Tree
  | 0 => .leaf 0
  | n + 1 => .pair (.leaf 0) (tower n)

/-- Witness that `leaf 1` sits strictly above every `tower n` (infinite initial segment). -/
theorem leaf1_gt_all_towers : ∀ n : ℕ, infLpoGt (.leaf 1) (tower n) = true
  | 0 => by simp [tower, infLpoGt, infPrec]
  | n + 1 => by
      have ih := leaf1_gt_all_towers n
      unfold tower infLpoGt
      have h0 : infLpoGt (.leaf 1) (.leaf 0) = true := by simp [infLpoGt, infPrec]
      simp [infPrec, h0, ih]

/-- Concrete positive syntactic-covering check for `Even`:
    `[Even(0)+]`, `[Even(x)-, Even(s(s(x)))+]` — passes `syntacticCoversB` by `decide`. -/
def evenCoveringClauses : List OClause :=
  [ [(.leaf 0, true)],
    [(.var 0, false), (.pair (.leaf 0) (.pair (.leaf 0) (.var 0)), true)] ]

theorem ctrl_even_syntacticCovers :
    syntacticCoversB (fun _ => false) evenCoveringClauses = true := by decide

/-- Negative control: Q1-style clause `ev(t, e) ≉ 1 ∨ Sep(e)` fails `syntacticCoversB`.
    (`var 0 = t` is missing from positive literal `var 1 = e`) -/
def q1NonCoveringClauses : List OClause :=
  [ [(.pair (.var 0) (.var 1), false), (.var 1, true)] ]

theorem ctrl_q1_fails_syntacticCovers :
    syntacticCoversB (fun _ => false) q1NonCoveringClauses = false := by decide

/-- Negative selection control: selecting the negative literal in `q1NonCoveringClauses`
    makes `syntacticCoversB` pass. This does not establish selected saturation. -/
def selectNonCovering (C : OClause) : Bool :=
  !clauseCoversB C && C.any (fun L => !L.2)

theorem ctrl_q1_passes_with_negSelection :
    syntacticCoversB selectNonCovering q1NonCoveringClauses = true := by decide

/-- Positive LHS-covering conditional rule control (`a ≠ b ⇒ d → c` and `c → a`):
    passes `condRulesCoverB` by `decide`. -/
def exampleCondRules : List CondEqRule :=
  [ ⟨.leaf 3, .leaf 2, [(.leaf 0, .leaf 1, true)]⟩,
    ⟨.leaf 2, .leaf 0, []⟩ ]

theorem ctrl_exampleCondRules_cover : condRulesCoverB exampleCondRules = true := by decide

/-- Negative LHS-covering control: a conditional rule with an uncovered variable `var 0`
    in its side condition fails `condRulesCoverB`. -/
def badCondRule : CondEqRule :=
  ⟨.leaf 3, .leaf 2, [(.pair (.var 0) (.leaf 1), .leaf 0, true)]⟩

theorem ctrl_badCondRule_fails_cover : condRuleCoversB badCondRule = false := by decide

/-! ### Complete Kernel-Verified Infinite-Initial-Segment `SimpTreeOrder` and `evalCondNF` Soundness -/

/-- Unfolding equation for `evalCondNFS`. -/
theorem evalCondNFS_eq (O : SimpTreeOrder) [DecidableRel O.lt] (rs : List CondEqRule) (t : Tree) :
    evalCondNFS O rs t =
      (let stepPair : NFMotive O t :=
         match t with
         | .leaf n => ⟨.leaf n, Or.inl rfl⟩
         | .pair a b =>
             let ra := evalCondNFS O rs a
             let rb := evalCondNFS O rs b
             ⟨.pair ra.1 rb.1, pair_le_of_le O ra.2 rb.2⟩
       match tryCondRules O t stepPair.1 stepPair.2 (fun s _ => evalCondNFS O rs s) rs with
       | some ⟨v, hv⟩ =>
           let rv := evalCondNFS O rs v
           ⟨rv.1, le_trans_lt O rv.2 (Or.inr (lt_of_lt_le O hv stepPair.2))⟩
       | none => stepPair) := by
  unfold evalCondNFS
  rw [WellFounded.fix_eq]
  cases t <;> rfl

/-- **Conditional-Rule Soundness at Normal Forms (`tryCondRules_none_blocks_rule`)**:
    Whenever `tryCondRules` returns `none` at a ground term `u ≤ t` scanning `rsScan` under
    global evaluator `evalCondNFS O rsAll`, no rule `r ∈ rsScan` whose LHS matches `u` with
    strictly smaller RHS and strictly smaller side-condition terms can have all its
    side-conditions satisfied under `eqCand O rsAll`. -/
theorem tryCondRules_none_blocks_rule (O : SimpTreeOrder) [DecidableRel O.lt]
    (rsAll : List CondEqRule) : ∀ (rsScan : List CondEqRule) (t u : Tree) (hut : u = t ∨ O.lt u t),
    tryCondRules O t u hut (fun s _ => evalCondNFS O rsAll s) rsScan = none →
    ∀ r ∈ rsScan,
      matchPat r.lhs u = true →
      O.lt (plug (project r.lhs u) r.rhs) u →
      (∀ c ∈ r.conds, O.lt (plug (project r.lhs u) c.1) u ∧ O.lt (plug (project r.lhs u) c.2.1) u) →
      ∃ c ∈ r.conds,
        (if c.2.2 then eqCand O rsAll (plug (project r.lhs u) c.1) (plug (project r.lhs u) c.2.1) = true
         else eqCand O rsAll (plug (project r.lhs u) c.1) (plug (project r.lhs u) c.2.1) = false)
  | [], _, _, _, _, r, hr, _, _, _ => by cases hr
  | r0 :: rs', t, u, hut, hnone, r, hr, hmatch, hrhs, hconds => by
      simp only [List.mem_cons] at hr
      unfold tryCondRules at hnone
      rcases hr with rfl | hr'
      · simp only [hmatch, ite_true, dite_eq_left hrhs] at hnone
        split at hnone
        · cases hnone
        · rename_i hfail
          simp only [List.all_eq_true, not_forall] at hfail
          obtain ⟨c, hc, hcf⟩ := hfail
          obtain ⟨hs, ht⟩ := hconds c hc
          simp only [dite_eq_left hs, dite_eq_left ht] at hcf
          refine ⟨c, hc, ?_⟩
          unfold eqCand evalCondNF
          cases hneg : c.2.2 with
          | true =>
              simp only [hneg, ite_true, bne_iff_ne, ne_eq, not_not] at hcf ⊢
              simp [hcf]
          | false =>
              simp only [hneg, Bool.false_eq_true, ite_false, beq_iff_eq] at hcf ⊢
              simp [hcf]
      · apply tryCondRules_none_blocks_rule O rsAll rs' t u hut _ r hr' hmatch hrhs hconds
        by_cases hm0 : matchPat r0.lhs u = true
        · simp only [hm0, ite_true] at hnone
          by_cases hlt0 : O.lt (plug (project r0.lhs u) r0.rhs) u
          · simp only [dite_eq_left hlt0] at hnone
            split at hnone
            · cases hnone
            · exact hnone
          · simpa only [dite_eq_right hlt0] using hnone
        · simpa only [hm0, Bool.false_eq_true, ite_false] using hnone

/-- High-leaf weight: `leaf 0` has weight 0, `leaf (n+1)` has weight `n+1`.
    Thus every `tower n` has `highWeight (tower n) = 0 < 1 = highWeight (leaf 1)`. -/
def highWeight : Tree → ℕ
  | .leaf 0 => 0
  | .leaf (n + 1) => n + 1
  | .pair a b => highWeight a + highWeight b

/-- Size-guarded lexicographic tie-breaker on `Tree` (total, strict, well-founded on equal sizes,
    and strictly monotone in both arguments of `pair` when sizes match). -/
def sizeLex : Tree → Tree → Bool
  | .leaf n, .leaf m => decide (n < m)
  | .leaf _, .pair _ _ => true
  | .pair _ _, .leaf _ => false
  | .pair a b, .pair c d =>
      decide (treeSize a < treeSize c) ||
      (decide (treeSize a = treeSize c) && (sizeLex a c || (a == c && sizeLex b d)))

theorem sizeLex_irrefl : ∀ t : Tree, sizeLex t t = false
  | .leaf n => by simp [sizeLex]
  | .pair a b => by simp [sizeLex, sizeLex_irrefl a, sizeLex_irrefl b]

theorem sizeLex_trans : ∀ {a b c : Tree}, sizeLex a b = true → sizeLex b c = true → sizeLex a c = true
  | .leaf _, .leaf _, .leaf _, h1, h2 => by
      simp only [sizeLex, decide_eq_true_eq] at h1 h2 ⊢; omega
  | .leaf _, .leaf _, .pair _ _, _, _ => by simp [sizeLex]
  | .leaf _, .pair _ _, .leaf _, _, h2 => by simp [sizeLex] at h2
  | .leaf _, .pair _ _, .pair _ _, _, _ => by simp [sizeLex]
  | .pair _ _, .leaf _, _, h1, _ => by simp [sizeLex] at h1
  | .pair _ _, .pair _ _, .leaf _, _, h2 => by simp [sizeLex] at h2
  | .pair a1 a2, .pair b1 b2, .pair c1 c2, h1, h2 => by
      simp only [sizeLex, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1 h2 ⊢
      rcases h1 with hlt1 | ⟨heq1, hlex1 | ⟨rfl, hlex2⟩⟩ <;>
        rcases h2 with hlt2 | ⟨heq2, hlex3 | ⟨rfl, hlex4⟩⟩
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)
      · exact Or.inr ⟨heq1.trans heq2, Or.inl (sizeLex_trans hlex1 hlex3)⟩
      · exact Or.inr ⟨heq1.trans heq2, Or.inl hlex1⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨heq1.trans heq2, Or.inl hlex3⟩
      · exact Or.inr ⟨heq1.trans heq2, Or.inr ⟨rfl, sizeLex_trans hlex2 hlex4⟩⟩

theorem sizeLex_trich : ∀ a b : Tree, sizeLex a b = true ∨ a = b ∨ sizeLex b a = true
  | .leaf n, .leaf m => by
      rcases lt_trichotomy n m with h | rfl | h
      · exact Or.inl (by simp [sizeLex, h])
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (by simp [sizeLex, h]))
  | .leaf _, .pair _ _ => Or.inl (by simp [sizeLex])
  | .pair _ _, .leaf _ => Or.inr (Or.inr (by simp [sizeLex]))
  | .pair a1 a2, .pair b1 b2 => by
      rcases lt_trichotomy (treeSize a1) (treeSize b1) with hs | hs | hs
      · exact Or.inl (by simp [sizeLex, hs])
      · rcases sizeLex_trich a1 b1 with h1 | rfl | h1
        · exact Or.inl (by simp [sizeLex, hs, h1])
        · rcases sizeLex_trich a2 b2 with h2 | rfl | h2
          · exact Or.inl (by simp [sizeLex, h2])
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (by simp [sizeLex, h2]))
        · exact Or.inr (Or.inr (by simp [sizeLex, hs.symm, h1]))
      · exact Or.inr (Or.inr (by simp [sizeLex, hs]))

/-- Well-foundedness of `sizeLex` restricted to trees of equal `treeSize` (proved by strong
    induction on `treeSize`, giving a full infinite-initial-segment `SimpTreeOrder`). -/
theorem sizeLex_eqSize_wf : ∀ n : ℕ, ∀ t : Tree, treeSize t ≤ n →
    Acc (fun x y => treeSize x = treeSize y ∧ sizeLex x y = true) t := by
  intro n
  induction n with
  | zero =>
      intro t ht
      have := treeSize_pos t
      omega
  | succ n ih =>
      intro t ht
      cases t with
      | leaf k =>
          induction k using Nat.strong_induction_on with
          | ind k ihk =>
              refine Acc.intro (Tree.leaf k) fun x hx => ?_
              cases x with
              | pair a b =>
                  have ha := treeSize_pos a; have hb := treeSize_pos b
                  simp [treeSize] at hx; omega
              | leaf j =>
                  simp only [sizeLex, decide_eq_true_eq] at hx
                  exact ihk j hx.2 (by simp [treeSize])
      | pair a b =>
          have hsum_ab : treeSize a + treeSize b ≤ n := by
            simp only [treeSize] at ht; omega
          have haux : ∀ s : ℕ, s ≤ n → ∀ a' b' : Tree, treeSize a' = s → treeSize a' + treeSize b' ≤ n →
              Acc (fun x y => treeSize x = treeSize y ∧ sizeLex x y = true) (.pair a' b') := by
            intro s
            induction s using Nat.strong_induction_on with
            | ind s ihs =>
                intro hs a' b' hsa' hsum
                have haAcc : Acc (fun x y => treeSize x = treeSize y ∧ sizeLex x y = true) a' :=
                  ih a' (by omega)
                revert b'
                induction haAcc with
                | intro a' _ iha =>
                    intro b' hsum
                    have hbAcc : Acc (fun x y => treeSize x = treeSize y ∧ sizeLex x y = true) b' :=
                      ih b' (by omega)
                    induction hbAcc with
                    | intro b' _ ihb =>
                        refine Acc.intro (Tree.pair a' b') fun x hx => ?_
                        cases x with
                        | leaf _ =>
                            have := treeSize_pos a'; have := treeSize_pos b'
                            simp only [treeSize] at hx; omega
                        | pair x1 x2 =>
                            obtain ⟨hsz, hlex⟩ := hx
                            simp only [treeSize] at hsz
                            simp only [sizeLex, Bool.or_eq_true, Bool.and_eq_true,
                              decide_eq_true_eq, beq_iff_eq] at hlex
                            rcases hlex with hlt1 | ⟨heq1, hlex1 | ⟨rfl, hlex2⟩⟩
                            · exact ihs (treeSize x1) (by omega) (by omega) x1 x2 rfl (by omega)
                            · exact iha x1 ⟨heq1, hlex1⟩ (heq1.trans hsa') x2 (by omega)
                            · exact ihb x2 ⟨by omega, hlex2⟩ (by omega)
          exact haux (treeSize a) (by omega) a b rfl hsum_ab

/-- Concrete total computable `SimpTreeOrder` with an **infinite initial segment** (`tower n < leaf 1`
    for all `n : ℕ`), directly demonstrating `evalCondNF` beyond positive-weight KBO. -/
def infSimpLt (a b : Tree) : Prop :=
  highWeight a < highWeight b ∨
  (highWeight a = highWeight b ∧
    (treeSize a < treeSize b ∨
      (treeSize a = treeSize b ∧ sizeLex a b = true)))

instance : DecidableRel infSimpLt := fun a b => by
  unfold infSimpLt; infer_instance

theorem infSimpLt_wf : WellFounded infSimpLt := by
  let r3 : Tree → Tree → Prop := fun x y => treeSize x = treeSize y ∧ sizeLex x y = true
  have hr3 : WellFounded r3 := ⟨fun t => sizeLex_eqSize_wf (treeSize t) t le_rfl⟩
  let r2 : (ℕ × Tree) → (ℕ × Tree) → Prop := Prod.Lex (· < ·) r3
  have hr2 : WellFounded r2 := WellFounded.prod_lex Nat.lt_wfRel.wf hr3
  let r1 : (ℕ × ℕ × Tree) → (ℕ × ℕ × Tree) → Prop := Prod.Lex (· < ·) r2
  have hr1 : WellFounded r1 := WellFounded.prod_lex Nat.lt_wfRel.wf hr2
  have hsub : Subrelation infSimpLt (InvImage r1 fun t => (highWeight t, treeSize t, t)) := by
    intro a b h
    show r1 (highWeight a, treeSize a, a) (highWeight b, treeSize b, b)
    rcases h with hw | ⟨hweq, hsz | ⟨hszeq, hlex⟩⟩
    · exact Prod.Lex.left _ _ hw
    · rw [hweq]; exact Prod.Lex.right _ (Prod.Lex.left _ _ hsz)
    · rw [hweq]; exact Prod.Lex.right _ (by rw [hszeq]; exact Prod.Lex.right _ ⟨hszeq, hlex⟩)
  exact Subrelation.wf hsub (InvImage.wf _ hr1)

def infSimpOrder : SimpTreeOrder where
  lt := infSimpLt
  wf := infSimpLt_wf
  trich a b := by
    rcases lt_trichotomy (highWeight a) (highWeight b) with hw | hw | hw
    · exact Or.inl (Or.inl hw)
    · rcases lt_trichotomy (treeSize a) (treeSize b) with hs | hs | hs
      · exact Or.inl (Or.inr ⟨hw, Or.inl hs⟩)
      · rcases sizeLex_trich a b with hl | rfl | hl
        · exact Or.inl (Or.inr ⟨hw, Or.inr ⟨hs, hl⟩⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr ⟨hw.symm, Or.inr ⟨hs.symm, hl⟩⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hw.symm, Or.inl hs⟩))
    · exact Or.inr (Or.inr (Or.inl hw))
  irrefl a h := by
    rcases h with hw | ⟨_, hs | ⟨_, hl⟩⟩
    · exact Nat.lt_irrefl _ hw
    · exact Nat.lt_irrefl _ hs
    · rw [sizeLex_irrefl] at hl; cases hl
  trans {a b c} h1 h2 := by
    rcases h1 with hw1 | ⟨hweq1, hs1 | ⟨hseq1, hl1⟩⟩ <;>
      rcases h2 with hw2 | ⟨hweq2, hs2 | ⟨hseq2, hl2⟩⟩
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨hweq1.trans hweq2, Or.inl (by omega)⟩
    · exact Or.inr ⟨hweq1.trans hweq2, Or.inl (by omega)⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨hweq1.trans hweq2, Or.inl (by omega)⟩
    · exact Or.inr ⟨hweq1.trans hweq2, Or.inr ⟨hseq1.trans hseq2, sizeLex_trans hl1 hl2⟩⟩
  subterm_left a b := by
    by_cases hb : highWeight b = 0
    · right; refine ⟨by simp [highWeight, hb], Or.inl ?_⟩
      have := treeSize_pos b; simp only [treeSize]; omega
    · left; simp only [highWeight]; omega
  subterm_right a b := by
    by_cases ha : highWeight a = 0
    · right; refine ⟨by simp [highWeight, ha], Or.inl ?_⟩
      have := treeSize_pos a; simp only [treeSize]; omega
    · left; simp only [highWeight]; omega
  mono_left {a a' b} h := by
    rcases h with hw | ⟨hweq, hs | ⟨hseq, hl⟩⟩
    · exact Or.inl (by simp only [highWeight]; omega)
    · exact Or.inr ⟨by simp only [highWeight, hweq], Or.inl (by simp only [treeSize]; omega)⟩
    · exact Or.inr ⟨by simp only [highWeight, hweq], Or.inr ⟨by simp only [treeSize, hseq], by simp [sizeLex, hseq, hl]⟩⟩
  mono_right {a b b'} h := by
    rcases h with hw | ⟨hweq, hs | ⟨hseq, hl⟩⟩
    · exact Or.inl (by simp only [highWeight]; omega)
    · exact Or.inr ⟨by simp only [highWeight, hweq], Or.inl (by simp only [treeSize]; omega)⟩
    · exact Or.inr ⟨by simp only [highWeight, hweq], Or.inr ⟨by simp only [treeSize, hseq], by simp [sizeLex, hl]⟩⟩

instance : DecidableRel infSimpOrder.lt := fun a b => by
  change Decidable (infSimpLt a b); infer_instance

theorem infSimpOrder_leaf1_gt_all_towers : ∀ n : ℕ, infSimpOrder.lt (tower n) (.leaf 1) := by
  intro n
  have hw0 : highWeight (tower n) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [tower, highWeight, ih]
  exact Or.inl (by simp [hw0, highWeight])

/-- Kernel-verified conditional evaluation under the infinite-initial-segment `infSimpOrder`:
    `leaf 3` conditionally reduces via `leaf 0 ≠ leaf 1 ⇒ leaf 3 → leaf 2` and `leaf 2 → leaf 0`
    to `leaf 0`, proved strictly inside the Lean kernel (zero `native_decide`). -/
theorem live_evalCondNF_leaf0 : evalCondNF infSimpOrder exampleCondRules (.leaf 0) = .leaf 0 := by
  unfold evalCondNF
  rw [evalCondNFS_eq]
  simp [tryCondRules, exampleCondRules, matchPat, plug]

theorem live_evalCondNF_leaf1 : evalCondNF infSimpOrder exampleCondRules (.leaf 1) = .leaf 1 := by
  unfold evalCondNF
  rw [evalCondNFS_eq]
  simp [tryCondRules, exampleCondRules, matchPat, plug]

theorem live_evalCondNF_leaf2 : evalCondNF infSimpOrder exampleCondRules (.leaf 2) = .leaf 0 := by
  unfold evalCondNF
  rw [evalCondNFS_eq]
  have h20 : infSimpOrder.lt (.leaf 0) (.leaf 2) := Or.inl (by simp [highWeight])
  simp [tryCondRules, exampleCondRules, matchPat, plug, project, h20]
  exact live_evalCondNF_leaf0

theorem live_evalCondNF_leaf3 : evalCondNF infSimpOrder exampleCondRules (.leaf 3) = .leaf 0 := by
  unfold evalCondNF
  rw [evalCondNFS_eq]
  have h32 : infSimpOrder.lt (.leaf 2) (.leaf 3) := Or.inl (by simp [highWeight])
  have h30 : infSimpOrder.lt (.leaf 0) (.leaf 3) := Or.inl (by simp [highWeight])
  have h31 : infSimpOrder.lt (.leaf 1) (.leaf 3) := Or.inl (by simp [highWeight])
  have h0 : (evalCondNFS infSimpOrder exampleCondRules (.leaf 0)).1 = .leaf 0 := live_evalCondNF_leaf0
  have h1 : (evalCondNFS infSimpOrder exampleCondRules (.leaf 1)).1 = .leaf 1 := live_evalCondNF_leaf1
  have h2 : (evalCondNFS infSimpOrder exampleCondRules (.leaf 2)).1 = .leaf 0 := live_evalCondNF_leaf2
  simp only [tryCondRules, exampleCondRules, matchPat, plug, decide_true, ite_true,
    dite_eq_left h32, dite_eq_left h30, dite_eq_left h31, List.all_cons, List.all_nil, Bool.and_true]
  rw [show (evalCondNFS infSimpOrder
      [{ lhs := Pattern.leaf 3, rhs := Pattern.leaf 2, conds := [(Pattern.leaf 0, Pattern.leaf 1, true)] },
       { lhs := Pattern.leaf 2, rhs := Pattern.leaf 0, conds := [] }] (.leaf 0)).1 = .leaf 0 from h0,
      show (evalCondNFS infSimpOrder
      [{ lhs := Pattern.leaf 3, rhs := Pattern.leaf 2, conds := [(Pattern.leaf 0, Pattern.leaf 1, true)] },
       { lhs := Pattern.leaf 2, rhs := Pattern.leaf 0, conds := [] }] (.leaf 1)).1 = .leaf 1 from h1]
  simpa [exampleCondRules] using h2

end CoveringSuperposition

#print axioms syntacticCoversB_sound
#print axioms evalCandSel_iff
#print axioms cand_models_of_saturated
#print axioms syntacticCovering_decides_model
#print axioms evalCondNF_le
#print axioms eqCand_refl
#print axioms eqCand_symm
#print axioms eqCand_trans
#print axioms leaf1_gt_all_towers
#print axioms ctrl_even_syntacticCovers
#print axioms ctrl_q1_fails_syntacticCovers
#print axioms ctrl_q1_passes_with_negSelection
#print axioms ctrl_exampleCondRules_cover
#print axioms ctrl_badCondRule_fails_cover
#print axioms tryCondRules_none_blocks_rule
#print axioms infSimpOrder_leaf1_gt_all_towers
#print axioms live_evalCondNF_leaf3

end Mettapedia.Logic.SaturatedModels.RecognizableSaturation.Covering
