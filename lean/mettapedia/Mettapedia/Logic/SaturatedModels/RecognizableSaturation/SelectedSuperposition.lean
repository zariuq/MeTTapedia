module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.SuperpositionCompleteness

/-!
# Ground superposition with literal selection

Provers that select literals perform fewer inferences than the purely ordered calculus. A
`Selection` marks at most one negative literal of a clause. An inference then uses the selected
literal of its main premise, or a maximal literal if nothing is selected, and side premises have
nothing selected (`SelInference`).

`selected_models`: if every such inference from `N` is redundant and `N` does not contain the empty
clause, then `N` holds in the candidate model of its clauses without selected literal. The ordered
calculus is the case where nothing is ever selected (`selSaturated_none`).

The rules, the ordering, redundancy and the candidate construction are those of Bachmair and
Ganzinger; the construction is reused from the ordered calculus, applied to the subset without
selection.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition

open Mettapedia.Logic.LP

variable {sig : LPSignature}

/-- At most one selected literal per clause; it occurs in the clause and is negative. -/
structure Selection (T : Type*) [LinearOrder T] where
  sel : Clause T → Option (Lit T)
  mem : ∀ {C L}, sel C = some L → L ∈ C
  negative : ∀ {C L}, sel C = some L → L.negative = true

/-- Nothing is ever selected. -/
def Selection.none (T : Type*) [LinearOrder T] : Selection T where
  sel _ := Option.none
  mem h := by cases h
  negative h := by cases h

section Calculus

variable [LinearOrder (GroundTerm sig)]

/-- `L` may be used in `L ∨ C`: it is selected, or nothing is and `L` is maximal. -/
def Eligible (S : Selection (GroundTerm sig)) (L : Lit (GroundTerm sig))
    (C : Clause (GroundTerm sig)) : Prop :=
  S.sel (L ::ₘ C) = some L ∨ S.sel (L ::ₘ C) = none ∧ ∀ M ∈ C, M ≤ L

/-- The ground rules with selection. -/
inductive SelInference (S : Selection (GroundTerm sig)) :
    Option (Clause (GroundTerm sig)) → Clause (GroundTerm sig) → Clause (GroundTerm sig) → Prop
  | posSup {l r : GroundTerm sig} (D C : Clause (GroundTerm sig)) (L : Lit (GroundTerm sig))
      (c : Ctx sig) (decreasing : r < l) (sideFree : S.sel (Lit.pos l r decreasing.le ::ₘ D) = none)
      (sideMax : ∀ M ∈ D, M < Lit.pos l r decreasing.le) (positive : L.negative = false)
      (larger : L.lhs = c.fill l) (strict : L.rhs < L.lhs) (mainFree : S.sel (L ::ₘ C) = none)
      (mainMax : ∀ M ∈ C, M < L) (smaller : Lit.pos l r decreasing.le < L) :
      SelInference S (some (Lit.pos l r decreasing.le ::ₘ D)) (L ::ₘ C)
        (Lit.make false (c.fill r) L.rhs ::ₘ (D + C))
  | negSup {l r : GroundTerm sig} (D C : Clause (GroundTerm sig)) (L : Lit (GroundTerm sig))
      (c : Ctx sig) (decreasing : r < l) (sideFree : S.sel (Lit.pos l r decreasing.le ::ₘ D) = none)
      (sideMax : ∀ M ∈ D, M < Lit.pos l r decreasing.le) (negative : L.negative = true)
      (larger : L.lhs = c.fill l) (strict : L.rhs < L.lhs) (eligible : Eligible S L C) :
      SelInference S (some (Lit.pos l r decreasing.le ::ₘ D)) (L ::ₘ C)
        (Lit.make true (c.fill r) L.rhs ::ₘ (D + C))
  | eqRes (C : Clause (GroundTerm sig)) (L : Lit (GroundTerm sig)) (negative : L.negative = true)
      (trivial : L.rhs = L.lhs) (eligible : Eligible S L C) :
      SelInference S none (L ::ₘ C) C
  | eqFact (C : Clause (GroundTerm sig)) (L L' : Lit (GroundTerm sig)) (positive : L.negative = false)
      (positive' : L'.negative = false) (same : L'.lhs = L.lhs) (strict : L.rhs < L.lhs)
      (mainFree : S.sel (L ::ₘ L' ::ₘ C) = none) (mainMax : ∀ M ∈ L' ::ₘ C, M ≤ L) :
      SelInference S none (L ::ₘ L' ::ₘ C) (Lit.make true L.rhs L'.rhs ::ₘ L' ::ₘ C)

/-- Every inference of the calculus with selection from `N` is redundant. -/
def SelSaturated (S : Selection (GroundTerm sig)) (N : Set (Clause (GroundTerm sig))) : Prop :=
  ∀ side main concl, SelInference S side main concl → (∀ D ∈ side, D ∈ N) → main ∈ N →
    RedundantInference N main concl

/-- With nothing selected this is the ordered calculus. -/
theorem selInference_none {side : Option (Clause (GroundTerm sig))}
    {main concl : Clause (GroundTerm sig)}
    (h : SelInference (Selection.none (GroundTerm sig)) side main concl) :
    Inference side main concl := by
  cases h with
  | posSup D C L c decreasing _ sideMax positive larger strict _ mainMax smaller =>
    exact .posSup D C L c decreasing sideMax positive larger strict mainMax smaller
  | negSup D C L c decreasing _ sideMax negative larger strict eligible =>
    rcases eligible with h | h
    · cases h
    · exact .negSup D C L c decreasing sideMax negative larger strict h.2
  | eqRes _ L negative trivial eligible =>
    rcases eligible with h | h
    · cases h
    · exact .eqRes _ L negative trivial h.2
  | eqFact C L L' positive positive' same strict _ mainMax =>
    exact .eqFact C L L' positive positive' same strict mainMax

theorem selSaturated_none {N : Set (Clause (GroundTerm sig))} (h : Saturated N) :
    SelSaturated (Selection.none (GroundTerm sig)) N :=
  fun side main concl i => h side main concl (selInference_none i)

variable [GroundSimplification sig]

/-- Selection does not affect reductivity: the conclusion is smaller than the main premise. -/
theorem SelInference.concl_lt {S : Selection (GroundTerm sig)}
    {side : Option (Clause (GroundTerm sig))} {main concl : Clause (GroundTerm sig)}
    (h : SelInference S side main concl) : ClauseLT concl main := by
  have replaced : ∀ {l r : GroundTerm sig} (D C : Clause (GroundTerm sig))
      (L : Lit (GroundTerm sig)) (c : Ctx sig) (decreasing : r < l) (n : Bool),
      (∀ M ∈ D, M < Lit.pos l r decreasing.le) → L.lhs = c.fill l → L.rhs < L.lhs →
      Lit.pos l r decreasing.le < L →
      ClauseLT (Lit.make n (c.fill r) L.rhs ::ₘ (D + C)) (L ::ₘ C) := by
    intro l r D C L c decreasing n sideMax larger strict smaller
    have below : ∀ y ∈ Lit.make n (c.fill r) L.rhs ::ₘ D, y < L := by
      intro y member
      rcases Multiset.mem_cons.mp member with rfl | inD
      · apply Lit.lt_of_lhs_lt
        rw [Lit.make_lhs, larger]
        exact max_lt (c.fill_lt_fill decreasing) (strict.trans_eq larger)
      · exact (sideMax y inD).trans smaller
    have step := dm_replace C _ L below
    rwa [Multiset.add_cons, add_comm C D] at step
  cases h with
  | posSup D C L c decreasing _ sideMax _ larger strict _ _ smaller =>
    exact replaced D C L c decreasing false sideMax larger strict smaller
  | @negSup l r D C L c decreasing _ sideMax negative larger strict _ =>
    exact replaced D C L c decreasing true sideMax larger strict
      (Lit.pos_lt_of_negative negative ((c.le_fill l).trans_eq larger.symm))
  | eqRes C L negative trivial _ => exact clauseLT_cons _ L
  | eqFact C L L' positive positive' same strict _ mainMax =>
    exact Inference.concl_lt (.eqFact C L L' positive positive' same strict mainMax)

/-- An inference whose conclusion is in the set is redundant. -/
theorem redundant_of_mem {S : Selection (GroundTerm sig)} {N : Set (Clause (GroundTerm sig))}
    {side : Option (Clause (GroundTerm sig))} {main concl : Clause (GroundTerm sig)}
    (h : SelInference S side main concl) (member : concl ∈ N) : RedundantInference N main concl :=
  Entails.of_mem ⟨member, h.concl_lt⟩

omit [GroundSimplification sig] in
/-- Removing a redundant clause keeps a set saturated. -/
theorem SelSaturated.remove {S : Selection (GroundTerm sig)} {N N' : Set (Clause (GroundTerm sig))}
    {C : Clause (GroundTerm sig)} (saturated : SelSaturated S N) (hN : N = insert C N')
    (redundant : Redundant N' C) : SelSaturated S N' := by
  intro side main concl inference sides inMain I hyps
  refine saturated side main concl inference (fun D hD => hN ▸ Set.mem_insert_of_mem C (sides D hD))
    (hN ▸ Set.mem_insert_of_mem C inMain) I fun D ⟨hD, lt⟩ => ?_
  rcases Set.mem_insert_iff.mp (hN ▸ hD) with rfl | hD
  · exact redundant I fun E ⟨hE, lt'⟩ => hyps E ⟨hE, clauseLT_trans lt' lt⟩
  · exact hyps D ⟨hD, lt⟩

variable [WellFoundedLT (GroundTerm sig)]

/-- The clauses in which nothing is selected; only these produce rewrite rules. -/
def free (S : Selection (GroundTerm sig)) (N : Set (Clause (GroundTerm sig))) :
    Set (Clause (GroundTerm sig)) := {D | D ∈ N ∧ S.sel D = none}

/-- **Refutational completeness with selection.** -/
theorem selected_models {S : Selection (GroundTerm sig)} {N : Set (Clause (GroundTerm sig))}
    (saturated : SelSaturated S N) (noEmpty : (0 : Clause (GroundTerm sig)) ∉ N) :
    ∀ C ∈ N, Models (Joins (candidate (free S N))) C := by
  set F := free S N with hF
  by_contra exists_false
  push Not at exists_false
  obtain ⟨C, ⟨inN, falseC⟩, minimal⟩ :=
    clauseLT_wf.has_min {C | C ∈ N ∧ ¬ Models (Joins (candidate F)) C} exists_false
  have symm : ∀ a b, Joins (candidate F) a b → Joins (candidate F) b a := fun _ _ h => h.symm
  have trans : ∀ {a b c}, Joins (candidate F) a b → Joins (candidate F) b c →
      Joins (candidate F) a c :=
    fun one two => (candidateModel_rel F ▸ (candidateModel F).equivalence).trans one two
  have inferred_true : ∀ side E, SelInference S side C E → (∀ D ∈ side, D ∈ N) →
      Models (Joins (candidate F)) E := by
    intro side E inference sides
    have holds := saturated side C E inference sides inN (candidateModel F) fun D ⟨member, lt⟩ => by
      rw [candidateModel_rel]
      by_contra falseD
      exact minimal D ⟨member, falseD⟩ lt
    rwa [candidateModel_rel] at holds
  have notProduced : ∀ s t, ¬ produced F C s t := fun s t p => falseC (produced_true p)
  have falseBelow : ¬ Models (Joins (below F C)) C := by
    rintro ⟨L, member, holdsL⟩
    apply falseC
    apply persist
    refine ⟨L, member, ?_⟩
    cases sign : L.negative
    · rw [Lit.holds_of_positive sign] at holdsL ⊢
      exact holdsL.mono fun a b rule => Or.inl rule
    · rw [Lit.holds_of_negative sign] at holdsL ⊢
      intro join
      apply holdsL
      refine Joins.mono (fun a b rule => ?_) join
      rcases rule with rule | rule
      · exact rule
      · exact absurd rule (notProduced a b)
  have literal_false : ∀ M ∈ C, ¬ M.Holds (Joins (candidate F)) :=
    fun M member h => falseC ⟨M, member, h⟩
  have rewritable : ∀ {u v}, Rw (below F C) u v → ∃ (c : Ctx sig) (l r : GroundTerm sig)
      (D : Clause (GroundTerm sig)),
      u = c.fill l ∧ D ∈ F ∧ ClauseLT D C ∧ Produces (below F D) D l r := by
    rintro u v ⟨c, l, r, rule, same, -⟩
    obtain ⟨D, member, lt, p⟩ := (below_iff F C l r).mp rule
    exact ⟨c, l, r, D, same, member, lt, p⟩
  -- an eligible negative literal is refuted by equality resolution or superposition
  have negative_case : ∀ L ∈ C, L.negative = true → Eligible S L (C.erase L) → False := by
    intro L inC sign eligible
    have decompose : L ::ₘ C.erase L = C := Multiset.cons_erase inC
    have rest_false : ∀ M ∈ C.erase L, ¬ M.Holds (Joins (candidate F)) :=
      fun M member => literal_false M (Multiset.mem_of_mem_erase member)
    have joined : Joins (candidate F) L.lhs L.rhs := by
      by_contra notJoined
      exact literal_false L inC ((Lit.holds_of_negative sign).mpr notJoined)
    have high : ∀ a b, candidate F a b → ¬ below F C a b → L.lhs < a := by
      rintro a b ⟨D, q⟩ out
      rcases clauseLT_trichotomous D C with lt | rfl | lt
      · exact absurd ((below_iff F C a b).mpr ⟨D, q.1, lt, q.2⟩) out
      · exact absurd q (notProduced a b)
      · exact Lit.lhs_lt_of_negative_le_pos (le_pos_of_lt lt q.2 L inC) sign
    have joinedBelow : Joins (below F C) L.lhs L.rhs :=
      joins_restrict (fun _ _ rule => candidate_decreasing rule) high le_rfl L.oriented joined
    by_cases trivial : L.rhs = L.lhs
    · have inference := SelInference.eqRes (S := S) (C.erase L) L sign trivial eligible
      rw [decompose] at inference
      obtain ⟨M, member, holds⟩ := inferred_true _ _ inference (fun X member => by simp at member)
      exact rest_false M member holds
    · have strict : L.rhs < L.lhs := lt_of_le_of_ne L.oriented trivial
      have reducible : ∃ v, Rw (below F C) L.lhs v := by
        by_contra irreducible
        push Not at irreducible
        obtain ⟨w, left, right⟩ := joinedBelow
        rcases left.cases_head with stay | ⟨x, first, -⟩
        · have := steps_le (fun _ _ rule => below_decreasing rule) right
          rw [← stay] at this
          exact absurd this (not_le.mpr strict)
        · exact irreducible x first
      obtain ⟨v, step⟩ := reducible
      obtain ⟨c, l, r, D, larger, inD, lt, p⟩ := rewritable step
      have sideDecompose : Lit.pos l r p.decreasing.le ::ₘ D.erase (Lit.pos l r p.decreasing.le) = D :=
        Multiset.cons_erase p.mem
      have inference := SelInference.negSup (S := S) (D.erase (Lit.pos l r p.decreasing.le))
        (C.erase L) L c p.decreasing (by rw [sideDecompose]; exact inD.2) p.strict sign larger strict
        eligible
      rw [decompose, sideDecompose] at inference
      have concl := inferred_true _ _ inference (fun X member => by
        rw [Option.mem_def, Option.some.injEq] at member
        exact member ▸ inD.1)
      rcases models_cons.mp concl with made | others
      · rw [Lit.holds_make symm] at made
        apply made
        have rule : candidate F l r := below_candidate ((below_iff F C l r).mpr ⟨D, inD, lt, p⟩)
        have down : Joins (candidate F) (c.fill l) (c.fill r) := Joins.ctx (joins_of_rule rule) c
        rw [← larger] at down
        exact trans down.symm joined
      · rcases models_add.mp others with ⟨M, member, holds⟩ | ⟨M, member, holds⟩
        · exact produced_rest_false ⟨inD, p⟩ M member holds
        · exact rest_false M member holds
  cases selected : S.sel C with
  | some L =>
    have inC := S.mem selected
    exact negative_case L inC (S.negative selected)
      (Or.inl (by rw [Multiset.cons_erase inC]; exact selected))
  | none =>
    have inF : C ∈ F := ⟨inN, selected⟩
    have nonempty : C ≠ 0 := fun zero => noEmpty (zero ▸ inN)
    obtain ⟨L, inC, top'⟩ := Finset.exists_max_image C.toFinset id
      (Multiset.toFinset_nonempty.mpr nonempty)
    rw [Multiset.mem_toFinset] at inC
    have top : ∀ M ∈ C, M ≤ L := fun M member => top' M (Multiset.mem_toFinset.mpr member)
    have decompose : L ::ₘ C.erase L = C := Multiset.cons_erase inC
    have rest_le : ∀ M ∈ C.erase L, M ≤ L := fun M member => top M (Multiset.mem_of_mem_erase member)
    have rest_false : ∀ M ∈ C.erase L, ¬ M.Holds (Joins (candidate F)) :=
      fun M member => literal_false M (Multiset.mem_of_mem_erase member)
    cases sign : L.negative
    swap
    · exact negative_case L inC sign (Or.inr ⟨by rw [decompose]; exact selected, rest_le⟩)
    have notJoined : ¬ Joins (candidate F) L.lhs L.rhs := fun join =>
      literal_false L inC ((Lit.holds_of_positive sign).mpr join)
    have strict : L.rhs < L.lhs :=
      lt_of_le_of_ne L.oriented fun same => notJoined (same ▸ Joins.refl _)
    by_cases strictMax : ∀ M ∈ C.erase L, M < L
    · by_cases reducible : ∃ v, Rw (below F C) L.lhs v
      · -- positive superposition
        obtain ⟨v, step⟩ := reducible
        obtain ⟨c, l, r, D, larger, inD, lt, p⟩ := rewritable step
        have sideDecompose :
            Lit.pos l r p.decreasing.le ::ₘ D.erase (Lit.pos l r p.decreasing.le) = D :=
          Multiset.cons_erase p.mem
        have smaller : Lit.pos l r p.decreasing.le < L := by
          obtain ⟨M, member, le⟩ := dm_le lt p.mem
          refine lt_of_le_of_ne (le.trans (top M member)) fun same => ?_
          apply falseBelow
          refine ⟨L, inC, (Lit.holds_of_positive sign).mpr ?_⟩
          rw [← same]
          exact joins_of_rule ((below_iff F C l r).mpr ⟨D, inD, lt, p⟩)
        have inference := SelInference.posSup (S := S) (D.erase (Lit.pos l r p.decreasing.le))
          (C.erase L) L c p.decreasing (by rw [sideDecompose]; exact inD.2) p.strict sign larger strict
          (by rw [decompose]; exact selected) strictMax smaller
        rw [decompose, sideDecompose] at inference
        have concl := inferred_true _ _ inference (fun X member => by
          rw [Option.mem_def, Option.some.injEq] at member
          exact member ▸ inD.1)
        rcases models_cons.mp concl with made | others
        · rw [Lit.holds_make symm] at made
          apply notJoined
          rw [larger]
          have rule : candidate F l r := below_candidate ((below_iff F C l r).mpr ⟨D, inD, lt, p⟩)
          exact trans ((joins_of_rule rule).ctx c) made
        · rcases models_add.mp others with ⟨M, member, holds⟩ | ⟨M, member, holds⟩
          · exact produced_rest_false ⟨inD, p⟩ M member holds
          · exact rest_false M member holds
      · -- irreducible larger side: equality factoring, unless `C` would be productive
        push Not at reducible
        have restTrue : Models (Joins fun a b => below F C a b ∨ (a = L.lhs ∧ b = L.rhs))
            (C.erase L) := by
          by_contra restFalse
          have same : L = Lit.pos L.lhs L.rhs strict.le := Lit.ext rfl sign rfl
          apply notProduced L.lhs L.rhs
          refine ⟨inF, strict, same ▸ inC, fun M member => ?_, falseBelow, reducible, ?_⟩
          · rw [← same] at member ⊢
            exact strictMax M member
          · rw [← same]
            exact restFalse
        obtain ⟨M, member, holds⟩ := restTrue
        let R1 : GroundTerm sig → GroundTerm sig → Prop :=
          fun a b => below F C a b ∨ (a = L.lhs ∧ b = L.rhs)
        have sub1 : ∀ a b, below F C a b → R1 a b := fun a b rule => Or.inl rule
        have dec1 : ∀ a b, R1 a b → b < a := by
          rintro a b (rule | ⟨rfl, rfl⟩)
          · exact below_decreasing rule
          · exact strict
        have high1 : ∀ a b, R1 a b → ¬ below F C a b → L.lhs ≤ a := by
          rintro a b (rule | ⟨rfl, rfl⟩) out
          · exact absurd rule out
          · exact le_rfl
        have M_lt : M < L := strictMax M member
        cases signM : M.negative
        · rw [Lit.holds_of_positive signM] at holds
          rcases Lit.lt_iff.mp M_lt with small | ⟨sameLhs, signs⟩
          · apply falseBelow
            refine ⟨M, Multiset.mem_of_mem_erase member, (Lit.holds_of_positive signM).mpr ?_⟩
            exact joins_restrict dec1 (fun a b rule out => small.trans_le (high1 a b rule out))
              le_rfl M.oriented holds
          · have rhsLt : M.rhs < L.rhs := by
              rcases signs with signs | ⟨-, small⟩
              · rw [signM, sign] at signs
                exact absurd signs (by decide)
              · exact small
            obtain ⟨w, left, right⟩ := holds
            rw [sameLhs] at left
            rcases left.cases_head with stay | ⟨x, first, rest⟩
            · have := steps_le dec1 right
              rw [← stay] at this
              exact absurd this (not_le.mpr (rhsLt.trans strict))
            · obtain ⟨c, l, r, rule, at_root, rfl⟩ := first
              rcases rule with rule | ⟨rfl, rfl⟩
              · exact reducible _ ⟨c, l, r, rule, at_root, rfl⟩
              · have hole := Ctx.eq_hole_of_fill_eq c at_root.symm
                subst hole
                have high' : ∀ a b, R1 a b → ¬ below F C a b → L.rhs < a := fun a b rule out =>
                  strict.trans_le (high1 a b rule out)
                have joined : Joins (below F C) L.rhs M.rhs :=
                  joins_restrict dec1 high' le_rfl rhsLt.le ⟨w, rest, right⟩
                have restDecompose : M ::ₘ (C.erase L).erase M = C.erase L :=
                  Multiset.cons_erase member
                have inference := SelInference.eqFact (S := S) ((C.erase L).erase M) L M sign signM
                  sameLhs strict (by rw [restDecompose, decompose]; exact selected)
                  (by rw [restDecompose]; exact rest_le)
                rw [restDecompose, decompose] at inference
                have concl := inferred_true _ _ inference (fun X member => by simp at member)
                rcases models_cons.mp concl with made | others
                · rw [Lit.holds_make symm] at made
                  exact made (joined.mono fun a b rule => below_candidate rule)
                · obtain ⟨M', member', holds'⟩ := others
                  exact rest_false M' member' holds'
        · rw [Lit.holds_of_negative signM] at holds
          apply falseBelow
          refine ⟨M, Multiset.mem_of_mem_erase member, (Lit.holds_of_negative signM).mpr ?_⟩
          exact fun join => holds (join.mono sub1)
    · -- `L` occurs twice: equality factoring with its copy
      push Not at strictMax
      obtain ⟨M, member, notLt⟩ := strictMax
      have same : M = L := le_antisymm (rest_le M member) notLt
      have again : L ∈ C.erase L := same ▸ member
      have restDecompose : L ::ₘ (C.erase L).erase L = C.erase L := Multiset.cons_erase again
      have inference := SelInference.eqFact (S := S) ((C.erase L).erase L) L L sign sign rfl strict
        (by rw [restDecompose, decompose]; exact selected) (by rw [restDecompose]; exact rest_le)
      rw [restDecompose, decompose] at inference
      have concl := inferred_true _ _ inference (fun X member => by simp at member)
      rcases models_cons.mp concl with made | others
      · rw [Lit.holds_make symm] at made
        exact made (Joins.refl _)
      · obtain ⟨M', member', holds'⟩ := others
        exact rest_false M' member' holds'

/-- **A set saturated with selection and without the empty clause is satisfiable.** -/
theorem selected_satisfiable {S : Selection (GroundTerm sig)} {N : Set (Clause (GroundTerm sig))}
    (saturated : SelSaturated S N) (noEmpty : (0 : Clause (GroundTerm sig)) ∉ N) :
    ∃ I : Congruence sig, ∀ C ∈ N, Models I.rel C :=
  ⟨candidateModel (free S N), by rw [candidateModel_rel]; exact selected_models saturated noEmpty⟩

/-- The theorem of the ordered calculus is the case without selection. -/
theorem ordered_satisfiable {N : Set (Clause (GroundTerm sig))} (saturated : Saturated N)
    (noEmpty : (0 : Clause (GroundTerm sig)) ∉ N) :
    ∃ I : Congruence sig, ∀ C ∈ N, Models I.rel C :=
  selected_satisfiable (selSaturated_none saturated) noEmpty

/-- **Negative selection.** If a negative literal is selected in every clause that has one, the
clauses without selection are exactly those without negative literals, so a saturated set holds in
the candidate model of its purely positive clauses. -/
theorem negative_selection_models {S : Selection (GroundTerm sig)} {N : Set (Clause (GroundTerm sig))}
    (picks : ∀ C ∈ N, (∃ L ∈ C, L.negative = true) → S.sel C ≠ none)
    (saturated : SelSaturated S N) (noEmpty : (0 : Clause (GroundTerm sig)) ∉ N) :
    ∀ C ∈ N, Models (Joins (candidate {D | D ∈ N ∧ ∀ L ∈ D, L.negative = false})) C := by
  have same : free S N = {D | D ∈ N ∧ ∀ L ∈ D, L.negative = false} := by
    ext D
    constructor
    · rintro ⟨member, unselected⟩
      refine ⟨member, fun L hL => ?_⟩
      by_contra notFalse
      exact picks D member ⟨L, hL, by simpa using notFalse⟩ unselected
    · rintro ⟨member, positive⟩
      refine ⟨member, ?_⟩
      cases h : S.sel D with
      | none => rfl
      | some L => exact absurd (S.negative h) (by simp [positive L (S.mem h)])
  rw [← same]
  exact selected_models saturated noEmpty

omit [GroundSimplification sig] [WellFoundedLT (GroundTerm sig)] in
/-- A nonempty clause with at most one positive literal and no negative one is a positive unit. -/
theorem positive_unit_of_horn {D : Clause (GroundTerm sig)} (nonempty : D ≠ 0)
    (horn : (D.filter fun L => L.negative = false).card ≤ 1) (positive : ∀ L ∈ D, L.negative = false) :
    ∃ L, D = {L} ∧ L.negative = false := by
  rw [Multiset.filter_eq_self.mpr positive] at horn
  have one : D.card = 1 := le_antisymm horn (Multiset.card_pos.mpr nonempty)
  obtain ⟨L, rfl⟩ := Multiset.card_eq_one.mp one
  exact ⟨L, rfl, positive L (Multiset.mem_singleton_self L)⟩

/-- **Horn clauses with negative selection.** A saturated set of Horn clauses, in which a negative
literal is selected wherever there is one, holds in the candidate model of its positive unit clauses:
no other clause produces a rule. -/
theorem horn_negative_selection {S : Selection (GroundTerm sig)} {N : Set (Clause (GroundTerm sig))}
    (horn : ∀ C ∈ N, (C.filter fun L => L.negative = false).card ≤ 1)
    (picks : ∀ C ∈ N, (∃ L ∈ C, L.negative = true) → S.sel C ≠ none)
    (saturated : SelSaturated S N) (noEmpty : (0 : Clause (GroundTerm sig)) ∉ N) :
    ∀ C ∈ N, Models (Joins (candidate {D | D ∈ N ∧ ∃ L, D = {L} ∧ L.negative = false})) C := by
  have same : {D | D ∈ N ∧ ∀ L ∈ D, L.negative = false} =
      {D | D ∈ N ∧ ∃ L, D = {L} ∧ L.negative = false} := by
    ext D
    constructor
    · rintro ⟨member, positive⟩
      refine ⟨member, positive_unit_of_horn (fun h => ?_) (horn D member) positive⟩
      subst h
      exact noEmpty member
    · rintro ⟨member, L, rfl, sign⟩
      exact ⟨member, fun M hM => by rw [Multiset.mem_singleton.mp hM]; exact sign⟩
  rw [← same]
  exact negative_selection_models picks saturated noEmpty

omit [LinearOrder (GroundTerm sig)] [GroundSimplification sig] [WellFoundedLT (GroundTerm sig)] in
/-- A congruence that contains the rules contains everything they join. -/
theorem rel_of_joins {I : Congruence sig} {R : GroundTerm sig → GroundTerm sig → Prop}
    (sub : ∀ l r, R l r → I.rel l r) {a b : GroundTerm sig} (join : Joins R a b) : I.rel a b := by
  have star : ∀ {u v : GroundTerm sig}, Relation.ReflTransGen (Rw R) u v → I.rel u v := by
    intro u v h
    induction h with
    | refl => exact I.equivalence.refl _
    | tail _ step ih =>
        obtain ⟨c, l, r, rule, rfl, rfl⟩ := step
        exact I.equivalence.trans ih (I.compatible c (sub l r rule))
  obtain ⟨c, ha, hb⟩ := join
  exact I.equivalence.trans (star ha) (I.equivalence.symm (star hb))

/-- **The model after negative selection is the initial model of the positive units.** Two closed
terms are equal in it exactly when every congruence in which the positive unit clauses of `N` hold
identifies them. Deciding the model is the word problem of those units. -/
theorem horn_negative_selection_initial {S : Selection (GroundTerm sig)}
    {N : Set (Clause (GroundTerm sig))}
    (horn : ∀ C ∈ N, (C.filter fun L => L.negative = false).card ≤ 1)
    (picks : ∀ C ∈ N, (∃ L ∈ C, L.negative = true) → S.sel C ≠ none)
    (saturated : SelSaturated S N) (noEmpty : (0 : Clause (GroundTerm sig)) ∉ N) (a b : GroundTerm sig) :
    Joins (candidate {D | D ∈ N ∧ ∃ L, D = {L} ∧ L.negative = false}) a b ↔
      ∀ I : Congruence sig, (∀ D ∈ N, (∃ L, D = {L} ∧ L.negative = false) → Models I.rel D) → I.rel a b := by
  constructor
  · intro join I units
    refine rel_of_joins (fun l r rule => ?_) join
    obtain ⟨D, ⟨member, L, rfl, sign⟩, p⟩ := rule
    obtain ⟨M, hM, holds⟩ := units _ member ⟨L, rfl, sign⟩
    have hL : L = Lit.pos l r p.decreasing.le := (Multiset.mem_singleton.mp p.mem).symm
    rw [Multiset.mem_singleton.mp hM, hL, Lit.holds_of_positive rfl] at holds
    exact holds
  · intro h
    rw [← candidateModel_rel]
    exact h _ fun D member _ => by
      rw [candidateModel_rel]
      exact horn_negative_selection horn picks saturated noEmpty D member

end Calculus

#print axioms SelInference.concl_lt
#print axioms selected_models
#print axioms ordered_satisfiable
#print axioms negative_selection_models
#print axioms horn_negative_selection
#print axioms horn_negative_selection_initial

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition
