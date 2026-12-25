module

public import Mettapedia.Tools.Formats.SaturatedModels.ActiveTrace
public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClauseVariants

/-!
# What a finished run on a clocked problem shows

Four executable checks on texts, and one theorem about texts that pass them.

* `problemCheck`: the problem is the printed clocked theory of a system.
* `reportCheck`: the report says `Satisfiable`, has no definitions or model updates, and its clauses
  are the final clause set up to renaming, literal order and orientation. If `h0 ≠ h1` is missing
  from the problem, it is also missing from the final set, which then contains it only in the form
  `step out0 ≠ step out1`.
* `activeCheck`: every clause became active with one marked literal, the active clauses are the
  final set, and the marks are the selection of the saturation theorem.
* `orderCheck`: the printed precedence of the eight function symbols is the one of the saturation
  theorem.

`run_sound` does not mention a particular system or file. The final clause set is certified
saturated; the steps of the run are not examined.
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.Tools.Formats.SaturatedModels.ClauseText
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition (SelSaturated)

namespace Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Reading

abbrev satisfiableName : Name := ['S', 'a', 't', 'i', 's', 'f', 'i', 'a', 'b', 'l', 'e']

def bodies (es : List Entry) : List (List Literal) := es.map Entry.body

def problemCheck (S : System) (k : Switches) (text : List Char) : Bool :=
  decide (print (inputEntries S k) = text) && (problemToks (inputEntries S k)).all Tok.validB

/-- The final clauses for a problem with (`d = true`) or without `h0 ≠ h1`. -/
def finalBodies (S : System) (d : Bool) : List (List Literal) :=
  if d then outBodies S else (outBodies S).eraseIdx 9

def reportCheck (S : System) (d : Bool) (r : Report) : Bool :=
  r.status == satisfiableName && r.updates.isEmpty && r.clauses.length == (finalBodies S d).length &&
    r.clauses.all (fun e => e.role == .axiom_) && sameClauses (finalBodies S d) (bodies r.clauses)

def activeCheck (S : System) (d : Bool) (as : List (List Literal × ℕ)) : Bool :=
  as.length == (finalBodies S d).length && as.all (fun a => a.2 == 1) &&
    as.all (fun a => (outBodies S).any fun D => coversFirst D a.1) &&
      sameClauses (as.map Prod.fst) (finalBodies S d)

theorem out_length (S : System) : (outBodies S).length = 20 + S.rules.length := by
  simp only [outBodies, List.length_append, List.length_cons, List.length_nil, List.length_map]

theorem final_perm (S : System) :
    ([neL t0 t1] :: finalBodies S false).Perm (outBodies S) :=
  List.getElem_cons_eraseIdx_perm (l := outBodies S) (n := 9) (by rw [out_length]; omega)

/-- The omitted clause follows from the others. -/
theorem valid_final_iff (M : Interp) (S : System) (d : Bool) :
    (∀ C ∈ finalBodies S d, valid M C) ↔ ∀ C ∈ outBodies S, valid M C := by
  cases d with
  | true => rfl
  | false =>
    constructor
    · intro h
      have inFinal : ∀ (i : ℕ) (C : List Literal), i ≠ 9 → (outBodies S)[i]? = some C →
          C ∈ finalBodies S false := fun i C hi hC =>
        List.mem_eraseIdx_iff_getElem?.mpr ⟨i, hi, hC⟩
      have e0 := h _ (inFinal 2 _ (by decide) rfl)
      have e1 := h _ (inFinal 3 _ (by decide) rfl)
      have e2 := h _ (inFinal 10 _ (by decide) rfl)
      intro C hC
      rcases List.mem_cons.mp ((final_perm S).mem_iff.mpr hC) with rfl | hC
      · rw [valid_one] at e0 e1 e2 ⊢
        intro ρ h01
        exact e2 ρ ((e0 ρ).symm.trans (h01.trans (e1 ρ)))
      · exact h C hC
    · exact fun h C hC => h C ((final_perm S).mem_iff.mp (List.mem_cons_of_mem _ hC))

theorem ground_insert (S : System) : Clauses.final S =
    insert (groundBody (fun _ => Clauses.L) [neL t0 t1]) (groundSet (finalBodies S false)) := by
  rw [← groundSet_out]
  ext G
  constructor
  · rintro ⟨C, hC, θ, hθ, rfl⟩
    rcases List.mem_cons.mp ((final_perm S).mem_iff.mpr hC) with rfl | hC
    · exact Or.inl rfl
    · exact Or.inr ⟨C, hC, θ, hθ, rfl⟩
  · rintro (rfl | ⟨C, hC, θ, hθ, rfl⟩)
    · exact ⟨_, (final_perm S).mem_iff.mp List.mem_cons_self, _,
        fun _ => by show Clauses.Con.l ≠ Clauses.Con.tt; decide, rfl⟩
    · exact ⟨C, (final_perm S).mem_iff.mp (List.mem_cons_of_mem _ hC), θ, hθ, rfl⟩

/-- **Both final sets are saturated**: the clause `h0 ≠ h1` is redundant in the first. -/
theorem final_saturated {S : System} (hS : Clauses.Orthogonal S) (d : Bool) :
    SelSaturated (Clauses.selection S) (groundSet (finalBodies S d)) := by
  cases d with
  | true =>
    show SelSaturated _ (groundSet (outBodies S))
    rw [groundSet_out]; exact Clauses.saturated hS
  | false =>
    refine (Clauses.saturated hS).remove (ground_insert S) ?_
    have inst : ∀ (i : ℕ) (C : List Literal), i ≠ 9 → (outBodies S)[i]? = some C →
        groundBody (fun _ => Clauses.L) C ∈ groundSet (finalBodies S false) := fun i C hi hC =>
      ⟨C, List.mem_eraseIdx_iff_getElem?.mpr ⟨i, hi, hC⟩, _,
        fun _ => by show Clauses.Con.l ≠ Clauses.Con.tt; decide, rfl⟩
    have g : groundBody (fun _ => Clauses.L) [neL t0 t1] = Clauses.ne Clauses.h0 Clauses.h1 ::ₘ 0 := rfl
    have hH := ground_tH (fun _ => Clauses.L)
    have g2 : groundBody (fun _ => Clauses.L) [eqL t0 (tH S.out0)] =
        Clauses.eqn Clauses.h0 (Clauses.H S.out0) ::ₘ 0 := by
      show Clauses.eqn _ (eval termInterp _ (tH S.out0)) ::ₘ 0 = _; rw [hH]; rfl
    have g3 : groundBody (fun _ => Clauses.L) [eqL t1 (tH S.out1)] =
        Clauses.eqn Clauses.h1 (Clauses.H S.out1) ::ₘ 0 := by
      show Clauses.eqn _ (eval termInterp _ (tH S.out1)) ::ₘ 0 = _; rw [hH]; rfl
    have g10 : groundBody (fun _ => Clauses.L) [neL (tH S.out0) (tH S.out1)] =
        Clauses.ne (Clauses.H S.out0) (Clauses.H S.out1) ::ₘ 0 := by
      show Clauses.ne (eval termInterp _ (tH S.out0)) (eval termInterp _ (tH S.out1)) ::ₘ 0 = _
      rw [hH, hH]
    rw [g]
    intro I hyps
    have big : ∀ o, Clauses.H o < max Clauses.h0 Clauses.h1 := fun o =>
      (Clauses.H_lt_h0 o).trans_le (le_max_left _ _)
    have r0 := hyps _ ⟨g2 ▸ inst 2 _ (by decide) rfl, Clauses.lower_one
      ⟨_, Multiset.mem_cons_self _ _, Clauses.eqn_lt_ne (Clauses.H_lt_h0 _) (le_max_left _ _)⟩⟩
    have r1 := hyps _ ⟨g3 ▸ inst 3 _ (by decide) rfl, Clauses.lower_one
      ⟨_, Multiset.mem_cons_self _ _, Clauses.eqn_lt_ne (Clauses.H_lt_h1 _) (le_max_right _ _)⟩⟩
    have r2 := hyps _ ⟨g10 ▸ inst 10 _ (by decide) rfl, Clauses.lower_one
      ⟨_, Multiset.mem_cons_self _ _, Clauses.ne_lt_ne (max_lt (big _) (big _))⟩⟩
    rw [Clauses.models_eqn, or_iff_left (Clauses.models_nil I)] at r0 r1
    rw [Clauses.models_single] at r2 ⊢
    exact fun e => r2 (Clauses.rel_trans I (Clauses.rel_symm I r0) (Clauses.rel_trans I e r1))

/-- The precedence of a function symbol of the problem in `Clauses.spec`. -/
def precedence (f : Name) : Option ℕ :=
  if f = nP then some (Clauses.prec (.inr .p))
  else if f = nL then some (Clauses.prec (.inl .l))
  else if f = nStep then some (Clauses.prec (.inr .step))
  else if f = nRun then some (Clauses.prec (.inr .run))
  else if f = nH0 then some (Clauses.prec (.inl .h0))
  else if f = nH1 then some (Clauses.prec (.inl .h1))
  else if f = nZ then some (Clauses.prec (.inl .z))
  else if f = nS then some (Clauses.prec (.inr .s)) else none

def increasing : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: l => decide (a < b) && increasing (b :: l)

abbrev fivemarks : List Char := ['=', '=', '=', '=', '=']
abbrev functionPrecedences : List Char :=
  [' ', 'o', 'f', ' ', 'f', 'u', 'n', 'c', 't', 'i', 'o', 'n', ' ',
   'p', 'r', 'e', 'c', 'e', 'd', 'e', 'n', 'c', 'e', 's', ' '] ++ fivemarks ++ [' ']

def orderCheck (text : List Char) : Bool :=
  match readBlock (['%', ' '] ++ fivemarks ++ [' ', 'b', 'e', 'g', 'i', 'n'] ++ functionPrecedences)
      (['%', ' '] ++ fivemarks ++ [' ', 'e', 'n', 'd'] ++ functionPrecedences) text with
  | some fs => fs.length == 8 && (match fs.mapM precedence with
      | some ps => increasing ps
      | none => false)
  | none => false

theorem some_of_any {α : Type} {p : α → Bool} {o : Option α} (h : o.any p = true) :
    ∃ a, o = some a ∧ p a = true := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

theorem problem_read_of_check {S : System} {k : Switches} {text : List Char}
    (h : problemCheck S k text = true) : parse text = some (inputEntries S k) := by
  simp only [problemCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [← h.1]
  exact parse_print_of_check h.2

/-- **From texts to theorems.** Both separator clauses must be present; `h0 ≠ h1` may be missing from
the problem. -/
theorem run_sound {S : System} {bound : ℕ} (check : S.check bound = true) (d : Bool)
    {problemText reportText activeText : List Char}
    (hp : problemCheck S ⟨d, true, true⟩ problemText = true)
    (hr : ((readReport reportText).any (reportCheck S d)) = true)
    (ha : ((readActives activeText).any (activeCheck S d)) = true) :
    ∃ (P : List Entry) (R : Report) (A : List (List Literal × ℕ)),
      parse problemText = some P ∧ readReport reportText = some R ∧ readActives activeText = some A ∧
      -- the problem says what the clocked theory says
      (∀ M : Interp, M.satisfies P ↔ Theory S ⟨d, true, true⟩ M.clocked) ∧
      -- the report
      R.status = satisfiableName ∧ R.updates = [] ∧
      R.clauses.length = (if d then 20 else 19) + S.rules.length ∧
      (∀ M : Interp, M.satisfies R.clauses ↔ M.satisfies P) ∧
      (∀ M : Interp, M.satisfies R.clauses ↔ Theory S ⟨true, true, true⟩ M.clocked) ∧
      -- the active clauses and their marks
      groundSet (A.map Prod.fst) = groundSet (bodies R.clauses) ∧
      (∀ a ∈ A, a.2 = 1 ∧ ∀ θ : Name → Clauses.T, (∀ x, Clauses.Data (θ x)) →
        Clauses.Out S (groundBody θ a.1) (selectedFirst θ a.1)) ∧
      -- saturation
      SelSaturated (Clauses.selection S) (groundSet (bodies R.clauses)) ∧
      0 ∉ groundSet (bodies R.clauses) ∧
      -- models
      (∃ M : Interp, M.satisfies R.clauses) ∧
      ((∃ (I : Structure) (_ : Primcodable I.D), (ofClocked I).satisfies R.clauses ∧
        ComputableModel I) ↔ Separable S) := by
  have hS := Clauses.orthogonal_of_check check
  obtain ⟨R, hR, hc⟩ := some_of_any hr
  obtain ⟨A, hA, ha⟩ := some_of_any ha
  simp only [reportCheck, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨h1, h3⟩, h4⟩, _⟩, h6⟩ := hc
  simp only [activeCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ha
  obtain ⟨⟨⟨_, a2⟩, a3⟩, a4⟩ := ha
  have problem : ∀ M : Interp, M.satisfies (inputEntries S ⟨d, true, true⟩) ↔
      Theory S ⟨d, true, true⟩ M.clocked := fun M => satisfies_input_iff M S _
  have same : ∀ I : Structure, Theory S ⟨d, true, true⟩ I ↔ Theory S ⟨true, true, true⟩ I :=
    fun I => theory_dist_redundant d
  have report : ∀ M : Interp, M.satisfies R.clauses ↔ M.satisfies (inputEntries S ⟨d, true, true⟩) := by
    intro M
    have e : M.satisfies R.clauses ↔ ∀ C ∈ bodies R.clauses, valid M C := by
      simp [Interp.satisfies, bodies]
    rw [e, ← valid_iff_of_sameClauses M h6, valid_final_iff, valid_out_iff, problem, same]
  have theory : ∀ M : Interp, M.satisfies R.clauses ↔ Theory S ⟨true, true, true⟩ M.clocked :=
    fun M => ((report M).trans (problem M)).trans (same _)
  have ground : groundSet (bodies R.clauses) = groundSet (finalBodies S d) :=
    (groundSet_eq_of_sameClauses h6).symm
  have sub : groundSet (finalBodies S d) ⊆ Clauses.final S := by
    cases d with
    | true => exact (groundSet_out S).le
    | false => rw [ground_insert]; exact Set.subset_insert _ _
  have len : (finalBodies S d).length = (if d then 20 else 19) + S.rules.length := by
    cases d with
    | true => exact out_length S
    | false =>
      have := (final_perm S).length_eq
      rw [out_length, List.length_cons] at this
      show (finalBodies S false).length = 19 + S.rules.length
      omega
  refine ⟨_, R, A, problem_read_of_check hp, hR, hA, problem, h1, h3, h4.trans len, report, theory,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ground, groundSet_eq_of_sameClauses a4]
  · exact fun a haA => ⟨a2 a haA, fun θ hθ => out_of_coversFirst (a3 a haA) hθ⟩
  · rw [ground]; exact final_saturated hS d
  · rw [ground]; exact fun h => Clauses.zero_not_mem (sub h)
  · obtain ⟨J, hJ⟩ := Clauses.theory_of_saturation hS
    exact ⟨ofClocked J, (theory _).mpr (by rw [clocked_ofClocked]; exact hJ)⟩
  · rw [← computable_model_iff (System.deterministic_of_check check) true]
    refine exists_congr fun I => exists_congr fun _ => and_congr_left' ?_
    rw [theory, clocked_ofClocked]

#print axioms run_sound

end Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Reading
