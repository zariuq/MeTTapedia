module

public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.MissingVariables
public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClauseRun

/-!
# The separation theorems for clauses as read

The theorems on Knuth–Bendix orders, negative selection and missing variables are about the data
instances of a list of clauses with variables (`VClause`) whose instances imply the clocked theory. A
clause read from a TPTP file is translated into such a clause (`readClause`), with the same data instances
(`groundSet_eq`). If the clauses read have exactly the models of the clocked theory and use no predicate
but `sep`, every congruence in which their instances hold gives a model of the theory
(`theory_of_instances`). So the three theorems hold for every clause list with the models of the input,
as read: `no_saturation_kbo_read`, `no_saturation_negative_read`, `no_saturation_noMissing_read`.
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.Logic.LP (LPSignature GroundTerm Term)
open Mettapedia.Tools.Formats.SaturatedModels.ClauseText
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.EqFree

namespace Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Reading

open ClockedMachine.Clauses

/-! ## Translation -/

/-- A term as read, as a term of the signature, its variables numbered by their place in `ns`. -/
def tmV (ns : List Name) : Tm → Term sig
  | .var x => .var (ns.idxOf x)
  | .app f [] => if f = nZ then .const .z else if f = nH0 then .const .h0 else if f = nH1 then .const .h1
      else .const .l
  | .app f [a] => if f = nS then .app .s ![tmV ns a] else if f = nStep then .app .step ![tmV ns a] else .const .l
  | .app f [a, b] => if f = nP then .app .p ![tmV ns a, tmV ns b]
      else if f = nRun then .app .run ![tmV ns a, tmV ns b] else .const .l
  | .app _ _ => .const .l

mutual
/-- The variables of a term as read. -/
def tmNames : Tm → List Name
  | .var x => [x]
  | .app _ args => tmsNames args
def tmsNames : List Tm → List Name
  | [] => []
  | t :: ts => tmNames t ++ tmsNames ts
end

def litNames : Literal → List Name
  | .eq _ a b => tmNames a ++ tmNames b
  | .rel _ _ args => tmsNames args

/-- The variables of a clause as read, each once. -/
def clauseNames (C : List Literal) : List Name := (C.flatMap litNames).dedup

/-- A literal as read, as a triple; `sep x` becomes an equation with the truth constant. -/
def litV (ns : List Name) : Literal → Bool × Term sig × Term sig
  | .eq q a b => (!q, tmV ns a, tmV ns b)
  | .rel q p [a] => (!q, if p = nSep then .app .sep ![tmV ns a] else .const .l, .const .tt)
  | .rel q _ _ => (!q, .const .l, .const .tt)

/-- **A clause as read, as a clause with variables.** -/
def readClause (C : List Literal) : VClause sig := C.map (litV (clauseNames C))

/-! ## The same instances -/

theorem getD_idxOf {ns : List Name} {x : Name} (h : x ∈ ns) : ns.getD (ns.idxOf x) [] = x := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem h), Option.getD_some]
  exact List.getElem_idxOf (List.idxOf_lt_length_of_mem h)

theorem termInterp_fn0 (f : Name) : termInterp.fn f [] =
    (if f = nZ then Z else if f = nH0 then h0 else if f = nH1 then h1 else L : T) := rfl

theorem termInterp_fn1 (f : Name) (x : termInterp.D) : termInterp.fn f [x] =
    (if f = nS then Sc x else if f = nStep then St x else L : T) := rfl

theorem termInterp_fn2 (f : Name) (x y : termInterp.D) : termInterp.fn f [x, y] =
    (if f = nP then P x y else if f = nRun then Rn x y else L : T) := rfl

theorem termInterp_fn3 (f : Name) (x y z : termInterp.D) (rest : List termInterp.D) :
    termInterp.fn f (x :: y :: z :: rest) = (L : T) := rfl

theorem tmV_inst (θ : Name → T) (ns : List Name) :
    ∀ a : Tm, (∀ x ∈ tmNames a, x ∈ ns) →
      termInst (fun n => θ (ns.getD n [])) (tmV ns a) = eval termInterp θ a
  | .var x, h => by
    show θ (ns.getD (ns.idxOf x) []) = θ x
    rw [getD_idxOf (h x (by simp [tmNames]))]
  | .app f [], _ => by
    show _ = termInterp.fn f []
    rw [termInterp_fn0]
    simp only [tmV]
    split_ifs <;> rfl
  | .app f [a], h => by
    have ha := tmV_inst θ ns a fun x hx => h x (by simp [tmNames, tmsNames, hx])
    show _ = termInterp.fn f [eval termInterp θ a]
    rw [termInterp_fn1, ← ha]
    simp only [tmV]
    split_ifs
    · unfold Sc; simp only [termInst]; congr 1; funext i; fin_cases i; rfl
    · unfold St; simp only [termInst]; congr 1; funext i; fin_cases i; rfl
    · rfl
  | .app f [a, b], h => by
    have ha := tmV_inst θ ns a fun x hx => h x (by simp [tmNames, tmsNames, hx])
    have hb := tmV_inst θ ns b fun x hx => h x (by simp [tmNames, tmsNames, hx])
    show _ = termInterp.fn f [eval termInterp θ a, eval termInterp θ b]
    rw [termInterp_fn2, ← ha, ← hb]
    simp only [tmV]
    split_ifs
    · unfold P; simp only [termInst]; congr 1; funext i; fin_cases i <;> rfl
    · unfold Rn; simp only [termInst]; congr 1; funext i; fin_cases i <;> rfl
    · rfl
  | .app f (a :: b :: c :: rest), _ => by
    show _ = termInterp.fn f (eval termInterp θ a :: eval termInterp θ b :: eval termInterp θ c ::
      evals termInterp θ rest)
    rw [termInterp_fn3]
    rfl

theorem length_evals (θ : Name → T) : ∀ args : List Tm, (evals termInterp θ args).length = args.length
  | [] => rfl
  | _ :: ts => by simp [evals, length_evals θ ts]

theorem litV_inst (θ : Name → T) (ns : List Name) (l : Literal) (h : ∀ x ∈ litNames l, x ∈ ns) :
    groundLiteral θ l = Lit.make (litV ns l).1 (termInst (fun n => θ (ns.getD n [])) (litV ns l).2.1)
      (termInst (fun n => θ (ns.getD n [])) (litV ns l).2.2) := by
  cases l with
  | eq q a b =>
    simp only [groundLiteral, litV]
    rw [tmV_inst θ ns a fun x hx => h x (by simp [litNames, hx]),
      tmV_inst θ ns b fun x hx => h x (by simp [litNames, hx])]
  | rel q p args =>
    match args, h with
    | [a], h =>
      have ha := tmV_inst θ ns a fun x hx => h x (by simp [litNames, tmsNames, hx])
      simp only [groundLiteral, litV, evals]
      split_ifs
      · congr 1
        rw [← ha]; unfold Sp; simp only [termInst]; congr 1; funext i; fin_cases i; rfl
      · rfl
    | [], _ =>
      simp only [groundLiteral, litV, evals]
      rfl
    | a :: b :: rest, _ =>
      simp only [groundLiteral, litV, evals]
      rfl

theorem mem_clauseNames {C : List Literal} {l : Literal} (hl : l ∈ C) {x : Name} (hx : x ∈ litNames l) :
    x ∈ clauseNames C :=
  List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨l, hl, hx⟩)

theorem groundBody_eq (θ : Name → T) (C : List Literal) :
    groundBody θ C = VClause.inst (fun n => θ ((clauseNames C).getD n [])) (readClause C) := by
  unfold groundBody VClause.inst readClause
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro l hl
  exact litV_inst θ _ l fun x hx => mem_clauseNames hl hx

theorem tmV_vars_lt (ns : List Name) : ∀ a : Tm, (∀ x ∈ tmNames a, x ∈ ns) → ∀ n ∈ termVars (tmV ns a), n < ns.length
  | .var x, h => by
    intro n hn
    simp only [tmV, termVars, List.mem_singleton] at hn
    subst hn
    exact List.idxOf_lt_length_of_mem (h x (by simp [tmNames]))
  | .app f [], _ => by
    intro n hn
    simp only [tmV] at hn
    split_ifs at hn <;> simp [termVars] at hn
  | .app f [a], h => by
    intro n hn
    have ha := tmV_vars_lt ns a fun x hx => h x (by simp [tmNames, tmsNames, hx])
    simp only [tmV] at hn
    split_ifs at hn
    · simp [termVars] at hn; exact ha n hn
    · simp [termVars] at hn; exact ha n hn
    · simp [termVars] at hn
  | .app f [a, b], h => by
    intro n hn
    have ha := tmV_vars_lt ns a fun x hx => h x (by simp [tmNames, tmsNames, hx])
    have hb := tmV_vars_lt ns b fun x hx => h x (by simp [tmNames, tmsNames, hx])
    simp only [tmV] at hn
    split_ifs at hn
    · simp [termVars, Fin.exists_fin_two] at hn
      rcases hn with hn | hn
      · exact ha n hn
      · exact hb n hn
    · simp [termVars, Fin.exists_fin_two] at hn
      rcases hn with hn | hn
      · exact ha n hn
      · exact hb n hn
    · simp [termVars] at hn
  | .app f (a :: b :: c :: rest), _ => by
    intro n hn
    simp [tmV, termVars] at hn

theorem readClause_vars_lt (C : List Literal) : ∀ n ∈ VClause.vars (readClause C), n < (clauseNames C).length := by
  intro n hn
  obtain ⟨t, ht, hn⟩ := List.mem_flatMap.mp hn
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ht
  have hsub : ∀ x ∈ litNames l, x ∈ clauseNames C := fun x hx => mem_clauseNames hl hx
  cases l with
  | eq q a b =>
    simp only [litV] at hn
    rcases List.mem_append.mp hn with hn | hn
    · exact tmV_vars_lt _ a (fun x hx => hsub x (by simp [litNames, hx])) n hn
    · exact tmV_vars_lt _ b (fun x hx => hsub x (by simp [litNames, hx])) n hn
  | rel q p args =>
    match args, hn, hsub with
    | [a], hn, hsub =>
      simp only [litV] at hn
      split_ifs at hn
      · simp [termVars] at hn
        exact tmV_vars_lt _ a (fun x hx => hsub x (by simp [litNames, tmsNames, hx])) n hn
      · simp [termVars] at hn
    | [], hn, _ => simp [litV, termVars] at hn
    | a :: b :: rest, hn, _ => simp [litV, termVars] at hn

/-- **The data instances of the clauses as read are those of their translations.** -/
theorem groundSet_eq (Cs : List (List Literal)) : groundSet Cs = instances Data (Cs.map readClause) := by
  ext G
  constructor
  · rintro ⟨C, hC, θ, hθ, rfl⟩
    exact ⟨readClause C, List.mem_map_of_mem hC, fun n => θ ((clauseNames C).getD n []), fun n => hθ _,
      groundBody_eq θ C⟩
  · rintro ⟨V, hV, φ, hφ, rfl⟩
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hV
    refine ⟨C, hC, fun x => φ ((clauseNames C).idxOf x), fun x => hφ _, ?_⟩
    rw [groundBody_eq]
    apply VClause.inst_congr
    intro n hn
    have hlt := readClause_vars_lt C n hn
    show φ n = φ ((clauseNames C).idxOf ((clauseNames C).getD n []))
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
      (show (clauseNames C).Nodup from List.nodup_dedup _).idxOf_getElem n hlt]

/-! ## Models from congruences -/

/-- A literal whose predicate, if any, is `sep` with one argument. -/
def sepOnlyLit : Literal → Bool
  | .eq _ _ _ => true
  | .rel _ p args => decide (p = nSep) && decide (args.length = 1)

/-- Only `sep` occurs as a predicate, with one argument. -/
def OnlySep (Cs : List (List Literal)) : Prop := ∀ C ∈ Cs, ∀ l ∈ C, sepOnlyLit l = true

instance (Cs : List (List Literal)) : Decidable (OnlySep Cs) := by unfold OnlySep; infer_instance

theorem data_eval (θ : Name → T) (hθ : ∀ x, Data (θ x)) : ∀ a : Tm, Data (eval termInterp θ a)
  | .var x => hθ x
  | .app f [] => by
    simp only [eval, evals, termInterp]
    split_ifs
    · exact data_Z
    · exact data_h0
    · exact data_h1
    · exact data_L
  | .app f [a] => by
    have ha := data_eval θ hθ a
    simp only [eval, evals, termInterp]
    split_ifs
    · exact data_Sc.mpr ha
    · exact data_St.mpr ha
    · exact data_L
  | .app f [a, b] => by
    have ha := data_eval θ hθ a
    have hb := data_eval θ hθ b
    simp only [eval, evals, termInterp]
    split_ifs
    · exact data_P.mpr ⟨ha, hb⟩
    · exact data_Rn.mpr ⟨ha, hb⟩
    · exact data_L
  | .app f (a :: b :: c :: rest) => by
    simp only [eval, evals, termInterp]
    exact data_L

theorem ofClocked_fn0 (J : Structure) (f : Name) : (ofClocked J).fn f [] =
    if f = nZ then J.z else if f = nH0 then J.h0 else if f = nH1 then J.h1 else J.l := by
  simp only [ofClocked, and_true]
  by_cases h : f = nL
  · subst h; simp
  · simp only [h, ↓reduceIte]

theorem ofClocked_fn1 (J : Structure) (f : Name) (a : (ofClocked J).D) : (ofClocked J).fn f [a] =
    if f = nS then J.s a else if f = nStep then J.step a else J.l := by
  simp [ofClocked]

theorem ofClocked_fn2 (J : Structure) (f : Name) (a b : (ofClocked J).D) : (ofClocked J).fn f [a, b] =
    if f = nP then J.p a b else if f = nRun then J.run a b else J.l := by
  simp [ofClocked]

theorem ofClocked_fn3 (J : Structure) (f : Name) (a b c : (ofClocked J).D) (rest : List (ofClocked J).D) :
    (ofClocked J).fn f (a :: b :: c :: rest) = J.l := by
  simp [ofClocked]

variable (I : Congruence sig)

theorem mk_congr {u v : T} {hu : Data u} {hv : Data v} (h : u = v) :
    Quotient.mk (setoid I) ⟨u, hu⟩ = Quotient.mk (setoid I) ⟨v, hv⟩ := by
  subst h; rfl

/-- Evaluation in the quotient is the class of the ground instance. -/
theorem eval_quotient (θ : Name → T) (hθ : ∀ x, Data (θ x)) :
    ∀ a : Tm, eval (ofClocked (quotient I)) (fun x => Quotient.mk (setoid I) ⟨θ x, hθ x⟩) a =
      Quotient.mk (setoid I) ⟨eval termInterp θ a, data_eval θ hθ a⟩
  | .var x => rfl
  | .app f [] => by
    show (ofClocked (quotient I)).fn f [] = _
    rw [ofClocked_fn0]
    have e : eval termInterp θ (.app f []) = termInterp.fn f [] := rfl
    split_ifs with h1 h2 h3
    · exact mk_congr I (by rw [e, termInterp_fn0]; simp [h1])
    · exact mk_congr I (by rw [e, termInterp_fn0]; simp [h2])
    · exact mk_congr I (by rw [e, termInterp_fn0]; simp [h3])
    · exact mk_congr I (by rw [e, termInterp_fn0]; simp [h1, h2, h3])
  | .app f [a] => by
    have ha := eval_quotient θ hθ a
    show (ofClocked (quotient I)).fn f [eval (ofClocked (quotient I)) _ a] = _
    rw [ha]
    refine (ofClocked_fn1 (quotient I) f _).trans ?_
    have e : eval termInterp θ (.app f [a]) = termInterp.fn f [eval termInterp θ a] := rfl
    split_ifs with h1 h2
    · exact mk_congr I (by rw [e, termInterp_fn1]; simp [h1])
    · exact mk_congr I (by rw [e, termInterp_fn1]; simp [h2])
    · exact mk_congr I (by rw [e, termInterp_fn1]; simp [h1, h2])
  | .app f [a, b] => by
    have ha := eval_quotient θ hθ a
    have hb := eval_quotient θ hθ b
    show (ofClocked (quotient I)).fn f [eval (ofClocked (quotient I)) _ a, eval (ofClocked (quotient I)) _ b] = _
    rw [ha, hb]
    refine (ofClocked_fn2 (quotient I) f _ _).trans ?_
    have e : eval termInterp θ (.app f [a, b]) = termInterp.fn f [eval termInterp θ a, eval termInterp θ b] := rfl
    split_ifs with h1 h2
    · exact mk_congr I (by rw [e, termInterp_fn2]; simp [h1])
    · exact mk_congr I (by rw [e, termInterp_fn2]; simp [h2])
    · exact mk_congr I (by rw [e, termInterp_fn2]; simp [h1, h2])
  | .app f (a :: b :: c :: rest) => by
    show (ofClocked (quotient I)).fn f (eval (ofClocked (quotient I)) _ a :: eval (ofClocked (quotient I)) _ b ::
      eval (ofClocked (quotient I)) _ c :: evals (ofClocked (quotient I)) _ rest) = _
    rw [ofClocked_fn3]
    have e : eval termInterp θ (.app f (a :: b :: c :: rest)) = termInterp.fn f (eval termInterp θ a ::
      eval termInterp θ b :: eval termInterp θ c :: evals termInterp θ rest) := rfl
    exact mk_congr I (by rw [e, termInterp_fn3])

section Generic

/- The order is any order for which the calculus is complete; literals are oriented by it, but whether
they hold does not depend on the orientation. -/
set_option linter.concreteInstances false

variable [LinearOrder (GroundTerm sig)]

/-- A literal as read holds in the quotient exactly when its translation holds in the congruence. -/
theorem holds_quotient (θ : Name → T) (hθ : ∀ x, Data (θ x)) (ns : List Name) (l : Literal)
    (hl : sepOnlyLit l = true) (hn : ∀ x ∈ litNames l, x ∈ ns) :
    holds (ofClocked (quotient I)) (fun x => Quotient.mk (setoid I) ⟨θ x, hθ x⟩) l ↔
      (Lit.make (litV ns l).1 (termInst (fun n => θ (ns.getD n [])) (litV ns l).2.1)
        (termInst (fun n => θ (ns.getD n [])) (litV ns l).2.2)).Holds I.rel := by
  have symm : ∀ a b, I.rel a b → I.rel b a := fun _ _ h => rel_symm I h
  rw [Lit.holds_make symm]
  cases l with
  | eq q a b =>
    have ea := tmV_inst θ ns a fun x hx => hn x (by simp [litNames, hx])
    have eb := tmV_inst θ ns b fun x hx => hn x (by simp [litNames, hx])
    simp only [litV]
    rw [ea, eb]
    cases q with
    | true =>
      show eval (ofClocked (quotient I)) _ a = eval (ofClocked (quotient I)) _ b ↔ _
      rw [eval_quotient I θ hθ a, eval_quotient I θ hθ b]
      exact Quotient.eq (r := setoid I)
    | false =>
      show eval (ofClocked (quotient I)) _ a ≠ eval (ofClocked (quotient I)) _ b ↔ _
      rw [eval_quotient I θ hθ a, eval_quotient I θ hθ b]
      exact not_congr (Quotient.eq (r := setoid I))
  | rel q p args =>
    simp only [sepOnlyLit, Bool.and_eq_true, decide_eq_true_eq] at hl
    obtain ⟨rfl, hlen⟩ := hl
    match args, hlen, hn with
    | [a], _, hn =>
      have ea := tmV_inst θ ns a fun x hx => hn x (by simp [litNames, tmsNames, hx])
      have hsp : termInst (fun n => θ (ns.getD n [])) (.app Fn.sep ![tmV ns a]) = Sp (eval termInterp θ a) := by
        rw [← ea]; unfold Sp; simp only [termInst]; congr 1; funext i; fin_cases i; rfl
      simp only [litV, ↓reduceIte]
      rw [hsp]
      cases q with
      | true =>
        show (ofClocked (quotient I)).rel nSep [eval (ofClocked (quotient I)) _ a] ↔ _
        rw [eval_quotient I θ hθ a]
        simp only [ofClocked, true_and]
        rfl
      | false =>
        show ¬ (ofClocked (quotient I)).rel nSep [eval (ofClocked (quotient I)) _ a] ↔ _
        rw [eval_quotient I θ hθ a]
        simp only [ofClocked, true_and]
        rfl

/-- A clause holds in the quotient if all data instances of its translation hold in the congruence. -/
theorem valid_quotient {C : List Literal} (hsep : ∀ l ∈ C, sepOnlyLit l = true)
    (hI : ∀ θ : Name → T, (∀ x, Data (θ x)) →
      Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.Models I.rel
        (VClause.inst (fun n => θ ((clauseNames C).getD n [])) (readClause C))) :
    valid (ofClocked (quotient I)) C := by
  intro ρ
  have hθ : ∀ x, Data (Quotient.out (ρ x)).1 := fun x => (Quotient.out (ρ x)).2
  have hρ : ρ = fun x => Quotient.mk (setoid I) ⟨(Quotient.out (ρ x)).1, hθ x⟩ :=
    funext fun x => (Quotient.out_eq (ρ x)).symm
  obtain ⟨M, hM, hholds⟩ := hI (fun x => (Quotient.out (ρ x)).1) hθ
  unfold VClause.inst readClause at hM
  rw [List.map_map] at hM
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hM)
  refine ⟨l, hl, ?_⟩
  rw [hρ]
  exact (holds_quotient I _ hθ _ l (hsep l hl) fun x hx => mem_clauseNames hl hx).mpr hholds

variable {I}

/-- **The instances of clauses as read with the models of the input imply the clocked theory.** If the
clauses have exactly the models of the clocked theory and use no predicate but `sep`, every congruence
in which the data instances of their translations hold gives a model of the theory. -/
theorem theory_of_instances {es : List Entry} (hes : ∀ M : Interp, M.satisfies es ↔ ClockedMachine.Models M.clocked)
    (hsep : OnlySep (bodies es)) (I : Congruence sig)
    (hI : ∀ C ∈ instances Data ((bodies es).map readClause),
      Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.Models I.rel C) :
    Theory machine ⟨true, true, true⟩ (quotient I) := by
  have hsat : (ofClocked (quotient I)).satisfies es := by
    intro e he
    have hmem : e.body ∈ bodies es := List.mem_map_of_mem he
    refine valid_quotient I (fun l hl => hsep e.body hmem l hl) fun θ hθ => ?_
    exact hI _ ⟨readClause e.body, List.mem_map_of_mem hmem, _, fun n => hθ _, rfl⟩
  have := (hes _).mp hsat
  rw [clocked_ofClocked] at this
  exact (models_iff _).mp this

variable [WellFoundedLT (GroundTerm sig)] [GroundSimplification sig]

variable {es : List Entry} (hes : ∀ M : Interp, M.satisfies es ↔ ClockedMachine.Models M.clocked)
  (hsep : OnlySep (bodies es))
include hes hsep

/-- **With a Knuth–Bendix order, the clauses of no clause list with the models of the input are
saturated**, unless they contain the empty clause. -/
theorem no_saturation_kbo_read (κ : KBOParams sig) (hκ : ∀ a b : T, a < b ↔ List.Lex (· < ·) (κ.enc a) (κ.enc b))
    (S : Selection T) {sel : List Trip → Bool} (hsel : ∀ D, sel D = true ↔ S.sel (clauseOf D) = none)
    (hselp : Primrec sel) :
    ¬ (SelSaturated S (instances Data ((bodies es).map readClause)) ∧
      (0 : Clause T) ∉ instances Data ((bodies es).map readClause)) :=
  no_saturation_kbo κ hκ S hsel hselp _ (theory_of_instances hes hsep)

/-- **With negative selection, no Horn clause list with the models of the input is saturated**, unless
it contains the empty clause, for every order with a primitive recursive comparison. -/
theorem no_saturation_negative_read (hlt : PrimrecRel fun a b : T => a < b) {S : Selection T}
    (horn : ∀ C ∈ instances Data ((bodies es).map readClause), (C.filter fun L => L.negative = false).card ≤ 1)
    (picks : ∀ C ∈ instances Data ((bodies es).map readClause), (∃ L ∈ C, L.negative = true) → S.sel C ≠ none) :
    ¬ (SelSaturated S (instances Data ((bodies es).map readClause)) ∧
      (0 : Clause T) ∉ instances Data ((bodies es).map readClause)) :=
  no_saturation_negative hlt horn picks (theory_of_instances hes hsep)

/-- **A saturated clause list with the models of the input has a missing variable**, for every order
with a primitive recursive comparison and every selection a program decides. -/
theorem no_saturation_noMissing_read (hlt : PrimrecRel fun a b : T => a < b) {S : Selection T}
    {sel : List Trip → Bool} (hsel : ∀ D, sel D = true ↔ S.sel (clauseOf D) = none) (hselp : Primrec sel)
    (saturated : SelSaturated S (instances Data ((bodies es).map readClause)))
    (noEmpty : (0 : Clause T) ∉ instances Data ((bodies es).map readClause)) :
    ¬ NoMissing S ((bodies es).map readClause) :=
  no_saturation_noMissing hlt hsel hselp (theory_of_instances hes hsep) saturated noEmpty

/-- **The candidate model of a saturated clause list with the models of the input is not
computable.** -/
theorem candidate_not_computable_read {S : Selection T}
    (saturated : SelSaturated S (instances Data ((bodies es).map readClause)))
    (noEmpty : (0 : Clause T) ∉ instances Data ((bodies es).map readClause)) :
    ¬ ComputablePred fun p : T × T =>
      (candidateModel (free S (instances Data ((bodies es).map readClause)))).rel p.1 p.2 := by
  intro hc
  have theory := theory_of_instances hes hsep (candidateModel (free S (instances Data ((bodies es).map readClause))))
    (instances_model saturated noEmpty)
  obtain ⟨q, hq, hno⟩ := machine_no_computable_answers
  apply hno _ ((models_iff _).mpr theory)
  obtain ⟨f, hf, hfe⟩ := ComputablePred.computable_iff.mp hc
  have hemb : Computable emb := ClockedMachine.computable_treeRec primrec_P.to_comp rfl fun _ _ => rfl
  refine ComputablePred.computable_iff.mpr
    ⟨fun e => f (Sp (emb (q e)), Tt), hf.comp ((primrec_Sp.to_comp.comp (hemb.comp hq.to_comp)).pair
      (Computable.const Tt)), ?_⟩
  funext e
  rw [← congrFun hfe (Sp (emb (q e)), Tt), quotient_term]
  rfl

end Generic

end Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Reading

#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Reading.groundSet_eq
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Reading.theory_of_instances
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Reading.no_saturation_kbo_read
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Reading.candidate_not_computable_read
