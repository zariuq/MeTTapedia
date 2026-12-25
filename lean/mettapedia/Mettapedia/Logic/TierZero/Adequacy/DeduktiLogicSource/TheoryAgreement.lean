module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.TheoryTexts

/-!
# A theory on Dedukti's page is this theory in the λΠ-calculus modulo rewriting

An author extends Dedukti's page by constants and equations (`Text`). On the other side stands the λΠ-calculus modulo
rewriting with the same constants and with the equations as rewrite rules (`Text.theory`).

* `agreement`: for every context, term and type, the page with the theory derives `t ∈ A` from the hypotheses of the
  context exactly when `t` has the type `A` modulo the equations.
* `agreement_equal`: `l == r` is convertibility.
* `execution_agreement`: the program that the general translation of definitions gives for the page answers the same.

The theorem is about every theory at once. What has to be known of a page is only what the reader finds on it
(`Text.inferences`) and that the text is in order (`Text.Proper`); both are computed. No equation is assumed to be a
terminating rule, so a symbol can be associative and commutative.

An equation or a type has to be compared when any terms stand for its unknowns. Then it is the term of the calculus,
written in the logic at these terms (`meaning_encode`). The rest follows from this one induction, because the inferences
of the logic itself are the same on both sides up to the names of the operations (`holds_of_same`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.Theories
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.LFTyping (Ctx)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Hosting.Premises
open Mettapedia.GSLT.Dedukti (Theory RewriteRule Conv LambdaPiModulo)
open Mettapedia.OSLF.Binding hiding instantiate Ctx
open Mettapedia.OSLF.Binding.ContextualAssignment (joinSub weakenSub)
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open ParametricSource (ParameterTerms frame)
open FamilyFormation (equation written_eq conclusion_strict below Instances EqualityLaw DerivesWith programWith
  executionWith_iff derivesWith_closed closed_iff_readings derivesWith_iff_readings)
open GuardedPremises (Query Facts supply unit empty)
open SortInstantiation (strictAt)
open SimpleTypes (Symbols Operations Over Plain anyInterpretation op_same)

variable {cs : List String} {U V : Type}

/-! ## A text in the logic -/

section
variable {F : Frame (Constructor.signature (Terms cs) U)} (distinct : cs.Nodup) (σ : U → Ty H V) {Ω : List (Ty H V)}
  (θ : OpenAssignment ((SortInstantiation.change (Terms cs) Judged σ).frame F).arity (names (V := V) cs).arity Ω)

section
variable {Γ : List (Ty H U)} {Ξ Δ : List (Ty H V)} (ν : VarMap (Ty.subst σ) Γ Ξ)
  (r : ∀ s : Ty H V, Var Ω s → Var Δ s) (κ : Sub (ParameterTerms (Terms cs) (names cs)) Ξ Δ)

/-- An expression of a text at chosen sorts and terms, with the symbols of the logic. Below the binders of the text the
variables of the chosen terms have other places, which `r` says. -/
def meaning (t : T F Γ expr) : DeduktiLogicSource.T DeduktiLogicSource.names Δ expr :=
  (toLogic distinct).term (kernel! value σ θ ν (fun s x => .var (r s x)) κ t)

theorem meaning_bound (chosen : Choice F Γ) :
    (fun i => meaning distinct σ θ (liftVarMap (Ty.subst σ) ν [expr]) (fun s x => Var.succ (t := expr) (r s x))
      (liftSub κ [expr]) (chosen.bound i)) =
      DeduktiLogicSource.Choice.bound fun i => meaning distinct σ θ ν r κ (chosen i) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    exact (congrArg (toLogic distinct).term (value_weaken σ θ ν (fun s x => .var (r s x)) κ expr (chosen i))).trans
      ((toLogic distinct).term_weaken _)
end

/-- A term whose operation is a name of the logic is this constant. -/
theorem op_constant {Δ : List (Ty H V)}
    {o : (ParameterTerms DeduktiLogicSource.Terms (DeduktiLogicSource.names (V := V))).Op expr} {c : String}
    (same : o = .inr (.mk c)) (xs : Args (ParameterTerms DeduktiLogicSource.Terms DeduktiLogicSource.names)
      ((ParameterTerms DeduktiLogicSource.Terms DeduktiLogicSource.names).arity o) Δ) :
    Term.op o xs = DeduktiLogicSource.constant c := by
  subst same
  cases xs
  rfl

/-- **What a text says**: a term of the calculus, written on the page of the theory, is at chosen terms the term that
is written in the logic at these terms. -/
theorem meaning_encode (other : Others F) : (t : LF.Term) → Over (· ∈ cs) t →
    {Γ : List (Ty H U)} → {Ξ Δ : List (Ty H V)} → (ν : VarMap (Ty.subst σ) Γ Ξ) →
    (r : ∀ s : Ty H V, Var Ω s → Var Δ s) → (κ : Sub (ParameterTerms (Terms cs) (names cs)) Ξ Δ) →
    (chosen : Choice F Γ) → meaning distinct σ θ ν r κ (encode other chosen t) =
      DeduktiLogicSource.encode (fun i => meaning distinct σ θ ν r κ (chosen i)) t
  | .var _, _, _, _, _, _, _, _, _ => rfl
  | .con c, h, _, _, _, ν, r, κ, _ => (congrArg (meaning distinct σ θ ν r κ) (encode_declared other _ h)).trans
      ((op_constant rfl _).trans
        (congrArg DeduktiLogicSource.constant (List.getElem_idxOf (List.idxOf_lt_length_of_mem h))))
  | .srt .type, _, _, _, _, _, _, _, _ =>
    .trans (by kernel_rfl) (DeduktiLogicSource.sort_at σ (DeduktiLogicSource.type_at σ))
  | .srt .kind, _, _, _, _, _, _, _, _ =>
    .trans (by kernel_rfl) (DeduktiLogicSource.sort_at σ (DeduktiLogicSource.kind_at σ))
  | .pi A P, h, _, _, _, ν, r, κ, chosen =>
    .trans (by kernel_rfl) (DeduktiLogicSource.Pi_at σ (meaning_encode other A h.1 ν r κ chosen)
      ((meaning_encode other P h.2 (liftVarMap (Ty.subst σ) ν [expr]) (fun s x => .succ (r s x)) (liftSub κ [expr])
        chosen.bound).trans (congrArg (DeduktiLogicSource.encode · P) (meaning_bound distinct σ θ ν r κ chosen))))
  | .lam A t, h, _, _, _, ν, r, κ, chosen =>
    .trans (by kernel_rfl) (DeduktiLogicSource.Lam_at σ (meaning_encode other A h.1 ν r κ chosen)
      ((meaning_encode other t h.2 (liftVarMap (Ty.subst σ) ν [expr]) (fun s x => .succ (r s x)) (liftSub κ [expr])
        chosen.bound).trans (congrArg (DeduktiLogicSource.encode · t) (meaning_bound distinct σ θ ν r κ chosen))))
  | .app f a, h, _, _, _, ν, r, κ, chosen =>
    .trans (by kernel_rfl) (DeduktiLogicSource.App_at σ (meaning_encode other f h.1 ν r κ chosen)
      (meaning_encode other a h.2 ν r κ chosen))

/-- The terms that an instance of an inference chooses for the indices. -/
abbrev chosenTerms (chosen : Choice F []) : DeduktiLogicSource.Choice Ω := fun i =>
  meaning distinct σ θ (mapVar (Ty.subst σ)) (fun _ x => x) (empty (names cs)) (chosen i)

theorem equation_meaning (other : Others F) (chosen : Choice F []) {l r : LF.Term} (hl : Over (· ∈ cs) l)
    (hr : Over (· ∈ cs) r) : (toLogic distinct).judgment (supply θ (unit (names cs)) (empty (names cs))
      (strictAt σ (written (encode other chosen l) (encode other chosen r)))) =
        equation (js := DeduktiLogicSource.judgments)
          (DeduktiLogicSource.encode (chosenTerms distinct σ θ chosen) l)
          (DeduktiLogicSource.encode (chosenTerms distinct σ θ chosen) r) :=
  .trans (by kernel_rfl) (DeduktiLogicSource.equation_at σ
    (meaning_encode distinct σ θ other l hl (mapVar (Ty.subst σ)) (fun _ x => x) (empty (names cs)) chosen)
    (meaning_encode distinct σ θ other r hr (mapVar (Ty.subst σ)) (fun _ x => x) (empty (names cs)) chosen))

theorem typed_meaning (other : Others F) (chosen : Choice F []) {t A : LF.Term} (ht : Over (· ∈ cs) t)
    (hA : Over (· ∈ cs) A) : (toLogic distinct).judgment (supply θ (unit (names cs)) (empty (names cs))
      (strictAt σ (typed (encode other chosen t) (encode other chosen A)))) =
        DeduktiLogicSource.typed (DeduktiLogicSource.encode (chosenTerms distinct σ θ chosen) t)
          (DeduktiLogicSource.encode (chosenTerms distinct σ θ chosen) A) :=
  .trans (by kernel_rfl) (DeduktiLogicSource.typed_at σ
    (meaning_encode distinct σ θ other t ht (mapVar (Ty.subst σ)) (fun _ x => x) (empty (names cs)) chosen)
    (meaning_encode distinct σ θ other A hA (mapVar (Ty.subst σ)) (fun _ x => x) (empty (names cs)) chosen))
end

/-! ## Choosing the unknowns -/

theorem exists_values {F : Frame (Constructor.signature (Terms cs) U)} (flat : ∀ n, F.arity n = ([], expr))
    (σ : U → Ty H V) {Ω : List (Ty H V)} (κ : F.Names → T (names (V := V) cs) Ω expr) :
    ∃ θ : OpenAssignment ((SortInstantiation.change (Terms cs) Judged σ).frame F).arity (names (V := V) cs).arity Ω,
      ∀ n, (kernel! value σ θ (mapVar (Ty.subst σ)) (unit (names cs)) (empty (names cs))
        (nullary (Γ := []) n (flat n)) : T (names (V := V) cs) Ω expr) = κ n := by
  obtain ⟨N, a⟩ := F
  obtain rfl : a = fun _ => ([], expr) := funext flat
  exact ⟨fun n => kernel! κ n, fun n => Eq.trans (by kernel_rfl) (written_eq (κ n))⟩

/-- **For any terms there is an instance of an equation that chooses them.** -/
theorem exists_chosen (distinct : cs.Nodup) {rules : List (Scheme H ParametricDecode.Rule)} (xs : List String)
    (σ : Parameter [] → Ty H V) {Ω : List (Ty H V)} (κ : DeduktiLogicSource.Choice (V := V) Ω) :
    ∃ θ : OpenAssignment ((SortInstantiation.change (Terms cs) Judged σ).frame (frame (scope cs rules xs))).arity
      (names (V := V) cs).arity Ω, ∀ i < xs.length, chosenTerms distinct σ θ (unknown xs) i = κ i := by
  obtain ⟨θ, found⟩ := exists_values (F := frame (scope cs rules xs)) unknown_arity σ
    fun n => (fromLogic cs).term (κ (xs.length - 1 - n.val))
  refine ⟨θ, fun i h => ?_⟩
  have same : unknown (cs := cs) (rules := rules) xs i = nullary (F := frame (scope cs rules xs)) (Γ := [])
      ⟨xs.length - 1 - i, by simp only [scope, List.length_map]; omega⟩ (unknown_arity _) := dite_eq_left h
  refine (congrArg (meaning distinct σ θ _ _ _) same).trans ((congrArg (toLogic distinct).term (found _)).trans ?_)
  refine (Symbols.term_undone (toLogic_undoes distinct) _).trans (congrArg κ ?_)
  change xs.length - 1 - (xs.length - 1 - i) = i
  omega

/-! ## The inferences of the one side on the other -/

/-- All premises in the logic are judgments. -/
theorem plain_inferences : ∀ r ∈ DeduktiLogicSource.inferences, Plain r := by
  simp only [DeduktiLogicSource.inferences, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A judgment of the logic, written on the page, is the judgment from which it came. -/
theorem judgment_fromLogic (distinct : cs.Nodup) {Γ : List (Ty H V)} {j : J (names cs) Γ}
    {k : DeduktiLogicSource.J DeduktiLogicSource.names Γ} (same : (toLogic distinct).judgment j = k) :
    j = (fromLogic cs).judgment k :=
  (Symbols.judgment_undone (fromLogic_undoes distinct) j).symm.trans (congrArg (fromLogic cs).judgment same)

section
variable [DecidableEq V] {X : Text} {rules : List (Scheme H ParametricDecode.Rule)}
  {C : GuardedPremises.Interpretation (names (V := V) X.declared)}
  {C' : GuardedPremises.Interpretation (DeduktiLogicSource.names (V := V))}

/-- **What the page says is true of the logic with the signature.** -/
theorem holds_toLogic (proper : X.Proper) {D : Query DeduktiLogicSource.Judged DeduktiLogicSource.names → Prop}
    (logic : ∀ r ∈ DeduktiLogicSource.inferences, r.Holds DeduktiLogicSource.names C' D)
    (declared : Instances.Holds (Declared X.theory) D) :
    ∀ r ∈ X.inferences rules, r.Holds (names X.declared) C fun q => D ((toLogic proper.distinct).sequent q) := by
  intro r mem
  rcases List.mem_append.mp mem with mem | mem
  · rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨r, inside, rfl⟩ := List.mem_map.mp mem
      exact SimpleTypes.reading_of_holds (rules := rules) (operations := constructors X.declared)
        (ι := fun U => operations U) (plain_inferences r inside) (toLogic proper.distinct)
        (toLogic_agrees proper.distinct) (logic r inside)
    · obtain ⟨e, inside, rfl⟩ := List.mem_map.mp mem
      refine fun Ω σ θ hs _ => (conclusion_strict (D := fun q => D ((toLogic proper.distinct).sequent q)) σ θ hs _
        rfl).mpr ?_
      have known := (proper.equations e inside).2
      refine cast (congrArg (fun j => D ⟨Ω, (toLogic proper.distinct).facts hs, j⟩)
        (equation_meaning proper.distinct σ θ none' (unknown e.1) known.1 known.2).symm) ?_
      exact declared [] _ (.rule (r := ⟨e.2.1, e.2.2⟩) _ _ ⟨e, inside, rfl⟩)
        fun _ impossible => absurd impossible List.not_mem_nil
  · obtain ⟨d, inside, rfl⟩ := List.mem_map.mp mem
    refine fun Ω σ θ hs _ => (conclusion_strict (D := fun q => D ((toLogic proper.distinct).sequent q)) σ θ hs _
      rfl).mpr ?_
    refine cast (congrArg (fun j => D ⟨Ω, (toLogic proper.distinct).facts hs, j⟩)
      (typed_meaning proper.distinct σ θ none' (fun _ => sort type) (t := .con d.1)
        (List.mem_map_of_mem inside) (proper.types d inside).2).symm) ?_
    exact declared [] _ (.constant _ _ (lookup_of_mem proper.distinct inside))
      fun _ impossible => absurd impossible List.not_mem_nil

variable {D : Query (ParametricSource.relations (page X.declared rules)) (names (V := V) X.declared) → Prop}

/-- The inference for the type of a constant gives every instance of what the signature says. -/
theorem type_fromLogic (proper : X.Proper) {d : String × LF.Term} (inside : d ∈ X.constants)
    (holds : (typeReading rules d).Holds (names X.declared) C D) {Γ : List (Ty H V)}
    (hs : Facts DeduktiLogicSource.Judged DeduktiLogicSource.names Γ) (κ : DeduktiLogicSource.Choice Γ) :
    D ⟨Γ, (fromLogic X.declared).facts hs, (fromLogic X.declared).judgment
      (DeduktiLogicSource.typed (DeduktiLogicSource.constant d.1) (DeduktiLogicSource.encode κ d.2))⟩ := by
  let θ : OpenAssignment ((SortInstantiation.change (Terms X.declared) Judged noSorts).frame
    (frame (scope X.declared rules []))).arity (names (V := V) X.declared).arity Γ := fun n => (show Fin 0 from n).elim0
  have said := (typed_meaning proper.distinct noSorts θ none' (fun _ => sort type) (t := .con d.1)
    (List.mem_map_of_mem inside) (proper.types d inside).2).trans (congrArg (DeduktiLogicSource.typed _)
      (DeduktiLogicSource.encode_congr (κ' := κ) (proper.types d inside).1
        fun _ impossible => absurd impossible (Nat.not_lt_zero _)))
  exact (conclusion_strict (D := D) noSorts θ ((fromLogic X.declared).facts hs) (typeReading rules d).body.2
    (judgment_fromLogic proper.distinct said)).mp
      (holds Γ noSorts θ _ fun _ impossible => absurd impossible List.not_mem_nil)

/-- The inference for an equation gives every instance of it. -/
theorem equation_fromLogic (proper : X.Proper) {e : List String × LF.Term × LF.Term} (inside : e ∈ X.equations)
    (holds : (equationReading rules e).Holds (names X.declared) C D) {Γ : List (Ty H V)}
    (hs : Facts DeduktiLogicSource.Judged DeduktiLogicSource.names Γ) (κ : DeduktiLogicSource.Choice Γ) :
    D ⟨Γ, (fromLogic X.declared).facts hs, (fromLogic X.declared).judgment
      (equation (js := DeduktiLogicSource.judgments) (DeduktiLogicSource.encode κ e.2.1)
        (DeduktiLogicSource.encode κ e.2.2))⟩ := by
  obtain ⟨closed, known⟩ := proper.equations e inside
  obtain ⟨θ, chosen⟩ := exists_chosen proper.distinct (rules := rules) e.1 noSorts κ
  have said := (equation_meaning proper.distinct noSorts θ none' (unknown e.1) known.1 known.2).trans
    (congrArg₂ (equation (js := DeduktiLogicSource.judgments)) (DeduktiLogicSource.encode_congr closed.1 chosen)
      (DeduktiLogicSource.encode_congr closed.2 chosen))
  exact (conclusion_strict (D := D) noSorts θ ((fromLogic X.declared).facts hs) (equationReading rules e).body.2
    (judgment_fromLogic proper.distinct said)).mp
      (holds Γ noSorts θ _ fun _ impossible => absurd impossible List.not_mem_nil)

/-- **What the logic says is true of the page.** -/
theorem holds_fromLogic (proper : X.Proper) (holds : ∀ r ∈ X.inferences rules, r.Holds (names X.declared) C D) :
    (∀ r ∈ DeduktiLogicSource.inferences, r.Holds DeduktiLogicSource.names C'
      fun q => D ((fromLogic X.declared).sequent q)) ∧
    Instances.Holds (Declared X.theory) fun q => D ((fromLogic X.declared).sequent q) := by
  constructor
  · intro r inside
    exact SimpleTypes.holds_of_reading (rules := rules) (operations := constructors X.declared)
      (ι := fun U => operations U) (plain_inferences r inside) (fromLogic X.declared) fromLogic_agrees
      (holds _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem inside))))
  · rintro _ _ (⟨hs, κ, found⟩ | ⟨_, _, found⟩ | ⟨hs, κ, e, inside, rfl⟩) _
    · exact type_fromLogic proper (mem_of_lookup found)
        (holds _ (List.mem_append_right _ (List.mem_map_of_mem (mem_of_lookup found)))) hs κ
    · cases found
    · exact equation_fromLogic proper inside
        (holds _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem inside)))) hs κ
end

/-! ## Derivations on both sides -/

/-- **What the page with the theory derives**: its equations generate `==`, and nothing else is added to what the page
says. -/
abbrev Text.Derives [DecidableEq V] (X : Text) (rules : List (Scheme H ParametricDecode.Rule))
    (C : GuardedPremises.Interpretation (names (V := V) X.declared)) :=
  DerivesWith (FamilyFormation.reconstructed (page X.declared rules)) (names X.declared) C EqualityLaw

section
variable [DecidableEq V] {X : Text} {rules : List (Scheme H ParametricDecode.Rule)} (proper : X.Proper)
  (read : FamilyFormation.readings (page X.declared rules) = .ok (X.inferences rules))
  {C : GuardedPremises.Interpretation (names (V := V) X.declared)}
  {C' : GuardedPremises.Interpretation (DeduktiLogicSource.names (V := V))}
include proper read

/-- A derivation on the page of the theory is one of the logic with the signature. -/
theorem derives_toLogic {q : Query (ParametricSource.relations (page X.declared rules)) (names X.declared)}
    (derived : X.Derives rules C q) :
    DeduktiLogicSource.Derives X.theory C' ((toLogic proper.distinct).sequent q) := by
  obtain ⟨closed, further⟩ := derivesWith_closed (FamilyFormation.reconstructed DeduktiLogicSource.signature)
    DeduktiLogicSource.names C' (EqualityLaw ⊔ Declared X.theory)
  obtain ⟨hypothesis, logic⟩ := (closed_iff_readings DeduktiLogicSource.inferences_read _ C' _).mp closed
  obtain ⟨equality, declared⟩ := (Instances.holds_sup _ _ _).mp further
  exact (derivesWith_iff_readings read _ C EqualityLaw q).mp derived _
    (fun mem => hypothesis (List.mem_map_of_mem mem)) (holds_toLogic proper logic declared)
    ((FamilyFormation.equality_iff _).mpr
      ((toLogic proper.distinct).equality ((FamilyFormation.equality_iff _).mp equality)))

/-- A derivation of the logic with the signature is one on the page of the theory. -/
theorem derives_fromLogic {q : Query DeduktiLogicSource.Judged (DeduktiLogicSource.names (V := V))}
    (derived : DeduktiLogicSource.Derives X.theory C' q) : X.Derives rules C ((fromLogic X.declared).sequent q) := by
  obtain ⟨closed, further⟩ :=
    derivesWith_closed (FamilyFormation.reconstructed (page X.declared rules)) (names X.declared) C EqualityLaw
  obtain ⟨hypothesis, holds⟩ := (closed_iff_readings read _ C _).mp closed
  obtain ⟨logic, declared⟩ := holds_fromLogic (C' := C') proper holds
  exact (derivesWith_iff_readings DeduktiLogicSource.inferences_read _ C' _ q).mp derived _
    (fun mem => hypothesis (List.mem_map_of_mem mem)) logic
    ((Instances.holds_sup _ _ _).mpr ⟨(FamilyFormation.equality_iff _).mpr
      ((fromLogic X.declared).equality ((FamilyFormation.equality_iff _).mp further)), declared⟩)

/-- **The page with the theory and the logic with the signature derive the same sequents.** -/
theorem derives_iff {q : Query DeduktiLogicSource.Judged (DeduktiLogicSource.names (V := V))} :
    X.Derives rules C ((fromLogic X.declared).sequent q) ↔ DeduktiLogicSource.Derives X.theory C' q :=
  ⟨fun derived => cast (congrArg (DeduktiLogicSource.Derives X.theory C')
      (Symbols.sequent_undone (toLogic_undoes proper.distinct) q)) (derives_toLogic proper read derived),
    derives_fromLogic proper read⟩
end

/-! ## Terms of the calculus on the page -/

section
variable {Γ : List (Ty H V)}

/-- A constant that the theory does not have is a name. The page says nothing about it. -/
def named : Others (names (V := V) cs) := fun _ c => .op (.inr (.mk c)) .nil

/-- The variables of a context as expressions. Indices beyond the context are never used. -/
def variableAt : (Δ : Ctx) → Choice (names (V := V) cs) (scopeOf Δ)
  | [] => fun _ => sort type
  | _ :: Δ => (variableAt Δ).bound

/-- **A term of the calculus as an expression of the page**, in a context. -/
def expression (Δ : Ctx) (t : LF.Term) : T (names (V := V) cs) (scopeOf Δ) expr := encode named (variableAt Δ) t

/-- The hypothesis `x ∈ A` for every variable of the context. -/
def hypotheses : (Δ : Ctx) → Facts Judged (names (V := V) cs) (scopeOf Δ)
  | [] => []
  | A :: Δ => typed (.var .zero) (weaken (S := ParameterTerms (Terms cs) (names cs)) (expression Δ A)) ::
      below expr (hypotheses Δ)

theorem fromLogic_constant (c : String) (κ : Choice (names (V := V) cs) Γ) :
    (fromLogic cs).term (DeduktiLogicSource.constant (V := V) (Γ := Γ) c) = encode named κ (.con c) := by
  by_cases h : c ∈ cs
  · exact (op_same (S := ParameterTerms (Terms cs) (names cs)) (as := []) (pageSymbol_mem h)
      (constant_places c) (symbol_places _) .nil).trans (encode_declared named κ h).symm
  · exact (op_same (S := ParameterTerms (Terms cs) (names cs)) (as := []) (pageSymbol_other h)
      (constant_places c) (name_places ⟨c, h⟩) .nil).trans (encode_other named κ h).symm

theorem fromLogic_bound (κ : DeduktiLogicSource.Choice Γ) :
    (fun i => (fromLogic (V := V) cs).term (DeduktiLogicSource.Choice.bound κ i)) =
      Choice.bound fun i => (fromLogic cs).term (κ i) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => exact (fromLogic cs).term_weaken (κ i)

/-- **What is written for the logic goes over into what is written on the page.** -/
theorem fromLogic_encode : (t : LF.Term) → {Γ : List (Ty H V)} → (κ : DeduktiLogicSource.Choice Γ) →
    (fromLogic cs).term (DeduktiLogicSource.encode κ t) = encode named (fun i => (fromLogic cs).term (κ i)) t
  | .var _, _, _ => rfl
  | .con c, _, _ => fromLogic_constant c _
  | .srt .type, _, _ => rfl
  | .srt .kind, _, _ => rfl
  | .pi A P, _, κ => congrArg₂ Pi (fromLogic_encode A κ)
      ((fromLogic_encode P κ.bound).trans (congrArg (encode named · P) (fromLogic_bound κ)))
  | .lam A t, _, κ => congrArg₂ Lam (fromLogic_encode A κ)
      ((fromLogic_encode t κ.bound).trans (congrArg (encode named · t) (fromLogic_bound κ)))
  | .app f a, _, κ => congrArg₂ App (fromLogic_encode f κ) (fromLogic_encode a κ)

theorem fromLogic_variableAt : ∀ Δ : Ctx,
    (fun i => (fromLogic cs).term (DeduktiLogicSource.variableAt (V := V) Δ i)) = variableAt Δ
  | [] => rfl
  | _ :: Δ => (fromLogic_bound _).trans (congrArg Choice.bound (fromLogic_variableAt Δ))

theorem fromLogic_expression (Δ : Ctx) (t : LF.Term) :
    (fromLogic cs).term (DeduktiLogicSource.encode (V := V) (DeduktiLogicSource.variableAt Δ) t) = expression Δ t :=
  (fromLogic_encode t _).trans (congrArg (encode named · t) (fromLogic_variableAt Δ))

theorem fromLogic_hypotheses : ∀ Δ : Ctx,
    (fromLogic cs).facts (DeduktiLogicSource.hypotheses (V := V) Δ) = hypotheses Δ
  | [] => rfl
  | A :: Δ => congrArg₂ List.cons (congrArg (typed (.var .zero)) (((fromLogic cs).term_weaken _).trans
      (congrArg (weaken (S := ParameterTerms (Terms cs) (names cs))) (fromLogic_expression Δ A))))
      (((fromLogic cs).facts_weaken [expr] _).trans (congrArg (below expr) (fromLogic_hypotheses Δ)))
end

/-! ## The agreement -/

section
variable [DecidableEq V] {X : Text} {rules : List (Scheme H ParametricDecode.Rule)} (proper : X.Proper)
  (read : FamilyFormation.readings (page X.declared rules) = .ok (X.inferences rules))
  (C : GuardedPremises.Interpretation (names (V := V) X.declared)) {Δ : Ctx} (context : InScope Δ)

theorem closedBodies (X : Text) : X.theory.ClosedBodies := fun _ _ found => nomatch found

include proper

theorem closedTypes : X.theory.ClosedTypes := fun _ _ found => (proper.types _ (mem_of_lookup found)).1

include read context

/-- **A theory on Dedukti's page is this theory in the λΠ-calculus modulo rewriting.** Let the page be extended by
constants with their types and by equations. For every context, term and type, it derives `t ∈ A` from the hypotheses of
the context exactly when `t` has the type `A` in this context, modulo the equations. The constants are operations of the
page. A constant that the theory does not declare is a name, about which the page says nothing; on the other side it has
no type. -/
theorem agreement {t A : LF.Term} (term : LF.WellScoped Δ.length t) (type : LF.WellScoped Δ.length A) :
    X.Derives rules C ⟨scopeOf Δ, hypotheses Δ, typed (expression Δ t) (expression Δ A)⟩ ↔
      LambdaPiModulo X.theory Δ t A := by
  refine Iff.trans (Iff.of_eq (congrArg (X.Derives rules C) ?_)) ((derives_iff proper read).trans
    (DeduktiLogicSource.agreement (V := V) anyInterpretation (closedBodies X) (closedTypes proper) context term
      type))
  exact (FamilyFormation.query (fromLogic_hypotheses Δ)
    (congrArg₂ typed (fromLogic_expression Δ t) (fromLogic_expression Δ A))).symm

/-- `l == r` on the page is convertibility modulo β and the equations. -/
theorem agreement_equal {l r : LF.Term} (left : LF.WellScoped Δ.length l) (right : LF.WellScoped Δ.length r) :
    X.Derives rules C ⟨scopeOf Δ, hypotheses Δ, equation (expression Δ l) (expression Δ r)⟩ ↔ Conv X.theory l r := by
  refine Iff.trans (Iff.of_eq (congrArg (X.Derives rules C) ?_)) ((derives_iff proper read).trans
    (DeduktiLogicSource.agreement_equal (V := V) anyInterpretation (closedBodies X) (closedTypes proper) context left
      right))
  exact (FamilyFormation.query (fromLogic_hypotheses Δ) (congrArg₂ (equation (js := judgments))
    (fromLogic_expression Δ l) (fromLogic_expression Δ r))).symm

/-- **The translated page is the theory as well.** The program that the general translation of definitions gives for the
page answers `t ∈ A` exactly when `t` has the type `A`. -/
theorem execution_agreement {t A : LF.Term} (term : LF.WellScoped Δ.length t) (type : LF.WellScoped Δ.length A) :
    (∃ tree, CallReturn.Evaluation
      (programWith (FamilyFormation.reconstructed (page X.declared rules)) (names X.declared) C EqualityLaw)
      (.call ⟨scopeOf Δ, hypotheses Δ, typed (expression Δ t) (expression Δ A)⟩) () tree) ↔
      LambdaPiModulo X.theory Δ t A :=
  (executionWith_iff _ _ _ _ _).trans (agreement proper read C context term type)
end

end Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.Theories
