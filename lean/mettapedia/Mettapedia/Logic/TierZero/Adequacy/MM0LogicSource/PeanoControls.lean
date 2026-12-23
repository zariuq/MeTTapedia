module

public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.PeanoTrue
public import Mettapedia.GSLT.Compilation.Correctness.StructuralEquality

/-!
# Theorems and non-theorems of the Peano page

`file_arithmetic`: what the theory of the file derives is closed under the core, equality and the axioms of the table.
So the page can be used to prove theorems of MM0. The example unfolds a definition below a quantifier: the page derives
`A. x suc x != 0`, by `==` it derives `A. x ~ suc x = 0`, and by `peano_agreement` MM0 proves this
(`unfolded_provable`).

`true_of_provable`: a theorem that MM0 proves from the axioms of `peano.mm0` is true of the natural numbers, whatever
its variables stand for. This also goes through the page: by `peano_agreement` the page derives the theorem, and by
`file_true` what the page derives is true. Two statements that are therefore not provable:

* `0 = suc 0` (`zero_not_one`). So MM0 does not prove every formula from these axioms.
* `x = 0 -> A. x x = 0` (`not_generalized`). It is `ax_5`, `p -> A. x p`, with `x = 0` for `p`. The declaration of
  `ax_5` does not allow it, since `p` is a formula without `x`. On the page `x` is not among the arguments of `p`, and
  the page does not derive it either (`page_not_generalized`).

`closed_needed`: the condition of `peano_agreement` on the hypotheses cannot be left out. MM0 proves `A. x x = 0` from the
hypothesis `x = 0` by `ax_gen`, and the page does not derive this.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Peano
open Mettapedia.Languages.MM0.Kernel hiding Theory
open Mettapedia.Languages.MM0.Kernel.Preterm
open Mettapedia.Languages.MM0.GSLTPresentation
open Mettapedia.Languages.MM0.GSLTCompleteness (GroundRegular)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts)
open FamilyFormation (Instances DerivesWith EqualityLaw Equality equation)
open Meaning (Of)

/-! ## Deriving on the page -/

section
variable {V : Type} {B : Frame (Constructor.signature (Terms constructors) V)} {Ω : List (Ty H V)}

/-- **What the theory of the file derives is closed under the core, equality and the axioms of the table.** -/
theorem file_arithmetic [DecidableEq V] {C : GuardedPremises.Interpretation B} :
    Arithmetic fun q => DerivesWith (FamilyFormation.reconstructed signature) B C EqualityLaw q := by
  refine (congrArg Arithmetic (funext fun q => propext (file_theory EqualityLaw q))).mpr ?_
  obtain ⟨core, holds⟩ := derives_closed (B := B) (C := C) (cs := constructors) (I := EqualityLaw ⊔ filePage.Written Λ B)
  obtain ⟨equality, written⟩ := (Instances.holds_sup _ _ _).mp holds
  exact ⟨core, (FamilyFormation.equality_iff _).mp equality, written_of_added (table_from_file written
    fun hs _ p derived => dummy_admissible Λ file_axioms_plain p Zero derived)⟩

variable {D : Query Judged B → Prop}

/-- Equal formulas are equal below a quantifier. -/
theorem al_equal (equality : Equality (js := coreJudgments) D) {p q : E B (sortOf nat :: Ω) wff} {hs : Facts Judged B Ω}
    (same : D ⟨sortOf nat :: Ω, weakened [sortOf nat] hs, equation (js := coreJudgments) p q⟩) :
    D ⟨Ω, hs, equation (js := coreJudgments) (Al p) (Al q)⟩ := by
  have h := equality.congr (hs := hs) (s := Λ.srt wff)
    (.inl (Λ.map.opMap ⟨5, ⟨[.bound nat, may wff {0}], wff, ∅⟩, by kernel_rfl, rfl⟩))
    (xs := kernel! (Args.cons (S := Sg B) (bs := [sortOf nat]) p .nil))
    (ys := kernel! (Args.cons (S := Sg B) (bs := [sortOf nat]) q .nil))
    (fun r mem => by
      have mem : r ∈ [(⟨sortOf nat :: Ω, weakened [sortOf nat] hs, equation (js := coreJudgments) p q⟩ : Query Judged B)] :=
        kernel! mem
      exact List.mem_singleton.mp mem ▸ same)
  exact kernel! h

/-- **A definition is unfolded below a quantifier**: from `A. x suc x != 0` to `A. x ~ suc x = 0`. -/
theorem unfolded_below (s : Arithmetic D) : Holds D (Al (No (Eq (Suc new) Zero)) : E B Ω wff) := fun hs =>
  s.core.conversion hs (Al (Ne (Suc new) Zero)) _ (ax_gen s.written (peano1 s.written new) hs)
    (al_equal s.equality (ne_def s.written (Suc new) Zero _))
end

/-! ## From the page to MM0 -/

section
variable {V W : Type} {e : W → List Nat × Nat} {Ω : List (Ty H V)}

/-- A term of the table has the same meaning on the page. -/
theorem means_embed (names : W → List Meaning → Meaning) {Γ : List Nat} {s : Nat} (κ : VarMap Λ.map.sortMap Γ Ω)
    (t : TableTerm peano.termSignature e Γ s) (ν : Valuation Ω Meaning) :
    means names (Λ.embed κ t) ν = value (withNames standardTable names) t fun s v => ν (Λ.srt s) (κ s v) :=
  value_mapTerm (A := withNames standardTable names) (B := withNames standardPage names) (Λ.map.withFamily e)
    (fun {s} o _ => match s, o with
      | _, .inl _ => rfl
      | _, .inr (.mk _) => rfl) κ t ν
end

/-- Meanings of no variables. -/
def noMeaning {Srt : Type} : Valuation ([] : List Srt) Meaning := fun _ v => nomatch v

/-- The bound variables of a context, with given meanings. -/
abbrev standing (ctx : Context) (vs : Nat → Meaning) : Valuation (sorts ctx (boundPositions ctx) ++ []) Meaning :=
  MM0LogicSource.under _ vs noMeaning

/-- The core has no conditions that a frame would have to interpret, so any interpretation will do. -/
def anyInterpretation {V : Type} [DecidableEq V] (ctx : Context) :
    GuardedPremises.Interpretation (contextNames (V := V) Λ ctx) where
  elements :=
    letI : DecidableEq (Schemes.ofList constructors).Site := inferInstanceAs (DecidableEq (Fin constructors.length))
    letI : DecidableEq (contextNames (V := V) Λ ctx).Names := inferInstanceAs (DecidableEq (Fin (regularPositions ctx).length))
    PremiseValues.canonical _
  atom _ := none

section
variable {ctx : Context} {hyps : List Preterm}

/-- `peano_agreement` for the literal sequent of a theorem. -/
theorem literal_agreement {V : Type} [DecidableEq V] {C : GuardedPremises.Interpretation (contextNames (V := V) Λ ctx)}
    {e : Preterm} (context : Context.check peano.sortSignature ctx = true) (ground : GroundRegular ctx)
    (formed : (literalStatement peano.termSignature ctx hyps e).isSome = true)
    (closed : ∀ h ∈ hyps, FreeVars peano.termSignature ctx h ∅) :
    DerivesWith (FamilyFormation.reconstructed signature) (contextNames Λ ctx) C EqualityLaw
      (((literalStatement peano.termSignature ctx hyps e).get formed).sequent Λ) ↔ Provable peano ctx hyps e :=
  peano_agreement ((Context.check_iff _ _).mp context) ground
    (literalStatement_states peano_uses (Option.some_get formed).symm) closed

/-- **What MM0 proves from the axioms of `peano.mm0` is true of the natural numbers**, for all meanings `names` of the
regular variables and all meanings `vs` of the bound variables. -/
theorem true_of_provable (wellFormed : Context.WellFormed peano.sortSignature ctx) (ground : GroundRegular ctx)
    {t : Statement peano.termSignature ctx} {e : Preterm} (said : t.States peano.definitions hyps e)
    (closed : ∀ h ∈ hyps, FreeVars peano.termSignature ctx h ∅) (provable : Provable peano ctx hyps e)
    {names : Fin (regularPositions ctx).length → List Meaning → Meaning} (named : ∀ i vs, Of (unknowns ctx i).2 (names i vs))
    {vs : Nat → Meaning} (of : ∀ j s, (sorts ctx (boundPositions ctx))[j]? = some s → Of s (vs j))
    (given : ∀ h ∈ t.hypotheses, (value (withNames standardTable names) h.2 (standing ctx vs)).holds) :
    (value (withNames standardTable names) t.conclusion (standing ctx vs)).holds := by
  have derived := (peano_agreement (V := Empty) (C := anyInterpretation ctx) wellFormed ground said closed).mpr provable
  have good : Good (V := Empty) (MM0LogicSource.under ((sorts ctx (boundPositions ctx)).map Λ.map.sortMap) vs noMeaning) :=
    Good.list (fun _ v => nomatch (show Var [] _ from v)) _ _ of
  have reads : ∀ {s : Nat} (t : TableTerm peano.termSignature (unknowns ctx) (sorts ctx (boundPositions ctx) ++ []) s),
      means (V := Empty) names (Λ.embed (Λ.variables ctx) t)
          (MM0LogicSource.under ((sorts ctx (boundPositions ctx)).map Λ.map.sortMap) vs noMeaning) =
        value (withNames standardTable names) t (standing ctx vs) := by
    intro s t
    refine (means_embed names _ t _).trans (congrArg (value _ t) (funext fun s => funext fun v => ?_))
    refine (under_liftVarMap Λ.map.sortMap noVariables noMeaning _ vs s v).trans ?_
    exact congrArg (fun ν => MM0LogicSource.under _ vs ν s v) (funext fun _ => funext fun v => nomatch v)
  refine (congrArg Meaning.holds (reads t.conclusion)).mp ((file_true named derived).2 _ good fun j mem => ?_)
  obtain ⟨h, inside, rfl⟩ := List.mem_map.mp mem
  exact (congrArg Meaning.holds (reads h.2)).mpr (given h inside)
end

/-! ## Examples -/

/-- **MM0 proves `A. x ~ suc x = 0` from the axioms of `peano.mm0`**, because the page derives it. -/
theorem unfolded_provable : Provable peano [.bound nat] [] (al 0 (no (eq (suc (v 0)) zero))) :=
  (literal_agreement (hyps := []) (V := Empty) (C := anyInterpretation _) (by decide +kernel) (by simp [GroundRegular])
    (by kernel_rfl) (fun _ h => nomatch h)).mp
      (kernel! unfolded_below (file_arithmetic (V := Empty) (C := anyInterpretation [.bound nat])) (Ω := [sortOf nat]) [])

/-- **MM0 does not prove `0 = suc 0` from the axioms of `peano.mm0`**, so it does not prove every formula from them. -/
theorem zero_not_one : ¬ Provable peano [] [] (eq zero (suc zero)) := by
  intro provable
  have said : ((literalStatement peano.termSignature [] [] (eq zero (suc zero))).get (by kernel_rfl)).States
      peano.definitions [] (eq zero (suc zero)) := literalStatement_states peano_uses (Option.some_get _).symm
  have holds := true_of_provable ((Context.check_iff _ _).mp (by decide +kernel)) (by simp [GroundRegular]) said
    (fun _ h => nomatch h) provable (names := fun _ _ => .number 0) (fun i => nomatch (show Fin 0 from i))
    (vs := fun _ => .number 0) (fun _ _ known => nomatch known) (fun _ h => nomatch h)
  exact absurd (kernel! holds : (0 : Nat) = 0 + 1) (by decide)

/-- **MM0 does not prove `x = 0 -> A. x x = 0` from the axioms of `peano.mm0`**: `ax_5`, `p -> A. x p`, is only for
formulas without `x`. -/
theorem not_generalized : ¬ Provable peano [.bound nat] [] (im (eq (v 0) zero) (al 0 (eq (v 0) zero))) := by
  intro provable
  have said : ((literalStatement peano.termSignature [.bound nat] [] (im (eq (v 0) zero) (al 0 (eq (v 0) zero)))).get
      (by kernel_rfl)).States peano.definitions [] (im (eq (v 0) zero) (al 0 (eq (v 0) zero))) :=
    literalStatement_states peano_uses (Option.some_get _).symm
  have holds := true_of_provable ((Context.check_iff _ _).mp (by decide +kernel)) (by simp [GroundRegular]) said
    (fun _ h => nomatch h) provable (names := fun _ _ => .number 0) (fun i => nomatch (show Fin 0 from i))
    (vs := fun _ => .number 0) (fun j s known => by
      have same : s ∈ [nat] := List.mem_of_getElem? (kernel! known : ([nat] : List Nat)[j]? = some s)
      obtain rfl := List.mem_singleton.mp same
      exact ⟨0, rfl⟩) (fun _ h => nomatch h)
  exact absurd ((kernel! holds : (0 : Nat) = 0 → ∀ n : Nat, n = 0) rfl 1) (by decide)

/-- **The page does not derive it either.** -/
theorem page_not_generalized {V : Type} [DecidableEq V]
    {C : GuardedPremises.Interpretation (contextNames (V := V) Λ [.bound nat])} :
    ¬ DerivesWith (FamilyFormation.reconstructed signature) (contextNames Λ [.bound nat]) C EqualityLaw
      ⟨[sortOf nat], [], theoremOf (Im (Eq new Zero) (Al (Eq new Zero)))⟩ := fun derived =>
  not_generalized ((literal_agreement (hyps := []) (C := C) (by decide +kernel) (by simp [GroundRegular]) (by kernel_rfl)
    (fun _ h => nomatch h)).mp (kernel! derived))

/-! ## A hypothesis about a variable -/

/-- **MM0 proves `A. x x = 0` from the hypothesis `x = 0`**, by `ax_gen`. -/
theorem hypothesis_generalized : Provable peano [.bound nat] [eq (v 0) zero] (al 0 (eq (v 0) zero)) :=
  ⟨[], List.forall_mem_nil _, .theoremApp (index := 5) (decl := ⟨[.bound nat, may wff {0}], [v 1], al 0 (v 1)⟩)
    (as := [v 0, eq (v 0) zero]) (inst := ⟨[eq (v 0) zero], al 0 (eq (v 0) zero)⟩) (by kernel_rfl)
    ((TheoremDecl.instantiate_eq_some_iff _ _ _ _ _).mp (by kernel_reflexivity))
    (List.forall_mem_singleton.mpr (.hypothesis (.head _)))⟩

/-- **The page does not derive it**: there the hypothesis is about one number, and it is true of `0`. -/
theorem page_hypothesis_not_generalized {V : Type} [DecidableEq V]
    {C : GuardedPremises.Interpretation (contextNames (V := V) Λ [.bound nat])} :
    ¬ DerivesWith (FamilyFormation.reconstructed signature) (contextNames Λ [.bound nat]) C EqualityLaw
      ⟨[sortOf nat], [theoremOf (Eq new Zero)], theoremOf (Al (Eq new Zero))⟩ := by
  intro derived
  have good : Good (V := V) (MM0LogicSource.under [Λ.srt nat] (fun _ => .number 0) noMeaning) :=
    Good.under (fun _ v => nomatch (show Var [] _ from v)) fun s same => by
      obtain rfl : nat = s := Λ.sorts same
      exact ⟨0, rfl⟩
  have holds := (file_true (names := fun _ _ => .number 0) (fun i => nomatch (show Fin 0 from i)) derived).2 _ good
    fun j mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact kernel! (rfl : (0 : Nat) = 0)
  exact absurd ((kernel! holds : ∀ n : Nat, n = 0) 1) (by decide)

/-- **The condition on the hypotheses is needed in `peano_agreement`**: without it, there is a theorem that MM0 proves and
whose sequent the page does not derive. -/
theorem closed_needed {V : Type} [DecidableEq V] : ∃ t : Statement peano.termSignature [.bound nat],
    t.States peano.definitions [eq (v 0) zero] (al 0 (eq (v 0) zero)) ∧
      Provable peano [.bound nat] [eq (v 0) zero] (al 0 (eq (v 0) zero)) ∧
        ∀ C : GuardedPremises.Interpretation (contextNames (V := V) Λ [.bound nat]),
          ¬ DerivesWith (FamilyFormation.reconstructed signature) (contextNames Λ [.bound nat]) C EqualityLaw
            (t.sequent Λ) :=
  ⟨(literalStatement peano.termSignature [.bound nat] [eq (v 0) zero] (al 0 (eq (v 0) zero))).get (by kernel_rfl),
    literalStatement_states peano_uses (Option.some_get _).symm, hypothesis_generalized,
    fun C derived => page_hypothesis_not_generalized (V := V) (C := C) (kernel! derived)⟩

end Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Peano
