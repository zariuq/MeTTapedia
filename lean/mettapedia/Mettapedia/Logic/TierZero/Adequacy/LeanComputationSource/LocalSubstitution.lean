module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScopedConversion
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Substitution for a typed variable or a local definition

A compound argument need not have an entry in the local context.
Only two rules use a lookup as a premise. Their conclusions are exactly
the typing and comparison required of the replacement. This gives
simultaneous substitution through all the authored rules, including
ones that open further binders, without requiring a sort for the domain.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr convert)
open Elimination (inside bindsAt under)
open ContextualAssumptions (letFacts)
open GuardedPremises (Query Facts Local unit)
open SuppliedJudgments (moved)
open Ordinary (From)
open Introductions (Predicate)
open CodedDerivations
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open scoped UnseenValues
open ParametricSource (ParameterTerms)
open ContainerInstance (substitute)

namespace LocalSubstitution

variable {V : Type} {B : Frame (Constructor.signature Terms V)}
    {Γ Δ : List (Ty H V)} {D : Predicate B} {hs : Facts Judged B Γ}
    {x v a : T B Γ expr} {j : J B Γ}

/-- Where an inference asks for a binding one can also supply the
comparison it licenses. All other judgments keep their own meaning. -/
inductive Supported (D : Predicate B) (hs : Facts Judged B Γ) : J B Γ → Prop where
  | direct {j : J B Γ} : D ⟨Γ,hs,j⟩ → Supported D hs j
  | typed {x a : T B Γ expr} :
      D ⟨Γ,hs,convert x x a⟩ → Supported D hs (bindsAt noSorts x a)
  | valued {x v a : T B Γ expr} :
      D ⟨Γ,hs,convert x v a⟩ → Supported D hs (ContextualAssumptions.valueAt noSorts x v a)

abbrev Extended (D : Predicate B) (q : Query Judged B) := Supported D q.hypotheses q.conclusion

theorem Supported.original (h : Supported D hs j)
    (ty : j.head.index ≠ .inl (judgment% "lookup"))
    (val : j.head.index ≠ .inl (judgment% "vlookup")) : D ⟨Γ,hs,j⟩ := by
  cases h with
  | direct ok => exact ok
  | typed => exact (ty rfl).elim
  | valued => exact (val rfl).elim

theorem Supported.variableAt (h : Supported D hs (bindsAt noSorts x a))
    (rule : D ⟨Γ,hs,bindsAt noSorts x a⟩ → D ⟨Γ,hs,convert x x a⟩) :
    D ⟨Γ,hs,convert x x a⟩ := by
  cases h with
  | direct seen => exact rule seen
  | typed proof => exact proof

theorem Supported.atLet (h : Supported D hs (ContextualAssumptions.valueAt noSorts x v a))
    (rule : D ⟨Γ,hs,ContextualAssumptions.valueAt noSorts x v a⟩ → D ⟨Γ,hs,convert x v a⟩) :
    D ⟨Γ,hs,convert x v a⟩ := by
  cases h with
  | direct seen => exact rule seen
  | valued proof => exact proof

def sites : List Nat := evaluated% (["Var","VarZeta"].map names.idxOf)

def ordinary (c : InferenceCode) := c.premises.all fun p =>
  (judgmentOf p.judgment).all fun i => !(i == (judgment% "lookup").val || i == (judgment% "vlookup").val)

theorem consumers : ((codes.take firstOwn).zipIdx.all fun c => ordinary c.1 || sites.contains c.2) = true :=
  by kernel_reflexivity

theorem read : readings (withRules logicText (part logicText.rules sites)) =
    .ok [LocalBinding.clause.within _, ScopedConversion.localValue.within _] := by kernel_reflexivity

variable [DecidableEq V] {C : GuardedPremises.Interpretation B}

theorem lookups (holds : ∀ a ∈ part (found logicText) sites, a.Holds B C D) :
    ∀ a ∈ part (found logicText) sites, a.Holds B C (Extended D) := by
  rw [Introductions.selected read (by kernel_reflexivity) C] at holds ⊢
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at holds ⊢
  constructor
  · intro Ω σ θ hs
    refine (LocalBinding.use hs σ θ).mpr fun h => Supported.direct ?_
    exact h.variableAt ((LocalBinding.use hs σ θ).mp (holds.1 Ω σ θ hs))
  · intro Ω σ θ hs
    refine (ScopedConversion.localValue_use hs σ θ).mpr fun h => Supported.direct ?_
    exact h.atLet ((ScopedConversion.localValue_use hs σ θ).mp (holds.2 Ω σ θ hs))

theorem untouched {r : Reading logicText} (fit : fitting r = true)
    (free : ordinary (codeLogic formers logic r) = true) (holds : r.Holds B C D) :
    r.Holds B C (Extended D) := by
  intro Ω σ θ hs proofs
  refine Supported.direct (holds Ω σ θ hs ?_)
  intro p mem
  obtain ⟨q,rfl⟩ := claims_of_fitting fit p mem
  have known := (requires_claim C σ θ (Extended D) hs q).mp (proofs _ mem)
  refine (requires_claim C σ θ D hs q).mpr (Supported.original known ?_ ?_)
  · intro seen
    obtain ⟨a,there,number⟩ := logic_premise (F := formers) (E := logic) mem seen
    have test := List.all_eq_true.mp free a there
    rw [number] at test
    exact Bool.false_ne_true test
  · intro seen
    obtain ⟨a,there,number⟩ := logic_premise (F := formers) (E := logic) mem seen
    have test := List.all_eq_true.mp free a there
    rw [number] at test
    exact Bool.false_ne_true test

theorem closed (base : (pageOf logicText).Closed B D) :
    (pageOf logicText).Closed B (Extended D) := by
  obtain ⟨I⟩ := exists_interpretation B
  have all := ((closed_iff_readings (readings_found logic_coded.1) B I D).mp
    ((closedOf_split _ I (ofClaims_of_fits fits_logic) D).mp
      (((pageOf logicText).closed_logic B I D).mpr base))).2
  refine ((pageOf logicText).closed_logic B I _).mp
    ((closedOf_split _ I (ofClaims_of_fits fits_logic) _).mpr
      ((closed_iff_readings (readings_found logic_coded.1) B I _).mpr
        ⟨fun h => Supported.direct (base.hypothesis h),?_⟩))
  intro r mem
  obtain ⟨i,there⟩ := List.getElem?_of_mem mem
  have code : (codes.take firstOwn)[i]? = some (codeLogic formers logic r) := by
    rw [← logic_coded.2,List.getElem?_map,there]
    rfl
  have seen := List.all_eq_true.mp consumers (_,i) (List.mem_zipIdx_iff_getElem?.mpr code)
  rw [Bool.or_eq_true] at seen
  rcases seen with free | here
  · exact untouched (fitting_found fits_logic r mem) free (all r mem)
  · exact lookups (C := I) (fun a h => all a (mem_of_part h)) r
      (List.mem_filterMap.mpr ⟨i,List.contains_iff_mem.mp here,there⟩)

variable {A : ClosedJudgment Judged B → Prop}

abbrev rules (A : ClosedJudgment Judged B → Prop) : Instances Judged B :=
  equality.instances (declared logicText.judgments) ⊔ Lines A

omit [DecidableEq V] in
theorem stable (A : ClosedJudgment Judged B → Prop) : (rules A).Stable :=
  equality_stable.instances.sup (lines_stable _)

omit [DecidableEq V] in
theorem move (A : ClosedJudgment Judged B → Prop) :
    Substitutive (decl := declared logicText.judgments) (tests := claims H) (G := B) (From A) := by
  intro Γ Δ ρ hs more j h given
  exact (pageOf logicText).derivesBy_moved (stable A) h Δ ρ more given

omit [DecidableEq V] in
theorem further (A : ClosedJudgment Judged B → Prop) : (rules A).Holds (Extended (From A)) := by
  intro ps q law answers
  refine Supported.direct ((pageOf logicText).derivesBy_holds _ _ law ?_)
  intro p mem
  rcases law with test | line
  · change (equality.instances (declared logicText.judgments)) ps q at test
    obtain ⟨_,_⟩ := test
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    exact Supported.original (answers _ mem) (by nofun) (by nofun)
  · cases line
    exact (List.not_mem_nil mem).elim

omit [DecidableEq V] in
theorem knows (A : ClosedJudgment Judged B → Prop) :
    Knows (fun hs j => Supported (From A) hs j) (Extended (From A)) where
  assumed h := .direct ((pageOf logicText).derivesBy_closed.hypothesis h)
  «below» := by
    intro Δ hs j bs more keep h
    have lift {k : J B Δ} (known : From A ⟨Δ,hs,k⟩) :
        From A ⟨bs ++ Δ,more,k.weaken bs⟩ := by
      refine Substitutive.more (move A) (Substitutive.weaken (move A) bs known) ?_
      intro _ mem
      obtain ⟨_,there,rfl⟩ := List.mem_map.mp mem
      exact keep _ there
    cases h with
    | direct given => exact .direct (lift given)
    | typed given => exact .typed (lift given)
    | valued given => exact .valued (lift given)
  enough h := h

/-- Substitution through an arbitrary proof. Inside the proof a
lookup may be supported by a comparison, but it does not follow
that the replacement itself is declared. -/
theorem simultaneous (δ : Local B Γ Δ) {more : Facts Judged B Δ}
    (proof : From A ⟨Γ,hs,j⟩)
    (given : ∀ h ∈ hs, Supported (From A) more (moved δ h))
    (ty : j.head.index ≠ .inl (judgment% "lookup"))
    (val : j.head.index ≠ .inl (judgment% "vlookup")) :
    From A ⟨Δ,more,moved δ j⟩ := by
  have place := (pageOf logicText).closed_placed (knows A)
    (closed (pageOf logicText).derivesBy_closed)
  exact Supported.original (proof _ place ((stable A) _ _ (knows A) (further A))
    Δ δ more given) ty val

theorem comparison (δ : Local B Γ Δ) {more : Facts Judged B Δ}
    (proof : From A ⟨Γ,hs,convert x v a⟩)
    (given : ∀ h ∈ hs, Supported (From A) more (moved δ h)) :
    From A ⟨Δ,more,convert (bind δ x) (bind δ v) (bind δ a)⟩ :=
  simultaneous δ proof given (by nofun) (by nofun)

variable {b c t : T B (expr :: Γ) expr}

omit [DecidableEq V] in
theorem older (x : T B Γ expr) (j : J B Γ) :
    moved (extend (S := ParameterTerms Terms B) x) (j.weaken [expr]) = j := by
  rw [SuppliedJudgments.weaken_eq,SuppliedJudgments.moved_renamed]
  exact SuppliedJudgments.moved_unit j

theorem discharge (body : From A ⟨expr::Γ,inside hs a,convert b c t⟩)
    (arg : From A ⟨Γ,hs,convert x x a⟩) :
    From A ⟨Γ,hs,convert (substitute b x) (substitute c x) (substitute t x)⟩ := by
  refine comparison (extend (S := ParameterTerms Terms B) x) body ?_
  intro _ mem
  rcases List.mem_cons.mp mem with rfl | earlier
  · change Supported _ _ (bindsAt noSorts x (substitute (under a) x))
    rw [show substitute (under a) x = a from inst_weaken (S := ParameterTerms Terms B) _ _]
    exact .typed arg
  · obtain ⟨_,hit,rfl⟩ := List.mem_map.mp earlier
    rw [older]
    exact .direct ((pageOf logicText).derivesBy_closed.hypothesis hit)

/-- A local definition permits any replacement that agrees at the
declared type with its value. Both observations are discharged. -/
theorem dischargeLet (body : From A ⟨expr::Γ,letFacts hs a v,convert b c t⟩)
    (arg : From A ⟨Γ,hs,convert x v a⟩) :
    From A ⟨Γ,hs,convert (substitute b x) (substitute c x) (substitute t x)⟩ := by
  refine comparison (extend (S := ParameterTerms Terms B) x) body ?_
  have cancel (e : T B Γ expr) : substitute (under e) x = e :=
    inst_weaken (S := ParameterTerms Terms B) _ _
  intro _ mem
  rcases List.mem_cons.mp mem with rfl | rest
  · change Supported _ _ (ContextualAssumptions.valueAt noSorts x
      (substitute (under v) x) (substitute (under a) x))
    rw [cancel,cancel]
    exact .valued arg
  rcases List.mem_cons.mp rest with rfl | earlier
  · change Supported _ _ (bindsAt noSorts x (substitute (under a) x))
    rw [cancel]
    exact .typed (BinderDischarge.compose (pageOf logicText).derivesBy_closed arg
      (BinderDischarge.reverse (pageOf logicText).derivesBy_closed arg))
  · obtain ⟨_,hit,rfl⟩ := List.mem_map.mp earlier
    rw [older]
    exact .direct ((pageOf logicText).derivesBy_closed.hypothesis hit)

/-- If the two arbitrary variables compare under a common domain,
any two actual inhabitants compare. The first substitution replaces
the innermost variable and the second discharges the outer one. -/
theorem specialize (generic : From A ⟨expr::expr::Γ,inside (inside hs a) (under a),
      convert (.var (.succ .zero)) (.var .zero) (under (under a))⟩)
    (left : From A ⟨Γ,hs,convert x x a⟩) (right : From A ⟨Γ,hs,convert v v a⟩) :
    From A ⟨Γ,hs,convert x v a⟩ := by
  have raised : From A ⟨expr::Γ,inside hs a,convert (under v) (under v) (under a)⟩ :=
    Substitutive.more (move A) (Substitutive.weaken (move A) [expr] right)
      (fun _ m => List.mem_cons_of_mem _ m)
  have one := discharge generic raised
  rw [show substitute (under (under a)) (under v) = under a from
    inst_weaken (S := ParameterTerms Terms B) _ _] at one
  change From A ⟨expr::Γ,inside hs a,convert (.var .zero) (under v) (under a)⟩ at one
  have two := discharge one left
  rw [show substitute (under a) x = a from inst_weaken (S := ParameterTerms Terms B) _ _,
    show substitute (under v) x = v from inst_weaken (S := ParameterTerms Terms B) _ _] at two
  exact two

omit [DecidableEq V] in
/-- A judgment with no conclusions of its own can come only
from a hypothesis if the supplied lines never state it. -/
theorem assumed {tag : Fin LogicRange.judgmentCount}
    (empty : Focus.accounts tag [] [] = true)
    (clear : ∀ l, A l → l.head.index ≠ .inl tag)
    (atTag : j.head.index = .inl tag) :
    From A ⟨Γ,hs,j⟩ ↔ j ∈ hs := by
  constructor
  · intro proof
    have none : Focus.Covers tag [] [] (fun _ => false) := ⟨empty,by simp⟩
    refine proof (fun q => q.conclusion.head.index = .inl tag → q.conclusion ∈ q.hypotheses)
      ⟨fun h _ => h,?_⟩ ?_ atTag
    · intro s _ _ _ _ _ _ hit
      rcases none.cases s hit with bad | bad
      · exact (List.not_mem_nil bad).elim
      · cases bad
    · intro _ _ rule _ hit
      rcases rule with test | line
      · cases test
        cases hit
      · cases line with
        | line _ mem => exact (clear _ mem hit).elim
  · exact (pageOf logicText).derivesBy_closed.hypothesis

section
variable {N : Type} {old : List (N × Files.Says N)} {Ω : List (Ty H Empty)}
    {gs : Facts Judged (Files.Names N) Ω} {r s t : T (Files.Names N) Ω expr}

theorem lookup_iff :
    From (Files.Issued old) ⟨Ω,gs,bindsAt noSorts r t⟩ ↔ bindsAt noSorts r t ∈ gs :=
  assumed (tag := judgment% "lookup") (by kernel_reflexivity)
    (by rintro _ ⟨_,_,rfl⟩; nofun) rfl

theorem value_iff : From (Files.Issued old) ⟨Ω,gs,ContextualAssumptions.valueAt noSorts r s t⟩ ↔
    ContextualAssumptions.valueAt noSorts r s t ∈ gs :=
  assumed (tag := judgment% "vlookup") (by kernel_reflexivity)
    (by rintro _ ⟨_,_,rfl⟩; nofun) rfl

theorem no_binding (typed : From (Files.Issued old) ⟨Ω,[],convert r r t⟩) :
    Supported (From (Files.Issued old)) [] (bindsAt noSorts r t) ∧
      ¬ From (Files.Issued old) ⟨Ω,[],bindsAt noSorts r t⟩ :=
  ⟨.typed typed,fun h => List.not_mem_nil (lookup_iff.mp h)⟩
end

end LocalSubstitution
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
