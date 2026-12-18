module

public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Conversion.NativeIdentitySpecialization
public import Mettapedia.Languages.MeTTa.PrimeComparisons.NativeDemandExecution
public import Mettapedia.Languages.MeTTa.PrimeComparisons.TransformJudgments
public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.RequiredProperties
public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.ExactIdentityElimination

/-!
# Sharing two presentations of a dependent eliminator

One native operand chooses between a submitted motive and its double
eta expansion. Both terms check at the original motive body. Compare
the resulting programs at quotation, conversion, correlation and
occurrence observations, before and after the reflexivity substitution.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.DependentMotiveDemand

open _root_.CategoryTheory
open Mettapedia.TypeTheory.Calculi
open ParameterizedPiSigmaId CumulativePiSigmaId
open Mettapedia.GSLT.Dynamics.EffectfulDemandAgreement (Strategy)
open Mettapedia.GSLT.Dynamics.ContextualEffectHandlers (WorldResult)
open Mettapedia.Machines.BranchLocalNeed
open Mettapedia.Languages.MeTTa.PrimeCandidates
open SharedJudgmentFragment DeclarationBased
open Presentation FormationSensitiveContextual
open QuotientIdentity QuotientIdentityInputCoherence NativeEliminatorSpines
open ScopedComputation
open NativeActionExecution (Op)
open NativeIndexedFamilies.Intrinsic (motiveLevel)

abbrev Context := FormationSensitiveContextual.Context (OpaqueRelatorExtension.rules common.declarations)
abbrev Input (Γ : Context) := Based.Admitted (signature := common.declarations) Γ

variable {Γ Δ : Context} (i : Input Γ)

def original : Tower.Tm i.basedContext.arity := i.nativeJ.code

def expanded : Tower.Tm i.basedContext.arity := (abstractedInput i).nativeJ.code

def choose : Code Tower.Head Op i.basedContext.arity :=
  .choose (.returnValue (original i)) (.returnValue (expanded i))

def kind := i.motiveType.code

theorem formed :
    FormationSensitive.Typing common.rules i.basedContext.raw (kind i)
      (.head (.sort motiveLevel)) := i.motiveType.formed

theorem expanded_typed :
    FormationSensitive.Typing common.rules i.basedContext.raw (expanded i) (kind i) :=
  .conv (abstractedInput i).nativeJ.typed (formed i) (.sort _)
    ((QType.mk_eq_iff ..).mp (abstracted_body i))

theorem admitted :
    Judgment common.rules NativeExamples.signature i.basedContext.raw (choose i) (kind i) :=
  ⟨i.basedContext.formed,.choose (.returnValue i.nativeJ.typed) (.returnValue (expanded_typed i))⟩

theorem typed (s : Strategy) :
    PolarizedNeed.ComputationTyping common.rules NativeExamples.signature i.basedContext.raw
      Fin.elim0 Fin.elim0 (NativeDemandExecution.pair (choose i) s)
      (.returns (.native (.sigma (kind i) (rename wk (kind i))))) :=
  NativeDemandExecution.target_admitted s (formed i) (.sort _) (.sorts ..) (.sort _) (admitted i) _ _

def first (σ : Δ ⟶ i.basedContext) := subst σ.substitution (original i)
def second (σ : Δ ⟶ i.basedContext) := subst σ.substitution (expanded i)

def pairs {n : ℕ} (a b : Tower.Tm n) : Strategy → List (Tower.Tm n)
  | .eager | .lazy => [.pair a a,.pair b b]
  | .resample => [.pair a a,.pair a b,.pair b a,.pair b b]

open ScopedActionTrace (Reading)

def steps (σ : Δ ⟶ i.basedContext) (s : Strategy) (n : ℕ) :=
  ScopedActionTrace.run (NativeDemandExecution.api Δ.arity)
    (NativeDemandExecution.machine (choose i) s σ.substitution) n

def read {n : ℕ} (state : PolarizedNeedMachine.NeedMachine Tower.Head Op Op Empty Empty n) :=
  (ScopedActionTrace.inspect state).map Reading.answer

def collect {A : Type} : List (Option A) → Option (List A)
  | [] => some []
  | none :: _ => none
  | some x :: xs => (collect xs).map (x :: ·)

theorem collected {A : Type} (xs : List A) : collect (xs.map some) = some xs := by
  induction xs <;> simp [collect, *]

def report (σ : Δ ⟶ i.basedContext) (s : Strategy) (n : ℕ) :=
  collect ((steps i σ s n).map read)

theorem paused (σ : Δ ⟶ i.basedContext) (s : Strategy) :
    report i σ s 0 = none := rfl

theorem done (σ : Δ ⟶ i.basedContext) (s : Strategy) :
    ∃ cut, ∀ n ≥ cut,
      (steps i σ s n).all NeedReference.isHalted = true ∧
        report i σ s n = some (pairs (first i σ) (second i σ) s) := by
  obtain ⟨cut,h⟩ := (NativeDemandExecution.follows s (choose i) σ.substitution).exact
  refine ⟨cut,fun n le => ⟨(h n le).1,?_⟩⟩
  have observed := congrArg (List.map (Option.map Reading.answer)) (h n le).2.1
  simp only [List.map_map,Function.comp_def,Option.map_some] at observed
  rw [report,steps]
  unfold read
  rw [observed]
  cases s with
  | eager | lazy => rfl
  | resample =>
    rw [NativeDemandExecution.source,ScopedActionTrace.plan_repeat]
    rfl

abbrev Same {n : ℕ} (a b : Tower.Tm n) :=
  Conv common.rules.headEq a b common.rules.computation

def Diagonal {n : ℕ} (xs : List (Tower.Tm n)) :=
  ∀ a b, Tm.pair a b ∈ xs → Same a b

theorem diagonal_iff {n : ℕ} (a b : Tower.Tm n) (s : Strategy) :
    Diagonal (pairs a b s) ↔ s ≠ .resample ∨ Same a b := by
  cases s with
  | eager | lazy =>
    refine iff_of_true ?_ (.inl (by decide))
    rintro x y mem
    simp [pairs] at mem
    rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact .refl _
  | resample =>
    constructor
    · exact fun h => .inr (h a b (by simp [pairs]))
    · rintro (ne|same) x y mem
      · contradiction
      simp only [pairs,List.mem_cons,Tm.pair.injEq,List.not_mem_nil,or_false] at mem
      rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact .refl _
      · exact same
      · exact .symm _ _ same
      · exact .refl _

theorem generic_iff :
    Same (original i) (expanded i) ↔ Recoverable i.motive :=
  (OpaqueRelatorExtension.conversion_iff HOLNativeRelatorCompatibility.opacity).trans
    (expansion_exact_iff (TransformJudgments.Identity.submission i))

theorem reflexive :
    Same (first i i.reflSection) i.method ∧ Same (second i i.reflSection) i.method := by
  obtain ⟨left,right⟩ := TransformJudgments.Identity.after_reflexivity i
  exact ⟨.rel _ _ ((TransformJudgments.one_iff ..).mp left),
    .rel _ _ ((TransformJudgments.one_iff ..).mp right)⟩

theorem specialization (σ : Δ ⟶ i.basedContext) (h : Recoverable i.motive) :
    Same (first i σ) (second i σ) :=
  Conv.substitute σ.substitution ((generic_iff i).mpr h)

def Agrees (σ : Δ ⟶ i.basedContext) (s : Strategy) : Prop :=
  ∃ cut, ∀ n ≥ cut, ∃ rows, report i σ s n = some rows ∧ Diagonal rows

theorem agrees_iff (σ : Δ ⟶ i.basedContext) (s : Strategy) :
    Agrees i σ s ↔ s ≠ .resample ∨ Same (first i σ) (second i σ) := by
  rw [← diagonal_iff]
  obtain ⟨m,h⟩ := done i σ s
  constructor
  · rintro ⟨n,k⟩
    obtain ⟨rows,actual,diag⟩ := k (max n m) (le_max_left ..)
    rw [(h _ (le_max_right ..)).2] at actual
    exact (Option.some.inj actual).symm ▸ diag
  exact fun diag => ⟨m,fun n le => ⟨_,(h n le).2,diag⟩⟩

theorem at_generic (s : Strategy) :
    Agrees i (𝟙 _) s ↔ s ≠ .resample ∨ Recoverable i.motive := by
  rw [agrees_iff,← generic_iff,first,second]
  change (s ≠ .resample ∨ Same (subst ids _) (subst ids _)) ↔ _
  rw [subst_ids,subst_ids]

theorem at_refl (s : Strategy) : Agrees i i.reflSection s :=
  (agrees_iff i _ s).mpr (.inr (.trans _ _ _ (reflexive i).1 (.symm _ _ (reflexive i).2)))

open FormationSensitiveBasedIdentity (genericTerm doubleWeaken)
open NativeIndexedFamilies.Intrinsic (identityEliminateApp)
open ConstructorSystem (nodeCount)

theorem never_raw {n : ℕ} (σ : Sub Tower.Head i.basedContext.arity n) :
    subst σ (original i) ≠ subst σ (expanded i) := by
  change subst σ (genericTerm i.type i.left i.motive i.method) ≠
    subst σ (genericTerm i.type i.left (etaExpand i.motive) i.method)
  intro same
  simp only [genericTerm,identityEliminateApp,subst,Tm.app.injEq] at same
  have motives : subst σ (doubleWeaken i.motive) =
      subst σ (doubleWeaken (etaExpand i.motive)) := same.1.1.1.2
  have weaken_twice {k m : ℕ} (d : Sub Tower.Head (k+2) m) (p : Tower.Tm k) :
      subst d (doubleWeaken p) = subst (fun j => d (wk (wk j))) p := by
    rw [doubleWeaken,subst_rename,subst_rename]
  let ρ : Sub Tower.Head Γ.arity n := fun j => σ (wk (wk j))
  have fixed : subst ρ i.motive = subst ρ (expandAt 2 i.motive) :=
    (weaken_twice σ i.motive).symm.trans (motives.trans (weaken_twice σ (etaExpand i.motive)))
  rw [expandAt_substitute] at fixed
  have sizes := congrArg nodeCount fixed
  rw [expansion_nodes] at sizes
  omega

theorem quote_distinct (σ : Δ ⟶ i.basedContext) : first i σ ≠ second i σ :=
  never_raw i _

def otherTerm : Term i.basedContext i.motiveType := ⟨expanded i,expanded_typed i⟩

def left (σ : Δ ⟶ i.basedContext) : Term Δ (i.motiveType.reindex σ) :=
  i.nativeJ.reindex σ

def right (σ : Δ ⟶ i.basedContext) : Term Δ (i.motiveType.reindex σ) :=
  (otherTerm i).reindex σ

theorem classes_iff (σ : Δ ⟶ i.basedContext) :
    QTerm.mk (left i σ) = QTerm.mk (right i σ) ↔ Same (first i σ) (second i σ) := by
  rw [QTerm.mk_eq_iff]
  exact ⟨And.right,fun h => ⟨.refl _,h⟩⟩

theorem sensitive :
    Atlas.RequiredProperties.HyperintensionalCode
      (fun p : Term Γ (i.motiveType.reindex i.reflSection) => p.code) QTerm.mk := by
  refine ⟨left i i.reflSection,right i i.reflSection,(classes_iff ..).mpr ?_,quote_distinct i i.reflSection⟩
  exact .trans _ _ _ (reflexive i).1 (.symm _ _ (reflexive i).2)

open Classical in
noncomputable def classify (A : TypeOver Δ) (t : Tower.Tm Δ.arity) : Option (QTerm Δ) :=
  if h : FormationSensitive.Typing (OpaqueRelatorExtension.rules common.declarations) Δ.raw t A.code then
    some (QTerm.mk (⟨t,h⟩ : Term Δ A))
  else none

theorem classify_typed {A : TypeOver Δ} (t : Term Δ A) :
    classify A t.code = some (QTerm.mk t) := by
  rw [classify,dite_eq_left t.typed]

noncomputable def see (A : TypeOver Δ) : Tower.Tm Δ.arity → Option (QTerm Δ × QTerm Δ)
  | .pair a b => return (← classify A a,← classify A b)
  | _ => none

theorem see_pair {A : TypeOver Δ} (p q : Term Δ A) :
    see A (.pair p.code q.code) = some (QTerm.mk p,QTerm.mk q) := by
  rw [see,classify_typed,classify_typed]
  rfl

def outcomes {A : Type} (x y : A) : Strategy → List (A × A)
  | .eager | .lazy => [(x,x),(y,y)]
  | .resample => [(x,x),(x,y),(y,x),(y,y)]

noncomputable def views (σ : Δ ⟶ i.basedContext) (s : Strategy) (n : ℕ) :=
  (report i σ s n).bind fun rows =>
    collect (rows.map (see (i.motiveType.reindex σ)))

theorem covered (σ : Δ ⟶ i.basedContext) (s : Strategy) :
    ∃ cut, ∀ n ≥ cut, views i σ s n =
      some (outcomes (QTerm.mk (left i σ)) (QTerm.mk (right i σ)) s) := by
  obtain ⟨cut,h⟩ := done i σ s
  refine ⟨cut,fun n le => ?_⟩
  rw [views,(h n le).2]
  change collect ((pairs (left i σ).code (right i σ).code s).map
    (see (i.motiveType.reindex σ))) = _
  cases s <;> simp only [pairs,List.map_cons,List.map_nil,see_pair,collect] <;> rfl

theorem pending (σ : Δ ⟶ i.basedContext) (s : Strategy) :
    views i σ s 0 = none ∧ ∃ n, (views i σ s n).isSome = true := by
  obtain ⟨cut,h⟩ := covered i σ s
  exact ⟨rfl,cut,by rw [h _ le_rfl]; rfl⟩

theorem stable_count (σ : Δ ⟶ i.basedContext) (s : Strategy) :
    ∃ cut, ∀ n ≥ cut, (views i σ s n).map List.length =
      some (if s = .resample then 4 else 2) := by
  obtain ⟨cut,h⟩ := covered i σ s
  exact ⟨cut,fun n le => by rw [h n le]; cases s <;> rfl⟩

def support {A : Type} (xs : List A) : Set A := {x | x ∈ xs}

theorem sets_iff {A : Type} (a b : A) :
    support (outcomes a b .lazy) = support (outcomes a b .resample) ↔ a = b := by
  constructor
  · intro same
    have mem : (a,b) ∈ support (outcomes a b .resample) := by simp [support,outcomes]
    rw [← same] at mem
    simp [support,outcomes] at mem
    exact mem.elim Eq.symm id
  · rintro rfl
    ext x
    simp [support,outcomes]

def Indistinguishable {A : Type} (seeRows : List (QTerm Δ × QTerm Δ) → A)
    (σ : Δ ⟶ i.basedContext) : Prop :=
  ∃ cut, ∀ n ≥ cut, (views i σ .lazy n).map seeRows = (views i σ .resample n).map seeRows

theorem indist_iff {A : Type} (seeRows : List (QTerm Δ × QTerm Δ) → A)
    (σ : Δ ⟶ i.basedContext) :
    Indistinguishable i seeRows σ ↔
      let x := QTerm.mk (left i σ)
      let y := QTerm.mk (right i σ)
      seeRows (outcomes x y .lazy) = seeRows (outcomes x y .resample) := by
  obtain ⟨a,h⟩ := covered i σ .lazy
  obtain ⟨b,k⟩ := covered i σ .resample
  constructor
  · rintro ⟨t,law⟩
    have eq := law (a+b+t) (by omega)
    rw [h _ (by omega),k _ (by omega)] at eq
    exact Option.some.inj eq
  · intro eq
    exact ⟨a+b, fun n le => by rw [h _ (by omega),k _ (by omega)]; exact congrArg some eq⟩

def bag {A : Type} (xs : List A) : Multiset A := xs

theorem support_iff (σ : Δ ⟶ i.basedContext) :
    Indistinguishable i support σ ↔ Same (first i σ) (second i σ) :=
  (indist_iff ..).trans ((sets_iff ..).trans (classes_iff ..))

theorem separates_bag (σ : Δ ⟶ i.basedContext) :
    ¬ Indistinguishable i bag σ := by
  intro eq
  have wrong := congrArg Multiset.card ((indist_iff ..).mp eq)
  exact (by decide : (2:ℕ) ≠ 4) wrong

theorem at_generic_support :
    Indistinguishable i support (𝟙 _) ↔ Recoverable i.motive := by
  refine (support_iff i (𝟙 _)).trans ?_
  change Same (subst ids _) (subst ids _) ↔ _
  rw [subst_ids,subst_ids]
  exact generic_iff i

theorem at_reflexivity :
    Indistinguishable i support i.reflSection ∧ ¬ Indistinguishable i bag i.reflSection :=
  ⟨(support_iff ..).mpr (.trans _ _ _ (reflexive i).1 (.symm _ _ (reflexive i).2)),
    separates_bag i _⟩

theorem supports_reindex {Θ : Context} (σ : Δ ⟶ i.basedContext)
    (τ : Θ ⟶ Δ) (yes : Indistinguishable i support σ) :
    Indistinguishable i support (τ ≫ σ) := by
  apply (support_iff ..).mpr
  have move := Conv.substitute τ.substitution ((support_iff ..).mp yes)
  unfold first second at move
  rw [subst_comp,subst_comp] at move
  exact move

theorem counts : Atlas.RequiredProperties.CountsOccurrences
    (bag (A := QTerm Γ × QTerm Γ)) :=
  Atlas.RequiredProperties.bag_counts

theorem ignores_order : Atlas.RequiredProperties.IgnoresOrder
    (bag (A := QTerm Γ × QTerm Γ)) :=
  Atlas.RequiredProperties.bag_ignores_order

section Witness

open QuotientIdentityInputCoherence.Controls (variableInput parameterContext)

abbrev openMotive : Input parameterContext := variableInput

theorem open_separates :
    ¬ Indistinguishable openMotive support (𝟙 _) :=
  fun eq => TransformJudgments.Identity.specialization_gain.1
    ((expansion_exact_iff _).mpr ((at_generic_support _).mp eq))

theorem open_disagreement :
    Agrees openMotive (𝟙 _) .lazy ∧ ¬ Agrees openMotive (𝟙 _) .resample ∧
    Agrees openMotive openMotive.reflSection .resample := by
  refine ⟨(at_generic ..).mpr (.inl (by decide)),?_,at_refl ..⟩
  intro agrees
  have yes := (at_generic ..).mp agrees
  exact open_separates ((at_generic_support _).mpr (yes.resolve_left (by simp)))

theorem family_not_enough :
    semanticInput (abstractedInput openMotive) = semanticInput openMotive ∧
    ¬ Indistinguishable openMotive support (𝟙 _) ∧
    Indistinguishable openMotive support openMotive.reflSection ∧
    ¬ Indistinguishable openMotive bag openMotive.reflSection :=
  ⟨abstracted_semantic_input _,open_separates,at_reflexivity _⟩

end Witness

open NativeIdentitySpecialization (AtRefl)
open NativeRelatorConversionCompletion (AuthoredConv)

def parameters (σ : Δ ⟶ i.basedContext) : Sub Tower.Head Γ.arity Δ.arity :=
  fun j => σ.substitution (wk (wk j))

def Reflects (σ : Δ ⟶ i.basedContext) : Prop :=
  AtRefl (subst (parameters i σ) i.left)
    (σ.substitution (1 : Fin (Γ.arity+2))) (σ.substitution (0 : Fin (Γ.arity+2)))

theorem the_two_cases (σ : Δ ⟶ i.basedContext) :
    Indistinguishable i support σ ↔
      Recoverable (subst (parameters i σ) i.motive) ∨ Reflects i σ := by
  refine (support_iff i σ).trans ((OpaqueRelatorExtension.conversion_iff
    (left := first i σ) (right := second i σ) HOLNativeRelatorCompatibility.opacity).trans ?_)
  let g : Sub Tower.Head (Γ.arity + 2) Δ.arity := σ.substitution
  change AuthoredConv (subst g (genericTerm i.type i.left i.motive i.method))
    (subst g (genericTerm i.type i.left (expandAt 2 i.motive) i.method)) ↔ _
  rw [FormationSensitiveBasedIdentity.genericTerm,FormationSensitiveBasedIdentity.genericTerm,
    NativeIndexedFamilies.Intrinsic.subst_identityEliminateApp,
    NativeIndexedFamilies.Intrinsic.subst_identityEliminateApp]
  simp only [doubleWeaken,subst_rename,expandAt_substitute]
  exact NativeIdentitySpecialization.specialized_iff

open NativeIndexedFamilies.Intrinsic (elementLevel)

def loopType : TypeOver Γ :=
  ⟨.id i.type i.left i.left,.sort elementLevel,.sort _,
    .idForm i.element.formed (.sort _) i.leftTerm.typed i.leftTerm.typed⟩

abbrev loopContext := extend Γ (loopType i)

def forgetLoop : loopContext i ⟶ Γ := projectionHom _ _

def loopInput : Input (loopContext i) := i.reindex (forgetLoop i)

def openLoop : loopContext i ⟶ (loopInput i).basedContext where
  substitution := FormationSensitiveBasedIdentity.pointSub (loopInput i).left (.var 0)
  typed := FormationSensitiveBasedIdentity.pointSub_typed (loopInput i).parameters
    (loopInput i).leftTerm.typed (by
      change FormationSensitive.Typing _ _ _ (.id (subst projection i.type)
        (subst projection i.left) (subst projection i.left))
      rw [subst_projection,subst_projection]
      exact .var 0)

theorem loop_iff :
    Indistinguishable (loopInput i) support (openLoop i) ↔ Recoverable i.motive := by
  rw [the_two_cases]
  have pendingPath : ¬ Reflects (loopInput i) (openLoop i) :=
    NativeIdentitySpecialization.no_variable_path (i := (0 : Fin (Γ.arity+1)))
  rw [or_iff_left pendingPath]
  change Recoverable (subst ids (subst projection i.motive)) ↔ _
  rw [subst_ids,subst_projection]
  constructor
  · intro h
    have old := h.substitute (subst0 i.left)
    change Recoverable (inst0 i.left (rename wk i.motive)) at old
    rwa [inst0_rename_wk] at old
  · intro h
    rw [← subst_projection]
    exact h.substitute projection

theorem loop_specializes :
    ¬ Indistinguishable (loopInput openMotive) support (openLoop openMotive) ∧
    Indistinguishable (loopInput openMotive) support (loopInput openMotive).reflSection :=
  ⟨fun h => open_separates ((at_generic_support _).mpr ((loop_iff _).mp h)),
    (at_reflexivity _).1⟩

end Mettapedia.Languages.MeTTa.PrimeComparisons.DependentMotiveDemand
