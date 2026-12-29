module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.AppliedFamily
public import Mettapedia.Languages.Lean.Spec.Versions.FeatureControls
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Explicit feature admission for a single type

Separate the information the block representation retains from
constraints imposed on a declaration before representation. In
particular, the recursor tag of an impredicative declaration cannot
distinguish a conflicting request for large elimination.

The feature check does not assert typing of constructor domains or
positivity. Those are different judgments of block formation.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts unit empty)
open CodedDerivations FamilyFormation
open ParametricSource (objects)
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open UnseenValues (expr level sameLevel sameLevelAt zeroAt)
open scoped UnseenValues
open Ordinary (From from_iff)
open EquationPermission (elimination large small unbounded withK inferred)
open ConstructorLookup (seqTy eta)
open Lean4Lean (VLevel)
open Mettapedia.Languages.Lean.Spec

namespace DeclaredFeatures

def sites : List Nat := evaluated% (["ExtensionalNot","ExtensionalEta"].map names.idxOf)
theorem covers : Focus.Covers (judgment% "extensional") sites [] (fun _ => false) where
  all := by kernel_reflexivity
  other := by simp

theorem rec_arity : H "Recursion" = some 0 := by decide +kernel
abbrev recTy {V : Type} : Ty H V := .con "Recursion" [] rec_arity

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}

noncomputable section

def askAt (τ : Parameter [] → Ty H V) (w : T B Ω eta) (r : T B Ω recTy) : J B Ω :=
  ⟨⟨.inl (judgment% "extensional"), τ⟩, .cons w (.cons r .nil)⟩

abbrev ask (w : T B Ω eta) (r : T B Ω recTy) := askAt noSorts w r

def opaqueAt (τ : Parameter [] → Ty H V) : T B Ω eta :=
  .op (.inl ⟨.declared ⟨.inl (operation% "WithoutEta"), τ⟩, rfl⟩) .nil

def simpleAt (τ : Parameter [] → Ty H V) : T B Ω recTy :=
  .op (.inl ⟨.declared ⟨.inl (operation% "NonRecursive"), τ⟩, rfl⟩) .nil

def recurs : T B Ω recTy :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Recursive"), noSorts⟩, rfl⟩) .nil

abbrev sourceRules : List (Scheme H ParametricDecode.Rule) := part logicText.rules sites
abbrev Rule := Reading (withRules logicText sourceRules)

def disabled : Rule :=
  let E := scope (names := []) [("r",recTy)]
  let r : T (unknowns E) [] recTy := .op (.inr (.mk (0 : Fin 1))) .nil
  .mk [] E ([], ask (opaqueAt noSorts) r)

def enabled : Rule := .mk [] (scope (names := []) [])
  ([],ask (Elimination.expandAt noSorts) (simpleAt noSorts))

abbrev bothRules := [disabled,enabled]

theorem read : readings (withRules logicText sourceRules) = .ok bothRules := by kernel_reflexivity

theorem present : bothRules = (part (found logicText) sites).map (·.within sourceRules) := by
  have inside : ∀ i ∈ sites, i < logicText.rules.length := by
    have result : sites.all (Nat.blt · logicText.rules.length) = true := by kernel_reflexivity
    exact fun i mem => Nat.blt_eq.mp (List.all_eq_true.mp result i mem)
  exact Except.ok.inj (read.symm.trans (readings_part logic_coded.1 inside))

end

variable [DecidableEq V] {C : GuardedPremises.Interpretation B} {D : Query Judged B → Prop}

section
variable (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V)

theorem enabled_use
    (θ : OpenAssignment ((SortInstantiation.change Terms Judged σ).frame (unknowns enabled.scope)).arity
      B.arity Ω) :
    ((∀ p ∈ enabled.body.1, GuardedPremises.Requires C σ θ D p (unit B) (empty B) hs) →
      D ⟨Ω, hs, GuardedPremises.supply θ (unit B) (empty B) (SortInstantiation.atContext σ enabled.body.2)⟩) ↔
      D ⟨Ω,hs,ask (Elimination.expandAt noSorts) (simpleAt noSorts)⟩ := by
  refine (imp_iff_right fun _ none => (List.not_mem_nil none).elim).trans (conclusion_strict σ θ hs _ ?_)
  exact .trans (b := askAt (image σ) (Elimination.expandAt (image σ)) (simpleAt (image σ)))
    (by kernel_rfl) (by rw [sorts_none (image σ)])

theorem disabled_use
    (θ : OpenAssignment ((SortInstantiation.change Terms Judged σ).frame (unknowns disabled.scope)).arity
      B.arity Ω) :
    let r : T B Ω recTy := kernel! θ (0 : Fin 1)
    ((∀ p ∈ disabled.body.1, GuardedPremises.Requires C σ θ D p (unit B) (empty B) hs) →
      D ⟨Ω, hs, GuardedPremises.supply θ (unit B) (empty B) (SortInstantiation.atContext σ disabled.body.2)⟩) ↔
      D ⟨Ω,hs,ask (opaqueAt noSorts) r⟩ := by
  intro r
  refine (imp_iff_right fun _ none => (List.not_mem_nil none).elim).trans (conclusion_strict σ θ hs _ ?_)
  exact .trans (b := askAt (image σ) (opaqueAt (image σ)) (written r))
    (by kernel_rfl) (by rw [sorts_none (image σ),written_eq])
end

omit [DecidableEq V] in
structure Introduces (D : Query Judged B → Prop) : Prop where
  off : ∀ {Γ} {hs : Facts Judged B Γ} (r), D ⟨Γ,hs,ask (opaqueAt noSorts) r⟩
  on : ∀ {Γ} {hs : Facts Judged B Γ}, D ⟨Γ,hs,ask (Elimination.expandAt noSorts) (simpleAt noSorts)⟩

variable (C) in
theorem intro_iff :
    (∀ r ∈ part (found logicText) sites, r.Holds B C D) ↔ Introduces D := by
  have within : (∀ r ∈ part (found logicText) sites, r.Holds B C D) ↔
      (∀ r ∈ bothRules, r.Holds B C D) := by
    rw [present,List.forall_mem_map]
    rfl
  rw [within]
  simp only [bothRules, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  constructor
  · rintro ⟨a,b⟩
    constructor
    · intro Γ hs r
      exact (disabled_use hs noSorts (one (kernel! r))).mp (a _ _ _ hs)
    · intro Γ hs
      exact (enabled_use hs noSorts (fun i => Fin.elim0 i)).mp (b _ _ _ hs)
  · intro step
    exact ⟨fun _ σ θ hs => (disabled_use hs σ θ).mpr (step.off _),
      fun _ σ θ hs => (enabled_use hs σ θ).mpr step.on⟩

theorem introduces (d : (pageOf logicText).Closed B D) : Introduces D := by
  obtain ⟨C⟩ := exists_interpretation B
  have hs := ((closed_iff_readings (readings_found logic_coded.1) B C D).mp ((closedOf_split _ C
    (ofClaims_of_fits fits_logic) D).mp (((pageOf logicText).closed_logic B C D).mpr d))).2
  exact (intro_iff C).mp (fun r mem => hs r (mem_of_part mem))

omit [DecidableEq V] in
def Clear (j : J B Ω) : Prop := j.head.index ≠ .inl (judgment% "extensional")

omit [DecidableEq V] in
def Rejects (q : Query Judged B) : Prop :=
  (∀ a ∈ q.hypotheses, Clear a) →
    q.conclusion ≠ ask (Elimination.expandAt noSorts) recurs

omit [DecidableEq V] in
theorem clear_rejects {q : Query Judged B} (h : Clear q.conclusion) : Rejects q :=
  fun _ same => False.elim (h (congrArg (fun u => u.head.index) same))

theorem closed (d : (pageOf logicText).Closed B D) :
    (pageOf logicText).Closed B (fun q => D q ∧ Rejects q) := by
  obtain ⟨C⟩ := exists_interpretation B
  refine covers.closed C d (fun mem hs => clear_rejects (hs _ mem) hs)
    (fun q apart => clear_rejects apart) (by simp) ((intro_iff C).mpr ?_)
  constructor
  · intro Γ hs r
    exact ⟨(introduces d).off r, fun _ => by nofun⟩
  · intro Γ hs
    exact ⟨(introduces d).on, fun _ => by nofun⟩

variable {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Ω}

theorem extensional_iff (clean : ∀ a, A a → Clear a) (localFacts : ∀ a ∈ hs, Clear a)
    (expand recursive : Bool) :
    From A ⟨Ω,hs,ask (if expand then Elimination.expandAt noSorts else opaqueAt noSorts)
      (if recursive then recurs else simpleAt noSorts)⟩ ↔ (expand = true → recursive = false) := by
  have intro := introduces (D := From A) (pageOf logicText).derivesBy_closed
  cases expand
  · exact iff_of_true (intro.off _) (by nofun)
  cases recursive
  · exact iff_of_true intro.on (fun _ => rfl)
  refine iff_of_false ?_ (fun h => Bool.false_ne_true (h rfl).symm)
  intro h
  refine (h _ (closed (D := From A) (pageOf logicText).derivesBy_closed) ?_).2 localFacts rfl
  intro ps q rule all
  refine ⟨(pageOf logicText).derivesBy_holds _ _ rule (fun a mem => (all a mem).1), clear_rejects ?_⟩
  rcases rule with law | line
  · cases law
    nofun
  · cases line with
    | line _ hit => exact clean _ hit

omit [DecidableEq V] in
/-- Hypotheses about local variables and previously issued declarations
must leave the feature judgments to the logic. -/
structure Separate (j : J B Ω) : Prop where
  level : LevelAgreement.separate j
  fields : FieldLevels.Clear j
  tag : Isolation.apart EliminationTags.chosen j
  spine : AppliedFamily.Clear j
  elimination : Elimination.Clear j
  eta : Clear j

theorem issued_separate {N : Type} {old : List (N × Files.Says N)} :
    ∀ a, Files.Issued old a → Separate a := by
  rintro _ ⟨_,_,rfl⟩
  exact ⟨show (5 : Nat) ≠ 2 by decide, by nofun,
    show EliminationTags.chosen 5 = false by decide +kernel, by nofun, by nofun, by nofun⟩

omit [DecidableEq V] in
theorem lookup_separate (x t : T B Ω expr) :
    Separate (Elimination.bindsAt noSorts x t) := by
  exact ⟨show (1 : Nat) ≠ 2 by decide, by nofun,
    show EliminationTags.chosen 1 = false by decide +kernel, by nofun, by nofun, by nofun⟩

section Specification

open FieldLevels (origin ambient)

variable (X : Places V) (M : Places B.Names) (I : GuardedPremises.Interpretation B)
    (Δ : List (Ty H V)) {U : Nat}
    {locals : Facts Judged B (LevelAgreement.context Δ U)}
    (lines : ∀ j, A j → Separate j)
    (safe : ∀ j ∈ locals, Separate j)

include X M I lines safe

theorem expands_iff (d : InductDecl) (f : Features) :
    DerivesWith (reconstructed logicText) B I (EqualityLaw ⊔ Lines A)
      ⟨LevelAgreement.context Δ U,ambient X M Δ locals,
        ask (if f.eta then Elimination.expandAt noSorts else opaqueAt noSorts)
          (if Block.isRecB d then recurs else simpleAt noSorts)⟩ ↔
      (f.eta = true → Block.isRecB d = false) := by
  have quiet : ∀ j ∈ ambient X M Δ locals, Clear j := by
    intro j h
    rcases List.mem_append.mp h with param | other
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp param
      nofun
    · exact (safe j other).eta
  exact (from_iff I _).symm.trans (extensional_iff (fun j h => (lines j h).eta) quiet _ _)

/-- Every explicit tag records the impredicative bit. This statement
does not assume that the full declaration has already passed. -/
theorem bounded_iff (f : Features) :
    DerivesWith (reconstructed logicText) B I (EqualityLaw ⊔ Lines A)
      ⟨LevelAgreement.context Δ U,ambient X M Δ locals,
        EliminationTags.ask .bounded (EquationPermission.policy .v438 f)⟩ ↔
      f.impredicative = false := by
  have quiet : ∀ j ∈ ambient X M Δ locals, Isolation.apart EliminationTags.chosen j := by
    intro j h
    rcases List.mem_append.mp h with param | other
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp param
      exact show EliminationTags.chosen 2 = false by decide +kernel
    · exact (safe j other).tag
  let p : Recursors.Policy := ⟨f.large && !f.impredicative, f.k, f.large⟩
  have eq : EquationPermission.policy (B := B) (Γ := LevelAgreement.context Δ U) .v438 f =
      RecursorTarget.describe .v438 f.impredicative p := by
    unfold EquationPermission.policy RecursorTarget.describe RecursorTarget.mode EquationPermission.kind p
    cases f.impredicative <;> cases f.large <;> rfl
  rw [eq,EliminationTags.derives_iff X M I (fun j h => (lines j h).tag) quiet]
  simp [EliminationTags.allowed,p]

/-- What the encoding can express is asked of the actual declarations
of the logic. Keep the two flag consistency conditions and the
constructor and index counts visible at the boundary. -/
structure Details (A : ClosedJudgment Judged B → Prop) (U : Nat)
    (locals : Facts Judged B (LevelAgreement.context Δ U))
    (d : InductDecl) (ty : InductiveType) (f : Features) : Prop where
  record : f.projections = true → ty.ctors.length = 1 ∧ ty.indices.length = 0
  marker : f.eta = true → f.projections = true
  level : DerivesWith (reconstructed logicText) B I (EqualityLaw ⊔ Lines A)
    ⟨LevelAgreement.context Δ U,ambient X M Δ locals,
      sameLevel (origin X M Δ U ty.level) (origin X M Δ U d.resultLevel)⟩
  fields : FieldLevels.Tests X M I Δ A U locals d ty (EquationPermission.policy .v438 f)
  bounded : f.projections = true →
    DerivesWith (reconstructed logicText) B I (EqualityLaw ⊔ Lines A)
      ⟨LevelAgreement.context Δ U,ambient X M Δ locals,
        EliminationTags.ask .bounded (EquationPermission.policy .v438 f)⟩
  expansion : DerivesWith (reconstructed logicText) B I (EqualityLaw ⊔ Lines A)
    ⟨LevelAgreement.context Δ U,ambient X M Δ locals,
      ask (if f.eta then Elimination.expandAt noSorts else opaqueAt noSorts)
        (if Block.isRecB d then recurs else simpleAt noSorts)⟩

def Eliminates (A : ClosedJudgment Judged B → Prop) (U : Nat)
    (locals : Facts Judged B (LevelAgreement.context Δ U))
    (d : InductDecl) (f : Features) (b : T B (LevelAgreement.context Δ U) Elimination.block) : Prop :=
  DerivesWith (reconstructed logicText) B I (EqualityLaw ⊔ Lines A)
    ⟨LevelAgreement.context Δ U,ambient X M Δ locals,
      Elimination.ask (origin X M Δ U d.resultLevel)
        b
        (EquationPermission.policy .v438 f)⟩
  ∧ (f.impredicative = true → f.large = false)

def Tests (A : ClosedJudgment Judged B → Prop) (U : Nat)
    (locals : Facts Judged B (LevelAgreement.context Δ U))
    (d : InductDecl) (ty : InductiveType) (f : Features)
    (t : T B (LevelAgreement.context Δ U) expr)
    (view : AppliedFamily.Display B (LevelAgreement.context Δ U)) : Prop :=
  Details X M I Δ A U locals d ty f ∧
  Eliminates X M I Δ A U locals d f (Elimination.closedBlock t (Elimination.shape view.outer ty f))

/-- The properties of elimination which the full specification
requires for one member. Record permissions belong to Details. -/
def Target (d : InductDecl) (ty : InductiveType) (f : Features) : Prop :=
  (f.impredicative = true → d.resultLevel ≈ .zero) ∧
  (f.k = true → Block.kTarget d = true) ∧
  (f.large = true → Features.Large d ty f)

theorem details_iff (d : InductDecl) (ty : InductiveType) (f : Features)
    (member : ty ∈ d.types) (wd : d.resultLevel.WF U) (wt : ty.level.WF U)
    (wf : ∀ c ∈ ty.ctors, ∀ field ∈ c.fields, field.level.WF U)
    : Details X M I Δ A U locals d ty f ∧ Target d ty f ↔ Features.Permitted d ty f := by
  have equal := LevelAgreement.derives_iff X M I (fun j h => (lines j h).level)
    Δ (hs := locals) (fun j h => (safe j h).level) wt wd
  have fields := FieldLevels.declared_iff X M I Δ (fun j h => ⟨(lines j h).fields,(lines j h).level⟩)
    (fun j h => ⟨(safe j h).fields,(safe j h).level⟩) member wd wf (flags := f)
  have bounded := bounded_iff X M I Δ lines safe f
  have etaMode := expands_iff X M I Δ lines safe d f
  constructor
  · rintro ⟨test,prop,k,big⟩
    exact ⟨equal.mp test.level,(fields k).mp test.fields,prop,k,
      fun p => ⟨(test.record p).1,(test.record p).2,bounded.mp (test.bounded p)⟩,
      fun e => ⟨test.marker e,etaMode.mp test.expansion e⟩,big⟩
  · intro valid
    exact ⟨⟨fun p => ⟨(valid.project p).1,(valid.project p).2.1⟩,fun e => (valid.expand e).1,
      equal.mpr valid.level,(fields valid.singleton).mpr valid.fields,
      fun p => bounded.mpr (valid.project p).2.2,etaMode.mpr fun e => (valid.expand e).2⟩,
      valid.prop,valid.singleton,valid.eliminate⟩

theorem permitted_iff (d : InductDecl) (ty : InductiveType) (f : Features)
    (sole : d.types = [ty]) (wd : d.resultLevel.WF U) (wt : ty.level.WF U)
    (wf : ∀ c ∈ ty.ctors, ∀ field ∈ c.fields, field.level.WF U)
    (t : T B (LevelAgreement.context Δ U) expr)
    (view : AppliedFamily.Display B (LevelAgreement.context Δ U)) :
    Tests X M I Δ A U locals d ty f t view ↔ Features.Permitted d ty f := by
  have member : ty ∈ d.types := by simp [sole]
  refine Iff.trans ?_ (details_iff X M I Δ lines safe d ty f member wd wt wf)
  unfold Tests
  refine and_congr_right fun test => ?_
  exact AppliedFamily.explicit_iff X M I Δ
    (fun j h => ⟨(lines j h).spine,(lines j h).elimination,(lines j h).level⟩)
    (fun j h => ⟨(safe j h).spine,(safe j h).elimination,(safe j h).level⟩) d ty f sole wd
    (fun p => (test.record p).1) test.marker t view

end Specification

section Prefix

open Files (Names Issued)
variable {N : Type} (M : Places N) (I : GuardedPremises.Interpretation (Names N))
    (old : List (N × Files.Says N)) (Δ : List (Ty H Empty)) {U : Nat}

abbrev E (N : Type) (Δ : List (Ty H Empty)) (U : Nat) :=
  T (Names N) (LevelAgreement.context Δ U) expr

noncomputable def lookups (xs : List (E N Δ U × E N Δ U)) :
    Facts Judged (Names N) (LevelAgreement.context Δ U) :=
  xs.map fun pair => Elimination.bindsAt noSorts pair.1 pair.2

variable (xs : List (E N Δ U × E N Δ U))

/-- The declarations bind names, the local context binds variables.
Neither can add an elimination permission. The comparison works in
both directions, also for the empty library and an empty context. -/
theorem prefix_iff (d : InductDecl) (ty : InductiveType) (f : Features)
    (sole : d.types = [ty]) (wd : d.resultLevel.WF U) (wt : ty.level.WF U)
    (wf : ∀ c ∈ ty.ctors, ∀ field ∈ c.fields, field.level.WF U)
    (t : E N Δ U) (view : AppliedFamily.Display (Names N) (LevelAgreement.context Δ U)) :
    Tests noParameters M I Δ (Issued old) U (lookups Δ xs) d ty f t view ↔
      Features.decideBlock d [f] = true := by
  have localFacts : ∀ j ∈ lookups Δ xs, Separate j := by
    intro j h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    exact lookup_separate _ _
  rw [permitted_iff noParameters M I Δ issued_separate localFacts d ty f sole wd wt wf t view]
  rw [Features.decideBlock_iff]
  constructor
  · intro perm
    change Features.Aligned d f d.types [f]
    rw [sole]
    exact .cons ⟨by simp [Features.uniform],perm⟩ .nil
  · intro valid
    obtain ⟨_,_,eq,perm⟩ := valid.first
    rw [sole] at eq
    cases eq
    exact perm

/-- At a declared record, omitting a projection permission while
retaining eta is visible even if the earlier facts are unchanged. -/
theorem record_control (args : List (E N Δ 1 × E N Δ 1))
    (t : E N Δ 1) (view : AppliedFamily.Display (Names N) (LevelAgreement.context Δ 1)) :
    let d := CheckControls.wrapDecl
    let ty := d.types[0]'(by decide +kernel)
    let f := Revision.Controls.dataRecord
    Tests noParameters M I Δ (Issued old) 1 (lookups Δ args) d ty f t view ∧
    ¬ Tests noParameters M I Δ (Issued old) 1 (lookups Δ args) d ty {f with projections := false} t view := by
  intro d ty f
  have wf : ∀ c ∈ ty.ctors, ∀ field ∈ c.fields, field.level.WF 1 := by
    simp [ty,d,CheckControls.wrapDecl]
    decide +kernel
  have iff := fun (a : Features) =>
    prefix_iff M I old Δ args d ty a rfl (by decide +kernel) (by decide +kernel) wf t view
  exact ⟨(iff f).mpr Revision.Controls.wrap_permissions.2.1,fun invalid =>
    Bool.false_ne_true (Revision.Controls.wrap_permissions.2.2.2.symm.trans ((iff _).mp invalid))⟩

end Prefix

end DeclaredFeatures
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
