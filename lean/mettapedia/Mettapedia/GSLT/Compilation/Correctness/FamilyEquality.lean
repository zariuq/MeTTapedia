module

public import Mettapedia.GSLT.Compilation.Correctness.FamilyReadings

/-!
# Equality in a definition with judgments

A definition writes an equation once, for its unknowns. By `l == r` it means the equality that all its
equations generate: equal terms can be exchanged anywhere inside a term, also below a binder, in either
direction and in any number of steps. An equation can have premises, and an inference can have an equation as
a premise, so equality and the other judgments are defined together.

`EqualityLaw` lists the inferences of equality: it is reflexive, symmetric and transitive, and every
operation respects it. `DerivesWith` is what a definition derives together with further inferences, given by
their instances. With `EqualityLaw` it is the meaning of a definition that uses `==`. For equations without
premises, on a plain binding signature, the same closure is `EqClosure`.

The program of a definition is extended by the further inferences in the same way, and evaluates exactly what
the two derive together (`executionWith_iff`).
-/

@[expose] public section

set_option autoImplicit false

/-! ## Programs with further inferences -/

namespace Mettapedia.GSLT.Compilation.Hosting.Premises.CallReturn

variable {Request Test RuleId : Type}

/-- Ask the requests in their order, then answer. -/
def asking (ps : List Request) : Body Request Unit Test :=
  ps.foldr (fun p rest => .invoke p fun _ => rest) (.yield ())

theorem withoutFresh_asking (ps : List Request) :
    withoutFresh (asking ps : Body Request Unit Test) = asking ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => exact congrArg (fun rest => Body.invoke p fun _ => rest) ih

theorem asking_holds (tests : Test → Prop) (D : Request → Prop) (ps : List Request) :
    (asking ps).holdsIn tests (fun q _ => D q) () ↔ ∀ p ∈ ps, D p := by
  induction ps with
  | nil => simp [asking, Body.holdsIn]
  | cons p ps ih =>
    rw [List.forall_mem_cons, ← ih]
    exact ⟨fun ⟨_, first, rest⟩ => ⟨first, rest⟩, fun ⟨first, rest⟩ => ⟨(), first, rest⟩⟩

/-- A program together with further inferences. Each is given by its premises and its conclusion. -/
def Program.extend (P : Program Request Unit Test RuleId) (I : List Request → Request → Prop) :
    Program Request Unit Test (RuleId ⊕ List Request) where
  entry q r b := match r with
    | .inl rule => P.entry q rule b
    | .inr ps => I ps q ∧ b = asking ps
  holds := P.holds
  opensNames := P.opensNames

/-- A set of requests is closed under the extended program exactly when it is closed under the program
and under the further inferences. -/
theorem Program.extend_closed (P : Program Request Unit Test RuleId) (I : List Request → Request → Prop)
    (D : Request → Prop) :
    (P.extend I).consequence (fun q _ => D q) ≤ (fun q _ => D q) ↔
      P.consequence (fun q _ => D q) ≤ (fun q _ => D q) ∧ ∀ ps q, I ps q → (∀ p ∈ ps, D p) → D q := by
  have kept (ps : List Request) : (P.extend I).scopedBody (asking ps) = asking ps := by
    unfold Program.scopedBody
    split
    · rfl
    · exact withoutFresh_asking ps
  constructor
  · intro closed
    refine ⟨fun q v ⟨r, b, entry, holds⟩ => closed q v ⟨.inl r, b, entry, holds⟩, fun ps q rule all => ?_⟩
    refine closed q () ⟨.inr ps, asking ps, ⟨rule, rfl⟩, ?_⟩
    rw [kept]
    exact (asking_holds P.holds D ps).mpr all
  · rintro ⟨closed, further⟩ q ⟨⟩ ⟨r, b, entry, holds⟩
    cases r with
    | inl r => exact closed q () ⟨r, b, entry, holds⟩
    | inr ps =>
      obtain ⟨rule, rfl⟩ := entry
      rw [kept] at holds
      exact further ps q rule ((asking_holds P.holds D ps).mp holds)

end Mettapedia.GSLT.Compilation.Hosting.Premises.CallReturn

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyFormation

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open ParametricDecode (Declarations)
open ParametricSource (objects relations relationTable ParameterTerms)
open HypotheticalJudgments (JudgmentAt)
open GuardedPremises (Query Facts)
open Hosting.Premises

variable {H : Sorts} {V : Type}

/-! ## A definition with further inferences -/

section
variable {cs : Schemes H Constructor} {rs : Schemes H Relation}

/-- Inferences given by their instances: the premises of an instance and its conclusion. -/
abbrev Instances (rs : Schemes H Relation) (B : Frame (Constructor.signature cs V)) :=
  List (Query rs B) → Query rs B → Prop

/-- The set `D` passes from the premises of every instance to its conclusion. -/
def Instances.Holds {B : Frame (Constructor.signature cs V)} (I : Instances rs B)
    (D : Query rs B → Prop) : Prop :=
  ∀ ps q, I ps q → (∀ p ∈ ps, D p) → D q

theorem Instances.holds_sup {B : Frame (Constructor.signature cs V)} (I J : Instances rs B)
    (D : Query rs B → Prop) : Instances.Holds (I ⊔ J) D ↔ I.Holds D ∧ J.Holds D :=
  ⟨fun h => ⟨fun ps q i => h ps q (.inl i), fun ps q j => h ps q (.inr j)⟩,
    fun ⟨hi, hj⟩ ps q r => r.elim (hi ps q) (hj ps q)⟩

variable (F : ElaboratedFamily cs rs) (B : Frame (Constructor.signature (CollectionSplices.extend cs) V))
  [DecidableEq V] (C : GuardedPremises.Interpretation B) (I : Instances rs B)

/-- **What a family of inferences derives together with further inferences**: the least set of sequents
that contains the hypotheses and is closed under both. -/
def DerivesWith (q : Query rs B) : Prop :=
  ∀ D : Query rs B → Prop, ClosedOf F B C (fun _ _ => True) D → I.Holds D → D q

/-- The program of the family, extended by the further inferences. -/
abbrev programWith := (programOf F B C).extend I

theorem programWith_closed (D : Query rs B → Prop) :
    (programWith F B C I).consequence (fun q _ => D q) ≤ (fun q _ => D q) ↔
      ClosedOf F B C (fun _ _ => True) D ∧ I.Holds D :=
  (CallReturn.Program.extend_closed (programOf F B C) I D).trans
    (and_congr_left' (closedOf_iff F B C (fun _ _ => True) D).symm)

theorem programWith_iff (q : Query rs B) :
    (programWith F B C I).leastModel q () ↔ DerivesWith F B C I q := by
  constructor
  · intro h D closed further
    exact (programWith F B C I).leastModel_le ((programWith_closed F B C I D).mpr ⟨closed, further⟩) q () h
  · intro h
    have least : (programWith F B C I).consequence (fun q _ => (programWith F B C I).leastModel q ()) ≤
        (fun q _ => (programWith F B C I).leastModel q ()) :=
      (programWith F B C I).consequence_leastModel.le
    obtain ⟨closed, further⟩ := (programWith_closed F B C I _).mp least
    exact h _ closed further

/-- **The extended program evaluates a sequent exactly when it is derivable.** -/
theorem executionWith_iff (q : Query rs B) :
    (∃ tr, CallReturn.Evaluation (programWith F B C I) (.call q) () tr) ↔ DerivesWith F B C I q :=
  ((programWith F B C I).leastModel_iff_derivable q ()).symm.trans (programWith_iff F B C I q)

/-- The derivable sequents are closed under the family and under the further inferences. -/
theorem derivesWith_closed :
    ClosedOf F B C (fun _ _ => True) (DerivesWith F B C I) ∧ I.Holds (DerivesWith F B C I) := by
  have same : DerivesWith F B C I = fun q => (programWith F B C I).leastModel q () :=
    funext fun q => propext (programWith_iff F B C I q).symm
  rw [same, ← programWith_closed]
  exact (programWith F B C I).consequence_leastModel.le

theorem DerivesWith.of_derives {q : Query rs B} (h : DerivesOf F B C q) : DerivesWith F B C I q :=
  fun D closed _ => h D closed

theorem DerivesWith.mono {I J : Instances rs B} (more : I ≤ J) {q : Query rs B}
    (h : DerivesWith F B C I q) : DerivesWith F B C J q :=
  fun D closed further => h D closed fun ps q rule => further ps q (more ps q rule)

end

/-- Derivability with further inferences, by the inferences of the definition as they are read. -/
theorem derivesWith_iff_readings [DecidableEq V] {d : Declarations H} {rs : List (Reading d)}
    (read : readings d = .ok rs) (B : Frame (objects d V)) (C : GuardedPremises.Interpretation B)
    (I : Instances (relations d) B) (q : Query (relations d) B) :
    DerivesWith (reconstructed d) B C I q ↔ ∀ D : Query (relations d) B → Prop,
      (∀ {Γ} {hs : Facts (relations d) B Γ} {j}, j ∈ hs → D ⟨Γ, hs, j⟩) →
        (∀ r ∈ rs, r.Holds B C D) → I.Holds D → D q :=
  ⟨fun derived D hypothesis inferences =>
    derived D ((closed_iff_readings read B C D).mpr ⟨hypothesis, inferences⟩),
    fun least D closed =>
      least D ((closed_iff_readings read B C D).mp closed).1 ((closed_iff_readings read B C D).mp closed).2⟩

/-! ## The inferences of equality -/

section
variable {cs : Schemes H Constructor} {js : List (Scheme H ParametricDecode.Judgment)}
  {B : Frame (Constructor.signature cs V)} {Γ : List (Ty H V)}

/-- The judgment `l == r` between two terms of one sort. -/
def equation {s : Ty H V} (l r : Term (ParameterTerms cs B) Γ s) :
    JudgmentAt (SortInstantiation.arities cs (relationTable js) V) B Γ :=
  ⟨⟨.inr (.holds .equation), fun _ => s⟩, .cons l (.cons r .nil)⟩

/-- The equations between corresponding arguments. Each stands below the binders of its place. -/
def equations (hs : Facts (relationTable js) B Γ) : {places : List (List (Ty H V) × Ty H V)} →
    Args (ParameterTerms cs B) places Γ → Args (ParameterTerms cs B) places Γ →
      List (Query (relationTable js) B)
  | _, .nil, .nil => []
  | _, .cons (bs := bs) x xs, .cons y ys =>
    ⟨bs ++ Γ, hs.map fun j => j.weaken (S := Constructor.signature cs V) bs, equation x y⟩ :: equations hs xs ys

/-- **The inferences of equality**: it is reflexive, symmetric and transitive, and every operation of the
definition and every name of its frame respects it. -/
inductive EqualityLaw : Instances (relationTable js) B
  | refl {Γ : List (Ty H V)} (hs : Facts (relationTable js) B Γ) {s : Ty H V}
      (t : Term (ParameterTerms cs B) Γ s) : EqualityLaw [] ⟨Γ, hs, equation t t⟩
  | symm {Γ : List (Ty H V)} (hs : Facts (relationTable js) B Γ) {s : Ty H V}
      (l r : Term (ParameterTerms cs B) Γ s) : EqualityLaw [⟨Γ, hs, equation l r⟩] ⟨Γ, hs, equation r l⟩
  | trans {Γ : List (Ty H V)} (hs : Facts (relationTable js) B Γ) {s : Ty H V}
      (l m r : Term (ParameterTerms cs B) Γ s) :
      EqualityLaw [⟨Γ, hs, equation l m⟩, ⟨Γ, hs, equation m r⟩] ⟨Γ, hs, equation l r⟩
  | congr {Γ : List (Ty H V)} (hs : Facts (relationTable js) B Γ) {s : Ty H V}
      (o : (ParameterTerms cs B).Op s) (xs ys : Args (ParameterTerms cs B) ((ParameterTerms cs B).arity o) Γ) :
      EqualityLaw (equations hs xs ys) ⟨Γ, hs, equation (.op o xs) (.op o ys)⟩

/-- The same, as properties of a set of sequents. -/
structure Equality (D : Query (relationTable js) B → Prop) : Prop where
  refl : ∀ {Γ : List (Ty H V)} (hs : Facts (relationTable js) B Γ) {s : Ty H V}
    (t : Term (ParameterTerms cs B) Γ s), D ⟨Γ, hs, equation t t⟩
  symm : ∀ {Γ : List (Ty H V)} {hs : Facts (relationTable js) B Γ} {s : Ty H V}
    {l r : Term (ParameterTerms cs B) Γ s}, D ⟨Γ, hs, equation l r⟩ → D ⟨Γ, hs, equation r l⟩
  trans : ∀ {Γ : List (Ty H V)} {hs : Facts (relationTable js) B Γ} {s : Ty H V}
    {l m r : Term (ParameterTerms cs B) Γ s},
      D ⟨Γ, hs, equation l m⟩ → D ⟨Γ, hs, equation m r⟩ → D ⟨Γ, hs, equation l r⟩
  congr : ∀ {Γ : List (Ty H V)} {hs : Facts (relationTable js) B Γ} {s : Ty H V}
    (o : (ParameterTerms cs B).Op s) {xs ys : Args (ParameterTerms cs B) ((ParameterTerms cs B).arity o) Γ},
      (∀ q ∈ equations hs xs ys, D q) → D ⟨Γ, hs, equation (.op o xs) (.op o ys)⟩

theorem equality_iff (D : Query (relationTable js) B → Prop) :
    Instances.Holds EqualityLaw D ↔ Equality D := by
  constructor
  · intro h
    exact ⟨fun hs _ t => h _ _ (.refl hs t) (by simp),
      fun e => h _ _ (.symm _ _ _) (by simpa using e),
      fun e₁ e₂ => h _ _ (.trans _ _ _ _) (by simpa using ⟨e₁, e₂⟩),
      fun o _ _ all => h _ _ (.congr _ o _ _) all⟩
  · intro e ps q law all
    cases law with
    | refl hs t => exact e.refl hs t
    | symm hs l r => exact e.symm (all _ (by simp))
    | trans hs l m r => exact e.trans (all ⟨_, hs, equation l m⟩ (by simp)) (all ⟨_, hs, equation m r⟩ (by simp))
    | congr hs o xs ys => exact e.congr o all

/-- Every argument is equal to itself, so an operation can be changed at one argument. -/
theorem Equality.equations_refl {D : Query (relationTable js) B → Prop} (e : Equality D) :
    ∀ {places : List (List (Ty H V) × Ty H V)} (hs : Facts (relationTable js) B Γ)
      (xs : Args (ParameterTerms cs B) places Γ), ∀ q ∈ equations hs xs xs, D q
  | _, _, .nil => by simp [equations]
  | _, hs, .cons x xs => by
    simp only [equations, List.forall_mem_cons]
    exact ⟨e.refl _ x, e.equations_refl hs xs⟩
end

end Mettapedia.GSLT.Compilation.Correctness.FamilyFormation
