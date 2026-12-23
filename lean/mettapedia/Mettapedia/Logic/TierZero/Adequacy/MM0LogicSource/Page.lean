module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricCommands
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricStructuralReading
public import Mettapedia.GSLT.LanguageDef.ModuleSource.TheoryCommands
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.TheoryCommands
public import Mettapedia.GSLT.Compilation.Correctness.FamilyEquality
public import Mettapedia.Tools.KernelReflexivity

/-!
# The core of MM0's page as Lean reads it

`MM0Logic.module` presents the logic of MM0. MM0 is a frame for logics: a specification declares sorts, terms,
definitions and axioms, and MM0 itself supplies one judgment, `theorem(p)`, and one inference, conversion:
`theorem(p)` and `p == q` give `theorem(q)`.

This file loads the page, and the theory `PeanoArithmetic` that the page gives as an example. It writes the core
out in Lean. `core_read` says that the loader reads this judgment and this inference from the file. A specification
extends the core by operations over sorts of its own: `page cs` is the core with the operations `cs`, over any sorts.
`core_readings` lists the inferences of `page cs` with their unknowns, premises and conclusion, for every `cs`. Both
facts are checked by the kernel.

`derives_iff` carries the core out at terms: with any further inferences `I`, the derivable sequents of
`page cs` are the least set that contains the hypotheses and is closed under conversion and under `I`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts Requires supply unit empty request)
open SortInstantiation (atContext under)
open FamilyFormation (Reading two forall_two written_eq writtenHyps_eq query conclusion_strict premise_strict
  equation Instances DerivesWith)
open ParametricSource (frame)

section
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricCommands
#module_file "../../../../../../../metta/gslt/module/MM0Logic.module"
#module_theory "../../../../../../../metta/gslt/module/MM0Logic.module" PeanoArithmetic
end

variable {H : Sorts} {U V : Type}

/-! ## The judgment and the inference -/

/-- The sort parameter `S`. -/
def anySort : Ty H (Parameter ["S"]) := Ty.param ⟨"S", by decide⟩

/-- `theorem[S](S)`. -/
def coreJudgments : List (Scheme H ParametricDecode.Judgment) :=
  [⟨["S"], by decide, ⟨⟨"theorem", [⟨s!"argument:{0}", [], anySort⟩], []⟩, .ordinary⟩⟩]

/-- `Conversion[S] . p:S, q:S | theorem(p), [S] p == q |- theorem(q);` -/
def coreRules : List (Scheme H ParametricDecode.Rule) :=
  [⟨["S"], by decide, ⟨"Conversion", [("p", anySort), ("q", anySort)],
     [.call ⟨"theorem", [.fvar "p"]⟩,
      .proving (.holds .equation) [] (some (anySort, anySort)) (.fvar "p") (.fvar "q")],
     .judgment ⟨"theorem", [.fvar "q"]⟩, [], none, []⟩⟩]

/-- **The core is what the file says.** -/
theorem core_read : ParametricDeclarations.readNamed [] MM0Logic.module =
    .ok ⟨["MM0"], ⟨[], ⟨[], coreJudgments, coreRules⟩⟩⟩ := by kernel_reflexivity

/-- The definition with the operations `cs`, the judgment of the core and the inferences `rs`. -/
abbrev extended (cs : List (Scheme H Constructor)) (rs : List (Scheme H ParametricDecode.Rule)) :
    ParametricDecode.Declarations H := ⟨cs, coreJudgments, rs⟩

/-- The page of a specification with the operations `cs`: these operations, the judgment and the inference of
the core. Its definitions, axioms and dummy variables are further inferences. -/
abbrev page (cs : List (Scheme H Constructor)) : ParametricDecode.Declarations H := extended cs coreRules

/-- The operations of terms on the page. -/
abbrev Terms (cs : List (Scheme H Constructor)) : Schemes H Constructor := CollectionSplices.extend (.ofList cs)

abbrev Judged : Schemes H Relation := ParametricSource.relationTable coreJudgments

section
variable {cs : List (Scheme H Constructor)} {F : Frame (Constructor.signature (Terms cs) U)} {Γ : List (Ty H U)}

/-- Terms of the page over the names of a frame. -/
abbrev Tm (F : Frame (Constructor.signature (Terms cs) U)) (Γ : List (Ty H U)) (a : Ty H U) :=
  Term (ParametricSource.ParameterTerms (Terms cs) F) Γ a

/-- Judgments of the page over the names of a frame. -/
abbrev J (F : Frame (Constructor.signature (Terms cs) U)) (Γ : List (Ty H U)) :=
  HypotheticalJudgments.JudgmentAt (SortInstantiation.arities (Terms cs) Judged U) F Γ

/-- `theorem(p)` with a given sort argument. -/
def theoremAt (τ : Parameter ["S"] → Ty H U) (p : Tm F Γ (τ ⟨"S", by decide⟩)) : J F Γ :=
  ⟨⟨.inl (0 : Fin 1), τ⟩, .cons (bs := []) p .nil⟩

/-- `theorem(p)`. -/
def theoremOf {a : Ty H U} (p : Tm F Γ a) : J F Γ := theoremAt (fun _ => a) p

theorem theoremAt_eq {a : Ty H U} (τ : Parameter ["S"] → Ty H U) (h : τ = fun _ => a)
    (p : Tm F Γ (τ ⟨"S", by decide⟩)) (p' : Tm F Γ a) (same : HEq p p') : theoremAt τ p = theoremOf p' := by
  subst h; cases same; rfl

/-- `l == r` as the reader writes it, with the sorts of its two ends. -/
def equated {a : Ty H U} (l r : Tm F Γ a) : J F Γ :=
  ⟨⟨.inr (.holds .equation), fun x => if x.val = "A" then a else a⟩, .cons l (.cons r .nil)⟩

def equationAt (τ : Parameter ["A", "B"] → Ty H U)
    (l : Tm F Γ (τ ⟨"A", by decide⟩)) (r : Tm F Γ (τ ⟨"B", by decide⟩)) : J F Γ :=
  ⟨⟨.inr (.holds .equation), τ⟩, .cons l (.cons r .nil)⟩

theorem equationAt_eq {a : Ty H U} (τ : Parameter ["A", "B"] → Ty H U) (h : τ = fun _ => a)
    (l : Tm F Γ (τ ⟨"A", by decide⟩)) (r : Tm F Γ (τ ⟨"B", by decide⟩)) (l' r' : Tm F Γ a)
    (left : HEq l l') (right : HEq r r') : equationAt τ l r = equation (js := coreJudgments) l' r' := by
  subst h; cases left; cases right; rfl
end

/-! ## The readings -/

section
variable {cs : List (Scheme H Constructor)} {rs : List (Scheme H ParametricDecode.Rule)}

/-- The scope of an inference: its unknowns, their uses, and no captured variables. -/
def scope {names : List String} (unknowns : List (String × Ty H (Parameter names)))
    (uses : List (String × Nat)) : ParametricSource.Environment (extended cs rs) (Parameter names) :=
  ⟨unknowns, uses, unknowns.map fun p => (p.1, ⟨[], [], List.suffix_rfl⟩)⟩

/-- A premise under new variables and hypotheses. -/
def premise {F : Frame (Constructor.signature (Terms cs) U)} (binders : List (Ty H U))
    (hypotheses : List (J F (binders ++ []))) (judgment : J F (binders ++ [])) :
    ParametricSource.Condition (Terms cs) Judged F [] :=
  .claim ⟨binders, hypotheses, judgment⟩

/-- The sort argument of the judgment, as the reader supplies it. -/
abbrev sortArgument (a : Ty H U) : Parameter ["S"] → Ty H U :=
  fun x => [a].get ⟨["S"].idxOf x.val, List.idxOf_lt_length_of_mem x.property⟩

/-- `theorem(p)` and `p == q` give `theorem(q)`. -/
def conversion : Reading (extended cs rs) :=
  let E := scope [("p", anySort), ("q", anySort)] [("p", 0), ("q", 0)]
  let p : Tm (cs := cs) (frame E) [] anySort := .op (.inr (.mk (0 : Fin 2))) .nil
  let q : Tm (cs := cs) (frame E) [] anySort := .op (.inr (.mk (1 : Fin 2))) .nil
  .mk ["S"] E ([premise [] [] (theoremAt (sortArgument anySort) p), premise [] [] (equated p q)],
    theoremAt (sortArgument anySort) q)

/-- **The inferences of the page of any specification, as they are read**: conversion alone. -/
theorem core_readings (cs : List (Scheme H Constructor)) :
    FamilyFormation.readings (page cs) = .ok [conversion] := by kernel_rfl
end

/-! ## Conversion at terms -/

section
variable {cs : List (Scheme H Constructor)} {rs : List (Scheme H ParametricDecode.Rule)}
  {B : Frame (Constructor.signature (Terms cs) V)} {Ω : List (Ty H V)}

/-- The unknowns of a reading, supplied at sorts. -/
abbrev Supplied (r : Reading (extended cs rs)) (σ : Parameter r.names → Ty H V)
    (B : Frame (Constructor.signature (Terms cs) V)) (Ω : List (Ty H V)) :=
  OpenAssignment ((SortInstantiation.change (Terms cs) Judged σ).frame (frame r.scope)).arity B.arity Ω

theorem only_sort (τ : Parameter ["S"] → Ty H U) : τ = fun _ => τ ⟨"S", by decide⟩ := by
  funext ⟨x, mem⟩
  obtain rfl := List.mem_singleton.mp mem
  rfl

theorem theorem_at (σ : Parameter ["S"] → Ty H V) {p p' : Tm B Ω (σ ⟨"S", by decide⟩)} (h : p = p') :
    theoremAt (fun x => (sortArgument anySort x).subst σ) (kernel! p) = theoremOf p' := by
  subst h
  exact theoremAt_eq _ ((only_sort _).trans (by kernel_rfl)) _ _ (kernel! HEq.refl p)

theorem equation_at (σ : Parameter ["S"] → Ty H V) {l l' r r' : Tm B Ω (σ ⟨"S", by decide⟩)} (h : l = l')
    (k : r = r') :
    equationAt (fun x => (if x.val = "A" then (anySort : Ty H (Parameter ["S"])) else anySort).subst σ)
      (kernel! l) (kernel! r) = equation (js := coreJudgments) l' r' := by
  subst h k
  have same : (fun x : Parameter ["A", "B"] =>
      (if x.val = "A" then (anySort : Ty H (Parameter ["S"])) else anySort).subst σ) =
      fun _ => (anySort : Ty H (Parameter ["S"])).subst σ :=
    funext fun x => congrArg (Ty.subst σ) (ite_self (c := x.val = "A") _)
  exact equationAt_eq _ (same.trans (by kernel_rfl)) _ _ _ _ (kernel! HEq.refl l) (kernel! HEq.refl r)

variable [DecidableEq V] {C : GuardedPremises.Interpretation B} {D : Query Judged B → Prop}

theorem conversion_use (hs : Facts Judged B Ω) (σ : Parameter ["S"] → Ty H V)
    (θ : Supplied (cs := cs) (rs := rs) conversion σ B Ω) :
    let p : Tm B Ω (σ ⟨"S", by decide⟩) := kernel! θ (0 : Fin 2)
    let q : Tm B Ω (σ ⟨"S", by decide⟩) := kernel! θ (1 : Fin 2)
    ((∀ r ∈ (conversion (cs := cs) (rs := rs)).body.1, Requires C σ θ D r (unit B) (empty B) hs) →
      D ⟨Ω, hs, supply θ (unit B) (empty B) (atContext σ (conversion (cs := cs) (rs := rs)).body.2)⟩) ↔
    (D ⟨Ω, hs, theoremOf p⟩ ∧ D ⟨Ω, hs, equation (js := coreJudgments) p q⟩ → D ⟨Ω, hs, theoremOf q⟩) := by
  intro p q
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (by kernel_rfl) (query (writtenHyps_eq hs) (theorem_at σ (written_eq p)))
  · exact .trans (by kernel_rfl) (query (writtenHyps_eq hs) (equation_at σ (written_eq p) (written_eq q)))
  · exact .trans (by kernel_rfl) (theorem_at σ (written_eq q))

/-- A set of sequents that contains the hypotheses and is closed under conversion. -/
structure Closed (D : Query Judged B → Prop) : Prop where
  hypothesis : ∀ {Ω : List (Ty H V)} {hs : Facts Judged B Ω} {j}, j ∈ hs → D ⟨Ω, hs, j⟩
  conversion : ∀ {Ω : List (Ty H V)} (hs : Facts Judged B Ω) {a : Ty H V} (p q : Tm B Ω a),
    D ⟨Ω, hs, theoremOf p⟩ → D ⟨Ω, hs, equation (js := coreJudgments) p q⟩ → D ⟨Ω, hs, theoremOf q⟩

/-- **Being closed under the core is containing the hypotheses and being closed under conversion.** -/
theorem closed_iff :
    ((∀ {Γ} {hs : Facts Judged B Γ} {j}, j ∈ hs → D ⟨Γ, hs, j⟩) ∧ (conversion (cs := cs) (rs := rs)).Holds B C D) ↔
      Closed D := by
  constructor
  · rintro ⟨hypothesis, holds⟩
    exact ⟨hypothesis, fun hs a p q f g =>
      (conversion_use hs (fun _ => a) (two (kernel! p) (kernel! q))).mp (holds _ _ _ hs) ⟨f, g⟩⟩
  · exact fun closed => ⟨closed.hypothesis,
      fun _ σ θ hs => (conversion_use hs σ θ).mpr fun h => closed.conversion hs _ _ h.1 h.2⟩

/-- **What the page of a specification derives**: the least set of sequents that contains the hypotheses and is
closed under conversion and under the inferences `I` that the specification adds. -/
theorem derives_iff (I : Instances Judged B) (q : Query Judged B) :
    DerivesWith (FamilyFormation.reconstructed (page cs)) B C I q ↔
      ∀ D : Query Judged B → Prop, Closed D → I.Holds D → D q := by
  refine (FamilyFormation.derivesWith_iff_readings (core_readings cs) B C I q).trans ⟨?_, ?_⟩
  · intro least D closed
    have both := closed_iff (C := C) (rs := coreRules).mpr closed
    exact least D both.1 (List.forall_mem_singleton.mpr both.2)
  · intro least D hypothesis holds
    exact least D (closed_iff.mp ⟨hypothesis, holds _ (List.mem_singleton.mpr rfl)⟩)
end

end Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
