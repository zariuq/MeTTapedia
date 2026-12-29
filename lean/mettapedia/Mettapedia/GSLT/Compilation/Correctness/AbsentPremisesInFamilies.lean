module

public import Mettapedia.GSLT.Core.AbsentPremises
public import Mettapedia.GSLT.Compilation.Correctness.ContextualInd

/-!
# Programs with `not`, and families of them

A judgment `not J(a)` is asked as every other premise is. What tells it apart is that it holds when nothing of the form
`J(a, b)` does. So given what holds, it is an assumption of the program (`Negations.given_theory`), and in a family of
programs it is an assumption that each stage has to make anew. A judgment without a derivation at one stage can have one
at the next (`TheoryWithNot.Controls.lost_answer`), so the arrows have to carry these assumptions (`Family.carries`).

**A checked module** declares for `J` a judgment `not:J` with the inputs of `J`. It denies `J(a, b)` for all `b`, in the
same context and under the same hypotheses (`Program.negations`).

* A module has exactly one meaning if no name leads back to itself through `not` (`Program.existsUnique_meaning`). For
  this test the names that are written in the module suffice (`Interpretations.AskedNames`).
* **The compiled programs find exactly this meaning.** A judgment holds when a run of the program proves it from
  finitely many judgments `not J(a)` that hold (`holds_iff_run`).
* The limit of a family has the meaning that is found stage by stage (`Family.mem_limitHolds`, `Family.limit_meaning`).
  Finitely many questions hold in it exactly when one later stage answers all of them in one run
  (`Family.execution_iff`). For modules this is one installation of the source files (`execution_iff_with_not`).
* A search finds exactly what holds, if the judgments `not J(a)` that hold can be recognized from evidence that is
  enumerated beside the inferences (`Family.compile_iff`).
* A map of families carries what holds exactly when it carries the judgments `not J(a)` that hold (`Family.carry_iff`).

`Interpretations.DeniedJudgments` proves that `not:J(a)` says what is meant, and `Interpretations.OpenConditions` what a
step below a binder says that rests on it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler

open Mettapedia.Computability.PrefixEnumeration (Enumeration)

/-- A search that is also shown evidence for its assumptions. -/
def Code.adjoin {S : InferenceTheory.{0}} (C : Code S) {known : S.Judgment → Prop} {E : Type}
    (evidence : Enumeration E) (checks : S.Judgment → E → Bool) (right : ∀ x, known x ↔ ∃ e, checks x e) :
    Code (S.adjoin known) where
  Label := C.Label ⊕ E
  claims := C.claims
  labels := C.labels.sum evidence
  read
    | x, .inl label => C.read x label
    | x, .inr e => if checks x e then some [] else none
  presents x ps := by
    constructor
    · rintro (rule | ⟨rfl, there⟩)
      · obtain ⟨label, read⟩ := (C.presents x ps).mp rule
        exact ⟨.inl label, read⟩
      · obtain ⟨e, ok⟩ := (right x).mp there
        exact ⟨.inr e, ite_eq_left ok⟩
    · rintro ⟨label | e, read⟩
      · exact .inl ((C.presents x ps).mpr ⟨label, read⟩)
      · have seen : (if checks x e then some ([] : List S.Judgment) else none) = some ps := read
        by_cases ok : checks x e
        · rw [ite_eq_left ok] at seen
          exact .inr ⟨(Option.some.inj seen).symm, (right x).mpr ⟨e, ok⟩⟩
        · rw [ite_eq_right ok] at seen
          exact nomatch seen

end Mettapedia.GSLT.Compilation.Correctness.IndCompiler

namespace Mettapedia.GSLT.TheoryWithNot.Negations

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open InferenceTheory (judgments inject ambient along assumptions adjoined)

universe u

section Runs

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting

variable {S : InferenceTheory.{0}} (M : Negations S) {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type}
  {G : Type} (X : Interface.Frames Tm Hom) (a : Obj) (prior : G)

/-- **The compiled program of a language finds exactly what holds**: a judgment holds when a run proves it from finitely
many judgments `not J(a)` that hold. -/
theorem holds_iff_run {holds : Set S.Judgment} (meaning : M.theory.Meaning holds) (x : S.Judgment) :
    x ∈ holds ↔ ∃ known : List S.Judgment, (∀ y ∈ known, M.lacking holds y) ∧
      Compilation.Correctness.RuleExecution.proves S X a prior known x :=
  (M.meaning_iff.mp meaning x).trans ((S.finite_hypotheses _ x).trans (exists_congr fun known =>
    and_congr_right fun _ => (Compilation.Correctness.RuleExecution.proves_iff S X a prior known x).symm))

end Runs

/-- **A family of inferences with judgments `not J(a)`**, each stage with its meaning. The arrows carry the judgments
`not J(a)` that hold. -/
structure Family {J : Type u} [SmallCategory J] (D : J ⥤ InferenceTheory.{u}) where
  negations : ∀ i, Negations (D.obj i)
  holds : ∀ i, Set (D.obj i).Judgment
  meaning : ∀ i, (negations i).theory.Meaning (holds i)
  carries : ∀ {i j : J} (f : i ⟶ j) (x : (D.obj i).Judgment), (negations i).lacking (holds i) x →
    (negations j).lacking (holds j) ((D.map f).map x)

namespace Family

section Limit

variable {J : Type u} [SmallCategory J] {D : J ⥤ InferenceTheory.{u}} (N : Family D)

/-- The judgments `not J(a)` that hold at a stage. -/
def lacking (i : J) : (D.obj i).Judgment → Prop := (N.negations i).lacking (N.holds i)

/-- **What remains of the family without `not`**: at each stage the judgments `not J(a)` that hold there are assumed. So
all that is proved of families of inferences without `not` can be used for it. -/
def stages : J ⥤ InferenceTheory.{u} := adjoined D N.lacking fun f x lacks => .hyp (N.carries f x lacks)

theorem holds_iff (i : J) (x : (D.obj i).Judgment) : x ∈ N.holds i ↔ (D.obj i).Derives (N.lacking i) x :=
  (N.negations i).meaning_iff.mp (N.meaning i) x

/-- What holds is carried. -/
theorem kept {i j : J} (f : i ⟶ j) {x : (D.obj i).Judgment} (there : x ∈ N.holds i) :
    (D.map f).map x ∈ N.holds j :=
  (N.holds_iff j _).mpr
    ((D.map f).derives (fun y lacks => .hyp (N.carries f y lacks)) ((N.holds_iff i x).mp there))

noncomputable section

/-- **What holds in the limit**: what is derived from the judgments `not J(a)` that hold at the stages. -/
def limitHolds : Set (ambient D).Judgment := {x | (ambient D).Derives (assumptions D N.lacking) x}

theorem stages_iff (x : (ambient D).Judgment) : (ambient N.stages).Holds x ↔ x ∈ N.limitHolds :=
  InferenceTheory.adjoined_iff D N.lacking (fun f x lacks => .hyp (N.carries f x lacks)) x

/-- What holds in the limit holds at a later stage. -/
theorem mem_limitHolds [IsFiltered J] {i : J} (x : (D.obj i).Judgment) :
    inject D i x ∈ N.limitHolds ↔ ∃ (j : J) (f : i ⟶ j), (D.map f).map x ∈ N.holds j :=
  (InferenceTheory.finite_stage D N.lacking (fun f x lacks => .hyp (N.carries f x lacks)) x).trans
    (exists_congr fun j => exists_congr fun _ => (N.holds_iff j _).symm)

/-- The judgments `not J(a)` of the limit are those of the stages. Each denies the images of all that it denies at some
stage. -/
def limit : Negations (ambient D) where
  denials := {z | ∃ (i : J) (x : (D.obj i).Judgment), x ∈ (N.negations i).denials ∧ inject D i x = z}
  denied z := {w | ∃ (i : J) (x y : (D.obj i).Judgment), inject D i x = z ∧ y ∈ (N.negations i).denied x ∧
    inject D i y = w}

/-- **The limit means what is found stage by stage**, if an answer to `J(a)` goes to an answer to the image of `J(a)`.
-/
theorem limit_meaning [IsFiltered J] (answers : ∀ {i j : J} (f : i ⟶ j) {x y : (D.obj i).Judgment},
    y ∈ (N.negations i).denied x → (D.map f).map y ∈ (N.negations j).denied ((D.map f).map x)) :
    N.limit.theory.Meaning N.limitHolds := by
  have same : N.limit.lacking N.limitHolds = assumptions D N.lacking := by
    refine funext fun z => propext ⟨?_, ?_⟩
    · rintro ⟨⟨i, x, denial, rfl⟩, lacks⟩
      refine ⟨i, x, ⟨denial, fun y inside there => ?_⟩, rfl⟩
      refine lacks _ ⟨i, x, y, rfl, inside, rfl⟩ ((N.mem_limitHolds y).mpr ⟨i, 𝟙 i, ?_⟩)
      rw [D.map_id]
      exact there
    · rintro ⟨i, x, lacks, rfl⟩
      refine ⟨⟨i, x, lacks.1, rfl⟩, ?_⟩
      rintro _ ⟨i', x', y, alike, inside, rfl⟩ there
      obtain ⟨j, f, there⟩ := (N.mem_limitHolds y).mp there
      obtain ⟨k, u, v, meets⟩ := (Types.FilteredColimit.colimit_eq_iff (D ⋙ judgments)
        (i := i') (j := i) (xi := x') (xj := x)).mp alike
      change (D.map u).map x' = (D.map v).map x at meets
      obtain ⟨l, p, q, square⟩ := IsFiltered.span f u
      have first : (D.map (f ≫ p)).map y ∈ N.holds l := by
        rw [D.map_comp]
        exact N.kept p there
      have second : (D.map (u ≫ q)).map x' = (D.map (v ≫ q)).map x := by
        rw [D.map_comp, D.map_comp]
        exact congrArg (D.map q).map meets
      refine (N.carries (v ≫ q) x lacks).2 _ ?_ first
      rw [square, ← second]
      exact answers (u ≫ q) inside
  refine N.limit.meaning_iff.mpr fun z => ?_
  rw [same]
  exact Iff.rfl

end

end Limit

/-! ### Programs -/

section Programs

open Compilation.Correctness
open Compilation.Correctness.IndCompiler (Code)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting

variable {J : Type} [SmallCategory J] [DecidableEq J] (P : PresentedRoutes.Presentation J)
  {D : _root_.CategoryTheory.Quotient P.relation ⥤ InferenceTheory.{0}}

/-- To give such a family over written routes, it is enough to look at the arrows before their equations. -/
def overRoutes (negations : ∀ i : J, Negations (D.obj (P.project.obj i)))
    (holds : ∀ i : J, Set (D.obj (P.project.obj i)).Judgment) (meaning : ∀ i, (negations i).theory.Meaning (holds i))
    (carries : ∀ {i j : J} (f : i ⟶ j) (x : (D.obj (P.project.obj i)).Judgment), (negations i).lacking (holds i) x →
      (negations j).lacking (holds j) ((D.map (P.project.map f)).map x)) : Family D where
  negations i := negations i.as
  holds i := holds i.as
  meaning i := meaning i.as
  carries {i j} f := by
    refine _root_.CategoryTheory.Quotient.induction (r := P.relation) (P := fun {i j} f =>
      ∀ x : (D.obj i).Judgment, (negations i.as).lacking (holds i.as) x →
        (negations j.as).lacking (holds j.as) ((D.map f).map x)) ?_ f
    exact fun f x lacks => carries f x lacks

variable (N : Family D) (free : P.Free) (certs : P.Supported) {sites : List J} {links : List Nat}
  (inside : P.Inside sites.toFinset links) {V : Type} (src : V → sites.toFinset)
  (claim : ∀ v, (D.obj (P.project.obj (src v).val)).Judgment) {m : ℕ} (goals : Fin m → V)

include free certs inside in
private theorem together : (∀ i, inject D (P.project.obj (src (goals i)).val) (claim (goals i)) ∈ N.limitHolds) ↔
    ∃ k word legs, P.Certified sites.toFinset links k word legs ∧ ∀ i, (N.stages.obj (P.project.obj k)).Holds
      ((D.map (P.project.map (legs _ (src (goals i)).property))).map (claim (goals i))) := by
  have joint := FilteredSequents.simultaneous P free certs N.stages inside src claim (fun _ : Fin m => []) goals
  have none : ∀ {S : InferenceTheory.{0}} {x : S.Judgment}, S.Derives (· ∈ ([] : List S.Judgment)) x ↔ S.Holds x :=
    fun {S _} => ⟨(InferenceTheory.Translation.id S).derives (fun _ no => (List.not_mem_nil no).elim),
      (InferenceTheory.Translation.id S).derives (fun _ no => no.elim)⟩
  refine Iff.trans (forall_congr' fun i => ?_) (joint.trans ?_)
  · exact (N.stages_iff _).symm.trans none.symm
  · exact exists_congr fun k => exists_congr fun word => exists_congr fun legs =>
      and_congr_right fun _ => forall_congr' fun i => none

variable {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type} (X : Interface.Frames Tm Hom) (a : Obj)
  (prior : G)

include free certs inside in
/-- **The compiled programs find exactly what holds.** Finitely many questions hold in the limit exactly when one later
stage answers all of them in one run, from finitely many judgments `not J(a)` that hold at this stage. -/
theorem execution_iff :
    (∀ i, inject D (P.project.obj (src (goals i)).val) (claim (goals i)) ∈ N.limitHolds) ↔
      ∃ k word legs, P.Certified sites.toFinset links k word legs ∧
        ∃ known : List (D.obj (P.project.obj k)).Judgment, (∀ y ∈ known, N.lacking (P.project.obj k) y) ∧
          Code.execute X a prior (S := D.obj (P.project.obj k)) fun i =>
            (known, (D.map (P.project.map (legs _ (src (goals i)).property))).map (claim (goals i))) := by
  refine (N.together P free certs inside src claim goals).trans (exists_congr fun k => exists_congr fun word =>
    exists_congr fun legs => and_congr_right fun _ => ?_)
  simp only [Code.executes]
  have known : ∀ x : (D.obj (P.project.obj k)).Judgment, (N.stages.obj (P.project.obj k)).Holds x ↔
      ∃ xs : List (D.obj (P.project.obj k)).Judgment, (∀ y ∈ xs, N.lacking (P.project.obj k) y) ∧
        (D.obj (P.project.obj k)).Derives (· ∈ xs) x := fun x =>
    ((D.obj (P.project.obj k)).adjoin_iff _ x).trans ((D.obj (P.project.obj k)).finite_hypotheses _ x)
  constructor
  · intro each
    choose xs lacks derived using fun i => (known _).mp (each i)
    refine ⟨(List.finRange m).flatMap xs, fun y mem => ?_, fun i => ?_⟩
    · obtain ⟨i, _, mem⟩ := List.mem_flatMap.mp mem
      exact lacks i y mem
    · exact (D.obj (P.project.obj k)).weaken
        (fun y mem => List.mem_flatMap.mpr ⟨i, List.mem_finRange i, mem⟩) (derived i)
  · rintro ⟨xs, lacks, derived⟩ i
    exact (known _).mpr ⟨xs, lacks, derived i⟩

variable (ne : sites ≠ []) (codes : ∀ i : J, Code (N.stages.obj (P.project.obj i)))
  [deq : ∀ i : J, DecidableEq (N.stages.obj (P.project.obj i)).Judgment]

include free certs inside in
/-- **A search finds exactly what holds**, if at each stage the judgments `not J(a)` that hold can be recognized:
`codes` enumerates the inferences of a stage together with evidence for these judgments, for instance by `Code.adjoin`.
-/
theorem compile_iff :
    (∃ n, IndCompiler.Diagrams.search P (P.project ⋙ N.stages) codes sites ne links src claim
      (fun _ : Fin m => []) goals n) ↔
      ∀ i, inject D (P.project.obj (src (goals i)).val) (claim (goals i)) ∈ N.limitHolds := by
  unfold IndCompiler.Diagrams.search
  rw [P.search_iff, and_iff_right inside]
  simp only [Code.all_iff]
  have joint := FilteredSequents.simultaneous P free certs N.stages inside src claim (fun _ : Fin m => []) goals
  refine joint.symm.trans (forall_congr' fun i => ?_)
  refine Iff.trans ⟨?_, ?_⟩ (N.stages_iff _)
  · exact (InferenceTheory.Translation.id _).derives fun _ no => nomatch no
  · exact (InferenceTheory.Translation.id _).derives fun _ no => no.elim

end Programs

/-! ### Maps of families -/

section Maps

open Mettapedia.CategoryTheory (IndDiagram)

variable {X Y : IndDiagram InferenceTheory.{u}} (N : Family X.F) (M : Family Y.F) (f : X.value ⟶ Y.value)

/-- **A map of families carries what holds exactly when it carries the judgments `not J(a)` that hold.** -/
theorem carry_iff : (∀ x ∈ N.limitHolds, (InferenceTheory.transport f).map x ∈ M.limitHolds) ↔
    ∀ (i : X.I) (x : (X.F.obj i).Judgment), N.lacking i x →
      (InferenceTheory.transport f).map (inject X.F i x) ∈ M.limitHolds := by
  constructor
  · exact fun carries i x lacks => carries _ (.hyp ⟨i, x, lacks, rfl⟩)
  · intro carries x there
    refine (InferenceTheory.transport f).derives ?_ there
    rintro _ ⟨i, x, lacks, rfl⟩
    exact carries i x lacks

/-- It is enough that each of them goes to something that holds at one stage of the other family. -/
theorem carry_of_representatives
    (carries : ∀ (i : X.I) (x : (X.F.obj i).Judgment), N.lacking i x → ∃ (j : Y.I) (g : X.F.obj i ⟶ Y.F.obj j),
      IndDiagram.Represents f i j g ∧ g.map x ∈ M.holds j) {x : (ambient X.F).Judgment} (there : x ∈ N.limitHolds) :
    (InferenceTheory.transport f).map x ∈ M.limitHolds := by
  refine (N.carry_iff M f).mpr (fun i x lacks => ?_) x there
  obtain ⟨j, g, rep, holds⟩ := carries i x lacks
  rw [InferenceTheory.transport_inject rep]
  refine (M.mem_limitHolds _).mpr ⟨j, 𝟙 j, ?_⟩
  rw [Y.F.map_id]
  exact holds

end Maps

end Family

end Mettapedia.GSLT.TheoryWithNot.Negations

/-! ## Checked modules -/

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual

open _root_.CategoryTheory
open InferenceTheory (inject)
open TheoryWithNot (Negations)
open DependentJudgments
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting

universe u

/-- **What the judgments `not J(a)` of a program deny**: `J(a, b)` for all `b`, in the same context and under the same
hypotheses. The arguments `a` can be written in another way there, for a claim holds in each way to write it. -/
def Program.negations (P : Program) (table : List (Denial P.root.judgments)) : Negations P.system where
  denials := {x | ∃ d ∈ table, ∃ (n : ℕ) (Γ : Context n) (hs : List (Call P.root.judgments n)) (values : _),
    x.val = ⟨n, Γ, hs, .judgment ⟨d.denial, values⟩⟩}
  denied x := {y | ∃ d ∈ table, ∃ (n : ℕ) (Γ : Context n) (hs ks : List (Call P.root.judgments n)) (asked values : _),
    x.val = ⟨n, Γ, hs, .judgment ⟨d.denial, asked⟩⟩ ∧ y.val = ⟨n, Γ, ks, .judgment ⟨d.judgment, values⟩⟩ ∧
      (∀ q, q ∈ hs ↔ q ∈ ks) ∧ ∀ i, Motion.Display.Related P.root (asked i) (values (d.input i))}

/-- The name of what is asked. -/
def Program.name (P : Program) (q : Motion.Query P.root) : Name P.root.judgments.length :=
  match q.goal with
  | .judgment c => .judgment c.index
  | .step _ _ | .path _ _ | .equation _ _ _ => .movement
  | .apart _ _ _ | .absent _ _ => .comparison

/-- The name of what a claim asks. -/
def Program.asked (P : Program) (x : P.Claim) : Name P.root.judgments.length := P.name x.val

theorem Program.asked_judgment (P : Program) {x : P.Claim} {n : ℕ} {Γ : Context n} {hs : List (Call P.root.judgments n)}
    {c : Call P.root.judgments n} (form : x.val = ⟨n, Γ, hs, .judgment c⟩) : P.asked x = .judgment c.index := by
  obtain ⟨_, typed⟩ := x
  obtain rfl := form
  rfl

/-- The first name asks the second: in an inference for the first one the second is among the premises, or the first is
`not:J` and the second `J`. -/
def Program.Asks (P : Program) (table : List (Denial P.root.judgments)) (one other : Name P.root.judgments.length) :
    Prop :=
  (∃ x ps, P.system.rule x ps ∧ P.asked x = one ∧ ∃ y ∈ ps, P.asked y = other) ∨
    ∃ d ∈ table, one = .judgment d.denial ∧ other = .judgment d.judgment

/-- **A module has exactly one meaning if no name leads back to itself through `not`.** -/
theorem Program.existsUnique_meaning (P : Program) (table : List (Denial P.root.judgments))
    (noCircle : ∀ d ∈ table, ¬ Relation.ReflTransGen (P.Asks table) (.judgment d.judgment) (.judgment d.denial)) :
    ∃! holds, (P.negations table).theory.Meaning holds := by
  refine TheoryWithNot.Layered.existsUnique_meaning (TheoryWithNot.layered_of_names P.asked
    (fun one other => ∃ x ps, P.system.rule x ps ∧ P.asked x = one ∧ ∃ y ∈ ps, P.asked y = other)
    (fun one other => ∃ d ∈ table, one = .judgment d.denial ∧ other = .judgment d.judgment) ?_ ?_)
  · rintro x ps absent (⟨rule, rfl⟩ | ⟨⟨rfl, _⟩, rfl⟩)
    · exact ⟨fun y mem => ⟨x, ps, rule, rfl, y, mem, rfl⟩, fun _ none => none.elim⟩
    · refine ⟨fun _ none => (List.not_mem_nil none).elim, ?_⟩
      rintro y ⟨d, mem, n, Γ, hs, ks, asked, values, first, second, _⟩
      exact ⟨d, mem, P.asked_judgment first, P.asked_judgment second⟩
  · rintro _ _ ⟨d, mem, rfl, rfl⟩
    exact noCircle d mem

variable {J : Type} [SmallCategory J] [DecidableEq J] {m : Nat} (P : PresentedRoutes.Presentation J)
  (F : J ⥤ Language) {sites : List J} {links : List Nat} {V : Type} (src : V → sites.toFinset)
  (claim : ∀ v, (F.obj (src v).val).Claim) (goals : Fin m → V)
  {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type} (X : Interface.Frames Tm Hom) (a : Obj)
  (prior : G)

/-- **Modules with `not`.** Finitely many questions hold in the limit of a family of checked modules exactly when one
installation of the source files at one later stage answers all of them in one run, from finitely many judgments
`not J(a)` that hold at this stage. -/
theorem execution_iff_with_not (free : P.Free) (certs : P.Supported) (respects : P.Respects F)
    (inside : P.Inside sites.toFinset links)
    (N : Negations.Family ((P.diagram free certs F respects).F ⋙ systems)) :
    (∀ i, inject ((P.diagram free certs F respects).F ⋙ systems) (P.project.obj (src (goals i)).val)
        (claim (goals i)) ∈ N.limitHolds) ↔
      ∃ k word legs, P.Certified sites.toFinset links k word legs ∧
        (∃ h p, Installation.check (F.obj k).installation.source p h = some (F.obj k).installation) ∧
        ∃ known : List (F.obj k).Claim, (∀ y ∈ known, N.lacking (P.project.obj k) y) ∧
          Code.execute X a prior (S := systems.obj (F.obj k)) fun i =>
            (known, (systems.map (F.map (legs _ (src (goals i)).property))).map (claim (goals i))) := by
  refine (N.execution_iff P free certs inside src claim goals X a prior).trans ?_
  exact exists_congr fun k => exists_congr fun word => exists_congr fun legs => and_congr_right fun _ =>
    (and_iff_right (F.obj k).installation.issued).symm

end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual
