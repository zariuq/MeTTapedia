module

public import Mettapedia.Logic.Diagonal.Lawvere

/-!
# Provability stages and the diagonal: Löb's theorem and the second incompleteness theorem

A **provability stage** has sentences, a provability predicate closed under
modus ponens, the Hilbert axioms K and S for implication, falsum, and an
internal provability operator `box` satisfying the Hilbert–Bernays–Löb
derivability conditions: necessitation, distribution over implication, and
`box a → box (box a)`.

A **code map** `run : Code → Code → Sentence` applies a code to (the name of) a
code.  The stage is **diagonalizable** along it when, for every sentence `c`,
the predicate `x ↦ box (run x x) → c` is represented by a code up to provable
equivalence.  This is the relative point-surjectivity hypothesis of
`Mettapedia.Logic.Diagonal.Lawvere`, restricted to the predicates the argument
uses, and its diagonal step produces a **Löb sentence** `L` with
`L ↔ (box L → c)` (`exists_diagonal`).  Codes need not be sentences: for
arithmetic they are formulas with one free variable.

**Theorems.**  Everything below uses only Löb sentences (`HasLoebSentences`),
however they are obtained: by the diagonal step from a code map, or literally,
as in a universe of circular sentences.
* `loeb`: if `box c → c` is provable then `c` is provable.
* `goedel_second`: a stage that proves its consistency statement `box ⊥ → ⊥`
  proves `⊥`.
* `not_proves_of_implies_consistency`: a consistent stage proves no sentence
  from which it proves its own consistency statement.
* `proves_beyond_of_proves_consistency`: **zoom-out is strict**.  A stage that
  proves the consistency statement of a consistent stage with Löb sentences
  proves something that stage does not.
* `curry`: **Curry's paradox is Löb's theorem for the identity operator.**  A
  stage built from a bare Hilbert system (`ofHilbert`, with `box` the identity)
  in which every sentence `c` has a Curry sentence `L ↔ (L → c)` proves every
  sentence.

**The stratified escape.**  `Model.consistent`: a model of a stage, given one
level up, proves that stage consistent.  The stage itself cannot prove it
when it has Löb sentences.

**Checking without detaching.**  The local reflection statement `box c → c`
detaches `c` from its provability; the consistency statement is its instance
at `⊥`.  A stage with Löb sentences proves a local reflection statement exactly
when it already proves its conclusion (`proves_localReflection_iff`), so
internal verification of provability never yields a new conclusion.  A
reflective model, one level up, reads `box` as provability and validates every
local reflection statement (`ReflectiveModel.holds_localReflection`).

**Controls.**
* `truthStage`: the Boolean stage whose `box` is truth itself.  It is
  consistent and proves its own consistency statement, so it has no Löb
  sentences: with no diagonal the conclusion fails.
* `saturatedStage`: the Boolean stage whose `box` holds of every sentence.  It
  is consistent, diagonalizable, and does not prove its consistency
  statement.
* `trivialStage`: the stage proving everything.  It is diagonalizable, proves
  its consistency statement, and proves `⊥`, as the theorem requires.
* `saturatedStage_model_refutes_reflection`: a model that reads `box` as truth
  of every sentence falsifies local reflection at `⊥`.
* `truthStage_reflectiveModel`, `truthStage_proves_localReflection`: without a
  diagonal, reflection is internal.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.Diagonal

universe u w

/-- A provability stage: Hilbert implication, falsum, and an internal
provability operator with the Hilbert–Bernays–Löb derivability conditions. -/
structure ProvabilityStage (Sentence : Type u) where
  Proves : Sentence → Prop
  imp : Sentence → Sentence → Sentence
  falsum : Sentence
  box : Sentence → Sentence
  modusPonens : ∀ {a b : Sentence}, Proves (imp a b) → Proves a → Proves b
  axiomK : ∀ a b : Sentence, Proves (imp a (imp b a))
  axiomS : ∀ a b c : Sentence,
    Proves (imp (imp a (imp b c)) (imp (imp a b) (imp a c)))
  necessitation : ∀ {a : Sentence}, Proves a → Proves (box a)
  boxDistribution : ∀ a b : Sentence, Proves (imp (box (imp a b)) (imp (box a) (box b)))
  boxBox : ∀ a : Sentence, Proves (imp (box a) (box (box a)))

namespace ProvabilityStage

variable {Sentence : Type u} (stage : ProvabilityStage Sentence)

/-- Provable equivalence. -/
def Equivalent (first second : Sentence) : Prop :=
  stage.Proves (stage.imp first second) ∧ stage.Proves (stage.imp second first)

/-- The consistency statement `box ⊥ → ⊥`. -/
def consistency : Sentence := stage.imp (stage.box stage.falsum) stage.falsum

/-- The stage does not prove `⊥`. -/
def Consistent : Prop := ¬ stage.Proves stage.falsum

/-- The codes of the stage represent its predicates `x ↦ box (run x x) → c`
up to provable equivalence. -/
def Diagonalizable {Code : Type w} (run : Code → Code → Sentence) : Prop :=
  ∀ c : Sentence,
    Representable run stage.Equivalent
      (diagonalComposite run fun value => stage.imp (stage.box value) c)

/-- **Löb sentences**: for every `c`, a sentence provably equivalent to
`box L → c`. -/
def HasLoebSentences : Prop :=
  ∀ c : Sentence, ∃ sentence, stage.Equivalent sentence (stage.imp (stage.box sentence) c)

variable {stage}

/-- Hypothetical syllogism from K and S. -/
theorem compose {a b c : Sentence} (first : stage.Proves (stage.imp a b))
    (second : stage.Proves (stage.imp b c)) : stage.Proves (stage.imp a c) :=
  stage.modusPonens
    (stage.modusPonens (stage.axiomS a b c)
      (stage.modusPonens (stage.axiomK (stage.imp b c) a) second))
    first

/-- Provable implication lifts through `box`. -/
theorem boxMonotone {a b : Sentence} (implication : stage.Proves (stage.imp a b)) :
    stage.Proves (stage.imp (stage.box a) (stage.box b)) :=
  stage.modusPonens (stage.boxDistribution a b) (stage.necessitation implication)

/-- **The diagonal sentence.**  A diagonalizable stage has, for every `c`, a
sentence provably equivalent to `box L → c`. -/
theorem exists_diagonal {Code : Type w} {run : Code → Code → Sentence}
    (diagonal : stage.Diagonalizable run) (c : Sentence) :
    ∃ sentence, stage.Equivalent sentence (stage.imp (stage.box sentence) c) :=
  exists_fixedPoint run stage.Equivalent _ (diagonal c)

/-- The diagonal step gives Löb sentences. -/
theorem Diagonalizable.hasLoebSentences {Code : Type w} {run : Code → Code → Sentence}
    (diagonal : stage.Diagonalizable run) : stage.HasLoebSentences :=
  exists_diagonal diagonal

/-- **Löb's theorem**, from Löb sentences. -/
theorem loeb_of_hasLoebSentences (sentences : stage.HasLoebSentences) {c : Sentence}
    (reflection : stage.Proves (stage.imp (stage.box c) c)) : stage.Proves c := by
  obtain ⟨sentence, forward, backward⟩ := sentences c
  have boxForward := boxMonotone forward
  have unfolded :
      stage.Proves (stage.imp (stage.box sentence)
        (stage.imp (stage.box (stage.box sentence)) (stage.box c))) :=
    compose boxForward (stage.boxDistribution (stage.box sentence) c)
  have toBoxC : stage.Proves (stage.imp (stage.box sentence) (stage.box c)) :=
    stage.modusPonens (stage.modusPonens (stage.axiomS _ _ _) unfolded) (stage.boxBox sentence)
  have toC : stage.Proves (stage.imp (stage.box sentence) c) := compose toBoxC reflection
  have proved : stage.Proves sentence := stage.modusPonens backward toC
  exact stage.modusPonens toC (stage.necessitation proved)

/-- **Löb's theorem.** -/
theorem loeb {Code : Type w} {run : Code → Code → Sentence}
    (diagonal : stage.Diagonalizable run) {c : Sentence}
    (reflection : stage.Proves (stage.imp (stage.box c) c)) : stage.Proves c :=
  loeb_of_hasLoebSentences diagonal.hasLoebSentences reflection

/-- **The second incompleteness theorem**, from Löb sentences. -/
theorem goedel_second_of_hasLoebSentences (sentences : stage.HasLoebSentences)
    (provesConsistency : stage.Proves stage.consistency) : stage.Proves stage.falsum :=
  loeb_of_hasLoebSentences sentences provesConsistency

/-- **The second incompleteness theorem.**  A diagonalizable stage that
proves its consistency statement proves `⊥`. -/
theorem goedel_second {Code : Type w} {run : Code → Code → Sentence}
    (diagonal : stage.Diagonalizable run)
    (provesConsistency : stage.Proves stage.consistency) : stage.Proves stage.falsum :=
  loeb diagonal provesConsistency

/-- A consistent stage with Löb sentences does not prove its consistency
statement. -/
theorem not_proves_consistency_of_hasLoebSentences (sentences : stage.HasLoebSentences)
    (consistent : stage.Consistent) : ¬ stage.Proves stage.consistency :=
  fun provesConsistency => consistent (goedel_second_of_hasLoebSentences sentences provesConsistency)

/-- A consistent diagonalizable stage does not prove its consistency
statement. -/
theorem not_proves_consistency {Code : Type w} {run : Code → Code → Sentence}
    (diagonal : stage.Diagonalizable run) (consistent : stage.Consistent) :
    ¬ stage.Proves stage.consistency :=
  not_proves_consistency_of_hasLoebSentences diagonal.hasLoebSentences consistent

/-- **The relative form.**  A consistent diagonalizable stage proves no
sentence from which it proves its own consistency statement: for instance
the consistency statement of any theory that the stage shows would
certify its own consistency. -/
theorem not_proves_of_implies_consistency {Code : Type w} {run : Code → Code → Sentence}
    (diagonal : stage.Diagonalizable run) (consistent : stage.Consistent)
    {statement : Sentence} (implies : stage.Proves (stage.imp statement stage.consistency)) :
    ¬ stage.Proves statement :=
  fun proved => not_proves_consistency diagonal consistent (stage.modusPonens implies proved)

/-- **Zoom-out is strict.**  A stage `next` that proves the consistency
statement of a consistent stage with Löb sentences proves a sentence that the
stage does not prove: no stage contains the stage that certifies it. -/
theorem proves_beyond_of_proves_consistency (sentences : stage.HasLoebSentences)
    (consistent : stage.Consistent) {next : ProvabilityStage Sentence}
    (certifies : next.Proves stage.consistency) :
    ∃ sentence, next.Proves sentence ∧ ¬ stage.Proves sentence :=
  ⟨stage.consistency, certifies, not_proves_consistency_of_hasLoebSentences sentences consistent⟩

/-! ## The stratified escape -/

/-- A model of a stage, given one level up: an interpretation in which every
provable sentence holds and `⊥` fails. -/
structure Model (stage : ProvabilityStage Sentence) where
  Holds : Sentence → Prop
  sound : ∀ {sentence : Sentence}, stage.Proves sentence → Holds sentence
  falsum_fails : ¬ Holds stage.falsum

/-- A model one level up proves the stage consistent. -/
theorem Model.consistent (model : Model stage) : stage.Consistent :=
  fun proved => model.falsum_fails (model.sound proved)

/-- **Stratification.**  A diagonalizable stage with a model is consistent,
and its consistency statement is not provable inside it: the consistency
lives one level up. -/
theorem stratified {Code : Type w} {run : Code → Code → Sentence}
    (diagonal : stage.Diagonalizable run) (model : Model stage) :
    stage.Consistent ∧ ¬ stage.Proves stage.consistency :=
  ⟨model.consistent, not_proves_consistency diagonal model.consistent⟩

/-! ## Local reflection: checking without detaching -/

variable (stage) in
/-- Local reflection at `c`: from the provability of `c`, conclude `c`. -/
def localReflection (c : Sentence) : Sentence := stage.imp (stage.box c) c

/-- **Löb's theorem as a reflection statement.**  A stage with Löb sentences
proves local reflection at `c` exactly when it proves `c`. -/
theorem proves_localReflection_iff (sentences : stage.HasLoebSentences) (c : Sentence) :
    stage.Proves (stage.localReflection c) ↔ stage.Proves c :=
  ⟨loeb_of_hasLoebSentences sentences,
    fun proved => stage.modusPonens (stage.axiomK c (stage.box c)) proved⟩

/-- A model one level up that reads implication as implication and the
internal operator as provability. -/
structure ReflectiveModel (stage : ProvabilityStage Sentence) extends Model stage where
  holds_imp : ∀ a b : Sentence, Holds (stage.imp a b) ↔ (Holds a → Holds b)
  holds_box : ∀ c : Sentence, Holds (stage.box c) → stage.Proves c

/-- A reflective model validates every local reflection statement. -/
theorem ReflectiveModel.holds_localReflection (model : ReflectiveModel stage) (c : Sentence) :
    model.Holds (stage.localReflection c) :=
  (model.holds_imp _ _).mpr fun boxed => model.sound (model.holds_box c boxed)

/-! ## Curry's paradox: Löb's theorem for the identity operator -/

section Hilbert

variable {Proves : Sentence → Prop} {imp : Sentence → Sentence → Sentence}

/-- The identity `a → a`, from K and S. -/
theorem hilbert_identity
    (modusPonens : ∀ {a b : Sentence}, Proves (imp a b) → Proves a → Proves b)
    (axiomK : ∀ a b : Sentence, Proves (imp a (imp b a)))
    (axiomS : ∀ a b c : Sentence, Proves (imp (imp a (imp b c)) (imp (imp a b) (imp a c))))
    (a : Sentence) : Proves (imp a a) :=
  modusPonens (modusPonens (axiomS a (imp a a) a) (axiomK a (imp a a))) (axiomK a a)

/-- The provability stage of a bare Hilbert system: its operator is the
identity, so necessitation and the derivability conditions are instances of
`a → a`. -/
def ofHilbert (Proves : Sentence → Prop) (imp : Sentence → Sentence → Sentence)
    (falsum : Sentence)
    (modusPonens : ∀ {a b : Sentence}, Proves (imp a b) → Proves a → Proves b)
    (axiomK : ∀ a b : Sentence, Proves (imp a (imp b a)))
    (axiomS : ∀ a b c : Sentence, Proves (imp (imp a (imp b c)) (imp (imp a b) (imp a c)))) :
    ProvabilityStage Sentence where
  Proves := Proves
  imp := imp
  falsum := falsum
  box := id
  modusPonens := modusPonens
  axiomK := axiomK
  axiomS := axiomS
  necessitation := id
  boxDistribution a b := hilbert_identity modusPonens axiomK axiomS (imp a b)
  boxBox a := hilbert_identity modusPonens axiomK axiomS a

end Hilbert

/-- **Curry's paradox.**  In a stage whose operator is the identity, if every
sentence `c` has a Curry sentence `L`, provably equivalent to `L → c`, then
every sentence is provable: Löb's theorem with `box = id`, whose reflection
premise `c → c` is the identity. -/
theorem curry (identityBox : ∀ a, stage.box a = a)
    (currySentences : ∀ c : Sentence, ∃ sentence, stage.Equivalent sentence (stage.imp sentence c))
    (c : Sentence) : stage.Proves c := by
  have sentences : stage.HasLoebSentences := by
    intro c
    obtain ⟨sentence, equivalent⟩ := currySentences c
    exact ⟨sentence, by rw [identityBox]; exact equivalent⟩
  refine loeb_of_hasLoebSentences sentences ?_
  rw [identityBox]
  exact hilbert_identity stage.modusPonens stage.axiomK stage.axiomS c

end ProvabilityStage

/-! ## Controls -/

namespace ProvabilityStage

/-- Boolean implication. -/
def boolImp (a b : Bool) : Bool := !a || b

/-- A Boolean stage with a chosen provability operator: a sentence is provable
when it is `true`. -/
def booleanStage (box : Bool → Bool) (necessitation : ∀ {a : Bool}, a = true → box a = true)
    (distribution : ∀ a b : Bool, boolImp (box (boolImp a b)) (boolImp (box a) (box b)) = true)
    (boxBox : ∀ a : Bool, boolImp (box a) (box (box a)) = true) :
    ProvabilityStage Bool where
  Proves := fun sentence => sentence = true
  imp := boolImp
  falsum := false
  box := box
  modusPonens := by
    intro a b implication proved
    subst proved
    simpa [boolImp] using implication
  axiomK := by intro a b; cases a <;> cases b <;> rfl
  axiomS := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  necessitation := necessitation
  boxDistribution := distribution
  boxBox := boxBox

/-- `box` is truth itself. -/
def truthStage : ProvabilityStage Bool :=
  booleanStage id (fun proved => proved) (by intro a b; cases a <;> cases b <;> rfl)
    (by intro a; cases a <;> rfl)

/-- The truth stage is consistent. -/
theorem truthStage_consistent : truthStage.Consistent := Bool.false_ne_true

/-- The truth stage proves its own consistency statement. -/
theorem truthStage_proves_consistency : truthStage.Proves truthStage.consistency := rfl

/-- **Control.**  Without the diagonal the conclusion fails: the truth stage
is consistent and proves its consistency, and it is diagonalizable for no
code map, because Boolean negation has no fixed point. -/
theorem truthStage_not_diagonalizable (run : Bool → Bool → Bool) :
    ¬ truthStage.Diagonalizable run := by
  intro diagonal
  obtain ⟨sentence, forward, backward⟩ := exists_diagonal diagonal false
  cases sentence
  · exact Bool.false_ne_true backward
  · exact Bool.false_ne_true forward

/-- `box` holds of every sentence. -/
def saturatedStage : ProvabilityStage Bool :=
  booleanStage (fun _ => true) (fun _ => rfl) (by intro a b; rfl) (by intro a; rfl)

/-- The saturated stage is consistent. -/
theorem saturatedStage_consistent : saturatedStage.Consistent := Bool.false_ne_true

/-- The saturated stage is diagonalizable: codes run as constants, and every
predicate `x ↦ box x → c` is the constant `c`. -/
theorem saturatedStage_diagonalizable :
    saturatedStage.Diagonalizable (fun code _ => code) := by
  intro c
  refine ⟨c, fun _ => ?_⟩
  cases c <;> exact ⟨rfl, rfl⟩

/-- **Positive control.**  A consistent diagonalizable stage exists, and it
does not prove its consistency statement. -/
theorem saturatedStage_not_proves_consistency :
    ¬ saturatedStage.Proves saturatedStage.consistency :=
  not_proves_consistency saturatedStage_diagonalizable saturatedStage_consistent

/-- Its consistency is proved one level up, from a model. -/
def saturatedStage_model : Model saturatedStage where
  Holds := fun sentence => sentence = true
  sound := fun proved => proved
  falsum_fails := Bool.false_ne_true

/-- **Control.**  The saturated model is a model, but it reads `box` as truth
of every sentence rather than as provability, and it falsifies local
reflection at `⊥`. -/
theorem saturatedStage_model_refutes_reflection :
    ¬ saturatedStage_model.Holds (saturatedStage.localReflection saturatedStage.falsum) :=
  Bool.false_ne_true

/-- **Positive control.**  Without a diagonal, reflection can be internal: the
truth stage has a reflective model and proves every local reflection statement. -/
def truthStage_reflectiveModel : ReflectiveModel truthStage where
  Holds := fun sentence => sentence = true
  sound := fun proved => proved
  falsum_fails := Bool.false_ne_true
  holds_imp := by intro a b; cases a <;> cases b <;> decide
  holds_box := fun _ holds => holds

theorem truthStage_proves_localReflection (c : Bool) :
    truthStage.Proves (truthStage.localReflection c) := by
  cases c <;> rfl

/-- The stage that proves everything. -/
def trivialStage : ProvabilityStage Bool where
  Proves := fun _ => True
  imp := boolImp
  falsum := false
  box := id
  modusPonens := fun _ _ => trivial
  axiomK := fun _ _ => trivial
  axiomS := fun _ _ _ => trivial
  necessitation := fun _ => trivial
  boxDistribution := fun _ _ => trivial
  boxBox := fun _ => trivial

theorem trivialStage_diagonalizable (run : Bool → Bool → Bool) :
    trivialStage.Diagonalizable run :=
  fun _ => ⟨false, fun _ => ⟨trivial, trivial⟩⟩

/-- **Positive control.**  The trivial stage proves its consistency statement
and, as the theorem requires, proves `⊥`. -/
theorem trivialStage_proves_falsum : trivialStage.Proves trivialStage.falsum :=
  goedel_second (trivialStage_diagonalizable fun code _ => code) trivial

/-- **Control for Curry.**  The truth stage has the identity as its operator and
is consistent, so some sentence has no Curry sentence: `L ↔ (L → ⊥)` asks for a
fixed point of Boolean negation. -/
theorem truthStage_no_curry :
    ¬ ∀ c : Bool, ∃ sentence, truthStage.Equivalent sentence (truthStage.imp sentence c) :=
  fun currySentences => truthStage_consistent (curry (fun _ => rfl) currySentences false)

/-- **Positive control for Curry.**  The trivial stage has the identity as its
operator and Curry sentences, and proves everything. -/
theorem trivialStage_curry (c : Bool) : trivialStage.Proves c :=
  curry (fun _ => rfl) (fun _ => ⟨false, trivial, trivial⟩) c

end ProvabilityStage

#print axioms ProvabilityStage.loeb_of_hasLoebSentences
#print axioms ProvabilityStage.loeb
#print axioms ProvabilityStage.goedel_second
#print axioms ProvabilityStage.proves_beyond_of_proves_consistency
#print axioms ProvabilityStage.curry
#print axioms ProvabilityStage.stratified
#print axioms ProvabilityStage.truthStage_no_curry
#print axioms ProvabilityStage.proves_localReflection_iff
#print axioms ProvabilityStage.ReflectiveModel.holds_localReflection

end Mettapedia.Logic.Diagonal
