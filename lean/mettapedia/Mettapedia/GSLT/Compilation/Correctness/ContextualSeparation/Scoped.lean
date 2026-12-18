module

public import Mettapedia.GSLT.Compilation.Correctness.ContextualSeparation.Transport
public import Mettapedia.GSLT.Compilation.Correctness.ContextualSeparation.Typed
public import Mettapedia.GSLT.Compilation.Correctness.ScopedHistories
public import Mettapedia.OSLF.MeTTaIL.PatternEnumeration

/-!
# Experiments on the compiled scoped machine

The scoped compiler's committed relation is one contraction with conversions at both ends. Its
equations are the finite layers of the compiled conditional equations (`ScopedObservations`).

* **Typed experiments** (`typedContexts`). An interface is a sort of the presentation and admits
  exactly the programs of that sort (`Typed.Program`). A context is checked by `Typed.checkContext`:
  every frame on the path to the hole is a constructor slot, a simple argument, a binder body or
  a collection element, and every other argument is an object pattern typed at its slot under the
  binders above it. Plugging respects the compiled conversion at every position
  (`ScopedObservations.context`).
* **Evidence with rule occurrences** (`fired`). An edge of a compiled certificate is a site and a
  fired instance: redex, contractum, initial bindings and the ordered premise witnesses
  (`ScopedHistories.Fired`). The source supplies every actual step (`fired_supplied`).
* **Soundness against the compiled transition structure**: a certificate whose edges are fired
  instances separates the plugged programs in the source semantics of the language
  (`compiled_sound`). A certificate whose edges are bare steps is replayed into fired instances,
  so it separates as well (`bare_compiled_sound`).
* **Effective enumeration with coverage**: a number names a structural context, a result sort and
  a finite question, and it lists an experiment when the context checks (`typedListing`). Every
  typed experiment is listed (`typedListing_covers`), so fair search finds every finitely
  certified typed separator (`typed_eventually_found`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ContextualSeparation.Scoped

open HennessyMilner (Formula)
open IndexedOperational (logic)
open IndexedOperational
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.OSLF.MeTTaIL.DerivedContexts (OneHoleContext)
open ModalReceipts (Question Readings Receipt Supplied)
open IndExecution (Language)

variable (A : Language)

/-! ## Typed experiments on the compiled machine -/

/-- **Typed experiments of the presentation**: sorts as interfaces, programs of the sort as
admitted programs, checked contexts. -/
def typedContexts : ContextAction (ScopedObservations.steps A) where
  Interface := String
  Context i o := {c : OneHoleContext // Typed.checkContext A.stage.language [] i (.base o) c = true}
  admits i x := Typed.Program A.stage.language i x
  plug c x := c.1.fill x
  hole i := ⟨.hole, by simp [Typed.checkContext]⟩
  comp c d := ⟨c.1.comp d.1, Typed.checkContext_comp d.2 c.1 c.2⟩
  plug_hole _ := rfl
  plug_comp c d x := OneHoleContext.fill_comp c.1 d.1 x
  plug_admits c _ program := Typed.checkContext_program c.2 program
  plug_equiv c _ _ same := (ScopedObservations.context A c.1).map_equiv same

/-! ## Evidence with rule occurrences -/

/-- **Compiled evidence with its rule occurrence.** An edge names its target, a site and a fired
instance of the compiled machine. -/
def fired : Readings.{0,0} (ScopedObservations.steps A) PEmpty where
  valuation a := a.elim
  Literal a _ _ := a.elim
  valid {a} := a.elim
  Edge x := Σ y, Σ site : Nat, {e : ScopedHistories.Instance // ScopedHistories.Fired A site x y e}
  target e := e.1
  checked e := ScopedHistories.fired_step A e.2.2.2

/-- Every actual compiled step has a fired instance. -/
theorem fired_supplied : Supplied (fired A) where
  literal a := a.elim
  step _ y step := by
    obtain ⟨⟨site, e⟩⟩ := ScopedHistories.complete_execution A step
    exact ⟨⟨y, site, e⟩, rfl⟩

/-- The source semantics of the language, with no atoms. -/
abbrev sourceLogic := logic (fun a : PEmpty => (a.elim : EquationPredicate A.stage.source))

/-- **A certificate of fired instances separates in the source semantics.** -/
theorem compiled_sound {i : String} {x y : Pattern}
    (c : Certificate (typedContexts A) (fired A) i x y) :
    (sourceLogic A).sat c.experiment.test (c.experiment.context.1.fill x) ∧
      ¬ (sourceLogic A).sat c.experiment.test (c.experiment.context.1.fill y) := by
  have valuation : (fired A).valuation =
      fun a => ScopedObservations.pull A ((fun a : PEmpty =>
        (a.elim : EquationPredicate A.stage.source)) a) := funext fun a => a.elim
  have separated := c.sound
  rw [valuation] at separated
  exact ⟨(ScopedObservations.formula_iff A _ _ _).mpr separated.1,
    fun yes => separated.2 ((ScopedObservations.formula_iff A _ _ _).mp yes)⟩

/-- A certificate of bare steps is replayed into fired instances, with the same experiment. -/
noncomputable def recordFired {i : String} {x y : Pattern}
    (c : Certificate (typedContexts A) (bare (ScopedObservations.steps A)) i x y) :
    Certificate (typedContexts A) (fired A) i x y :=
  c.replay (fired_supplied A) (fun a => a.elim)
    ((ScopedObservations.steps A).equations.iseqv.refl x)
    ((ScopedObservations.steps A).equations.iseqv.refl y) c.admittedLeft c.admittedRight

/-- **A certificate of bare steps separates in the source semantics**, through its replay into
fired instances. -/
theorem bare_compiled_sound {i : String} {x y : Pattern}
    (c : Certificate (typedContexts A) (bare (ScopedObservations.steps A)) i x y) :
    (sourceLogic A).sat c.experiment.test (c.experiment.context.1.fill x) ∧
      ¬ (sourceLogic A).sat c.experiment.test (c.experiment.context.1.fill y) :=
  compiled_sound A (recordFired A c)

/-! ## Effective enumeration with coverage -/

open Mettapedia.OSLF.MeTTaIL.PatternEnumeration

/-- One frame of a structural derivative. -/
inductive Frame where
  | apply (constructor : String) (before after : List Pattern)
  | lambda (binderName : Option String)
  | multiLambda (arity : Nat) (binderNames : List String)
  | substBody (replacement : Pattern)
  | substReplacement (body : Pattern)
  | collection (collectionType : CollType) (before after : List Pattern) (rest : Option String)

abbrev FrameCode :=
  (String × List Pattern × List Pattern) ⊕ Option String ⊕ (Nat × List String) ⊕ Pattern ⊕
    Pattern ⊕ (CollType × List Pattern × List Pattern × Option String)

def Frame.code : Frame → FrameCode
  | .apply c b a => .inl (c, b, a)
  | .lambda n => .inr (.inl n)
  | .multiLambda k ns => .inr (.inr (.inl (k, ns)))
  | .substBody r => .inr (.inr (.inr (.inl r)))
  | .substReplacement b => .inr (.inr (.inr (.inr (.inl b))))
  | .collection t b a r => .inr (.inr (.inr (.inr (.inr (t, b, a, r)))))

def Frame.ofCode : FrameCode → Frame
  | .inl (c, b, a) => .apply c b a
  | .inr (.inl n) => .lambda n
  | .inr (.inr (.inl (k, ns))) => .multiLambda k ns
  | .inr (.inr (.inr (.inl r))) => .substBody r
  | .inr (.inr (.inr (.inr (.inl b)))) => .substReplacement b
  | .inr (.inr (.inr (.inr (.inr (t, b, a, r))))) => .collection t b a r

instance : Encodable Frame :=
  Encodable.ofLeftInverse Frame.code Frame.ofCode (by intro f; cases f <;> rfl)

def frames : OneHoleContext → List Frame
  | .hole => []
  | .apply c b inner a => .apply c b a :: frames inner
  | .lambda n inner => .lambda n :: frames inner
  | .multiLambda k ns inner => .multiLambda k ns :: frames inner
  | .substBody inner r => .substBody r :: frames inner
  | .substReplacement b inner => .substReplacement b :: frames inner
  | .collection t b inner a r => .collection t b a r :: frames inner

def ofFrames : List Frame → OneHoleContext
  | [] => .hole
  | .apply c b a :: rest => .apply c b (ofFrames rest) a
  | .lambda n :: rest => .lambda n (ofFrames rest)
  | .multiLambda k ns :: rest => .multiLambda k ns (ofFrames rest)
  | .substBody r :: rest => .substBody (ofFrames rest) r
  | .substReplacement b :: rest => .substReplacement b (ofFrames rest)
  | .collection t b a r :: rest => .collection t b (ofFrames rest) a r

theorem ofFrames_frames (c : OneHoleContext) : ofFrames (frames c) = c := by
  induction c with
  | hole => rfl
  | apply _ _ _ _ ih => simp only [frames, ofFrames, ih]
  | lambda _ _ ih => simp only [frames, ofFrames, ih]
  | multiLambda _ _ _ ih => simp only [frames, ofFrames, ih]
  | substBody _ _ ih => simp only [frames, ofFrames, ih]
  | substReplacement _ _ ih => simp only [frames, ofFrames, ih]
  | collection _ _ _ _ _ ih => simp only [frames, ofFrames, ih]

/-- **Every structural context has a code.** -/
instance contextCode : Encodable OneHoleContext :=
  Encodable.ofLeftInverse frames ofFrames ofFrames_frames

/-- A finite question without atoms, written as a pattern. -/
def questionPattern : Question PEmpty.{1} → Pattern
  | .top => .apply "top" []
  | .atom a => a.elim
  | .conj p q => .apply "conj" [questionPattern p, questionPattern q]
  | .neg p => .apply "neg" [questionPattern p]
  | .dia () p => .apply "dia" [questionPattern p]

def readQuestion : Pattern → Option (Question PEmpty.{1})
  | .apply "top" [] => some .top
  | .apply "conj" [p, q] => (readQuestion p).bind fun a => (readQuestion q).map (.conj a)
  | .apply "neg" [p] => (readQuestion p).map .neg
  | .apply "dia" [p] => (readQuestion p).map (.dia ())
  | _ => none

theorem readQuestion_pattern :
    ∀ p : Question PEmpty.{1}, readQuestion (questionPattern p) = some p
  | .top => rfl
  | .atom a => a.elim
  | .conj p q => by
      simp only [questionPattern, readQuestion, readQuestion_pattern p, readQuestion_pattern q,
        Option.bind_some, Option.map_some]
  | .neg p => by simp only [questionPattern, readQuestion, readQuestion_pattern p, Option.map_some]
  | .dia () p => by simp only [questionPattern, readQuestion, readQuestion_pattern p, Option.map_some]

/-- **Every finite question has a code.** -/
instance questionCode : Encodable (Question PEmpty.{1}) :=
  Encodable.ofLeftInjection questionPattern readQuestion readQuestion_pattern

/-- **The typed experiments, listed.** A number names a structural context, a result sort and a
question; it lists an experiment when the context checks. -/
def typedListing {i : String} (n : ℕ) : Option (Experiment (typedContexts A) PEmpty.{1} i) :=
  (Encodable.decode (Nat.unpair n).1 : Option OneHoleContext).bind fun c =>
    (Encodable.decode (Nat.unpair (Nat.unpair n).2).1 : Option String).bind fun o =>
      (Encodable.decode (Nat.unpair (Nat.unpair n).2).2 : Option (Question PEmpty.{1})).bind fun q =>
        if h : Typed.checkContext A.stage.language [] i (.base o) c = true then
          some ⟨o, ⟨c, h⟩, q⟩
        else none

/-- **Coverage**: every typed experiment is listed. -/
theorem typedListing_covers {i : String} (e : Experiment (typedContexts A) PEmpty.{1} i) :
    ∃ n, typedListing A n = some e := by
  obtain ⟨o, ⟨c, h⟩, q⟩ := e
  refine ⟨Nat.pair (@Encodable.encode OneHoleContext contextCode c)
    (Nat.pair (Encodable.encode (α := String) o) (Encodable.encode q)), ?_⟩
  simp only [typedListing, Nat.unpair_pair]
  rw [@Encodable.encodek OneHoleContext contextCode c, Encodable.encodek (α := String) o,
    Encodable.encodek q]
  change (if h' : Typed.checkContext A.stage.language [] i (.base o) c = true then
    some (⟨o, ⟨c, h'⟩, q⟩ : Experiment (typedContexts A) PEmpty.{1} i) else none) =
      some (⟨o, ⟨c, h⟩, q⟩ : Experiment (typedContexts A) PEmpty.{1} i)
  rw [dite_eq_left_of_eq_true (eq_true h)]

/-- **Fair search finds a finitely certified typed separator** under the explicit hypotheses on
the local observations. -/
theorem typed_eventually_found {i : String} {x y : Pattern}
    {R : Readings.{0,0} (ScopedObservations.steps A) PEmpty} (O : LocalObservation R)
    {admitted : Pattern → Prop} (eventually : O.Eventually admitted)
    (e : Experiment (typedContexts A) PEmpty.{1} i)
    (admittedX : admitted (e.context.1.fill x)) (admittedY : admitted (e.context.1.fill y))
    (separated :
      (Nonempty (Receipt R e.test (e.context.1.fill x) true) ∧
          Nonempty (Receipt R e.test (e.context.1.fill y) false)) ∨
        (Nonempty (Receipt R e.test (e.context.1.fill x) false) ∧
          Nonempty (Receipt R e.test (e.context.1.fill y) true))) :
    ∃ N, (attempt (typedContexts A) (typedListing A (i := i)) O x y N).isSome := by
  obtain ⟨n, listed⟩ := typedListing_covers A e
  exact eventually_found eventually listed admittedX admittedY separated

#print axioms compiled_sound
#print axioms bare_compiled_sound
#print axioms typedListing_covers
#print axioms typed_eventually_found

end Mettapedia.GSLT.Compilation.Correctness.ContextualSeparation.Scoped
