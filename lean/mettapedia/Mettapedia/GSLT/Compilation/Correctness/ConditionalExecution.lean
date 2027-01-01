module

public import Mettapedia.GSLT.Compilation.Correctness.ConditionalClosure

/-!
# The compiled reading of recursive conditional equations

The compiler emits one pair of oriented matchers per declaration.
A matcher calls the same Transform program as a rewrite. A successful
condition can return assignments which the right side needs. The
evaluation of a converted child uses a smaller, already established
conversion. A finite chain of such choices supplies the whole instance.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ConditionalExecution

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open DerivedContexts (OneHoleContext)
open ScopedEquationExecution (Orientation orientedRule)
open Mettapedia.GSLT.LanguageDef.EquationSemantics (closedRoot)
open Hosting.Premises.CallReturn
open ScopedPremiseCorrespondence
open ScopedPremiseCorrespondence.ToTransform
open ScopedPatterns (build useBindings)
open EquationFirings (Reading testsAt orient)
open EquationClosure (Theory Instance)
open PathsModulo (Library)

variable {size : Nat}
variable (T : Theory) (image : Image size) (env : Engine.RelationEnv) (lang : LanguageDef.Source)

def finish (tests : List Test) (initial final : Bindings) : Prop :=
  CallConversion.Executes (CallFirings.Returns (CallConversion.compile T image))
    (CallFirings.visit perform tests initial fun _ result => .yield (.inr result)) (.inr final)

theorem finish_iff_at (mode : Inputs) (sites : Frame) (ps : List Premise) (initial final : Bindings) :
    finish T (RequestInputs.translate mode env lang) (RequestInputs.tests mode sites ps) initial final ↔
      ∃ ws, Inputs.PremisesValid mode env lang sites initial ps ws final (.equational T) := by
  have semantics : CallFirings.Returns (CallConversion.compile T (RequestInputs.translate mode env lang)) =
      CallConversion.Model T env lang mode := by
    funext q v
    exact propext (by
      rw [CallConversion.compile, CallFirings.Entry.returns_iff, ← Program.leastModel_iff_derivable]
      rfl)
  rw [finish, semantics, RequestInputs.perform_ports]
  constructor
  · intro h
    obtain ⟨ws, result, valid, done⟩ := CallConversion.premises_sound sites initial ps
      (fun _ bs => .yield (.inr bs)) (v := .inr final) (T := T) (env := env) (lang := lang)
      (Body.holdsIn_mono (CallConversion.sound T env lang mode) _ _ h)
    change Sum.inr result = (Sum.inr final : ScopedPremiseCorrespondence.Response) at done
    cases done
    exact ⟨ws, valid⟩
  · rintro ⟨ws, valid⟩
    exact CallConversion.complete_ports ws valid (fun _ bs => .yield (.inr bs)) rfl

theorem finish_iff (sites : Pattern) (ps : List Premise) (initial final : Bindings) :
    finish T (translate env lang) (testsAt sites ps) initial final ↔
      ∃ ws, Fixed.PremisesValid env lang sites initial ps ws final (.equational T) := by
  simpa only [RequestInputs.fixed, RequestInputs.fixed_tests, testsAt] using
    finish_iff_at T env lang .literal ⟨sites,none,0⟩ ps initial final

/-- Only the interpreter of the tests has changed. The templates and
their shared assignments come from the original compiler. -/
def fires (depth : Nat) (s t : Pattern) : Reading → Prop
  | .disabled => False
  | .rule domain code =>
      domain.accepts depth s = true ∧ domain.accepts depth t = true ∧
        ∃ initial ∈ ScopedPatterns.run code.left s, ∃ final,
          finish T image code.tests initial final ∧ ScopedPatterns.emit code.right final = some t
  | .scoped mode spec left tests right =>
      s.isWellScopedAt depth = true ∧ t.isWellScopedAt depth = true ∧
      ∃ captured ∈ EquationPatterns.collect mode depth [] left s, ∃ actual,
        (if tests.isEmpty then actual = captured else
          ∃ final, finish T image tests (EquationClosure.arguments mode captured) final ∧
            EquationClosure.reconcile mode spec depth captured final = some actual) ∧
        EquationPatterns.instantiate right depth actual = some t

variable (input : Inputs)

theorem build_result (sites : Pattern) (bs : Bindings) (p : Pattern) :
    build (useBindings bs) (ScopedPatterns.lowerAt (match input with
      | .literal => EquationPatterns.shift sites
      | .schematic => ScopedPatterns.moved sites) [] 0 p) =
      EquationClosure.instantiate input sites bs p := by
  cases input with
  | literal => exact EquationPatterns.build_shift _ _ _ _ _
  | schematic => exact ScopedPatterns.build_moved _ _ _ _ _

theorem fires_iff (e : Equation) (dir : Orientation) (depth : Nat) (s t : Pattern) :
    fires T (ScopedPremiseCorrespondence.RequestInputs.translate input env lang) depth s t (orient e dir input) ↔
      Instance input env lang T e dir depth s t := by
  unfold orient Instance
  dsimp only
  split
  next raw =>
    split
    next readable =>
      simp only [EquationFirings.ordinary, fires, EquationFirings.Domain.accepts, true_and,
        ScopedPatterns.emit, EquationFirings.ordinary_match, finish_iff_at]
      constructor
      · rintro ⟨ini,m,f,⟨ws,v⟩,eq⟩
        refine ⟨readable, ini,m,ws,f,v,?_⟩
        rw [← build_result]
        cases input <;> exact eq
      · rintro ⟨_,ini,m,ws,f,v,eq⟩
        rw [← build_result] at eq
        refine ⟨ini,m,f,⟨ws,v⟩,?_⟩
        cases input <;> exact eq
    next bad => simp [bad,fires]
  next nonraw =>
    split
    · simp only [RequestInputs.encode, fires, EquationFirings.Domain.accepts,
        ScopedPatterns.entry_exact, finish_iff_at, RequestInputs.emit_result]
      refine and_congr_right fun _ => and_congr_right fun _ =>
        exists_congr fun _ => and_congr_right fun _ => ?_
      constructor
      · rintro ⟨f,⟨ws,h⟩,out⟩
        exact ⟨ws,f,h,out⟩
      · rintro ⟨ws,f,h,out⟩
        exact ⟨f,⟨ws,h⟩,out⟩
    cases spec : (orientedRule e dir).bindings with
    | none => simp [fires]
    | some decl =>
      by_cases admitted : RuleBinding.admittedFor (orientedRule e dir) decl = true
      · have member (p : RuleBindingSpec → Prop) : (∃ x, decl = x ∧ p x) ↔ p decl := by simp
        simp only [admitted, ite_true, EquationFirings.declared, fires,
          EquationPatterns.captures_exact, EquationPatterns.instantiate_exact, finish_iff_at,
          Option.some.injEq, member, true_and]
        have empty (f : Frame) (xs : List Premise) :
            (RequestInputs.tests input f xs).isEmpty = xs.isEmpty := by cases xs <;> rfl
        rw [empty]
        apply and_congr_right
        intro _
        apply and_congr_right
        intro _
        apply exists_congr
        intro _
        apply and_congr_right
        intro _
        apply exists_congr
        intro _
        apply and_congr_left
        intro _
        split
        · rfl
        · constructor
          · rintro ⟨f,⟨ws,h⟩,e⟩
            exact ⟨ws,f,h,e⟩
          · rintro ⟨ws,f,h,e⟩
            exact ⟨f,⟨ws,h⟩,e⟩
      · simp [admitted,fires]

#print axioms finish_iff
#print axioms fires_iff

open EquationClosure (Below close)
open ScopedContexts (Focused converted modulo)

/-- Select one of the emitted law occurrences and a side, or a structural
law of the carrier. Templates still run at a place under a binder. -/
def root (lib : Library size) (s t : Pattern) : Prop :=
  lib.structural s t ∨
    ∃ law ∈ lib.laws, ∃ dir d, fires T lib.image d s t (law.atSide dir)

def edge (lib : Library size) (s t : Pattern) : Prop :=
  ∃ c : OneHoleContext, ∃ a b, c.fill a = s ∧ c.fill b = t ∧ root T lib a b

theorem edge_iff (s t : Pattern) :
    edge T (ConditionalClosure.compile input env lang) s t ↔ EquationClosure.Edge input env lang T s t := by
  constructor
  · rintro ⟨c,a,b,rfl,rfl,declared | ⟨law,found,dir,d,applied⟩⟩
    · exact .apply c (.inl declared)
    · obtain ⟨e,inside,rfl⟩ := List.mem_map.mp found
      rw [EquationFirings.atSide_declareWith] at applied
      exact .apply c (.inr ⟨e,inside,dir,d,(fires_iff T env lang input e dir d a b).mp applied⟩)
  · intro step
    cases step with
    | apply c arg =>
      refine ⟨c,_,_,rfl,rfl,?_⟩
      rcases arg with h | ⟨e,m,dir,d,proof⟩
      · exact .inl h
      · refine .inr ⟨_,List.mem_map.mpr ⟨e,m,rfl⟩,dir,d,?_⟩
        rw [EquationFirings.atSide_declareWith]
        exact (fires_iff T env lang input e dir d _ _).mpr proof

/-- Iterate just the compiled instructions. Every use of conversion in
a guard can refer to an earlier level. -/
@[instance_reducible] def layer (lib : Library size) : Nat → Theory
  | 0 => ⟨Eq, ⟨fun _ => rfl, Eq.symm, Eq.trans⟩⟩
  | n+1 => close (edge (layer lib n) lib)

theorem layer_eq (n : Nat) :
    layer (ConditionalClosure.compile input env lang) n = EquationClosure.level input env lang n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [layer, ih, EquationClosure.level]
    exact congrArg close (funext fun a => funext fun b => propext (edge_iff _ env lang input a b))

/-- The target can choose the number of levels separately at every use. -/
def conversion (lib : Library size) (a b : Pattern) : Prop :=
  ∃ n, (layer lib n).r a b

theorem conversion_iff (a b : Pattern) :
    conversion (ConditionalClosure.compile input env lang) a b ↔ (EquationClosure.equality input env lang).r a b :=
  exists_congr fun n => by rw [layer_eq]

/-- At one finite depth one can perform the entire selected rewrite.
Each requested change of presentation is checked in the compiled system. -/
def contraction (lib : Library size) (select : Nat → Bool) (x : Pattern) (w : Witness) (y : Pattern) :=
  ∃ n, Focused select (converted (layer lib n) lib.image) (modulo (layer lib n) lib.image) x w y

theorem contraction_iff (select : Nat → Bool) (x : Pattern) (w : Witness) (y : Pattern) :
    contraction (ConditionalClosure.compile input env lang) select x w y ↔
      Inputs.StepValid input env lang x w y (.equational (EquationClosure.equality input env lang)) := by
  unfold contraction
  change (∃ n, Focused select (converted _ (ScopedPremiseCorrespondence.RequestInputs.translate input env lang)) (modulo _ (ScopedPremiseCorrespondence.RequestInputs.translate input env lang)) x w y) ↔ _
  simp only [layer_eq, ScopedContexts.modulo_iff_at]
  constructor
  · rintro ⟨n,h⟩
    exact (EquationClosure.step_reads w h).weaken
      (U := EquationClosure.equality input env lang) fun _ _ g => ⟨n,g⟩
  · intro h
    obtain ⟨pairs,seen,use⟩ := EquationClosure.step_reads w h
    obtain ⟨n,here⟩ := EquationClosure.bounded input env lang pairs seen
    exact ⟨n,use _ here⟩

def step (lib : Library size) (select : Nat → Bool) (s t : Pattern) :=
  ∃ a b w, conversion lib s a ∧ contraction lib select a w b ∧ conversion lib b t

theorem step_iff (select : Nat → Bool) (s t : Pattern) :
    step (ConditionalClosure.compile input env lang) select s t ↔
      ∃ a b, (EquationClosure.equality input env lang).r s a ∧
        Inputs.StepWith input (.equational (EquationClosure.equality input env lang)) env lang a b ∧
          (EquationClosure.equality input env lang).r b t := by
  simp only [step,conversion_iff,contraction_iff,Inputs.StepWith]
  constructor
  · rintro ⟨a,b,w,pre,r,post⟩
    exact ⟨a,b,pre,⟨w,r⟩,post⟩
  · rintro ⟨a,b,pre,⟨w,r⟩,post⟩
    exact ⟨a,b,w,pre,r,post⟩

#print axioms conversion_iff
#print axioms contraction_iff
#print axioms step_iff

/-! ## When one round of generating equations is exact -/

/-- The selected contexts only change the focus of computation. All
rewrites, including their premises, see the declared equality. -/
theorem declared_step (select : Nat → Bool) (s t : Pattern) :
    step (ConditionalClosure.compile .schematic env lang) select s t ↔ StepModulo env lang s t :=
  step_iff env lang .schematic select s t

#print axioms declared_step

open EquationClosure (level)

theorem at_zero (sites : Pattern) (ps : List Premise) (a b : Bindings) :
    finish (level .literal env lang 0) (translate env lang) (testsAt sites ps) a b ↔
      ∃ depth, b ∈ EquationFirings.finish (translate env lang) depth (testsAt sites ps) a := by
  rw [finish_iff, EquationFirings.finish_iff]
  exact exists_congr fun w => ⟨premisesValid_presentation_of_equational
    (theory := level .literal env lang 0) (fun _ _ => Iff.rfl) w,
    premisesValid_equational_of_presentation _ w⟩

theorem zero_fires (e : Equation) (dir : Orientation) (depth : Nat) (s t : Pattern) :
    fires (level .literal env lang 0) (translate env lang) depth s t (orient e dir) ↔
      EquationFirings.Fires (translate env lang) (orient e dir) depth s t := by
  unfold orient
  simp only [EquationClosure.needsAssignment_literal, Bool.false_eq_true, ite_false]
  split
  · split
    · simp only [fires, EquationFirings.ordinary, Inputs.start, EquationFirings.fixed_tests, at_zero, EquationFirings.Fires,
        EquationFirings.fire, EquationFirings.Domain.accepts, true_and, ite_true, List.mem_filter, and_true,
        List.mem_flatMap, List.mem_filterMap]
      exact ⟨fun ⟨bs,m,g,⟨d,h⟩,r⟩ => ⟨d,bs,m,g,h,r⟩,
        fun ⟨d,bs,m,g,h,r⟩ => ⟨bs,m,g,⟨d,h⟩,r⟩⟩
    · simp [fires,EquationFirings.Fires,EquationFirings.fire]
  · cases spec : (orientedRule e dir).bindings with
    | none => simp [fires,EquationFirings.Fires,EquationFirings.fire]
    | some decl =>
      by_cases admitted : RuleBinding.admittedFor (orientedRule e dir) decl = true
      · simp only [admitted, ite_true, fires, EquationFirings.declared, EquationClosure.guardFrame,
          EquationFirings.fixed_tests, at_zero,
          EquationFirings.Fires, EquationFirings.fire]
        by_cases ok : s.isWellScopedAt depth = true
        · simp only [ok,true_and,ite_true,List.mem_filter,List.mem_filterMap,List.mem_flatMap]
          split
          · simp only [List.mem_singleton]
            constructor
            · rintro ⟨well,c,m,v,eq,r⟩
              exact ⟨0,c,m,⟨v,eq,r⟩,well⟩
            · rintro ⟨_,c,m,⟨v,eq,r⟩,well⟩
              exact ⟨well,c,m,v,eq,r⟩
          · simp only [List.mem_filterMap]
            constructor
            · rintro ⟨well,c,m,v,⟨g,⟨d,h⟩,eq⟩,r⟩
              exact ⟨d,c,m,⟨v,⟨g,h,eq⟩,r⟩,well⟩
            · rintro ⟨d,c,m,⟨v,⟨g,h,eq⟩,r⟩,well⟩
              exact ⟨well,c,m,v,⟨g,⟨d,h⟩,eq⟩,r⟩
        · simp [ok]
      · simp [admitted,fires,EquationFirings.Fires,EquationFirings.fire]

theorem unconditional (h : UnconditionalEquations lang) :
    conversion (ConditionalClosure.compile .schematic env lang) =
      (level .schematic env lang 1).r := by
  funext a b
  apply propext
  rw [conversion_iff]
  change (equivalentSetoid env lang).r a b ↔ _
  rw [equivalentSetoid_unconditional env lang h]

namespace Examples

open ScopedPremiseCorrespondence.Controls (atom)
open ConditionalCalls.Examples (emptyEnv language denied lib converted_child denied_forward)

/-- The same compiled site has no literal evidence, but acquires
evidence at the next level. The child uses the preceding Alias law. -/
theorem later_answer :
    (¬ fires (layer lib 0) lib.image 0 (atom "Bad") (atom "B")
        (EquationFirings.declare denied).forward) ∧
    fires (layer lib 1) lib.image 0 (atom "Bad") (atom "B")
        (EquationFirings.declare denied).forward := by
  have site : (EquationFirings.declare denied).forward = orient denied .forward := rfl
  rw [site]
  constructor
  · intro h
    obtain ⟨d,seen⟩ := (zero_fires emptyEnv language denied .forward 0 _ _).mp h
    exact denied_forward 0 _ ⟨d,seen⟩
  · have eq : layer lib 1 = OnePass.equivalentSetoid emptyEnv language := by
      unfold lib
      rw [← ConditionalClosure.fixed_inputs, layer_eq, ReferenceStep.first_layer]
    rw [eq]
    have atSite := fires_iff (OnePass.equivalentSetoid emptyEnv language) emptyEnv language
      .literal denied .forward 0 (atom "Bad") (atom "B")
    rw [ScopedPremiseCorrespondence.RequestInputs.fixed] at atSite
    apply atSite.mpr
    obtain ⟨w,ok⟩ := (CallConversion.application_iff emptyEnv language _ _).mp converted_child
    rw [Instance]
    simp only [show Mettapedia.GSLT.LanguageDef.EquationSemantics.readsRaw denied = true by decide +kernel, ite_true]
    refine ⟨by decide +kernel,[],by decide +kernel,
      [.premiseStep w (atom "Done") [] []],[],.equationalCons ?_ (.equationalNil _),by decide +kernel⟩
    exact .equationalStep (source := atom "Ask") (target := atom "Done")
      (instantiated := atom "Ask") (by rfl) (by decide +kernel) (.refl _) ok
      (.refl _) ⟨_,.refl _,by decide +kernel⟩ (by decide +kernel)

end Examples

#print axioms unconditional
#print axioms Examples.later_answer

end Mettapedia.GSLT.Compilation.Correctness.ConditionalExecution
