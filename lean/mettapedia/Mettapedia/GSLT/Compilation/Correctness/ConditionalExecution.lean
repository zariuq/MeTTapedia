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
open Mettapedia.GSLT.LanguageDef.EquationSemantics (closedRoot extendClosed)
open Hosting.Premises.CallReturn
open ScopedPremiseCorrespondence (readPremises answer)
open ScopedPremiseCorrespondence.ToTransform
open ScopedPatterns (build useBindings)
open EquationFirings (Reading testsAt orient)
open ConditionalClosure (Theory Instance)
open PathsModulo (Library)

variable {size : Nat}
variable (T : Theory) (image : Image size) (env : Engine.RelationEnv) (lang : LanguageDef)

def finish (tests : List Test) (initial final : Bindings) : Prop :=
  CallConversion.Executes (CallFirings.Returns (CallConversion.compile T image))
    (CallFirings.visit perform tests initial fun _ result => .yield (.inr result)) (.inr final)

theorem finish_iff (sites : Pattern) (ps : List Premise) (initial final : Bindings) :
    finish T (translate env lang) (testsAt sites ps) initial final ↔
      ∃ ws, PremisesValid env lang sites initial ps ws final (.equational T) := by
  have semantics : CallFirings.Returns (CallConversion.compile T (translate env lang)) =
      CallConversion.Model T env lang := by
    funext q v
    exact propext (by
      rw [CallConversion.compile, CallFirings.Entry.returns_iff, ← Program.leastModel_iff_derivable]
      rfl)
  rw [finish, semantics, testsAt, visit_tests]
  constructor
  · intro h
    obtain ⟨ws, result, valid, done⟩ := CallConversion.premises_sound sites initial ps
      (fun _ bs => .yield (.inr bs)) (v := .inr final) (T := T) (env := env) (lang := lang)
      (Body.holdsIn_mono (CallConversion.sound T env lang) _ _ h)
    change Sum.inr result = (Sum.inr final : ScopedPremiseCorrespondence.Response) at done
    cases done
    exact ⟨ws, valid⟩
  · rintro ⟨ws, valid⟩
    exact CallConversion.complete_ports ws valid (fun _ bs => .yield (.inr bs)) rfl

/-- Only the interpreter of the tests has changed. The templates and
their shared assignments come from the original compiler. -/
def fires (depth : Nat) (s t : Pattern) : Reading → Prop
  | .disabled => False
  | .ordinary left tests right =>
      ∃ initial ∈ ScopedPatterns.run left s, ∃ final,
        finish T image tests initial final ∧ build (useBindings final) right = some t
  | .scoped left tests right =>
      s.isWellScopedAt depth = true ∧ t.isWellScopedAt depth = true ∧
      ∃ captured ∈ EquationPatterns.collect depth [] left s, ∃ actual,
        (if tests.isEmpty then actual = captured else
          ∃ final, finish T image tests (closedRoot captured) final ∧
            actual = extendClosed depth captured final) ∧
        EquationPatterns.instantiate right depth actual = some t

theorem fires_iff (e : Equation) (dir : Orientation) (depth : Nat) (s t : Pattern) :
    fires T (translate env lang) depth s t (orient e dir) ↔
      Instance env lang T e dir depth s t := by
  unfold orient Instance
  dsimp only
  split
  next raw =>
    split
    next readable =>
      simp only [EquationFirings.ordinary, fires, ScopedPatterns.output_exact,
        EquationPatterns.build_shift, Option.some.injEq, finish_iff]
      constructor
      · rintro ⟨ini,m,f,⟨ws,v⟩,eq⟩
        exact ⟨readable, ini,m,ws,f,v,eq⟩
      · rintro ⟨_,ini,m,ws,f,v,eq⟩
        exact ⟨ini,m,f,⟨ws,v⟩,eq⟩
    next bad => simp [bad,fires]
  next nonraw =>
    cases spec : (orientedRule e dir).bindings with
    | none => simp [fires]
    | some decl =>
      by_cases admitted : RuleBinding.admittedFor (orientedRule e dir) decl = true
      · have member (p : RuleBindingSpec → Prop) : (∃ x, decl = x ∧ p x) ↔ p decl := by simp
        simp only [admitted, ite_true, EquationFirings.declared, fires,
          EquationPatterns.captures_exact, EquationPatterns.instantiate_exact, finish_iff,
          Option.some.injEq, member, true_and]
        have empty (xs : List Premise) :
            (testsAt (closedSites xs) xs).isEmpty = xs.isEmpty := by cases xs <;> rfl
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

open ConditionalClosure (Below close)
open ScopedContexts (Focused converted modulo)

/-- Select one of the emitted law occurrences and a side, or a structural
law of the carrier. Templates still run at a place under a binder. -/
def root (lib : Library size) (s t : Pattern) : Prop :=
  lib.structural s t ∨
    ∃ law ∈ lib.laws, ∃ dir d, fires T lib.image d s t (law.atSide dir)

def edge (lib : Library size) (s t : Pattern) : Prop :=
  ∃ c : OneHoleContext, ∃ a b, c.fill a = s ∧ c.fill b = t ∧ root T lib a b

theorem edge_iff (s t : Pattern) :
    edge T (PathsModulo.compile env lang) s t ↔ ConditionalClosure.Edge env lang T s t := by
  constructor
  · rintro ⟨c,a,b,rfl,rfl,declared | ⟨law,found,dir,d,applied⟩⟩
    · exact .apply c (.inl declared)
    · obtain ⟨e,inside,rfl⟩ := List.mem_map.mp found
      rw [EquationFirings.atSide_declare] at applied
      exact .apply c (.inr ⟨e,inside,dir,d,(fires_iff T env lang e dir d a b).mp applied⟩)
  · intro step
    cases step with
    | apply c arg =>
      refine ⟨c,_,_,rfl,rfl,?_⟩
      rcases arg with h | ⟨e,m,dir,d,proof⟩
      · exact .inl h
      · refine .inr ⟨_,List.mem_map.mpr ⟨e,m,rfl⟩,dir,d,?_⟩
        rw [EquationFirings.atSide_declare]
        exact (fires_iff T env lang e dir d _ _).mpr proof

/-- Iterate just the compiled instructions. Every use of conversion in
a guard can refer to an earlier level. -/
@[instance_reducible] def layer (lib : Library size) : Nat → Theory
  | 0 => ⟨Eq, ⟨fun _ => rfl, Eq.symm, Eq.trans⟩⟩
  | n+1 => close (edge (layer lib n) lib)

theorem layer_eq (n : Nat) :
    layer (PathsModulo.compile env lang) n = ConditionalClosure.level env lang n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [layer, ih, ConditionalClosure.level]
    exact congrArg close (funext fun a => funext fun b => propext (edge_iff _ env lang a b))

/-- The target can choose the number of levels separately at every use. -/
def conversion (lib : Library size) (a b : Pattern) : Prop :=
  ∃ n, (layer lib n).r a b

theorem conversion_iff (a b : Pattern) :
    conversion (PathsModulo.compile env lang) a b ↔ (ConditionalClosure.equality env lang).r a b :=
  exists_congr fun n => by rw [layer_eq]

/-- At one finite depth one can perform the entire selected rewrite.
Each requested change of presentation is checked in the compiled system. -/
def contraction (lib : Library size) (select : Nat → Bool) (x : Pattern) (w : Witness) (y : Pattern) :=
  ∃ n, Focused select (converted (layer lib n) lib.image) (modulo (layer lib n) lib.image) x w y

theorem contraction_iff (select : Nat → Bool) (x : Pattern) (w : Witness) (y : Pattern) :
    contraction (PathsModulo.compile env lang) select x w y ↔
      StepValid env lang x w y (.equational (ConditionalClosure.equality env lang)) := by
  unfold contraction
  change (∃ n, Focused select (converted _ (translate env lang)) (modulo _ (translate env lang)) x w y) ↔ _
  simp only [layer_eq, ScopedContexts.modulo_iff]
  constructor
  · rintro ⟨n,h⟩
    exact (ConditionalClosure.step_reads w h).weaken
      (U := ConditionalClosure.equality env lang) fun _ _ g => ⟨n,g⟩
  · intro h
    obtain ⟨pairs,seen,use⟩ := ConditionalClosure.step_reads w h
    obtain ⟨n,here⟩ := ConditionalClosure.bounded env lang pairs seen
    exact ⟨n,use _ here⟩

def step (lib : Library size) (select : Nat → Bool) (s t : Pattern) :=
  ∃ a b w, conversion lib s a ∧ contraction lib select a w b ∧ conversion lib b t

theorem step_iff (select : Nat → Bool) (s t : Pattern) :
    step (PathsModulo.compile env lang) select s t ↔
      ∃ a b, (ConditionalClosure.equality env lang).r s a ∧
        StepWith (.equational (ConditionalClosure.equality env lang)) env lang a b ∧
          (ConditionalClosure.equality env lang).r b t := by
  simp only [step,conversion_iff,contraction_iff,StepWith]
  constructor
  · rintro ⟨a,b,w,pre,r,post⟩
    exact ⟨a,b,pre,⟨w,r⟩,post⟩
  · rintro ⟨a,b,pre,⟨w,r⟩,post⟩
    exact ⟨a,b,w,pre,r,post⟩

#print axioms conversion_iff
#print axioms contraction_iff
#print axioms step_iff

/-! ## When one round of generating equations is exact -/

open ConditionalClosure (generate equality level fixed least)

theorem at_zero (sites : Pattern) (ps : List Premise) (a b : Bindings) :
    finish (level env lang 0) (translate env lang) (testsAt sites ps) a b ↔
      ∃ depth, b ∈ EquationFirings.finish (translate env lang) depth (testsAt sites ps) a := by
  rw [finish_iff, EquationFirings.finish_iff]
  exact exists_congr fun w => ⟨premisesValid_presentation_of_equational
    (theory := level env lang 0) (fun _ _ => Iff.rfl) w,
    premisesValid_equational_of_presentation _ w⟩

theorem zero_fires (e : Equation) (dir : Orientation) (depth : Nat) (s t : Pattern) :
    fires (level env lang 0) (translate env lang) depth s t (orient e dir) ↔
      EquationFirings.Fires (translate env lang) (orient e dir) depth s t := by
  unfold orient
  dsimp only
  split
  · split
    · simp only [fires, EquationFirings.ordinary, at_zero, EquationFirings.Fires,
        EquationFirings.fire, List.mem_flatMap, List.mem_filterMap]
      exact ⟨fun ⟨bs,m,g,⟨d,h⟩,r⟩ => ⟨d,bs,m,g,h,r⟩,
        fun ⟨d,bs,m,g,h,r⟩ => ⟨bs,m,g,⟨d,h⟩,r⟩⟩
    · simp [fires,EquationFirings.Fires,EquationFirings.fire]
  · cases spec : (orientedRule e dir).bindings with
    | none => simp [fires,EquationFirings.Fires,EquationFirings.fire]
    | some decl =>
      by_cases admitted : RuleBinding.admittedFor (orientedRule e dir) decl = true
      · simp only [admitted, ite_true, fires, EquationFirings.declared, at_zero,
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
          · simp only [List.mem_map]
            constructor
            · rintro ⟨well,c,m,v,⟨g,⟨d,h⟩,eq⟩,r⟩
              exact ⟨d,c,m,⟨v,⟨g,h,eq.symm⟩,r⟩,well⟩
            · rintro ⟨d,c,m,⟨v,⟨g,h,eq⟩,r⟩,well⟩
              exact ⟨well,c,m,v,⟨g,⟨d,h⟩,eq.symm⟩,r⟩
        · simp [ok]
      · simp [admitted,fires,EquationFirings.Fires,EquationFirings.fire]

theorem first_layer :
    level env lang 1 = equivalentSetoid env lang := by
  have eq : ConditionalClosure.Edge env lang (level env lang 0) = EquationStep env lang := by
    funext a b
    apply propext
    rw [← edge_iff, ← PathsModulo.equation_iff, PathsModulo.Library.contextual]
    simp only [edge,root,PathsModulo.compile,List.mem_map, EquationFirings.Instance]
    constructor
    · rintro ⟨c,x,y,l,r,structural | ⟨law,⟨e,m,rfl⟩,dir,d,found⟩⟩
      · exact ⟨c,x,y,l,r,.inr structural⟩
      · refine ⟨c,x,y,l,r,.inl ⟨_,⟨e,m,rfl⟩,dir,d,?_⟩⟩
        rw [EquationFirings.atSide_declare] at found ⊢
        exact (zero_fires env lang e dir d x y).mp found
    · rintro ⟨c,x,y,l,r,⟨law,⟨e,m,rfl⟩,dir,d,found⟩ | structural⟩
      · refine ⟨c,x,y,l,r,.inr ⟨_,⟨e,m,rfl⟩,dir,d,?_⟩⟩
        rw [EquationFirings.atSide_declare] at found ⊢
        exact (zero_fires env lang e dir d x y).mpr found
      · exact ⟨c,x,y,l,r,.inl structural⟩
  rw [level,generate,eq]
  rfl

theorem one_pass_iff : equality env lang = equivalentSetoid env lang ↔
    ConditionalClosure.Below (generate env lang (equivalentSetoid env lang)) (equivalentSetoid env lang) := by
  constructor
  · intro eq
    rw [← eq, fixed]
    exact fun _ _ h => h
  · intro stable
    apply Setoid.ext
    intro x y
    exact ⟨least env lang stable x y, fun h => ⟨1,by rwa [first_layer]⟩⟩

#print axioms first_layer
#print axioms one_pass_iff

theorem unconditional_law {e : Equation} (empty : e.premises = []) (dir : Orientation)
    (depth : Nat) (s t : Pattern) :
    Instance env lang T e dir depth s t ↔ Instance env lang (level env lang 0) e dir depth s t := by
  have none (U : Theory) (sites : Pattern) (bs out : Bindings) :
      (∃ ws, PremisesValid env lang sites bs [] ws out (.equational U)) ↔ bs = out := by
    constructor
    · rintro ⟨_,v⟩
      cases v
      rfl
    · rintro rfl
      exact ⟨[],.equationalNil _⟩
  unfold Instance
  simp only [EquationFirings.same_premises, empty, List.isEmpty_nil, ite_true]
  split
  · apply and_congr_right
    intro _
    apply exists_congr
    intro bs
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨ws,out,ok,r⟩
      obtain rfl := (none _ _ _ _).mp ⟨ws,ok⟩
      exact ⟨[],_,.equationalNil _,r⟩
    · rintro ⟨ws,out,ok,r⟩
      obtain rfl := (none _ _ _ _).mp ⟨ws,ok⟩
      exact ⟨[],_,.equationalNil _,r⟩
  · rfl

theorem unconditional (h : UnconditionalEquations lang) :
    equality env lang = equivalentSetoid env lang := by
  apply (one_pass_iff env lang).mpr
  intro x y g
  rw [← first_layer]
  apply Relation.EqvGen.mono (r := ConditionalClosure.Edge env lang (equivalentSetoid env lang)) _ x y g
  intro a b e
  cases e with
  | apply c arg =>
    rcases arg with h' | ⟨law,m,dir,d,instanceOf⟩
    · exact .apply c (.inl h')
    · exact .apply c (.inr ⟨law,m,dir,d,(unconditional_law _ env lang (h law m) dir d _ _).mp instanceOf⟩)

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
  · rw [show layer lib 1 = equivalentSetoid emptyEnv language from
        (layer_eq emptyEnv language 1).trans (first_layer emptyEnv language)]
    apply (fires_iff _ emptyEnv language denied .forward 0 _ _).mpr
    obtain ⟨w,ok⟩ := (CallConversion.application_iff emptyEnv language _ _).mp converted_child
    rw [Instance]
    simp only [show readsRaw denied = true by decide +kernel, ite_true]
    refine ⟨by decide +kernel,[],by decide +kernel,
      [.premiseStep w (atom "Done") [] []],[],.equationalCons ?_ (.equationalNil _),by decide +kernel⟩
    exact .equationalStep (source := atom "Ask") (target := atom "Done")
      (instantiated := atom "Ask") (by rfl) (by decide +kernel) (.refl _) ok
      (.refl _) ⟨_,.refl _,by decide +kernel⟩ (by decide +kernel)

end Examples

#print axioms unconditional
#print axioms Examples.later_answer

end Mettapedia.GSLT.Compilation.Correctness.ConditionalExecution
