module

public import Mettapedia.GSLT.Compilation.Correctness.ResolvedEquationUseFormation

/-! # Exact matching and return at a typed equation use

The equation reader has three cases. Ordinary captures and computed
operands use the assignment of the calling rule. A scoped equation
matches contextual bodies and reconciles them with the answers to its
guards. Keeping the assignment at each boundary makes the same
correspondence available to either interpretation of the guards.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.Correctness.ResolvedEquations.Use

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open ScopedEquationExecution (Orientation orientedRule)
open ScopedPremiseCorrespondence
open ScopedRuleMatching (reduct?)
open EquationClosure (Theory)
open EquationFirings (Reading)
open ConversionReads (Ports Firing)

abbrev Conditions := Frame → List Premise → Bindings → Bindings → Prop
abbrev Tests := List ToTransform.Test → Bindings → Bindings → Prop

/-- The selected source matcher with the assignment left visible.
Even an empty guard list has an identity return on the captured bodies. -/
def InstanceAt (holds : Conditions) (q : Equation) (side : Orientation) (depth : Nat)
    (s t : Pattern) (d : Receipt) : Prop :=
  let r := orientedRule q side
  if readsRaw q then
    match d with
    | .rule initial final =>
      initial ∈ EquationClosure.ordinary .schematic r.left s ∧
      holds (Inputs.schematic.start r) r.premises initial final ∧
      EquationClosure.instantiate .schematic (Inputs.schematic.sitesOf r.left r.premises)
        final r.right = some t
    | _ => False
  else if EquationClosure.needsAssignment .schematic r then
    match d with
    | .rule initial final =>
      s.isWellScopedAt depth ∧ t.isWellScopedAt depth ∧
      initial ∈ Inputs.schematic.matchLeft r s ∧
      holds (Inputs.schematic.start r) r.premises initial final ∧
      ruleReduct? r final .schematic = some t
    | _ => False
  else
    match r.bindings,d with
    | some spec,.declared captured final actual =>
      RuleBinding.admittedFor r spec ∧ s.isWellScopedAt depth ∧ t.isWellScopedAt depth ∧
      captured ∈ EquationClosure.captures .schematic r spec depth s ∧
      holds (EquationClosure.guardFrame .schematic r spec) r.premises
        (EquationClosure.arguments .schematic captured) final ∧
      (if r.premises.isEmpty then final = EquationClosure.arguments .schematic captured ∧ actual = captured
       else EquationClosure.reconcile .schematic spec depth captured final = some actual) ∧
      reduct? r spec depth actual = some t
    | _,_ => False

/-- Run the emitted templates, keeping their actual inputs and results. -/
def FiredWith (holds : Tests) (depth : Nat) (s t : Pattern) : Reading → Receipt → Prop
  | .rule domain code, .rule initial final =>
    domain.accepts depth s ∧ domain.accepts depth t ∧
    initial ∈ ScopedPatterns.run code.left s ∧ holds code.tests initial final ∧
    ScopedPatterns.emit code.right final = some t
  | .scoped mode spec left tests right, .declared captured final actual =>
    s.isWellScopedAt depth ∧ t.isWellScopedAt depth ∧
    captured ∈ EquationPatterns.collect mode depth [] left s ∧
    holds tests (EquationClosure.arguments mode captured) final ∧
    (if tests.isEmpty then final = EquationClosure.arguments mode captured ∧ actual = captured
     else EquationClosure.reconcile mode spec depth captured final = some actual) ∧
    EquationPatterns.instantiate right depth actual = some t
  | _,_ => False

theorem matching_iff {src : Conditions} {dst : Tests}
    (ports : ∀ site ps initial final, src site ps initial final ↔
      dst (RequestInputs.tests .schematic site ps) initial final)
    (q : Equation) (side : Orientation) (depth : Nat) (s t : Pattern) (d : Receipt) :
    InstanceAt src q side depth s t d ↔
      FiredWith dst depth s t (EquationFirings.orient q side .schematic) d := by
  unfold InstanceAt EquationFirings.orient
  dsimp only [EquationClosure.usable]
  split
  · cases d with
    | declared => simp [FiredWith,EquationFirings.ordinary]
    | rule initial final =>
      simp only [ite_true,EquationFirings.ordinary,FiredWith,EquationFirings.Domain.accepts,
        true_and,EquationFirings.ordinary_match,ports,ScopedPatterns.emit]
      rw [← ConditionalExecution.build_result]
  · split
    · cases d <;> simp only [RequestInputs.encode,FiredWith,EquationFirings.Domain.accepts,
        ScopedPatterns.entry_exact,RequestInputs.emit_result,ports]
    · cases h : (orientedRule q side).bindings with
      | none => cases d <;> simp [FiredWith]
      | some spec =>
        have empty (site : Frame) (ps : List Premise) :
            (RequestInputs.tests .schematic site ps).isEmpty = ps.isEmpty := by cases ps <;> rfl
        by_cases admitted : RuleBinding.admittedFor (orientedRule q side) spec = true <;> cases d <;>
          simp only [admitted,Bool.false_eq_true,↓reduceIte,true_and,false_and,FiredWith,
            EquationFirings.declared,EquationPatterns.captures_exact,
            EquationPatterns.instantiate_exact,ports,empty]

variable {notationLanguage l : LanguageDef.Source} {R : TypedOccurrenceReader.Reading l}
  (v : Visit notationLanguage R) (side : Orientation)
  (judge : TypedOccurrences.Typing) (Γ : List TypeExpr) (s t : Pattern) (d : Receipt)

/-- The chosen formation checks the actual values and supplies the
guard demands. The surrounding telescope fixes the operational depth. -/
def Source (guards : TypedOccurrences.Formation → Conditions) : Prop :=
  ∃ f, formation v side = .ok f ∧ Typed judge Γ f s t d ∧
    InstanceAt (guards f) v.law side Γ.length s t d

def Selected (guards : TypedOccurrences.Formation → Tests) : Prop :=
  ∃ f, formation v side = .ok f ∧ Typed judge Γ f s t d ∧
    FiredWith (guards f) Γ.length s t (v.compiled.atSide side) d

theorem selected_iff {src : TypedOccurrences.Formation → Conditions}
    {dst : TypedOccurrences.Formation → Tests}
    (ports : ∀ f site ps initial final, src f site ps initial final ↔
      dst f (RequestInputs.tests .schematic site ps) initial final) :
    Selected v side judge Γ s t d dst ↔ Source v side judge Γ s t d src := by
  unfold Selected Source
  rw [v.atSide]
  exact exists_congr fun f => and_congr_right fun _ =>
    and_congr_right fun _ => (matching_iff (ports f) ..).symm

def conditions (env : Engine.RelationEnv) (lang : LanguageDef.Source) (T : Theory) : Conditions :=
  fun frame ps initial final =>
    ∃ ws, Inputs.PremisesValid .schematic env lang frame initial ps ws final (.equational T)

abbrev checks (env : Engine.RelationEnv) (lang : LanguageDef.Source) (T : Theory) : Tests :=
  ConditionalExecution.finish T (RelationReads.image env lang)

variable (env : Engine.RelationEnv) (lang : LanguageDef.Source) (T : Theory)

/-- A finite return from the conditional interpreter retains all three
assignments. Two uses with equal exterior terms can have different receipts. -/
def receipt {lang : LanguageDef.Source} {depth s t reading p} :
    Firing lang depth s t reading p → Receipt
  | .plain (initial := i) (final := f) .. => .rule i f
  | .direct (mode := mode) (captured := c) .. => .declared c (EquationClosure.arguments mode c) c
  | .scoped (captured := c) (final := f) (actual := a) .. => .declared c f a

theorem firing_iff (depth : Nat) (reading : Reading) :
    FiredWith (checks env lang T) depth s t reading d ↔
      ∃ (p : Ports) (fire : Firing lang depth s t reading p),
        receipt fire = d ∧ p.available env lang T := by
  constructor
  · intro step
    cases reading <;> cases d <;> try contradiction
    · obtain ⟨hs,ht,m,run,out⟩ := step
      obtain ⟨p,⟨trace⟩,ok⟩ := ConversionReads.finish_iff.mp run
      exact ⟨p,.plain hs ht m trace out,rfl,ok⟩
    · obtain ⟨hs,ht,m,run,done,out⟩ := step
      split at done
      · obtain ⟨rfl,rfl⟩ := done
        exact ⟨_,.direct hs ht m (by assumption) out,rfl,Ports.empty⟩
      · obtain ⟨p,⟨trace⟩,ok⟩ := ConversionReads.finish_iff.mp run
        exact ⟨p,.scoped hs ht m (Bool.eq_false_iff.mpr (by assumption)) trace done out,rfl,ok⟩
  · rintro ⟨p,fire,rfl,ok⟩
    cases fire with
    | plain hs ht m run out =>
      exact ⟨hs,ht,m,ConversionReads.finish_iff.mpr ⟨_,⟨run⟩,ok⟩,out⟩
    | direct hs ht m empty out =>
      cases List.isEmpty_iff.mp empty
      exact ⟨hs,ht,m,rfl,⟨rfl,rfl⟩,out⟩
    | «scoped» hs ht m active run done out =>
      refine ⟨hs,ht,m,ConversionReads.finish_iff.mpr ⟨_,⟨run⟩,ok⟩,?_,out⟩
      rw [active,ite_eq_right (by decide)]
      exact done

theorem condition_tests (site ps initial final) :
    conditions env lang T site ps initial final ↔
      checks env lang T (RequestInputs.tests .schematic site ps) initial final :=
  (ConditionalExecution.finish_iff_at T env lang .schematic site ps initial final).symm

theorem at_iff (depth : Nat) :
    InstanceAt (conditions env lang T) v.law side depth s t d ↔
      ∃ (p : Ports) (fire : Firing lang depth s t (v.compiled.atSide side) p),
        receipt fire = d ∧ p.available env lang T := by
  rw [matching_iff (condition_tests env lang T),← v.atSide]
  exact firing_iff ..

/-- Forgetting the receipt yields exactly the usual source instance.
No typing is presupposed by the conditional equality interpreter. -/
theorem forget_iff (depth : Nat) :
    (∃ data, InstanceAt (conditions env lang T) v.law side depth s t data) ↔
      EquationClosure.Instance .schematic env lang T v.law side depth s t := by
  rw [v.ports_iff]
  constructor
  · rintro ⟨data,used⟩
    obtain ⟨p,fire,_,ok⟩ := (at_iff ..).mp used
    exact ⟨p,⟨fire⟩,ok⟩
  · rintro ⟨p,⟨fire⟩,ok⟩
    exact ⟨_,(at_iff ..).mpr ⟨p,fire,rfl,ok⟩⟩

abbrev Instance := Source v side judge Γ s t d (fun _ => conditions env lang T)

def Formed : Prop := ∃ f, formation v side = .ok f ∧ Typed judge Γ f s t d

theorem Formed.ends (ok : Formed v side judge Γ s t d) :
    ∃ a, endpoint v = .ok a ∧ judge Γ s a ∧ judge Γ t a := by
  obtain ⟨f,computed,source,target,_⟩ := ok
  obtain ⟨sort,same,_⟩ := (formation_iff ..).mp computed
  exact ⟨_,sort,source,same ▸ target⟩

/-- Every stored value, including a result used only within a guard,
has an actual declared sort in its own local telescope. -/
theorem Formed.value (ok : Formed v side judge Γ s t d) {x : String} {u : Pattern}
    (used : (x,u) ∈ d.initial ++ d.final ++ d.output) :
    ∃ ctx Δ a, locals v side = .ok ctx ∧ (x,Δ,a) ∈ ctx ∧ judge (Δ ++ Γ) u a := by
  obtain ⟨f,formed,_,_,valid,_⟩ := ok
  have good : Assigned judge Γ f.locals d.initial ∧ Assigned judge Γ f.locals d.final ∧
      Assigned judge Γ f.locals d.output := by
    cases d with
    | rule => exact ⟨valid.1,valid.2,valid.2⟩
    | declared => exact ⟨valid.1.2,valid.2.1,valid.2.2.2⟩
  have value : ∃ Δ a, (x,Δ,a) ∈ f.locals ∧ judge (Δ ++ Γ) u a := by
    simp only [List.mem_append] at used
    rcases used with (m | m) | m
    · exact assigned_value _ _ good.1 m
    · exact assigned_value _ _ good.2.1 m
    · exact assigned_value _ _ good.2.2 m
  obtain ⟨Δ,a,declared,typed⟩ := value
  exact ⟨_,Δ,a,((formation_iff ..).mp formed).2.2.1,declared,typed⟩

/-- All relation and conversion ports of this particular firing are
retained. A typing of some other assignment cannot discharge the test. -/
theorem instance_iff :
    Instance v side judge Γ s t d env lang T ↔
      ∃ (p : Ports) (fire : Firing lang Γ.length s t (v.compiled.atSide side) p),
        receipt fire = d ∧ p.available env lang T ∧ Formed v side judge Γ s t (receipt fire) := by
  constructor
  · rintro ⟨f,found,typed,used⟩
    obtain ⟨p,fire,rfl,ok⟩ := (at_iff ..).mp used
    exact ⟨p,fire,rfl,ok,f,found,typed⟩
  · rintro ⟨p,fire,rfl,ok,f,found,typed⟩
    exact ⟨f,found,typed,(at_iff ..).mpr ⟨p,fire,rfl,ok⟩⟩

theorem projects (h : Instance v side judge Γ s t d env lang T) :
    EquationClosure.Instance .schematic env lang T v.law side Γ.length s t :=
  (forget_iff ..).mp ⟨d,h.choose_spec.2.2⟩

#print axioms matching_iff
#print axioms firing_iff
#print axioms forget_iff
#print axioms instance_iff

end Mettapedia.GSLT.Compilation.Correctness.ResolvedEquations.Use
