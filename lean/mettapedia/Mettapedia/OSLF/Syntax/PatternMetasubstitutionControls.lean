module

public import Mettapedia.OSLF.Syntax.PatternMetasubstitution

/-!
# Controls: the scope-correct applier as metavariable instantiation

- **Under added binders.** `Lam (λ. F) ~> Lam (λ. Lam (λ. App (F, #0)))` on the identity: `F` is captured under
  one binder and used under two. Its value `#0` is instantiated with the capture spine `[#1]`, so the reduct is
  `Lam (λ. Lam (λ. App (#1, #0)))`, as the applier computes; the rule-aware applier of a language with this rule
  gives the same instance.
- **Explicit substitution.** `App (Lam (λ. b), a) ~> [a/#0] b` on `(λx. x x) c`: the explicit substitution is
  plugging, and the reduct is `App (c, c)`.
- **A rest under an added binder.** `Top {...rest} ~> Lam (λ. {...rest})` on `Top {#0, A}`: each element is one
  metavariable of the rest, lifted across the added binder, so the reduct is `Lam (λ. {#1, A})`.
- **Negative: a metavariable outside its capture.** `Lam (λ. F) ~> Out F` uses `F` under no binder though it was
  captured under one. The right side has no schema, and the applier, which does not lower, emits `Out #0` with
  `#0` naming no binder.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.PatternMetasubstitutionControls

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.Binding.PatternPresentation
open Mettapedia.OSLF.Binding.PatternMetasubstitution

/-! ## Under added binders -/

/-- One metavariable, captured under one binder. -/
abbrev underOne : List (MetaArity patSig) := [([PatSrt.pat], PatSrt.pat)]

def deeperSites : Pattern := .apply "Lam" [.lambda none (.fvar "F")]

def deeperRight : Pattern :=
  .apply "Lam" [.lambda none (.apply "Lam" [.lambda none (.apply "App" [.fvar "F", .bvar 0])])]

def identityBindings : Bindings := [("F", .bvar 0)]

/-- The value of `F` in the identity: its own capture binder. -/
def identityBody : ContextualAssignment patSig underOne [] := fun i =>
  match i with
  | ⟨0, _⟩ => Term.var .zero

def nameF : String → Option (Fin underOne.length) := fun name => if name = "F" then some ⟨0, by decide⟩ else none

def noRests : String → Option (CollType × List (Fin underOne.length)) := fun _ => none

theorem deeper_represents : Represents deeperSites identityBindings identityBody nameF noRests where
  value name m named := by
    simp only [nameF] at named
    split at named
    · rename_i same
      subst same
      cases named
      decide
    · cases named
  captured name m named := by
    simp only [nameF] at named
    split at named
    · rename_i same
      subst same
      cases named
      decide
    · cases named
  restValue _ _ _ resolved := by cases resolved
  restCaptured _ _ _ resolved := by cases resolved
  restOpen name _ kind elements := by
    by_cases same : name = "F"
    · subst same
      simp [identityBindings, Bindings.lookup]
    · have other : ("F" == name) = false := beq_eq_false_iff_ne.mpr (Ne.symm same)
      simp [identityBindings, Bindings.lookup, other]
  unbound name unnamed _ := by
    by_cases same : name = "F"
    · subst same
      simp [nameF] at unnamed
    · have other : ("F" == name) = false := beq_eq_false_iff_ne.mpr (Ne.symm same)
      simp [identityBindings, Bindings.lookup, other]

theorem deeper_decodes : ∃ t, decode nameF noRests [] deeperRight = some t := ⟨_, rfl⟩

/-- **The reduct is the erased instance**, and it is `Lam (λ. Lam (λ. App (#1, #0)))`. -/
theorem deeper_instance :
    applyBindingsScoped deeperSites identityBindings 0 deeperRight =
      erase (ContextualAssignment.instantiate identityBody (fun _ v => Term.var v)
        (fun _ (v : Var ([] : Ctx patSig) _) => nomatch v) deeper_decodes.choose) ∧
    applyBindingsScoped deeperSites identityBindings 0 deeperRight =
      .apply "Lam" [.lambda none (.apply "Lam" [.lambda none (.apply "App" [.bvar 1, .bvar 0])])] :=
  ⟨applyBindingsScoped_root deeper_represents deeper_decodes.choose_spec, by decide⟩

/-- The rule `Lam (λ. F) ~> Lam (λ. Lam (λ. App (F, #0)))`. -/
def deeperRule : RewriteRule :=
  { name := "Deeper", typeContext := [], premises := [], left := deeperSites, right := deeperRight }

def deeperLanguage : LanguageDef.Source :=
  { name := "Deeper", types := ["Term"], terms := [], equations := [], rewrites := [deeperRule] }

/-- **The rule-aware applier's reduct is the erased instance.** -/
theorem deeper_rule_instance :
    Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution.applyBindingsForRule deeperLanguage deeperRule identityBindings =
      erase (ContextualAssignment.instantiate identityBody (fun _ v => Term.var v)
        (fun _ (v : Var ([] : Ctx patSig) _) => nomatch v) deeper_decodes.choose) :=
  applyBindingsForRule_root deeperLanguage deeper_represents deeper_decodes.choose_spec

/-! ## Explicit substitution -/

/-- The body of the abstraction under its binder, and the argument outside it. -/
abbrev betaMetas : List (MetaArity patSig) := [([PatSrt.pat], PatSrt.pat), ([], PatSrt.pat)]

def betaSites : Pattern := .apply "App" [.apply "Lam" [.lambda none (.fvar "b")], .fvar "a"]

def betaRight : Pattern := .subst (.fvar "b") (.fvar "a")

def selfApplication : Pattern := .apply "App" [.bvar 0, .bvar 0]

def betaBindings : Bindings := [("b", selfApplication), ("a", .apply "c" [])]

def betaBody : ContextualAssignment patSig betaMetas [] := fun i =>
  match i with
  | ⟨0, _⟩ => Term.op (S := patSig) (PatOp.applyOp "App" 2) (.cons (.var .zero) (.cons (.var .zero) .nil))
  | ⟨1, _⟩ => Term.op (S := patSig) (PatOp.applyOp "c" 0) .nil

def betaNames : String → Option (Fin betaMetas.length) := fun name =>
  if name = "b" then some ⟨0, by decide⟩ else if name = "a" then some ⟨1, by decide⟩ else none

def betaNoRests : String → Option (CollType × List (Fin betaMetas.length)) := fun _ => none

theorem beta_represents : Represents betaSites betaBindings betaBody betaNames betaNoRests where
  value name m named := by
    simp only [betaNames] at named
    split at named
    · rename_i same
      subst same
      cases named
      decide
    · split at named
      · rename_i _ same
        subst same
        cases named
        decide
      · cases named
  captured name m named := by
    simp only [betaNames] at named
    split at named
    · rename_i same
      subst same
      cases named
      decide
    · split at named
      · rename_i _ same
        subst same
        cases named
        decide
      · cases named
  restValue _ _ _ resolved := by cases resolved
  restCaptured _ _ _ resolved := by cases resolved
  restOpen name _ kind elements := by
    by_cases isB : name = "b"
    · subst isB
      simp [betaBindings, Bindings.lookup, selfApplication]
    · by_cases isA : name = "a"
      · subst isA
        simp [betaBindings, Bindings.lookup]
      · have otherB : ("b" == name) = false := beq_eq_false_iff_ne.mpr (Ne.symm isB)
        have otherA : ("a" == name) = false := beq_eq_false_iff_ne.mpr (Ne.symm isA)
        simp [betaBindings, Bindings.lookup, otherB, otherA]
  unbound name unnamed _ := by
    by_cases isB : name = "b"
    · subst isB
      simp [betaNames] at unnamed
    · by_cases isA : name = "a"
      · subst isA
        simp [betaNames] at unnamed
      · have otherB : ("b" == name) = false := beq_eq_false_iff_ne.mpr (Ne.symm isB)
        have otherA : ("a" == name) = false := beq_eq_false_iff_ne.mpr (Ne.symm isA)
        simp [betaBindings, Bindings.lookup, otherB, otherA]

theorem beta_decodes : ∃ t, decode betaNames betaNoRests [] betaRight = some t := ⟨_, rfl⟩

/-- **Explicit substitution is plugging**: the reduct of `(λx. x x) c` is `App (c, c)`. -/
theorem beta_instance :
    applyBindingsScoped betaSites betaBindings 0 betaRight =
      erase (ContextualAssignment.instantiate betaBody (fun _ v => Term.var v)
        (fun _ (v : Var ([] : Ctx patSig) _) => nomatch v) beta_decodes.choose) ∧
    applyBindingsScoped betaSites betaBindings 0 betaRight = .apply "App" [.apply "c" [], .apply "c" []] :=
  ⟨applyBindingsScoped_root beta_represents beta_decodes.choose_spec, by decide +kernel⟩

/-! ## A rest under an added binder -/

/-- Two members of a rest captured at the root, in an ambient context of one binder. -/
abbrev restMetas : List (MetaArity patSig) := [([], PatSrt.pat), ([], PatSrt.pat)]

def restSites : Pattern := .apply "Top" [.collection .hashBag [] (some "rest")]

def restRight : Pattern := .apply "Lam" [.lambda none (.collection .hashBag [] (some "rest"))]

def restBindings : Bindings := [("rest", .collection .hashBag [.bvar 0, .apply "A" []] none)]

/-- The members: the ambient binder, and the constant `A`. -/
def restBody : ContextualAssignment patSig restMetas [PatSrt.pat] := fun i =>
  match i with
  | ⟨0, _⟩ => Term.var .zero
  | ⟨1, _⟩ => Term.op (S := patSig) (PatOp.applyOp "A" 0) .nil

def restNoNames : String → Option (Fin restMetas.length) := fun _ => none

def restMembers : String → Option (CollType × List (Fin restMetas.length)) := fun name =>
  if name = "rest" then some (.hashBag, [⟨0, by decide⟩, ⟨1, by decide⟩]) else none

theorem rest_represents : Represents restSites restBindings restBody restNoNames restMembers where
  value _ _ named := by cases named
  captured _ _ named := by cases named
  restValue name kind members resolved := by
    simp only [restMembers] at resolved
    split at resolved
    · rename_i same
      subst same
      cases resolved
      decide
    · cases resolved
  restCaptured name kind members resolved := by
    simp only [restMembers] at resolved
    split at resolved
    · rename_i same
      subst same
      cases resolved
      refine ⟨0, by decide, ?_⟩
      intro m inside
      simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
      rcases inside with rfl | rfl <;> rfl
    · cases resolved
  restOpen name unresolved kind elements := by
    by_cases same : name = "rest"
    · subst same
      simp [restMembers] at unresolved
    · have other : ("rest" == name) = false := beq_eq_false_iff_ne.mpr (Ne.symm same)
      simp [restBindings, Bindings.lookup, other]
  unbound name _ unresolved := by
    by_cases same : name = "rest"
    · subst same
      simp [restMembers] at unresolved
    · have other : ("rest" == name) = false := beq_eq_false_iff_ne.mpr (Ne.symm same)
      simp [restBindings, Bindings.lookup, other]

theorem rest_decodes : ∃ t, decode restNoNames restMembers [] restRight = some t := ⟨_, rfl⟩

/-- **The rest's members are lifted across the added binder**: the reduct is `Lam (λ. {#1, A})`. -/
theorem rest_instance :
    applyBindingsScoped restSites restBindings 0 restRight =
      erase (ContextualAssignment.instantiate restBody (fun _ v => Term.var v)
        (fun _ (v : Var ([] : Ctx patSig) _) => nomatch v) rest_decodes.choose) ∧
    applyBindingsScoped restSites restBindings 0 restRight =
      .apply "Lam" [.lambda none (.collection .hashBag [.bvar 1, .apply "A" []] none)] :=
  ⟨applyBindingsScoped_root rest_represents rest_decodes.choose_spec, by decide⟩

/-! ## Negative: a metavariable outside its capture -/

def outwardRight : Pattern := .apply "Out" [.fvar "F"]

/-- The occurrence has fewer binders than the capture, so the right side has no schema. -/
theorem outward_has_no_schema : decode nameF noRests [] outwardRight = none := rfl

/-- The applier does not lower: the value keeps an index that names no binder at the root. -/
theorem outward_escapes :
    applyBindingsScoped deeperSites identityBindings 0 outwardRight = .apply "Out" [.bvar 0] ∧
      (Pattern.apply "Out" [.bvar 0]).isWellScopedAt 0 = false := by
  decide

#print axioms deeper_instance
#print axioms deeper_rule_instance
#print axioms beta_instance
#print axioms rest_instance
#print axioms outward_has_no_schema
#print axioms outward_escapes

end Mettapedia.OSLF.Binding.PatternMetasubstitutionControls
