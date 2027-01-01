module

public import Mettapedia.GSLT.Compilation.Correctness.RedexSupport

/-!
# A static certificate for private constructor labels

One private identity is one distinct nullary label. The check is
sufficient. It verifies both sides, captures and binding dependencies
of equations with the existing balanced-equation checker, including
the collection algebras. The equations use the public alphabet. A
rewrite or its premises can additionally mention a private label if
the match must have found it on the left. Arbitrary names carried by
matched subterms may be passed through binders on either side.

A provider may echo the actual query or supply a separately reserved
label. We prove closure for contextual derivations modulo equations,
then for finite runs, from the checker and this provider condition.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep

namespace ProtectedConstructors

open Mettapedia.GSLT.LanguageDef EquationSemantics
open Mettapedia.GSLT.Compilation.Correctness.RedexSupport
open Mettapedia.OSLF.MeTTaIL Syntax Match MatchSpec ContextualStep OccurringLabels

variable {l : LanguageDef.Source} {s t : Pattern} {pub allowed keep : List String}
  {env : Engine.RelationEnv} {base : BasePremiseEvaluator}

/-- Restrict all labels written directly in a rule or requested by
a premise to public symbols or labels required by that very match. -/
def ruleCheck (pub : List String) (r : RewriteRule) : Bool :=
  (labels r.right ++ r.premises.flatMap premiseLabels).all
    (fun c => (pub ++ labels r.left).contains c)

def checkLanguage (pub : List String) (l : LanguageDef.Source) : Bool :=
  l.terms.all (covers pub) && l.equations.all (balanced pub) &&
    l.rewrites.all (ruleCheck pub)

private theorem more_rules {r : RewriteRule} (more : pub ⊆ allowed)
    (accepted : Declared.accepts pub r) : Declared.accepts allowed r := by
  obtain ⟨spec, given, admitted, uses⟩ := Declared.accepts_iff.mp accepted
  exact Declared.accepts_iff.mpr ⟨spec, given, admitted, fun row h =>
    (uses row h).mono (fun _ x => more x)⟩

theorem balanced_more {e : Syntax.Equation} (more : pub ⊆ allowed)
    (ok : balanced pub e) : balanced allowed e := by
  simp only [balanced, Bool.and_eq_true, Bool.or_eq_true,
    checkConstructorsIn_eq_true_iff] at ok ⊢
  obtain ⟨⟨⟨⟨⟨empty,decl⟩,left⟩,right⟩,forward⟩,back⟩ := ok
  exact ⟨⟨⟨⟨⟨empty, decl.imp_right (fun h => ⟨more_rules more h.1, more_rules more h.2⟩)⟩,
    left.mono (fun _ h => more h)⟩, right.mono (fun _ h => more h)⟩, forward⟩, back⟩

theorem conversion_iff (ok : checkLanguage pub l) (more : pub ⊆ allowed)
    (eq : EquationEquiv base l s t) :
    labels s ⊆ allowed ↔ labels t ⊆ allowed := by
  simp only [checkLanguage, Bool.and_eq_true, List.all_eq_true] at ok
  have ops : includesCarriers (· ∈ allowed) l := by
    intro r hr alg eq
    have old : r.label ∈ pub ∧ ∀ u, alg.unit = some u → u ∈ pub := by
      simpa [covers,eq,Option.all_eq_true] using ok.1.1 r hr
    exact ⟨more old.1, fun _ h => more (old.2 _ h)⟩
  have laws : l.equations.all (balanced allowed) := List.all_eq_true.mpr fun e he =>
    balanced_more more (ok.1.2 e he)
  rw [← Alphabet.term, ← Alphabet.term]
  exact conversion ops (preserves laws) eq

/-- External data may introduce retained labels. Its other constructors
must already occur in the supplied arguments. -/
def Replies (env : Engine.RelationEnv) (keep : List String) : Prop :=
  ∀ relation arguments tuple, tuple ∈ env.tuples relation arguments →
    labelsList tuple ⊆ keep ++ labelsList arguments

/-- The nonrecursive premise boundary. -/
def Confined (base : BasePremiseEvaluator) (l : LanguageDef.Source) (allowed : List String) : Prop :=
  ∀ bs p result, result ∈ base l bs p → bindingLabels bs ⊆ allowed →
    premiseLabels p ⊆ allowed → bindingLabels result ⊆ allowed

theorem replies_confined (ok : Replies env keep) (retained : keep ⊆ allowed) :
    Confined (engineBasePremises env) l allowed := by
  intro bs p result hit initial arguments
  cases p with
  | congruence _ _ => simp [engineBasePremises] at hit
  | scopedStep _ => simp [engineBasePremises,Engine.premiseStepWithEnv] at hit
  | freshness condition =>
    have kept : result = bs := Engine.premiseStepWithEnv_freshness_mem
      (relEnv := env) (lang := l) (fc := condition) hit
    exact kept.symm ▸ initial
  | forAll _ _ _ =>
    simp only [engineBasePremises,Engine.premiseStepWithEnv] at hit
    exact (Engine.mem_forAllStep_iff.mp hit).1.symm ▸ initial
  | relationQuery relation xs =>
    obtain ⟨tuple, member, contains⟩ := bindingLabels_relationQueryStep env l bs relation xs hit
    have inputs : labelsList (xs.map (applyBindings bs)) ⊆ allowed := by
      intro c hc
      exact (List.mem_append.mp (labelsList_applyBindings _ _ hc)).elim
        (fun h => arguments h) (fun h => initial h)
    intro c hc
    rcases List.mem_append.mp (contains hc) with old | given
    · exact initial old
    rcases List.mem_append.mp member with builtin | external
    · exact inputs (labelsList_builtinRelationTuples l relation _ builtin given)
    · exact (List.mem_append.mp (ok _ _ _ external given)).elim
        (fun h => retained h) (fun h => inputs h)

/-- The child-step induction hypothesis is needed only for a congruence
or a scoped root premise. Quantified bodies do not export bindings. -/
theorem premise_result {depth : ℕ} (services : Confined base l allowed)
    (child : ∀ {s t}, StepAt base l depth s t → labels s ⊆ allowed → labels t ⊆ allowed)
    {bs result : Bindings} {p : Premise} (used : PremiseAt base l depth bs p result)
    (initial : bindingLabels bs ⊆ allowed) (premiseText : premiseLabels p ⊆ allowed) :
    bindingLabels result ⊆ allowed := by
  cases used with
  | freshness member | relationQuery member => exact services _ _ _ member initial premiseText
  | forAll => exact initial
  | congruence step hit merged | scopedRoot _ step hit merged =>
    have within := child step (fun _ h =>
      (List.mem_append.mp (labels_applyBindings _ _ h)).elim
        (fun hs => premiseText (List.mem_append_left _ hs)) (fun hb => initial hb))
    intro c hc
    exact (List.mem_append.mp (bindingLabels_mergeBindings _ _ merged hc)).elim
      (fun h => initial h) (fun h => within (bindingLabels_matchPattern hit h))

theorem premises_result {depth : ℕ} (services : Confined base l allowed)
    (child : ∀ {s t}, StepAt base l depth s t → labels s ⊆ allowed → labels t ⊆ allowed)
    {bs result : Bindings} {ps : List Premise} (used : PremisesAt base l depth bs ps result)
    (initial : bindingLabels bs ⊆ allowed) (premiseText : ∀ p ∈ ps, premiseLabels p ⊆ allowed) :
    bindingLabels result ⊆ allowed := by
  induction ps generalizing bs with
  | nil => cases used; exact initial
  | cons p ps ih =>
    cases used with
    | cons h t =>
      exact ih t (premise_result services child h initial (premiseText _ List.mem_cons_self))
        (fun q hq => premiseText _ (List.mem_cons_of_mem _ hq))

theorem stepAt_result (checked : checkLanguage pub l) (more : pub ⊆ allowed)
    (services : Confined base l allowed) {depth : ℕ}
    (used : StepAt base l depth s t) (initial : labels s ⊆ allowed) :
    labels t ⊆ allowed := by
  induction depth generalizing s t with
  | zero => cases used
  | succ depth ih =>
    cases used with
    | @rule _ _ _ r bs final hr hit ps out =>
      rw [ReflectiveCanonical.matchPatternForRule_eq_syntactic] at hit
      have left : labels r.left ⊆ allowed := (Alphabet.term _ _).mp
        (required (matchPattern_sound hit) ((Alphabet.term _ _).mpr initial))
      have safe := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 r hr
      have good : labels r.right ++ r.premises.flatMap premiseLabels ⊆ allowed := by
        intro c hc
        have inText := List.contains_iff_mem.mp (List.all_eq_true.mp safe c hc)
        exact (List.mem_append.mp inText).elim (fun h => more h) (fun h => left h)
      have values := premises_result services (fun step => ih step) ps
        (fun _ h => initial (bindingLabels_matchPattern hit h))
        (fun p hp _ h => good (List.mem_append_right _ (List.mem_flatMap.mpr ⟨p,hp,h⟩)))
      subst t
      rw [ReflectiveSubstitution.applyBindingsForRule_eq_syntactic]
      intro c hc
      exact (List.mem_append.mp (labels_applyRuleBindings r final hc)).elim
        (fun h => good (List.mem_append_left _ h)) (fun h => values h)

theorem step_result (checked : checkLanguage pub l) (more : pub ⊆ allowed)
    (services : Confined base l allowed) (used : StepModuloEquations base l s t)
    (initial : labels s ⊆ allowed) : labels t ⊆ allowed := by
  obtain ⟨x, y, before, ⟨depth, step⟩, after⟩ := used
  exact (conversion_iff checked more after).mp
    (stepAt_result checked more services step ((conversion_iff checked more before).mp initial))

/-- The only possible sources of a label after any finite run. -/
theorem no_manufacture (checked : checkLanguage pub l) (services : Replies env keep)
    (run : Relation.ReflTransGen (StepModuloEquations (engineBasePremises env) l) s t) :
    labels t ⊆ pub ++ keep ++ labels s := by
  induction run with
  | refl => exact fun _ h => List.mem_append_right _ h
  | tail _ step ih =>
    exact step_result checked (fun _ h => List.mem_append_left _ (List.mem_append_left _ h))
      (replies_confined services (fun _ h => List.mem_append_left _ (List.mem_append_right _ h))) step ih

#print axioms conversion_iff
#print axioms replies_confined
#print axioms stepAt_result
#print axioms no_manufacture


/-- Permit a different service environment at every step. The new
reserve contains the old one and bounds replies of that step. -/
def WithIssues (l : LanguageDef.Source) (x y : Pattern × List String) : Prop :=
  x.2 ⊆ y.2 ∧ ∃ env, Replies env y.2 ∧ StepModuloEquations (engineBasePremises env) l x.1 y.1

theorem protected_run (checked : checkLanguage pub l) {x y : Pattern × List String}
    (run : Relation.ReflTransGen (WithIssues l) x y) :
    labels y.1 ⊆ pub ++ y.2 ++ labels x.1 := by
  induction run with
  | refl => exact fun _ h => List.mem_append_right _ h
  | @tail z y _ step ih =>
    obtain ⟨retained, env, bounds, used⟩ := step
    refine step_result checked (fun _ h => List.mem_append_left _ (List.mem_append_left _ h))
      (replies_confined bounds (fun _ h => List.mem_append_left _ (List.mem_append_right _ h))) used ?_
    intro c previous
    rcases List.mem_append.mp (ih previous) with supplied | initial
    · exact List.mem_append_left _ ((List.mem_append.mp supplied).elim
        (fun h => List.mem_append_left _ h) (fun h => List.mem_append_right _ (retained h)))
    · exact List.mem_append_right _ initial

namespace Controls

open Mettapedia.GSLT.Compilation.Correctness.RedexSupport.Examples
open Engine (RelationEnv)

def atom : Pattern := .apply "Private7" []
def publicLabels := ["Zero", "Delay", "Done", "Other"]
def openRule : RewriteRule :=
  ⟨"Open", [("x", .base "Term")], [], delay (.fvar "x"), .fvar "x", none⟩
def dataLanguage : LanguageDef.Source :=
  {language with terms := constant "Private7" :: language.terms, rewrites := [openRule, inner]}

theorem accepted : checkLanguage publicLabels dataLanguage = true := by decide +kernel

/-- Transmitting an atom already in the redex is permitted. -/
theorem carries : StepModuloEquations (engineBasePremises .empty) dataLanguage (delay atom) atom := by
  apply step_to_stepModuloEquations
  exact ⟨1, .rule (rule := openRule) (initialBindings := [("x", atom)])
    (by exact .head _) (by decide +kernel) (.nil _) (by decide +kernel)⟩

theorem cannot_make :
    ¬ Relation.ReflTransGen (StepModuloEquations (engineBasePremises .empty) dataLanguage)
      (delay zero) atom := by
  intro run
  have none : Replies .empty [] := by intro _ _ _ h; cases h
  have bad := no_manufacture accepted none run (show "Private7" ∈ labels atom from List.mem_cons_self)
  exact (by decide +kernel : "Private7" ∉ publicLabels ++ [] ++ labels (delay zero)) bad

def erased : Syntax.Equation :=
  ⟨"Erase",[("x",.base "Term")],[],delay (.fvar "x"),zero,none⟩

def erasingLanguage : LanguageDef.Source := {dataLanguage with equations := [erased]}

theorem rejected : checkLanguage publicLabels erasingLanguage = false := by decide +kernel

/-- The equation in the reverse direction can introduce a private
atom even though the equation text contains no such literal. -/
theorem erasing_leaks : StepModuloEquations (engineBasePremises .empty) erasingLanguage zero atom := by
  have edge : EquationContextStep (engineBasePremises .empty) erasingLanguage (delay atom) zero := by
    refine EquationContextStep.inContext .hole (redex := delay atom) (contractum := zero)
      (.inl ⟨0, .forward (equation := erased) (initialBindings := [("x", atom)]) (by exact .head _)
        rfl (by decide +kernel) (.nil _) (by decide +kernel) (by decide +kernel)⟩)
  exact ⟨delay atom, atom, .symm _ _ (.rel _ _ edge), ⟨1, .rule (rule := openRule)
    (initialBindings := [("x", atom)]) (by exact .head _) (by decide +kernel) (.nil _)
    (by decide +kernel)⟩, .refl _⟩

def forgedRule : RewriteRule := ⟨"Invent", [], [], zero, atom, none⟩

theorem literal_rejected : ruleCheck publicLabels forgedRule = false ∧
    ruleCheck publicLabels {forgedRule with left := delay atom} = true := by decide +kernel


def lookup : RewriteRule :=
  ⟨"Lookup", [("x", .base "Term")], [.relationQuery "Lookup" [.fvar "x"]],
    zero, .fvar "x", none⟩

def serviceLanguage : LanguageDef.Source := {dataLanguage with rewrites := [lookup]}

def freshReply : RelationEnv := ⟨fun _ _ => [[atom]]⟩

/-- An external producer of a private label can pass all the checks
on the authored text. Its channel needs a separate issuance contract. -/
theorem service_boundary :
    checkLanguage publicLabels serviceLanguage = true ∧
    StepModuloEquations (engineBasePremises freshReply) serviceLanguage zero atom ∧
    ¬ Replies freshReply [] ∧ Replies freshReply ["Private7"] := by
  refine ⟨by decide +kernel, step_to_stepModuloEquations ?_, ?_, ?_⟩
  · exact ⟨1, .rule (rule := lookup) (initialBindings := []) (finalBindings := [("x",atom)])
      (by exact .head _) (by decide +kernel)
      (.cons (.relationQuery (by decide +kernel)) (.nil _)) (by decide +kernel)⟩
  · intro contract
    exact List.not_mem_nil (contract "Lookup" [] [atom] List.mem_cons_self
      (show "Private7" ∈ labelsList [atom] from List.mem_cons_self))
  · intro _ _ tuple h
    obtain rfl : tuple = [atom] := List.mem_singleton.mp h
    exact fun _ h => List.mem_append_left _ h

end Controls

#print axioms Controls.service_boundary
#print axioms protected_run
#print axioms Controls.carries
#print axioms Controls.cannot_make
#print axioms Controls.erasing_leaks
#print axioms Controls.literal_rejected

end ProtectedConstructors

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep
