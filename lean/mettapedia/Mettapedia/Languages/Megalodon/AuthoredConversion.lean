module

public import Mettapedia.GSLT.Compilation.EvaluationComparison
public import Mettapedia.GSLT.Control.PairedComparisonStore
public import Mettapedia.Languages.Megalodon.AuthoredTerms
public import Mettapedia.Languages.Megalodon.DerivedComparison

/-!
# Megalodon's conversion, derived from its authored rules

`MegalodonConversion.module` states Megalodon's terms, the two betas with the strategy that computes a weak head, and the
two etas and the unfolding of a name. `GSLT.Compilation.EvaluationComparison` derives from such a module a comparison of
two terms. Here that comparison is shown to decide Megalodon's conversion.

* `Reads S` says what a theory must have been read as: the fields of the constructors, the two betas, the strategy's
  local words and values, the two etas, the table of definitions, and the order of unfolding. The module itself is read
  so (`authored_reads`, in `AuthoredTheory`).
* **The derived comparison is the comparison of the kernel's terms** (`decides_written`): for every theory that reads so,
  it gives on the written terms every answer, yes or no, that `DerivedComparison.language` gives on the terms.
* **So it decides conversion** (`accepts_iff`, `accepts_prop_iff`): on terms of one type and on propositions, over closed
  acyclic definitions, it always answers, and answers yes exactly on the convertible pairs.
* **So does its program on a growing store** (`store_accepts_iff`, `store_accepts_prop_iff`), whatever order the rules
  fire in.
* **What it accepts, it proves** (`accepted_proof`): a yes after `n` questions has a tier-0 proof of at most `6 * n + 1`
  nodes.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Megalodon.AuthoredConversion

open Mettapedia.GSLT.Compilation
open Mettapedia.GSLT.Control.Comparison
open Mettapedia.GSLT.Control.LocalStrategy (Item Word)
open Mettapedia.GSLT.Control.AuthoredEvaluation (Order)
open Mettapedia.GSLT.Control.AuthoredEvaluation.Named (parameters)
open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open EvaluationComparison (Theory Field Slot split join namedFields)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.SchemaElaboration (sourceHeight)
open Mettapedia.Languages.Megalodon.RuleModuleBindings (UNat Name Tp Tm)
open Mettapedia.Languages.Megalodon.RuleModuleLazyConv
open Mettapedia.Languages.Megalodon.KernelExactAdmission
open Mettapedia.Languages.Megalodon.PlainConversion
open Mettapedia.Languages.Megalodon.ConversionEvidence
open Mettapedia.Logic.TierZero (Node Kid check)
open Mettapedia.Logic.TierZero.ComputedConversion (conversion)
open DerivedComparison AuthoredTerms

/-! ## What a theory is read as -/

/-- The fields of the constructors that can compute or be compared part by part. -/
def constructors : List (String × List (String × Field)) :=
  [("App", [("function", .term), ("argument", .term)]), ("TypeApp", [("function", .term), ("argument", .fixed)]),
    ("Lam", [("domain", .fixed), ("body", .body)]), ("TypeLam", [("body", .body)]),
    ("Imp", [("left", .term), ("right", .term)]), ("All", [("domain", .fixed), ("body", .body)]),
    ("TypeAll", [("body", .body)])]

/-- The local words of a weak head: an application evaluates its function first, and any other term only tries its
root. -/
def words : List (String × Word) :=
  [("Prop", [.root]), ("Base", [.root]), ("Arr", [.root]), ("Forall", [.root]), ("Named", [.root]), ("Prim", [.root]),
    ("App", [.field "function" none, .root]), ("Lam", [.root]), ("Imp", [.root]), ("All", [.root]),
    ("TypeApp", [.field "function" none, .root]), ("TypeLam", [.root]), ("TypeAll", [.root])]

/-- The values: what a weak head can be besides a head under its arguments. -/
def values : EvaluationStructuralValues.Code :=
  ⟨[⟨"Lam", []⟩, ⟨"TypeLam", []⟩, ⟨"Imp", []⟩, ⟨"All", []⟩, ⟨"TypeAll", []⟩], []⟩

/-- The left side of the beta of terms. -/
def betaLeft : Pattern :=
  .apply "App" [.apply "Lam" [.fvar "domain", .lambda none (.fvar "body")], .fvar "argument"]

/-- The left side of the beta of types. -/
def typeBetaLeft : Pattern := .apply "TypeApp" [.apply "TypeLam" [.lambda none (.fvar "body")], .fvar "argument"]

/-- The right side of both. -/
def betaRight : Pattern := .subst (.fvar "body") (.fvar "argument")

/-- The eta of terms: its two sides and its condition. -/
def eta : Pattern × Pattern × List Premise :=
  (.apply "Lam" [.fvar "domain", .lambda (some "x") (.apply "App" [.fvar "f", .bvar 0])], .fvar "f",
    [.freshness ⟨"x", .fvar "f"⟩])

/-- The eta of types. -/
def typeEta : Pattern × Pattern × List Premise :=
  (.apply "TypeLam" [.lambda (some "a") (.apply "TypeApp" [.fvar "f", .bvar 0])], .fvar "f",
    [.freshness ⟨"a", .fvar "f"⟩])

/-- The fields of a constructor, each with whether it is a plain one. -/
def plainFields (l : LanguageDef.Source) (c : String) : Option (List (String × Bool)) :=
  (parameters l c).toOption.map fun ps => ps.map fun q => (q.bodyName, match q with | .simple .. => true | _ => false)

/-- **What a theory must have been read as.** -/
structure Reads (S : Theory) : Prop where
  /-- The fields of the constructors. -/
  fields : ∀ c ∈ constructors, namedFields S.extension c.1 = c.2
  /-- The local words of the strategy, and its values. -/
  strategy : (S.program.catalogue.lookup S.mode).map (fun d => (d.rows, d.values)) = some (words, some values)
  /-- The field that the strategy visits is the first one. -/
  function : ∀ c ∈ ["App", "TypeApp"],
    plainFields S.program.presentation c = some [("function", true), ("argument", true)]
  /-- The rewrites: the two betas. -/
  rewrites : S.program.presentation.rewrites.map (fun r => (r.left, r.right, r.premises)) =
    [(betaLeft, betaRight, []), (typeBetaLeft, betaRight, [])]
  /-- Their variables stand for the subterms they match. -/
  plain : ∀ r ∈ S.program.presentation.rewrites, leftByCapture r = true ∧ readsByCapture r = true
  /-- The equations: the two etas. -/
  equations : S.extension.equations.map (fun e => (e.left, e.right, e.premises)) = [eta, typeEta]
  /-- The unfolding of a name asks the definitions. -/
  tables : S.extension.rewrites.filterMap EvaluationComparison.table? = [("Named", "defined")]
  /-- Of two defined names, the one declared later unfolds first. -/
  first : S.first = .later

instance (S : Theory) : Decidable (Reads S) :=
  have : Decidable ((S.program.catalogue.lookup S.mode).map (fun d => (d.rows, d.values)) =
      some (words, some values) ∧ ∀ c ∈ ["App", "TypeApp"],
        plainFields S.program.presentation c = some [("function", true), ("argument", true)]) := inferInstance
  have : Decidable (S.program.presentation.rewrites.map (fun r => (r.left, r.right, r.premises)) =
      [(betaLeft, betaRight, []), (typeBetaLeft, betaRight, [])] ∧
        ∀ r ∈ S.program.presentation.rewrites, leftByCapture r = true ∧ readsByCapture r = true) := inferInstance
  decidable_of_iff ((∀ c ∈ constructors, namedFields S.extension c.1 = c.2) ∧ (_ ∧ _) ∧ (_ ∧ _) ∧
      S.extension.equations.map (fun e => (e.left, e.right, e.premises)) = [eta, typeEta] ∧
      S.extension.rewrites.filterMap EvaluationComparison.table? = [("Named", "defined")] ∧ S.first = .later)
    ⟨fun ⟨a, ⟨b, c⟩, ⟨d, e⟩, f, g, h⟩ => ⟨a, b, c, d, e, f, g, h⟩,
      fun r => ⟨r.1, ⟨r.2, r.3⟩, ⟨r.4, r.5⟩, r.6, r.7, r.8⟩⟩

variable {S : Theory}

namespace Reads

/-! ## Where the rules fire -/

theorem word_eq (reads : Reads S) (c : String) (args : List Pattern) :
    S.program.interface.word S.mode (.apply c args) = (words.lookup c).getD [.root] := by
  obtain ⟨d, found, eq⟩ := Option.map_eq_some_iff.mp reads.strategy
  simp [EvaluationLocalWords.Program.interface, EvaluationLocalWords.Strategies.interface,
    EvaluationLocalWords.Strategies.word, EvaluationLocalWords.Program.strategies, found, (Prod.mk.inj eq).1]

theorem word (reads : Reads S) {c : String} {word : Word} (listed : words.lookup c = some word) (args : List Pattern) :
    S.program.interface.word S.mode (.apply c args) = word := by
  rw [reads.word_eq, listed, Option.getD_some]

theorem accepts (reads : Reads S) (t : Pattern) : S.program.interface.accepts S.mode t =
    Mettapedia.GSLT.Control.StructuralValues.recognizes (V := Mettapedia.GSLT.Control.TermView.ofPattern)
      AuthoredConversion.values.fields t := by
  obtain ⟨d, found, eq⟩ := Option.map_eq_some_iff.mp reads.strategy
  simp [EvaluationLocalWords.Program.interface, EvaluationLocalWords.Strategies.interface,
    EvaluationLocalWords.Program.strategies, found, (Prod.mk.inj eq).2]

theorem accepts_value (reads : Reads S) {c : String} (listed : c ∈ ["Lam", "TypeLam", "Imp", "All", "TypeAll"])
    (args : List Pattern) : S.program.interface.accepts S.mode (.apply c args) = true := by
  rw [reads.accepts, Mettapedia.GSLT.Control.StructuralValues.recognizes]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl <;>
    simp [AuthoredConversion.values, EvaluationStructuralValues.Code.fields]

theorem accepts_other (reads : Reads S) {c : String} (listed : c ∈ ["App", "TypeApp", "Named", "Prim"])
    (args : List Pattern) : S.program.interface.accepts S.mode (.apply c args) = false := by
  rw [reads.accepts, Mettapedia.GSLT.Control.StructuralValues.recognizes]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl <;>
    simp [AuthoredConversion.values, EvaluationStructuralValues.Code.fields]

theorem accepts_variable (reads : Reads S) (i : ℕ) : S.program.interface.accepts S.mode (.bvar i) = false := by
  rw [reads.accepts, Mettapedia.GSLT.Control.StructuralValues.recognizes]

/-- What a premise-free rule gives at the root. -/
def fired (i : ℕ) (left : Pattern) (t : Pattern) : List (Witness × Pattern) :=
  (matchPattern left t).map fun b => (.rule i b [], applyBindingsScoped (captureSitesOf left []) b 0 betaRight)

theorem fire_eq {r : RewriteRule} {left : Pattern} (sides : (r.left, r.right, r.premises) = (left, betaRight, []))
    (plain : leftByCapture r = true ∧ readsByCapture r = true) (i : ℕ) (call : Pattern → EvaluationPremiseMachine.Answers) (t : Pattern) :
    (EvaluationPremiseMachine.Clause.mk r []).fire i call t = fired i left t := by
  simp only [Prod.mk.injEq] at sides
  obtain ⟨rfl, right, premises⟩ := sides
  obtain ⟨byCapture, reads⟩ := plain
  simp only [EvaluationPremiseMachine.Clause.fire, matchRule_eq_matchPattern byCapture, EvaluationPremiseMachine.resume,
    List.filterMap_cons, List.filterMap_nil, ruleReduct?_of_readsByCapture reads, Option.map_some, right, captureSites,
    premises, fired, List.map_eq_flatMap]

/-- **What fires at the root**: the two betas. -/
theorem roots (reads : Reads S) (t : Pattern) :
    S.program.interface.roots t = fired 0 betaLeft t ++ fired 1 typeBetaLeft t := by
  obtain ⟨r₁, r₂, rules⟩ : ∃ r₁ r₂, S.program.presentation.rewrites = [r₁, r₂] := by
    have := congrArg List.length reads.rewrites
    simp only [List.length_map, List.length_cons, List.length_nil] at this
    exact List.length_eq_two.mp this
  have sides := reads.rewrites
  have plain := reads.plain
  rw [rules] at sides plain
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at sides
  have first := plain r₁ (by simp)
  have second := plain r₂ (by simp)
  have none₁ : r₁.premises = [] := (Prod.mk.inj (Prod.mk.inj sides.1).2).2
  have none₂ : r₂.premises = [] := (Prod.mk.inj (Prod.mk.inj sides.2).2).2
  have admitted : EvaluationPremiseMachine.Admitted S.program.presentation := by
    intro r present
    rw [rules] at present
    simp only [List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl
    · simp [EvaluationPremiseMachine.requests?, none₁]
    · simp [EvaluationPremiseMachine.requests?, none₂]
  change S.program.source.roots.run t = _
  rw [EvaluationLocalWords.RootScan.run_eq_ordinary _ admitted]
  unfold EvaluationPremiseMachine.run
  have depth : 0 < sourceHeight t := by cases t <;> simp [sourceHeight]
  cases fuel : sourceHeight t with
  | zero => omega
  | succ k =>
      simp [EvaluationPremiseMachine.runAt, EvaluationPremiseMachine.scan, EvaluationPremiseMachine.table, rules,
        EvaluationPremiseMachine.row?, EvaluationPremiseMachine.requests?, none₁, none₂, List.range_succ,
        fire_eq sides.1 first, fire_eq sides.2 second]

/-! ## What an evaluation does next -/

theorem fields_eq (reads : Reads S) {c : String} {fs : List (String × Field)} (listed : (c, fs) ∈ constructors) :
    S.fields c = fs.map Prod.snd := by
  rw [Theory.fields, reads.fields _ listed]

theorem partNames_eq (reads : Reads S) {c : String} {fs : List (String × Field)} (listed : (c, fs) ∈ constructors) :
    S.partNames c = (fs.filter fun field => field.2 ≠ .fixed).map Prod.fst := by
  rw [Theory.partNames, reads.fields _ listed]

theorem offer_root (t : Pattern) : S.offer t [.root] =
    ((S.program.interface.roots t).head?.map Prod.snd).elim .finished fun u => .go u [] := by
  simp only [Theory.offer]
  cases S.program.interface.roots t <;> rfl

end Reads

/-- The frame of an application to a term. -/
def appKey : EvaluationComparison.Key := ⟨"App", [.part none, .part none], some (0, [.root])⟩

/-- The frame of an application to a type. -/
def typeAppKey (a : Pattern) : EvaluationComparison.Key := ⟨"TypeApp", [.part none, .fixed a], some (0, [.root])⟩

/-! ## Terms at a place -/

/-- The places of the variables of the two sorts. -/
structure Places where
  /-- Those of terms. -/
  terms : ℕ → ℕ
  /-- Those of types. -/
  types : ℕ → ℕ
  /-- Different variables stand at different places. -/
  terms_injective : Function.Injective terms
  /-- So do type variables. -/
  types_injective : Function.Injective types

/-- Under a binder of a term variable. -/
def Places.underTerm (w : Places) : Places :=
  ⟨under w.terms, past w.types, under_injective w.terms_injective, past_injective w.types_injective⟩

/-- Under a binder of a type variable. -/
def Places.underType (w : Places) : Places :=
  ⟨past w.terms, under w.types, past_injective w.terms_injective, under_injective w.types_injective⟩

variable (s : Spelling)

/-- **A term as the module writes it**, at given places of its variables. -/
abbrev Places.write (w : Places) (t : Tm) : Pattern := termOf s w.terms w.types t

/-- A term whose type binders capture no term variable, as it is written. -/
def Term (w : Places) (t : Tm) (t' : Pattern) : Prop := tmBindClosed t = true ∧ t' = w.write s t

/-- The values. -/
inductive Value (w : Places) : Frame Tm DerivedComparison.Key → Frame Pattern EvaluationComparison.Key → Prop
  /-- An abstraction over terms. -/
  | lam {a : Tp} {b : Tm} : tmBindClosed b = true → Value w (.lam a, [b])
      (⟨"Lam", [.fixed (typeOf s w.types a), .part (some none)], none⟩, [w.underTerm.write s b])
  /-- An abstraction over types. -/
  | typeLam {b : Tm} : tmBindClosed b = true → Value w (.typeLam, [b])
      (⟨"TypeLam", [.part (some none)], none⟩, [w.underType.write s b])
  /-- An implication. -/
  | imp {p q : Tm} : tmBindClosed p = true → tmBindClosed q = true → Value w (.imp, [p, q])
      (⟨"Imp", [.part none, .part none], none⟩, [w.write s p, w.write s q])
  /-- A quantification over terms. -/
  | all {a : Tp} {b : Tm} : tmBindClosed b = true → Value w (.all a, [b])
      (⟨"All", [.fixed (typeOf s w.types a), .part (some none)], none⟩, [w.underTerm.write s b])
  /-- A quantification over types. -/
  | typeAll {b : Tm} : tmBindClosed b = true → Value w (.typeAll, [b])
      (⟨"TypeAll", [.part (some none)], none⟩, [w.underType.write s b])

/-- The frames. -/
inductive Stack (w : Places) : Frame Tm DerivedComparison.Key → Frame Pattern EvaluationComparison.Key → Prop
  /-- An application to a term. -/
  | app {x : Tm} : tmBindClosed x = true → Stack w (.app, [x]) (appKey, [w.write s x])
  /-- An application to a type. -/
  | typeApp {a : Tp} : Stack w (.typeApp a, []) (typeAppKey (typeOf s w.types a), [])

/-- The places of the parts of a value. -/
def inner (w : Places) : DerivedComparison.Key → Places
  | .lam _ | .all _ => w.underTerm
  | .typeLam | .typeAll => w.underType
  | _ => w

variable {s} {w : Places}

theorem Term.mk' {t : Tm} (closed : tmBindClosed t = true) : Term s w t (w.write s t) := ⟨closed, rfl⟩

theorem values_items : Items (Term s) (Value s) inner where
  key {w _ _ _ _ _ _ _ _} first second := by
    cases first <;> cases second <;> simp [(typeOf_injective (s := s) w.types_injective).eq_iff]
  parts item := by
    cases item with
    | imp p q => exact .cons (.mk' p) (.cons (.mk' q) .nil)
    | _ b => exact .cons (.mk' b) .nil

theorem stack_items : Items (Term s) (Stack s) inner where
  key {w _ _ _ _ _ _ _ _} first second := by
    cases first <;> cases second <;>
      simp [appKey, typeAppKey, (typeOf_injective (s := s) w.types_injective).eq_iff]
  parts item := by
    cases item with
    | app x => exact .cons (.mk' x) .nil
    | typeApp => exact .nil

theorem fill_app (t x : Pattern) : EvaluationComparison.fill (appKey, [x]) t = .apply "App" [t, x] := rfl

theorem fill_typeApp (t a : Pattern) : EvaluationComparison.fill (typeAppKey a, []) t = .apply "TypeApp" [t, a] := rfl

/-- A term under frames is written as the pattern under the frames. -/
theorem plug_written {fs : List (Frame Tm DerivedComparison.Key)} {fs' : List (Frame Pattern EvaluationComparison.Key)}
    (frames : List.Forall₂ (Stack s w) fs fs') : ∀ {t : Tm} {t' : Pattern}, Term s w t t' →
      Term s w (DerivedComparison.plug t fs) (EvaluationComparison.plug t' fs') := by
  induction frames with
  | nil => exact id
  | cons first _ ih =>
      rintro t _ ⟨closed, rfl⟩
      cases first with
      | app x => exact ih ⟨by simp [tmBindClosed, closed, x], rfl⟩
      | typeApp => exact ih ⟨by simp [tmBindClosed, closed], rfl⟩

/-! ## The evaluations correspond -/

/-- What is at the root of an application to a term. -/
theorem roots_app (reads : Reads S) (f : Tm) (x : Pattern) :
    ((S.program.interface.roots (.apply "App" [w.write s f, x])).head?.map Prod.snd) =
      match f with
      | .lam _ b => some (Substitution.instantiateBVar x (w.underTerm.write s b))
      | _ => none := by
  rw [reads.roots]
  cases f <;>
    simp [Reads.fired, betaLeft, typeBetaLeft, betaRight, matchPattern, matchArgs, mergeBindings, termOf, captureSitesOf,
      applyBindingsScoped, captureDepth, captureDepthList, Substitution.liftBVars_zero, Places.underTerm]

/-- What is at the root of an application to a type. -/
theorem roots_typeApp (reads : Reads S) (f : Tm) (a : Pattern) :
    ((S.program.interface.roots (.apply "TypeApp" [w.write s f, a])).head?.map Prod.snd) =
      match f with
      | .typeLam b => some (Substitution.instantiateBVar a (w.underType.write s b))
      | _ => none := by
  rw [reads.roots]
  cases f <;>
    simp [Reads.fired, betaLeft, typeBetaLeft, betaRight, matchPattern, matchArgs, mergeBindings, termOf, captureSitesOf,
      applyBindingsScoped, captureDepth, captureDepthList, Substitution.liftBVars_zero, Places.underType]

/-- Nothing is at the root of any other term. -/
theorem roots_other (reads : Reads S) {t : Tm} (other : (∀ f x, t ≠ .app f x) ∧ ∀ f a, t ≠ .typeApp f a) :
    S.program.interface.roots (w.write s t) = [] := by
  rw [reads.roots]
  cases t with
  | app f x => exact absurd rfl (other.1 f x)
  | typeApp f a => exact absurd rfl (other.2 f a)
  | _ => simp [Reads.fired, betaLeft, typeBetaLeft, matchPattern, termOf]

theorem offer_app (reads : Reads S) (f x : Pattern) :
    S.offer (.apply "App" [f, x]) (S.program.interface.word S.mode (.apply "App" [f, x])) = .go f [(appKey, [x])] := by
  have word : S.program.interface.word S.mode (.apply "App" [f, x]) = [.field "function" none, .root] :=
    reads.word rfl _
  have fields : S.fields "App" = [.term, .term] :=
    reads.fields_eq (fs := [("function", .term), ("argument", .term)]) (by simp [constructors])
  have names : S.partNames "App" = ["function", "argument"] := by
    rw [reads.partNames_eq (c := "App") (fs := [("function", .term), ("argument", .term)]) (by simp [constructors])]
    rfl
  simp [word, Theory.offer, Theory.focus, fields, names, split, appKey]

theorem offer_typeApp (reads : Reads S) (f a : Pattern) :
    S.offer (.apply "TypeApp" [f, a]) (S.program.interface.word S.mode (.apply "TypeApp" [f, a])) =
      .go f [(typeAppKey a, [])] := by
  have word : S.program.interface.word S.mode (.apply "TypeApp" [f, a]) = [.field "function" none, .root] :=
    reads.word rfl _
  have fields : S.fields "TypeApp" = [.term, .fixed] :=
    reads.fields_eq (fs := [("function", .term), ("argument", .fixed)]) (by simp [constructors])
  have names : S.partNames "TypeApp" = ["function"] := by
    rw [reads.partNames_eq (c := "TypeApp") (fs := [("function", .term), ("argument", .fixed)]) (by simp [constructors])]
    rfl
  simp [word, Theory.offer, Theory.focus, fields, names, split, typeAppKey]

/-- A term that is no application has nothing to evaluate. -/
theorem offer_other (reads : Reads S) {t : Tm} (other : (∀ f x, t ≠ .app f x) ∧ ∀ f a, t ≠ .typeApp f a) :
    S.offer (w.write s t) (S.program.interface.word S.mode (w.write s t)) = .finished := by
  have word : S.program.interface.word S.mode (w.write s t) = [.root] := by
    cases t with
    | db i => rfl
    | app f x => exact absurd rfl (other.1 f x)
    | typeApp f a => exact absurd rfl (other.2 f a)
    | _ => exact reads.word rfl _
  rw [word, Reads.offer_root, roots_other reads other]
  rfl

/-- A term that is a value goes back to the frame that waits for it. -/
theorem move_value (reads : Reads S) {t : Tm} (other : (∀ f x, t ≠ .app f x) ∧ ∀ f a, t ≠ .typeApp f a)
    (accepted : S.program.interface.accepts S.mode (w.write s t) = true)
    (fs : List (Frame Pattern EvaluationComparison.Key)) : S.move (w.write s t) fs = S.back (w.write s t) fs := by
  simp only [Theory.move, offer_other reads other, accepted, ite_true]

theorem back_app (reads : Reads S) (t : Tm) (x : Pattern) (fs : List (Frame Pattern EvaluationComparison.Key)) :
    S.back (w.write s t) ((appKey, [x]) :: fs) =
      match t with
      | .lam _ b => .inl (Substitution.instantiateBVar x (w.underTerm.write s b), fs)
      | _ => .inr (.stuck (w.write s t) ((appKey, [x]) :: fs)) := by
  simp only [Theory.back, fill_app, show appKey.hole = some (0, [Item.root]) from rfl, Option.elim_some,
    Reads.offer_root, roots_app reads, reads.accepts_other (c := "App") (by simp), Bool.false_eq_true, ite_false]
  cases t <;> simp

theorem back_typeApp (reads : Reads S) (t : Tm) (a : Pattern) (fs : List (Frame Pattern EvaluationComparison.Key)) :
    S.back (w.write s t) ((typeAppKey a, []) :: fs) =
      match t with
      | .typeLam b => .inl (Substitution.instantiateBVar a (w.underType.write s b), fs)
      | _ => .inr (.stuck (w.write s t) ((typeAppKey a, []) :: fs)) := by
  simp only [Theory.back, fill_typeApp, show (typeAppKey a).hole = some (0, [Item.root]) from rfl, Option.elim_some,
    Reads.offer_root, roots_typeApp reads, reads.accepts_other (c := "TypeApp") (by simp), Bool.false_eq_true, ite_false]
  cases t <;> simp

/-- **The evaluations correspond.** -/
theorem move_written (reads : Reads S) {t : Tm} {t' : Pattern} {fs : List (Frame Tm DerivedComparison.Key)}
    {fs' : List (Frame Pattern EvaluationComparison.Key)} (term : Term s w t t') (frames : List.Forall₂ (Stack s w) fs fs') :
    MoveSame (Term s w) (Value s w) (Stack s w) (DerivedComparison.move t fs) (S.move t' fs') := by
  obtain ⟨closed, rfl⟩ := term
  cases t with
  | app f x =>
      simp only [tmBindClosed, Bool.and_eq_true] at closed
      have moved : S.move (w.write s (.app f x)) fs' = .inl (w.write s f, (appKey, [w.write s x]) :: fs') := by
        simp only [Theory.move, termOf, offer_app reads, List.cons_append, List.nil_append]
      rw [moved]
      exact .moved (.mk' closed.1) (.cons (.app closed.2) frames)
  | typeApp f a =>
      have moved : S.move (w.write s (.typeApp f a)) fs' =
          .inl (w.write s f, (typeAppKey (typeOf s w.types a), []) :: fs') := by
        simp only [Theory.move, termOf, offer_typeApp reads, List.cons_append, List.nil_append]
      rw [moved]
      exact .moved (.mk' closed) (.cons .typeApp frames)
  | db i =>
      have moved : S.move (w.write s (.db i)) fs' = .inr (.stuck (w.write s (.db i)) fs') := by
        simp only [Theory.move, offer_other reads (t := .db i) ⟨nofun, nofun⟩]
        simp [termOf, reads.accepts_variable]
      rw [moved]
      exact .ended (.stuck (.mk' closed) frames)
  | named n =>
      have moved : S.move (w.write s (.named n)) fs' = .inr (.stuck (w.write s (.named n)) fs') := by
        simp only [Theory.move, offer_other reads (t := .named n) ⟨nofun, nofun⟩]
        simp [termOf, reads.accepts_other (c := "Named") (by simp)]
      rw [moved]
      exact .ended (.stuck (.mk' closed) frames)
  | prim i =>
      have moved : S.move (w.write s (.prim i)) fs' = .inr (.stuck (w.write s (.prim i)) fs') := by
        simp only [Theory.move, offer_other reads (t := .prim i) ⟨nofun, nofun⟩]
        simp [termOf, reads.accepts_other (c := "Prim") (by simp)]
      rw [moved]
      exact .ended (.stuck (.mk' closed) frames)
  | lam a b =>
      rw [move_value reads (t := .lam a b) ⟨nofun, nofun⟩ (reads.accepts_value (c := "Lam") (by simp) _)]
      cases frames with
      | nil =>
          have fields : S.fields "Lam" = [.fixed, .body] :=
            reads.fields_eq (fs := [("domain", .fixed), ("body", .body)]) (by simp [constructors])
          have ended : S.back (w.write s (.lam a b)) [] = .inr (.value
              ⟨"Lam", [.fixed (typeOf s w.types a), .part (some none)], none⟩ [w.underTerm.write s b]) := by
            simp [Theory.back, termOf, fields, split, Places.underTerm]
          rw [ended]
          exact .ended (.value (.lam closed))
      | cons first rest =>
          cases first with
          | @app x closedX =>
              rw [back_app reads]
              refine .moved ⟨tmBindClosed_inst closedX closed, ?_⟩ rest
              exact instantiate_term closed
          | typeApp =>
              rw [back_typeApp reads]
              exact .ended (.stuck (.mk' closed) (.cons .typeApp rest))
  | typeLam b =>
      rw [move_value reads (t := .typeLam b) ⟨nofun, nofun⟩ (reads.accepts_value (c := "TypeLam") (by simp) _)]
      have inner : tmBindClosed b = true := by
        simp only [tmBindClosed, Bool.and_eq_true] at closed
        exact closed.2
      cases frames with
      | nil =>
          have fields : S.fields "TypeLam" = [.body] :=
            reads.fields_eq (fs := [("body", .body)]) (by simp [constructors])
          have ended : S.back (w.write s (.typeLam b)) [] = .inr (.value
              ⟨"TypeLam", [.part (some none)], none⟩ [w.underType.write s b]) := by
            simp [Theory.back, termOf, fields, split, Places.underType]
          rw [ended]
          exact .ended (.value (.typeLam inner))
      | cons first rest =>
          cases first with
          | app x =>
              rw [back_app reads]
              exact .ended (.stuck (.mk' closed) (.cons (.app x) rest))
          | typeApp =>
              rw [back_typeApp reads]
              refine .moved ⟨by rw [tmBindClosed_tinst]; exact inner, ?_⟩ rest
              exact instantiate_type _ _
  | imp p q =>
      rw [move_value reads (t := .imp p q) ⟨nofun, nofun⟩ (reads.accepts_value (c := "Imp") (by simp) _)]
      cases frames with
      | nil =>
          have fields : S.fields "Imp" = [.term, .term] :=
            reads.fields_eq (fs := [("left", .term), ("right", .term)]) (by simp [constructors])
          have ended : S.back (w.write s (.imp p q)) [] = .inr (.value
              ⟨"Imp", [.part none, .part none], none⟩ [w.write s p, w.write s q]) := by
            simp [Theory.back, termOf, fields, split]
          rw [ended]
          simp only [tmBindClosed, Bool.and_eq_true] at closed
          exact .ended (.value (.imp closed.1 closed.2))
      | cons first rest =>
          cases first with
          | app x =>
              rw [back_app reads]
              exact .ended (.stuck (.mk' closed) (.cons (.app x) rest))
          | typeApp =>
              rw [back_typeApp reads]
              exact .ended (.stuck (.mk' closed) (.cons .typeApp rest))
  | all a b =>
      rw [move_value reads (t := .all a b) ⟨nofun, nofun⟩ (reads.accepts_value (c := "All") (by simp) _)]
      cases frames with
      | nil =>
          have fields : S.fields "All" = [.fixed, .body] :=
            reads.fields_eq (fs := [("domain", .fixed), ("body", .body)]) (by simp [constructors])
          have ended : S.back (w.write s (.all a b)) [] = .inr (.value
              ⟨"All", [.fixed (typeOf s w.types a), .part (some none)], none⟩ [w.underTerm.write s b]) := by
            simp [Theory.back, termOf, fields, split, Places.underTerm]
          rw [ended]
          exact .ended (.value (.all closed))
      | cons first rest =>
          cases first with
          | app x =>
              rw [back_app reads]
              exact .ended (.stuck (.mk' closed) (.cons (.app x) rest))
          | typeApp =>
              rw [back_typeApp reads]
              exact .ended (.stuck (.mk' closed) (.cons .typeApp rest))
  | typeAll b =>
      rw [move_value reads (t := .typeAll b) ⟨nofun, nofun⟩ (reads.accepts_value (c := "TypeAll") (by simp) _)]
      cases frames with
      | nil =>
          have fields : S.fields "TypeAll" = [.body] :=
            reads.fields_eq (fs := [("body", .body)]) (by simp [constructors])
          have ended : S.back (w.write s (.typeAll b)) [] = .inr (.value
              ⟨"TypeAll", [.part (some none)], none⟩ [w.underType.write s b]) := by
            simp [Theory.back, termOf, fields, split, Places.underType]
          rw [ended]
          simp only [tmBindClosed, Bool.and_eq_true] at closed
          exact .ended (.value (.typeAll closed.2))
      | cons first rest =>
          cases first with
          | app x =>
              rw [back_app reads]
              exact .ended (.stuck (.mk' closed) (.cons (.app x) rest))
          | typeApp =>
              rw [back_typeApp reads]
              exact .ended (.stuck (.mk' closed) (.cons .typeApp rest))

/-! ## The etas correspond -/

/-- The two equations, one at a time. -/
theorem equations_eq (reads : Reads S) : ∃ e₁ e₂, S.extension.equations = [e₁, e₂] ∧
    (e₁.left, e₁.right, e₁.premises) = eta ∧ (e₂.left, e₂.right, e₂.premises) = typeEta := by
  obtain ⟨e₁, e₂, both⟩ : ∃ e₁ e₂, S.extension.equations = [e₁, e₂] := by
    have := congrArg List.length reads.equations
    simp only [List.length_map, List.length_cons, List.length_nil] at this
    exact List.length_eq_two.mp this
  have sides := reads.equations
  rw [both] at sides
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at sides
  exact ⟨e₁, e₂, both, sides⟩

/-- **The eta of terms** reads a term as an abstraction. -/
theorem view_lam (reads : Reads S) (a t : Pattern) :
    S.view ⟨"Lam", [.fixed a, .part (some none)], none⟩ t =
      some [.apply "App" [Substitution.liftBVars 0 1 t, .bvar 0]] := by
  obtain ⟨e₁, e₂, both, first, -⟩ := equations_eq reads
  simp only [eta, Prod.mk.injEq] at first
  obtain ⟨left, right, premises⟩ := first
  have fields : S.fields "Lam" = [.fixed, .body] :=
    reads.fields_eq (fs := [("domain", .fixed), ("body", .body)]) (by simp [constructors])
  simp [Theory.view, both, Theory.viewBy, left, right, EvaluationComparison.independent, premises,
    LanguageDef.Source.patternBinderNames, LanguageDef.Source.patternBinderNamesList, Theory.fixedBindings,
    EvaluationComparison.instantiate, Pattern.eraseBinderMetadata, Pattern.eraseBinderMetadataList, applyBindingsScoped,
    captureDepth, captureDepthList, Substitution.liftBVars_zero, fields, split]

/-- **The eta of types** reads a term as an abstraction over types. -/
theorem view_typeLam (reads : Reads S) (t : Pattern) :
    S.view ⟨"TypeLam", [.part (some none)], none⟩ t =
      some [.apply "TypeApp" [Substitution.liftBVars 0 1 t, .bvar 0]] := by
  obtain ⟨e₁, e₂, both, first, second⟩ := equations_eq reads
  simp only [eta, typeEta, Prod.mk.injEq] at first second
  obtain ⟨left₁, right₁, premises₁⟩ := first
  obtain ⟨left, right, premises⟩ := second
  have fields : S.fields "TypeLam" = [.body] := reads.fields_eq (fs := [("body", .body)]) (by simp [constructors])
  simp [Theory.view, both, Theory.viewBy, left₁, right₁, left, right, EvaluationComparison.independent, premises,
    LanguageDef.Source.patternBinderNames, LanguageDef.Source.patternBinderNamesList, Theory.fixedBindings,
    EvaluationComparison.instantiate, Pattern.eraseBinderMetadata, Pattern.eraseBinderMetadataList, applyBindingsScoped,
    captureDepth, captureDepthList, fields, split]

/-- No equation reads a term as a proposition. -/
theorem view_other (reads : Reads S) {k : EvaluationComparison.Key} (other : k.label ∈ ["Imp", "All", "TypeAll"])
    (t : Pattern) : S.view k t = none := by
  obtain ⟨e₁, e₂, both, first, second⟩ := equations_eq reads
  simp only [eta, typeEta, Prod.mk.injEq] at first second
  simp only [List.mem_cons, List.not_mem_nil, or_false] at other
  rcases other with label | label | label <;>
    simp [Theory.view, both, Theory.viewBy, first.1, first.2.1, second.1, second.2.1, label]

/-! ## The definitions correspond -/

/-- The entries of a theory, with their names. -/
def entries : TermTrie → List (Name × TermRanked)
  | .nil => []
  | .node e rank l r => (.nil, ttEntryRankedFn e rank) ::
      ((entries l).map (fun p => (.o p.1, p.2)) ++ (entries r).map fun p => (.i p.1, p.2))

variable (s)

/-- **The atoms of the relation `defined`**: each definition, with its place in the order of declaration. -/
def definitions (tt : TermTrie) : List (ℕ × List Pattern) :=
  (entries tt).filterMap fun p => (unfolding p.2).map fun found => (found.1, [.fvar (s.name p.1), termOf s id id found.2])

variable {s}

theorem findSome?_none {α β : Type*} (l : List α) : l.findSome? (fun _ => (none : Option β)) = none :=
  List.findSome?_eq_none_iff.mpr fun _ _ => rfl

theorem findSome?_filterMap {α β γ : Type*} (f : α → Option β) (g : β → Option γ) (l : List α) :
    (l.filterMap f).findSome? g = l.findSome? fun a => (f a).bind g := by
  induction l with
  | nil => rfl
  | cons a l ih => cases found : f a <;> simp [found, List.findSome?_cons, ih]

theorem entries_find {tt : TermTrie} {n : Name} :
    (entries tt).findSome? (fun p => if p.1 = n then unfolding p.2 else none) = unfolding (ttGetRankedFn tt n) := by
  induction tt generalizing n with
  | nil => rfl
  | node e rank l r ihl ihr =>
      cases n with
      | nil =>
          cases found : unfolding (ttEntryRankedFn e rank) with
          | some c => simp [entries, ttGetRankedFn, found]
          | none => simp [entries, ttGetRankedFn, found, List.findSome?_map, Function.comp_def, findSome?_none]
      | o n => simp [entries, ttGetRankedFn, List.findSome?_map, Function.comp_def, ihl, findSome?_none]
      | i n => simp [entries, ttGetRankedFn, List.findSome?_map, Function.comp_def, ihr, findSome?_none]

theorem definitions_find {tt : TermTrie} {n : Name} :
    (definitions s tt).findSome? (Theory.entry? [.fvar (s.name n)]) =
      (unfolding (ttGetRankedFn tt n)).map fun found => (found.1, termOf s id id found.2) := by
  rw [← entries_find, List.map_findSome?, definitions, findSome?_filterMap]
  congr 1
  funext p
  by_cases same : p.1 = n
  · cases found : unfolding p.2 <;> simp [same, found, Theory.entry?]
  · cases unfolding p.2 <;> simp [same, Theory.entry?, s.name_injective.eq_iff]

theorem waiting_other (reads : Reads S) {c : String} (other : "Named" ≠ c) (args : List Pattern) :
    S.waiting (.apply c args) = none := by
  simp [Theory.waiting, reads.tables, other]

/-- Nothing waits at a term that is no name. -/
theorem waiting_none (reads : Reads S) {t : Tm} (other : ∀ n, t ≠ .named n) : S.waiting (w.write s t) = none := by
  cases t with
  | named n => exact absurd rfl (other n)
  | db i => rfl
  | _ => exact waiting_other reads (by simp) _

/-- **The same unfolding waits** at a name, and nothing elsewhere. -/
theorem waiting_written (reads : Reads S) {tt : TermTrie} (closed : ClosedProtDefs tt)
    (atoms : S.atoms "defined" = definitions s tt) {h : Tm} {h' : Pattern} (head : Term s w h h') :
    Option.Rel (fun c c' => c.1 = c'.1 ∧ Term s w c.2 c'.2) (DerivedComparison.waiting tt h) (S.waiting h') := by
  obtain ⟨-, rfl⟩ := head
  by_cases named : ∃ n, h = .named n
  · obtain ⟨n, rfl⟩ := named
    have found : S.waiting (w.write s (.named n)) =
        (unfolding (ttGetRankedFn tt n)).map fun found => (found.1, termOf s id id found.2) := by
      simp [Theory.waiting, termOf, reads.tables, atoms, definitions_find]
    rw [found, DerivedComparison.waiting]
    cases entry : ttGetRankedFn tt n with
    | defn rank a body =>
        have facts := closed n a body (ttGetRankedFn_def_imp_ttGetFn entry)
        exact .some ⟨rfl, tmBindClosed_of_prot facts.2.2, termOf_closed facts.1 facts.2.1⟩
    | _ => exact .none
  · have other : ∀ n, h ≠ .named n := fun n eq => named ⟨n, eq⟩
    have none : DerivedComparison.waiting tt h = none := by
      cases h <;> first | rfl | exact absurd rfl (other _)
    rw [waiting_none reads other, none]
    exact .none

/-! ## The comparison of the authored theory -/

/-- **The language derived from the module is the language of the kernel's terms**, in the module's notation. -/
theorem written (reads : Reads S) {tt : TermTrie} (closed : ClosedProtDefs tt)
    (atoms : S.atoms "defined" = definitions s tt) :
    Written (language tt) S.language (Term s) (Value s) (Stack s) inner where
  same {w a b _ _} first second := by
    rw [first.2, second.2, (termOf_injective w.terms_injective w.types_injective).eq_iff]
  values := values_items
  frames := stack_items
  move := move_written reads
  view {w k ps k' ps' h h' fs fs'} value head frames := by
    obtain ⟨good, whole⟩ := plug_written frames head
    change Option.Rel _ (DerivedComparison.view k (DerivedComparison.plug h fs))
      (S.view k' (EvaluationComparison.plug h' fs'))
    rw [whole]
    cases value with
    | lam =>
        rw [view_lam reads]
        refine .some (.cons ⟨by simpa [tmBindClosed] using tmBindClosed_shift good, ?_⟩ .nil)
        simp only [termOf, lift_term]
        rfl
    | typeLam =>
        rw [view_typeLam reads]
        refine .some (.cons ⟨by simpa [tmBindClosed] using good, ?_⟩ .nil)
        simp only [termOf, lift_type]
        rfl
    | _ =>
        rw [view_other reads (by simp)]
        exact .none
  waiting := waiting_written reads closed atoms
  yields m n := by simp only [Theory.language, reads.first, EvaluationComparison.First.yields]

/-- **The comparison derived from the module gives every answer of the comparison of the kernel's terms**, and no
other. -/
theorem decides_written (reads : Reads S) {tt : TermTrie} (closed : ClosedProtDefs tt)
    (atoms : S.atoms "defined" = definitions s tt) (w : Places) {a b : Tm} (closedA : tmBindClosed a = true)
    (closedB : tmBindClosed b = true) {r : Bool} :
    S.language.Decides (w.write s a) (w.write s b) r ↔ (language tt).Decides a b r :=
  ((written reads closed atoms).decides (w := w) (Term.mk' closedA) (Term.mk' closedB)).symm

section Typed

variable {env : TermEnv} (reads : Reads S) (atoms : S.atoms "defined" = definitions s env.tt) (typed : WellTypedEnv env)
  (acyclic : DefAcyclic env.tt) (w : Places) {ts : TpList} {a b : Tm} (closedA : tmBindClosed a = true)
  (closedB : tmBindClosed b = true)
include reads atoms typed acyclic closedA closedB

/-- On terms of one type over closed acyclic definitions, the comparison derived from the module answers. -/
theorem answers {ty : Tp} (hasA : TmPlainInfer env ts a ty) (hasB : TmPlainInfer env ts b ty) :
    ∃ r, S.language.Decides (w.write s a) (w.write s b) r := by
  obtain ⟨r, decided⟩ := decided typed acyclic closedA closedB hasA hasB
  exact ⟨r, (decides_written reads typed.closedProtDefs atoms w closedA closedB).mpr decided⟩

/-- **The comparison derived from the module answers yes exactly on the convertible terms**, for two terms of one
type. -/
theorem accepts_iff {ty : Tp} (hasA : TmPlainInfer env ts a ty) (hasB : TmPlainInfer env ts b ty) :
    S.language.Decides (w.write s a) (w.write s b) true ↔
      BetaEtaDeltaConv (defsOfTermTrie env.tt) (erase a) (erase b) :=
  (decides_written reads typed.closedProtDefs atoms w closedA closedB).trans
    (decides_iff typed acyclic closedA closedB hasA hasB)

/-- On propositions over closed acyclic definitions, the comparison derived from the module answers. -/
theorem answers_prop (propA : TmGenProp env ts a) (propB : TmGenProp env ts b) :
    ∃ r, S.language.Decides (w.write s a) (w.write s b) r := by
  obtain ⟨r, decided⟩ := decided_prop typed acyclic closedA closedB propA propB
  exact ⟨r, (decides_written reads typed.closedProtDefs atoms w closedA closedB).mpr decided⟩

/-- **The comparison derived from the module answers yes exactly on the convertible propositions.** -/
theorem accepts_prop_iff (propA : TmGenProp env ts a) (propB : TmGenProp env ts b) :
    S.language.Decides (w.write s a) (w.write s b) true ↔
      BetaEtaDeltaConv (defsOfTermTrie env.tt) (erase a) (erase b) :=
  (decides_written reads typed.closedProtDefs atoms w closedA closedB).trans
    (decides_prop_iff typed acyclic closedA closedB propA propB)

/-- **The growing store of the comparison holds the answer yes exactly for the convertible terms**, whatever order its
rules fire in. -/
theorem store_accepts_iff {ty : Tp} (hasA : TmPlainInfer env ts a ty) (hasB : TmPlainInfer env ts b ty) :
    .answer (w.write s a) (w.write s b) true ∈ store S.language (w.write s a) (w.write s b) ↔
      BetaEtaDeltaConv (defsOfTermTrie env.tt) (erase a) (erase b) :=
  closure_iff.trans (accepts_iff reads atoms typed acyclic w closedA closedB hasA hasB)

/-- The same for propositions. -/
theorem store_accepts_prop_iff (propA : TmGenProp env ts a) (propB : TmGenProp env ts b) :
    .answer (w.write s a) (w.write s b) true ∈ store S.language (w.write s a) (w.write s b) ↔
      BetaEtaDeltaConv (defsOfTermTrie env.tt) (erase a) (erase b) :=
  closure_iff.trans (accepts_prop_iff reads atoms typed acyclic w closedA closedB propA propB)

end Typed

/-- **A yes of the comparison derived from the module has a proof**, typed or not, over closed definitions: after `n`
questions, one of at most `6 * n + 1` nodes that the tier-0 checker accepts. -/
theorem accepted_proof (reads : Reads S) {tt : TermTrie} (closed : ClosedProtDefs tt)
    (atoms : S.atoms "defined" = definitions s tt) (w : Places) {a b : Tm} (closedA : tmBindClosed a = true)
    (closedB : tmBindClosed b = true) {n : ℕ}
    (accepted : S.language.comparison.Gives n (.goto (.terms (w.write s a) (w.write s b))) true) :
    ∃ (proof : List (Node (conversion (megalodonComp (defsOfTermTrie tt))))) (root : Kid),
      check [] proof root (erase a, erase b) = true ∧ proof.length ≤ 6 * n + 1 :=
  DerivedComparison.accepted_proof closed closedA closedB
    (((written reads closed atoms).gives (w := w) (Term.mk' closedA) (Term.mk' closedB)).mpr accepted)

#print axioms decides_written
#print axioms answers
#print axioms accepts_iff
#print axioms answers_prop
#print axioms accepts_prop_iff
#print axioms store_accepts_iff
#print axioms accepted_proof

end Mettapedia.Languages.Megalodon.AuthoredConversion
