module

public import Mettapedia.Validation.Dedukti.KernelPage.Vectors
public meta import Mettapedia.Validation.Dedukti.KernelPage
public import Mettapedia.GSLT.Dedukti.UncheckedSignature
public import Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.RulesOfFiles
import all Init.Data.Repr

/-!
# Rewrite rules on Dedukti's kernel page

`DeduktiRewriteRules.module` states what the kernel is asked about the rewrite rules of three files. Each question has a
derivation by the inferences of the page (`questions_answered`). Two of the files are here, and the third one is in
`RulesWithoutConfluence`.

* The file with vectors has the rules `[y] plus z y --> y` and `[x, y] plus (s x) y --> s (plus x y)`. The kernel
  accepts them (`additions_accepted`). So they keep the types that are only compared (`additions_keep`), and they keep
  the types of the calculus exactly if a variable that does not occur can be left out (`additions_preserve_iff`). Here
  both are so (`additions_preserve`, `strengthens`).
* The kernel also accepts `[x, y] c x y --> y (x d)` for a signature in which `J` is not declared, and this rule does
  not keep types (`accepted_not_kept`). So it is not enough to ask the kernel about the rules of a signature that nobody
  has checked, although computing is confluent there and products are injective.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false

namespace Mettapedia.Validation.Dedukti.KernelPage

open Mettapedia.GSLT
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.Logic.TierZero.Adequacy
open DeduktiComputationSource
open Mettapedia.GSLT.Dedukti (Theory KeepsTypes RuleForm RewriteRule HasTypeUpTo PatternType
  UncheckedSignature.signature confluent_of_orthogonal orthogonal_of_check)
open Mettapedia.Logic.Relation (Confluent)
open Mettapedia.OSLF.Binding hiding instantiate Ctx
open GuardedPremises (Query Facts unit empty supply request)
open CodedDerivations
open SortInstantiation (strictAt strictUnder)
open FamilyFormation (Instances reconstructed derivesWith_closed)
open FamilyFormation.WrittenOut (T noSorts)
open ParametricDecode (Declarations)
open Mettapedia.GSLT.LanguageDef.LFTyping (Ctx)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

namespace RewriteRules

/-! ## The questions -/

section
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricCommands
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.JoinedTheories
#joined_theory "../../../../../../metta/gslt/examples/DeduktiRewriteRules.module" Asked
end

#assembled_block Asked

/-- What the kernel is asked, as inferences. -/
def questions : List (Scheme K ParametricDecode.Rule) :=
  (read_page% Asked.block : Declarations K).rules.drop kernel.rules.length

theorem questions_eq : Asked.language = .ok ⟨families, withRules kernel (kernel.rules ++ questions)⟩ :=
  ParametricDeclarations.language_of_block (by kernel_reflexivity : ParametricDeclarations.assembledBlock []
    Asked.module = .ok Asked.block) (by kernel_reflexivity)

/-- Their names. -/
def questionNames : List String := evaluated% (questions.map (·.body.label))

/-- The questions in numbers. -/
def questionClauses : List InferenceCode := evaluated% ((found (withRules kernel questions)).map (codeProved formers))

theorem questionClauses_eq : (found (withRules kernel questions)).map (codeProved formers) = questionClauses := by
  kernel_reflexivity

/-! ## Their answers -/

namespace Outlines
open Finding

/-- A variable of the rule is an argument. -/
def place : Outline := by_ "SuitsPlace" [by_ "PlaceVariable" [.search 1]]
/-- The constant at the head can have rules. It has two arguments. -/
def twice : Outline := by_ "LooseApplication" [by_ "LooseApplication" [by_ "LooseConstant" [told 0]]]
def both (o : Outline) : Outline := by_ "UnderBoth" [o]
def next (o : Outline) : Outline := by_ "UnderNext" [o]
def has (o : Outline) : Outline := by_ "UnderHas" [o]
/-- What is known of the variables is assumed, and the right side has its type. -/
def last (o : Outline) : Outline :=
  by_ "UnderNothing" [by_ "LastNothing" [by_ "HeldNothing", by_ "ChecksSeen" [o]]]
/-- A variable has the type that is assumed. -/
def known : Outline := by_ "TypeDeclared" [.search 1]
/-- Two types meet, and this follows from it. -/
def meet (parts o : Outline) : Outline := by_ "UnderAre" [by_ "Splits" [itself, itself, parts], o]
/-- They are the same. -/
def alike (o : Outline) : Outline := meet (by_ "PartsNothing") o
/-- The left side is a constant with two arguments. -/
def pattern (constant first second : Outline) : Outline :=
  by_ "PatternApplication" [by_ "PatternApplication" [by_ "PatternConstant" [told 1], constant, first], itself, second]

def zero : Outline := by_ "KeepsVariable" [by_ "KeepsArrow" [twice,
  pattern itself (by_ "SuitsOther" [by_ "PatternConstant" [told 2]]) place,
  next (both (both (next (both (next (alike (next (has (last known)))))))))]]

def successor : Outline := by_ "KeepsVariable" [by_ "KeepsVariable" [by_ "KeepsArrow" [twice,
  pattern itself (by_ "SuitsOther" [by_ "PatternApplication" [by_ "PatternConstant" [told 2], itself, place]]) place,
  next (both (both (next (both (both (next (has (next (alike (next (has (last
    (applied (constant 2) (applied (applied (constant 1) known) known))))))))))))))]]]

/-- The type of `c` is looked at through its definition. -/
def undeclared : Outline := by_ "KeepsVariable" [by_ "KeepsVariable" [by_ "KeepsArrow" [twice,
  pattern (by_ "HeadFires" [told 2, itself]) place place,
  next (both (both (next (has (next (has (last (applied known (applied known (constant 3))))))))))]]]

/-- `o` can have rules, and it has no arguments. -/
def stands : Outline := by_ "KeepsArrow" [by_ "LooseConstant" [told 0], by_ "PatternConstant" [told 1],
  next (last (Finding.twice (constant 2) (constant 3) (constant 4)))]

/-- `tm a`, where the premise with this number declares `tm`. -/
def terms (tm : Nat) (a : Outline) : Outline := by_ "SortedSeen" [applied (constant tm) a]
/-- The type of `lam` and the type of `app`. -/
def abstraction : Outline := product (Finding.known 0) (product (Finding.known 0)
  (product (product (terms 1 known) (terms 1 known)) (terms 1 (Finding.twice (constant 2) known known))))
@[inherit_doc abstraction] def application : Outline := product (Finding.known 0) (product (Finding.known 0)
  (product (terms 1 (Finding.twice (constant 2) known known)) (product (terms 1 known) (terms 1 known))))

/-- One of the two arguments of `tm` is computed. -/
def left (rule : Outline) : Outline :=
  by_ "Same" [itself, itself, arguments (by_ "Same" [by_ "HeadFires" [rule, itself], itself, by_ "MeetsItself"])]
@[inherit_doc left] def right (rule : Outline) : Outline :=
  by_ "Same" [itself, itself, arguments (by_ "Same" [itself, by_ "HeadFires" [rule, itself], by_ "MeetsItself"])]

/-- The left side of the last rule. The type of `lam c d f` meets the type of the third argument of `app a b`, and since
`tm` and `arr` are injective, `c` is `a` and `d` is `b`. With this `f x` has the type `tm b`. -/
def beta : Outline :=
  let after (steps : List (Outline → Outline)) (o : Outline) : Outline := steps.foldr (fun step o => step o) o
  let further (p : Outline) : Outline := by_ "PatternApplication" [p, itself, place]
  let injective (n : Nat) : Outline := by_ "RigidConstant" [told n]
  let gives : Outline := by_ "Splits" [itself, itself, by_ "PartsLeft" [by_ "PlaceVariable" [.search 1]]]
  let parts (rigid function argument : Outline) : Outline := by_ "PartsApplication" [rigid, rigid, function, argument]
  let same : Outline := by_ "PartsNothing"
  let arrow : Outline := by_ "Splits" [itself, itself,
    parts (by_ "RigidApplication" [injective 5]) (parts (injective 5) same gives) gives]
  let fires (o : Outline) : Outline := by_ "UnderFires" [o]
  let argument : Outline := by_ "ChecksOther" [known, right (.search 1), terms 3 known]
  let result : Outline := by_ "ChecksOther" [by_ "TypeApplication" [by_ "ProductSeen" [known], argument],
    left (.search 1), terms 3 known]
  after (List.replicate 6 fun o => by_ "KeepsVariable" [o]) (by_ "KeepsArrow" [
    after (List.replicate 4 fun o => by_ "LooseApplication" [o]) (by_ "LooseConstant" [told 0]),
    further (by_ "PatternApplication" [further (further (by_ "PatternConstant" [told 1])), itself,
      by_ "SuitsOther" [further (further (further (by_ "PatternConstant" [told 2])))]]),
    after [next, both, both, both, both, next, has, next, has, next, both, both, both, both, next, has, next, has, next,
      has, next] (meet (parts (injective 4) same arrow) (after [both, next, both, both, next, fires, next, fires, next,
        has] (by_ "UnderNothing" [by_ "LastNothing" [by_ "HeldNothing", result]])))])

def identity : Outline := by_ "ChecksOther" [
  applied (Finding.twice (constant 4) (constant 1) (constant 1))
    (by_ "TypeAbstraction" [terms 0 (constant 1), known, terms 0 (constant 1)]),
  right (told 3), terms 0 (constant 2)]

def used : Outline := by_ "ChecksSeen" [by_ "TypeApplication" [by_ "ProductSeen" [
  by_ "TypeApplication" [by_ "ProductSeen" [Finding.twice (constant 7) (constant 3) (constant 2)],
    by_ "ChecksOther" [constant 6, left (told 4), terms 0 (Finding.twice (constant 1) (constant 3) (constant 2))]]],
  by_ "ChecksSeen" [constant 5]]]

def outlines : List (String × Outline) := [("Zero", zero), ("Successor", successor), ("Undeclared", undeclared),
  ("Stands", stands), ("CheckAbstraction", abstraction), ("CheckApplication", application), ("CheckBeta", beta),
  ("Identity", identity), ("Applied", used)]
end Outlines

/-- The derivations that this describes. -/
def answers : List CodedDerivations.Derivation := evaluated%
  ((questionNames.zip questionClauses).map fun (name, c) =>
    ((Outlines.outlines.lookup name).bind (outlined? kernelInferences Finding.guide 40000 c)).getD (.hypothesis 0))

theorem answers_pass : allDerived kernelInferences questionClauses answers = true := by kernel_reflexivity

theorem questions_fit : fits (withRules kernel questions) = true := by kernel_reflexivity

/-- **Every question has a derivation.** -/
theorem questions_answered : ∀ r ∈ found (withRules kernel questions),
    ∃ p, derivesClause (textTable formers (found kernel)) (codeProved formers r) p = true :=
  lemmas_derived (k := kernel) (is := questions) (ks := found kernel) (ls := found (withRules kernel questions))
    kernelInferences_eq questionClauses_eq answers_pass

/-! ## An answer at the terms of a file -/

section
set_option smartUnfolding false
variable {C : GuardedPremises.Interpretation (names (V := Empty))} {Θ : Theory} {static : String → Prop}
local notation "nat'" => (constant "nat" : T (names (V := Empty)) [] expr)

/-- What a file tells about its rules, the page may use. -/
theorem told_used {q : Query Judged (names (V := Empty))} (told : TellsForRules Θ static [] q) :
    AnswersWith kernel C (TellsForRules Θ static) q :=
  ((Instances.holds_sup _ _ _).mp (derivesWith_closed (reconstructed kernel) names C _).2).2 [] q told
    fun _ mem => (List.not_mem_nil mem).elim

theorem constant_told {c : String} {A : LF.Term} (found : Θ.constType c = some A) :
    AnswersWith kernel C (TellsForRules Θ static) ⟨[], [], declares (constant c) (instanceAt noVariables A)⟩ :=
  told_used (.signature (.constant found [] noVariables) (show claimed _ = true by kernel_rfl))

theorem definable_told (c : String) :
    AnswersWith kernel C (TellsForRules Θ static) ⟨[], [], definable (constant c)⟩ := told_used (.definable [] _)

/-- The question with this name. -/
scoped macro "asked% " name:str : term =>
  `((⟨evaluated% (questionNames.idxOf $name), by decide +kernel⟩ :
    Fin (withRules kernel questions).rules.length))

/-- **An answer**, from anything that is told and can be used at every place. The question and its premises are given
for any sort arguments of their operations, and there are none. -/
theorem answer {told : Instances Judged (names (V := Empty))} (stable : told.Stable)
    (i : Fin (withRules kernel questions).rules.length) (σ : Parameter (readAt questions_fit i).names → Ty K Empty)
    (terms : TermsFor (readAt questions_fit i) σ (names (V := Empty)) [])
    (asked : (Parameter [] → Ty K Empty) → J (names (V := Empty)) [])
    (premises : (Parameter [] → Ty K Empty) → List (Query Judged (names (V := Empty))))
    (asks : supply terms.assigned (unit names) (empty names) (strictAt σ (readAt questions_fit i).body.2) =
      asked supplied)
    (needs : (askedBy (readAt questions_fit i)).map (fun p =>
      request terms.assigned (unit names) (empty names) [] (strictUnder σ p)) = premises supplied)
    (given : ∀ q ∈ premises noSorts, AnswersWith kernel C told q) :
    AnswersWith kernel C told ⟨[], [], asked noSorts⟩ :=
  lemma_use kernel_fits questions_fit questions_answered C stable i [] σ terms
    (asks.trans (congrArg asked supplied_eq)) (needs.trans (congrArg premises supplied_eq)) given

/-! ## The rules of the addition -/

/-- The variable with this number on the page. -/
abbrev x₀ {Γ : List (Ty K Empty)} : T (names (V := Empty)) (expr :: Γ) expr := .var .zero
@[inherit_doc x₀] abbrev x₁ : T (names (V := Empty)) [expr, expr] expr := .var (.succ .zero)

/-- `[y] plus z y --> y` -/
def zero : RuleForm := .variable (.arrow (Vectors.plus Vectors.zero (.var 0)) (.var 0))

/-- `[x, y] plus (s x) y --> s (plus x y)` -/
def successor : RuleForm := .variable (.variable
  (.arrow (Vectors.plus (Vectors.succ (.var 1)) (.var 0)) (Vectors.succ (Vectors.plus (.var 1) (.var 0)))))

/-- The first rule on the page. -/
abbrev zeroAt (τ : Parameter [] → Ty K Empty) : T (names (V := Empty)) [] rule :=
  VariableAt τ (ArrowAt τ (Vectors.plusAt τ (constant "z") x₀) x₀)

/-- The second rule on the page. -/
abbrev successorAt (τ : Parameter [] → Ty K Empty) : T (names (V := Empty)) [] rule :=
  VariableAt τ (VariableAt τ
    (ArrowAt τ (Vectors.plusAt τ (Vectors.succAt τ x₁) x₀) (Vectors.succAt τ (Vectors.plusAt τ x₁ x₀))))

theorem zero_accepted (z : Θ.constType "z" = some Vectors.nat)
    (plus : Θ.constType "plus" = some (.pi Vectors.nat (.pi Vectors.nat Vectors.nat))) :
    AcceptedRule C Θ static (.full zero) zero where
  inScope := WrittenRule.wellScoped_full ⟨.app (.app .con .con) (.var (by decide)), .var (by decide)⟩
  closed := ⟨.app (.app .con .con) (.var (by decide)), .var (by decide)⟩
  kept := kernel! answer (C := C) (tellsForRules_stable Θ static) (asked% "Zero") plain
    (kernel! (nat', con "z", con "plus", ()))
    (fun τ => keepsAt τ (zeroAt τ) (NothingAt τ) (NothingAt τ) (zeroAt τ))
    (fun τ => [⟨[], [], definableAt τ (constant "plus")⟩,
      ⟨[], [], declaresAt τ (constant "plus") (PiAt τ nat' (PiAt τ (constant "nat") (constant "nat")))⟩,
      ⟨[], [], declaresAt τ (constant "z") nat'⟩]) (by kernel_rfl) (by kernel_rfl)
    (forall_cons (definable_told "plus") (forall_cons (constant_told plus) (forall_cons (constant_told z) forall_none)))

theorem successor_accepted (s : Θ.constType "s" = some (.pi Vectors.nat Vectors.nat))
    (plus : Θ.constType "plus" = some (.pi Vectors.nat (.pi Vectors.nat Vectors.nat))) :
    AcceptedRule C Θ static (.full successor) successor where
  inScope := WrittenRule.wellScoped_full ⟨.app (.app .con (.app .con (.var (by decide)))) (.var (by decide)),
    .app .con (.app (.app .con (.var (by decide))) (.var (by decide)))⟩
  closed := ⟨.app (.app .con (.app .con (.var (by decide)))) (.var (by decide)),
    .app .con (.app (.app .con (.var (by decide))) (.var (by decide)))⟩
  kept := kernel! answer (C := C) (tellsForRules_stable Θ static) (asked% "Successor") plain
    (kernel! (nat', con "s", con "plus", ()))
    (fun τ => keepsAt τ (successorAt τ) (NothingAt τ) (NothingAt τ) (successorAt τ))
    (fun τ => [⟨[], [], definableAt τ (constant "plus")⟩,
      ⟨[], [], declaresAt τ (constant "plus") (PiAt τ nat' (PiAt τ (constant "nat") (constant "nat")))⟩,
      ⟨[], [], declaresAt τ (constant "s") (PiAt τ nat' (constant "nat"))⟩]) (by kernel_rfl) (by kernel_rfl)
    (forall_cons (definable_told "plus") (forall_cons (constant_told plus) (forall_cons (constant_told s) forall_none)))

/-! ## A rule that does not keep types -/

/-- `[x, y] c x y --> y (x d)` -/
def escapes : RuleForm := .variable (.variable
  (.arrow (.app (.app (.con "c") (.var 1)) (.var 0)) (.app (.var 0) (.app (.var 1) (.con "d")))))

/-- The rule on the page. -/
abbrev escapesAt (τ : Parameter [] → Ty K Empty) : T (names (V := Empty)) [] rule :=
  VariableAt τ (VariableAt τ
    (ArrowAt τ (AppAt τ (AppAt τ (constant "c") x₁) x₀) (AppAt τ x₀ (AppAt τ x₁ (constant "d")))))

theorem escapes_accepted (type : Θ.constType "c" = some (.con "T")) (d : Θ.constType "d" = some (.con "D"))
    (body : Θ.body "T" = some (.pi (.pi (.con "D") (.con "J")) (.pi (.pi (.con "J") (.con "N")) (.con "N")))) :
    AcceptedRule C Θ static (.full escapes) escapes where
  inScope := WrittenRule.wellScoped_full ⟨.app (.app .con (.var (by decide))) (.var (by decide)),
    .app (.var (by decide)) (.app (.var (by decide)) .con)⟩
  closed := ⟨.app (.app .con (.var (by decide))) (.var (by decide)),
    .app (.var (by decide)) (.app (.var (by decide)) .con)⟩
  kept := kernel! answer (C := C) (tellsForRules_stable Θ static) (asked% "Undeclared") plain
    (kernel! (con "D", con "N", con "J", con "T", con "d", con "c", ()))
    (fun τ => keepsAt τ (escapesAt τ) (NothingAt τ) (NothingAt τ) (escapesAt τ))
    (fun τ => [⟨[], [], definableAt τ (constant "c")⟩, ⟨[], [], declaresAt τ (constant "c") (constant "T")⟩,
      ⟨[], [], firesAt τ (constant "T") (PiAt τ (PiAt τ (constant "D") (constant "J"))
        (PiAt τ (PiAt τ (constant "J") (constant "N")) (constant "N")))⟩,
      ⟨[], [], declaresAt τ (constant "d") (constant "D")⟩]) (by kernel_rfl) (by kernel_rfl)
    (forall_cons (definable_told "c") (forall_cons (constant_told type)
      (forall_cons (told_used (.signature (.definition body [] noVariables) (show claimed _ = true by kernel_rfl)))
        (forall_cons (constant_told d) forall_none))))

/-- **A rule that the kernel accepts, and that does not keep types.** Nobody has checked the signature: the constant `J`
is not declared. Computing is confluent there, products are injective, every declared type is a type, and `c` has no
other rules. -/
theorem accepted_not_kept : AcceptedRule C UncheckedSignature.signature static (.full escapes) escapes ∧
    ¬ KeepsTypes LFProfile.standardLF UncheckedSignature.signature escapes.toRule :=
  ⟨escapes_accepted rfl rfl rfl, Dedukti.UncheckedSignature.not_kept⟩

/-! ## The file with vectors -/

open Vectors (additions file signature)

/-- The kernel accepts what the file declares before its theorem. -/
theorem begun : ∃ (C : GuardedPremises.Interpretation (names (V := Empty))) (Θ₀ : Theory) (I : Dedukti.Interpretation),
    Accepts C (file.tail.map Entry.written) file.tail signature Θ₀ I := by
  obtain ⟨C⟩ := exists_interpretation (names (V := Empty))
  exact ⟨C, Vectors.begun⟩

/-- **The kernel accepts the two rules of the file**, each from what stands before them. -/
theorem additions_accepted : AcceptsRules C static file.tail := by
  intro rs before earlier r mem
  have found : rs = additions ∧ before = file.drop 4 := by
    simpa [file, List.suffix_cons_iff] using earlier
  obtain ⟨rfl, rfl⟩ := found
  rcases List.mem_cons.mp mem with rfl | mem
  · exact ⟨_, zero, zero_accepted rfl rfl, rfl⟩
  · obtain rfl := List.mem_singleton.mp mem
    exact ⟨_, successor, successor_accepted rfl rfl, rfl⟩

/-- After every entry computing is confluent. -/
theorem confluent {before : List Entry} (earlier : before <:+ file.tail) :
    Confluent (Dedukti.Step (signatureOf before)) := by
  obtain ⟨_, _, _, accepts⟩ := begun
  have contained := accepts.contains earlier
  refine confluent_of_orthogonal (orthogonal_of_check additions (fun r member =>
    Vectors.rules_covered r (contained.rule r member)) (fun c => ?_) (by decide))
  cases found : (signatureOf before).body c with
  | none => rfl
  | some t => exact nomatch (Vectors.nothing_defined c).symm.trans (contained.body c t found)

theorem headed : signature.Headed := fun r member => by
  rcases List.mem_cons.mp (Vectors.rules_covered r member) with rfl | mem
  · exact ⟨"plus", rfl⟩
  · obtain rfl := List.mem_singleton.mp mem
    exact ⟨"plus", rfl⟩

/-- **The rules of the file keep the types that are only compared.** -/
theorem additions_keep {r : RewriteRule} (member : r ∈ additions) {Δ : Ctx} {σ : Nat → LF.Term} {T : LF.Term}
    (typed : HasTypeUpTo signature Δ (Dedukti.inst σ r.lhs) T) :
    HasTypeUpTo signature Δ (Dedukti.inst σ r.rhs) T := by
  obtain ⟨_, _, _, accepts⟩ := begun
  exact accepts.rules_keep_up_to (additions_accepted (static := fun _ => False))
    (confluent (before := file.tail) (List.suffix_refl _)) headed (fun _ none => none.elim) (.inr member) typed

/-- What the kernel does not show of the file. -/
theorem computes : Computes (fun _ => False) file.tail where
  headed := headed
  determined r member σ τ same := by
    rcases List.mem_cons.mp (Vectors.rules_covered r member) with rfl | mem
    · exact (LF.Term.app.inj same).2
    · obtain rfl := List.mem_singleton.mp mem
      have ⟨first, second⟩ := LF.Term.app.inj same
      have inner := (LF.Term.app.inj (LF.Term.app.inj first).2).2
      exact congrArg₂ (fun x y => Vectors.succ (Vectors.plus x y)) inner second
  undefined _ none := none.elim
  confluent _ earlier := confluent earlier

/-- **The rules of the file keep types exactly if a variable that does not occur can be left out.** -/
theorem additions_preserve_iff :
    signature.RulesPreserveTypes LFProfile.standardLF ↔ signature.Strengthens LFProfile.standardLF := by
  obtain ⟨_, _, _, accepts⟩ := begun
  exact accepts.rulesPreserveTypes_iff computes additions_accepted

/-- **They do.** The right side of each rule has the type of its left side under what the left side tells of the
variables. -/
theorem additions_preserve : signature.RulesPreserveTypes LFProfile.standardLF := by
  obtain ⟨_, _, _, accepts⟩ := begun
  refine Theory.rulesPreserveTypes_of_typed (confluent (before := file.tail) (List.suffix_refl _)) headed
    accepts.rests.bodies accepts.rests.types accepts.rests.formed fun r member => ?_
  have sum : PatternType LFProfile.standardLF signature (.con "plus") (.pi Vectors.nat (.pi Vectors.nat Vectors.nat))
    {} := .con rfl
  rcases List.mem_cons.mp (Vectors.rules_covered r member) with rfl | mem
  · exact ⟨Vectors.nat, _, .appVariable (body := Vectors.nat) 0
      (.appPattern (body := .pi Vectors.nat Vectors.nat) sum (.con (type := Vectors.nat) rfl)),
      .assumed (index := 0) (type := Vectors.nat) List.mem_cons_self⟩
  · obtain rfl := List.mem_singleton.mp mem
    refine ⟨Vectors.nat, _, .appVariable (body := Vectors.nat) 0 (.appPattern (body := .pi Vectors.nat Vectors.nat) sum
      (.appVariable (domain := Vectors.nat) (body := Vectors.nat) 1 (.con rfl))), ?_⟩
    exact .app (bodyType := Vectors.nat) (.con (type := .pi Vectors.nat Vectors.nat) rfl)
      (.app (bodyType := Vectors.nat) (.app (bodyType := .pi Vectors.nat Vectors.nat)
        (.con (type := .pi Vectors.nat (.pi Vectors.nat Vectors.nat)) rfl)
        (.assumed (index := 1) (type := Vectors.nat) (List.mem_cons_of_mem _ List.mem_cons_self)))
        (.assumed (index := 0) (type := Vectors.nat) List.mem_cons_self))

/-- **So in this signature a variable that does not occur can be left out.** -/
theorem strengthens : signature.Strengthens LFProfile.standardLF := additions_preserve_iff.mp additions_preserve
end
end RewriteRules

end Mettapedia.Validation.Dedukti.KernelPage
