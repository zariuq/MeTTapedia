module

public import Mettapedia.Languages.MeTTa.Relay.CheckedApplication
public import Mettapedia.GSLT.LanguageDef.InferencePresentationWire
meta import Mettapedia.Languages.MeTTa.Relay.CheckedApplication
meta import Mettapedia.GSLT.LanguageDef.InferencePresentationWire

/-!
# Interpreting a dependent application article

A rule for application uses an open codomain, not a closed type label.
The serialized language describes a checked sublanguage of the cumulative
tower. Its substitution check is on patterns; the annotated type theory
works on scoped terms. Relating these two substitutions is essential to
interpreting the conclusion.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.DependentArticles

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Substitution
open Mettapedia.GSLT.LanguageDef InferenceChecker
open Mettapedia.TypeTheory.UniverseLevel
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open NativeSyntax TypedEquality TypedEquality.Normalization
open TowerNumbersModel (rules num zero succ)

abbrev Tree := Raw Tower.Head

/-- Literal spelling in the fragment used for closed declarations.
The domain of a lambda is kept; only the body opens an extra scope. -/
inductive Reads : Pattern → Tree → Prop where
  | var (i) : Reads (.bvar i) (.var i)
  | nat : Reads (.apply "Nat" []) (.const num)
  | origin : Reads (.apply "zero" []) (.const zero)
  | next {p t} : Reads p t → Reads (.apply "succ" [p]) (.app (.const succ) t)
  | lam {a b A B} : Reads a A → Reads b B →
      Reads (.apply "Lam" [a,.lambda none b]) (.lamTyped A B)
  | pi {a b A B} : Reads a A → Reads b B →
      Reads (.apply "Pi" [a,.lambda none b]) (.pi A B)
  | sigma {a b A B} : Reads a A → Reads b B →
      Reads (.apply "Sigma" [a,.lambda none b]) (.sigma A B)
  | app {a b A B} : Reads a A → Reads b B →
      Reads (.apply "App" [a,b]) (.app A B)
  | pair {a b A B} : Reads a A → Reads b B →
      Reads (.apply "Pair" [a,b]) (.pair A B)
  | fst {p t} : Reads p t → Reads (.apply "Fst" [p]) (.fst t)
  | snd {p t} : Reads p t → Reads (.apply "Snd" [p]) (.snd t)
  | refl {p t} : Reads p t → Reads (.apply "Refl" [p]) (.refl t)
  | ident {a l r A x y} : Reads a A → Reads l x → Reads r y →
      Reads (.apply "Id" [a,l,r]) (.id A x y)

def read? : Pattern → Option Tree
  | .bvar i => some (.var i)
  | .apply "Nat" [] => some (.const num)
  | .apply "zero" [] => some (.const zero)
  | .apply "succ" [p] => .app (.const succ) <$> read? p
  | .apply "Lam" [a, .lambda none b] => do return .lamTyped (← read? a) (← read? b)
  | .apply "Pi" [a, .lambda none b] => do return .pi (← read? a) (← read? b)
  | .apply "Sigma" [a, .lambda none b] => do return .sigma (← read? a) (← read? b)
  | .apply "App" [a,b] => do return .app (← read? a) (← read? b)
  | .apply "Pair" [a,b] => do return .pair (← read? a) (← read? b)
  | .apply "Fst" [p] => Raw.fst <$> read? p
  | .apply "Snd" [p] => Raw.snd <$> read? p
  | .apply "Refl" [p] => Raw.refl <$> read? p
  | .apply "Id" [a,x,y] => do return .id (← read? a) (← read? x) (← read? y)
  | _ => none
termination_by p => sizeOf p
decreasing_by all_goals sizeOf_pattern_dec

variable {p a : Pattern} {t v : Tree}

theorem Reads.read (h : Reads p t) : read? p = some t := by
  induction h <;> simp_all [read?]

theorem Reads.functional (h : Reads p t) (k : Reads p v) : t = v :=
  Option.some.inj (h.read.symm.trans k.read)

theorem Reads.lift (reading : Reads p t) (cut byN : ℕ) :
    Reads (liftBVars cut byN p) (shift byN cut t) := by
  induction reading generalizing cut with
  | var i =>
    simp only [liftBVars, shift, shiftIndex]
    split <;> split <;> first | exact .var _ | omega
  | _ =>
    simp only [liftBVars, liftBVarsList, shift]
    constructor <;> solve_by_elim

theorem Reads.openAt (reading : Reads p t) (input : Reads a v) (cut : ℕ) :
    Reads (instantiateBVarAt cut a p) (substituteZero v cut t) := by
  induction reading generalizing cut with
  | var i =>
    simp only [instantiateBVarAt, substituteZero]
    split
    · exact .var _
    split
    · exact input.lift 0 cut
    exact .var _
  | _ =>
    simp only [instantiateBVarAt, List.map_cons, List.map_nil, substituteZero]
    constructor <;> solve_by_elim

theorem Reads.instantiate {B : ATm Tower.Head 1} {x : ATm Tower.Head 0}
    (body : Reads p (encode B)) (input : Reads a (encode x)) :
    Reads (instantiateBVar a p) (encode (ATm.inst0 x B)) := by
  rw [← substituteZero_encode]
  exact body.openAt input 0

def product (d b : Pattern) : Pattern := .apply "Pi" [d, .lambda none b]

private theorem Reads.pi_fields {d b : Pattern} (r : Reads p t) (shape : p = product d b) :
    ∃ D B, t = .pi D B ∧ Reads d D ∧ Reads b B := by
  cases r <;> simp [product] at shape
  obtain ⟨rfl,rfl⟩ := shape
  exact ⟨_,_,rfl,by assumption,by assumption⟩

theorem Reads.product_view {T : ATm Tower.Head 0} {d b : Pattern}
    (r : Reads (product d b) (encode T)) :
    ∃ D B, T = .pi D B ∧ Reads d (encode D) ∧ Reads b (encode B) := by
  obtain ⟨x,y,h,r₁,r₂⟩ := r.pi_fields rfl
  cases T <;> simp [encode] at h
  obtain ⟨rfl,rfl⟩ := h
  exact ⟨_,_,rfl,r₁,r₂⟩

def has (x ty : Pattern) : Pattern := .apply "Has" [x,ty]

def Interpreted (lv : LevelExpr Nat) (g : Pattern) : Prop :=
  ∃ (x T : Pattern) (t A : ATm Tower.Head 0),
    g = has x T ∧ Reads x (encode t) ∧ Reads T (encode A) ∧
    ATyped (rules lv) .nil t A.erase

variable {lv : LevelExpr Nat}

theorem viewed {x ty : Pattern} (h : Interpreted lv (has x ty)) :
    ∃ t A : ATm Tower.Head 0, Reads x (encode t) ∧ Reads ty (encode A) ∧
      ATyped (rules lv) .nil t A.erase := by
  obtain ⟨p,q,t,A,same,rest⟩ := h
  simp [has] at same
  obtain ⟨rfl,rfl⟩ := same
  exact ⟨t,A,rest⟩

/-- Semantic content of the five-argument rule. Agreement of the two
domain readings is a consequence of the wire, not a given type equality. -/
theorem application {f x d b out : Pattern}
    (fn : Interpreted lv (has f (product d b)))
    (arg : Interpreted lv (has x d)) (compute : instantiateBVar x b = out) :
    Interpreted lv (has (.apply "App" [f,x]) out) := by
  obtain ⟨g,T,rg,rT,hg⟩ := viewed fn
  obtain ⟨a,A,ra,rA,ha⟩ := viewed arg
  obtain ⟨D,B,rfl,rD,rB⟩ := rT.product_view
  obtain rfl := encode_injective (rD.functional rA)
  subst out
  refine ⟨_,_,.app g a,.inst0 a B,rfl,.app rg ra, rB.instantiate ra,?_⟩
  rw [ATm.erase_inst0]
  exact ATyped.appElim hg ha

def applyRule : RuleSchema where
  id := ⟨"apply"⟩
  metavariables := [("f",0),("a",0),("A",0),("B",1),("out",0)]
  premises := [has (.fvar "f") (product (.fvar "A") (.fvar "B")), has (.fvar "a") (.fvar "A")]
  conclusion := has (.apply "App" [.fvar "f",.fvar "a"]) (.fvar "out")
  sideConditions := [.explicitSubstitution 0 3 1 4]

def fact (name : RuleId) (x T : Pattern) : RuleSchema where
  id := name
  metavariables := []
  premises := []
  conclusion := has x T

theorem read_sound (p : Pattern) {t : Tree} (h : read? p = some t) : Reads p t := by
  fun_induction read? p generalizing t <;> simp [Option.bind_eq_some_iff] at h <;> grind [Reads]

def admitsClaim (level : LevelExpr Nat) (budget : ℕ) (g : Pattern) : Bool :=
  match g with
  | .apply "Has" [x,T] =>
    match read? x, read? T with
    | some t, some A => ExecutableTowerNumbers.acceptsRaw level budget .nil t A
    | _,_ => false
  | _ => false

theorem claim_sound {budget : ℕ} {g : Pattern} (yes : admitsClaim lv budget g = true) :
    Interpreted lv g := by
  unfold admitsClaim at yes
  split at yes
  next x T =>
    split at yes
    next t A hx hT =>
      obtain ⟨term,type,_,_,et,ea,typed⟩ := ExecutableTowerNumbers.acceptsRaw_sound lv yes
      subst t A
      exact ⟨x,T,term,type,rfl,read_sound x hx,read_sound T hT,typed⟩
    next => contradiction
  next => contradiction

/-- Classify a submitted rule. Not even a premise-free declaration is
accepted merely because it has the right shape. -/
def allowed (level : LevelExpr Nat) (budget : ℕ) (r : RuleSchema) : Bool :=
  decide (r = applyRule) ||
    (r.metavariables.isEmpty && r.premises.isEmpty && r.sideConditions.isEmpty &&
     r.conclusion.isGroundAt 0 && admitsClaim level budget r.conclusion)

private theorem list_five (xs : List Pattern) (h : xs.length = 5) :
    ∃ a b c d e, xs = [a,b,c,d,e] := by
  obtain ⟨a, as', rfl, ha⟩ := List.length_eq_succ_iff.mp h
  obtain ⟨b, bs, rfl, hb⟩ := List.length_eq_succ_iff.mp ha
  obtain ⟨c, cs, rfl, hc⟩ := List.length_eq_succ_iff.mp hb
  obtain ⟨d, ds, rfl, hd⟩ := List.length_eq_succ_iff.mp hc
  obtain ⟨e, es, rfl, he⟩ := List.length_eq_succ_iff.mp hd
  have empty : es = [] := List.length_eq_zero_iff.mp he
  exact ⟨a,b,c,d,e,by rw [empty]⟩

theorem replay_node {definition : ValidatedCalculusLanguageDef} {budget : ℕ}
    (valid : definition.1.rules.all (allowed lv budget) = true)
    (r : RuleInstance) (ps : List Pattern) (g : Pattern)
    (used : RuleApplication definition r ps g) (ih : ∀ p ∈ ps, Interpreted lv p) :
    Interpreted lv g := by
  cases used with
  | intro rule lookup args side pre out =>
    have ok := List.all_eq_true.mp valid rule (List.mem_of_find?_eq_some lookup)
    have goal := instantiateSchemaAt?_eq_some_iff_instantiates.mpr out
    simp only [allowed, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at ok
    rcases ok with rfl | ⟨⟨_,closed⟩,admitted⟩
    · obtain ⟨f,x,d,b,t,data⟩ := list_five r.arguments (argumentsValidAt_length args).symm
      have premises := instantiateSchemasAt?_complete pre
      simp [data, applyRule, RuleSchema.sideConditionsHold, instantiateSchemaAt?,
        instantiateSchemasAt?, lookupArgumentAt?, has, product] at premises goal side
      subst ps g
      exact application (ih _ (List.mem_cons_self ..))
        (ih _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) side
    · rw [instantiateSchemaAt?_eq_self_of_ground _ _ _ _ closed] at goal
      cases goal
      exact claim_sound admitted

open InferenceLanguageWire

/-- Check the rule inventory as well as replaying the submitted article.
A false return is not a negative typing judgment. -/
def certify (level : LevelExpr Nat) (budget : ℕ) (d : CalculusLanguageDef)
    (g : Pattern) (proof : RawProof) : Bool :=
  d.isValid && d.rules.all (allowed level budget) &&
    (RuntimeInferenceLanguage.ofDefinition d).checkRaw g proof

theorem certify_sound {budget : ℕ} {d : CalculusLanguageDef} {g : Pattern} {p : RawProof}
    (trusted : certify lv budget d g p = true) : Interpreted lv g := by
  simp only [certify, Bool.and_eq_true] at trusted
  obtain ⟨⟨valid, legal⟩, replayed⟩ := trusted
  let checked : ValidatedCalculusLanguageDef := ⟨d, valid⟩
  have generic := RuntimeInferenceLanguage.checkRaw_sound checked g p replayed
  obtain ⟨tree⟩ := checkRaw_soundness generic
  exact Derivation.sound_of_ruleApplications (Interpreted lv)
    (replay_node (definition := checked) legal) tree

namespace Example

def number : Pattern := .apply "Nat" []
def origin : Pattern := .apply "zero" []
def successor : Pattern := .apply "Lam" [number, .lambda none (.apply "succ" [.bvar 0])]
def reflexive : Pattern := .apply "Lam" [number, .lambda none (.apply "Refl" [.bvar 0])]
def familyAt (x : Pattern) : Pattern := .apply "Id" [number,x,x]
def app (f x : Pattern) : Pattern := .apply "App" [f,x]

def ctor (label : String) (arity : ℕ) : GrammarRule where
  label := label
  category := "Term"
  params := (List.range arity).map fun i =>
    if i = 1 ∧ label ∈ ["Pi","Sigma","Lam"] then
      .abstractionWithBinder "x" "body" (.base "Term")
    else .simple s!"field{i}" (.base "Term")
  syntaxPattern := []

def definition : CalculusLanguageDef where
  name := "ClosedApplications"
  types := [TypeDecl.plain "Term"]
  terms := [ctor "Nat" 0, ctor "zero" 0, ctor "succ" 1, ctor "App" 2,
    ctor "Lam" 2, ctor "Pi" 2, ctor "Sigma" 2, ctor "Bool" 0, ctor "Pair" 2,
    ctor "Id" 3, ctor "Refl" 1, ctor "Fst" 1, ctor "Snd" 1]
  equations := []
  rewrites := []
  judgments := [⟨"Has",2⟩]
  rules := [applyRule, fact ⟨"first"⟩ origin number,
    fact ⟨"next"⟩ successor (product number number),
    fact ⟨"prove"⟩ reflexive (product number (familyAt (.bvar 0)))]

def invoke (f x B t : Pattern) (proofF proofX : RawProof) : RawProof :=
  .node ⟨applyRule.id,[f,x,number,B,t]⟩ [proofF,proofX]

def useRule (name : String) : RawProof := .node ⟨⟨name⟩,[]⟩ []

def article (arg : Pattern) (proof : RawProof) (claimed : Pattern) : RawProof :=
  invoke reflexive arg (familyAt (.bvar 0)) claimed (useRule "prove") proof

def value : Pattern := app successor origin
def reason : RawProof := invoke successor origin number number (useRule "next") (useRule "first")

def yes (result : Pattern) : Bool :=
  certify (.const 0) 48 definition (has (app reflexive value) result) (article value reason result)

#guard yes (familyAt value)
#guard !yes (familyAt origin)
#guard !certify (.const 0) 48 definition (has value number)
  (invoke successor origin number number (useRule "first") (useRule "next"))
#guard !certify (.const 0) 48
  { definition with rules := [fact ⟨"cheat"⟩ number number] }
  (has number number) (useRule "cheat")

end Example

end Mettapedia.Languages.MeTTa.Relay.DependentArticles
