module

public import Mettapedia.Logic.TierZero.Adequacy.HOLOpenTheory.Names
public import Mettapedia.Logic.TierZero.Adequacy.HOLOpenTheory.Owner
public import Mettapedia.Languages.OpenTheory.EtaNotDerivable

/-! Source names of two independently declared constants with the same final
component. The variable used as their argument is global. -/


@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOL.ArticleConstantIdentity
open Mettapedia.Languages.OpenTheory
open Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.Logic (Derives)
open TaggedFunctions

def mapName (ns : String) : Name := ⟨[ns],"map"⟩
def mapConstant (ns : String) : Const := .mk (mapName ns) .undefined
def input : SourceVar := ⟨Name.global "p",Ty.bool⟩
abbrev arrow := Ty.function Ty.bool Ty.bool

/-- A fixed undefined function constant applied to the global Boolean input. -/
def formulaAt (n : Name) : CanonicalTerm :=
  ⟨.app (.const (.mk n .undefined) arrow) (.free input),Ty.bool,
    by simp [DBTerm.inferType,input,Ty.destFunction?_function]⟩

def formula (ns : String) := formulaAt (mapName ns)
def claimAt (n m : Name) : Sequent := ⟨{formulaAt n},formulaAt m⟩
def claimed (left right : String) := claimAt (mapName left) (mapName right)

theorem same_component (s t : String) : encCT (formula s) = encCT (formula t) := rfl
theorem different_origins {s t : String} (h : s ≠ t) : mapConstant s ≠ mapConstant t := by
  intro eq
  cases eq
  exact h rfl

private def sourceName : Const → Name | .mk n _ => n

private def separates (n : Name) : Interpretation (fun _ : AtomicTy => Unit) Symbol :=
  fun {τ} sym => match τ, sym with
    | .arr .prop .prop, .constant c _ _ => (false,fun _ => sourceName c = n)
    | τ, _ => taggedDefault τ

private def mapSymbol (n : Name) : Symbol (.arr .prop .prop) :=
  .constant (.mk n .undefined) arrow (by simp)

private def inputSymbol : Symbol .prop := .variable input Ty.toHOL_bool

private theorem translates (n : Name) :
    TranslatesCompositionally [] (formulaAt n).term .prop (.app (.const (mapSymbol n)) (.const inputSymbol)) := by
  apply TranslatesCompositionally.app
  · apply TranslatesCompositionally.constant
    unfold equalityOperand?
    split <;> simp only [arrow,Ty.destFunction?_function,Ty.destFunction?_bool]
  · exact .free Ty.toHOL_bool

/-- Two differently named Boolean functions can be interpreted separately,
regardless of their name components or use of escaping. -/
theorem invalid_of_distinct_names {n m : Name} (h : n ≠ m) : ¬ TaggedValid (claimAt n m) := by
  rintro ⟨φ,hφ,holds⟩
  have eq := hφ.unique_eq (translates m)
  subst φ
  have falseAt := holds (fun _ => Unit) (separates n) (by
    rintro ψ ⟨x,hx,hψ⟩
    obtain rfl := Finset.mem_singleton.mp hx
    obtain rfl := hψ.unique_eq (translates n)
    exact rfl)
  exact h falseAt.symm

theorem claimed_invalid {s t : String} (h : s ≠ t) : ¬ TaggedValid (claimed s t) :=
  invalid_of_distinct_names fun eq => h (List.cons.inj (congrArg Name.namespaceComponents eq)).1

/-- The receiving policy has no axiom identifying the two symbols. -/
theorem underivable {s t : String} (h : s ≠ t) {out : Theorem}
    (derivation : Derives (PolicyPrimitiveRule emptyAxiomPolicy) out) : out.sequent ≠ claimed s t := by
  intro same
  exact claimed_invalid h (same ▸ derives_taggedValid_of_emptyAxiomPolicy derivation)

/-- Exact source derivability for this family of undefined function symbols
at a shared global input. -/
theorem source_names_iff (n m : Name) :
    (∃ out, Derives (PolicyPrimitiveRule emptyAxiomPolicy) out ∧ out.sequent = claimAt n m) ↔ n = m := by
  constructor
  · rintro ⟨out,h,goal⟩
    by_contra hn
    exact invalid_of_distinct_names hn (goal ▸ derives_taggedValid_of_emptyAxiomPolicy h)
  · rintro rfl
    let x := formulaAt n
    let out := Theorem.emptyResult {x} x
    have step : PrimitiveStep (.core (.assume x)) out := ⟨.core (.assume rfl ⟨rfl,rfl,rfl⟩)⟩
    have h : Derives (PolicyPrimitiveRule emptyAxiomPolicy) out :=
      .node [] out ⟨.core (.assume x),rfl,trivial,step⟩ (by simp)
    exact ⟨out,h,rfl⟩

theorem source_closure_iff (s t : String) :
    (∃ out, Derives (PolicyPrimitiveRule emptyAxiomPolicy) out ∧ out.sequent = claimed s t) ↔ s = t := by
  rw [claimed,source_names_iff]
  constructor
  · exact fun eq => (List.cons.inj (congrArg Name.namespaceComponents eq)).1
  · exact congrArg mapName

/-- The actual full-name codec's normalized source theorem has precisely
the same derivability in the complete empty-policy closure on this family. -/
theorem source_normalization_iff (n m : Name) :
    (∃ o, Derives (PolicyPrimitiveRule emptyAxiomPolicy) o ∧ o.sequent = claimAt n m) ↔
    (∃ o, Derives (PolicyPrimitiveRule emptyAxiomPolicy) o ∧ o.sequent =
      ⟨{ArticleNames.normChecked (formulaAt n)},ArticleNames.normChecked (formulaAt m)⟩) := by
  change _ ↔ ∃ o, Derives (PolicyPrimitiveRule emptyAxiomPolicy) o ∧
    o.sequent = claimAt (.global (ArticleNames.key n)) (.global (ArticleNames.key m))
  rw [source_names_iff,source_names_iff]
  exact ⟨fun e => congrArg (fun x => Name.global (ArticleNames.key x)) e,
    fun e => ArticleNames.key_injective (congrArg Name.component e)⟩

/-- On this stock-admissible family, reflection through a namespace renaming
has a necessary as well as a sufficient condition. Merging two names admits
an additional sequent, witnessed by the separating model. -/
theorem rename_reflects_iff_injective (rename : String → String) :
    (∀ s t,
      (∃ o, Derives (PolicyPrimitiveRule emptyAxiomPolicy) o ∧ o.sequent = claimed s t) ↔
      (∃ o, Derives (PolicyPrimitiveRule emptyAxiomPolicy) o ∧ o.sequent = claimed (rename s) (rename t))) ↔
      Function.Injective rename := by
  simp only [source_closure_iff]
  exact ⟨fun h _ _ e => (h _ _).mpr e, fun inj _ _ => ⟨congrArg rename,fun e => inj e⟩⟩

def left := "left"
def right := "right"
def label (full : Bool) (ns : String) := if full then ArticleNames.key (mapName ns) else "map"
def funType := funT boolT boolT
def arg := varT "p" boolT
def app (full : Bool) (ns : String) := combT (constT (label full ns) funType) arg

theorem full_formula (s : String) : ArticleNames.term (formula s).term = app true s := by rfl

def rules (full : Bool) : List (String × Rule) :=
  [("bool",newTypeRule "bool" 0),("arrow",newTypeRule "fun" 2),
    ("left map",declaredUndefinedConstantRule (label full left)),
    ("right map",declaredUndefinedConstantRule (label full right)),
    ("variable",tmVarRule),("application",tmCombRule),("assume",assumeRule)]

def fr : Frame := ⟨0,[]⟩
abbrev pres (f : Bool) := presOf (envOf (rules f)) fr
theorem determined (f : Bool) : EnvDetermined (envOf (rules f)) := by
  apply envOf_determined
  cases f <;> decide
def childMatcher (f : Bool) := matcherOf (envOf (rules f)) fr (determined f)

def data (f : Bool) := [givenTm (str "p"),givenTm (setT [app f left])]
def proof (f : Bool) : List (ProofReconstruction.ImplicitNode (pres f)) :=
  [("bool",[]),("arrow",[.node 0,.node 0]),("variable",[.hyp 0,.node 0]),
   ("left map",[.node 1]),("right map",[.node 1]),
   ("application",[.node 3,.node 2]),("application",[.node 4,.node 2]),
   ("assume",[.node 5,.hyp 1])]

private def results (f : Bool) :=
  [jd "hol.ty" [boolT],jd "hol.ty" [funType],jd "hol.tm" [arg,boolT],
    jd "hol.tm" [constT (label f left) funType,funType],
    jd "hol.tm" [constT (label f right) funType,funType],
    jd "hol.tm" [app f left,boolT],jd "hol.tm" [app f right,boolT],
    jd "hol.thm" [setT [app f left],app f left]]

private theorem replay (f : Bool) :
    ProofReconstruction.replayImplicit (childMatcher f) (data f) [] (proof f) = some (results f) := by
  cases f <;> decide +kernel

/-- Evaluate the actual child-addressed proof, querying its root at a given
source namespace. The proof does not receive a theorem grant. -/
def verdict (full : Bool) (ns : String) : Bool :=
  ProofReconstruction.checkImplicit (childMatcher full) (data full) (proof full) (.node 7)
    (jd "hol.thm" [setT [app full left],app full ns])

/-- The component-only encoding answers yes even for the invalid target. -/
theorem component_verdict (ns : String) : verdict false ns = true := by
  unfold verdict ProofReconstruction.checkImplicit
  rw [replay]
  rfl

/-- The full-name encoding accepts exactly the source constant used by ASSUME,
including when other namespace components contain literal separators. -/
theorem full_verdict_iff (ns : String) : verdict true ns = true ↔ ns = "left" := by
  unfold verdict ProofReconstruction.checkImplicit
  rw [replay]
  change decide (some (jd "hol.thm" [setT [app true left],app true left]) =
    some (jd "hol.thm" [setT [app true left],app true ns])) = true ↔ ns = "left"
  simp only [decide_eq_true_eq,Option.some.injEq]
  constructor
  · intro eq
    have e : ArticleNames.key (mapName left) = ArticleNames.key (mapName ns) := by
      simpa [jd,app,label,constT,combT,ex,flds,sym,str] using eq
    have name := ArticleNames.key_injective e
    simpa [left,mapName] using (congrArg Name.namespaceComponents name).symm
  · rintro rfl; rfl

/-- The receiving walk agrees with the complete empty-policy source closure
on this family of targets, even when namespaces share their last component. -/
theorem full_replay_iff_source (ns : String) :
    verdict true ns = true ↔
      ∃ out, Derives (PolicyPrimitiveRule emptyAxiomPolicy) out ∧ out.sequent = claimed "left" ns := by
  rw [full_verdict_iff,source_closure_iff,eq_comm]

theorem corrected_and_aliased :
    verdict false "right" = true ∧ verdict true "right" = false ∧ verdict true "left" = true ∧
    ¬ ∃ out, Derives (PolicyPrimitiveRule emptyAxiomPolicy) out ∧ out.sequent = claimed "left" "right" :=
  ⟨component_verdict _, Bool.eq_false_iff.mpr (fun h => (by decide : "right" ≠ "left") ((full_verdict_iff _).mp h)),
    (full_verdict_iff _).mpr rfl, fun h => (by decide : "left" ≠ "right") ((source_closure_iff _ _).mp h)⟩

end Mettapedia.Logic.TierZero.Adequacy.HOL.ArticleConstantIdentity
