module

public import Mettapedia.GSLT.Compilation.Correctness.RuleImageSubstitution
public import Mettapedia.GSLT.Compilation.Correctness.CoreRewritesAdequacy
public import Mettapedia.GSLT.Compilation.Correctness.GuardedHeads
public import Mettapedia.OSLF.MeTTaIL.NamedResolution

/-!
# Distinguishing substitutions for rule images

The observable action on a contextual body determines the entire
argument spine. An unconstrained formal also admits specializations
that reuse a name or identify two points.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.RuleImageControls

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match
open ReplacementInterpretations.Guarded (condition sequence_iff)
open ScopedStepInference (Authored)

open RuleBinding (ContextualValue instantiateValue? occurrenceAssignment)
open ContextSubstitution (substitute)

variable {deps : List TypeExpr} {ambient depth : Nat} {xs ys : List Pattern}

/-- Applying the formal to a projection reads the corresponding
argument, at the occurrence's depth and with the caller still in scope. -/
theorem projection (size : xs.length = deps.length)
    (scope : xs.all (fun x => x.isWellScopedAt (depth + ambient))) (i : Fin deps.length) :
    instantiateValue? ⟨deps,ambient,.bvar i.val⟩ ambient depth xs =
      some (xs.get ⟨i.val,by rw [size]; exact i.isLt⟩) := by
  have bound : i.val < xs.length := i.isLt.trans_eq size.symm
  have slot := List.all_eq_true.mp scope _ (List.getElem_mem bound)
  have openAt : i.val < deps.length + ambient := by omega
  simp [instantiateValue?,scope,size,Pattern.isWellScopedAt,openAt,
    substitute,occurrenceAssignment,i.isLt,List.getD_eq_getElem?_getD,slot]

/-- On well-scoped spines of declared length, agreement on arbitrary
formal bodies is precisely equality of the argument lists. Testing a
body independent of its parameters can miss every permutation. -/
theorem spines_iff (lx : xs.length = deps.length) (ly : ys.length = deps.length)
    (sx : xs.all (fun x => x.isWellScopedAt (depth + ambient)))
    (sy : ys.all (fun y => y.isWellScopedAt (depth + ambient))) :
    (∀ p : Pattern, p.isWellScopedAt (deps.length + ambient) →
      instantiateValue? ⟨deps,ambient,p⟩ ambient depth xs =
        instantiateValue? ⟨deps,ambient,p⟩ ambient depth ys) ↔ xs = ys := by
  refine ⟨fun same => ?_,by rintro rfl; exact fun _ _ => rfl⟩
  apply List.ext_getElem (lx.trans ly.symm)
  intro k hk _
  let i : Fin deps.length := ⟨k,hk.trans_eq lx⟩
  have atSlot := same (.bvar i.val) (by simp [Pattern.isWellScopedAt]; omega)
  rw [projection lx sx i,projection ly sy i] at atSlot
  exact Option.some.inj atSlot

/-- A singleton table with a unique match and only freshness or
quantified freshness guards has no other witness choices. -/
theorem isolated {env : Engine.RelationEnv} {l : LanguageDef.Source} {r : RewriteRule}
    {x y : Pattern} {bs : Bindings}
    (only : l.rewrites = [r]) (eligible : r.premises.all condition)
    (one : Inputs.schematic.matchLeft r x = [bs]) :
    Step env l x y ↔
      (ReplacementInterpretations.Guarded.sequence (Inputs.schematic.start r) bs r.premises).isSome ∧
        ruleReduct? r bs .schematic = some y := by
  constructor
  · rintro ⟨w,valid⟩
    cases valid with
    | rule atRule captured guards out =>
      obtain rfl := List.mem_singleton.mp (only ▸ List.mem_of_getElem? atRule : _ ∈ [r])
      rw [one] at captured
      obtain rfl := List.mem_singleton.mp captured
      obtain ⟨seen,rfl⟩ := (sequence_iff eligible).mp guards
      exact ⟨Option.isSome_iff_exists.mpr ⟨_,seen⟩,out⟩
  · rintro ⟨known,yes⟩
    obtain ⟨ds,read⟩ := Option.isSome_iff_exists.mp known
    exact ⟨.rule 0 bs ds,.rule (by rw [only]; rfl) (by rw [one]; simp)
      ((sequence_iff eligible).mpr ⟨read,rfl⟩) yes⟩

namespace Exchange
def expr := TypeExpr.base "Expr"
def key := TypeExpr.base "Key"
def pair (x y : Pattern) := Pattern.apply "Pair" [x,y]
def many (t : Pattern) := Pattern.apply "Many" [.multiLambda 2 ["u","v"] t]
def block (names : List String) (t : Pattern) := Pattern.apply "Block" [.multiLambda 2 names t]
def binder (op token : String) (labels : List String) : GrammarRule :=
  { label := op, category := "Expr"
    params := [.multiAbstractionNamed labels "body" (.arrow (.multiBinder key) expr)]
    syntaxPattern := [.terminal token,.nonTerminal "body"] }
def terms : List GrammarRule :=
  [{ label := "Pair",category := "Expr",params := [.simple "first" key,.simple "second" key]
     syntaxPattern := [.terminal "pair",.nonTerminal "first",.nonTerminal "second"] },
   binder "Many" "many" ["xs"], binder "Block" "block" []]
def row (exchange : Bool) : RewriteRule :=
  ⟨if exchange then "Swap" else "NoSwap",[("p",expr)],[],many (.fvar "p"),
    block (if exchange then ["v","u"] else ["u","v"]) (.fvar "p"),none⟩
def language (r : RewriteRule) : LanguageDef.Source :=
  LanguageDef.Source.ofRows "Exchange" [.plain "Key",.plain "Expr"] terms [] [r]

def body := pair (.bvar 1) (.bvar 0)
def input := many body
def spec (exchange : Bool) : RuleBindingSpec where
  dependencies := [("p",[key,key])]
  occurrences := [⟨"p",.left,[0,0],[.bvar 0,.bvar 1]⟩,
    ⟨"p",.right,[0,0],if exchange then [.bvar 1,.bvar 0] else [.bvar 0,.bvar 1]⟩]

def core (exchange : Bool) := {row exchange with bindings := some (spec exchange)}

/-- Both dependency lists and both occurrence spines come from the
original binder names. -/
theorem read (b : Bool) :
    (CoreReduction.readRewrite (language (row b)) (row b)).toOption = some (core b) := by
  cases b <;> decide +kernel

theorem rigid (b : Bool) :
    (ruleReduct? (core b) [("p",.fvar "p")] .schematic).map Pattern.eraseBinderMetadata =
      some (.apply "Block" [.multiLambda 2 [] (.fvar "p")]) := by
  cases b <;> decide +kernel

def output (b : Bool) :=
  if b then block ["v","u"] (pair (.bvar 0) (.bvar 1)) else block ["u","v"] body

theorem step_iff (b : Bool) (t : Pattern) :
    Step .empty (language (core b)) input t ↔ t = output b := by
  have one : Inputs.schematic.matchLeft (core b) input = [[("p",body)]] := by
    cases b <;> decide +kernel
  have result : ruleReduct? (core b) [("p",body)] .schematic = some (output b) := by
    cases b <;> decide +kernel
  rw [isolated rfl (by rfl) one,result]
  exact ⟨fun h => (Option.some.inj h.2).symm,fun eq => ⟨rfl,congrArg some eq.symm⟩⟩

theorem separated :
    Step .empty (language (core true)) input (output true) ∧
    Step .empty (language (core false)) input (output false) ∧
    ∀ t, t.eraseBinderMetadata = (output true).eraseBinderMetadata →
      ¬ Step .empty (language (core false)) input t := by
  refine ⟨(step_iff ..).mpr rfl,(step_iff ..).mpr rfl,?_⟩
  intro t same seen
  have clash : (output false).eraseBinderMetadata ≠ (output true).eraseBinderMetadata := by
    decide +kernel
  exact clash (((congrArg Pattern.eraseBinderMetadata ((step_iff ..).mp seen)).symm).trans same)

section Typed

open Mettapedia.OSLF.Binding (Term ContextualAssignment)
open Mettapedia.GSLT.LanguageDef.BindingSyntax (signatureOf erase)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration (metaArities)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.TargetReification
  (reifiedObject?)
open Mettapedia.OSLF.Binding.ContextualFamily (Judgment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open ContextualPresentation (ofTheory Candidate Interpretation Enumeration)
open CoreRewrites (objectFrame objectClaim covers presentation ReadRule authored)

/-- Elaborate both rows over a common constructor signature. The
source site under test is Swap. The receiving presentation offers
only NoSwap, in every ambient context. -/
def vocabulary := {language (core true) with rewrites := [core true,core false]}

abbrev index (b : Bool) : Fin vocabulary.rewrites.length :=
  ⟨if b then 0 else 1,by cases b <;> decide⟩

theorem accepted (b : Bool) : (Authored.read vocabulary (index b) expr).isSome := by
  cases b <;> decide +kernel

abbrev site (b : Bool) : ReadRule vocabulary := ⟨(index b,expr),accepted b⟩
abbrev signature := signatureOf vocabulary
abbrev empty := objectFrame signature

theorem captured : covers (authored (site false)) := by decide +kernel

theorem formed :
    (reifiedObject? vocabulary (core true) (spec true) [key,key] body expr).isSome := by
  decide +kernel

def formal : Term signature [key,key] expr :=
  (reifiedObject? vocabulary (core true) (spec true) [key,key] body expr).get formed

def actual : ContextualAssignment signature (metaArities (language := vocabulary)
    (core true) (authored (site true)).left.spec) [] := by
  have eq : (authored (site true)).left.spec = spec true :=
    Option.some.inj (authored (site true)).left.attached.symm
  rw [eq]
  intro j
  match j with
  | ⟨0,_⟩ => exact formal
  | ⟨n+1,h⟩ => exact absurd (show n+1 < 1 from h) (by omega)

def left : Term signature [] expr :=
  actual.instantiate (fun _ x => .var (Mettapedia.OSLF.Binding.weakenVar [] x))
    (fun _ x => .var (Mettapedia.OSLF.Binding.injPrefix [] x))
    (authored (site true)).left.compiled.term

def right : Term signature [] expr :=
  actual.instantiate (fun _ x => .var (Mettapedia.OSLF.Binding.weakenVar [] x))
    (fun _ x => .var (Mettapedia.OSLF.Binding.injPrefix [] x))
    (EvaluationAuthoredScopedRule.outputTerm (authored (site true)).left (authored (site true)).right)

theorem endpoints : erase left = input.eraseBinderMetadata ∧
    erase right = (output true).eraseBinderMetadata := by decide +kernel

abbrev source := ofTheory (presentation vocabulary) empty

def target : Presentation (ScopedStepInference.stepArity (S := signature)) :=
  ⟨Mettapedia.OSLF.Binding.Ctx signature,fun Δ => (authored (site false)).inferenceAt Δ⟩

def sameSymbols : Candidate source (ofTheory target empty) :=
  ⟨(Interpretation.ident source).forms,(Interpretation.ident source).assign⟩

private theorem target_root {q : ScopedStepInference.Claims signature empty} (seen : target.Holds q)
    (closed : q.context = []) :
    ∃ σ, (authored (site false)).conclusion.instantiate (G := empty) σ = q := by
  cases seen with
  | rule Δ σ _ =>
    obtain rfl : Δ = [] := closed
    obtain ⟨bodies,rfl⟩ := CoreRewrites.liftBodies_surjective σ
    exact ⟨_,(CoreRewrites.extendAmbientJudgment_nil_instance (CoreRewrites.noMetas signature)
      bodies (authored (site false)).conclusion).symm⟩

theorem missing : ¬ target.Holds (objectClaim left right) := by
  intro seen
  have step := CoreRewrites.concludes_sound (Option.some_get (accepted false)).symm rfl
    captured (s := left) (t := right) (target_root seen rfl)
  rw [endpoints.1,endpoints.2] at step
  obtain ⟨bs,matchAt,computed⟩ := step
  have unique : ReferenceStep.matchRule (core false) input.eraseBinderMetadata = [[("p",body)]] := by
    decide +kernel
  change bs ∈ ReferenceStep.matchRule (core false) input.eraseBinderMetadata at matchAt
  rw [unique] at matchAt
  obtain rfl := List.mem_singleton.mp matchAt
  have no : (ruleReduct? (core false) [("p",body)]).map Pattern.eraseBinderMetadata ≠
      some (output true).eraseBinderMetadata := by decide +kernel
  exact no computed

/-- All proof codes are ruled out. A certified open image would have
to specialize to the typed pair, whose swapped output is unavailable. -/
theorem no_open_image :
    ¬ IndCompilation.OpenProof target (sameSymbols.image (site true,[])) := by
  intro ok
  have sent := CoreRewrites.open_image sameSymbols (site true) [] ok actual
    (fun _ => False) (fun k => Fin.elim0 k)
  change IndCompilation.Under target (fun _ => False)
    ((Interpretation.ident source).judgment (objectClaim left right)) at sent
  rw [Interpretation.judgment_ident] at sent
  exact missing (((IndCompilation.Stage.ofPresentation target empty).source_iff _).mp sent)

theorem no_certificate (enumerate : ∀ i, Enumeration (sameSymbols.localTheory i)) (n : Nat) :
    sameSymbols.checkAt enumerate (site true,[]) n = false :=
  Bool.eq_false_iff.mpr fun ok =>
    no_open_image ((sameSymbols.checkAt_iff enumerate _).mp ⟨n,ok⟩)

end Typed

end Exchange

namespace Freshness

def term := TypeExpr.base "Term"
def name := TypeExpr.base "Name"
def pair (n t : Pattern) := Pattern.apply "Pair" [n,t]
def variableAt (a : String) := Pattern.apply "Var" [.fvar a]
def ok := Pattern.apply "Ok" []
def row (test : Bool) : RewriteRule where
  name := if test then "Apart" else "Always"
  typeContext := [("a",name),("p",term)]
  premises := if test then [.freshness ⟨"a",.fvar "p"⟩] else []
  left := pair (.fvar "a") (.fvar "p")
  right := ok

def language (test : Bool) : LanguageDef.Source :=
  LanguageDef.Source.ofRows "Freshness" [.plain "Name",.plain "Term"]
    [{label := "Pair",category := "Term",params := [.simple "x" name,.simple "t" term],
      syntaxPattern := [.terminal "pair",.nonTerminal "x",.nonTerminal "t"]},
     {label := "Var",category := "Term",params := [.simple "x" name],
      syntaxPattern := [.terminal "v",.nonTerminal "x"]},
     {label := "Ok",category := "Term",params := [],syntaxPattern := [.terminal "ok"]}]
    [] [row test]

private def shape (test : Bool) : ReplacementInterpretations.Guarded.Shape (row test) :=
  ⟨"Pair",["a","p"],rfl,by decide,rfl,by cases test <;> rfl⟩

/-- The measured side condition persists on the actual supplied term. -/
theorem step_iff (test : Bool) (x : String) (p : Pattern) :
    Step .empty (language test) (pair (.fvar x) p) ok ↔
      (test = true → Substitution.checkFreshness ⟨x,p⟩ = true) := by
  have one : Inputs.schematic.matchLeft (row test) (pair (.fvar x) p) =
      [[("p",p),("a",.fvar x)]] :=
    (shape test).matched [.fvar x,p] rfl
  rw [isolated rfl (shape test).premises one]
  cases test with
  | false => exact ⟨(fun _ h => nomatch h),fun _ => ⟨rfl,rfl⟩⟩
  | true =>
    have nameAt : Guard.nameAt (some (Inputs.schematic.start (row true)))
        [("p",p),("a",.fvar x)] "a" = some (.fvar x) := rfl
    have subject : Guard.subject (some (Inputs.schematic.start (row true)))
        [("p",p),("a",.fvar x)] (.fvar "p") = some p := by
      change some (Substitution.liftBVars 0 0 p) = some p
      rw [Substitution.liftBVars_zero]
    have result : ruleReduct? (row true) [("p",p),("a",.fvar x)] .schematic = some ok := rfl
    have ps : (row true).premises = [.freshness ⟨"a",.fvar "p"⟩] := rfl
    rw [and_iff_left result,ps]
    simp [ReplacementInterpretations.Guarded.sequence,ReplacementInterpretations.Guarded.check,
      Guard.fresh,nameAt,subject,Guard.independent]
    by_cases h : Substitution.checkFreshness ⟨x,p⟩ = true
    · simp [h]
    · simp [Bool.eq_false_iff.mpr h]

theorem separated :
    Step .empty (language true) (row true).left ok ∧
    Step .empty (language true) (pair (.fvar "z") (variableAt "w")) ok ∧
    Step .empty (language false) (pair (.fvar "z") (variableAt "z")) ok ∧
    ¬ Step .empty (language true) (pair (.fvar "z") (variableAt "z")) ok := by
  change Step _ _ (pair (.fvar "a") (.fvar "p")) _ ∧ _
  simp only [step_iff]
  decide +kernel

end Freshness

#print axioms spines_iff
#print axioms isolated
#print axioms Exchange.read
#print axioms Exchange.rigid
#print axioms Exchange.separated
#print axioms Exchange.no_open_image
#print axioms Exchange.no_certificate
#print axioms Freshness.step_iff
#print axioms Freshness.separated

end Mettapedia.GSLT.Compilation.Correctness.RuleImageControls
