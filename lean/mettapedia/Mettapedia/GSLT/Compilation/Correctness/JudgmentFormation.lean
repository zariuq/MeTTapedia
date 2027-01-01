module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentViews
public import Mettapedia.GSLT.Compilation.Correctness.ParametricSource
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments

/-!
# Ordinary judgments as a family with no sort parameters

The judgment and inference blocks use the language's operation
signature. Their observations, binders, temporary assumptions, ordered
premises and conclusions are retained. The unique empty telescope
requires no choice of sort parameters. Formation directives are carried
separately, without turning a typing or equality rule into a definition.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentFormation

open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source TypeExpr)
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open ParametricDecode (Rule Hypothesis Judgment)
open LbnfDecode (Decode)
open ParametricImports (ordinarySort)

def declaration (H : Sorts) (j : Judgments.Declaration) : Decode (Scheme H Judgment) := do
  let ins ← j.inputs.mapM (ordinarySort H)
  let outs ← j.outputs.mapM (ordinarySort H)
  return ⟨[],.nil,⟨⟨j.name,ParametricDecode.judgment.slots 0 ins,
    ParametricDecode.judgment.slots ins.length outs⟩,j.observation⟩⟩

def premise : Judgments.Premise → Hypothesis TypeExpr
  | .call c => .call c
  | .fresh x a body => .fresh x a (body.map premise)
  | .assuming h body => .assuming h (body.map premise)
  | .proving c a b l r => .proving c [] (some (a,b)) l r

def restore : Hypothesis TypeExpr → Option Judgments.Premise
  | .call c => return .call c
  | .fresh x a body => return .fresh x a (← body.mapM restore)
  | .assuming h body => return .assuming h (← body.mapM restore)
  | .proving c [] (some (a,b)) l r => return .proving c a b l r
  | _ => none

theorem restore_premise (p : Judgments.Premise) : restore (premise p) = some p := by
  induction p using premise.induct with
  | case1 | case4 => simp [premise,restore]
  | case2 x a body ih | case3 _ body ih =>
    have back : (body.map premise).mapM restore = some body := by
      induction body with
      | nil => rfl
      | cons q qs rest =>
        have head := ih q (by simp)
        have tail := rest (fun p h => ih p (by simp [h]))
        simp [List.mapM_cons,head,tail]
    simp [premise,restore,back]

def written (r : Judgments.Inference) : Rule TypeExpr :=
  {label := r.name, context := r.context, hypotheses := r.premises.map premise,
   goal := .judgment r.conclusion}

def readBack (r : Rule TypeExpr) : Option Judgments.Inference := do
  let .judgment c := r.goal | none
  return ⟨r.label,r.context,← r.hypotheses.mapM restore,c⟩

theorem readBack_written (r : Judgments.Inference) : readBack (written r) = some r := by
  have back : (r.premises.map premise).mapM restore = some r.premises := by
    induction r.premises <;> simp_all [List.mapM_cons, restore_premise]
  simp [written,readBack,back]

def inference (H : Sorts) (r : Judgments.Inference) : Decode (Scheme H Rule) := do
  unless (r.context.map Prod.fst).Nodup do throw s!"duplicate parameter in {r.name}"
  return ⟨[],.nil,← ParametricDeclarations.rule (ordinarySort H) (written r)⟩

/-- A direct proposal favors an immediately reconstructible reading,
and retains the remaining choices for separately supplied formation
arguments. A proposal is never itself evidence of formation. -/
def determined {H : Sorts} (d : ParametricDecode.Declarations H) (r : Judgments.Inference) : Bool :=
  match inference H r with
  | .error _ => false
  | .ok s => (ParametricSource.elaborate d s.body).isOk

def options {H : Sorts} (l : LanguageDef.Source) (d : ParametricDecode.Declarations H)
    (r : Judgments.Inference) :=
  match JudgmentViews.alternatives l r with
  | [] => []
  | [x] => [x]
  | xs => xs.filter (determined d) ++ xs.filter (fun x => !determined d x)

theorem options_iff {H : Sorts} (l : LanguageDef.Source) (d : ParametricDecode.Declarations H)
    (r candidate : Judgments.Inference) :
    candidate ∈ options l d r ↔ candidate ∈ JudgmentViews.alternatives l r := by
  unfold options
  split
  · rename_i eq
    rw [eq]
  · rename_i eq
    rw [eq]
  · cases h : determined d candidate <;> simp [h]

def choose {H : Sorts} (l : LanguageDef.Source) (d : ParametricDecode.Declarations H)
    (r : Judgments.Inference) (n : Nat) : Decode (Scheme H Rule) := do
  let some selected := (options l d r)[n]? | throw s!"no such collection reading in {r.name}"
  inference H selected

theorem chosen_iff {H : Sorts} (l : LanguageDef.Source) (d : ParametricDecode.Declarations H)
    (r : Judgments.Inference) (s : Scheme H Rule) :
    (∃ i, choose l d r i = .ok s) ↔
      ∃ candidate ∈ JudgmentViews.alternatives l r, inference H candidate = .ok s := by
  constructor
  · rintro ⟨i,yes⟩
    unfold choose at yes
    split at yes
    · rename_i selected found
      exact ⟨selected,(options_iff ..).mp (List.mem_of_getElem? found),yes⟩
    · contradiction
  · rintro ⟨candidate,member,ok⟩
    obtain ⟨i,index⟩ := List.mem_iff_getElem?.mp ((options_iff l d ..).mpr member)
    exact ⟨i,by simp [choose,index,ok]⟩

structure Reading where
  context : ParametricDecode.Context
  formation : List (String × String)

def readAt (choice : Nat → Nat) (l : LanguageDef.Source) (blocks : List Judgments.Blocks) : Decode Reading := do
  let vocab ← CollectionViews.vocabulary l
  let H := ParametricDecode.heads vocab.families
  let js ← (blocks.flatMap Judgments.Blocks.declarations).mapM (declaration H)
  let signature := {vocab.signature with judgments := js,rules := []}
  let rs ← (blocks.flatMap Judgments.Blocks.inferences).zipIdx.mapM
    fun (r,i) => choose l signature r (choice i)
  let annotations := blocks.flatMap Judgments.Blocks.formation
  for (s,j) in annotations do
    unless l.typeNames.contains s && js.any (·.body.form.label == j) do
      throw s!"unknown declaration in formation of {s} by {j}"
  let c ← ParametricImports.checkNames
    ⟨vocab.families,⟨vocab.signature.constructors,js,rs⟩⟩
  return ⟨c,annotations⟩

def read := readAt (fun _ => 0)

open HypotheticalJudgments
open Mettapedia.OSLF.Binding (Signature MetaArity)

/-- At any caller, compiling a hypothetical rule retains every requested
context and its ordered assumptions, followed by the caller's hypotheses.
Only the caller's hypotheses remain on the result. -/
theorem emitted_scopes {S : Signature} {Head : Type} {arity : Head → List (MetaArity S)}
    (G : HypotheticalPresentation arity) (i : G.Site) (heads : List Head) :
    let r := G.rule i
    let body := (G.ruleAt i heads).compile.body
    body.read.map (fun p => (p.context,p.head)) =
      r.premises.map (fun p => (p.binders ++ r.context,
        p.hypotheses.map JudgmentAt.head ++ heads,p.judgment.head)) ∧
    body.produce.map (fun p => (p.context,p.head)) =
      [(r.context,heads,r.conclusion.head)] := by
  have inherited : (callerHypotheses (arity := arity) heads (G.rule i).context).map
      JudgmentAt.head = heads := (encodeHypotheses_decodeHypotheses heads _).1
  simp only [Hosting.Premises.ContextualInference.compile,HypotheticalPresentation.ruleAt,
    Sequent.encode,HypotheticalPremise.sequent,HypotheticalPresentation.callerIn,List.map_map,
    Function.comp_def,List.map_append,List.map_cons,List.map_nil, JudgmentAt.instantiate,JudgmentAt.weaken]
  exact ⟨by rw [inherited],by rw [inherited]⟩

end Mettapedia.GSLT.Compilation.Correctness.JudgmentFormation

#print axioms Mettapedia.GSLT.Compilation.Correctness.JudgmentFormation.readBack_written

#print axioms Mettapedia.GSLT.Compilation.Correctness.JudgmentFormation.emitted_scopes
