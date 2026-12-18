module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.DeclarationActions
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ConstructorOccurrences
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ReplacementTyping

/-!
# Constructor occurrences in scoped declarations

Resolve a bare nullary constructor where its declaration is read.
A parameter or a closer object binder shadows the constructor.
A later replacement then acts on the resolved occurrence, even if a
subsequent declaration reuses its spelling.

Before moving the arguments of a constructor, check the original
arity at every occurrence. This rules out accidentally filling a
missing argument with an unrelated free parameter of the same name.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.Lexical

open Mettapedia.OSLF.MeTTaIL
open Syntax (Pattern GrammarRule)
open Judgments (Call Premise Inference Blocks)

variable (visible bound : List String)

theorem exposed (x : String) (known : x ∈ visible) (free : x ∉ bound) :
    term visible bound (.fvar x) = .apply x [] := by
  simp [term_eq,CoreReduction.bindNames,Pattern.resolveNullary,known,free]

theorem parameter (x : String) (named : x ∈ bound) :
    term visible bound (.fvar x) = .fvar x := by
  simp [term_eq,CoreReduction.bindNames,Pattern.resolveNullary,named]

theorem shadow (x : String) :
    term visible bound (.lambda (some x) (.fvar x)) =
      .lambda (some x) (.bvar 0) := by
  simp [term_eq,CoreReduction.bindNames,Pattern.resolveNullary]

def call (c : Call) : Call := ⟨c.head,c.args.map (term visible bound)⟩

def premise (bound : List String) : Premise → Premise
  | .call c => .call (call visible bound c)
  | .fresh x a body => .fresh x a (body.map (premise (x :: bound)))
  | .assuming h body => .assuming (call visible bound h) (body.map (premise bound))
  | .proving k a b x y => .proving k a b (term visible bound x) (term visible bound y)

def inference (i : Inference) : Inference :=
  let locals := i.context.map Prod.fst
  {i with
    premises := i.premises.map (premise visible locals)
    conclusion := call visible locals i.conclusion}

def statements (b : Blocks) : Blocks :=
  {b with inferences := b.inferences.map (inference visible)}

theorem scopes (p : Premise) :
    Change.scope (premise visible bound p) = Change.scope p := by
  induction p using Change.premise.induct generalizing bound with
  | case1 => simp [premise,Change.scope,call]
  | case2 name _ ps ih =>
    have same : ps.map (Change.scope ∘ premise visible (name :: bound)) =
        ps.map Change.scope := List.map_congr_left (fun p h => ih p h _)
    simp only [premise,Change.scope,List.map_map,same]
  | case3 _ ps ih =>
    have same : ps.map (Change.scope ∘ premise visible bound) =
        ps.map Change.scope := List.map_congr_left (fun p h => ih p h _)
    simp [premise,Change.scope,call,List.map_map,same]
  | case4 => simp [premise,Change.scope]

theorem order (b : Blocks) :
    (statements visible b).inferences.map
      (fun r => (r.name,r.context,r.premises.map Change.scope)) =
    b.inferences.map (fun r => (r.name,r.context,r.premises.map Change.scope)) := by
  simp only [statements,List.map_map]
  apply List.map_congr_left
  intro i _
  have ok : Change.scope ∘ premise visible (i.context.map Prod.fst) = Change.scope :=
    funext (scopes visible _)
  simp [inference,List.map_map,ok]

open ConstructorOccurrences (Uses mismatch mismatch_iff)

def references (c : Call) : Uses := Pattern.constructorRefsList c.args

def uses : Premise → Uses
  | .call q => references q
  | .fresh _ _ ps => ps.flatMap uses
  | .assuming h ps => references h ++ ps.flatMap uses
  | .proving _ _ _ a b => a.constructorRefs ++ b.constructorRefs

def occurrences (b : Blocks) : Uses :=
  b.inferences.flatMap fun i => i.premises.flatMap uses ++ references i.conclusion

theorem permutation {old new : GrammarRule} {xs : Uses}
    (ok : mismatch old.label old.params.length xs = none)
    {args : List Pattern} (occurrence : (old.label,args.length) ∈ xs)
    (named : namedArguments? old new)
    (plan : SignatureInterpretation.ReplacementPlan old new) :
    (InterpretationAgreement.planArgAction plan args).Perm args :=
  planArgAction_named_occurrences plan named ((mismatch_iff ..).mp ok _ occurrence)

end Mettapedia.GSLT.LanguageDef.ModuleSource.Lexical

#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.Lexical.order
#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.Lexical.permutation
