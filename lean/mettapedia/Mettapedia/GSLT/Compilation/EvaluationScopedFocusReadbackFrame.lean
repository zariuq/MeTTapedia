module

public import Mettapedia.GSLT.Compilation.EvaluationScopedFocusReadbackArgs
public import Mettapedia.GSLT.Compilation.EvaluationMachineLowering

/-! # The single intrinsic frame at a licensed simple constructor operand -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationScopedFocusReadback
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.MeTTaIL
open Syntax LanguageDef.BindingSyntax
open ScopedElaboration.SchemaElaboration ScopedElaboration.TargetReification
open ScopedEncoding (Scope BindingContext BindingFrame fillContext argumentsAt assembleArguments)
open EvaluationScopedSchemaTerms (toFamily toFamilyArgs toListSchema list_args_roundtrip object)
open EvaluationScopedSchemaInstantiation (address)
open Control.AuthoredEvaluation (Spec)
variable {l : LanguageDef.Source} {r : RewriteRule} {d : RuleBindingSpec}

local instance {S : Signature} : Quiver (Scope S) := ScopedEncoding.bindingFrameQuiver S

def single {S : Signature} {a b : Scope S} (f : BindingFrame S a b) : BindingContext S a b :=
  @Quiver.Path.cons _ (ScopedEncoding.bindingFrameQuiver S) _ _ _ .nil f

structure Child {root : TypeExpr} (obj : Term (signatureOf l) [] root) (r : RewriteRule) (d : RuleBindingSpec)
    (head : String) (before after : List Pattern) (focus : Pattern) where
  sort : String
  child : Term (signatureOf l) [] (.base sort)
  canonical : CanonicalObject child
  view : erase child = focus
  frame : BindingFrame (Sig l r d) ([],.base sort) ([],root)
  atIndex : address (single frame) = [before.length]
  rebuild : frame.fill (object child) = object obj
  replace : ∀ t, readback (toListSchema (frame.fill t)) = .apply head (before ++ readback (toListSchema t) :: after)

private theorem child_of_scope {s : Scope (signatureOf l)} {sort : String} (same : s = ([],.base sort))
    {root obj head before after focus} (v : Term (signatureOf l) s.1 s.2) (canon : CanonicalObject v) (view : erase v = focus)
    (f : BindingFrame (Sig l r d) s ([],root)) (coord : address (single f) = [before.length])
    (rebuild : f.fill (object v) = object obj)
    (replace : ∀ t, readback (toListSchema (f.fill t)) = .apply head (before ++ readback (toListSchema t) :: after)) :
    Nonempty (Child obj r d head before after focus) := by
  subst s; exact ⟨⟨sort,v,canon,view,f,coord,rebuild,replace⟩⟩

private theorem set_at_middle {X : Type} (pre : List X) (x y : X) (post : List X) :
    (pre ++ x :: post).set pre.length y = pre ++ y :: post := by
  induction pre with
  | nil => rfl
  | cons a as ih => exact congrArg (List.cons a) ih

private theorem declared_child {s : Spec} (ports : EvaluationMachineLowering.BaseSlotsFor l s)
    (g : GrammarRule) (mem : g ∈ l.terms) (plain : ¬ LanguageDef.WellSorted.UsesBareCollection g)
    {A} (ss : ParameterScopes g.params A) (xs : Args (signatureOf l) A []) (canonical : canonicalObjectArguments? xs = true)
    (pre post : List Pattern) (focus : Pattern) (at_ : pre.length ∈ s.order g.label)
    (fields : eraseConstructorArguments ss xs = pre ++ focus :: post) :
    Nonempty (Child (.op (.constructor g mem plain ss) xs) r d g.label pre post focus) := by
  obtain ⟨nm,ty,here⟩ := ports g mem pre.length at_
  let i : Fin A.length := ⟨pre.length,params_length ss ▸ (List.getElem?_eq_some_iff.mp here).1⟩
  have selected : (port ss i).param = .simple nm (.base ty) := Option.some.inj ((port_param ss i).symm.trans here)
  obtain ⟨arity,transparent⟩ := port_simple _ selected
  let op : (Sig l r d).Op (.base g.category) := .inl (.constructor g mem plain ss)
  let args : Args (Sig l r d) A [] := toFamilyArgs (embedArgs xs)
  let f := PartTransfer.frame op args i
  let v := argumentsAt xs i
  have child : erase v = focus := by
    have read := actual_port ss xs i
    rw [fields,transparent] at read
    simpa [i,v] using (Option.some.inj (show some focus = some (erase v) by simpa [i,v] using read)).symm
  have rebuilt : f.fill (object v) = object (Term.op (S := signatureOf l) (.constructor g mem plain ss) xs) := by
    have original := PartTransfer.frame_readback op args i
    exact (congrArg f.fill (object_args_at (r := r) (d := d) xs i).symm).trans original
  refine child_of_scope (s := ((A.get i).1 ++ [],(A.get i).2)) (sort := ty) (by simpa only [List.append_nil,Prod.mk.eta] using arity) v
    (canonical_port xs canonical i) child f rfl rebuilt ?_
  intro t
  have changed : readback (toListSchema (f.fill t)) = Pattern.apply g.label
      ((readArgs ss args).set i.val ((port ss i).scope.wrap (readback (toListSchema t)))) :=
    congrArg (Pattern.apply g.label) (readArgs_replace ss args i t)
  rw [changed,transparent]
  have raw : readArgs ss args = eraseConstructorArguments ss xs := by
    unfold readArgs args
    rw [list_args_roundtrip,readbackConstructorArguments_embed]
  rw [raw,fields]
  exact congrArg (Pattern.apply g.label) (set_at_middle pre focus _ post)

/-- Erasing a canonical intrinsic object to a constructor application
identifies its actual declaration, even when some siblings bind names. -/
theorem child_of_application {s : Spec} (ports : EvaluationMachineLowering.BaseSlotsFor l s)
    {root : TypeExpr} (obj : Term (signatureOf l) [] root) (canonical : CanonicalObject obj)
    (head : String) (pre post : List Pattern) (focus : Pattern) (at_ : pre.length ∈ s.order head)
    (seen : erase obj = .apply head (pre ++ focus :: post)) :
    Nonempty (Child obj r d head pre post focus) := by
  cases obj with
  | var v => exact nomatch v
  | op op xs =>
    cases op with
    | constructor g mem plain ss =>
      obtain ⟨rfl,parts⟩ := Pattern.apply.inj seen
      rw [CanonicalObject,canonicalObject?] at canonical
      exact declared_child ports g mem plain ss xs (Bool.and_eq_true_iff.mp canonical).2 pre post focus at_ parts
    | collectionConstructor | collection => cases seen
    | subst => simp [CanonicalObject,canonicalObject?] at canonical
    | lambda | multiLambda =>
      cases xs with | cons v tail => cases tail using @Args.casesOn (signatureOf l); cases seen

#print axioms child_of_application
end Mettapedia.GSLT.Compilation.EvaluationScopedFocusReadback
