module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.ActingBisimulation
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.Growing
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.Quotation
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Contextual
public import Mettapedia.OSLF.Syntax.ContextualRigidReflection

/-!
# Reflection with native binding

A language reads a closed, sorted binding term as a transform, or leaves
it as ordinary data. A description has no open schematic variables.
There may be any number of binders in it, and its reading may have
higher-order local variables of any declared arities. Descriptions are
embedded in every declaration frame by the same rigid inclusion that
keeps object substitution and has empty metavariable support.

The canonical opening extends the ambient declarations by a fresh copy
of the local ones. Every choice of images for both families gives the
expected output, including terms containing local applications under
binders. In particular neither family captures the other.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.Acting.HigherOrder

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Interface (Frames)
open Interface.Frames (Frame contextual)
open Contextual (Terms declarations canonicalOpening copair)

variable {S : Signature} {sort : S.Srt} {O : Type}

/-- Readings are partial, so that malformed descriptions remain data. -/
abbrev Reader (S : Signature) (sort : S.Srt) :=
  Term S [] sort → Option (Mode × Rule (Terms S))

def atom (tree : Term S [] sort) (a : Frame S) : Terms S a :=
  observe (Rigid.includeTerm a.arity tree)

def description (tree : Term S [] sort) (mode : Mode) (r : Rule (Terms S)) :
    Transform (contextual S) where
  mode := mode
  rule := r
  atom := atom tree
  closed := fun {_ _} σ => congrArg observe (Rigid.instantiate_include σ tree)

theorem atom_injective (a : Frame S) : Function.Injective (fun tree : Term S [] sort => atom tree a) :=
  fun x y h => Rigid.include_injective a.arity x y (observe_injective h)

theorem no_unknowns (tree : Term S [] sort) (a : Frame S) :
    support (atom tree a).2.2 = [] :=
  Rigid.support_include a.arity tree

/-- Embedding commutes with filling an object binder. -/
theorem fill (a : Frame S) {arg : S.Srt} (body : Term S [arg] sort) (x : Term S [] arg) :
    atom (inst body x) a = observe (inst (Rigid.includeTerm a.arity body)
      (Rigid.includeTerm a.arity x)) :=
  congrArg observe (Rigid.include_inst a.arity body x)

def language (read : Reader S sort) : Language (contextual S) where
  reads := {t | ∃ tree mode r, read tree = some (mode,r) ∧ description tree mode r = t}
  unique := by
    rintro _ ⟨tree, m, r, h, rfl⟩ _ ⟨other, n, q, k, rfl⟩ a eq
    obtain rfl := atom_injective (sort := sort) a (show atom tree a = atom other a from eq)
    rw [h] at k
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj k)
    rfl

theorem reads_iff (read : Reader S sort) (tree : Term S [] sort) (a : Frame S)
    (t : Transform (contextual S)) :
    t ∈ (language read).reads ∧ t.atom a = atom tree a ↔
      ∃ mode r, read tree = some (mode,r) ∧ t = description tree mode r := by
  constructor
  · rintro ⟨⟨other,m,r,h,rfl⟩,eq⟩
    obtain rfl := atom_injective (sort := sort) a (show atom other a = atom tree a from eq)
    exact ⟨m,r,h,rfl⟩
  · rintro ⟨m,r,h,rfl⟩
    exact ⟨⟨tree,m,r,h,rfl⟩,rfl⟩

/-- No firing at the occurrence of an unreadable description. -/
theorem inert {read : Reader S sort} {tree : Term S [] sort} (bad : read tree = none)
    {s : State (Terms S) O} {o : O} (literal : s.label o = atom tree s.frame)
    (consistent : (contextual S).Solvable s.knowledge) (t : Transform (contextual S))
    (licensed : t ∈ (language read).reads) : ¬ t.Known s o := by
  intro known
  obtain ⟨b, σ, solves⟩ := consistent
  have eq : t.atom b = instantiateObservation σ (s.label o) := known b σ solves
  rw [literal] at eq
  have constant : instantiateObservation σ (atom tree s.frame) = atom tree b :=
    congrArg observe (Rigid.instantiate_include σ tree)
  obtain ⟨_,_,accepted,_⟩ := (reads_iff read tree b t).mp ⟨licensed,eq.trans constant⟩
  rw [bad] at accepted
  cases accepted

variable (t : Transform (contextual S)) (s : State (Terms S) O) (own : O)
  (selection : Selection O) (seen : List (Finset O))

/-- Fresh declarations in the same frame extension as the ordinary step. -/
def choose : t.Choice O (declarations S) s.frame :=
  ⟨own, t.rule.locals, canonicalOpening S s.frame t.rule.locals, selection, seen⟩

theorem fresh :
    (choose t s own selection seen).firing.Fresh (contextual S) s :=
  Contextual.canonical_fresh s t.stored (Program.singletonOccurrence _)
    (choose t s own selection seen).withOwn seen

variable {B : Frame S} (outside : Assignment s.frame.arity B.arity)
  (localValues : Assignment t.rule.locals.arity B.arity)

theorem independent (x : Terms S s.frame) (y : Terms S t.rule.locals) :
    let d := choose t s own selection seen
    let joint := copair S outside localValues
    instantiateObservation joint ((contextual S).act ((declarations S).weaken d.ext) x) =
        instantiateObservation outside x ∧
      instantiateObservation joint ((contextual S).act d.opening y) =
        instantiateObservation localValues y :=
  ⟨Contextual.copair_weaken S outside localValues x,
    Contextual.copair_opening S outside localValues y⟩

variable [DecidableEq O]

/-- Every produced term is the local instance of its source, including
higher-order applications beneath any number of object binders. -/
theorem made {o : O} {p : Terms S t.rule.locals}
    (ad : (choose t s own selection seen).firing.Admits (contextual S) s)
    (pair : (o,p) ∈ selection.made.zip t.rule.body.produce) :
    instantiateObservation (copair S outside localValues)
      (((choose t s own selection seen).firing.result (contextual S) s).label o) =
      instantiateObservation localValues p := by
  let d := choose t s own selection seen
  have made : d.firing.selection.made = selection.made := by
    cases h : t.mode <;> simp [d, choose, Transform.Choice.firing, Transform.Choice.withOwn, h]
  have written : (d.firing.opened (contextual S)).produce =
      t.rule.body.produce.map ((contextual S).act d.opening) := by
    cases h : t.mode <;>
      simp [Firing.opened, RuleInstance.map, Transform.Choice.firing, Transform.stored, h]
  have produced : (o,(contextual S).act d.opening p) ∈
      d.firing.selection.made.zip (d.firing.opened (contextual S)).produce := by
    erw [made, written, List.zip_map_right]
    exact List.mem_map.mpr ⟨(o,p),pair,rfl⟩
  erw [d.firing.result_label_made (s := s) ad.1 produced]
  exact Contextual.copair_opening S outside localValues p

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.Acting.HigherOrder
