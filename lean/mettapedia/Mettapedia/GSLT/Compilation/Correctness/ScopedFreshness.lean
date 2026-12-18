module

public import Mettapedia.GSLT.Compilation.Correctness.BinderFreshness
public import Mettapedia.GSLT.LanguageDef.ModuleSource.LexicalNames

/-!
# Resolving the two names in a freshness condition

The name on the left first refers to a declared parameter. Otherwise
a label on a clause binder introduces a dependency restriction. The
subject of a condition cannot supply that binder itself. A shadowing
abstraction in the subject protects just the expression beneath it.

The remaining named slots are explicit commitments of the declaration.
At each occurrence their arguments are exactly those read by the core.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource

namespace LocalFreshness

theorem declared (dir : CoreReduction.Direction) {r : RewriteRule} {x : String} {a : TypeExpr}
    (parameter : (x,a) ∈ r.typeContext) (p : Pattern) :
    retain dir r (.freshness ⟨x,p⟩) := by
  have known : r.typeContext.any (fun y => y.1 == x) :=
    List.any_eq_true.mpr ⟨(x,a),parameter,by simp⟩
  have no (m : String) : ¬CoreReduction.exposed (anchors dir r) ⟨x,p⟩ m := by
    intro active
    obtain ⟨_,_,test⟩ := List.any_eq_true.mp active
    obtain ⟨⟨owner,label,i⟩,member,check⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp test).2
    have same := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp check).1).2
    have free := (List.mem_filter.mp (List.mem_filter.mp member).1).2
    simp [same,known] at free
  simp [retain,remaining,CoreReduction.boundFreshness,CoreReduction.localGuard,no]

theorem subjects (dir : CoreReduction.Direction) (r : RewriteRule) (x : String) (p : Pattern) :
    anchors dir {r with premises := .freshness ⟨x,p⟩ :: r.premises} = anchors dir r := by
  cases dir <;> rfl

/-- A local abstraction supplies the first parameter independently of
its display. The slot stays hidden under every alpha-renaming. -/
theorem shadow (x m : String) (label : Option String) :
    CoreReduction.exposed [(m,x,0)] ⟨x,.lambda label (.fvar m)⟩ m = false := by
  simp [CoreReduction.exposed,CoreReduction.sites,CoreReduction.applicationAt]


/-- The source classification agrees with the actual location computed
when a subject supplies a prefix of a capture's binder arguments. Only
the number of those arguments matters. -/
theorem emitted_slot {i rank width : Nat} (atRank : i + 1 + rank = width)
    (start : Nat) (x m : String) (labels : List String) (free : m ∉ labels) :
    CoreReduction.exposed [(m,x,rank)]
      ⟨x,.multiLambda labels.length labels (.fvar m)⟩ m ↔
      labels.length ≤ ReferenceStep.Guard.Support.slot width start labels.length i := by
  rw [ReferenceStep.Guard.Support.exposed atRank]
  simp [CoreReduction.exposed,CoreReduction.sites,free,CoreReduction.applicationAt]

theorem anchored {labels : CoreReduction.Anchors} {x m : String} {i : Nat}
    (localName : (m,x,i) ∈ labels) :
    CoreReduction.localGuard labels ⟨x,.apply "Pair" [.fvar m,.fvar x]⟩ := by
  refine List.any_eq_true.mpr ⟨m,by simp [CoreReduction.bindNames,CoreReduction.bindNamesList,
    Pattern.freeFvarNames,Pattern.freeFvarNamesList],?_⟩
  refine List.any_eq_true.mpr ⟨⟨m,.left,[0],[]⟩,by simp [CoreReduction.sites,CoreReduction.siteList],?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨by simp [CoreReduction.applicationAt,Pattern.evalHead], List.any_eq_true.mpr ⟨(m,x,i),localName,by simp⟩⟩

theorem self {labels : CoreReduction.Anchors} {x m : String} {i : Nat}
    (localName : (m,x,i) ∈ labels) :
    CoreReduction.conflict labels (.freshness ⟨x,.apply "Pair" [.fvar m,.fvar x]⟩) = some x := by
  simp [CoreReduction.conflict,anchored localName,CoreReduction.bindNames,CoreReduction.bindNamesList,
    Pattern.freeFvarNames,Pattern.freeFvarNamesList]

theorem constructor (labels : CoreReduction.Anchors) (x : String) :
    CoreReduction.conflict labels (.freshness ⟨x,.apply x []⟩) = none := by
  simp [CoreReduction.conflict,CoreReduction.bindNames,CoreReduction.bindNamesList,Pattern.freeFvarNames,Pattern.freeFvarNamesList]

theorem lexical {labels : CoreReduction.Anchors} {x m : String} {i : Nat}
    (localName : (m,x,i) ∈ labels) (visible bound : List String) :
    let subject : Pattern := .apply "Pair" [.fvar m,.fvar x]
    Lexical.readPremise visible (m :: bound) labels (.freshness ⟨x,subject⟩) =
      .freshness ⟨x,subject⟩ := by
  simp [Lexical.readPremise,anchored localName,Lexical.raw,Lexical.rawList,List.findIdx?_cons]
  split <;> simp [Pattern.resolveNullary]

end LocalFreshness

namespace BinderArguments

theorem anchored_arguments {a : Labelled} {p : Place} {js : List Nat}
    (fixed : a.anchored) (selected : a.atPlace p = some js) (sort : TypeExpr) :
    CoreReduction.arguments ⟨p.name,a.labels,a.sorts,sort⟩ p.labels a.anchored =
      some (js.map Pattern.bvar) := by
  simp [Labelled.atPlace,Option.bind_eq_some_iff,fixed] at selected
  exact (occurrence _ _ _ _).mpr ⟨by simp [select,selected.2.1],fun _ => selected.2.1⟩

theorem retained_names (dir : Orientation) (r : RewriteRule) (home : Place) (places : List Place) (x : String)
    (variableName : ¬r.premises.any (fun p => LocalFreshness.retain dir r p && nameAtCall x p))
    (binding : home.request r = none)
    (constrained : CoreReduction.excluded (LocalFreshness.anchors dir r) r.premises x ≠ []) :
    let a := dependencies dir r home places x
    a.anchored ∧ a = home.binding (CoreReduction.excluded (LocalFreshness.anchors dir r) r.premises x) := by
  simp [dependencies,variableName,binding,Place.binding,constrained]

end BinderArguments

end Mettapedia.GSLT.Compilation.Correctness

#print axioms Mettapedia.GSLT.Compilation.Correctness.LocalFreshness.declared
#print axioms Mettapedia.GSLT.Compilation.Correctness.LocalFreshness.lexical
#print axioms Mettapedia.GSLT.Compilation.Correctness.LocalFreshness.emitted_slot
#print axioms Mettapedia.GSLT.Compilation.Correctness.BinderArguments.anchored_arguments
#print axioms Mettapedia.GSLT.Compilation.Correctness.BinderArguments.retained_names
