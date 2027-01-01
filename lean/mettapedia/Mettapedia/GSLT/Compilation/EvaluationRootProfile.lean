module

public import Mettapedia.GSLT.Compilation.EvaluationContractionSelection

/-! # Checks for root-only evaluation of ranked ground terms

The declared constructors at the root sort supply a finite alphabet of
label/arity pairs. Ground trees over this alphabet may have unbounded depth.
A rewrite can return a matched variable, including a properly nested
subtree. Its result schema must use constructors in the alphabet, and
its variables must be supplied by the input match.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering
namespace RootExecution
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match (Bindings applyBindings isMatchCorrectAux isMatchCorrectListAux)
open Mettapedia.OSLF.MeTTaIL.Substitution (freeVars)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.Control (Declaration TermView)
open Mettapedia.GSLT.Control.AuthoredEvaluation (Machine SourceStep Spec)
open Administration

abbrev Alphabet := List (String × Nat)

def alphabet (guest : LanguageDef.Source) (sort : String) : Alphabet :=
  guest.terms.filterMap fun g => if g.category = sort then some (g.label,g.params.length) else none

mutual
  def ranked (names : Alphabet) (allowVariables : Bool) : Pattern → Bool
    | .fvar _ => allowVariables
    | .apply head args => names.contains (head,args.length) && rankedList names allowVariables args
    | _ => false
  def rankedList (names : Alphabet) (allowVariables : Bool) : List Pattern → Bool
    | [] => true
    | p :: ps => ranked names allowVariables p && rankedList names allowVariables ps
end

abbrev Ground (names : Alphabet) (p : Pattern) := ranked names false p = true

protected theorem rankedList_iff {a : Alphabet} {allow : Bool} (xs : List Pattern) :
    rankedList a allow xs = true ↔ ∀ x ∈ xs, ranked a allow x = true := by
  induction xs with
  | nil => simp [rankedList]
  | cons x xs ih => simp [rankedList,ih]
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.RootExecution (rankedList_iff)

theorem ground_root {a : Alphabet} {p : Pattern} (ground : Ground a p) :
    ∃ head args, p = .apply head args ∧ (head,args.length) ∈ a := by
  cases p with
  | apply c xs => exact ⟨c,xs,rfl,List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp ground).1⟩
  | _ => simp [Ground,ranked] at ground

private theorem captured_ground {a : Alphabet} (b : Bindings) (p : Pattern)
    (plain : isMatchCorrectAux p = true) (tree : Ground a (applyBindings b p)) :
    ∀ x ∈ freeVars p, Ground a (applyBindings b (.fvar x)) := by
  induction p using Pattern.inductionOn with
  | hbvar => simp [freeVars]
  | hfvar name => simpa [freeVars] using tree
  | happly head args children =>
    intro x member
    rw [freeVars] at member
    obtain ⟨arg,inside,below⟩ := List.mem_flatMap.mp member
    have parts := (Mettapedia.OSLF.MeTTaIL.MatchSpec.isMatchCorrectListAux_iff_forall args).mp plain
    change ranked a false (applyBindings b (.apply head args)) = true at tree
    rw [applyBindings,ranked,Bool.and_eq_true] at tree
    exact children arg inside (parts arg inside) ((rankedList_iff _).mp tree.2 _ (List.mem_map_of_mem inside)) x below
  | hlambda | hmultiLambda | hsubst | hcollection => simp [isMatchCorrectAux] at plain

private theorem substituted_ground {a : Alphabet} (b : Bindings) (p : Pattern) (shape : ranked a true p = true)
    (values : ∀ x ∈ freeVars p, Ground a (applyBindings b (.fvar x))) : Ground a (applyBindings b p) := by
  induction p using Pattern.inductionOn with
  | hfvar name => exact values name (by simp [freeVars])
  | happly head args children =>
    obtain ⟨headOk,kids⟩ := Bool.and_eq_true_iff.mp shape
    simp only [Ground,applyBindings,ranked,List.length_map,headOk,Bool.true_and]
    apply (rankedList_iff _).mpr
    intro term inMapped
    obtain ⟨arg,member,rfl⟩ := List.mem_map.mp inMapped
    exact children arg member ((rankedList_iff _).mp kids arg member)
      (fun x inArg => values x (by rw [freeVars]; exact List.mem_flatMap.mpr ⟨arg,member,inArg⟩))
  | hbvar | hlambda | hmultiLambda | hsubst | hcollection => simp [ranked] at shape

/-- A flat rule instance takes a ranked ground input to a ground output
if its result schema is built over the same ranked alphabet. -/
theorem ranked_reduct {a : Alphabet} {r : RewriteRule} {s t : Pattern}
    (ground : Ground a s) (flat : FlatRule r) (eligible : ranked a true r.right = true) (fired : Fires r s t) :
    Ground a t := by
  obtain ⟨b,left,right⟩ := (flat.instances ..).mp fired
  rw [←right]
  exact substituted_ground b r.right eligible (fun x mem =>
    captured_ground b r.left flat.left (left ▸ ground) x (flat.covered mem))

theorem ground_children {a : Alphabet} {head : String} {xs : List Pattern} (ground : Ground a (.apply head xs)) :
    ∀ x ∈ xs, Ground a x := (rankedList_iff _).mp (Bool.and_eq_true_iff.mp ground).2

theorem ground_node {a : Alphabet} {head : String} {xs : List Pattern} (registered : (head,xs.length) ∈ a)
    (children : ∀ x ∈ xs, Ground a x) : Ground a (.apply head xs) :=
  Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr registered,(rankedList_iff _).mpr children⟩

def onlyRoots (spec : Spec) := spec.orders.all (fun row => row.positions.isEmpty)

theorem order_nil {spec : Spec} (rootOnly : onlyRoots spec = true) (head : String) : spec.order head = [] := by
  unfold Spec.order
  cases found : spec.orders.find? (fun row => row.head == head) with
  | none => rfl
  | some row => exact List.isEmpty_iff.mp (List.all_eq_true.mp rootOnly row (List.mem_of_find?_eq_some found))

private theorem trivial_order {V : TermView} [DecidableEq V.Con] {d : Declaration V}
    (empty : ∀ c, d.strict c = []) (contract : V.Term → V.Term → Prop) {s t : V.Term} :
    d.Lowered contract s t ↔ contract s t := by
  constructor
  · intro step
    induction step with
    | rule _ atRoot => exact atRoot
    | @congruence c args i q x y strict _ _ _ _ => simp [empty] at strict
  · intro atRoot
    apply Declaration.Lowered.rule (d := d) _ atRoot
    intro c args viewed i inside
    simp [empty] at inside

/-- The existing authored strategy congruence specializes to root firing
when the complete order declaration has no strict positions. -/
theorem source_step_iff {m : Machine} (rootOnly : onlyRoots m.spec = true) (env : RelationEnv) {s t : Pattern} :
    SourceStep env m.language m.spec s t ↔ m.spec.declaration.isValue s = false ∧ Fixed.Step env m.language s t := by
  unfold SourceStep
  rw [trivial_order (d := m.spec.declaration) (empty := order_nil rootOnly)]
  exact and_congr_right' (Mettapedia.GSLT.LanguageClasses.stepModulo_iff_step m.admitted.equationFree)

def closedRight (guest : LanguageDef.Source) (a : Alphabet) (head : String) :=
  guest.rewrites.all fun r => if possibleHead head r.left then ranked a true r.right else true

def headCheck (m : Machine) (n : Layout) (target : LanguageDef.Source) (sort head : String) (arity : Nat) : Bool :=
  let enter : OperandView arity n.forbidden := .whole (n.eval sort) head
  if head ∈ m.spec.values then
    selectsLayout target (n.stem ++ "Value_" ++ head) enter (.whole (n.ret sort) head)
  else
    selectsLayout target (n.stem ++ "Ready_" ++ head) enter (.whole (n.reduce sort) head) &&
    contractionTable n m.language target sort head && closedRight m.language (alphabet m.language sort) head

def haltChecked (n : Layout) (target : LanguageDef.Source) (sort : String) :=
  ((ControlShape.second (n.ret sort) (n.halt sort)).select? target).any fun r =>
    operationalRow r == operationalRow (haltRule n sort)

def finishedChecked (n : Layout) (target : LanguageDef.Source) (sort : String) :=
  target.rewrites.all fun r => !possibleHead (n.done_ sort) r.left

def check (m : Machine) (n : Layout) (target : LanguageDef.Source) (sort : String) : Bool :=
  onlyRoots m.spec && (alphabet m.language sort).all (fun (head,arity) => headCheck m n target sort head arity) &&
    haltChecked n target sort && finishedChecked n target sort

theorem check_parts {m n target sort} (h : check m n target sort = true) :
    onlyRoots m.spec = true ∧
    (∀ entry ∈ alphabet m.language sort, headCheck m n target sort entry.1 entry.2 = true) ∧
    haltChecked n target sort = true ∧ finishedChecked n target sort = true := by
  simp only [check,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨⟨⟨root,heads⟩,halt⟩,finished⟩ := h
  exact ⟨root,fun entry inside => heads entry inside,halt,finished⟩

theorem source_preserves {m n target sort} (h : check m n target sort = true) (env : RelationEnv)
    {s t : Pattern} (tree : Ground (alphabet m.language sort) s) (step : SourceStep env m.language m.spec s t) :
    Ground (alphabet m.language sort) t := by
  obtain ⟨root,checked,_,_⟩ := check_parts h
  obtain ⟨head,xs,rfl,decl⟩ := ground_root tree
  obtain ⟨notValue,witness,valid⟩ := (source_step_iff root env).mp step
  have active : head ∉ m.spec.values := of_decide_eq_false notValue
  have atHead := checked _ decl
  simp only [headCheck,active,↓reduceIte,Bool.and_eq_true] at atHead
  cases valid with
  | rule found matched passed reduced =>
    rename_i index rule init final ws
    have inGuest := List.mem_iff_getElem?.mpr ⟨index,found⟩
    have possible := possibleHead_of_matchRule matched
    have plain := flat_at_head atHead.1.2 inGuest possible
    have eligible := List.all_eq_true.mp atHead.2 rule inGuest
    simp only [possible,↓reduceIte] at eligible
    rw [plain.plain] at passed; cases passed
    exact ranked_reduct tree plain eligible ⟨plain.plain,_,matched,reduced⟩

end RootExecution
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering
