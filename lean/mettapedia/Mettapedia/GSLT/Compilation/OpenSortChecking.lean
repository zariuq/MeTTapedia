module

public import Mettapedia.GSLT.Compilation.OpenSortConstraints
public import Mettapedia.GSLT.Compilation.Uniform.TypingClauses
public import Mettapedia.GSLT.LanguageDef.WellSortedChecker

/-! # Checking an expected sort with an inferred ambient context

The algorithm reads a concrete expected sort top down. A free name and a
de Bruijn index beyond the known binder prefix impose a requirement on a
shared assignment. The loose-index key is its distance beyond that prefix,
so it is stable when a subterm moves beneath another local binder.
-/


@[expose] public section

namespace Mettapedia.GSLT.Compilation.OpenSortChecking

open Mettapedia.OSLF.MeTTaIL.Syntax
open LanguageDef.WellSorted

def lookup (free : FreeTypeContext) (extra : List TypeExpr) : Assignment
  | .free name => free name
  | .loose i => extra[i]?

mutual
  def generate (L : LanguageDef.Source) (bound : List TypeExpr) (p : Pattern) (T : TypeExpr) : Constraint :=
    match p with
    | .bvar i =>
      if i < bound.length then .test (bound[i]? == some T) else .hasSort (.loose (i-bound.length)) T
    | .fvar name => .hasSort (.free name) T
    | .apply head args =>
      Constraint.choose (fun rule => .guard
        (rule.label == head && T == .base rule.category && !usesBareCollection? rule)
        (fun _ => genArgs L bound args rule.params)) L.terms
    | .lambda _ body =>
      match T with
      | .arrow domain codomain => generate L (domain::bound) body codomain
      | _ => .test false
    | .multiLambda n _ body =>
      match T with
      | .arrow (.multiBinder domain) codomain => generate L (List.replicate n domain ++ bound) body codomain
      | _ => .test false
    | .subst .. => .test false
    | .collection kind elems rest =>
      let direct := match T with
        | .collection actual elem => Constraint.both (.test (actual == kind)) (genElems L bound elems elem)
        | _ => .test false
      let authored := Constraint.choose (fun rule =>
        match bareCollectionElementType? rule kind T with
        | some elem => genElems L bound elems elem
        | none => .test false) L.terms
      .both (.test rest.isNone) (.either direct authored)

  def genArgs (L : LanguageDef.Source) (bound : List TypeExpr) : List Pattern → List TermParam → Constraint
    | [], [] => .test true
    | p :: ps, param :: params =>
      match parameterType? param with
      | some T => .both (.both (.test (matchesParameterRepresentation? param p)) (generate L bound p T))
          (genArgs L bound ps params)
      | none => .test false
    | _, _ => .test false

  def genElems (L : LanguageDef.Source) (bound : List TypeExpr) : List Pattern → TypeExpr → Constraint
    | [], _ => .test true
    | x :: xs, T => .both (generate L bound x T) (genElems L bound xs T)
end

private theorem args_correct (L : LanguageDef.Source) (bound extra : List TypeExpr) (free : FreeTypeContext)
    (args : List Pattern) (params : List TermParam)
    (ih : ∀ p ∈ args, ∀ T, (generate L bound p T).holds (lookup free extra) =
      checkHasType L free (bound ++ extra) p T) :
    (genArgs L bound args params).holds (lookup free extra) = checkArgumentsHaveTypes L free (bound ++ extra) args params := by
  induction args generalizing params with
  | nil => cases params <;> rfl
  | cons p ps tail =>
    cases params with
    | nil => rfl
    | cons param params =>
      cases h : parameterType? param with
      | none => simp [genArgs, checkArgumentsHaveTypes, h, Constraint.holds]
      | some T =>
        simp only [genArgs, checkArgumentsHaveTypes, h, Constraint.holds,
          ih p (.head ps) T, tail params (fun q inTail => ih q (.tail _ inTail))]

private theorem elems_correct (L : LanguageDef.Source) (bound extra : List TypeExpr) (free : FreeTypeContext)
    (ps : List Pattern) (T : TypeExpr)
    (ih : ∀ p ∈ ps, ∀ A, (generate L bound p A).holds (lookup free extra) =
      checkHasType L free (bound ++ extra) p A) :
    (genElems L bound ps T).holds (lookup free extra) = checkElementsHaveType L free (bound ++ extra) ps T := by
  induction ps with
  | nil => rfl
  | cons p ps tail =>
    simp only [genElems, checkElementsHaveType, Constraint.holds, ih p (.head ps) T,
      tail (fun q member => ih q (.tail _ member))]

theorem generate_correct (L : LanguageDef.Source) (free : FreeTypeContext) (extra bound : List TypeExpr)
    (p : Pattern) (T : TypeExpr) :
    (generate L bound p T).holds (lookup free extra) = checkHasType L free (bound ++ extra) p T := by
  induction p using Pattern.inductionOn generalizing bound T with
  | hbvar i =>
    by_cases inside : i < bound.length
    · simp [generate, checkHasType, Constraint.holds, inside, List.getElem?_append_left inside]
    · simp [generate, checkHasType, Constraint.holds, inside, lookup, List.getElem?_append_right (Nat.le_of_not_gt inside)]
  | hfvar name => rfl
  | happly head args ih =>
    simp only [generate, checkHasType, Constraint.holds_choose]
    apply List.any_congr rfl
    intro rule
    simp only [Constraint.holds_guard, args_correct L bound extra free args rule.params (fun q mem A => ih q mem bound A)]
  | hlambda _ body ih =>
    cases T <;> simp [generate, checkHasType, Constraint.holds, ih]
  | hmultiLambda n _ body ih =>
    cases T with
    | arrow domain codomain =>
      cases domain <;> simp [generate, checkHasType, Constraint.holds, ih, List.append_assoc]
    | base _ | collection _ _ | multiBinder _ => rfl
  | hsubst => rfl
  | hcollection kind elems rest ih =>
    have elements := fun A => elems_correct L bound extra free elems A (fun q mem U => ih q mem bound U)
    have authored : (Constraint.choose (fun rule => match bareCollectionElementType? rule kind T with
        | some A => genElems L bound elems A | none => .test false) L.terms).holds (lookup free extra) =
        L.terms.any (fun rule => match bareCollectionElementType? rule kind T with
        | some A => checkElementsHaveType L free (bound ++ extra) elems A | none => false) := by
      rw [Constraint.holds_choose]
      apply List.any_congr rfl
      intro rule
      cases bareCollectionElementType? rule kind T with
      | none => rfl
      | some A => exact elements A
    simp only [generate, checkHasType, Constraint.holds, authored]
    cases T <;> simp [Constraint.holds, elements] <;> congr 2

def width : Store → Nat
  | [] => 0
  | (.free _,_) :: tail => width tail
  | (.loose i,_) :: tail => max (i+1) (width tail)

private theorem loose_lt_width {e : Store} {i : Nat} {T : TypeExpr} (found : (.loose i,T) ∈ e) :
    i < width e := by
  induction e with
  | nil => cases found
  | cons entry tail ih =>
    rcases entry with ⟨k,A⟩
    cases k with
    | free name =>
      rcases List.mem_cons.mp found with eq | mem
      · cases eq
      · exact ih mem
    | loose j =>
      simp only [width]
      rcases List.mem_cons.mp found with eq | mem
      · cases eq; omega
      · have smaller := ih mem; omega

/-- Reconstruct an explicit context. Unconstrained holes in its finite
suffix may be filled with any sort. -/
def contexts (e : Store) (filler : TypeExpr) : FreeTypeContext × List TypeExpr :=
  (fun name => e.lookup (.free name), List.ofFn (fun i : Fin (width e) => (e.lookup (.loose i.val)).getD filler))

theorem contexts_agree (e : Store) (filler : TypeExpr) :
    Constraint.Agrees (lookup (contexts e filler).1 (contexts e filler).2) e := by
  intro k T found
  cases k with
  | free name => exact found
  | loose i =>
    have mem : (Key.loose i,T) ∈ e := by
      obtain ⟨before, after, rfl, _⟩ := List.lookup_eq_some_iff.mp found
      simp
    have small := loose_lt_width mem
    simp [lookup, contexts, small, found]

/-- Constraints already supplied by a caller are retained on every branch.
An empty store asks the existential type query used by the compiler. -/
def acceptsFrom (known : Store) (L : LanguageDef.Source) (bound : List TypeExpr) (p : Pattern) (T : TypeExpr) : Bool :=
  ((generate L bound p T).first known some).isSome

theorem acceptsFrom_iff (known : Store) (L : LanguageDef.Source) (bound : List TypeExpr) (p : Pattern) (T : TypeExpr) :
    acceptsFrom known L bound p T = true ↔
      ∃ (free : FreeTypeContext) (extra : List TypeExpr), Constraint.Agrees (lookup free extra) known ∧
        checkHasType L free (bound ++ extra) p T = true := by
  rw [acceptsFrom, Constraint.first_solution, List.isSome_head?, ←List.isEmpty_eq_false_iff,
    List.isEmpty_eq_false_iff_exists_mem]
  constructor
  · rintro ⟨e, member⟩
    let env := contexts e T
    obtain ⟨agrees, correct⟩ := (Constraint.solve_iff _ known _).mp ⟨e,member,contexts_agree e T⟩
    exact ⟨env.1,env.2,agrees,(generate_correct _ _ _ _ _ _).symm.trans correct⟩
  · rintro ⟨free, extra, agrees, typed⟩
    rw [←generate_correct] at typed
    obtain ⟨e, member, _⟩ := (Constraint.solve_iff _ known (lookup free extra)).mpr ⟨agrees,typed⟩
    exact ⟨e,member⟩

def accepts := acceptsFrom []

theorem accepts_iff (L : LanguageDef.Source) (bound : List TypeExpr) (p : Pattern) (T : TypeExpr) :
    accepts L bound p T = true ↔
      ∃ (free : FreeTypeContext) (extra : List TypeExpr), checkHasType L free (bound ++ extra) p T = true := by
  simp [accepts, acceptsFrom_iff, Constraint.Agrees]

/-- Return one actual typing context of the open term. Holes unconstrained
by the term use the expected sort as their filler. -/
def inferContext? (L : LanguageDef.Source) (bound : List TypeExpr) (p : Pattern) (T : TypeExpr) :
    Option (FreeTypeContext × List TypeExpr) :=
  ((generate L bound p T).first [] some).map (contexts · T)

theorem inferred_checks {L : LanguageDef.Source} {bound : List TypeExpr} {p : Pattern} {T : TypeExpr}
    {env : FreeTypeContext × List TypeExpr} (answer : inferContext? L bound p T = some env) :
    checkHasType L env.1 (bound ++ env.2) p T = true := by
  rw [inferContext?, Constraint.first_solution] at answer
  obtain ⟨e, first, rfl⟩ := Option.map_eq_some_iff.mp answer
  rw [← generate_correct]
  exact ((Constraint.solve_iff _ [] _).mp ⟨e,List.mem_of_mem_head? first,contexts_agree e T⟩).2

open Mettapedia.GSLT.Compilation.Uniform.TypingClauses Mettapedia.GSLT.Compilation.Uniform.DemandTransformation
open RootRewritesOnTheStep (encode)

/-- On every object pattern, checking shared sort requirements is equivalent
to the emitted unification relation, with no restriction on free names or loose indices. -/
theorem open_iff_compiled {L : LanguageDef.Source} {R program} (typed : TypedProgram L R program)
    (bound : List TypeExpr) (p : Pattern) (T : TypeExpr) (object : isObjectPattern p = true) :
    accepts L bound p T = true ↔
      Derives R program typedRelation (.app (contextRow bound) (.app (encode p.eraseBinderMetadata) (typeRow T)))
        (.sym 0) := by
  rw [accepts_iff, typed_eraseBinderMetadata_iff typed]
  exact exists_congr fun _ => exists_congr fun _ => checkHasType_eq_true_iff object

end Mettapedia.GSLT.Compilation.OpenSortChecking
