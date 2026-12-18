module

public import Mettapedia.Languages.MeTTa.HE.AdmissionReads
public import Mettapedia.Languages.MeTTa.HE.ScalarValueCasts
public import Mettapedia.Languages.MeTTa.HE.Spec.ScopedArgumentPlans

/-!
# Calling a fixed arrow with ready literals

The argument guard consumes a list of already delivered atoms. A positive
answer gives the full source applicability derivation, followed by the
ordinary argument casts. It cannot grant permission to move evaluation of
a source expression ahead of selection. The proof uses the scoped type
lookup, so its closure under changes to the space must be demonstrated at
the operator. The body and its results are still live.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed.ScalarCallAdmission

open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open Spec.Type Spec.Match.Merge

/-- A custom grounded value may carry a type name also used by a primitive.
The primitive test deliberately requires the corresponding representation. -/
def scalar : Atom → Option String
  | .grounded (.int _) => some "Number"
  | .grounded (.bool _) => some "Bool"
  | .grounded (.string _) => some "String"
  | _ => none

def ready : List Atom → List Atom → Bool
  | [], [] => true
  | v :: vs, .symbol name :: ts => scalar v == some name && ready vs ts
  | _, _ => false

variable {space : Space} {a : Atom} {name : String}

theorem scalar_facts (hit : scalar a = some name) :
    ∃ value, a = .grounded value ∧
      IntrinsicGroundedTypeRel value (.symbol name) ∧
      name ≠ "%Undefined%" ∧ name ≠ "Atom" ∧ name ≠ "Grounded" := by
  cases a with
  | grounded v =>
    cases v with
    | int n =>
      obtain rfl : "Number" = name := Option.some.inj hit
      exact ⟨_, rfl, .int n, by decide, by decide, by decide⟩
    | bool b =>
      obtain rfl : "Bool" = name := Option.some.inj hit
      exact ⟨_, rfl, .bool b, by decide, by decide, by decide⟩
    | string s =>
      obtain rfl : "String" = name := Option.some.inj hit
      exact ⟨_, rfl, .string s, by decide, by decide, by decide⟩
    | custom => contradiction
  | _ => contradiction

theorem neutral (hit : scalar a = some name) :
    NeutralArgument scopedLookup space a (.symbol name) (.symbol name) := by
  obtain ⟨v, rfl, ty, regular, actual, _⟩ := scalar_facts hit
  refine ⟨scoped_lookup_singleton (.groundedKnown ty (by simpa [Atom.undefinedType] using regular))
    (by rfl), fun b => same_symbol_type_match name b regular actual, ?_⟩
  intro before after relation
  cases relation with
  | structural _ _ _ _ matched merged =>
    cases matched
    exact mergeRel_empty_right_eq merged
  | _ => rfl

variable {args formals : List Atom} {frame : Frame} {policy : Policy}

theorem all_neutral (ok : ready args formals = true) :
    NeutralArguments scopedLookup space args formals := by
  induction args generalizing formals with
  | nil => cases formals with
    | nil => exact .nil
    | cons => contradiction
  | cons a rest ih =>
    cases formals with
    | nil => contradiction
    | cons ty types =>
      cases ty with
      | symbol n =>
        simp only [ready, Bool.and_eq_true, beq_iff_eq] at ok
        exact .cons (neutral ok.1) (ih ok.2)
      | _ => contradiction

theorem check_by_kind (e : Atom) (scope : List String) (pos : Nat)
    (ok : ready args formals = true) :
    AdmissionArgumentsRel KindArgumentAdmissionRel space (scopedLookup scope space)
      policy e pos args formals [frame] [frame] [] := by
  induction args generalizing formals pos with
  | nil => cases formals with
    | nil => exact .nil
    | cons => contradiction
  | cons a rest ih =>
    cases formals with
    | nil => contradiction
    | cons ty types =>
      cases ty with
      | symbol n =>
        simp only [ready, Bool.and_eq_true, beq_iff_eq] at ok
        obtain ⟨v, rfl, _, _, notAtom, notKind⟩ := scalar_facts ok.1
        have row := neutral (space := space) ok.1
        have one : KindArgumentAdmissionRel space (scopedLookup scope space) policy e
            (.grounded v) (.symbol n) pos frame [frame] [] := by
          refine .inferred ?_ (.cons ((row.answers _ _ _).mpr rfl)
            (.cons (.accepted (.unchanged
              (frame.preserved_type_match policy (row.acceptsSame _)))) .nil) .nil)
          intro k kind
          cases kind
          exact ArgumentKindCut.not_of_ne (by simpa [Atom.atomType] using notAtom)
            (by simpa [Atom.groundedType] using notKind)
        exact .cons (AdmissionFramesRel.single one) (ih (pos + 1) ok.2)
      | _ => contradiction

/-- The selected frame is the caller's own. This is the application
check on the original arguments, independent of all later effects. -/
theorem select (op : Atom) (sig : SelectedTypePolicy) (p : Policy) (b : Frame)
    (live : List Atom) (scope : List String) (service : ArgumentService)
    (role : service = .historical ∨ service = kindArgumentService)
    (ok : ready args sig.argumentTypes = true)
    (operator : StorageTypesRel space op [sig.functionType])
    (closed : Spec.Type.Presentation.TypeSubst.typeVars sig.functionType = []) :
    service.selection space scopedLookup p live scope (.expression (op :: args)) op
      Atom.undefinedType b (.selected sig [b]) := by
  have found := scoped_lookup_singleton (expected := Atom.undefinedType) operator closed
  rcases role with rfl | rfl
  · exact ⟨_, (found _ _ _).mpr rfl, .selected
      ((all_neutral ok).application (Or.inl rfl)) (by simp)⟩
  · exact ⟨_, (found _ _ _).mpr rfl, .selected
      (.checked rfl (check_by_kind _ _ _ ok) (.cons (.accepted
        (.unchanged (b.preserved_type_match p (.undefinedLeft _ _)))) .nil)) (by simp)⟩

theorem cast {Context World : Type} (env : WorldEnvironment Context World)
    (lookup : env.lookup = scopedLookup) (context : Context) (world : World)
    (p : Policy) (live : List Atom) (scope : List String)
    (b : Frame) (v : GroundedValue) (hit : scalar (.grounded v) = some name) :
    Stateful.AtomRel env context world live scope (.grounded v) (.symbol name) b
      [(.grounded v, b)] world (policy := p) := by
  obtain ⟨_, _, _, regular, actual, ground⟩ := scalar_facts hit
  apply Stateful.scalar_from_query _ _ _ _ _ _ _ _ _ regular actual ground
  rw [lookup]
  exact ((neutral hit).answers _ _ _).mpr rfl

/-- All argument demands remain in scope during each earlier cast.
Successful primitive casts yield exactly the original packet with the
caller's frame and world, including repeated argument values. -/
theorem packet {Context World : Type} (env : WorldEnvironment Context World)
    (lookup : env.lookup = scopedLookup) (context : Context) (world : World)
    (p : Policy) (live : List Atom) (scope : List String) (b : Frame)
    (ok : ready args formals = true) :
    Stateful.ArgumentsRel env context world live scope
      ((args.map Entry.Value.ofAtom).zip formals) b
      [(Entry.Value.argumentPacket (args.map Entry.Value.ofAtom), b)] world (policy := p) := by
  induction args generalizing formals live with
  | nil => exact .nil
  | cons a rest ih =>
    cases formals with
    | nil => contradiction
    | cons ty types =>
      cases ty with
      | symbol n =>
        simp only [ready, Bool.and_eq_true, beq_iff_eq] at ok
        obtain ⟨v, rfl, _⟩ := scalar_facts ok.1
        let later := (rest.map Entry.Value.ofAtom).zip types
        have first := cast env lookup context world p (argumentScope later ++ live)
          scope b v ok.1
        have done : Stateful.ArgumentBranchesRel env context world live scope (.grounded v)
            later [] [] world (policy := p) := .nil
        have branches := Stateful.ArgumentBranchesRel.continuing
          (head := (.grounded v, b)) (by simp [ArgumentStopped])
          (ih ((Entry.Value.grounded v).erase :: live) ok.2) done
        simp only [List.map_cons, Entry.Value.ofAtom, List.zip_cons_cons]
        apply Stateful.ArgumentsRel.cons first
        simpa [argumentPrepend_packet, later, Entry.Value.ofAtom] using branches
      | _ => contradiction

/-- An earlier changed error already answers the call. Later arguments
are in its live scope but cannot be evaluated to decide whether to discard
the error. This also applies when that later computation has no results. -/
theorem earlier_error {Context World : Type} {env : WorldEnvironment Context World}
    {context : Context} {world next : World} {p : Policy}
    {live : List Atom} {scope : List String} {b : Frame}
    {head : ArgumentRequest} {later : List ArgumentRequest} {error : Result}
    (evaluated : Stateful.AtomRel env context world (argumentScope later ++ live)
      scope head.1 head.2 b [error] next (policy := p))
    (changed : ArgumentStopped head.1 error) :
    Stateful.ArgumentsRel env context world live scope (head :: later) b [error]
      next (policy := p) :=
  .cons evaluated (.stopped changed .nil)

theorem unchanged_error_is_data (a : Entry.Value) (b : Frame) :
    ¬ ArgumentStopped a (a, b) := by
  simp [ArgumentStopped]

/-- A direct module import contributes the occurrences after its inherited
prefix. Two imports can contain the same declaration independently. -/
def visible (root : List Atom) (imports : List (List Atom × Nat)) : Space :=
  ⟨root ++ imports.flatMap (fun module => module.1.drop module.2)⟩

/-- Carry one declaration across index buckets. Stop immediately on a
second hit, including an identical occurrence. -/
def single (subject : Atom) : Option Atom → List Atom → Option Atom
  | saved, [] => saved
  | saved, row :: rows =>
    match annotationType? subject row with
    | none => single subject saved rows
    | some t => match saved with
      | none => single subject (some t) rows
      | some _ => none

theorem single_iff (subject : Atom) (saved : Option Atom) (rows : List Atom) (t : Atom) :
    single subject saved rows = some t ↔
      saved.toList ++ rows.filterMap (annotationType? subject) = [t] := by
  induction rows generalizing saved with
  | nil => cases saved <;> simp [single]
  | cons a rest ih =>
    cases h : annotationType? subject a with
    | none => simp [single, h, ih]
    | some x => cases saved <;> simp [single, h, ih]

/-- Every bucket must preserve exact subject occurrences. Indices may
prune other heads, with the exposed subject chains in visibility order. -/
def Covers (subject : Atom) (buckets : List (List Atom)) (s : Space) : Prop :=
  buckets.flatMap (fun bucket => bucket.filterMap (annotationType? subject)) =
    s.atoms.filterMap (annotationType? subject)

theorem direct_imports (subject : Atom) (root : List Atom) (imports : List (List Atom × Nat)) :
    Covers subject (root :: imports.map (fun entry => entry.1.drop entry.2))
      (visible root imports) := by
  simp only [Covers, visible, List.flatMap_cons, List.filterMap_append]
  congr 1
  induction imports with
  | nil => rfl
  | cons entry rest ih =>
    simp only [List.map_cons, List.flatMap_cons, List.filterMap_append, ih]

theorem lookup {head : String} {buckets : List (List Atom)} {ty : Atom}
    (exactRows : Covers (.symbol head) buckets space)
    (hit : single (.symbol head) none buckets.flatten = some ty) :
    StorageTypesRel space (.symbol head) [ty] := by
  have one := (single_iff _ _ _ _).mp hit
  simp only [Option.toList_none, List.nil_append, List.filterMap_flatten] at one
  have stored := AnnotationTypesRel.complete (.symbol head) space.atoms
  rw [← exactRows, List.flatMap_def, one] at stored
  exact .symbolKnown stored (by simp)

theorem imported (op : String) (sig : SelectedTypePolicy) (p : Policy) (b : Frame)
    (live : List Atom) (scope : List String) (service : ArgumentService)
    (role : service = .historical ∨ service = kindArgumentService)
    (ok : ready args sig.argumentTypes = true)
    (root : List Atom) (imports : List (List Atom × Nat))
    (hit : single (.symbol op) none
      (root :: imports.map (fun entry => entry.1.drop entry.2)).flatten = some sig.functionType)
    (closed : Spec.Type.Presentation.TypeSubst.typeVars sig.functionType = []) :
    service.selection (visible root imports) scopedLookup p live scope
      (.expression (.symbol op :: args)) (.symbol op)
      Atom.undefinedType b (.selected sig [b]) :=
  select _ sig p b live scope service role ok (lookup (direct_imports _ _ _) hit) closed

theorem visible_copies :
    let op := Atom.symbol "f"
    let ty := Atom.expression [.symbol "->", .symbol "Number", .symbol "Bool"]
    let row := Atom.expression [.symbol ":", op, ty]
    single op none (visible [] [([row], 1), ([row], 0)]).atoms = some ty ∧
    single op none (visible [] [([row], 0), ([row], 0)]).atoms = none ∧
    single op none (visible [] [([row], 1)]).atoms = none := by decide

theorem literals :
    ready [.grounded (.int 3), .grounded (.bool false), .grounded (.string "x")]
      [.symbol "Number", .symbol "Bool", .symbol "String"] = true := by decide

theorem decline :
    ready [.grounded (.custom "Number" "3")] [.symbol "Number"] = false ∧
    ready [.expression [.symbol "+", .grounded (.int 1), .grounded (.int 2)]]
      [.symbol "Number"] = false ∧
    ready [.grounded (.int 3)] [.symbol "Bool"] = false ∧
    ready [.grounded (.int 3)] [.var "type"] = false ∧
    ready [.grounded (.int 3)] [] = false := by decide

end Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed.ScalarCallAdmission
