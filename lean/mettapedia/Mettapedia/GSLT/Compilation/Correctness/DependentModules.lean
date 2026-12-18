module

public import Mettapedia.GSLT.Compilation.Correctness.DependentProfiles
public import Mettapedia.GSLT.LanguageDef.ContextualOperationDeclarations
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate

/-!
# Dependent formation in a selected module

At the level of formation an inductive family provides a declaration
for its head and one per constructor. A constructor takes the family's
parameters and its own fields. Indices appear in the result and in
field types. No bound on their count or shared shape is imposed.

The projection to operation interfaces preserves the entire telescope.
Consequently imports, theory applications, joins and local values use
the ordinary module evaluator. Selected equations and rewrites remain
visible separately. This projection assigns no induction principle or
computation rule to a declaration.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentFormation

open Mettapedia.GSLT.LanguageDef
open ModuleSource
open ModuleSource.InductiveSyntax (Term Family Constructor Binder)
open ContextualOperationDeclarations (Operation Argument)
open DependentSignatures (Declaration declarations)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation (DeclName)

def interface (d : Declaration) : Operation :=
  ⟨d.name,d.arguments.map (fun b => ⟨b.name,[],b.type⟩),d.result⟩

theorem telescope_exact (d : Declaration) : (interface d).declaration = d := by
  obtain ⟨name,args,t⟩ := d
  simp [interface,Operation.declaration,List.map_map,Function.comp_def,Argument.binder,
    ContextualOperationDeclarations.abstractSort]

def interfaces (fs : List Family) : List Operation :=
  (fs.flatMap declarations).map interface

theorem signatures (fs : List Family) :
    (interfaces fs).map Operation.declaration = fs.flatMap declarations := by
  simp [interfaces,List.map_map,Function.comp_def,telescope_exact]

theorem interface_count (fs : List Family) :
    (interfaces fs).length = (fs.map fun f => 1 + f.constructors.length).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [interfaces,List.length_map,List.flatMap_cons,List.length_append,
      declarations,List.length_cons,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,Nat.add_comm f.constructors.length 1]

/-- Recover the result head and the arguments in declaration order. -/
def spine : Term → List Term → Option (String × List Term)
  | .name x,args => some (x,args)
  | .app f a,args => spine f (a :: args)
  | _,_ => none

/-- The result has the declared family, all its parameters and its
indices. Each parameter retains its original position. -/
def hasTarget (f : Family) (d : Constructor) : Bool :=
  match spine d.result [] with
  | none => false
  | some (name,args) =>
    name == f.name && args.length == f.parameters.length + f.indices.length &&
    args.take f.parameters.length == f.parameters.map (fun x => Term.name x.name)

def targets (f : Family) (d : Constructor) :=
  ∃ args, spine d.result [] = some (f.name,args) ∧
    args.length = f.parameters.length + f.indices.length ∧
    args.take f.parameters.length = f.parameters.map (fun x => Term.name x.name)

theorem hasTarget_iff (f : Family) (d : Constructor) : hasTarget f d ↔ targets f d := by
  unfold hasTarget targets
  cases spine d.result [] with
  | none => simp
  | some pair =>
    obtain ⟨name,args⟩ := pair
    simp [and_assoc]

/-- A telescope has distinct names, disjoint from all family and
constructor heads of its simultaneous block. This test is local to
the telescope. For example an index and a constructor field can
have the same name because they belong to different telescopes. -/
def telescope (globals : List String) (bs : List Binder) : Bool :=
  decide (bs.map Binder.name).Nodup && bs.all fun b => !globals.contains b.name

theorem telescope_iff (globals : List String) (bs : List Binder) :
    telescope globals bs ↔
      (bs.map Binder.name).Nodup ∧ ∀ b ∈ bs, b.name ∉ globals := by
  simp [telescope]

def blockNames (fs : List Family) := names (fs.flatMap declarations)

def permitted (fs : List Family) : Bool :=
  decide (blockNames fs).Nodup &&
    (fs.flatMap declarations).all (fun d => telescope (blockNames fs) d.arguments) &&
    fs.all fun f => f.constructors.all (hasTarget f)

structure ScopedBlock (fs : List Family) : Prop where
  unique : (blockNames fs).Nodup
  distinct : ∀ d ∈ fs.flatMap declarations, (d.arguments.map Binder.name).Nodup
  external : ∀ d ∈ fs.flatMap declarations, ∀ b ∈ d.arguments, b.name ∉ blockNames fs
  results : ∀ f ∈ fs, ∀ d ∈ f.constructors, targets f d

theorem permitted_iff (fs : List Family) : permitted fs ↔ ScopedBlock fs := by
  simp only [permitted,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,telescope_iff,hasTarget_iff]
  exact ⟨fun ⟨⟨unique,ok⟩,results⟩ =>
    ⟨unique,fun _ hd => (ok _ hd).1,fun _ hd => (ok _ hd).2,results⟩,
    fun h => ⟨⟨h.unique,fun d hd => ⟨h.distinct d hd,h.external d hd⟩⟩,h.results⟩⟩

theorem declaration_at (fs : List Family) (i : Nat) :
    ((interfaces fs)[i]?).map Operation.declaration = (fs.flatMap declarations)[i]? := by
  rw [← List.getElem?_map,signatures]

/-- Declaring a family also makes its universe visible to a client
that requests it as part of a static signature. The ordinary export
operation extends the list only if no earlier declaration supplied it.
An independent branch has a distinct origin. -/
def universeSort : Export := ⟨"Type",none⟩

/-- Formation reads the telescope from the operation table alone.
A grammar client also sees the family sorts with their instance origins.
Only the sort declarations differ between these observations. -/
inductive Exposure
  | declarations
  | grammar

def Exposure.sorts : Exposure → List Family → List Block
  | .declarations,_ => [.exports [universeSort]]
  | .grammar,fs => [.exports [universeSort],.types (fs.map fun f =>
      Mettapedia.OSLF.MeTTaIL.Syntax.TypeDecl.plain f.name)]

/-- Preserve a malformed block until the evaluator reaches it. No
prefix of the rejected block is registered or made visible. -/
def projection (mode : Exposure) : Block → List Block
  | .inductives fs =>
    if permitted fs then mode.sorts fs ++ [.operations (interfaces fs)] else [.inductives fs]
  | b => [b]

theorem projection_iff (mode : Exposure) (fs : List Family) :
    projection mode (.inductives fs) =
      mode.sorts fs ++ [.operations (interfaces fs)] ↔ ScopedBlock fs := by
  rw [← permitted_iff,projection]
  split <;> cases mode <;> simp_all [Exposure.sorts]

theorem refuses_ill_scoped (mode : Exposure) {fs : List Family} (bad : ¬ ScopedBlock fs)
    (i : Nat) (v : Value) :
    (projection mode (.inductives fs)).foldlM (applyBlock i) v =
      .error .requiresIndexedAdmission := by
  rw [projection, ite_eq_right (mt (permitted_iff _).mp bad)]
  rfl

theorem inherited_universe (i : Nat) (v : Value)
    (visible : v.entries.any (·.label == (.sort,"Type"))) :
    elaborateExport i v universeSort = .ok {v with exports := v.exports ++ ["Type"]} := by
  simp [elaborateExport,universeSort,visible]
  rfl

theorem introduces_universe (i : Nat) (v : Value)
    (absent : v.entries.any (·.label == (.sort,"Type")) = false) :
    elaborateExport i v universeSort = do
      let fresh := newItem i .sort "Type" (.sort (Mettapedia.OSLF.MeTTaIL.Syntax.TypeDecl.plain "Type"))
      let entries ← joinEntries v.entries [fresh]
      return {v with entries,exports := v.exports ++ ["Type"]} := by
  simp [elaborateExport,universeSort,absent]

mutual
def asExpression (mode : Exposure) : Expr → Expr
  | .ref x => .ref x
  | .apply f xs => .apply f (asExpressions mode xs)
  | .join a b => .join (asExpression mode a) (asExpression mode b)
  | .extend none bs => .extend none (bs.flatMap (projection mode))
  | .extend (some base) bs => .extend (some (asExpression mode base)) (bs.flatMap (projection mode))
  | .letIn x a b => .letIn x (asExpression mode a) (asExpression mode b)
termination_by structural x => x

def asExpressions (mode : Exposure) : List Expr → List Expr
  | [] => []
  | x :: xs => asExpression mode x :: asExpressions mode xs
termination_by structural xs => xs
end

def asModule (mode : Exposure) (m : ModuleSource.Module) : ModuleSource.Module :=
  {m with
    theories := m.theories.map fun t => {t with body := asExpression mode t.body}
    entry := m.entry.map fun (name,args) => (name,asExpressions mode args)}

abbrev Library := List (String × ModuleSource.Module)

def imports (mode : Exposure) (lib : Library) := lib.map fun (path,m) => (path,asModule mode m)

/-- Evaluate the actual entry, preserving operations and any additional
laws or rewrites selected by that application. -/
def select (library : Library) (m : ModuleSource.Module) (policy : ApplicationPolicy)
    (mode : Exposure := .declarations) : Except Error (String × Value) :=
  withEntry (imports mode library) (asModule mode m) (fun name v => .ok (name,v)) policy

theorem select_iff {lib : Library} {m : ModuleData} {policy : ApplicationPolicy}
    {mode : Exposure} {owner : String} {v : Value} :
    select lib m policy mode = .ok (owner,v) ↔
      ∃ (path : Path) (xs : List Expr), m.entry = some (path,xs) ∧
        applyTheory (imports mode lib) (asModule mode m) path (asExpressions mode xs) policy =
          .ok (owner,v) := by
  unfold select withEntry
  cases choice : m.entry with
  | none => simp [asModule,choice]
  | some pair =>
    obtain ⟨path,xs⟩ := pair
    have key : (asModule mode m).entry = some (path,asExpressions mode xs) := by
      simp [asModule,choice]
    rw [key]
    simp only [Option.some.injEq,Prod.mk.injEq]
    cases found : applyTheory (imports mode lib) (asModule mode m) path
        (asExpressions mode xs) policy <;>
      simp [bind,Except.bind,found]

def group (v : Value) := v.operations.map Operation.declaration

variable {H : Type}
structure Selected (E : Environment H) where
  name : String
  value : Value
  registration : Registration E.theory
  registered : install E (group value) = some registration

def resolveEntry (E : Environment H) (library : Library) (m : ModuleSource.Module)
    (policy : ApplicationPolicy := .nominal) : Option (Selected E) :=
  match select library m policy with
  | .error _ => none
  | .ok (name,value) =>
    match found : install E (group value) with
    | none => none
    | some r => some ⟨name,value,r,found⟩

variable {E : Environment H}

theorem resolveEntry_iff (library : Library) (m : ModuleSource.Module) (policy : ApplicationPolicy)
    (s : Selected E) :
    resolveEntry E library m policy = some s ↔ select library m policy = .ok (s.name,s.value) := by
  obtain ⟨name,v,r,h⟩ := s
  unfold resolveEntry
  cases picked : select library m policy with
  | error msg => simp
  | ok pair =>
    obtain ⟨owner,body⟩ := pair
    constructor
    · simp only
      split
      · intro same; contradiction
      · intro same
        cases same
        rfl
    · intro same
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj same)
      simp only
      split <;> rename_i same'
      · rw [h] at same'; contradiction
      · cases Option.some.inj (h.symm.trans same')
        rfl

theorem Selected.typed_order (s : Selected E) :
    s.registration.profiles.map Prod.fst = s.value.operations.map (fun op => E.qualify op.name) := by
  rw [installed_names E s.registered]
  simp [group,List.map_map,Function.comp_def,Operation.declaration]

theorem Selected.count (s : Selected E) :
    s.registration.profiles.length = s.value.operations.length := by
  simpa only [List.length_map] using congrArg List.length s.typed_order

theorem Selected.constructor_count (s : Selected E) (fs : List Family)
    (ok : s.value.operations = interfaces fs) :
    s.registration.profiles.length = (fs.map fun f => 1 + f.constructors.length).sum := by
  rw [s.count,ok,interface_count]

/-- Only use formation alone as the full interpretation of a pure
declaration entry. A mixed entry retains its obligations. -/
def dataOnly (s : Selected E) : Bool :=
  !s.value.operations.isEmpty && s.value.lexical.isEmpty &&
    s.value.entries.all fun item =>
      item.body == .sort (Mettapedia.OSLF.MeTTaIL.Syntax.TypeDecl.plain "Type") &&
      (E.globals "Type").isSome

def Selected.read (s : Selected E) := DependentFormation.read E (group s.value)

#print axioms permitted_iff
#print axioms declaration_at
#print axioms projection_iff
#print axioms refuses_ill_scoped
#print axioms select_iff

end Mettapedia.GSLT.Compilation.Correctness.DependentFormation

#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentFormation.signatures
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentFormation.resolveEntry_iff
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentFormation.Selected.typed_order
