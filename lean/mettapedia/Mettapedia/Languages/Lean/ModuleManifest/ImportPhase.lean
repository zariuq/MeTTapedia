module

public import Mettapedia.Languages.Lean.ModuleManifest.ImportScope

/-!
# Execution phases along modular import paths

This is the path semantics for the exported Lean environment. A visible
meta import requests compile-time IR along its descendants. An `import all`
grants both phases at its endpoint. Declaration access can be joined
independently within each class of paths.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.ModuleManifest

/-- Once a path requests transitive IR, it retains that request through
subsequent imports, including those that carry no declaration data. -/
def requestsMetaIR (inherited : Bool) (scope : ImportScope) (isMeta : Bool) : Bool :=
  inherited || (scope.hasData && isMeta)

namespace ImportScope

def enterMeta (scope : ImportScope) : Option ImportScope :=
  if requestsMetaIR false scope true then some scope else none

theorem enterMeta_join (a b : ImportScope) :
    (a.join b).enterMeta = Option.merge join a.enterMeta b.enterMeta := by
  cases a <;> cases b <;> rfl

theorem enterMeta_getD (scope : ImportScope) : scope.enterMeta.getD .absent = scope := by
  cases scope <;> rfl

end ImportScope

/-- The two classes of paths retain separate logical scopes.
`some .absent` records a path that carries IR and no declarations. -/
structure ImportAccess where
  ordinary : ImportScope
  throughMeta : Option ImportScope
  deriving DecidableEq, Repr, Inhabited

namespace ImportAccess

def ofPath (scope : ImportScope) (metaIR : Bool) : ImportAccess :=
  if metaIR then ⟨.absent, some scope⟩ else ⟨scope, none⟩

def root : ImportAccess := ofPath (.visible true true) false

def missing : ImportAccess := ⟨.absent, none⟩

def join (a b : ImportAccess) : ImportAccess :=
  ⟨a.ordinary.join b.ordinary, Option.merge ImportScope.join a.throughMeta b.throughMeta⟩

def logical (access : ImportAccess) : ImportScope :=
  access.ordinary.join (access.throughMeta.getD .absent)

/-- The union of the executable phases at the path endpoints. -/
def irPhases (access : ImportAccess) : Option Lean.IRPhases :=
  if access.logical.readsPrivate then some .all
  else match access.ordinary.hasData, access.throughMeta.isSome with
    | true, true => some .all
    | true, false => some .runtime
    | false, true => some .comptime
    | false, false => none

def follow (access : ImportAccess) (edge : Lean.Import) : ImportAccess :=
  let step := fun scope : ImportScope => scope.follow edge.isExported edge.importAll
  let ordinary := step access.ordinary
  let inherited := access.throughMeta.map step
  if edge.isMeta then ⟨.absent, Option.merge ImportScope.join ordinary.enterMeta inherited⟩
  else ⟨ordinary, inherited⟩

theorem follow_ofPath (scope : ImportScope) (metaIR : Bool) (edge : Lean.Import) :
    (ofPath scope metaIR).follow edge =
      ofPath (scope.follow edge.isExported edge.importAll)
        (requestsMetaIR metaIR (scope.follow edge.isExported edge.importAll) edge.isMeta) := by
  cases metaIR <;> cases h : edge.isMeta <;> cases next : scope.follow edge.isExported edge.importAll <;>
    simp [ofPath, follow, requestsMetaIR, h, next, ImportScope.enterMeta, ImportScope.hasData,
      Option.merge] <;> rfl

private theorem merge_assoc (a b c : Option ImportScope) :
    Option.merge ImportScope.join (Option.merge ImportScope.join a b) c =
      Option.merge ImportScope.join a (Option.merge ImportScope.join b c) := by
  cases a <;> cases b <;> cases c <;> simp only [Option.merge, ImportScope.join_assoc]

private theorem merge_comm (a b : Option ImportScope) :
    Option.merge ImportScope.join a b = Option.merge ImportScope.join b a := by
  cases a <;> cases b <;> simp only [Option.merge, ImportScope.join_comm]

private theorem merge_shuffle (a b c d : Option ImportScope) :
    Option.merge ImportScope.join (Option.merge ImportScope.join a b) (Option.merge ImportScope.join c d) =
      Option.merge ImportScope.join (Option.merge ImportScope.join a c) (Option.merge ImportScope.join b d) := by
  simp only [merge_assoc]
  rw [← merge_assoc b c d, merge_comm b c, merge_assoc]

theorem join_assoc (a b c : ImportAccess) : (a.join b).join c = a.join (b.join c) := by
  cases a; cases b; cases c
  simp only [join, ImportScope.join_assoc, merge_assoc]

theorem join_comm (a b : ImportAccess) : a.join b = b.join a := by
  cases a; cases b
  simp only [join, ImportScope.join_comm, merge_comm]

theorem join_self (a : ImportAccess) : a.join a = a := by
  rcases a with ⟨ordinary, _ | metaScope⟩ <;> simp only [join, Option.merge, ImportScope.join_self]

private theorem map_merge (a b : Option ImportScope) (exported all : Bool) :
    (Option.merge ImportScope.join a b).map (fun s => s.follow exported all) =
      Option.merge ImportScope.join (a.map fun s => s.follow exported all)
        (b.map fun s => s.follow exported all) := by
  cases a <;> cases b <;> simp only [Option.merge, Option.map, ImportScope.follow_join]

private theorem absent_join (scope : ImportScope) : ImportScope.absent.join scope = scope := rfl

/-- An edge acts on phase-separated joins. -/
theorem follow_join (a b : ImportAccess) (edge : Lean.Import) :
    (a.join b).follow edge = (a.follow edge).join (b.follow edge) := by
  cases h : edge.isMeta <;>
    simp only [follow, join, h, Bool.false_eq_true, ite_false, ite_true, ImportScope.follow_join,
      ImportScope.enterMeta_join, map_merge, merge_shuffle, absent_join]

private theorem getD_merge (a b : Option ImportScope) :
    (Option.merge ImportScope.join a b).getD .absent = (a.getD .absent).join (b.getD .absent) := by
  cases a with
  | none => cases b <;> rfl
  | some a => cases b with
    | none => cases a <;> rfl
    | some b => rfl

theorem logical_join (a b : ImportAccess) :
    (a.join b).logical = a.logical.join b.logical := by
  simp only [logical, join, getD_merge, ImportScope.join_assoc]
  rw [← ImportScope.join_assoc b.ordinary, ImportScope.join_comm b.ordinary
    (a.throughMeta.getD .absent), ImportScope.join_assoc]

private theorem getD_map (metaScope : Option ImportScope) (exported all : Bool) :
    (metaScope.map fun s => s.follow exported all).getD .absent =
      (metaScope.getD .absent).follow exported all := by
  cases metaScope <;> rfl

theorem logical_follow (access : ImportAccess) (edge : Lean.Import) :
    (access.follow edge).logical = access.logical.follow edge.isExported edge.importAll := by
  cases h : edge.isMeta <;>
    simp only [follow, logical, h, Bool.false_eq_true, ite_false, ite_true, getD_merge, getD_map,
      ImportScope.enterMeta_getD, ImportScope.follow_join, absent_join]

def followPath (access : ImportAccess) (path : List Lean.Import) : ImportAccess :=
  path.foldl follow access

theorem followPath_join (a b : ImportAccess) (path : List Lean.Import) :
    (a.join b).followPath path = (a.followPath path).join (b.followPath path) := by
  induction path generalizing a b with
  | nil => rfl
  | cons edge rest ih =>
    simp only [followPath, List.foldl_cons, follow_join]
    exact ih _ _

theorem logical_followPath (access : ImportAccess) (path : List Lean.Import) :
    (access.followPath path).logical = access.logical.followPath path := by
  induction path generalizing access with
  | nil => rfl
  | cons edge rest ih =>
    change ((access.follow edge).followPath rest).logical = _
    rw [ih, logical_follow]
    rfl

/-- The current visible names and executable phases do not determine the
next executable phases. A private edge can distinguish two merged path views. -/
theorem phase_does_not_factor (provider : Lean.Name) :
    ¬ ∃ update : ImportScope → Bool → Option Lean.IRPhases → Option Lean.IRPhases,
      ∀ access : ImportAccess,
        update access.logical access.throughMeta.isSome access.irPhases =
          (access.follow { module := provider, isExported := false }).irPhases := by
  rintro ⟨update, determines⟩
  have less := determines ⟨.visible false true, some (.visible true false)⟩
  have more := determines ⟨.visible true true, some (.visible true false)⟩
  change update (.visible true true) true (some .all) = some .comptime at less
  change update (.visible true true) true (some .all) = some .all at more
  cases less.symm.trans more

/-- Even the ordered provider names and the combined logical scope of two
imports cannot recover their executable phases. A public ordinary occurrence
can be paired with an internal meta occurrence of the very same provider. -/
theorem direct_phases_do_not_factor_through_names_and_scope (provider : Lean.Name) :
    ¬ ∃ classify : List Lean.Name → ImportScope → Option Lean.IRPhases,
      ∀ first second : Lean.Import, first.module = second.module →
        classify [first.module, second.module] ((root.follow first).join (root.follow second)).logical =
          ((root.follow first).join (root.follow second)).irPhases := by
  rintro ⟨classify, determines⟩
  let ordinary : Lean.Import := { module := provider, isExported := true }
  let internalMeta : Lean.Import := { module := provider, isExported := false, isMeta := true }
  have runtime := determines ordinary ordinary rfl
  have both := determines ordinary internalMeta rfl
  change classify [provider, provider] (.visible false true) = some .runtime at runtime
  change classify [provider, provider] (.visible false true) = some .all at both
  cases runtime.symm.trans both

end ImportAccess
end Mettapedia.Languages.Lean.ModuleManifest
