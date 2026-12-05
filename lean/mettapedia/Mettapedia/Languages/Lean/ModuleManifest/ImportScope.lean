module

public import Lean.Setup

/-!
# Logical scope of Lean imports

Each import acts on declaration access in a modular client. Alternate paths
join their permissions. Read the ordered occurrences from the compiled header.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.ModuleManifest

/-- Visible data can independently include private names and re-export public names. -/
inductive ImportScope where
  | absent
  | visible (readPrivate reexport : Bool)
  deriving DecidableEq, Repr, Inhabited

namespace ImportScope

def hasData : ImportScope → Bool
  | .absent => false
  | .visible .. => true

def readsPrivate : ImportScope → Bool
  | .absent => false
  | .visible p _ => p

def reexports : ImportScope → Bool
  | .absent => false
  | .visible _ e => e

/-- The access obtained from either import path. -/
def join : ImportScope → ImportScope → ImportScope
  | .absent, right => right
  | left, .absent => left
  | .visible p e, .visible q f => .visible (p || q) (e || f)

theorem join_assoc (a b c : ImportScope) : (a.join b).join c = a.join (b.join c) := by
  cases a <;> cases b <;> cases c <;> simp [join, Bool.or_assoc]

theorem join_comm (a b : ImportScope) : a.join b = b.join a := by
  cases a <;> cases b <;> simp [join, Bool.or_comm]

theorem join_self (scope : ImportScope) : scope.join scope = scope := by
  cases scope <;> simp [join]

/-- Logical artefact access along one occurrence in a modular header. -/
def follow (scope : ImportScope) (isExported importAll : Bool) : ImportScope :=
  match scope with
  | .absent => .absent
  | .visible p e =>
      if isExported || p then .visible (p && importAll) (e && isExported) else .absent

theorem hasData_follow (scope : ImportScope) (exported all : Bool) :
    (scope.follow exported all).hasData = (scope.hasData && (exported || scope.readsPrivate)) := by
  cases scope with
  | absent => rfl
  | visible p e => cases p <;> cases exported <;> rfl

theorem readsPrivate_follow (scope : ImportScope) (exported all : Bool) :
    (scope.follow exported all).readsPrivate = (scope.readsPrivate && all) := by
  cases scope with
  | absent => rfl
  | visible p e => cases p <;> cases exported <;> rfl

theorem reexports_follow (scope : ImportScope) (exported all : Bool) :
    (scope.follow exported all).reexports = (scope.reexports && exported) := by
  cases scope with
  | absent => rfl
  | visible p e => cases p <;> cases e <;> cases exported <;> rfl

/-- Merging permissions before the next edge gives the same scope as following
each path and then merging. -/
theorem follow_join (a b : ImportScope) (exported all : Bool) :
    (a.join b).follow exported all = (a.follow exported all).join (b.follow exported all) := by
  cases a with
  | absent => rfl
  | visible p e =>
    cases b with
    | absent => cases p <;> cases exported <;> rfl
    | visible q f => cases p <;> cases q <;> cases exported <;> simp [join, follow]

def followPath (scope : ImportScope) (path : List Lean.Import) : ImportScope :=
  path.foldl (fun current edge => current.follow edge.isExported edge.importAll) scope

theorem followPath_append (scope : ImportScope) (left right : List Lean.Import) :
    scope.followPath (left ++ right) = (scope.followPath left).followPath right := by
  exact List.foldl_append

theorem followPath_join (a b : ImportScope) (path : List Lean.Import) :
    (a.join b).followPath path = (a.followPath path).join (b.followPath path) := by
  induction path generalizing a b with
  | nil => rfl
  | cons edge rest ih =>
    simp only [followPath, List.foldl_cons, follow_join]
    exact ih _ _

theorem reexports_followPath (scope : ImportScope) (path : List Lean.Import) :
    (scope.followPath path).reexports = (scope.reexports && path.all (·.isExported)) := by
  induction path generalizing scope with
  | nil => simp [followPath]
  | cons edge rest ih =>
    change ((scope.follow edge.isExported edge.importAll).followPath rest).reexports = _
    rw [ih, reexports_follow]
    simp only [List.all_cons, Bool.and_assoc]

theorem readsPrivate_followPath (scope : ImportScope) (path : List Lean.Import) :
    (scope.followPath path).readsPrivate = (scope.readsPrivate && path.all (·.importAll)) := by
  induction path generalizing scope with
  | nil => simp [followPath]
  | cons edge rest ih =>
    change ((scope.follow edge.isExported edge.importAll).followPath rest).readsPrivate = _
    rw [ih, readsPrivate_follow]
    simp only [List.all_cons, Bool.and_assoc]

/-- Observe the names available in the module's own context. -/
def localScope : ImportScope → ImportScope
  | .absent => .absent
  | .visible p _ => .visible p false

theorem localScope_join (a b : ImportScope) :
    (a.join b).localScope = a.localScope.join b.localScope := by
  cases a <;> cases b <;> rfl

theorem localScope_follow (scope : ImportScope) (exported all : Bool) :
    (scope.follow exported all).localScope = scope.localScope.follow exported all := by
  cases scope with
  | absent => rfl
  | visible p e => cases p <;> cases exported <;> rfl

theorem localScope_followPath (scope : ImportScope) (path : List Lean.Import) :
    (scope.followPath path).localScope = scope.localScope.followPath path := by
  induction path generalizing scope with
  | nil => rfl
  | cons edge rest ih =>
    change ((scope.follow edge.isExported edge.importAll).followPath rest).localScope = _
    rw [ih, localScope_follow]
    rfl

/-- In the modular root's local scope a direct import may be made nonpublic
without changing the local declaration access along that path. -/
theorem localScope_public_to_private (all : Bool) (tail : List Lean.Import) :
    (((.visible true true : ImportScope).follow true all).followPath tail).localScope =
      (((.visible true true : ImportScope).follow false all).followPath tail).localScope := by
  rw [localScope_followPath, localScope_followPath]
  rfl

end ImportScope
end Mettapedia.Languages.Lean.ModuleManifest
