module

public import Mettapedia.Languages.Lean.ModuleManifest.ExportSupport

/-!
# Checked logical import closure

Each row joins the scopes granted by a few witnessed routes. Closure under
direct imports proves that these routes account for all declaration access.
Executable phases also depend on the loader's ordered visits.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.ModuleManifest.LogicalClosure

open _root_.Lean (Name Import)
open ExportSupport (Headers allEnabled readPath)

def Subscope (a b : ImportScope) : Prop := a.join b = b

private theorem bottom (a : ImportScope) : Subscope .absent a := rfl

private theorem trans {a b c : ImportScope} (ab : Subscope a b) (bc : Subscope b c) :
    Subscope a c := by
  unfold Subscope at *
  rw [← bc, ← ImportScope.join_assoc, ab]

private theorem join_below {a b c : ImportScope} (ac : Subscope a c) (bc : Subscope b c) :
    Subscope (a.join b) c := by
  unfold Subscope at *
  rw [ImportScope.join_assoc, bc, ac]

private theorem follow_below {a b : ImportScope} (ab : Subscope a b) (edge : Import) :
    Subscope (a.follow edge.isExported edge.importAll) (b.follow edge.isExported edge.importAll) := by
  change a.join b = b at ab
  unfold Subscope
  rw [← ImportScope.follow_join, ab]

abbrev View := Name → ImportScope

def rootScope : ImportScope := .visible true true

structure Closed (header : Headers) (root : Name) (view : View) : Prop where
  root_access : Subscope rootScope (view root)
  edge_access (source : Name) (edge : Import) (occurs : edge ∈ header source) :
    Subscope ((view source).follow edge.isExported edge.importAll) (view edge.module)

/-- Checking each occurrence suffices to cover paths of arbitrary length. -/
theorem Closed.covers {header : Headers} {root : Name} {view : View}
    (closed : Closed header root view) {source target : Name} {scope : ImportScope}
    (start : Subscope scope (view source)) {positions : List Nat} {edges : List Import}
    (route : readPath header allEnabled source positions = some (target, edges)) :
    Subscope (scope.followPath edges) (view target) := by
  induction positions generalizing source target scope edges with
  | nil =>
    simp only [readPath, Option.some.injEq, Prod.mk.injEq] at route
    rcases route with ⟨rfl, rfl⟩
    exact start
  | cons i tail ih =>
    cases found : (header source)[i]? with
    | none => simp [readPath, found] at route
    | some edge =>
      cases more : readPath header allEnabled edge.module tail with
      | none => simp [readPath, found, more] at route
      | some rest =>
        obtain ⟨destination, imports⟩ := rest
        simp [readPath, found, more, allEnabled] at route
        rcases route with ⟨rfl, rfl⟩
        exact ih (trans (follow_below start edge)
          (closed.edge_access source edge (Array.mem_of_getElem? found))) more

structure Row where
  scope : ImportScope
  routes : List (List Nat)

abbrev Certificate := Std.HashMap Name Row

def Certificate.view (certificate : Certificate) : View := fun target =>
  (certificate[target]?.map (·.scope)).getD .absent

def readRoute (header : Headers) (root target : Name) (positions : List Nat) : Option ImportScope := do
  let (provider, edges) ← readPath header allEnabled root positions
  if provider == target then some (rootScope.followPath edges) else none

def readRoutes (header : Headers) (root target : Name) (routes : List (List Nat)) : Option ImportScope :=
  routes.foldlM (fun acc positions => (readRoute header root target positions).map acc.join) .absent

def subscopeB (a b : ImportScope) : Bool := a.join b == b

theorem subscopeB_eq {a b : ImportScope} : subscopeB a b = true ↔ Subscope a b := beq_iff_eq

def check (header : Headers) (root : Name) (certificate : Certificate) : Bool :=
  subscopeB rootScope (certificate.view root) &&
    certificate.toList.all fun (target, row) =>
      readRoutes header root target row.routes == some row.scope &&
      (header target).all fun edge =>
        subscopeB (row.scope.follow edge.isExported edge.importAll) (certificate.view edge.module)

private theorem row_checked {header : Headers} {root target : Name} {certificate : Certificate}
    (checked : check header root certificate = true) {row : Row}
    (entry : certificate[target]? = some row) :
    readRoutes header root target row.routes = some row.scope ∧
      ∀ edge ∈ header target,
        Subscope (row.scope.follow edge.isExported edge.importAll) (certificate.view edge.module) := by
  have listed := Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr entry
  have bits := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 _ listed)
  exact ⟨beq_iff_eq.mp bits.1, fun edge occurs =>
    subscopeB_eq.mp (Array.all_eq_true_iff_forall_mem.mp bits.2 edge occurs)⟩

theorem check_closed {header : Headers} {root : Name} {certificate : Certificate}
    (checked : check header root certificate = true) : Closed header root certificate.view := by
  refine ⟨subscopeB_eq.mp (Bool.and_eq_true_iff.mp checked).1, ?_⟩
  intro source edge occurs
  cases entry : certificate[source]? with
  | none =>
    simpa only [Certificate.view, entry, Option.map, Option.getD, ImportScope.follow] using
      bottom (certificate.view edge.module)
  | some row =>
    simpa only [Certificate.view, entry, Option.map, Option.getD] using
      (row_checked checked entry).2 edge occurs

private theorem readRoute_below {header : Headers} {root target : Name} {view : View}
    (closed : Closed header root view) {positions : List Nat} {scope : ImportScope}
    (checked : readRoute header root target positions = some scope) : Subscope scope (view target) := by
  unfold readRoute at checked
  cases route : readPath header allEnabled root positions with
  | none => simp [route] at checked
  | some result =>
    obtain ⟨provider, edges⟩ := result
    by_cases same : provider = target
    · subst provider
      have result : rootScope.followPath edges = scope := by simpa [route] using checked
      exact result ▸ closed.covers closed.root_access route
    · simp [route, same] at checked

private theorem fold_routes_below {header : Headers} {root target : Name} {view : View}
    (closed : Closed header root view) (routes : List (List Nat)) {acc scope : ImportScope}
    (lower : Subscope acc (view target))
    (checked : routes.foldlM (fun s positions => (readRoute header root target positions).map s.join)
      acc = some scope) : Subscope scope (view target) := by
  induction routes generalizing acc with
  | nil => exact Option.some.inj checked ▸ lower
  | cons positions rest ih =>
    cases route : readRoute header root target positions with
    | none => simp [List.foldlM_cons, route] at checked
    | some observed =>
      exact ih (join_below lower (readRoute_below closed route))
        (by simpa [List.foldlM_cons, route] using checked)

/-- A successful receipt computes the least view closed under logical imports.
It can use any finite selection of valid routes whose scopes jointly suffice. -/
theorem check_least {header : Headers} {root : Name} {certificate : Certificate}
    (checked : check header root certificate = true) {other : View}
    (closed : Closed header root other) (target : Name) : Subscope (certificate.view target) (other target) := by
  cases entry : certificate[target]? with
  | none =>
    simpa only [Certificate.view, entry, Option.map, Option.getD] using bottom (other target)
  | some row =>
    simpa only [Certificate.view, entry, Option.map, Option.getD] using
      fold_routes_below closed row.routes (bottom _) (row_checked checked entry).1

def logicalEdge (edge : Import) : Name × Bool × Bool :=
  (edge.module, edge.isExported, edge.importAll)

private theorem Closed.transport {before after : Headers} {root : Name} {view : View}
    (closed : Closed before root view)
    (included : ∀ source, view source ≠ .absent → ∀ key,
      key ∈ (after source).map logicalEdge → key ∈ (before source).map logicalEdge) :
    Closed after root view := by
  refine ⟨closed.root_access, ?_⟩
  intro source edge occurs
  by_cases absent : view source = .absent
  · simpa only [absent, ImportScope.follow] using bottom (view edge.module)
  have inAfter : logicalEdge edge ∈ (after source).map logicalEdge :=
    Array.mem_map.mpr ⟨edge, occurs, rfl⟩
  obtain ⟨original, present, key⟩ := Array.mem_map.mp (included source absent (logicalEdge edge) inAfter)
  simp only [logicalEdge, Prod.mk.injEq] at key
  rw [← key.1, ← key.2.1, ← key.2.2]
  exact closed.edge_access source original present

/-- Declaration access keeps the same result when observed providers keep
their logical edges. The routes and executable import visits can differ. -/
theorem checked_views_eq_of_visible_edges {before after : Headers} {root : Name} {a b : Certificate}
    (same : ∀ source, b.view source ≠ .absent → ∀ key,
      key ∈ (before source).map logicalEdge ↔ key ∈ (after source).map logicalEdge)
    (ha : check before root a = true) (hb : check after root b = true) : a.view = b.view := by
  have ab := check_least ha ((check_closed hb).transport
    fun source visible key => (same source visible key).mp)
  have ba := check_least hb ((check_closed ha).transport fun source visible key => by
    apply (same source ?_ key).mpr
    intro absent
    have order := ab source
    rw [Subscope, absent] at order
    apply visible
    cases scope : a.view source <;> simp [scope, ImportScope.join] at order ⊢)
  funext target
  exact (ba target).symm.trans ((ImportScope.join_comm _ _).trans (ab target))

/-- Declaration access depends on the logical edges. Reordering imports
or changing their `meta` flags can require different route witnesses. -/
theorem checked_views_eq {before after : Headers} {root : Name} {a b : Certificate}
    (same : ∀ source key, key ∈ (before source).map logicalEdge ↔ key ∈ (after source).map logicalEdge)
    (ha : check before root a = true) (hb : check after root b = true) : a.view = b.view :=
  checked_views_eq_of_visible_edges (fun source _ => same source) ha hb

namespace Controls

private def header : Headers := fun name =>
  if name == `Root then #[{ module := `Shared },
    { module := `Shared, isExported := false, importAll := true }]
  else if name == `Shared then #[{ module := `Leaf, isExported := false }]
  else #[]

example : readRoutes header `Root `Shared [[0], [1]] = some (.visible true true) := by
  simp [readRoutes, readRoute, readPath, allEnabled, header, rootScope,
    ImportScope.followPath, ImportScope.follow, ImportScope.join]

example : readRoute header `Root `Leaf [1, 0] = some (.visible false false) := by
  simp [readRoute, readPath, allEnabled, header, rootScope, ImportScope.followPath, ImportScope.follow]

example : readRoute header `Root `Leaf [0, 0] = some .absent := by
  simp [readRoute, readPath, allEnabled, header, rootScope, ImportScope.followPath, ImportScope.follow]

example : readRoute header `Root `Leaf [2, 0] = none := by
  simp [readRoute, readPath, allEnabled, header]

example : readRoute header `Root `Leaf [1] = none := by
  simp [readRoute, readPath, allEnabled, header]

private def rootOnly : Certificate := (∅ : Certificate).insert `Root ⟨rootScope, [[]]⟩

private def oneImport (origin : Name) : Headers := fun name =>
  if name == origin then #[{ module := `Leaf }] else #[]

private theorem rootOnly_toList : rootOnly.toList = [(`Root, ⟨rootScope, [[]]⟩)] := by
  apply List.Perm.eq_singleton
  change ((∅ : Certificate).insert `Root ⟨rootScope, [[]]⟩).toList.Perm _
  simpa only [Std.HashMap.toList_empty, List.filter_nil] using
    (Std.HashMap.toList_insert_perm (m := (∅ : Certificate))
      (k := `Root) (v := {scope := rootScope, routes := [[]]}))

example : check (oneImport `Elsewhere) `Root rootOnly = true := by
  rw [check, rootOnly_toList]
  simp [oneImport, rootOnly, Certificate.view, subscopeB, rootScope,
    readRoutes, readRoute, readPath, ImportScope.followPath, ImportScope.join]

example : check (oneImport `Root) `Root rootOnly = false := by
  rw [check, rootOnly_toList]
  simp [oneImport, rootOnly, Certificate.view, subscopeB, rootScope,
    readRoutes, readRoute, readPath, ImportScope.followPath, ImportScope.join, ImportScope.follow,
    Std.HashMap.getElem?_insert]

end Controls

end Mettapedia.Languages.Lean.ModuleManifest.LogicalClosure
