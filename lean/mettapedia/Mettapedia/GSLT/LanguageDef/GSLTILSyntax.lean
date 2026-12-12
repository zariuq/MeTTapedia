module

public import Mettapedia.GSLT.LanguageDef.GSLTIL
public import Mettapedia.OSLF.MeTTaIL.ContextSubstitution

/-!
# A MeTTa-facing syntax for finite GSLT-ML programs

The indexed command calculus retains dependent source and target indices in
its proof and compilation IR.  Authors do not need to repeat those indices on
every command.  This module gives the finite calculus a small MeTTa-facing
syntax:

* `(in space (= left right))` declares a directed rule in one space;
* `(route name source target)` declares a forward operational route;
* `(= (name left) right)` declares one finite action of that route;
* `(in space state)` and `(name state)` are the corresponding commands.

The syntax deliberately does not call a route exact.  Exactness, coverage,
conservativity, and realization adequacy are proof obligations on a route, not
unchecked authoring labels.

One syntax step elaborates to one step of the typed `at`/`via` IR.  Repeated
stepping is the separate reflexive-transitive closure of this relation.
-/


@[expose] public section

namespace Mettapedia.GSLT.LanguageDef.GSLTIL.Syntax

open Mettapedia.GSLT
open Mettapedia.GSLT.LanguageDef.GSLTIL
open Mettapedia.OSLF.MeTTaIL.Syntax

/-! ## Surface commands -/

def symbol (name : String) : Pattern := .apply name []

def inSpace (space state : Pattern) : Pattern :=
  .apply "in" [space, state]

def equation (left right : Pattern) : Pattern :=
  .apply "=" [left, right]

def routeDeclAtom (name : String) (source target : Pattern) : Pattern :=
  .apply "route" [symbol name, source, target]

def routeCall (name : String) (state : Pattern) : Pattern :=
  .apply name [state]

def request (command : Pattern) : Pattern :=
  .apply "!" [command]

/-! ## Occurrence-bearing authored rows -/

/-- One directed rule authored in a named semantic space. -/
structure SpaceRule where
  occurrence : Pattern
  space : Pattern
  source : Pattern
  target : Pattern
  deriving DecidableEq

/-- One named forward route.  Stronger route kinds are admitted by separate
proof-bearing layers rather than by changing this declaration. -/
structure RouteDecl where
  occurrence : Pattern
  name : String
  sourceSpace : Pattern
  targetSpace : Pattern
  deriving DecidableEq

/-- One finite input/output row for a named route. -/
structure RouteRule where
  occurrence : Pattern
  name : String
  source : Pattern
  target : Pattern
  deriving DecidableEq

/-- The finite program visible to the syntax elaborator. -/
structure Program where
  spaceRules : List SpaceRule
  routes : List RouteDecl
  routeRules : List RouteRule

/-- The weak route kind assigned by the minimal syntax. -/
def forwardKind : Pattern := symbol "forward"

/-- The internal route identity retains the declaration occurrence and both
endpoints.  Syntax commands only name the route; elaboration restores the
redundant data needed by the dependent IR. -/
def routeIdentity (route : RouteDecl) : Pattern :=
  .apply "declared-route"
    [route.occurrence, symbol route.name, route.sourceSpace,
      route.targetSpace]

theorem routeIdentity_injective : Function.Injective routeIdentity := by
  intro first second sameIdentity
  cases first with
  | mk firstOccurrence firstName firstSource firstTarget =>
      cases second with
      | mk secondOccurrence secondName secondSource secondTarget =>
          simp [routeIdentity, symbol] at sameIdentity
          simp_all

def SpaceRule.toFibreRow (rule : SpaceRule) : FibreRow :=
  { occurrence := rule.occurrence
    stage := rule.space
    source := rule.source
    target := rule.target }

/-- Compilation retains the complete authored identity of a local rule. -/
theorem SpaceRule.toFibreRow_injective :
    Function.Injective SpaceRule.toFibreRow := by
  intro first second equal
  cases first
  cases second
  simp [SpaceRule.toFibreRow] at equal
  simp_all

def RouteDecl.withRule (route : RouteDecl) (rule : RouteRule) : TransportRow :=
  { occurrence := rule.occurrence
    kind := forwardKind
    route := routeIdentity route
    sourceStage := route.sourceSpace
    targetStage := route.targetSpace
    source := rule.source
    target := rule.target }

/-- Elaborate the authored rows to the occurrence-preserving typed IR catalog.
The declaration occurrence is part of the internal route key, so two
same-named declarations do not become one route accidentally. -/
def Program.toCatalog (program : Program) : Catalog :=
  { fibreRows := program.spaceRules.map SpaceRule.toFibreRow
    transportRows := program.routes.flatMap fun route =>
      program.routeRules.filterMap fun rule =>
        if rule.name = route.name then some (route.withRule rule) else none }

theorem mem_toCatalog_fibreRows_iff (program : Program) (row : FibreRow) :
    row ∈ program.toCatalog.fibreRows ↔
      ∃ rule ∈ program.spaceRules, rule.toFibreRow = row := by
  simp [Program.toCatalog]

theorem mem_toCatalog_transportRows_iff
    (program : Program) (row : TransportRow) :
    row ∈ program.toCatalog.transportRows ↔
      ∃ route ∈ program.routes, ∃ rule ∈ program.routeRules,
        rule.name = route.name ∧ route.withRule rule = row := by
  simp [Program.toCatalog]

/-! ## Route laws -/

/-- The finite relational action declared for one route occurrence.  The
minimal syntax permits a relation; functionality, totality, exactness, and
coverage are stronger evidence-bearing profiles. -/
def RouteMaps (program : Program) (route : RouteDecl)
    (source target : Pattern) : Prop :=
  route ∈ program.routes ∧
    ∃ rule ∈ program.routeRules,
      rule.name = route.name ∧ rule.source = source ∧ rule.target = target

/-- A declared route is the relational composite of two declared routes.
Composition is a law on the catalog, not another generating execution step. -/
structure RoutesCompose (program : Program)
    (earlier later composite : RouteDecl) : Prop where
  earlierMember : earlier ∈ program.routes
  laterMember : later ∈ program.routes
  compositeMember : composite ∈ program.routes
  middleSpace : earlier.targetSpace = later.sourceSpace
  sourceSpace : composite.sourceSpace = earlier.sourceSpace
  targetSpace : composite.targetSpace = later.targetSpace
  maps_iff : ∀ source target,
    RouteMaps program composite source target ↔
      ∃ middle,
        RouteMaps program earlier source middle ∧
          RouteMaps program later middle target

/-! ## Direct syntax semantics -/

/-- The direct one-step meaning of the MeTTa-facing forms.  It is stated
without invoking the generic language executor, so refinement below is not a
definition-by-reuse argument. -/
inductive Step (program : Program) : Pattern → Pattern → Prop where
  | inSpace {rule : SpaceRule} :
      rule ∈ program.spaceRules →
      Step program (inSpace rule.space rule.source)
        (inSpace rule.space rule.target)
  | underRoute {route : RouteDecl} {rule : SpaceRule} :
      route ∈ program.routes →
      rule ∈ program.spaceRules →
      rule.space = route.sourceSpace →
      Step program (routeCall route.name rule.source)
        (routeCall route.name rule.target)
  | applyRoute {route : RouteDecl} {rule : RouteRule} :
      route ∈ program.routes →
      rule ∈ program.routeRules →
      rule.name = route.name →
      Step program (routeCall route.name rule.source)
        (inSpace route.targetSpace rule.target)

/-- The ordinary MeTTa `!` form is only the observable request envelope for
one generating step. -/
inductive RequestStep (program : Program) : Pattern → Pattern → Prop where
  | execute {source target : Pattern} :
      Step program source target →
      RequestStep program (request source) target

theorem requestStep_iff (program : Program) (source target : Pattern) :
    RequestStep program (request source) target ↔
      Step program source target := by
  constructor
  · intro step
    cases step
    assumption
  · exact RequestStep.execute

/-- Syntax commands elaborate nondeterministically when the same public name
has several declaration occurrences.  Each declaration remains distinct in
the IR through `routeIdentity`. -/
inductive Elaborates (program : Program) : Pattern → Pattern → Prop where
  | inSpace (space state : Pattern) :
      Elaborates program (inSpace space state) (atPattern space state)
  | route {route : RouteDecl} :
      route ∈ program.routes →
      (state : Pattern) →
      Elaborates program (routeCall route.name state)
        (viaPattern forwardKind (routeIdentity route)
          route.sourceSpace route.targetSpace state)

/-- Every direct syntax step is preserved by one independently defined wire
step after elaboration. -/
theorem step_preserved (program : Program) {source target : Pattern}
    (step : Step program source target) :
    ∃ sourceIR targetIR,
      Elaborates program source sourceIR ∧
      Elaborates program target targetIR ∧
      WireStep program.toCatalog sourceIR targetIR := by
  cases step with
  | @inSpace rule ruleMember =>
      have rowMember : SpaceRule.toFibreRow rule ∈
          program.toCatalog.fibreRows :=
        (mem_toCatalog_fibreRows_iff program _).2
        ⟨_, ruleMember, rfl⟩
      refine ⟨_, _, .inSpace _ _, .inSpace _ _, ?_⟩
      simpa [SpaceRule.toFibreRow] using WireStep.fibreAt rowMember
  | @underRoute route rule routeMember ruleMember sameSpace =>
      have rowMember : SpaceRule.toFibreRow rule ∈
          program.toCatalog.fibreRows :=
        (mem_toCatalog_fibreRows_iff program _).2
          ⟨_, ruleMember, rfl⟩
      refine ⟨_, _, .route routeMember _, .route routeMember _,
        ?_⟩
      have wire := WireStep.fibreUnderVia rowMember
        forwardKind (routeIdentity route) route.targetSpace
      simpa [SpaceRule.toFibreRow, sameSpace] using wire
  | @applyRoute route rule routeMember ruleMember sameName =>
      have rowMember : _ ∈ program.toCatalog.transportRows :=
        (mem_toCatalog_transportRows_iff program _).2
          ⟨_, routeMember, _, ruleMember, sameName, rfl⟩
      refine ⟨_, _, .route routeMember _, .inSpace _ _, ?_⟩
      simpa [RouteDecl.withRule] using WireStep.applyVia rowMember

/-- On commands obtained from the syntax elaborator, the generated IR
catalog does not invent a syntax transition. -/
theorem step_reflected (program : Program)
    {source sourceIR targetIR : Pattern}
    (sourceElaboration : Elaborates program source sourceIR)
    (wire : WireStep program.toCatalog sourceIR targetIR) :
    ∃ target, Step program source target ∧
      Elaborates program target targetIR := by
  cases sourceElaboration with
  | inSpace space state =>
      have accepted := wireStep_mem_executor program.toCatalog wire
      rw [execute_at] at accepted
      simp only [List.mem_map] at accepted
      obtain ⟨next, nextMember, rfl⟩ := accepted
      obtain ⟨row, rowMember, rowStage, rowSource, rowTarget⟩ :=
        (mem_fibreTargets_iff program.toCatalog space state next).1 nextMember
      obtain ⟨rule, ruleMember, rowEquality⟩ :=
        (mem_toCatalog_fibreRows_iff program row).1 rowMember
      have ruleStage : rule.space = space := by
        calc
          rule.space = row.stage := by
            simpa [SpaceRule.toFibreRow] using
              congrArg FibreRow.stage rowEquality
          _ = space := rowStage
      have ruleSource : rule.source = state := by
        calc
          rule.source = row.source := by
            simpa [SpaceRule.toFibreRow] using
              congrArg FibreRow.source rowEquality
          _ = state := rowSource
      have ruleTarget : rule.target = next := by
        calc
          rule.target = row.target := by
            simpa [SpaceRule.toFibreRow] using
              congrArg FibreRow.target rowEquality
          _ = next := rowTarget
      refine ⟨inSpace space next, ?_, .inSpace _ _⟩
      simpa [ruleStage, ruleSource, ruleTarget] using
        Step.inSpace (program := program) ruleMember
  | @route route routeMember state =>
      have accepted := wireStep_mem_executor program.toCatalog wire
      rw [execute_via, List.mem_append] at accepted
      rcases accepted with localMember | transportMember
      · simp only [List.mem_map] at localMember
        obtain ⟨next, nextMember, rfl⟩ := localMember
        obtain ⟨row, rowMember, rowStage, rowSource, rowTarget⟩ :=
          (mem_fibreTargets_iff program.toCatalog route.sourceSpace state next).1
            nextMember
        obtain ⟨rule, ruleMember, rowEquality⟩ :=
          (mem_toCatalog_fibreRows_iff program row).1 rowMember
        have ruleStage : rule.space = route.sourceSpace := by
          calc
            rule.space = row.stage := by
              simpa [SpaceRule.toFibreRow] using
                congrArg FibreRow.stage rowEquality
            _ = route.sourceSpace := rowStage
        have ruleSource : rule.source = state := by
          calc
            rule.source = row.source := by
              simpa [SpaceRule.toFibreRow] using
                congrArg FibreRow.source rowEquality
            _ = state := rowSource
        have ruleTarget : rule.target = next := by
          calc
            rule.target = row.target := by
              simpa [SpaceRule.toFibreRow] using
                congrArg FibreRow.target rowEquality
            _ = next := rowTarget
        refine ⟨routeCall route.name next, ?_, .route routeMember _⟩
        simpa [ruleSource, ruleTarget] using
          Step.underRoute (program := program) routeMember ruleMember ruleStage
      · simp only [List.mem_map] at transportMember
        obtain ⟨transported, transportedMember, rfl⟩ := transportMember
        obtain ⟨row, rowMember, rowKind, rowRoute, rowSourceStage,
            rowTargetStage, rowSource, rowTarget⟩ :=
          (mem_transportTargets_iff program.toCatalog forwardKind
            (routeIdentity route) route.sourceSpace route.targetSpace state
            transported).1 transportedMember
        obtain ⟨declared, declaredMember, rule, ruleMember, sameName,
            rowEquality⟩ :=
          (mem_toCatalog_transportRows_iff program row).1 rowMember
        have sameIdentity : routeIdentity declared = routeIdentity route := by
          calc
            routeIdentity declared = row.route := by
              simpa [RouteDecl.withRule] using
                congrArg TransportRow.route rowEquality
            _ = routeIdentity route := rowRoute
        have sameDeclaration : declared = route :=
          routeIdentity_injective sameIdentity
        subst declared
        have ruleSource : rule.source = state := by
          calc
            rule.source = row.source := by
              simpa [RouteDecl.withRule] using
                congrArg TransportRow.source rowEquality
            _ = state := rowSource
        have ruleTarget : rule.target = transported := by
          calc
            rule.target = row.target := by
              simpa [RouteDecl.withRule] using
                congrArg TransportRow.target rowEquality
            _ = transported := rowTarget
        refine ⟨inSpace route.targetSpace transported, ?_, .inSpace _ _⟩
        simpa [ruleSource, ruleTarget] using
          Step.applyRoute (program := program) routeMember ruleMember sameName

/-- Consequently every syntax step is accepted by the authored GSLT after
elaboration. -/
theorem step_preserved_by_authored_gslt
    (program : Program) {source target : Pattern}
    (step : Step program source target) :
    ∃ sourceIR targetIR,
      Elaborates program source sourceIR ∧
      Elaborates program target targetIR ∧
      (totalTheory program.toCatalog).Step sourceIR targetIR := by
  obtain ⟨sourceIR, targetIR, sourceElaboration, targetElaboration, wire⟩ :=
    step_preserved program step
  exact ⟨sourceIR, targetIR, sourceElaboration, targetElaboration,
    (totalTheory_step_iff_wireStep program.toCatalog
      (by cases sourceElaboration <;> constructor)).2 wire⟩

/-! ## Closure is a derived runner -/

/-- Syntax chaining is the ordinary reflexive-transitive closure of the
generating step relation, not an additional generating rewrite. -/
inductive Runs (program : Program) : Pattern → Pattern → Prop where
  | refl (state : Pattern) : Runs program state state
  | tail {source middle target : Pattern} :
      Step program source middle → Runs program middle target →
      Runs program source target

theorem Runs.single (program : Program) {source target : Pattern}
    (step : Step program source target) : Runs program source target :=
  .tail step (.refl target)

theorem Runs.trans (program : Program) {first middle last : Pattern}
    (earlier : Runs program first middle)
    (later : Runs program middle last) : Runs program first last :=
  by
    induction earlier with
    | refl => exact later
    | tail step rest inductionHypothesis =>
        exact .tail step (inductionHypothesis later)

/-- A unary command whose name has no route declaration remains inert. -/
theorem unregistered_route_inert (program : Program) (name : String)
    (state : Pattern)
    (unregistered : ∀ route ∈ program.routes, route.name ≠ name) :
    ¬ ∃ target, Step program (routeCall name state) target := by
  rintro ⟨target, step⟩
  cases step with
  | underRoute routeMember _ _ =>
      exact unregistered _ routeMember rfl
  | applyRoute routeMember _ _ =>
      exact unregistered _ routeMember rfl

/-! ## Context reindexing of the authored presentation

The existing pattern action lifts an assignment below binders. This action
reindexes concrete authored rows; it is not an unification algorithm and does
not assert that arbitrary substitution reflects the row lookup relation.
-/

namespace Reindex

open Mettapedia.OSLF.MeTTaIL.ContextSubstitution

def spaceRule (assignment : Assignment) (rule : SpaceRule) : SpaceRule where
  occurrence := substitute assignment rule.occurrence
  space := substitute assignment rule.space
  source := substitute assignment rule.source
  target := substitute assignment rule.target

def route (assignment : Assignment) (declaration : RouteDecl) : RouteDecl where
  occurrence := substitute assignment declaration.occurrence
  name := declaration.name
  sourceSpace := substitute assignment declaration.sourceSpace
  targetSpace := substitute assignment declaration.targetSpace

def routeRule (assignment : Assignment) (rule : RouteRule) : RouteRule where
  occurrence := substitute assignment rule.occurrence
  name := rule.name
  source := substitute assignment rule.source
  target := substitute assignment rule.target

/-- All row and declaration occurrences are reindexed in place. Physical
inventory positions and their multiplicities are retained. -/
def program (assignment : Assignment) (authored : Program) : Program where
  spaceRules := authored.spaceRules.map (spaceRule assignment)
  routes := authored.routes.map (route assignment)
  routeRules := authored.routeRules.map (routeRule assignment)

@[simp] theorem substitute_inSpace (assignment : Assignment)
    (space state : Pattern) :
    substitute assignment (inSpace space state) =
      inSpace (substitute assignment space) (substitute assignment state) := rfl

@[simp] theorem substitute_routeCall (assignment : Assignment)
    (name : String) (state : Pattern) :
    substitute assignment (routeCall name state) =
      routeCall name (substitute assignment state) := rfl

@[simp] theorem spaceRule_id (rule : SpaceRule) :
    spaceRule Pattern.bvar rule = rule := by
  cases rule
  simp [spaceRule]

@[simp] theorem route_id (declaration : RouteDecl) :
    route Pattern.bvar declaration = declaration := by
  cases declaration
  simp [route]

@[simp] theorem routeRule_id (rule : RouteRule) :
    routeRule Pattern.bvar rule = rule := by
  cases rule
  simp [routeRule]

@[simp] theorem program_id (authored : Program) :
    program Pattern.bvar authored = authored := by
  cases authored
  simp [program, show spaceRule Pattern.bvar = id from funext spaceRule_id,
    show route Pattern.bvar = id from funext route_id,
    show routeRule Pattern.bvar = id from funext routeRule_id]

@[simp] theorem spaceRule_comp (first second : Assignment) (rule : SpaceRule) :
    spaceRule second (spaceRule first rule) =
      spaceRule (fun index => substitute second (first index)) rule := by
  cases rule
  simp [spaceRule, substitute_comp]

@[simp] theorem route_comp (first second : Assignment) (declaration : RouteDecl) :
    route second (route first declaration) =
      route (fun index => substitute second (first index)) declaration := by
  cases declaration
  simp [route, substitute_comp]

@[simp] theorem routeRule_comp (first second : Assignment) (rule : RouteRule) :
    routeRule second (routeRule first rule) =
      routeRule (fun index => substitute second (first index)) rule := by
  cases rule
  simp [routeRule, substitute_comp]

theorem program_comp (first second : Assignment) (authored : Program) :
    program second (program first authored) =
      program (fun index => substitute second (first index)) authored := by
  cases authored
  simp [program, List.map_map, Function.comp_def]

/-- Capture-avoiding reindexing preserves each independently specified
generating command, including the space and route-name side conditions. -/
theorem step (assignment : Assignment) {authored : Program}
    {source target : Pattern} (edge : Step authored source target) :
    Step (program assignment authored)
      (substitute assignment source) (substitute assignment target) := by
  cases edge with
  | @inSpace rule member =>
      simpa [spaceRule] using Step.inSpace
        (program := program assignment authored)
        (rule := spaceRule assignment rule)
        (List.mem_map_of_mem member)
  | @underRoute declaration rule routeMember ruleMember sameSpace =>
      simpa [spaceRule, route] using Step.underRoute
        (program := program assignment authored)
        (route := route assignment declaration)
        (rule := spaceRule assignment rule)
        (List.mem_map_of_mem routeMember) (List.mem_map_of_mem ruleMember)
        (congrArg (substitute assignment) sameSpace)
  | @applyRoute declaration rule routeMember ruleMember sameName =>
      simpa [routeRule, route] using Step.applyRoute
        (program := program assignment authored)
        (route := route assignment declaration)
        (rule := routeRule assignment rule)
        (List.mem_map_of_mem routeMember) (List.mem_map_of_mem ruleMember)
        sameName

theorem runs (assignment : Assignment) {authored : Program}
    {source target : Pattern} (path : Runs authored source target) :
    Runs (program assignment authored)
      (substitute assignment source) (substitute assignment target) := by
  induction path with
  | refl state => exact .refl _
  | tail edge _ inductionHypothesis =>
      exact .tail (step assignment edge) inductionHypothesis

/-- The declared finite context formation checks every pattern field,
including occurrence identities. Route names are textual declaration keys. -/
def WellScoped (scope : Nat) (authored : Program) : Prop :=
  (∀ rule ∈ authored.spaceRules,
    rule.occurrence.isWellScopedAt scope = true ∧
      rule.space.isWellScopedAt scope = true ∧
      rule.source.isWellScopedAt scope = true ∧
      rule.target.isWellScopedAt scope = true) ∧
  (∀ declaration ∈ authored.routes,
    declaration.occurrence.isWellScopedAt scope = true ∧
      declaration.sourceSpace.isWellScopedAt scope = true ∧
      declaration.targetSpace.isWellScopedAt scope = true) ∧
  (∀ rule ∈ authored.routeRules,
    rule.occurrence.isWellScopedAt scope = true ∧
      rule.source.isWellScopedAt scope = true ∧
      rule.target.isWellScopedAt scope = true)

/-- The executable admission check for the concrete context formation above.
This does not check sorting or canonical binder display metadata. -/
def checkScope (scope : Nat) (authored : Program) : Bool :=
  authored.spaceRules.all (fun rule =>
    rule.occurrence.isWellScopedAt scope && rule.space.isWellScopedAt scope &&
      rule.source.isWellScopedAt scope && rule.target.isWellScopedAt scope) &&
  authored.routes.all (fun declaration =>
    declaration.occurrence.isWellScopedAt scope &&
      declaration.sourceSpace.isWellScopedAt scope &&
      declaration.targetSpace.isWellScopedAt scope) &&
  authored.routeRules.all (fun rule =>
    rule.occurrence.isWellScopedAt scope && rule.source.isWellScopedAt scope &&
      rule.target.isWellScopedAt scope)

theorem checkScope_iff (scope : Nat) (authored : Program) :
    checkScope scope authored = true ↔ WellScoped scope authored := by
  simp only [checkScope, WellScoped, Bool.and_eq_true, List.all_eq_true]
  aesop

/-- Scope formation survives a simultaneous assignment with scoped images.
Binder lifts are supplied by the shared substitution owner. -/
theorem wellScoped {source target : Nat} {assignment : Assignment}
    (images : WellScopedAssignment source target assignment)
    {authored : Program} (formed : WellScoped source authored) :
    WellScoped target (program assignment authored) := by
  rcases formed with ⟨spaces, declarations, routes⟩
  refine ⟨?_, ?_, ?_⟩
  · intro rule member
    obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp member
    rcases spaces original originalMember with ⟨occurrence, space, input, output⟩
    exact ⟨substitute_wellScoped images occurrence,
      substitute_wellScoped images space, substitute_wellScoped images input,
      substitute_wellScoped images output⟩
  · intro declaration member
    obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp member
    rcases declarations original originalMember with ⟨occurrence, input, output⟩
    exact ⟨substitute_wellScoped images occurrence,
      substitute_wellScoped images input, substitute_wellScoped images output⟩
  · intro rule member
    obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp member
    rcases routes original originalMember with ⟨occurrence, input, output⟩
    exact ⟨substitute_wellScoped images occurrence,
      substitute_wellScoped images input, substitute_wellScoped images output⟩

end Reindex

end Mettapedia.GSLT.LanguageDef.GSLTIL.Syntax
