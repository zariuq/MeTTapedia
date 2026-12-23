module

public import Mettapedia.Languages.MM0.Formats.MMB.StreamCompleteness.Building
public import Mettapedia.Languages.MM0.Formats.MMB.StreamCompleteness.Matching

/-!
# Applying a theorem

When the machine applies a theorem, the stack holds the proofs of the premises, the arguments and the conclusion. The
machine compares the types of the arguments with the descriptors of the theorem, checks that arguments which must be
independent have disjoint dependencies, and matches the statement.

* `Shared.disjoint`: a bound variable and an expression in which it does not occur have disjoint dependencies.
* `arguments_disjoint`: the checks of independence succeed for every admissible substitution, if the machine accepts the
  arguments of the theorem's own statement. This condition cannot be left out: an argument descriptor may name a rank
  that no bound argument has. The statement reader takes such a rank for a position, so the kernel's declaration can
  permit a dependency that the machine refuses; the arguments of such an entry are never loaded.
* `apply_theorem`: so every instance that the kernel admits is accepted, and leaves a proof of its conclusion.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.Formats.MMB.StreamCompleteness

open Kernel
open Statements (boundPositions)
open MeTTa.StreamReading (typeAt terms termDeclaration)
open MeTTa.DeclarationSoundness (Allowed sorts rank_of_argument argument_of_rank boundPositions_nodup
  argument_of_boundPositions)

variable {tables : Tables} {args : List ExprType} {dummies : List Nat} {stage : Stage}

/-! ## Independent expressions -/

/-- **A bound variable and an expression in which it does not occur** have disjoint dependencies. -/
theorem Shared.disjoint (shared : Shared tables .assertion args dummies stage) {p q x sort : Nat} {e : Preterm}
    {type type' : ExprType} (declared : (scope args dummies)[x]? = some (.bound sort))
    (held : stage.held[p]? = some (.var x)) (held' : stage.held[q]? = some e)
    (read : typeAt stage.state.store p = some type) (read' : typeAt stage.state.store q = some type')
    (absent : ¬ Preterm.HasVar (scope args dummies) x e) : Disjoint type'.deps type.deps := by
  refine Finset.disjoint_left.mpr fun r member member' => absent ?_
  obtain ⟨y, named, occurs⟩ := (shared.ranked q held' read').1 r member
  obtain ⟨y', named', same⟩ := (shared.ranked p held read).1 r member'
  obtain rfl := Option.some.inj (named.symm.trans named')
  obtain rfl : y = x := by simpa [Preterm.hasVar_var_iff, declared] using same
  exact occurs

/-! ## The checks of independence -/

/-- The dependencies of the bound arguments, in the order of their ranks. -/
def boundDependencies (targets sources : List ExprType) : List (Finset Nat) :=
  ((targets.zip sources).filter (·.1.bound)).map (·.2.deps)

/-- What the machine checks of one argument. -/
def checkArgument (target : ExprType) (earlier : List ExprType) (bound : List (Finset Nat)) (source : ExprType) : Bool :=
  if target.bound then earlier.all fun previous => Disjoint previous.deps source.deps
  else bound.zipIdx.all fun (dependencies, rank) => rank ∈ target.deps || Disjoint dependencies source.deps

theorem disjoint_go {targets sources : List ExprType} : ∀ {earlierTargets earlier : List ExprType},
    earlierTargets.length = earlier.length →
    (∀ (v : Nat) (target source : ExprType), targets[v]? = some target → sources[v]? = some source →
      checkArgument target (earlier ++ sources.take v)
        (boundDependencies (earlierTargets ++ targets.take v) (earlier ++ sources.take v)) source = true) →
    thmArgsDisjoint.go targets sources earlier (boundDependencies earlierTargets earlier) = true := by
  induction targets generalizing sources with
  | nil => intro _ _ _ _; simp [thmArgsDisjoint.go]
  | cons target targets ih =>
    intro earlierTargets earlier lengths each
    cases sources with
    | nil => simp [thmArgsDisjoint.go]
    | cons source sources =>
      have first := each 0 target source rfl rfl
      simp only [List.take_zero, List.append_nil, checkArgument] at first
      have rest := ih (sources := sources) (earlierTargets := earlierTargets ++ [target]) (earlier := earlier ++ [source])
        (by simp [lengths]) (fun v target' source' found found' => by
          simpa [List.append_assoc] using each (v + 1) target' source' (by simpa using found) (by simpa using found'))
      have grown : boundDependencies (earlierTargets ++ [target]) (earlier ++ [source]) =
          if target.bound then boundDependencies earlierTargets earlier ++ [source.deps]
          else boundDependencies earlierTargets earlier := by
        cases bound : target.bound <;>
          simp [boundDependencies, List.zip_append lengths, List.filter_append, bound]
      rw [grown] at rest
      simp only [thmArgsDisjoint.go, Bool.and_eq_true]
      exact ⟨first, rest⟩

/-- The checks succeed if they succeed for each argument. -/
theorem disjoint_of_each {targets sources : List ExprType}
    (each : ∀ (v : Nat) (target source : ExprType), targets[v]? = some target → sources[v]? = some source →
      checkArgument target (sources.take v) (boundDependencies (targets.take v) (sources.take v)) source = true) :
    thmArgsDisjoint targets sources = true :=
  disjoint_go (earlierTargets := []) (earlier := []) rfl (by simpa using each)

/-- The dependencies with a rank are those of the bound argument with this rank. -/
theorem boundDependencies_getElem? {targets sources : List ExprType} (lengths : targets.length = sources.length)
    {j : Nat} {deps : Finset Nat} (found : (boundDependencies targets sources)[j]? = some deps) :
    ∃ u source, (boundPositions targets)[j]? = some u ∧ sources[u]? = some source ∧ source.deps = deps := by
  have listed : boundDependencies targets sources =
      ((targets.zip sources).zipIdx.filter (·.1.1.bound)).map (·.1.2.deps) := by
    rw [boundDependencies,
      ← MeTTa.MMBDependencySoundness.zipIdx_filter_project (targets.zip sources) (·.1.bound), List.map_map]
    rfl
  rw [listed, List.getElem?_map] at found
  obtain ⟨⟨⟨target, source⟩, u⟩, there, rfl⟩ := Option.map_eq_some_iff.mp found
  refine ⟨u, source, ?_, ?_, rfl⟩
  · rw [MeTTa.MMBDependencySoundness.boundPositions_zip targets sources lengths, List.getElem?_map, there]
    rfl
  · have inside := List.mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp (List.mem_of_getElem? there)).1
    exact (List.getElem?_zip_eq_some.mp inside).2

/-- **The checks of independence succeed for every admissible substitution**, if the arguments of the theorem's statement
are ones that the machine loads. -/
theorem arguments_disjoint (shared : Shared tables .assertion args dummies stage) {targets : List ExprType}
    {known : List SortInfo} {loaded : State} (initialized : loadArgs known targets = some loaded)
    {arguments : List Preterm}
    (admissible : Substitution.Admissible (terms tables) (Statements.context targets) (scope args dummies) arguments)
    {ps : List Nat} (held : List.Forall₂ (fun p e => stage.held[p]? = some e) ps arguments) {types : List ExprType}
    (read : List.Forall₂ (fun p type => typeAt stage.state.store p = some type) ps types) :
    thmArgsDisjoint targets types = true := by
  have lengths : targets.length = types.length := by
    rw [← read.length_eq, held.length_eq, admissible.typed.length_eq, Statements.context, List.length_map]
  -- the position and the expression of each argument
  have argument : ∀ {i : Nat} {type : ExprType}, types[i]? = some type →
      ∃ p e, arguments[i]? = some e ∧ stage.held[p]? = some e ∧ typeAt stage.state.store p = some type := by
    intro i type found
    obtain ⟨p, there, typed⟩ := forall₂_getElem? read found
    obtain ⟨e, among, here⟩ := forall₂_getElem? held.flip there
    exact ⟨p, e, among, here, typed⟩
  -- a bound argument is a bound variable of the context
  have bound : ∀ {i : Nat} {target : ExprType} {e : Preterm}, targets[i]? = some target → target.bound = true →
      arguments[i]? = some e → ∃ x, e = .var x ∧ (scope args dummies)[x]? = some (.bound target.sort) := by
    intro i target e found bound among
    have fit := forall₂_getElem? admissible.typed.flip among
    obtain ⟨binder, there, fit⟩ := fit
    rw [MeTTa.DeclarationSoundness.context_bound found bound] at there
    cases there
    cases fit with
    | bound declared => exact ⟨_, rfl, declared⟩
  -- a bound argument that a later or earlier one does not depend on
  have apart : ∀ {u v : Nat} {target target' : ExprType} {type type' : ExprType}, targets[u]? = some target →
      target.bound = true → targets[v]? = some target' → types[u]? = some type → types[v]? = some type' →
      ¬ Preterm.HasVar (Statements.context targets) u (.var v) → Disjoint type'.deps type.deps := by
    intro u v target target' type type' there isBound there' found found' independent
    obtain ⟨p, e, among, here, typed⟩ := argument found
    obtain ⟨q, e', among', here', typed'⟩ := argument found'
    obtain ⟨x, rfl, declared⟩ := bound there isBound among
    exact shared.disjoint declared here here' typed typed' (admissible.preserves_independence
      (MeTTa.DeclarationSoundness.context_bound there isBound) (MeTTa.DeclarationSoundness.context_getElem? there')
      independent among among')
  refine disjoint_of_each fun v target source there found => ?_
  have descriptor :=
    MeTTa.MMBInitializationSoundness.loadArgs_descriptor_checked known targets loaded initialized v target there
  unfold checkArgument
  split
  · next isBound =>
    refine List.all_eq_true.mpr fun previous member => decide_eq_true ?_
    obtain ⟨u, taken⟩ := List.getElem?_of_mem member
    rw [List.getElem?_take] at taken
    split at taken
    · next early =>
      obtain ⟨target', there'⟩ : ∃ target', targets[u]? = some target' :=
        ⟨_, List.getElem?_eq_getElem (Nat.lt_trans early (List.getElem?_eq_some_iff.mp there).1)⟩
      refine apart there isBound there' found taken fun occurs => ?_
      -- an argument depends on earlier ones only
      have checked :=
        MeTTa.MMBInitializationSoundness.loadArgs_descriptor_checked known targets loaded initialized u target' there'
      rw [Preterm.hasVar_var_iff, MeTTa.DeclarationSoundness.context_getElem? there'] at occurs
      unfold Statements.binder at occurs
      split at occurs
      · simp at occurs
        omega
      · next regular =>
        rw [ite_eq_right regular] at checked
        obtain ⟨r, dependency, same⟩ : ∃ r ∈ target'.deps, (boundPositions targets).getD r r = v := by
          simpa using occurs
        obtain ⟨suffix, whole⟩ := MeTTa.MMBDependencySoundness.boundPositions_take_prefix targets u
        have inside := Finset.mem_range.mp (checked dependency)
        have named : (boundPositions targets)[r]? = some (boundPositions (targets.take u))[r] := by
          rw [whole, List.getElem?_append_left inside, List.getElem?_eq_getElem inside]
        obtain ⟨_, below, _⟩ := argument_of_boundPositions (List.getElem?_eq_getElem inside)
        have before := (List.getElem?_eq_some_iff.mp below).1
        rw [List.getD_eq_getElem?_getD, named, Option.getD_some] at same
        simp at before
        omega
    · cases taken
  · next regular =>
    rw [ite_eq_right regular] at descriptor
    refine List.all_eq_true.mpr fun ⟨deps, j⟩ member => ?_
    have listed := List.mem_zipIdx_iff_getElem?.mp member
    obtain ⟨u, source', ranked, taken, rfl⟩ :=
      boundDependencies_getElem? (by simp [lengths]) listed
    rw [List.getElem?_take] at taken
    split at taken
    · next early =>
      by_cases dependent : j ∈ target.deps
      · simp [dependent]
      · obtain ⟨suffix, whole⟩ := MeTTa.MMBDependencySoundness.boundPositions_take_prefix targets v
        have ranked : (boundPositions targets)[j]? = some u := by
          rw [whole, List.getElem?_append_left (List.getElem?_eq_some_iff.mp ranked).1, ranked]
        obtain ⟨target', there', isBound⟩ := argument_of_boundPositions ranked
        have disjoint := apart there' isBound there taken found fun occurs => dependent (by
          rw [Preterm.hasVar_var_iff, MeTTa.DeclarationSoundness.context_getElem? there] at occurs
          unfold Statements.binder at occurs
          rw [ite_eq_right regular] at occurs
          obtain ⟨r, dependency, same⟩ : ∃ r ∈ target.deps, (boundPositions targets).getD r r = u := by
            simpa using occurs
          have inside : r < (boundPositions targets).length := by
            have := Finset.mem_range.mp (descriptor dependency)
            rw [whole, List.length_append]
            omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside, Option.getD_some] at same
          have named : (boundPositions targets)[r]? = some u := by rw [List.getElem?_eq_getElem inside, same]
          have : r = j := ((boundPositions_nodup targets).getElem?_inj inside).mp (named.trans ranked.symm)
          exact this ▸ dependency)
        simp [disjoint.symm]
    · cases taken

/-! ## The application -/

/-- The kernel's declaration has the arguments of the entry. -/
theorem declared_arguments {entry : ThmEntry} {declaration : TheoremDecl} {listed : List TermEntry}
    (declared : Statements.theoremDecl listed entry = some declaration) :
    declaration.arguments = Statements.context entry.args := by
  obtain ⟨⟨conclusion, next, others⟩, _, read⟩ := Option.bind_eq_some_iff.mp declared
  dsimp only at read
  split at read
  · cases read
  · obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.mp read
    cases read
    rfl

/-- **Every instance of a theorem that the kernel admits is accepted by the machine**: with the proofs of the premises, the
arguments and the conclusion on the stack, the command leaves a proof of the conclusion. -/
theorem apply_theorem (shared : Shared tables .assertion args dummies stage) {T : Nat} {entry : ThmEntry}
    {declaration : TheoremDecl} (known : tables.thms[T]? = some entry)
    (declared : Statements.theoremDecl tables.terms entry = some declaration)
    (cited : (loadArgs tables.sorts entry.args).isSome) {arguments : List Preterm} {instantiation : TheoremInstance}
    (instantiates : declaration.Instantiates (terms tables) (scope args dummies) arguments instantiation)
    {as ps : List Nat} {p : Nat} (argued : List.Forall₂ (fun p e => stage.held[p]? = some e) as arguments)
    (concluded : stage.held[p]? = some instantiation.conclusion)
    (assumed : List.Forall₂ (fun p e => stage.held[p]? = some e) ps instantiation.hypotheses) {rest : List Elem}
    (stack : stage.state.stack =
      .expr p :: ((as.map Elem.expr).reverse ++ ((ps.map Elem.proof).reverse ++ rest))) :
    run tables .assertion stage.state [.thm T] = some { stage.state with stack := .proof p :: rest } := by
  obtain ⟨loaded, initialized⟩ := Option.isSome_iff_exists.mp cited
  have arguments_eq := declared_arguments declared
  have admissible := instantiates.admissible
  rw [arguments_eq] at admissible
  obtain ⟨types, read, fitted⟩ := shared.types_fit argued admissible.typed
  have disjoint := arguments_disjoint shared initialized admissible argued read
  have count : as.length = entry.args.length := read.length_eq.trans fitted.length_eq
  obtain ⟨heap, matched⟩ := (match_statement shared declared (argued.length_eq.symm.trans count) argued
    instantiates.conclusion concluded instantiates.hypotheses assumed).1 rest stage.state.hyps
  let popped : State := { stage.state with stack := (as.map Elem.expr).reverse ++ ((ps.map Elem.proof).reverse ++ rest) }
  have first : stage.state.popExpr = some (p, popped) := by
    simp [State.popExpr, State.pop, stack, popped]
  have others : popped.popExprs entry.args.length =
      some (as, { stage.state with stack := (ps.map Elem.proof).reverse ++ rest }) := by
    rw [← count]
    exact popExprs_pushed as _ popped rfl
  have typed : as.mapM (State.typeOf { stage.state with stack := (ps.map Elem.proof).reverse ++ rest }) = some types :=
    List.mapM_eq_some_iff_forall₂.mpr read
  simp [run, step, stepThm, known, first, others, typed, all_fit fitted, disjoint, matched]

end Mettapedia.Languages.MM0.Formats.MMB.StreamCompleteness
