module

public import Mettapedia.Languages.MM0.Formats.MMB.StreamCompleteness.Building

/-!
# The dependencies in the body of a definition

While it checks a definition, the machine computes the dependencies of an application from the declaration of its term: an
argument does not count with the variables that the term binds in it, and a bound variable counts only if the result of the
term may depend on it. The kernel computes the free variables of an expression in the same way. `MeTTa.StreamReading`
proves that the machine misses no free variable. Here is the converse: **every rank that the machine records is the rank of
a free variable** (`Shared.reached`).

This needs that the machine loads the arguments of each term. Otherwise the descriptor of an argument may name a rank that
no earlier argument has; the statement reader takes it for a position, the kernel may bind the variable at this position,
and the machine binds nothing.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.Formats.MMB.StreamCompleteness

open Kernel
open Statements (boundPositions)
open MeTTa.StreamReading
  (Applications typeAt terms termDeclaration mem_foldl_sdiff mem_foldl_union freeSpine_applyArgs boundPositions_append)

variable {tables : Tables} {mode : Mode} {args : List ExprType} {dummies : List Nat} {stage : Stage}

/-- No two ranks belong to the same variable. -/
theorem Shared.ranks (shared : Shared tables mode args dummies stage) : (boundVariables args stage.seen).Nodup := by
  obtain ⟨_, seen, apart⟩ := List.nodup_append.mp shared.once
  exact List.nodup_append.mpr ⟨MeTTa.DeclarationSoundness.boundPositions_nodup args, seen,
    fun x member => apart x (List.mem_range.mpr (boundPositions_lt args x member))⟩

/-- The dependencies recorded for an expression are ranks of its free variables, and a bound variable has its own rank. -/
def Reached (signature : TermSignature) (context : Context) (ranks : List Nat) (e : Preterm) (type : ExprType) : Prop :=
  (∀ free, Preterm.FreeVars signature context e free → ∀ r ∈ type.deps, ∃ x ∈ free, ranks[r]? = some x) ∧
  (type.bound = true → ∃ x r, e = .var x ∧ type.deps = {r} ∧ ranks[r]? = some x)

/-- **The dependencies of one application**: each is the rank of a variable that an argument contributes, or of a bound
argument on which the result may depend. -/
theorem appDeps_free {signature : TermSignature} {context : Context} {ranks : List Nat} (distinct : ranks.Nodup)
    {targets : List ExprType} {ret : ExprType} {es : List Preterm}
    (descriptors : ∀ (v : Nat) (target : ExprType), targets[v]? = some target → target.bound = false →
      target.deps ⊆ Finset.range (boundPositions (targets.take v)).length) (remaining : List ExprType) :
    ∀ {first : List ExprType} {before rest : List Preterm} {sources : List ExprType} {sets : List (Finset Nat)}
      {bounds : List (Finset Nat)} {result : Finset Nat},
      targets = first ++ remaining → es = before ++ rest → before.length = first.length →
      bounds.length = (boundPositions first).length →
      (∀ (j : Nat) (b : Finset Nat), bounds[j]? = some b → ∃ position y r,
        (boundPositions targets)[j]? = some position ∧ es[position]? = some (.var y) ∧ b = {r} ∧
          ranks[r]? = some y) →
      List.Forall₂ (Reached signature context ranks) rest sources →
      List.Forall₂ (fun source target => ExprType.fits source target = true) sources remaining →
      List.Forall₂ (Preterm.FreeVars signature context) rest sets →
      FreeVariables.Contributions context (Statements.context targets) es
        (remaining.map (Statements.binder (boundPositions targets))) sets result →
      ∀ r ∈ appDeps.go .definition ret remaining sources bounds, (∃ x ∈ result, ranks[r]? = some x) ∨
        ∃ j ∈ ret.deps, ∃ position x, (boundPositions targets)[j]? = some position ∧
          es[position]? = some (.var x) ∧ ranks[r]? = some x := by
  induction remaining with
  | nil =>
    intro first before rest sources sets bounds result _ _ _ _ known _ fitted _ _ r member
    cases fitted
    simp only [appDeps.go, ite_true, mem_foldl_union] at member
    rcases member with none | ⟨⟨b, j⟩, entry, chosen, inBound⟩
    · simp at none
    · obtain ⟨position, y, r', found, here, rfl, named⟩ := known j b (List.mem_zipIdx_iff_getElem?.mp entry)
      obtain rfl : r = r' := by simpa using inBound
      exact .inr ⟨j, chosen, position, y, found, here, named⟩
  | cons target remaining ih =>
    intro first before rest sources sets bounds result split splitEs lengths counted known reached fitted frees
      contributed
    cases fitted with
    | @cons source _ sources _ fits fitted =>
    cases reached with
    | @cons e _ rest _ here reached =>
    cases frees with
    | @cons _ free _ sets firstFree frees =>
    have split' : targets = (first ++ [target]) ++ remaining := by simp [split]
    have splitEs' : es = (before ++ [e]) ++ rest := by simp [splitEs]
    have lengths' : (before ++ [e]).length = (first ++ [target]).length := by simp [lengths]
    cases bound : target.bound with
    | true =>
      rw [List.map_cons, show Statements.binder (boundPositions targets) target = .bound target.sort by
        simp [Statements.binder, bound]] at contributed
      cases contributed with
      | bound contributed =>
      have isBound : source.bound = true := by simp [ExprType.fits, bound] at fits; exact fits.2
      obtain ⟨y, r, rfl, deps, named⟩ := here.2 isBound
      have place : (boundPositions targets)[(boundPositions first).length]? = some first.length := by
        rw [split, boundPositions_append]
        simp [bound]
      have whole := ih (bounds := bounds ++ [source.deps]) split' splitEs' lengths'
        (by rw [boundPositions_append]; simp [counted, bound]) (fun j b found => ?_) reached fitted frees contributed
      · simpa only [appDeps.go, bound, ite_true] using whole
      · rcases Nat.lt_or_ge j bounds.length with old | new
        · rw [List.getElem?_append_left old] at found
          exact known j b found
        · have inside := (List.getElem?_eq_some_iff.mp found).1
          obtain rfl : j = bounds.length := by simp at inside; omega
          obtain rfl : source.deps = b := by simpa using found
          exact ⟨first.length, y, r, counted ▸ place, by simp [splitEs, ← lengths], deps, named⟩
    | false =>
      rw [List.map_cons, show Statements.binder (boundPositions targets) target =
        .regular target.sort (target.deps.image fun rank => (boundPositions targets).getD rank rank) by
          simp [Statements.binder, bound]] at contributed
      cases contributed with
      | @regular _ _ _ excluded result _ _ images contributed =>
      have others := ih split' splitEs' lengths' (by rw [boundPositions_append]; simp [counted, bound]) known reached
        fitted frees contributed
      rw [show appDeps.go .definition ret (target :: remaining) (source :: sources) bounds =
        bounds.zipIdx.foldl (fun deps (bound, j) => if j ∈ target.deps then deps \ bound else deps) source.deps ∪
          appDeps.go .definition ret remaining sources bounds by simp [appDeps.go, bound]]
      intro r member
      rcases Finset.mem_union.mp member with own | later
      · obtain ⟨inDeps, apart⟩ := (mem_foldl_sdiff _ _ _ _).mp own
        obtain ⟨x, inFree, named⟩ := here.1 free firstFree r inDeps
        refine .inl ⟨x, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨inFree, fun inside => ?_⟩), named⟩
        -- a variable that the term binds in this argument is one of the earlier bound arguments
        obtain ⟨position, dependent, image⟩ := (images.members x).mp inside
        obtain ⟨j, chosen, rfl⟩ := Finset.mem_image.mp dependent
        have early : j < bounds.length := by
          rw [counted]
          simpa [split] using descriptors first.length target (by simp [split]) bound chosen
        obtain ⟨position, y, r', found, there, same, named'⟩ := known j _ (List.getElem?_eq_getElem early)
        have argument := image.argument
        rw [show (boundPositions targets).getD j j = position by simp [List.getD, found], there] at argument
        obtain rfl : y = x := by simpa using argument
        obtain rfl : r = r' :=
          (distinct.getElem?_inj (List.getElem?_eq_some_iff.mp named).1).mp (named.trans named'.symm)
        exact apart (bounds[j], j) (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem early)) chosen
          (by rw [same]; exact Finset.mem_singleton_self _)
      · rcases others r later with ⟨x, inside, named⟩ | returned
        · exact .inl ⟨x, Finset.mem_union_right _ inside, named⟩
        · exact .inr returned

/-- **Every dependency that the machine records in the body of a definition is the rank of a free variable.** -/
theorem Shared.reached (shared : Shared tables .definition args dummies stage)
    (loaded : ∀ entry ∈ tables.terms, (loadArgs tables.sorts entry.args).isSome) (p : Nat) :
    ∀ {e : Preterm} {type : ExprType}, stage.held[p]? = some e → typeAt stage.state.store p = some type →
      Reached (terms tables) (scope args dummies) (boundVariables args stage.seen) e type := by
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro e type held read
    obtain ⟨node, stored, found, reads⟩ := shared.node held
    obtain rfl : stored = type := by simpa [typeAt, found] using read
    cases reads with
    | @var v x named =>
      have described := shared.types p v x stored found named
      refine ⟨fun free spine r member => ?_, fun bound => ?_⟩
      · obtain ⟨y, named, occurs⟩ := described.deps.1 r member
        cases spine with
        | var supported => exact ⟨y, (supported.mem_iff_hasVar y).mpr occurs, named⟩
      · obtain ⟨sort, declared⟩ := described.bound.mp bound
        have only : ∀ y, Preterm.HasVar (scope args dummies) y (.var x) ↔ y = x := by
          simp [Preterm.hasVar_var_iff, declared]
        obtain ⟨r, member, named⟩ := described.deps.2 x ((only x).mpr rfl)
        refine ⟨x, r, rfl, Finset.eq_singleton_iff_unique_mem.mpr ⟨member, fun r' member' => ?_⟩, named⟩
        obtain ⟨y, named', occurs⟩ := described.deps.1 r' member'
        rw [(only y).mp occurs] at named'
        exact (shared.ranks.getElem?_inj (List.getElem?_eq_some_iff.mp named').1).mp (named'.trans named.symm)
    | @app t children es each =>
      obtain ⟨entry, types, known, rfl, earlier, fitted⟩ := shared.applications p t children stored found
      refine ⟨fun free spine r member => ?_, fun bound => nomatch bound⟩
      obtain ⟨sets, frees, spine⟩ := freeSpine_applyArgs spine
      rw [List.append_nil, List.append_nil] at spine
      cases spine with
      | @term _ declaration _ _ contributed returned declared _ contributions images =>
      obtain rfl : declaration = termDeclaration entry := by simpa [terms, known] using declared.symm
      have reached : List.Forall₂ (Reached (terms tables) (scope args dummies) (boundVariables args stage.seen))
          es types := (forall₂_join each earlier).imp fun _ _ ⟨child, _, here, before, there⟩ =>
        ih child before here there
      obtain ⟨state, initialized⟩ := Option.isSome_iff_exists.mp (loaded entry (List.mem_of_getElem? known))
      have descriptors : ∀ (v : Nat) (target : ExprType), entry.args[v]? = some target → target.bound = false →
          target.deps ⊆ Finset.range (boundPositions (entry.args.take v)).length := by
        intro v target there regular
        have checked := MeTTa.MMBInitializationSoundness.loadArgs_descriptor_checked _ _ _ initialized v target there
        rwa [ite_eq_right (by simp [regular])] at checked
      have member : r ∈ appDeps.go .definition entry.ret entry.args types [] := by simpa [appDeps] using member
      rcases appDeps_free shared.ranks descriptors entry.args (first := []) (before := []) (bounds := []) rfl rfl rfl
        rfl (fun j b found => by simp at found) reached fitted frees contributions r member with
        ⟨x, inside, named⟩ | ⟨j, chosen, position, x, place, here, named⟩
      · exact ⟨x, Finset.mem_union_left _ inside, named⟩
      · have dependent : position ∈ (termDeclaration entry).dependencies :=
          Finset.mem_image.mpr ⟨j, chosen, by simp [List.getD, place]⟩
        obtain ⟨z, image⟩ := images.defined position dependent
        obtain rfl : z = x := by simpa using image.argument.symm.trans here
        exact ⟨z, Finset.mem_union_right _ ((images.members z).mpr ⟨position, dependent, image⟩), named⟩

end Mettapedia.Languages.MM0.Formats.MMB.StreamCompleteness
