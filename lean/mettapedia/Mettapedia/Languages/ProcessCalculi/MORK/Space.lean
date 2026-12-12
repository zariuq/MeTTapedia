module

public import Mettapedia.Languages.ProcessCalculi.MORK.Syntax
public import Mettapedia.Languages.MeTTa.SubstitutionAlgebra
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card

/-!
# MORK: Space Semantics

This module is the *support model* of MM2: a space is a finite set of atoms
(`Finset Atom`), a pattern is matched one way against stored atoms, and a
template's sinks are finalized in their authored order.  The kernel itself is
modelled by `Mainline` (`MM2MainlineProviders`), differentially checked against
the MORK binary.  The kernel's space is a `PathMap<()>` of compact byte paths:
it stores atoms with variables as well as ground ones, and identifies atoms that
differ only in the names of their variables.

## Exec-rule firing

An exec rule fires in a space `s` when:
1. Every atom in the pattern, after variable binding, is present in `s`.
2. The template sinks add/remove atoms according to the substitution.

## Support model and kernel

The kernel is authoritative.  On comma conjunctions with `+` and `-` sinks the
support model fires as it does when every stored atom a pattern can reach is
ground, every instance a sink writes is ground, and every `+` sink precedes every
`-` sink (`MM2SupportKernelBridge.fireDirective_eq_ruleScoped_ground`); the sink
orders differ only when a `+` sink follows a sink that removes the same instance.
Outside that fragment they differ: the kernel
unifies (a stored variable meets any pattern term), applies every `+` sink
before the other sinks, writes non-ground instances, reads `==` and `!=` over
stored atoms (`Mainline.sourceRows`), and aborts on a sink it does not know and
on some repeated `head`/`tail` instances.

## Variable binding

This module uses one-way first-order matching:
- `Atom.var v` in a pattern position binds variable `v` to the corresponding
  atom found in the space.
- Other pattern atoms must match exactly.
The kernel unifies instead (`Mainline.unifyOption`); on ground stored atoms the
two coincide.

## Computability note

`matchOneInSpace` and `matchPattern` are `noncomputable` because they use
`Finset.toList` which has no kernel-computable code.  The `fireRule` function
is also `noncomputable`.  We reason about them abstractly.

## Canary note

Computational canary tests are not `rfl`-based here because:
- `String.BEq` is backed by a C++ native implementation and does not reduce
  definitionally in the kernel.
- Lean 4's well-founded recursion wrappers also prevent kernel reduction.
Type-level canaries (`#check`) confirm the API is correctly typed.
-/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.MORK

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)

/-! ## Space type -/

/-- A space of the support model: a finite set of atoms.  The kernel's space is a
`PathMap<()>` that also stores atoms with variables, identified up to the names of
their variables. -/
abbrev Space := Finset Atom

/-! ## Variable substitution -/

/-- A substitution maps variable names to atoms. -/
abbrev Subst := List (String × Atom)

/-- Look up a variable in a substitution (first match wins). -/
def Subst.lookup (σ : Subst) (v : String) : Option Atom :=
  σ.find? (fun p => p.1 == v) |>.map Prod.snd

/-! ## Atom helpers -/

/-- Check if an atom is ground (contains no variables).
    Uses `where`-clause structural recursion (cf. `Atom.beq` in Atom.lean). -/
def isGroundAtom : Atom → Bool
  | .var _         => false
  | .symbol _      => true
  | .grounded _    => true
  | .expression es => isGroundList es
where
  isGroundList : List Atom → Bool
    | []      => true
    | a :: as => isGroundAtom a && isGroundList as

/-- Apply a substitution to an atom; replaces variables.
    Uses `where`-clause structural recursion (cf. `Atom.beq` in Atom.lean). -/
def applySubst (σ : Subst) : Atom → Atom
  | .var v         => (σ.lookup v).getD (.var v)
  | .symbol s      => .symbol s
  | .grounded g    => .grounded g
  | .expression es => .expression (applySubstList σ es)
where
  applySubstList (σ : Subst) : List Atom → List Atom
    | []      => []
    | a :: as => applySubst σ a :: applySubstList σ as

mutual
  /-- `applySubst` with empty substitution is the identity. -/
  theorem applySubst_nil : ∀ (a : Atom), applySubst [] a = a
    | .var v => by simp [applySubst, Subst.lookup, List.find?]
    | .symbol _ => rfl
    | .grounded _ => rfl
    | .expression es => by
        simp only [applySubst]; congr 1
        exact applySubst_nil.applySubstList_nil es

  theorem applySubst_nil.applySubstList_nil : ∀ (es : List Atom), applySubst.applySubstList [] es = es
    | [] => rfl
    | a :: as => by
        simp [applySubst.applySubstList, applySubst_nil a, applySubst_nil.applySubstList_nil as]
end

/-! ## Binding tables and simultaneous substitution -/

mutual

/-- The actual one-pass table application denotes the shared atom algebra. -/
theorem applySubst_eq_subst (bindings : Subst) : ∀ term : Atom,
    applySubst bindings term =
      Mettapedia.Languages.MeTTa.SubstitutionAlgebra.subst bindings.lookup term
  | .var _ => rfl
  | .symbol _ => rfl
  | .grounded _ => rfl
  | .expression terms => congrArg Atom.expression (applySubstList_eq_substList bindings terms)

theorem applySubstList_eq_substList (bindings : Subst) : ∀ terms : List Atom,
    applySubst.applySubstList bindings terms =
      Mettapedia.Languages.MeTTa.SubstitutionAlgebra.subst.substList bindings.lookup terms
  | [] => rfl
  | head :: tail => congrArg₂ List.cons (applySubst_eq_subst bindings head)
      (applySubstList_eq_substList bindings tail)

end

/-- Sequential table application, not reconciliation of constraints.
The earlier table's first matching entry retains precedence. -/
def Subst.compose (earlier later : Subst) : Subst :=
  earlier.map (fun entry => (entry.1, applySubst later entry.2)) ++ later

theorem Subst.lookup_compose (earlier later : Subst) (name : String) :
    (earlier.compose later).lookup name =
      match earlier.lookup name with
      | some term => some (applySubst later term)
      | none => later.lookup name := by
  induction earlier with
  | nil => rfl
  | cons entry rest ih =>
      by_cases same : entry.1 = name
      · simp [Subst.compose, Subst.lookup, same]
      · simpa [Subst.compose, Subst.lookup, same] using ih

/-- Two actual applications can be deferred to one composed table. -/
theorem applySubst_compose (earlier later : Subst) (term : Atom) :
    applySubst (earlier.compose later) term = applySubst later (applySubst earlier term) := by
  rw [applySubst_eq_subst, applySubst_eq_subst, applySubst_eq_subst]
  have pointwise : (earlier.compose later).lookup =
      Mettapedia.Languages.MeTTa.SubstitutionAlgebra.comp earlier.lookup later.lookup := by
    funext name
    rw [Subst.lookup_compose]
    unfold Mettapedia.Languages.MeTTa.SubstitutionAlgebra.comp
    cases earlier.lookup name with
    | none => rfl
    | some value => exact congrArg some (applySubst_eq_subst later value)
  rw [pointwise]
  exact (Mettapedia.Languages.MeTTa.SubstitutionAlgebra.subst_subst
    earlier.lookup later.lookup term).symm

/-- Quotation is an ordinary expression for binding application; this is
not a claim about how an evaluator executes that expression. -/
theorem applySubst_quote (bindings : Subst) (code : Atom) :
    applySubst bindings (.expression [.symbol "quote", code]) =
      .expression [.symbol "quote", applySubst bindings code] := rfl

theorem compose_is_not_append :
    applySubst (Subst.compose [("x", .var "y")] [("y", .symbol "bound")]) (.var "x") =
      .symbol "bound" ∧
    applySubst ([("x", .var "y"), ("y", .symbol "bound")] : Subst) (.var "x") = .var "y" := by
  constructor <;> decide +kernel

/-! ## Free variables and freshness -/

/-- Collect all variable names occurring in an atom. -/
def atomFreeVars : Atom → List String
  | .var x         => [x]
  | .symbol _      => []
  | .grounded _    => []
  | .expression es => atomFreeVarsList es
where
  atomFreeVarsList : List Atom → List String
    | []      => []
    | a :: as => atomFreeVars a ++ atomFreeVarsList as

/-- Check if variable `v` does NOT occur free in atom `a`. -/
def isAtomFresh (v : String) (a : Atom) : Bool :=
  !(atomFreeVars a).contains v

/-! ## Source guards -/

/-- Check a single guard against a substitution.
    Guards return `Bool` — they never modify the substitution.

    For `.freshness x pat`:
    1. Resolve `x` through the substitution (if bound to a `.var y`, use `y`;
       if bound to a non-variable, fail; if unbound, use `x` literally).
    2. Apply the substitution to `pat`.
    3. Check that the resolved variable name does not occur free in the result. -/
def matchSourceGuard (σ : Subst) : SourceGuard → Bool
  | .freshness x pat =>
    let resolvedX := match σ.lookup x with
      | some (.var y) => some y
      | some _        => none
      | none          => some x
    match resolvedX with
    | some v => isAtomFresh v (applySubst σ pat)
    | none   => false

/-- Check that all guards pass for a given substitution. -/
def matchSourceGuards (σ : Subst) (guards : List SourceGuard) : Bool :=
  guards.all (matchSourceGuard σ)

/-! ## Pattern matching -/

/-- Try to match a single pattern atom `pat` against a concrete atom `conc`,
    extending substitution `σ`.  Returns the extended substitution on success,
    `none` on failure.

    Handles all atom constructors including expression patterns (structural/nested
    atoms) via `where`-clause mutual recursion. -/
def matchAtom (σ : Subst) (pat conc : Atom) : Option Subst :=
  match pat, conc with
  | .var v, a =>
    match σ.lookup v with
    | some a' => if a == a' then some σ else none
    | none    => some ((v, a) :: σ)
  | .symbol s, .symbol t     => if s == t then some σ else none
  | .grounded g, .grounded h => if g == h then some σ else none
  | .expression ps, .expression cs => matchAtomList σ ps cs
  | _, _ => none
where
  matchAtomList (σ : Subst) : List Atom → List Atom → Option Subst
    | [], [] => some σ
    | p :: ps, c :: cs =>
      match matchAtom σ p c with
      | some σ' => matchAtomList σ' ps cs
      | none => none
    | _, _ => none

/-- Try to match a pattern atom against ANY atom in the space,
    returning all consistent (σ, concrete-atom) pairs. -/
noncomputable def matchOneInSpace (σ : Subst) (pat : Atom) (s : Space) :
    List (Subst × Atom) :=
  s.toList.filterMap fun a =>
    (matchAtom σ pat a).map (·, a)

/-- Try to match ALL pattern atoms simultaneously against the space.
    Returns list of (substitution, witness-support) pairs.

    Factors form a relational product: the same support atom may witness more
    than one factor when the threaded substitution permits it.  The returned
    support records which atoms witnessed the row; it is not a linear-use set. -/
noncomputable def matchPattern (σ : Subst) (s : Space) (p : Pattern) :
    List (Subst × Finset Atom) :=
  let rec go : List Atom → Subst → Finset Atom → List (Subst × Finset Atom)
    | [], σ', witnesses => [(σ', witnesses)]
    | pat :: rest, σ', witnesses =>
        (matchOneInSpace σ' pat s).flatMap fun (σ'', a) =>
          go rest σ'' (witnesses ∪ {a})
  go p.atoms σ ∅

/-! ## Sink application -/

/-- Apply one instantiated row of a sink to a space.

For `head` and `tail`, a singleton batch selects its only ground value whenever
the requested count is positive.  Multi-row work-queue execution uses
`BatchSinkProvider` below; applying this function repeatedly is not the MM2
batch semantics of those reductions. -/
def applySink (s : Space) (σ : Subst) (sink : Sink) : Space :=
  match sink with
  | .add a    =>
    let a' := applySubst σ a
    if isGroundAtom a' then s ∪ {a'} else s
  | .remove a =>
    s.erase (applySubst σ a)
  | .head count a =>
    let a' := applySubst σ a
    if count > 0 && isGroundAtom a' then s ∪ {a'} else s
  | .tail count a =>
    let a' := applySubst σ a
    if count > 0 && isGroundAtom a' then s ∪ {a'} else s

/-- Apply all sinks of a template to a space. -/
def applySinks (s : Space) (σ : Subst) (tmpl : Template) : Space :=
  tmpl.sinks.foldl (applySink · σ) s

/-! ## Batched sink-provider interface -/

/-- A semantic provider for one family of authored sink declarations.

The support model creates one private state per authored sink, stages every
successful match into that state, and finalizes each sink once.  The dependent `Stage` carrier
allows insertion, extrema, aggregation, files, solvers, and future plugins to
use different state without putting host implementations in the language.
`finalize` returns only the new mathematical space; authorization, faults, and
receipts belong to the foreign-capability envelope layered over this core. -/
structure BatchSinkProvider (Operator : Type*) where
  Stage : Operator → Type*
  init : (operator : Operator) → Stage operator
  stage : (operator : Operator) → Stage operator → Subst → Stage operator
  finalize : (operator : Operator) → Stage operator → Space → Space

namespace BatchSinkProvider

/-- Stage every match row for one authored sink before any finalization. -/
def stageAll {Operator : Type*} (provider : BatchSinkProvider Operator)
    (operator : Operator) (rows : List Subst) : provider.Stage operator :=
  rows.foldl (provider.stage operator) (provider.init operator)

/-- Finalize authored sinks from left to right after independently staging all
match rows for each sink.  This is the support model's batching.  The kernel's
`transform_multi_multi_io` writes the instances of every `+` sink while it
stages, before it finalizes the other sinks in order (`Mainline.applyMainlineSinks`),
so the two differ when a `+` sink follows a sink that removes the same instance. -/
def run {Operator : Type*} (provider : BatchSinkProvider Operator)
    (rows : List Subst) : Space → List Operator → Space
  | space, [] => space
  | space, operator :: rest =>
      run provider rows
        (provider.finalize operator (provider.stageAll operator rows) space)
        rest

@[simp] theorem run_nil {Operator : Type*}
    (provider : BatchSinkProvider Operator) (rows : List Subst)
    (space : Space) :
    provider.run rows space [] = space :=
  rfl

@[simp] theorem run_cons {Operator : Type*}
    (provider : BatchSinkProvider Operator) (rows : List Subst)
    (space : Space) (operator : Operator) (rest : List Operator) :
    provider.run rows space (operator :: rest) =
      provider.run rows
        (provider.finalize operator (provider.stageAll operator rows) space)
        rest :=
  rfl

end BatchSinkProvider

/-! ## Rule firing -/

/-- All possible spaces that result from firing rule `r` in space `s`.
    Non-determinism arises from multiple matching positions in the space. -/
noncomputable def fireRule (s : Space) (r : ExecRule) : List Space :=
  (matchPattern [] s r.pat).map fun (σ, _consumed) =>
    applySinks s σ r.tmpl

/-! ## Source-aware matching -/

/-- Evaluate a single `SourceFactor` against a space.
    Returns list of (extended substitution, consumed atom) pairs.

    - `btm pat`: match `pat` against the available space (same as compat)
    - `eqConstraint pat witness`: substitute current bindings into `pat`,
      check if the result exists in the space, and if so match `witness`
      against the found atom (typically binding `witness` to it).
    - `neqConstraint pat witness`: substitute current bindings into `pat`,
      REMOVE the result from the space, then match `witness` against
      each remaining atom (inequality/exclusion filter).

    This is the support model's reading; the kernel reads `==` and `!=` over stored
    atoms (see `SourceFactor`). -/
noncomputable def matchSourceFactor (σ : Subst) (s : Space) (src : SourceFactor) :
    List (Subst × Atom) :=
  match src with
  | .btm pat => matchOneInSpace σ pat s
  | .eqConstraint pat witness =>
    let target := applySubst σ pat
    if target ∈ s then
      match matchAtom σ witness target with
      | some σ' => [(σ', target)]
      | none => []
    else []
  | .neqConstraint pat witness =>
    let target := applySubst σ pat
    let remaining := s.erase target
    matchOneInSpace σ witness remaining

/-- Match a list of explicit source factors against a space.
    Like `matchPattern`, this is a relational product.  Factors may reuse the
    same support atom; the accumulated finite set records witnesses but does
    not impose linear consumption. -/
noncomputable def matchSourceFactors (σ : Subst) (s : Space)
    (factors : List SourceFactor) : List (Subst × Finset Atom) :=
  let rec go : List SourceFactor → Subst → Finset Atom →
      List (Subst × Finset Atom)
    | [], σ', witnesses => [(σ', witnesses)]
    | src :: rest, σ', witnesses =>
        (matchSourceFactor σ' s src).flatMap fun (σ'', a) =>
          go rest σ'' (witnesses ∪ {a})
  go factors σ ∅

/-- Match an `InputSpec` against a space.
    Dispatches to `matchPattern` for compat mode or
    `matchSourceFactors` for explicit mode. -/
noncomputable def matchInputSpec (σ : Subst) (s : Space)
    (input : InputSpec) : List (Subst × Finset Atom) :=
  match input with
  | .compat pat => matchPattern σ s pat
  | .explicit factors => matchSourceFactors σ s factors

/-- Fire a `SourceExecRule` in a space.
    After matching the input specification, any source guards are checked
    as substitution-level filters before applying sinks. -/
noncomputable def fireSourceRule (s : Space) (r : SourceExecRule) : List Space :=
  ((matchInputSpec [] s r.input).filter fun (σ, _) =>
    matchSourceGuards σ r.guards).map fun (σ, _consumed) =>
    applySinks s σ r.tmpl

/-- When a source rule has no guards, `fireSourceRule` is just
    `matchInputSpec` followed by `applySinks` (no filtering). -/
private theorem matchSourceGuards_nil (σ : Subst) : matchSourceGuards σ [] = true := by
  simp [matchSourceGuards, List.all_nil]

private theorem filter_matchSourceGuards_nil {l : List (Subst × Finset Atom)} :
    l.filter (fun (σ, _) => matchSourceGuards σ []) = l := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.filter_cons]
    rw [matchSourceGuards_nil]; simp [ih]

theorem fireSourceRule_no_guards (s : Space) (r : SourceExecRule)
    (hg : r.guards = []) :
    fireSourceRule s r =
      (matchInputSpec [] s r.input).map fun (σ, _consumed) =>
        applySinks s σ r.tmpl := by
  simp only [fireSourceRule, hg, filter_matchSourceGuards_nil]

/-- `fireSourceRule` on a compat-mode rule agrees with `fireRule`. -/
theorem fireSourceRule_compat (s : Space) (r : ExecRule) :
    fireSourceRule s r.toSourceRule = fireRule s r := by
  simp only [fireSourceRule, fireRule, ExecRule.toSourceRule, matchInputSpec,
    filter_matchSourceGuards_nil]

/-! ## Structural lemmas -/

/-- `applySink (.add a)` with a fully ground atom increases space by 1 (if absent). -/
theorem applySink_add_card (s : Space) (σ : Subst) (a : Atom)
    (hg : isGroundAtom (applySubst σ a) = true) (hna : applySubst σ a ∉ s) :
    Finset.card (applySink s σ (.add a)) = Finset.card s + 1 := by
  simp only [applySink, hg, ite_true]
  rw [Finset.card_union_of_disjoint]
  · simp
  · simp [Finset.disjoint_left]; exact fun h => hna h

/-- `applySink (.remove a)` decreases space by 1 (if present). -/
theorem applySink_remove_card (s : Space) (σ : Subst) (a : Atom)
    (hm : applySubst σ a ∈ s) :
    Finset.card (applySink s σ (.remove a)) = Finset.card s - 1 := by
  simp only [applySink]
  exact Finset.card_erase_of_mem hm

/-- `applySinks` on empty template is identity. -/
theorem applySinks_empty (s : Space) (σ : Subst) :
    applySinks s σ ⟨[]⟩ = s := rfl

/-- Applying a template that only adds keeps original atoms. -/
theorem applySink_add_mem (s : Space) (σ : Subst) (a b : Atom)
    (hm : b ∈ s) :
    b ∈ applySink s σ (.add a) := by
  simp only [applySink]
  split_ifs with hg
  · exact Finset.mem_union_left _ hm
  · exact hm

/-- Applying a head sink to one row keeps original atoms. -/
theorem applySink_head_mem (s : Space) (σ : Subst) (count : Nat) (a b : Atom)
    (hm : b ∈ s) :
    b ∈ applySink s σ (.head count a) := by
  simp only [applySink]
  split_ifs with hready
  · exact Finset.mem_union_left _ hm
  · exact hm

/-- Applying a tail sink to one row keeps original atoms. -/
theorem applySink_tail_mem (s : Space) (σ : Subst) (count : Nat) (a b : Atom)
    (hm : b ∈ s) :
    b ∈ applySink s σ (.tail count a) := by
  simp only [applySink]
  split_ifs with hready
  · exact Finset.mem_union_left _ hm
  · exact hm

/-! ## Substitution extension -/

mutual
  /-- `matchAtom` only extends the substitution: existing bindings are preserved.
      This is the key structural invariant of first-order pattern matching. -/
  theorem matchAtom_extends (σ : Subst) (pat conc : Atom) (σ' : Subst)
      (h : matchAtom σ pat conc = some σ')
      (v : String) (a : Atom) (hva : (v, a) ∈ σ) :
      (v, a) ∈ σ' := by
    match pat, conc with
    | .var w, b =>
      simp only [matchAtom] at h
      cases heq : σ.lookup w with
      | some a' =>
        rw [heq] at h; simp only at h
        split_ifs at h; simp_all
      | none =>
        rw [heq] at h; simp only at h
        cases h; exact List.mem_cons_of_mem _ hva
    | .symbol s, .symbol t =>
      simp only [matchAtom] at h
      split_ifs at h; simp_all
    | .grounded g, .grounded k =>
      simp only [matchAtom] at h
      split_ifs at h; simp_all
    | .expression ps, .expression cs =>
      simp only [matchAtom] at h
      exact matchAtom_extends.matchAtomList_extends σ ps cs σ' h v a hva
    | .symbol _, .var _ => simp [matchAtom] at h
    | .symbol _, .grounded _ => simp [matchAtom] at h
    | .symbol _, .expression _ => simp [matchAtom] at h
    | .grounded _, .var _ => simp [matchAtom] at h
    | .grounded _, .symbol _ => simp [matchAtom] at h
    | .grounded _, .expression _ => simp [matchAtom] at h
    | .expression _, .var _ => simp [matchAtom] at h
    | .expression _, .symbol _ => simp [matchAtom] at h
    | .expression _, .grounded _ => simp [matchAtom] at h

  theorem matchAtom_extends.matchAtomList_extends (σ : Subst) (pats concs : List Atom) (σ' : Subst)
      (h : matchAtom.matchAtomList σ pats concs = some σ')
      (v : String) (a : Atom) (hva : (v, a) ∈ σ) :
      (v, a) ∈ σ' := by
    match pats, concs with
    | [], [] => simp [matchAtom.matchAtomList] at h; rw [← h]; exact hva
    | [], _ :: _ => simp [matchAtom.matchAtomList] at h
    | _ :: _, [] => simp [matchAtom.matchAtomList] at h
    | p :: ps, c :: cs =>
      simp only [matchAtom.matchAtomList] at h
      cases heq : matchAtom σ p c with
      | none => rw [heq] at h; simp at h
      | some σ'' =>
        rw [heq] at h
        have hext := matchAtom_extends σ p c σ'' heq v a hva
        exact matchAtom_extends.matchAtomList_extends σ'' ps cs σ' h v a hext
end

/-! ## matchOneInSpace membership -/

/-- If `a ∈ s` and `matchAtom σ pat a = some σ'`, then `(σ', a)` appears
    in `matchOneInSpace σ pat s`.  This is the key helper for proving
    forward soundness of `cmatchPattern` vs `matchPattern`. -/
theorem matchOneInSpace_mem (σ : Subst) (pat : Atom) (s : Space) (a : Atom)
    (ha : a ∈ s) (σ' : Subst) (hm : matchAtom σ pat a = some σ') :
    (σ', a) ∈ matchOneInSpace σ pat s := by
  unfold matchOneInSpace
  rw [List.mem_filterMap]
  exact ⟨a, Finset.mem_toList.mpr ha, by simp [hm]⟩

/-- If `(σ', a) ∈ matchOneInSpace σ pat s`, then `a ∈ s` and
    `matchAtom σ pat a = some σ'`.  Reverse of `matchOneInSpace_mem`. -/
theorem matchOneInSpace_spec (σ : Subst) (pat : Atom) (s : Space)
    (σ' : Subst) (a : Atom)
    (h : (σ', a) ∈ matchOneInSpace σ pat s) :
    a ∈ s ∧ matchAtom σ pat a = some σ' := by
  unfold matchOneInSpace at h
  rw [List.mem_filterMap] at h
  obtain ⟨b, hb_mem, hb_map⟩ := h
  simp only [Option.map_eq_some_iff] at hb_map
  obtain ⟨σ'', hm, heq⟩ := hb_map
  cases heq
  exact ⟨Finset.mem_toList.mp hb_mem, hm⟩

/-! ## Canary tests -/

section CanaryTests

-- API types typecheck
#check @matchAtom
#check @applySubst
#check @isGroundAtom
#check @matchPattern
#check @fireRule
#check @applySinks

-- Sink predicates (Syntax.lean)
example : (mkAdd (.symbol "x")).isAdd = true := rfl
example : (mkRemove (.symbol "x")).isRemove = true := rfl

-- applySinks_empty works
example (s : Space) (σ : Subst) : applySinks s σ ⟨[]⟩ = s := rfl

end CanaryTests

end Mettapedia.Languages.ProcessCalculi.MORK
