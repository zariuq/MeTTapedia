module

public import Mettapedia.GSLT.Compilation.Hosting.Ledger
public import Mettapedia.GSLT.Compilation.Hosting.Closing
public import Mettapedia.GSLT.LanguageDef.RestrictionBlocks.Reordering
public import Mettapedia.Languages.ProcessCalculi.Ambient.ReadCanon
public import Mettapedia.Languages.ProcessCalculi.Ambient.Plain

/-!
# Nested soups on the ledger store: ambients as located atoms

Mobile ambients with restriction (`Ambient.Full.AmbNuRawStep`, read through the ambient canonical form
`Ambient.Decoding.canonA`) are placed on the ledger store over located atoms. An ambient is not a sub-store: it is a
location, a name the ledger issues, and its content is the atoms placed at it.

* **Atoms** are components of the located calculus (`Ambient.Located`) over names: a marker `LAmb[p, ℓ, n]` places the
  ambient named `n` at the location `ℓ` inside `p`; a capability `LIn/LOut/LOpen[p, n, K]` sits at `p` with its
  continuation `K`; a bag, `LZero` and a restriction are processes not yet heated. Their free names are the public
  names of the source, the root location `root`, and the names the ledger has issued: the locations of ambients and
  the restricted names of the source.
* **Five rules** (`NestedRule`): `split` takes a bag and makes its members; `clear` takes `LZero`; `issue` takes a
  restriction, issues a name that is not public and makes its body at that name; `react` takes a capability and the
  marker of the ambient it moves or opens, reads the marker of the ambient it enters (or leaves), and makes the
  continuation and the marker moved (`Ambient.Steps.LocRedex`); `migrate` moves an atom placed at an opened location
  to the place the location was opened at, reading the opened marker and that the place is the root or the location
  of an ambient.
* **A state reads back** (`blockOf`, `readback`, `key`): its atoms with the issued names closed, under one restriction
  per issued name, form a block of the located calculus at the root, and the block read back at the root
  (`Ambient.Steps.presentBlock`) is an ambient process (`presentBlock_facts`). Its canonical form is the source state
  the state shows. Two enumerations of a state with closed atoms give reordered blocks (`blockOf_enumerations`), and
  reordered blocks at the root are presented as equivalent processes (`presentBlock_equivalent`), so a state shows at
  most one source state (`shows_unique`).
* **The potential** (`potential`) weighs an atom by its size, twice when it is not settled: not placed (a process not
  yet heated) or placed at an opened location.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Nested

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Substitution (freeVars closeFVar instantiateBVar liftBVars)
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (FreeIn)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType FreeTypeContext isObjectPattern)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks (Prenex Members ProcEquiv decompose decomposeList Reordered
  size sizeList rename decomposeList_renameOuter renameOuter_restrictOuter decomposeList_perm sizeList_perm
  sizeList_map_rename)
open Mettapedia.GSLT.Compilation.Hosting.Ledger (Occ Fir naming rule Enumerates)
open Mettapedia.Languages.ProcessCalculi.Ambient.Comm (ambientCoreCalc)
open Mettapedia.Languages.ProcessCalculi.Ambient.Full (AmbNuRawStep ambientBlock)
open Mettapedia.Languages.ProcessCalculi.Ambient.Located (locatedCalc locatedBlock)
open Mettapedia.Languages.ProcessCalculi.Ambient.Encoding (nameType procType NameContext)
open Mettapedia.Languages.ProcessCalculi.Ambient.Decoding (WellLocated placeAt canonA Plain decode_reorder decode_perm
  canonA_eq_iff)
open Mettapedia.Languages.ProcessCalculi.Ambient.Steps (LocRedex presentBlock lowered_facts unlift_equivalent
  padA_equivalent padA_typed padA_object)

/-! ## Located atoms -/

/-- **The free context of located atoms**: every free variable is a name. -/
def nameContext : FreeTypeContext := fun _ => some nameType

theorem nameContext_names : NameContext nameContext := ⟨fun _ _ same => (Option.some.inj same).symm⟩

/-- **An opened marker**: the ambient named `name` at `location`, opened at `place`. -/
def IsOpened (atom : Pattern) : Prop :=
  ∃ place location name, atom = .apply "LOpened" [.fvar place, .fvar location, name]

/-- **The names of an atom the ledger answers for**: its free names that are not public. -/
def hidden (publicNames : Finset String) (atom : Pattern) : Set String :=
  {n | n ∈ freeVars atom ∧ n ∉ publicNames}

/-- **An atom moved from one location to another**: the first location renamed to the second wherever it is free. -/
def relocate (source target : String) (atom : Pattern) : Pattern :=
  instantiateBVar (.fvar target) (closeFVar 0 source atom)

/-- **A live place**, as the atoms read show it: the root, read with nothing, or the location of an ambient, read with
its marker. -/
def Live (root place : String) (read : List Pattern) : Prop :=
  (place = root ∧ read = []) ∨ ∃ parent name, read = [.apply "LAmb" [parent, .fvar place, name]]

/-- **The rules of nested soups**, with the names each issues: `split`, `clear`, `issue` (a name that is not public),
`react` and `migrate`. -/
def NestedRule (root : String) (publicNames : Finset String) (r : RuleInstance Pattern) (fresh : List String) :
    Prop :=
  (∃ elements : List Pattern, r = rule [.collection .hashBag elements none] [] elements ∧ fresh = []) ∨
    (r = rule [.apply "LZero" []] [] [] ∧ fresh = []) ∨
    (∃ (binder : Option String) (body : Pattern) (n : String), n ∉ publicNames ∧
      r = rule [.apply "LNu" [.lambda binder body]] [] [instantiateBVar (.fvar n) body] ∧ fresh = [n]) ∨
    (∃ redex : LocRedex, r = rule [redex.capabilityPart, redex.markerPart] redex.keptParts
      [redex.continuationOf, redex.movedPart] ∧ fresh = []) ∨
    ∃ (atom : Pattern) (location place : String) (name : Pattern) (live : List Pattern),
      placeAt atom = some (.fvar location) ∧ Live root place live ∧
      r = rule [atom] (.apply "LOpened" [.fvar place, .fvar location, name] :: live)
        [relocate location place atom] ∧ fresh = []

/-- **The store**: the ledger store over located atoms, under the rules of nested soups. -/
abbrev store (root : String) (publicNames : Finset String) :=
  Ledger.store (hidden publicNames) (NestedRule root publicNames)

/-- A state of the store: a configuration of located atoms and the names it has issued. -/
abbrev State := Ledger.State Pattern String

/-- **The store as a system**: its admitted firings. -/
abbrev target (root : String) (publicNames : Finset String) : GSLT :=
  Ledger.target (hidden publicNames) (NestedRule root publicNames)

/-! ## Reading a state back -/

/-- **The block of a state**: its atoms with the root and the issued names closed, the root outermost and the last
issued name innermost, under one restriction per issued name. -/
def blockOf (root : String) (names : List String) (atoms : List Pattern) : Prenex :=
  (decomposeList locatedBlock (atoms.map (closeNamesAt 0 (root :: names)))).restrictOuter names.length

/-- **The process a state reads back as**: its block, read back at the root. -/
def readback (root : String) (names : List String) (atoms : List Pattern) : Pattern :=
  presentBlock (blockOf root names atoms)

/-- **The key of a state**: the ambient canonical form of the process it reads back as. -/
def key (root : String) (names : List String) (atoms : List Pattern) : Pattern :=
  canonA (readback root names atoms)

/-- **The facts of a block at the root**: well-located, its components typed in the context of its restrictions and
the root, and object patterns. -/
def Facts (form : Prenex) : Prop :=
  WellLocated (· = Pattern.bvar 0) (.bvar 0) form ∧
    Members locatedCalc locatedBlock nameContext (List.replicate form.count nameType ++ [nameType]) form.components ∧
    ∀ component ∈ form.components, isObjectPattern component = true

/-- **A pattern typed without bound variables has no free variable.** -/
theorem closed_of_typed {language : Mettapedia.OSLF.MeTTaIL.Syntax.LanguageDef.Source} {free : FreeTypeContext}
    {pattern : Pattern} {type : Mettapedia.OSLF.MeTTaIL.Syntax.TypeExpr} (typed : HasType language free [] pattern type) :
    ∀ index, ¬ FreeIn index pattern :=
  fun _ used => Nat.not_lt_zero _ (used.lt_of_scoped typed.isWellScopedAt)

/-- **Atoms read back over names**: the atoms have no free variables, and their block has the facts of a block at the
root. -/
def Reads (root : String) (names : List String) (atoms : List Pattern) : Prop :=
  (∀ atom ∈ atoms, ∀ index, ¬ FreeIn index atom) ∧ Facts (blockOf root names atoms)

/-- **A sound state**: its equations are trivial, the root is public and no issued name is, every hidden name of an
atom is issued (the ledger's `Invariant`), and its atoms are plain or opened markers. -/
structure Sound (root : String) (publicNames : Finset String) (σ : State) : Prop where
  trivialEquations : ∀ e ∈ σ.1.equations, e.1 = e.2
  rootPublic : root ∈ publicNames
  issued : Invariant (naming (hidden publicNames)) σ
  issuedHidden : ∀ n ∈ σ.2, n ∉ publicNames
  plain : ∀ o ∈ σ.1.present, Plain o.1 ∨ IsOpened o.1

/-- **A state shows a source state** when an enumeration of it reads back as a process with that key. -/
def Shows (root : String) (a : Pattern) (σ : State) : Prop :=
  ∃ names occurrences, Enumerates σ names occurrences ∧ Reads root names (occurrences.map Prod.fst) ∧
    key root names (occurrences.map Prod.fst) = a

/-- **A state of the store related to a source state**: a sound state that shows it. -/
structure Related (root : String) (publicNames : Finset String) (a : Pattern) (σ : State) : Prop where
  sound : Sound root publicNames σ
  shows : Shows root a σ

/-! ## Two enumerations read back alike -/

/-- **Atoms in another order over names in another order make a reordered block.** -/
theorem blockOf_reordered (root : String) {names names' : List String} {atoms atoms' : List Pattern}
    (namesPerm : names.Perm names') (distinct : names.Nodup) (atomsPerm : atoms.Perm atoms')
    (closed : ∀ atom ∈ atoms, ∀ index, ¬ FreeIn index atom) :
    Reordered (blockOf root names atoms) (blockOf root names' atoms') := by
  obtain ⟨order, isOrder, renames⟩ := closeNamesAt_perm namesPerm distinct
  have length : names'.length = names.length := namesPerm.length_eq.symm
  have renamed : atoms.map (closeNamesAt 0 (root :: names')) =
      (atoms.map (closeNamesAt 0 (root :: names))).map (rename (Prenex.permute names.length order)) := by
    rw [List.map_map]
    exact List.map_congr_left fun atom member => closeNamesAt_outer_perm root length renames (closed atom member)
  have byNames : Reordered (blockOf root names atoms) (blockOf root names' atoms) := by
    unfold blockOf
    rw [renamed, decomposeList_renameOuter, length]
    exact (renameOuter_restrictOuter isOrder _).symm
  exact byNames.trans ((decomposeList_perm locatedBlock (atomsPerm.map _)).restrictOuter _)

/-- **Two enumerations of a state with closed atoms make reordered blocks.** -/
theorem blockOf_enumerations (root : String) {σ : State} {names names' : List String}
    {occurrences occurrences' : List (Occ Pattern)} (first : Enumerates σ names occurrences)
    (second : Enumerates σ names' occurrences') (closed : ∀ atom ∈ occurrences.map Prod.fst, ∀ index, ¬ FreeIn index atom) :
    Reordered (blockOf root names (occurrences.map Prod.fst)) (blockOf root names' (occurrences'.map Prod.fst)) := by
  obtain ⟨namesPerm, occurrencesPerm⟩ := first.perm second
  exact blockOf_reordered root namesPerm first.names_nodup (occurrencesPerm.map _) closed

/-- **A block at the root is presented as an ambient process**: closed, typed, and an object pattern. -/
theorem presentBlock_facts {form : Prenex} (facts : Facts form) :
    HasType ambientCoreCalc nameContext [] (presentBlock form) procType ∧ isObjectPattern (presentBlock form) = true := by
  have lowered := lowered_facts (fuel := 3 * form.mass + 3) facts.1 facts.2.1
  exact ⟨padA_typed lowered.1 lowered.2.1, padA_object _ lowered.2.1⟩

/-- **Reordered blocks at the root are presented as equivalent processes.** -/
theorem presentBlock_equivalent {first second : Prenex} (firstFacts : Facts first) (secondFacts : Facts second)
    (reordered : Reordered first second) :
    ProcEquiv ambientCoreCalc ambientBlock nameContext [] (presentBlock first) (presentBlock second) := by
  have firstLowered := lowered_facts (fuel := 3 * first.mass + 3) firstFacts.1 firstFacts.2.1
  have secondLowered := lowered_facts (fuel := 3 * second.mass + 3) secondFacts.1 secondFacts.2.1
  obtain ⟨count, firstComponents⟩ := first
  obtain ⟨count', secondComponents⟩ := second
  obtain ⟨countEq, order, isOrder, permutation⟩ := reordered
  simp only at countEq isOrder permutation
  subst countEq
  have sameMass : (⟨count, secondComponents⟩ : Prenex).mass = (⟨count, firstComponents⟩ : Prenex).mass := by
    simp only [Prenex.mass]
    rw [← sizeList_perm permutation, sizeList_map_rename]
  have decoded := Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.symm _ _ (decode_reorder (3 * (⟨count, firstComponents⟩ : Prenex).mass + 2) (.bvar 0) isOrder
      firstFacts.2.1))
    (Relation.EqvGen.symm _ _ (decode_perm (3 * (⟨count, firstComponents⟩ : Prenex).mass + 2) (.bvar 0)
      permutation.symm secondFacts.2.1))
  have lowered := unlift_equivalent firstLowered.1 secondLowered.1
    (by rw [firstLowered.2.2, secondLowered.2.2, sameMass]; exact decoded)
  exact .trans _ _ _ (.symm _ _ (padA_equivalent _ (Nat.lt_succ_self _) firstLowered.1 firstLowered.2.1))
    (.trans _ _ _ lowered (padA_equivalent _ (Nat.lt_succ_self _) secondLowered.1 secondLowered.2.1))

/-- **Reordered blocks at the root have one key.** -/
theorem canonA_presentBlock_eq {first second : Prenex} (firstFacts : Facts first) (secondFacts : Facts second)
    (reordered : Reordered first second) : canonA (presentBlock first) = canonA (presentBlock second) :=
  (canonA_eq_iff nameContext_names (presentBlock_facts firstFacts).1 (presentBlock_facts firstFacts).2
    (presentBlock_facts secondFacts).1 (presentBlock_facts secondFacts).2).mpr
    (presentBlock_equivalent firstFacts secondFacts reordered)

/-- **A state shows at most one source state.** -/
theorem shows_unique {root : String} {a b : Pattern} {σ : State} (first : Shows root a σ) (second : Shows root b σ) :
    a = b := by
  obtain ⟨names, occurrences, enumerates, ⟨closed, facts⟩, rfl⟩ := first
  obtain ⟨names', occurrences', enumerates', ⟨-, facts'⟩, rfl⟩ := second
  exact canonA_presentBlock_eq facts facts' (blockOf_enumerations root enumerates enumerates' closed)

/-! ## The source -/

/-- **Mobile ambients, read through their canonical forms**: a source state steps to the key of every reduct of every
closed process with its key. -/
def SourceStep (a b : Pattern) : Prop :=
  ∃ P Q : Pattern, HasType ambientCoreCalc nameContext [] P procType ∧ isObjectPattern P = true ∧
    canonA P = a ∧ canonA Q = b ∧ AmbNuRawStep P Q

/-- **The source system**: mobile ambients with restriction, processes read through their canonical forms. -/
def source : GSLT := equalityGSLT Pattern SourceStep

/-! ## The potential -/

/-- **The locations a state has opened**: the locations of its opened markers. -/
def opened (σ : State) : Set String :=
  {location | ∃ o ∈ σ.1.present, ∃ place name, o.1 = .apply "LOpened" [place, .fvar location, name]}

/-- **A settled atom**: placed, and not at an opened location. -/
def Settled (σ : State) (atom : Pattern) : Prop :=
  ∃ place, placeAt atom = some place ∧ ∀ location, place = .fvar location → location ∉ opened σ

/-- **The weight of an atom**: its size when settled, twice its size otherwise. -/
noncomputable def weight (σ : State) (atom : Pattern) : ℕ :=
  haveI := Classical.propDecidable (Settled σ atom)
  if Settled σ atom then size atom else 2 * size atom

/-- **The potential of a state**: the weights of its atoms. -/
noncomputable def potential (σ : State) : ℕ := ∑ o ∈ σ.1.present, weight σ o.1

theorem weight_le (σ : State) (atom : Pattern) : weight σ atom ≤ 2 * size atom := by
  unfold weight
  split_ifs <;> omega

theorem weight_of_not_settled {σ : State} {atom : Pattern} (unsettled : ¬ Settled σ atom) :
    weight σ atom = 2 * size atom := by
  unfold weight
  exact ite_eq_right unsettled

theorem weight_of_settled {σ : State} {atom : Pattern} (settled : Settled σ atom) : weight σ atom = size atom := by
  unfold weight
  exact ite_eq_left settled

theorem potential_eq {σ : State} {names : List String} {occurrences : List (Occ Pattern)}
    (enumerates : Enumerates σ names occurrences) : potential σ = (occurrences.map fun o => weight σ o.1).sum := by
  have same : σ.1.present = occurrences.toFinset := Finset.ext fun o => by
    rw [List.mem_toFinset]
    exact (enumerates.mem_occurrences o).symm
  rw [potential, same, List.sum_toFinset _ enumerates.occurrences_nodup]

#print axioms shows_unique

end Mettapedia.GSLT.Compilation.Hosting.Nested
