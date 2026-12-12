module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEIndexedSubtypePullCoordinates
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullRawCastCoordinates

/-!
# A live type cursor opens and advances under an extending name map

An annotation opening and every later supertype probe use the actual
reached module service. Already returned names remain paired even when
the next probe allocates a different spelling. Completed absence,
semantic limit, and an unavailable source are separate observations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedPullApplicability

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.ReadOnlyQuery
open Spec.Type.Presentation (TypeSubst)
open TypeFreshReadEquivalence (atom_rename_presentation)
open HEImportedSymbolTypes (Key Value)
open HEImportedRawTypes (DeclarationsRelated)
open HEPullRawCast (renameInferred)
open HEOrderedApplicability (Inferred)
open HEPullApplicability (Pull)
open TypeReadSupply (Supply remember remember_old)
open SubtypeClosureRounds (Comparisons)
open SubtypeClosureCoordinates (AlphaEquivariant)
open Mettapedia.Languages.MeTTa.HE.EquationFreshening (atomVariables_eq_typeVars)

def inferredNames : Inferred → List String
  | .type value => atomVariables value
  | .failure ascribed diagnostic => atomVariables ascribed ++ atomVariables diagnostic

def Cursor.names : Cursor → List String
  | .family word => word.flatMap inferredNames
  | .symbolic subject _ cursor => atomVariables subject ++ cursor.names

def Cursor.renameAt (names : Equiv.Perm String) (supply : Supply) : Cursor → Cursor
  | .family word => .family (word.map (renameInferred names))
  | .symbolic subject limit cursor => .symbolic (renameAtom names subject) limit (cursor.renamed names supply)

inductive GrowingOpen (p : Equiv.Perm String) (live : List String) :
    (Option Cursor × Supply) → (Option Cursor × Supply) → Prop where
  | unavailable (first second : Supply) : GrowingOpen p live (none,first) (none,second)
  | opened (q : Equiv.Perm String) {cursor : Cursor} {first second : Supply}
      (agrees : ∀ name ∈ live, q name = p name)
      (left : live ++ cursor.names ⊆ first.used) (right : (live ++ cursor.names).map q ⊆ second.used) :
      GrowingOpen p live (some cursor,first) (some (cursor.renameAt q second),second)

inductive GrowingPull (p : Equiv.Perm String) (live : List String) :
    (Pull Inferred Cursor × Supply) → (Pull Inferred Cursor × Supply) → Prop where
  | unavailable (first second : Supply) : GrowingPull p live (.unavailable,first) (.unavailable,second)
  | exhausted (q : Equiv.Perm String) {first second : Supply}
      (agrees : ∀ name ∈ live, q name = p name)
      (left : live ⊆ first.used) (right : live.map q ⊆ second.used) :
      GrowingPull p live (.endOfStream,first) (.endOfStream,second)
  | item (q : Equiv.Perm String) {offer : Inferred} {cursor : Cursor} {first second : Supply}
      (agrees : ∀ name ∈ live, q name = p name)
      (left : live ++ (cursor.names ++ inferredNames offer) ⊆ first.used)
      (right : (live ++ (cursor.names ++ inferredNames offer)).map q ⊆ second.used) :
      GrowingPull p live (.item offer cursor,first) (.item (renameInferred q offer) (cursor.renameAt q second),second)

private theorem seed_cursor_names (subject : Atom) (seeds : List Atom) (first : Supply) :
    (Cursor.symbolic subject 0 (ScopedSubtypeSearch.start seeds first)).names =
      atomVariables subject ++ (atomListVariables seeds ++ atomListVariables seeds) := by
  simp [Cursor.names,ScopedSubtypeSearch.Cursor.names,ScopedSubtypeSearch.start,
    SubtypeClosureCoordinates.entryNames,SubtypeClosureRounds.start,List.map_map,Function.comp_def]

private theorem start_renamed (p : Equiv.Perm String) (seeds : List Atom) (first second : Supply) :
    ScopedSubtypeSearch.start (seeds.map (renameAtom p)) second =
      (ScopedSubtypeSearch.start seeds first).renamed p (remember second (seeds.map (renameAtom p))) := by
  simp [ScopedSubtypeSearch.start,ScopedSubtypeSearch.Cursor.renamed,SubtypeClosureCoordinates.renameState,
    SubtypeClosureRounds.start,SubtypeClosureCoordinates.renameEntry,List.map_map,Function.comp_def]

theorem seeds_related (p : Equiv.Perm String) (live : List String)
    {subject : Atom} (covered : atomVariables subject ⊆ live) (limit : Nat)
    {first second : List Atom × Supply} (related : TypeReadWorlds.ResultRelated p live first second)
    {Key Reply : Type} (leftStore rightStore : Key → Reply) :
    GrowingOpen p live
      (run leftStore (seedsToCursor subject limit first.1 first.2)).answer
      (run rightStore (seedsToCursor (renameAtom p subject) limit second.1 second.2)).answer := by
  obtain ⟨q,agrees,carried,left,right⟩ := related
  have subjectSame := TypeReadWorlds.retained_term_unchanged p q live agrees subject
    (show TypeSubst.typeVars subject ⊆ live from atomVariables_eq_typeVars subject ▸ covered)
  cases empty : first.1 with
  | nil =>
    have other : second.1 = [] := by simpa only [empty,List.map_nil] using carried
    simp only [seedsToCursor,other,run]
    have static : (Cursor.family [.type Atom.undefinedType]).renameAt q second.2 = .family [.type Atom.undefinedType] := by
      simp [Cursor.renameAt,renameInferred,Atom.undefinedType]
    have paired : GrowingOpen p live (some (.family [.type Atom.undefinedType]),first.2)
        (some ((Cursor.family [.type Atom.undefinedType]).renameAt q second.2),second.2) := by
      apply GrowingOpen.opened q agrees
      · simpa [Cursor.names,inferredNames,Atom.undefinedType,atomVariables,atomListVariables,empty] using left
      · simpa [Cursor.names,inferredNames,Atom.undefinedType,atomVariables,atomListVariables,empty] using right
    rwa [static] at paired
  | cons seed later =>
    have options : second.1 = renameAtom q seed :: later.map (renameAtom q) := by
      simpa only [empty,List.map_cons] using carried
    simp only [seedsToCursor,options,run]
    rw [← subjectSame]
    have introduced := start_renamed q (seed :: later) first.2 second.2
    simp only [List.map_cons] at introduced
    rw [introduced]
    refine GrowingOpen.opened q agrees ?_ ?_
    · intro name member
      have wanted : name ∈ live ++ atomListVariables (seed :: later) := by
        change name ∈ live ++ (Cursor.symbolic subject 0 (ScopedSubtypeSearch.start (seed :: later) first.2)).names at member
        rw [seed_cursor_names] at member
        simp only [List.mem_append] at member ⊢
        rcases member with old | authored | ready | pending
        · exact .inl old
        · exact .inl (covered authored)
        · exact .inr ready
        · exact .inr pending
      apply remember_old
      apply left
      rw [empty]
      exact wanted
    · intro name member
      obtain ⟨prior,present,rfl⟩ := List.mem_map.mp member
      have wanted : prior ∈ live ++ atomListVariables (seed :: later) := by
        change prior ∈ live ++ (Cursor.symbolic subject 0 (ScopedSubtypeSearch.start (seed :: later) first.2)).names at present
        rw [seed_cursor_names] at present
        simp only [List.mem_append] at present ⊢
        rcases present with old | authored | ready | pending
        · exact .inl old
        · exact .inl (covered authored)
        · exact .inr ready
        · exact .inr pending
      apply remember_old
      apply right
      rw [empty]
      exact List.mem_map.mpr ⟨prior,wanted,rfl⟩

theorem begin_indexed_symbol_related {First Second : Type}
    (firstSource : TypeSource First) (secondSource : TypeSource Second) {firstLookup secondLookup : Lookup}
    (firstUses : firstSource.lookup = some firstLookup) (secondUses : secondSource.lookup = some secondLookup)
    (firstStore secondStore : Key → Value) (sameLimit : (firstStore .searchDepth).asDepth = (secondStore .searchDepth).asDepth)
    (p : Equiv.Perm String) (live : List String) (subject : String) (first second : Supply)
    (lookup : DeclarationsRelated p live (run firstStore (firstLookup .assignment first (.symbol subject))).answer
      (run secondStore (secondLookup .assignment second (.symbol subject))).answer) :
    GrowingOpen p live (run firstStore (beginTypes firstSource first (.symbol subject))).answer
      (run secondStore (beginTypes secondSource second (.symbol subject))).answer := by
  simp only [beginTypes,firstUses,secondUses,run,run_bind,← sameLimit]
  generalize left : (run firstStore (firstLookup .assignment first (.symbol subject))).answer = a at lookup ⊢
  generalize right : (run secondStore (secondLookup .assignment second (.symbol subject))).answer = b at lookup ⊢
  cases lookup with
  | unavailable => exact .unavailable _ _
  | complete related =>
    exact seeds_related p live (subject := .symbol subject) (by intro name found; cases found)
      (firstStore .searchDepth).asDepth related firstStore secondStore

private theorem depth_failure_renamed (p : Equiv.Perm String) (subject : Atom) (limit : Nat) :
    renameInferred p (HESubtypeDemands.depthFailure subject limit) =
      HESubtypeDemands.depthFailure (renameAtom p subject) limit := by
  simp [renameInferred,HESubtypeDemands.depthFailure,HESubtypeDemands.depthError,Atom.error,Atom.undefinedType,
    atom_rename_presentation]

private theorem depth_failure_support (subject : Atom) (limit : Nat) :
    inferredNames (HESubtypeDemands.depthFailure subject limit) = atomVariables subject := by
  simp [inferredNames,HESubtypeDemands.depthFailure,HESubtypeDemands.depthError,Atom.error,Atom.undefinedType,
    atomListVariables,atomVariables]

theorem decode_related (p : Equiv.Perm String) (live : List String) (subject : Atom)
    (covered : atomVariables subject ⊆ live) (limit : Nat) {first second : ScopedSubtypeSearch.Result Atom}
    (pulled : ScopedSubtypeSearch.PullRelated p live first second) :
    GrowingPull p live (decode subject limit first) (decode (renameAtom p subject) limit second) := by
  obtain ⟨q,agrees,moved,shape,left,right⟩ := pulled
  have subjectSame := TypeReadWorlds.retained_term_unchanged p q live agrees subject
    (show TypeSubst.typeVars subject ⊆ live from atomVariables_eq_typeVars subject ▸ covered)
  have retains {names : List String} (includes : names ⊆ live ++ first.names) :
      names ⊆ first.cursor.supply.used ∧ names.map q ⊆ second.cursor.supply.used := by
    refine ⟨fun _ member => left (includes member),?_⟩
    intro name member
    obtain ⟨old,known,rfl⟩ := List.mem_map.mp member
    exact right (List.mem_map.mpr ⟨old,includes known,rfl⟩)
  cases stop : first.stop with
  | paused =>
    have secondStop : second.stop = .paused := by rw [moved,stop]; rfl
    simp only [decode,stop,secondStop]
    exact .unavailable _ _
  | complete =>
    have secondStop : second.stop = .complete := by rw [moved,stop]; rfl
    simp only [decode,stop,secondStop]
    obtain ⟨firstKeeps,secondKeeps⟩ := retains (names := live) (fun _ known => List.mem_append_left _ known)
    exact .exhausted q agrees firstKeeps secondKeeps
  | limit depth =>
    have secondStop : second.stop = .limit depth := by rw [moved,stop]; rfl
    simp only [decode,stop,secondStop]
    rw [← subjectSame,← depth_failure_renamed]
    obtain ⟨firstKeeps,secondKeeps⟩ := retains
      (names := live ++ ((Cursor.family []).names ++ inferredNames (HESubtypeDemands.depthFailure subject depth))) (by
        intro name member
        simp only [Cursor.names,List.flatMap_nil,List.nil_append,depth_failure_support,List.mem_append] at member
        exact List.mem_append_left _ (member.elim id fun known => covered known))
    exact .item q agrees firstKeeps secondKeeps
  | selected value =>
    have secondStop : second.stop = .selected (renameAtom q value) := by rw [moved,stop]; rfl
    simp only [decode,stop,secondStop,← subjectSame]
    have aligned : Cursor.symbolic (renameAtom q subject) limit second.cursor =
        (Cursor.symbolic subject limit first.cursor).renameAt q second.cursor.supply :=
      congrArg (Cursor.symbolic (renameAtom q subject) limit) shape
    rw [aligned,atom_rename_presentation]
    obtain ⟨firstKeeps,secondKeeps⟩ := retains
      (names := live ++ ((Cursor.symbolic subject limit first.cursor).names ++ inferredNames (.type value))) (by
        intro name member
        simp only [Cursor.names,inferredNames,List.mem_append] at member
        rcases member with old | (subjectName | childName) | chosenName
        · exact List.mem_append_left _ old
        · exact List.mem_append_left _ (covered subjectName)
        · exact List.mem_append_right _ (List.mem_append_left _ childName)
        · exact List.mem_append_right _ (List.mem_append_right _ (by simpa only [stop,ScopedSubtypeSearch.Stop.names] using chosenName)))
    exact .item q agrees firstKeeps secondKeeps

theorem step_indexed_symbolic_related {First Second : Type} (firstSource : TypeSource First)
    (secondSource : TypeSource Second) {firstLookup secondLookup : Lookup}
    (leftLookup : firstSource.lookup = some firstLookup) (rightLookup : secondSource.lookup = some secondLookup)
    (same : firstSource.comparisons = secondSource.comparisons)
    {firstStore secondStore : Key → Value} (ports : SubtypePortsRelated firstStore secondStore firstLookup secondLookup)
    (literal : AlphaEquivariant firstSource.comparisons.literal) (ancestor : AlphaEquivariant firstSource.comparisons.ancestor)
    (p : Equiv.Perm String) (live : List String) (subject : Atom) (limit : Nat) (cursor : ScopedSubtypeSearch.Cursor)
    (first second : Supply) (subjectKnown : atomVariables subject ⊆ live) (known : cursor.names ⊆ live)
    (left : live ⊆ first.used) (right : live.map p ⊆ second.used) :
    GrowingPull p live (run firstStore (step firstSource first (.symbolic subject limit cursor))).answer
      (run secondStore (step secondSource second ((Cursor.symbolic subject limit cursor).renameAt p second))).answer := by
  simp only [step,Cursor.renameAt,leftLookup,rightLookup,← same,run_map]
  let actual := {cursor with supply := first}
  have paired := expanded_pull_related ports firstSource.comparisons literal ancestor p live limit actual second known left right
  change GrowingPull p live
    ((fun result : Option (ScopedSubtypeSearch.Result Atom) × Supply =>
      match result with
      | (none,reached) => (.unavailable,reached)
      | (some result,_) => decode subject limit result)
      (run firstStore (runSubtypeQueries firstLookup (ScopedSubtypeSearch.pull firstSource.comparisons limit actual) first)).answer)
    ((fun result : Option (ScopedSubtypeSearch.Result Atom) × Supply =>
      match result with
      | (none,reached) => (.unavailable,reached)
      | (some result,_) => decode (renameAtom p subject) limit result)
      (run secondStore (runSubtypeQueries secondLookup (ScopedSubtypeSearch.pull firstSource.comparisons limit
        (actual.renamed p second)) second)).answer)
  generalize firstRead : (run firstStore (runSubtypeQueries firstLookup
    (ScopedSubtypeSearch.pull firstSource.comparisons limit actual) first)).answer = a at paired ⊢
  generalize secondRead : (run secondStore (runSubtypeQueries secondLookup
    (ScopedSubtypeSearch.pull firstSource.comparisons limit (actual.renamed p second)) second)).answer = b at paired ⊢
  cases paired with
  | unavailable => exact .unavailable _ _
  | pulled carried => exact decode_related p live subject subjectKnown limit carried

#print axioms begin_indexed_symbol_related
#print axioms decode_related
#print axioms step_indexed_symbolic_related

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedPullApplicability
