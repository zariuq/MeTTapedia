module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.SortWitnesses
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.QuantifiedEvidence

/-!
# Finite domains of definable functions

An abstraction in the free syntax has a body in a context with one
extra variable. In a constructor product that variable is available
independently at every field of its sort. A finite list for a result
sort alone therefore does not enumerate the abstractions.

The enumeration below covers the part of a many-sorted signature
reachable through plain fields. A failed recursive call prevents an
upper bound. An empty successful list really excludes inhabitants.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.ScopedEnumeration

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef.WellSorted

variable {L : LanguageDef.Source} {d s : String} {xs : List Pattern}

def fields (visit : String → Option (List Pattern)) :
    List TermParam → Option (List (List Pattern))
  | [] => some []
  | .simple _ (.base t) :: rest => do
      let first ← visit t
      let others ← fields visit rest
      return first :: others
  | _ => none

def heads (visit : String → Option (List Pattern)) :
    List GrammarRule → Option (List Pattern)
  | [] => some []
  | r :: rs => do
      let args ← fields visit r.params
      let others ← heads visit rs
      return (choices args).map (.apply r.label) ++ others

/-- Only references descending within the allowance are admitted. -/
def bodies (L : LanguageDef.Source) (d : String) : ℕ → String → Option (List Pattern)
  | 0, _ => none
  | n+1, t => do
      let terms ← heads (bodies L d n) (L.terms.filter (·.category == t))
      return if d = t then .bvar 0 :: terms else terms

def arrows (L : LanguageDef.Source) (n : ℕ) (d s : String) : Option (List Pattern) :=
  (bodies L d n s).map (List.map (.lambda none))

def Covers (L : LanguageDef.Source) (d : String) (visit : String → Option (List Pattern)) :=
  ∀ ⦃t terms⦄, visit t = some terms → ∀ p,
    p ∈ terms ↔ OpenPatternWellSorted L .empty [.base d] (.base t) p

def Args (L : LanguageDef.Source) (d : String) (params : List TermParam) (args : List Pattern) :=
  ArgumentsHaveTypes L .empty [.base d] args params ∧
  Pattern.hasCanonicalBinderMetadataList args = true ∧ isObjectPatternList args = true ∧
  Pattern.isWellScopedListAt 1 args = true

private theorem fields_iff {visit} (exactAt : Covers L d visit)
    {ps : List TermParam} {rows : List (List Pattern)} (found : fields visit ps = some rows) :
    ∀ args, args ∈ choices rows ↔ Args L d ps args := by
  induction ps generalizing rows with
  | nil =>
    simp [fields] at found
    subst rows
    intro args
    constructor
    · simp [choices]
      rintro rfl
      exact ⟨.nil, rfl, rfl, rfl⟩
    · rintro ⟨typed, _⟩
      cases typed
      simp [choices]
  | cons p ps ih =>
    cases p with
    | simple name ty =>
      cases ty <;> simp [fields, Option.bind_eq_some_iff] at found
      rename_i t
      obtain ⟨opts, first, rest, more, rfl⟩ := found
      intro args
      constructor
      · simp only [choices, List.mem_flatMap, List.mem_map]
        rintro ⟨p, hp, tail, ht, rfl⟩
        obtain ⟨typed, canon, obj, scope⟩ := (exactAt first p).mp hp
        obtain ⟨ts, ms, os, ss⟩ := (ih more tail).mp ht
        exact ⟨.cons trivial rfl typed ts,
          by simp [Pattern.hasCanonicalBinderMetadataList, canon, ms],
          by simp [isObjectPatternList, obj, os],
          by simp [Pattern.isWellScopedListAt, ss, show p.isWellScopedAt 1 = true from scope]⟩
      · rintro ⟨typed, canon, obj, scope⟩
        cases typed with
        | @cons _ _ x tail _ _ _ expected tx ts =>
          simp [parameterType?] at expected
          subst_vars
          simp only [Pattern.hasCanonicalBinderMetadataList, Bool.and_eq_true] at canon
          simp only [isObjectPatternList, Bool.and_eq_true] at obj
          simp only [Pattern.isWellScopedListAt, Bool.and_eq_true] at scope
          exact List.mem_flatMap.mpr ⟨_, (exactAt first _).mpr ⟨tx, canon.1, obj.1, scope.1⟩,
            List.mem_map.mpr ⟨_, (ih more _).mpr ⟨ts, canon.2, obj.2, scope.2⟩, rfl⟩⟩
    | _ => simp [fields] at found

private theorem heads_iff {visit} (exactAt : Covers L d visit)
    {rs : List GrammarRule} (found : heads visit rs = some xs) :
    (∀ r ∈ rs, ¬UsesBareCollection r) ∧
    ∀ p, p ∈ xs ↔ ∃ r ∈ rs, ∃ args, p = .apply r.label args ∧ Args L d r.params args := by
  induction rs generalizing xs with
  | nil =>
    simp [heads] at found
    subst xs
    simp
  | cons r rs ih =>
    simp [heads, Option.bind_eq_some_iff] at found
    obtain ⟨rows, ff, rest, hs, rfl⟩ := found
    obtain ⟨plain, cover⟩ := ih hs
    constructor
    · intro rule mem
      rcases List.mem_cons.mp mem with rfl | hr
      · rintro ⟨n,k,t,h⟩
        rw [(GrammarRule.bareParams_cons_iff ..).mp h |>.2] at ff
        simp [fields] at ff
      · exact plain rule hr
    · intro p
      simp only [List.mem_append, List.mem_map, fields_iff exactAt ff, cover, List.mem_cons]
      aesop

theorem mem_bodies_iff {n : ℕ} (found : bodies L d n s = some xs) (p : Pattern) :
    p ∈ xs ↔ OpenPatternWellSorted L .empty [.base d] (.base s) p := by
  induction n generalizing s xs p with
  | zero => simp [bodies] at found
  | succ n ih =>
    simp [bodies, Option.bind_eq_some_iff] at found
    obtain ⟨terms, ready, rfl⟩ := found
    have exactAt : Covers L d (bodies L d n) := fun _ _ h t => ih h t
    obtain ⟨plain, cover⟩ := heads_iff exactAt ready
    have mem : p ∈ (if d = s then Pattern.bvar 0 :: terms else terms) ↔
        (d = s ∧ p = .bvar 0) ∨ p ∈ terms := by
      by_cases h : d = s <;> simp [h]
    rw [mem,cover]
    constructor
    · rintro (⟨rfl,rfl⟩ | ⟨r, hr, args, rfl, typed, canon, obj, scope⟩)
      · exact ⟨.bvar rfl, rfl, rfl, rfl⟩
      · obtain ⟨hr',eq⟩ := List.mem_filter.mp hr
        have h := beq_iff_eq.mp eq
        subst s
        exact ⟨.constructor hr' (plain r hr) typed, canon, obj, scope⟩
    · rintro ⟨typed, canon, obj, scope⟩
      cases typed with
      | @bvar _ i _ h =>
        cases i with
        | zero =>
          simp at h
          exact .inl ⟨h, rfl⟩
        | succ i => simp at h
      | fvar h => simp [FreeTypeContext.empty] at h
      | @constructor _ rule args hi _ ts =>
        exact .inr ⟨rule,List.mem_filter.mpr ⟨hi,by simp⟩,args,rfl,ts,canon,obj,scope⟩
      | subst => cases obj
      | @collectionConstructor _ rule _ _ _ _ _ hi he =>
        exact False.elim (plain rule (List.mem_filter.mpr ⟨hi,by simp⟩) ⟨_,_,_,he⟩)

theorem mem_arrows_iff {n : ℕ} (found : arrows L n d s = some xs) (p : Pattern) :
    p ∈ xs ↔ OpenPatternWellSorted L .empty [] (.arrow (.base d) (.base s)) p := by
  obtain ⟨values, ready, rfl⟩ := Option.map_eq_some_iff.mp found
  constructor
  · intro h
    obtain ⟨body, hb, rfl⟩ := List.mem_map.mp h
    obtain ⟨typed, canon, obj, scope⟩ := (mem_bodies_iff ready body).mp hb
    exact ⟨.lambda typed, by simp [Pattern.hasCanonicalBinderMetadata, canon], obj, scope⟩
  · rintro ⟨typed, canon, obj, scope⟩
    cases typed with
    | bvar h => simp at h
    | fvar h => simp [FreeTypeContext.empty] at h
    | subst => cases obj
    | @lambda _ name body _ _ typed =>
      cases name <;> simp [Pattern.hasCanonicalBinderMetadata] at canon
      exact List.mem_map.mpr ⟨body, (mem_bodies_iff ready body).mpr ⟨typed, canon, obj, scope⟩, rfl⟩

/-- Count definable abstractions at an observation. Equal keys can
identify different definitions. Repeated derivations of the same key
do not affect the threshold. -/
theorem count_exact {K : Type*} [DecidableEq K] {n : ℕ}
    (found : arrows L n d s = some xs) (R : Quantified.Reading Pattern)
    (key : Pattern → K) (identifies : ∀ a b, R.same a b ↔ key a = key b)
    (accept : Pattern → Bool) (k : ℕ) :
    R.many k (fun p => OpenPatternWellSorted L .empty [] (.arrow (.base d) (.base s)) p ∧
        accept p = true) ↔
      k ≤ ((xs.filter accept).map key).dedup.length := by
  constructor
  · exact Quantified.Reading.le_of_keys identifies fun p hp =>
      List.mem_dedup.mpr (List.mem_map.mpr ⟨p,
        List.mem_filter.mpr ⟨(mem_arrows_iff found _).mpr hp.1, hp.2⟩, rfl⟩)
  · intro hk
    apply Quantified.Reading.many_le hk
    apply Quantified.Reading.many_of_keys identifies (List.nodup_dedup _)
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp ha)
    obtain ⟨mem, yes⟩ := List.mem_filter.mp hp
    exact ⟨p, ⟨(mem_arrows_iff found _).mp mem, yes⟩, rfl⟩

namespace Examples

private def gate : LanguageDef.Source := {
  name := "Gate"
  types := ["Gate", "Pair", "Empty"]
  terms := [
    { label := "Shut", category := "Gate", params := [], syntaxPattern := [] },
    { label := "Open", category := "Gate", params := [], syntaxPattern := [] },
    { label := "Together", category := "Pair",
      params := [.simple "left" (.base "Gate"), .simple "right" (.base "Gate")], syntaxPattern := [] }]
  equations := [], rewrites := []
}

example : (arrows gate 1 "Gate" "Gate").map List.length = some 3 := by decide
example : (arrows gate 2 "Gate" "Pair").map List.length = some 9 := by decide
example : (arrows gate 1 "Gate" "Pair").isNone = true := by decide
example : (arrows gate 1 "Gate" "Empty").map List.length = some 0 := by decide
example : (arrows gate 1 "Empty" "Empty").map List.length = some 1 := by decide
private def recursiveGate : LanguageDef.Source :=
  { gate with terms :=
    { label := "Flip", category := "Gate", params := [.simple "value" (.base "Gate")],
      syntaxPattern := [] } :: gate.terms }

example : (arrows recursiveGate 3 "Gate" "Gate").isNone = true := by decide

end Examples

#print axioms mem_arrows_iff
#print axioms count_exact

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.ScopedEnumeration
