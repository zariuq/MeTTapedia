module

public import Mettapedia.GSLT.Compilation.Correctness.ResolvedEquationConversion
public import Mettapedia.GSLT.Compilation.Correctness.FamilyVisits

/-!
# Checked readings of every declaration

A declaration can have more than one formation. Keep its ordinal and group
its uses there, even when two declarations have identical names and bodies.
Checking nonemptiness at a fixed depth is a positive test. Every finite
collection of applications can appear together with a reading of every
declaration as soon as the declarations each have some reading.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness

open Mettapedia.OSLF.MeTTaIL Syntax CoreReduction
open Mettapedia.GSLT.LanguageDef.ModuleSource

namespace ResolvedCollections

variable (base : LanguageDef.Source) {l : LanguageDef.Source} (R : TypedOccurrenceReader.Reading l)

theorem at_origin {i n} {v : Visit base R} (listed : v ∈ atLevel base R i n) :
    v.offer.position = i := by
  unfold atLevel at listed
  obtain ⟨_,_,found⟩ := List.mem_flatMap.mp listed
  split at found
  · contradiction
  · obtain ⟨_,_,contexts⟩ := List.mem_flatMap.mp found
    obtain ⟨_,_,bodies⟩ := List.mem_flatMap.mp contexts
    split at bodies
    · contradiction
    · split at bodies
      · contradiction
      · obtain ⟨_,_,seen⟩ := List.mem_filterMap.mp bodies
        exact congrArg Offer.position ((accept_iff ..).mp seen)

theorem Visit.name {base : LanguageDef.Source} {R : TypedOccurrenceReader.Reading l} (v : Visit base R) :
    v.result.source.name = (l.rewrites.get v.offer.position).name := by
  obtain ⟨_,_,_,src,_,bound,_⟩ := v.reading.origin
  exact bound.shape.1.trans src.placed.name

end ResolvedCollections

namespace DeclarationFamilies

variable {α : Type} {size : Nat}

/-- The outer list has one entry for each declared occurrence. -/
def groups (f : Fin size → List α) := (List.finRange size).map fun i => (i,f i)

def covered (rows : List (Fin size × List α)) := rows.all fun row => !row.2.isEmpty

theorem covered_iff {f : Fin size → List α} :
    covered (groups f) = true ↔ ∀ i, ∃ v, v ∈ f i := by
  simp [covered,groups,List.all_eq_true]
  exact ⟨fun h i => List.exists_mem_of_ne_nil _ (h i),
    fun h i => let ⟨_,hin⟩ := h i; List.ne_nil_of_mem hin⟩

theorem ordinals (f : Fin size → List α) :
    (groups f).map Prod.fst = List.finRange size := by simp [groups,Function.comp_def]

theorem exact_at (position : α → Fin size) (f : Fin size → List α)
    (origin : ∀ i, ∀ v ∈ f i, position v = i) :
    ((groups f).flatMap Prod.snd).map position =
      (List.finRange size).flatMap (fun i => List.replicate (f i).length i) := by
  simp only [groups,List.flatMap_map,List.map_flatMap]
  apply List.flatMap_congr
  intro i _
  rw [← List.map_const']
  exact List.map_congr_left (origin i)

section

variable (origin : α → Fin size) (enum : Fin size → Nat → List α)

private theorem common (recurs : ∀ v, ∃ k, ∀ n ≥ k, v ∈ enum (origin v) n)
    (all : ∀ i, ∃ v, origin v = i) :
    ∃ k, ∀ n ≥ k, covered (groups (fun i => enum i n)) = true := by
  have every (i : Fin size) : ∃ k, ∀ n ≥ k, ∃ v, v ∈ enum i n := by
    obtain ⟨v,rfl⟩ := all i
    obtain ⟨k,h⟩ := recurs v
    exact ⟨k,fun n le => ⟨v,h n le⟩⟩
  obtain ⟨k,h⟩ := SortEnumeration.together (xs := List.finRange size)
    (P := fun i n => ∃ v, v ∈ enum i n) (fun i _ => every i)
  exact ⟨k,fun n le => covered_iff.mpr (fun i => h n le i (List.mem_finRange i))⟩

end

variable (base : LanguageDef.Source) {l : LanguageDef.Source} (R : TypedOccurrenceReader.Reading l)

def rewrites (n : Nat) := groups fun i => ResolvedCollections.atLevel base R i n
def equations (n : Nat) := groups fun i => ResolvedEquations.atLevel base R i n

theorem tables (n : Nat) :
    ResolvedEquations.level base R n =
      ⟨(equations base R n).flatMap Prod.snd,(rewrites base R n).flatMap Prod.snd⟩ := by
  simp [ResolvedEquations.level,ResolvedEquations.table,ResolvedCollections.table,
    equations,rewrites,groups,List.flatMap_map]

def ready (n : Nat) : Bool := covered (rewrites base R n) && covered (equations base R n)

def Formed : Prop :=
  (∀ i, ∃ v : ResolvedCollections.Visit base R, v.offer.position = i) ∧
  (∀ i, ∃ v : ResolvedEquations.Visit base R, v.offer.position = i)

theorem formed {n} (ok : ready base R n = true) : Formed base R := by
  obtain ⟨rs,qs⟩ := Bool.and_eq_true_iff.mp ok
  constructor
  · intro i
    obtain ⟨v,h⟩ := covered_iff.mp rs i
    exact ⟨v,ResolvedCollections.at_origin base R h⟩
  · intro i
    obtain ⟨v,h⟩ := covered_iff.mp qs i
    exact ⟨v,ResolvedEquations.at_origin base R h⟩

theorem cofinal (B : ResolvedEquations.Tables base R) :
    Formed base R ↔ ∃ k, ∀ n ≥ k, ready base R n = true ∧
      B.Included (ResolvedEquations.level base R n) := by
  constructor
  · rintro ⟨rules,laws⟩
    obtain ⟨i,u⟩ := common (fun (v : ResolvedCollections.Visit base R) => v.offer.position) (ResolvedCollections.atLevel base R)
      (ResolvedCollections.eventually base R) rules
    obtain ⟨j,v⟩ := common (fun (v : ResolvedEquations.Visit base R) => v.offer.position) (ResolvedEquations.atLevel base R)
      (ResolvedEquations.eventually base R) laws
    obtain ⟨k,w⟩ := ResolvedEquations.sufficient base R B
    refine ⟨max (max i j) k,fun n le => ?_⟩
    have m := (Nat.le_max_left ..).trans le
    exact ⟨Bool.and_eq_true_iff.mpr ⟨u n ((Nat.le_max_left ..).trans m),
      v n ((Nat.le_max_right ..).trans m)⟩,w n ((Nat.le_max_right ..).trans le)⟩
  · rintro ⟨k,h⟩
    exact formed base R (h k le_rfl).1

open TypedFirings (compile Fires origin)
open ReferenceStep (checkStep)
open AuthoredStages.RuleObservations (positions)
open Engine (RelationEnv)
open ResolvedEquations (Tables)

/-- The schematic checker can replay a typed visit in the very table
used to derive the conversions. A fresh copy of the input signature
with its original, unresolved equations would give a weaker conclusion. -/
theorem replay {env : RelationEnv} {T : TypedFirings.Typing} {Γ a b s w t xs}
    (fired : Fires (compile env (ResolvedCollections.sites base R)) T Γ a b s w t xs)
    (B : Tables base R) (covers : ∀ i ∈ xs, i ∈ B.rewrites) :
    ∃ v, checkStep env B.language s v = some t ∧
      v.mapRules (origin (ResolvedCollections.sites base R) B.rewrites) = w ∧
      (positions v).mapM (fun i => B.rewrites[i]?) = some xs := by
  let S := ResolvedCollections.sites base R
  let issued : TypedOccurrences.Sites {l with equations := B.language.equations} :=
    ⟨S.Site,S.index,S.formation,S.rule⟩
  obtain ⟨v,read,numbered,used⟩ :=
    TypedFirings.Fires.in_table (S := issued) fired B.rewrites covers
  refine ⟨v,read,?_,used⟩
  have same : origin issued B.rewrites = origin S B.rewrites := by
    funext i
    simp only [origin,issued]
    split <;> rename_i h <;> erw [h]
  rw [same] at numbered
  exact numbered

end DeclarationFamilies

namespace AuthoredCompilation.Family

theorem rule_name (a : Family) (v : a.Use) :
    a.source.spelling.rewrites[v.offer.position.val]?.map RewriteRule.name =
      some v.result.source.name := by
  obtain ⟨len,each⟩ := List.forall₂_iff_get.mp (a.source.readback a.checked).1
  have inside := v.offer.position.isLt.trans_eq len.symm
  rw [List.getElem?_eq_getElem inside,Option.map_some,v.name]
  exact congrArg some (ContextualApplications.names (each _ inside v.offer.position.isLt))

end AuthoredCompilation.Family

#print axioms DeclarationFamilies.cofinal
#print axioms DeclarationFamilies.tables
#print axioms DeclarationFamilies.replay
#print axioms AuthoredCompilation.Family.rule_name

end Mettapedia.GSLT.Compilation.Correctness
