module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualActiveReindex
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualAnswerRefinement

/-!
# When the residual equations can sleep

A watch is for the equations, not the output template. We observe both
sides of each equation in order, even under object binders. A client
observing only satisfiability may require fewer names.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualWake

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open ContextualResidual ContextualActiveSupport ContextualActiveReindex

variable {S : Signature} {V W X : Type}
  {source : V → MetaArity S} {target : W → MetaArity S} {next : X → MetaArity S}

def Watches (p : Problem source) (keep : V → Prop) : Prop :=
  ∀ {U : Type} {decl : U → MetaArity S} (a b : Assignment source decl),
    (∀ i, keep i → a i = b i) → mapProblem a p = mapProblem b p

variable [DecidableEq V]

theorem active_watches (p : Problem source) : Watches p (fun i => i ∈ active p) := by
  intro U decl a b same
  apply List.map_congr_left
  rintro ⟨⟨Γ,s,x⟩,⟨Δ,t,y⟩⟩ present
  refine congrArg₂ Prod.mk (congrArg observe (instantiate_congr a b x ?_))
    (congrArg observe (instantiate_congr a b y ?_))
  · exact fun i hi => same i ((mem_active i p).mpr ⟨_,present,.inl hi⟩)
  · exact fun i hi => same i ((mem_active i p).mpr ⟨_,present,.inr hi⟩)

/-- Distinguish an unwatched name by giving just that name a second
copy of its context and sort. Forgetting the colour recovers the
original equations, so the changed name cannot disappear in the copy. -/
theorem watches_iff (p : Problem source) (keep : V → Prop) :
    Watches p keep ↔ ∀ i ∈ active p, keep i := by
  refine ⟨?_,fun all _ _ a b same => active_watches p a b fun i hi => same i (all i hi)⟩
  intro enough i hi
  by_contra miss
  let copied : V × Bool → MetaArity S := fun k => source k.1
  let original (j : V) := (j,false)
  let marked (j : V) := (j,decide (j = i))
  have o : ∀ j, copied (original j) = source j := fun _ => rfl
  have m : ∀ j, copied (marked j) = source j := fun _ => rfl
  have erase : ∀ j, source (Prod.fst j) = copied j := fun _ => rfl
  have same := enough (reindex original o) (reindex marked m) (by
    intro j hj
    have ne : j ≠ i := fun e => miss (e ▸ hj)
    have equal : original j = marked j := by simp [original,marked,ne]
    exact cast_generator_of_identity (source := copied) equal (o j))
  have back := active_reindex_subset Prod.fst erase (mapProblem (reindex original o) p)
  rw [mapProblem_reindex_inverse original Prod.fst o erase (fun _ => rfl)] at back
  obtain ⟨⟨j,b⟩,mem,eq⟩ := Finset.mem_image.mp (back hi)
  change j = i at eq
  subst j
  have one := active_reindex_subset original o p mem
  rw [same] at mem
  have two := active_reindex_subset marked m p mem
  simp [original,marked] at one two
  simp_all

theorem unaltered (p : Problem source) (packet : Assignment source source)
    (fresh : ∀ i ∈ active p, packet i = generator source i) :
    mapProblem packet p = p := by
  rw [active_watches p packet (generator source) fresh]
  simp only [mapProblem, instantiateObservation_identity, List.map_id']

theorem later (p : Problem source) (packet : Assignment source source)
    (fresh : ∀ i ∈ active p, packet i = generator source i)
    (continuation : Assignment source next) :
    Models (Assignment.compose continuation packet) p ↔ Models continuation p := by
  rw [← models_mapProblem, unaltered p packet fresh]

open ContextualFrameUpdate ContextualFrameWorklist ContextualAnswerRefinement

variable {past : Problem source} (saved : Update past) (extra : Problem source)
    (packet : Assignment saved.declaration saved.declaration)

/-- Check the new equations at the saved frame, leaving the old ones
literally untouched. Completeness includes solutions whose continuation
uses private helpers introduced by the earlier solver. -/
def extend (solved : Reduction (mapProblem saved.answer extra) packet [])
    (quiet : ∀ i ∈ @active _ _ saved.equality saved.declaration saved.remaining,
      packet i = generator saved.declaration i) : Update (past ++ extra) where
  Variables := saved.Variables
  equality := saved.equality
  declaration := saved.declaration
  answer := Assignment.compose packet saved.answer
  remaining := saved.remaining
  valid := by
    let _ := saved.equality
    have unchanged := solved.keep_left saved.remaining
    rw [unaltered saved.remaining packet quiet, List.append_nil] at unchanged
    exact (saved.valid.keep_right extra).compose unchanged

/-- Reuse is as observable as ordinary resumption, even after a later
packet. The output columns themselves need not avoid the earlier keys. -/
theorem later_columns [DecidableEq S.Srt] [∀ sort, DecidableEq (S.Op sort)]
    (solved : Reduction (mapProblem saved.answer extra) packet [])
    (quiet : ∀ i ∈ @active _ _ saved.equality saved.declaration saved.remaining,
      packet i = generator saved.declaration i) (n k : Nat) (laterFacts : Problem source)
    (columns : List (Observation S source)) (values : List (Observation S next)) :
    Displays ((Result.residual (extend saved extra packet solved quiet)).resume n laterFacts)
      columns values ↔
      Displays (run k source (past ++ (extra ++ laterFacts))) columns values := by
  rw [displays_iff, displays_iff, List.append_assoc]

section Packet

variable (keys : List V) (bodies : Assignment source source)

def equations : Problem source :=
  keys.map fun i => (observe (generator source i), observe (bodies i))

def patch : Assignment source source :=
  fun i => if i ∈ keys then bodies i else generator source i

omit [DecidableEq V] in
theorem solves (a : Assignment source next) :
    Models a (equations keys bodies) ↔ ∀ i ∈ keys, a i = instantiate a (bodies i) := by
  constructor
  · intro ok i hi
    have same := ok _ (List.mem_map.mpr ⟨i,hi,rfl⟩)
    simpa only [instantiate_generator] using observe_injective same
  · intro ok e he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    exact congrArg observe ((instantiate_generator a i).trans (ok i hi))

/-- The packet need not be ground. Right sides may contain unknowns
other than the written keys, in any object context. -/
theorem patch_principal
    (fresh : ∀ i ∈ keys, ∀ j ∈ support (bodies i), j ∉ keys) :
    Reduction (equations keys bodies) (patch keys bodies) [] := by
  constructor
  · intro U decl a _
    apply models_compose
    apply (solves _ _ _).mpr
    intro i hi
    have fixed := instantiate_congr (patch keys bodies) (generator source) (bodies i)
      (fun j hj => ite_eq_right (fresh i hi j hj))
    rw [fixed, instantiate_identity]
    exact ite_eq_left hi
  · intro U decl a ok
    refine ⟨a,by simp [Models],?_⟩
    intro i
    by_cases h : i ∈ keys
    · simpa only [patch,ite_eq_left h] using (solves keys bodies a).mp ok i h
    · simp [patch,h,instantiate_generator]

theorem patch_sleeps (p : Problem source) (apart : ∀ i ∈ active p, i ∉ keys) :
    mapProblem (patch keys bodies) p = p :=
  unaltered _ _ (fun i hi => ite_eq_right (apart i hi))

end Packet

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualWake
