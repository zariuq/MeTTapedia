module

public import Mettapedia.GSLT.Compilation.AnswerSearch.Scoped

/-!
# An exact guard decision under binders

An abstract binding tree with unknowns is compared with one fixed
target at a given binder depth. The ordinary moded matcher proposes
values from rigid occurrences and checks the entire instance. Under
its mode check, failure establishes apartness for *all* refinements
of the current knowledge. Success is unconditional only if every
mentioned unknown was already known. Otherwise there are two actual
extensions of the caller with opposite decisions.

This is a test of scoped syntactic equality. The target is fixed.
There is no claim of general higher-order unification or of inequality
modulo an additional equational theory. Necessity of coverage uses the
space of all valuations of the moded scheme language. Further typing
restrictions can shrink that space.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.ScopedGuard

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Term)
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme (fill)
open Hosting.Premises.ModedInferences

variable {K N : Type} [DecidableEq K] [DecidableEq N]
    {known : Found K N} {depth : Nat} {pattern : Term (K ⊕ N)} {target : Term K}

/-- A needed name is already supplied by the caller or can be read
from a rigid occurrence under distinct bound variables. -/
def Ready (known : Found K N) (depth : Nat) (pattern : Term (K ⊕ N)) :=
  ∀ n ∈ mentioned pattern, (∃ t, known.lookup n = some t) ∨ n ∈ determined depth pattern

omit [DecidableEq K] in
theorem current (known : Found K N) : known.Agrees known.value :=
  fun _ _ e => Found.value_eq e

theorem instance_match (valid : Ready known depth pattern) {v : N → Term K}
    (prior : known.Agrees v) :
    ∃ more, known.matched depth pattern (fill id v depth pattern) = some more ∧
      more.Agrees v := by
  let ns := (mentioned pattern).filter fun n => (known.lookup n).isSome
  have covers : known.Covers ns :=
    fun n h => Option.isSome_iff_exists.mp (List.mem_filter.mp h).2
  apply Found.matched_instance prior covers
  intro n mem
  rcases valid n mem with ⟨t,found⟩|rigid
  · exact List.mem_append_left _ (List.mem_filter.mpr ⟨mem, by simp [found]⟩)
  · exact List.mem_append_right _ rigid

theorem solutions (valid : Ready known depth pattern)
    {more : Found K N} (hit : known.matched depth pattern target = some more)
    (v : N → Term K) :
    more.Agrees v ↔ known.Agrees v ∧ fill id v depth pattern = target := by
  constructor
  · have row := Found.matched_eq_some.mp hit
    have old : known.Covers ((mentioned pattern).filter fun n => (known.lookup n).isSome) :=
      fun n h => Option.isSome_iff_exists.mp (List.mem_filter.mp h).2
    have now : more.Covers (mentioned pattern) := by
      intro n mem
      apply Found.covers_matched old hit
      rcases valid n mem with ⟨t,found⟩|rigid
      · exact List.mem_append_left _ (List.mem_filter.mpr ⟨mem, by simp [found]⟩)
      · exact List.mem_append_right _ rigid
    intro agrees
    refine ⟨?_,(fill_same (agrees.same now)).symm.trans row.2⟩
    rw [row.1] at agrees
    exact agrees.first
  · rintro ⟨prior,rfl⟩
    obtain ⟨_,eq,agrees⟩ := instance_match valid prior
    rw [hit] at eq
    exact Option.some.inj eq.symm ▸ agrees

theorem apart_iff (valid : Ready known depth pattern) :
    known.matched depth pattern target = none ↔
      ∀ v, known.Agrees v → fill id v depth pattern ≠ target := by
  constructor
  · rintro miss v prior rfl
    obtain ⟨_,hit,_⟩ := instance_match valid prior
    rw [miss] at hit
    cases hit
  · intro no
    cases h : known.matched depth pattern target with
    | none => rfl
    | some more =>
      obtain ⟨prior,eq⟩ := (solutions valid h _).mp (current more)
      exact (no _ prior eq).elim

private theorem covers_of_all (valid : Ready known depth pattern)
    (all : ∀ v, known.Agrees v → fill id v depth pattern = target) :
    known.Covers (mentioned pattern) := by
  obtain ⟨more,hit,_⟩ := instance_match valid (current known)
  rw [all _ (current known)] at hit
  intro n mem
  rcases valid n mem with prior|rigid
  · exact prior
  · cases e : known.lookup n with
    | some t => exact ⟨t,rfl⟩
    | none =>
      have empty : known.Covers [] := by simp [Found.Covers]
      obtain ⟨a,bound⟩ := Found.covers_matched empty hit n (List.mem_append_right _ rigid)
      have force (term : Term K) : term = a := by
        let changed := Function.update known.value n term
        have prior : known.Agrees changed := by
          intro k t old
          have ne : k ≠ n := by rintro rfl; rw [e] at old; cases old
          rw [show changed k = known.value k from Function.update_of_ne ne ..]
          exact Found.value_eq old
        have out := ((solutions valid hit changed).mpr ⟨prior,all _ prior⟩) n _ bound
        simpa [changed] using out
      have impossible := (force (.idx 0)).trans (force (.idx 1)).symm
      cases impossible

theorem forced_iff (valid : Ready known depth pattern) :
    (∀ v, known.Agrees v → fill id v depth pattern = target) ↔
      known.Covers (mentioned pattern) ∧ fill id known.value depth pattern = target := by
  constructor
  · intro h
    exact ⟨covers_of_all valid h,h _ (current known)⟩
  · rintro ⟨covered,e⟩ v prior
    exact (fill_same (prior.same covered)).symm.trans e

/-- A decision may be hoisted out of all future refinements of the
caller exactly in the two statically recognizable cases. -/
theorem uniform_iff (valid : Ready known depth pattern) :
    (∀ v w, known.Agrees v → known.Agrees w →
      (fill id v depth pattern = target ↔ fill id w depth pattern = target)) ↔
      known.matched depth pattern target = none ∨ known.Covers (mentioned pattern) := by
  constructor
  · intro constant
    cases h : known.matched depth pattern target with
    | none => exact .inl rfl
    | some more =>
      obtain ⟨prior,eq⟩ := (solutions valid h _).mp (current more)
      exact .inr (covers_of_all valid (target := target)
        fun v ok => (constant _ v prior ok).mp eq)
  · rintro (miss|all) v w hv hw
    · have no := (apart_iff valid).mp miss
      exact iff_of_false (no v hv) (no w hw)
    · rw [← fill_same (hv.same all),← fill_same (hw.same all)]

theorem opposite (valid : Ready known depth pattern)
    {more : Found K N} (hit : known.matched depth pattern target = some more)
    (openSlot : ¬known.Covers (mentioned pattern)) :
    ∃ v w, known.Agrees v ∧ known.Agrees w ∧ fill id v depth pattern = target ∧
      fill id w depth pattern ≠ target := by
  obtain ⟨prior,yes⟩ := (solutions valid hit _).mp (current more)
  have no : ¬∀ w, known.Agrees w → fill id w depth pattern = target :=
    fun all => openSlot (covers_of_all valid all)
  push Not at no
  obtain ⟨w,ok,miss⟩ := no
  exact ⟨_,w,prior,ok,yes,miss⟩

/-- Internal comparison after checking the matching mode.
Use `check` when the caller can supply arbitrary schemes. -/
def test (known : Found K N) (depth : Nat) (pattern : Term (K ⊕ N))
    (target : Term K) : Option Bool :=
  if (known.matched depth pattern target).isNone then some false
  else if (mentioned pattern).all (fun n => (known.lookup n).isSome) then some true
  else none

omit [DecidableEq K] in
private theorem covers (known : Found K N) (pattern : Term (K ⊕ N)) :
    (mentioned pattern).all (fun n => (known.lookup n).isSome) = true ↔
      known.Covers (mentioned pattern) := by
  simp only [List.all_eq_true,Option.isSome_iff_exists,Found.Covers]

theorem no (valid : Ready known depth pattern) :
    test known depth pattern target = some false ↔
      ∀ v, known.Agrees v → fill id v depth pattern ≠ target := by
  rw [← apart_iff valid,test]
  split
  · rename_i h
    exact iff_of_true rfl (Option.isNone_iff_eq_none.mp h)
  · rename_i h
    split <;> simp [mt Option.isNone_iff_eq_none.mpr h]

theorem yes (valid : Ready known depth pattern) :
    test known depth pattern target = some true ↔
      ∀ v, known.Agrees v → fill id v depth pattern = target := by
  rw [test]
  cases e : known.matched depth pattern target with
  | none =>
    have wrong := (apart_iff valid).mp e _ (current known)
    exact iff_of_false (by simp) (fun h => wrong (h _ (current known)))
  | some more =>
    have hit := (solutions valid e _).mp (current more)
    simp only [Option.isNone_some,Bool.false_eq_true,↓reduceIte]
    constructor
    · intro ok
      have all : known.Covers (mentioned pattern) := (covers _ _).mp (by
        split at ok
        · assumption
        · cases ok)
      exact fun _ prior => (fill_same (prior.same all)).symm.trans
        ((fill_same (hit.1.same all)).trans hit.2)
    · intro all
      rw [ite_eq_left ((covers _ _).mpr (((forced_iff valid).mp all).1))]

theorem wait_iff (valid : Ready known depth pattern) :
    test known depth pattern target = none ↔
      ∃ v w, known.Agrees v ∧ known.Agrees w ∧ fill id v depth pattern = target ∧
        fill id w depth pattern ≠ target := by
  constructor
  · unfold test
    cases e : known.matched depth pattern target with
    | none => simp
    | some more =>
      intro waiting
      refine opposite valid e ?_
      intro all
      simp [(covers _ _).mpr all] at waiting
  · rintro ⟨v,w,first,other,eq,ne⟩
    cases h : test known depth pattern target with
    | none => rfl
    | some decision =>
      cases decision with
      | true => exact (ne ((yes valid).mp h _ other)).elim
      | false => exact ((no valid).mp h _ first eq).elim

/-- The operational entry checks the mode. Failure outside the
matching fragment remains undecided. -/
def mode (known : Found K N) (depth : Nat) (pattern : Term (K ⊕ N)) : Bool :=
  let fixed := determined depth pattern
  (mentioned pattern).all fun n => (known.lookup n).isSome || fixed.contains n

omit [DecidableEq K] in
theorem mode_iff : mode known depth pattern = true ↔ Ready known depth pattern := by
  simp only [mode,List.all_eq_true,Bool.or_eq_true,Option.isSome_iff_exists,List.contains_iff_mem,Ready]

def check (known : Found K N) (depth : Nat) (pattern : Term (K ⊕ N))
    (target : Term K) : Option Bool :=
  if mode known depth pattern then test known depth pattern target else none

theorem decide_iff (answer : Bool) :
    check known depth pattern target = some answer ↔ Ready known depth pattern ∧
      ∀ v, known.Agrees v → (fill id v depth pattern = target ↔ answer = true) := by
  rw [check]
  split
  · rename_i h
    have ready := mode_iff.mp h
    cases answer with
    | true => simp only [yes ready,ready,true_and,iff_true]
    | false => simp only [no ready,ready,true_and,Bool.false_eq_true,iff_false]
  · rename_i h
    simp [mt mode_iff.mpr h]

theorem stable {decision : Bool} (picked : check known depth pattern target = some decision)
    (extra : Found K N) : check (known ++ extra) depth pattern target = some decision := by
  obtain ⟨prior,holds⟩ := (decide_iff _).mp picked
  refine (decide_iff _).mpr ⟨?_,fun v agrees => holds v agrees.first⟩
  intro n h
  rcases prior n h with ⟨v,hv⟩|rigid
  · exact .inl ⟨v,by rw [List.lookup_append,hv,Option.some_or]⟩
  · exact .inr rigid

end Mettapedia.GSLT.Compilation.BottomUp.ScopedGuard
