module

public import Mettapedia.GSLT.Compilation.Correctness.FormationActionSearch
public import Mettapedia.GSLT.Compilation.Correctness.FormationActionDiagonals

/-!
# Images of individual typed formation sites

A global map must supply an image for every source position. Check
that condition once without constructing the product of all choices.
Then every candidate for any one site extends to a map. No choice
made at a different source site can exclude it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FormationLaws.Transport.Plan

open Mettapedia.GSLT.LanguageDef (mapEquation)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open AuthoredStages.Structural (Table)

variable (P Q : Stage) (symbols : Table) (laws : List Nat)

def possible (P Q : Stage) (symbols : Table := {}) (laws : List Nat := []) : Bool :=
  decide ((∀ h ∈ (language P.program.rows).equations,
      mapEquation symbols.symbols h ∈ (language Q.program.rows).equations) ∧
    (∀ i, headTargets P Q symbols i ≠ []) ∧ (∀ i, ruleTargets P Q symbols laws i ≠ []))

theorem possible_iff : possible P Q symbols laws ↔ search P Q symbols laws ≠ [] := by
  rw [possible,decide_eq_true_eq]
  constructor
  · rintro ⟨eqs,heads,rules⟩
    choose j hj using fun i => List.exists_mem_of_ne_nil _ (heads i)
    choose k hk using fun i => List.exists_mem_of_ne_nil _ (rules i)
    let e : Plan := ⟨symbols,List.ofFn j,List.ofFn k,laws⟩
    have ok : e.Legal P Q := by
      rw [local_iff]
      exact ⟨eqs,fun i => by simpa [e,atIndex] using hj i,
        fun i => by simpa [e,atIndex] using hk i⟩
    exact List.ne_nil_of_mem ((normalize_mem P Q e).mpr ok)
  · intro nonempty
    obtain ⟨d,mem⟩ := List.exists_mem_of_ne_nil _ nonempty
    obtain ⟨rfl,rfl,_,_,ok⟩ := (mem_search ..).mp mem
    obtain ⟨eqs,heads,rules⟩ := (local_iff ..).mp ok
    exact ⟨eqs,fun i => List.ne_nil_of_mem (heads i),fun i => List.ne_nil_of_mem (rules i)⟩

/-- The receiving declaration must be the one selected by judgment
lookup. This uniqueness is specific to declarations. -/
theorem head_unique {i : Fin P.heads.length} {j k : Nat}
    (a : j ∈ headTargets P Q symbols i) (b : k ∈ headTargets P Q symbols i) : j = k :=
  Option.some.inj (((head_iff ..).mp a).2.symm.trans ((head_iff ..).mp b).2)

theorem head_image_iff (n : Nat) (i : Fin P.heads.length) (j : Nat) :
    (∃ f ∈ arrows P Q symbols laws n, (f.head i).val = j) ↔
      Ready P Q symbols n ∧ possible P Q symbols laws ∧ j ∈ headTargets P Q symbols i := by
  constructor
  · rintro ⟨f,member,rfl⟩
    obtain ⟨d,seen,read⟩ := List.mem_filterMap.mp member
    obtain ⟨rfl,rfl,_,_,ok⟩ := (mem_search ..).mp seen
    have base := ((read_iff ..).mp (Option.isSome_iff_exists.mpr ⟨f,read⟩)).2
    rw [read_head _ _ _ read]
    exact ⟨base,(possible_iff ..).mpr (List.ne_nil_of_mem seen),((local_iff ..).mp ok).2.1 i⟩
  · rintro ⟨base,available,hit⟩
    obtain ⟨d,seen⟩ := List.exists_mem_of_ne_nil _ ((possible_iff ..).mp available)
    obtain ⟨rfl,_,_,_,ok⟩ := (mem_search ..).mp seen
    obtain ⟨f,read⟩ := Option.isSome_iff_exists.mp ((read_iff P Q d n).mpr ⟨ok,base⟩)
    exact ⟨f,List.mem_filterMap.mpr ⟨d,seen,read⟩,
      (read_head _ _ _ read i).trans (head_unique P Q _ (((local_iff ..).mp ok).2.1 i) hit)⟩

/-- Only the addressed position changes. Other sites are free to
retain their previous choices, including the same target ordinal. -/
def redirect (d : Plan) (P : Stage) (i : Fin (count P)) (j : Nat) : Plan :=
  {d.normalize P with
    rules := List.ofFn fun k : Fin (count P) => if k = i then j else atIndex d.rules k.val}

theorem redirected (d : Plan) (i : Fin (count P)) (j : Nat) (k : Fin (count P)) :
    atIndex (d.redirect P i j).rules k.val = if k = i then j else atIndex d.rules k.val := by
  simp [redirect,atIndex]

theorem redirect_iff {d : Plan} (ok : d.Legal P Q) (i : Fin (count P)) (j : Nat) :
    d.redirect P i j ∈ search P Q d.symbols d.laws ↔
      j ∈ ruleTargets P Q d.symbols d.laws i := by
  obtain ⟨eqs,heads,rules⟩ := (local_iff ..).mp ok
  rw [mem_search,local_iff]
  constructor
  · intro seen
    have atI := seen.2.2.2.2.2.2 i
    rw [redirected,ite_eq_left rfl] at atI
    exact atI
  · intro hit
    refine ⟨rfl,rfl,by simp [redirect,normalize],by simp [redirect,count_eq],eqs,?_,?_⟩
    · intro k
      exact (normalized_head P d k).symm ▸ heads k
    · intro k
      rw [redirected]
      split
      · subst k; exact hit
      · exact rules k

theorem rule_available (i : Fin (count P)) (j : Nat) :
    (∃ d ∈ search P Q symbols laws, atIndex d.rules i.val = j) ↔
      possible P Q symbols laws ∧ j ∈ ruleTargets P Q symbols laws i := by
  constructor
  · rintro ⟨d,included,rfl⟩
    refine ⟨(possible_iff ..).mpr (List.ne_nil_of_mem included),?_⟩
    obtain ⟨rfl,rfl,_,_,ok⟩ := (mem_search ..).mp included
    exact ((local_iff ..).mp ok).2.2 i
  · rintro ⟨available,hit⟩
    obtain ⟨d,seen⟩ := List.exists_mem_of_ne_nil _ ((possible_iff ..).mp available)
    obtain ⟨rfl,rfl,_,_,ok⟩ := (mem_search ..).mp seen
    exact ⟨_,(redirect_iff P Q ok i j).mpr hit,by rw [redirected,ite_eq_left rfl]⟩

theorem image_iff (n : Nat) (i : Fin (count P)) (j : Nat) :
    (∃ f ∈ arrows P Q symbols laws n, f.index i.val = j) ↔
      Ready P Q symbols n ∧ possible P Q symbols laws ∧ j ∈ ruleTargets P Q symbols laws i := by
  rw [← rule_available]
  constructor
  · rintro ⟨f,member,rfl⟩
    obtain ⟨d,seen,read⟩ := List.mem_filterMap.mp member
    have base := ((read_iff ..).mp (Option.isSome_iff_exists.mpr ⟨f,read⟩)).2
    rw [(mem_search ..).mp seen |>.1] at base
    exact ⟨base,d,seen,by rw [(d.legal P Q read).2.2.1]⟩
  · rintro ⟨base,d,seen,rfl⟩
    obtain ⟨rfl,_,_,_,ok⟩ := (mem_search ..).mp seen
    obtain ⟨f,read⟩ := Option.isSome_iff_exists.mp ((read_iff P Q d n).mpr ⟨ok,base⟩)
    exact ⟨f,List.mem_filterMap.mpr ⟨d,seen,read⟩,by rw [(d.legal P Q read).2.2.1]⟩

/-- The selected ordinary clause has a specific source occurrence and a
checked scheme at this physical position of the joint program. -/
def OrdinaryAt (P : Stage) (i : Nat) (r : Judgments.Inference) :=
  (∃ e, P.program.input.ordinary[i]? = some e ∧ e.2.candidate = r) ∧
  ∃ k : FamilyFormation.Site P.program.signature, k.position.val = i ∧
    JudgmentFormation.inference (ParametricDecode.heads P.program.typed.context.families) r =
      .ok (P.program.signature.rules.get k.position)

theorem ordinary_at (i : Nat) (r : Judgments.Inference) :
    OrdinaryAt P i r ↔ P.original[i]? = some r := by
  have original : P.original[i]? = (P.program.input.ordinary[i]?).map (·.2.candidate) :=
    List.getElem?_map
  constructor
  · rintro ⟨entry,_⟩
    exact original.trans (Option.map_eq_some_iff.mpr entry)
  · intro h
    refine ⟨Option.map_eq_some_iff.mp (original.symm.trans h),?_⟩
    obtain ⟨bound,atI⟩ := List.getElem?_eq_some_iff.mp h
    let j : Fin P.program.inferences.length := ⟨i,by
      change i < (P.original ++ _).length
      exact bound.trans_le (by simp)⟩
    have read : P.program.inferences.get j = r := by
      change (P.original ++ P.promoted.map Record.inference)[i]'j.isLt = r
      rwa [List.getElem_append_left bound]
    obtain ⟨k,whereAt,chosen⟩ := P.program.at_original P.literal j
    rw [read] at chosen
    exact ⟨k,whereAt,chosen⟩

theorem ordinary_typed (i : Fin P.original.length) (j : Nat) :
    j ∈ originalTargets P Q symbols i ↔
      OrdinaryAt P i.val (P.original.get i) ∧
      OrdinaryAt Q j (inference symbols.symbols (P.original.get i)) := by
  rw [original_iff,ordinary_at,ordinary_at]
  exact (and_iff_right (show P.original[i.val]? = some (P.original.get i) from
    List.getElem?_eq_getElem i.isLt)).symm

theorem promoted_typed {i : Fin P.promoted.length} {j : Nat}
    (seen : j ∈ promotedTargets P Q symbols laws i) :
    P.Compiled (P.number i) (P.promoted.get i) ∧
      Q.Compiled j (law symbols.symbols (atIndex laws) (P.promoted.get i)) := by
  obtain ⟨k,rfl,row⟩ := (promoted_iff ..).mp seen
  rw [← row]
  exact ⟨P.compiled (List.get_mem _ i) (P.at_number i),
    Q.compiled (List.get_mem _ k) (Q.at_number k)⟩

#print axioms possible_iff
#print axioms head_image_iff
#print axioms image_iff
#print axioms ordinary_typed
#print axioms promoted_typed

end Mettapedia.GSLT.Compilation.Correctness.FormationLaws.Transport.Plan
