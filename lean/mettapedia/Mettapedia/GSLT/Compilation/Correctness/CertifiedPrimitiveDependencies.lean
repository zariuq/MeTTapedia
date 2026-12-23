module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedPrimitiveRecords

/-!
# Exact dependencies of replay

Fix the installed language, interpretation and external provider.
Once a receipt has returned a particular derivation, a change to the
primitive supply affects that derivation exactly through the primitive
requests made at the visited sites.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive

open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning
open Mettapedia.TypeTheory.JudgmentDerivation (Derivation)

theorem Supported.conditions {f : Family} {path : List Nat} {i : Fin f.rules.length} {vs : Values}
    (ok : Supported f (path,i.val,vs)) :
    ∀ c ∈ conditionsList [] (f.rules.get i).premises, f.permitted (Family.assign vs) c := by
  obtain ⟨reqs,read,valid⟩ := ok
  have found : (Numeric.table f)[i.val]? = some (Numeric.schema f.headers (f.rules.get i)) := by
    simp [Numeric.table,i.isLt]
  intro c mem
  have inside : Numeric.test c ∈ (Numeric.schema f.headers (f.rules.get i)).2.2.2 :=
    List.mem_map_of_mem mem
  obtain ⟨j,atIndex⟩ := List.mem_iff_getElem?.mp inside
  obtain ⟨t,parsed,here⟩ := (occurrence read found).2 j _ atIndex
  rw [← Numeric.condition,read_iff]
  exact ⟨t,parsed,valid _ (List.mem_of_getElem? here)⟩

private theorem each {α β : Type} {fn : α → Option β} {xs : List α} {ys : List β}
    (mapped : xs.mapM fn = some ys) : ∀ x ∈ xs, ∃ y ∈ ys, fn x = some y := by
  have rel := List.mapM_eq_some_iff_forall₂.mp mapped
  clear mapped
  induction rel with
  | nil => simp
  | cons h _ ih =>
    rw [List.forall_mem_cons]
    refine ⟨⟨_,List.mem_cons_self,h⟩,?_⟩
    intro x hx
    obtain ⟨y,mem,ok⟩ := ih _ hx
    exact ⟨y,List.mem_cons_of_mem _ mem,ok⟩

theorem Catalog.dependencies {a : Catalog} {p : Receipt} {xs : List (Item a.mode)}
    (ok : a.audit p xs) : ∀ site ∈ sites [] p, Supported a.family site := by
  obtain ⟨all,valid⟩ := (a.audit_iff ..).mp ok
  obtain ⟨lists,done,eq⟩ := Option.map_eq_some_iff.mp all
  intro site hs
  obtain ⟨rs,part,read⟩ := each done _ hs
  refine ⟨rs,read,fun r h => ?_⟩
  have inside : r ∈ xs.map Prod.fst := by
    rw [← eq]
    exact List.mem_flatten.mpr ⟨_,part,h⟩
  obtain ⟨⟨t,c⟩,seen,rfl⟩ := List.mem_map.mp inside
  exact (a.available _).mp ⟨c,(a.choices_iff ..).mpr (valid _ seen)⟩

variable (s : Steps) (a b : s.mode.Offers)

theorem activate_again {q : s.system.Judgment} {i : Fin s.rules.length} {vs : Values}
    {d : Instance (s.atBound 0).object s.headers (s.rules.get i) q.concl} {path : List Nat}
    (old : (s.supplied a).activate q i vs = some d)
    (present : Supported (s.supplied b) (path,i.val,vs)) :
    (s.supplied b).activate q i vs = some d := by
  obtain ⟨decl,scope,same,_⟩ := ((s.supplied a).activate_iff vs d).mp old
  refine ((s.supplied b).activate_iff vs d).mpr ⟨decl,scope,same,?_⟩
  rw [same]
  exact Supported.conditions (f := s.supplied b) (i := i) present

mutual
theorem replay_again (path : List Nat) (p : Receipt) {q : s.system.Judgment}
    {d : Derivation s.system q} (old : (s.supplied a).replay q p = some d)
    (present : ∀ x ∈ sites path p, Supported (s.supplied b) x) :
    (s.supplied b).replay q p = some d := by
  cases p with
  | hyp i =>
    erw [Family.replay] at old ⊢
    obtain ⟨index,seen,eq⟩ := Option.bind_eq_some_iff.mp old
    refine Option.bind_eq_some_iff.mpr ⟨index,seen,Eq.trans ?_ eq⟩
    apply congrArg some
    congr 1
    funext j
    nomatch j
  | rule i vs ds =>
    rw [sites,List.forall_mem_cons] at present
    erw [Family.replay] at old ⊢
    by_cases valid : i < s.rules.length
    · erw [dite_eq_left valid] at old ⊢
      obtain ⟨inst,read,tail⟩ := Option.bind_eq_some_iff.mp old
      obtain ⟨children,seen,eq⟩ := Option.bind_eq_some_iff.mp tail
      exact Option.bind_eq_some_iff.mpr ⟨inst,activate_again s a b read present.1,
        Option.bind_eq_some_iff.mpr ⟨children,forest_again path 0 ds seen present.2,eq⟩⟩
    · erw [dite_eq_right valid] at old
      contradiction
termination_by structural p

theorem forest_again (path : List Nat) (i : Nat) (ds : List Receipt) {qs : List s.system.Judgment}
    {children : ∀ j, Derivation s.system (qs.get j)}
    (old : (s.supplied a).forest qs ds = some children)
    (present : ∀ x ∈ below path i ds, Supported (s.supplied b) x) :
    (s.supplied b).forest qs ds = some children := by
  cases ds with
  | nil =>
    cases qs with
    | nil => exact old
    | cons => contradiction
  | cons p ds =>
    cases qs with
    | nil => contradiction
    | cons q qs =>
      rw [below,List.forall_mem_append] at present
      erw [Family.forest] at old ⊢
      obtain ⟨d,seen,more⟩ := Option.bind_eq_some_iff.mp old
      obtain ⟨tail,rest,eq⟩ := Option.bind_eq_some_iff.mp more
      exact Option.bind_eq_some_iff.mpr ⟨d,replay_again _ p seen present.1,
        Option.bind_eq_some_iff.mpr ⟨tail,forest_again path (i+1) ds rest present.2,eq⟩⟩
termination_by structural ds
end

theorem replay_exact {p : Receipt} {q : s.system.Judgment} {d : Derivation s.system q}
    (old : (s.supplied a).replay q p = some d) :
    (s.supplied b).replay q p = some d ↔ ∀ x ∈ sites [] p, Supported (s.supplied b) x :=
  ⟨fun h => support _ _ _ (Option.isSome_of_eq_some h),replay_again s a b [] p old⟩

theorem check_again {p : Receipt} {out : Answer} (old : (s.supplied a).check p = some out)
    (present : ∀ x ∈ sites [] p, Supported (s.supplied b) x) :
    (s.supplied b).check p = some out := by
  obtain ⟨j,d,concl,seen,rfl⟩ := ((s.supplied a).check_iff ..).mp old
  exact ((s.supplied b).check_iff ..).mpr
    ⟨j,d,concl,replay_again s a b [] p seen present,rfl⟩

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive
