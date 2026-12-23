module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedHeaderProjection

/-!
# Exactly which receiving headers are determined by an empty table

A missing dependency is observable. Two substitutions indistinguishable
on the entire supplying sort vector yield distinct receiving vectors.
Conversely, the executable projection recovers the unique vector
whenever that information is present. This concerns raw telescope
substitution. Formation is checked independently of this test.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Motion

variable {m n : Nat} {ps ts : List (Term m)} {names : DeclName → DeclName}
  {header x y : List (Term n)}

theorem unique (seen : project names ps ts header = some x)
    (other : Possible names ps ts header y) : y = x := by
  obtain ⟨alt,rfl,rfl⟩ := other
  exact ((image_iff ..).mp seen).2.symm

theorem sufficient (ok : Possible names ps ts header x)
    (determined : ∀ y, Possible names ps ts header y → y = x) : used ts ⊆ used ps := by
  obtain ⟨σ,rfl,rfl⟩ := ok
  intro i needed
  by_contra absent
  let alter (t : Term n) : Assignment m n := fun j => if i = j then t else σ j
  have same (t : Term n) : ps.map (subst (alter t)) = ps.map (subst σ) := by
    refine (agree ..).mpr ?_
    intro j h
    exact ite_eq_right (show i ≠ j from fun eq => absent (eq ▸ h))
  have read (t : Term n) :
      ts.map (subst (arguments names (alter t))) = ts.map (subst (arguments names σ)) :=
    determined _ ⟨alter t,same t,rfl⟩
  have eq := (agree ..).mp ((read (.lam (.var 0))).trans (read (.const .anonymous)).symm) i needed
  simp [arguments,alter,Tm.mapConst] at eq

theorem exact_result :
    project names ps ts header = some x ↔
      Possible names ps ts header x ∧ ∀ y, Possible names ps ts header y → y = x := by
  constructor
  · intro yes
    exact ⟨((project_iff ..).mp yes).2,fun _ => unique yes⟩
  · rintro ⟨givenRow,only⟩
    exact (project_iff ..).mpr ⟨sufficient givenRow only,givenRow⟩

theorem determined :
    (project names ps ts header).isSome ↔ ∃! x, Possible names ps ts header x := by
  rw [Option.isSome_iff_exists]
  exact exists_congr fun _ => exact_result

variable {ds tsig us : Signature}

def empty (f : Templates ds tsig) (i : Fin ds.length) (header : List (Term n)) :
    Option (String × List (Term n)) :=
  (project f.names (generic (ds.get i)) (sorts (f.body i)) header).map
    (fun fields => ((key (f.body i)).1,fields))

theorem empty_iff (f : Templates ds tsig) (q : Call ds n) (result : String × List (Term n)) :
    empty f q.index (sorts q) = some result ↔
      used (sorts (f.body q.index)) ⊆ used (generic (ds.get q.index)) ∧ result = key (f.call q) := by
  rw [empty,sorts_eq q,Option.map_eq_some_iff,key_image]
  constructor
  · rintro ⟨fields,yes,rfl⟩
    obtain ⟨enough,out⟩ := (image_iff ..).mp yes
    rw [out]
    exact ⟨enough,rfl⟩
  · rintro ⟨enough,rfl⟩
    exact ⟨_,(image_iff ..).mpr ⟨enough,rfl⟩,rfl⟩

theorem composition (f : Templates ds tsig) (g : Templates tsig us)
    (q : Call ds n) (middle final : String × List (Term n))
    (start : empty f q.index (sorts q) = some middle)
    (stop : empty g (f.call q).index middle.2 = some final) :
    empty (f.thenMap g) q.index (sorts q) = some final := by
  obtain ⟨one,rfl⟩ := (empty_iff ..).mp start
  change empty g (f.call q).index (sorts (f.call q)) = some final at stop
  obtain ⟨two,rfl⟩ := (empty_iff ..).mp stop
  rw [empty_iff,key_comp]
  refine ⟨?_,rfl⟩
  change used (sorts (g.call (f.body q.index))) ⊆ _
  rw [image]
  intro i hit
  apply one
  by_contra no
  let x := f.body q.index
  let σ : Assignment (ds.get q.index).count (ds.get q.index).count :=
    fun j => if i = j then .const .anonymous else .var j
  have base : (sorts x).map (subst σ) = sorts x := by
    have eq : (sorts x).map (subst σ) = (sorts x).map (subst ids) := by
      refine (agree ..).mpr ?_
      intro j h
      exact ite_eq_right (show i ≠ j from fun e => no (e ▸ h))
    simpa only [show subst (ids (Head := Tower.Head) (n := (ds.get q.index).count)) = id from funext subst_ids,List.map_id] using eq
  have alt := (empty_iff g (x.atSub σ) (key (g.call (x.atSub σ)))).mpr ⟨two,rfl⟩
  have same := (empty_iff g x (key (g.call x))).mpr ⟨two,rfl⟩
  rw [atSub,base] at alt
  have eq := congrArg Prod.snd (Option.some.inj (alt.symm.trans same))
  rw [key_natural] at eq
  have rhs : (sorts (g.call x)).map (subst (g.arguments σ)) =
      (sorts (g.call x)).map (subst ids) := by
    rw [show subst (ids (Head := Tower.Head) (n := (ds.get q.index).count)) = id from funext subst_ids,List.map_id]
    exact eq
  rw [← image] at hit
  have impossible := (agree ..).mp rhs i hit
  simp [Templates.arguments,σ,Tm.mapConst,ids] at impossible

#print axioms determined
#print axioms empty_iff
#print axioms composition

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers
