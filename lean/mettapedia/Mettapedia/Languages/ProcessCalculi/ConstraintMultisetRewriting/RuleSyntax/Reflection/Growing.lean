module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.FirstAppearance
public import Mettapedia.GSLT.Core.OperationalColimitPoints

/-!
# Reflection as a filtered family

Stages are finite sets of readable transforms. Inclusion changes the
available firings, leaving the space, the identity of each occurrence and
all of its equations intact. The colimit has exactly the steps of
reflection. All finite paths are already paths at a common finite stage.

A run that never loses the last copy of any transform can use the current
live set as its stage. In general the cache grows even when that set
shrinks. At a covered space the one-step answer is final. A statement
about every path needs the corresponding test at all later stages.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.Acting

open Interface (Frames)
open _root_.CategoryTheory
open Mettapedia.GSLT.IndexedOperational
open OperationalColimits
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)
open scoped Classical

universe u v w e
variable {Obj : Type u} {Tm : Obj → Type v} {Hom : Obj → Obj → Type w}
  {X : Frames Tm Hom} {L : Language X} {O : Type}

abbrev Stage (L : Language X) := Finset L.reads

def contents (i : Stage L) : Set (Transform X) := Subtype.val '' (i : Set L.reads)

theorem contents_valid (i : Stage L) : contents i ⊆ L.reads := by
  rintro _ ⟨t, _, rfl⟩
  exact t.property

theorem contents_mono {i j : Stage L} (inc : i ⊆ j) : contents i ⊆ contents j :=
  Set.image_mono inc

/-- Each finite cache is a stage of the family. -/
noncomputable def Installed.stage (a : Installed L O) : Stage L :=
  (a.finite.preimage (f := @Subtype.val _ (· ∈ L.reads))
    (Set.injOn_of_injective Subtype.val_injective)).toFinset

theorem Installed.mem_stage (a : Installed L O) (r : L.reads) :
    r ∈ a.stage ↔ r.val ∈ a.cache := by
  simp [stage]

@[simp] theorem Installed.at_stage (a : Installed L O) : contents a.stage = a.cache := by
  ext t
  constructor
  · rintro ⟨u, h, rfl⟩
    exact (a.mem_stage u).mp h
  · exact fun h => ⟨⟨t,a.valid h⟩,(a.mem_stage _).mpr h,rfl⟩

theorem Installed.inclusion {a b : Installed L O} (h : a.cache ⊆ b.cache) :
    a.stage ⊆ b.stage :=
  fun r member => (b.mem_stage r).mpr (h ((a.mem_stage r).mp member))

variable (L) (O) [DecidableEq O] (E : Extensions.{u,w,e} Hom) (P : Program Tm)

/-- The points of the graph are the complete spaces. A finer observation
such as counting a particular label is made on the points themselves. -/
def diagram : Stage L ⥤ OperationalTheory where
  obj i := ⟨equalityGSLT (State Tm O) (Step E P (contents i))⟩
  map f :=
    { mapTerm := id
      mapEquiv := fun h => h
      mapStep := Step.mono (contents_mono (leOfHom f)) }
  map_id _ := OperationalTranslation.ext rfl
  map_comp _ _ := OperationalTranslation.ext rfl

variable {L O E P}

/-- Every installation step is a firing in its source stage, followed
by an inclusion into its destination stage. -/
theorem along {a b : Installed L O} (h : Next E P a b) :
    ∃ f : a.stage ⟶ b.stage, ((diagram L O E P).obj a.stage).theory.Step a.space b.space ∧
      ((diagram L O E P).map f).mapTerm b.space = b.space := by
  refine ⟨homOfLE (Installed.inclusion (installed_grows (.single h))), ?_, rfl⟩
  change Step E P (contents a.stage) a.space b.space
  rw [Installed.at_stage]
  exact h.1

/-- In a space that only gains transforms there is no need to retain
more than the currently present descriptions. -/
theorem growing {s t : State Tm O} (h : Step E P L.reads s t)
    (consistent : X.Solvable s.knowledge) (gains : live L s ⊆ live L t) :
    Next E P (start L s consistent) (start L t h.consistent) := by
  refine ⟨(cache_exact (L := L) Set.Subset.rfl (fun _ m => m.1)).mpr h, ?_⟩
  exact (Set.union_eq_self_of_subset_left gains).symm

variable (E P)

/-- At the limit all positive tests on a pair of spaces have finite
support in one later stage. This also applies to paths. -/
theorem at_later_stage (i : Stage L) (test : Test) (s t : State Tm O) :
    test.holds (theory (diagram L O E P)) (inject (diagram L O E P) i s)
      (inject (diagram L O E P) i t) ↔
      ∃ j : Stage L, i ⊆ j ∧ test.holds ((diagram L O E P).obj j).theory s t := by
  refine (test.local_iff (diagram L O E P)).trans ?_
  refine (stage_relation_same_route_iff (diagram L O E P)
    (fun j a b => test.holds ((diagram L O E P).obj j).theory a b)
    (fun {_ _} f {_ _} => test.carry ((diagram L O E P).map f)) (i := i) s t).trans ?_
  exact ⟨fun ⟨j,f,h⟩ => ⟨j,leOfHom f,h⟩, fun ⟨j,inc,h⟩ => ⟨j,homOfLE inc,h⟩⟩

/-- A colimit step comes from an actual firing. For the converse it is
enough to add its one description, if needed, to any starting stage. -/
theorem limit_step (i : Stage L) (s t : State Tm O) :
    (theory (diagram L O E P)).Step (inject (diagram L O E P) i s) (inject (diagram L O E P) i t) ↔
      Step E P L.reads s t := by
  refine (at_later_stage E P i .contraction s t).trans ?_
  constructor
  · rintro ⟨j, _, h⟩
    exact Step.mono (contents_valid j) h
  · rintro (fixed | ⟨r, hr, fires⟩)
    · exact ⟨i, Finset.Subset.refl i, Or.inl fixed⟩
    · let u : L.reads := ⟨r,hr⟩
      exact ⟨insert u i, Finset.subset_insert u i,
        Or.inr ⟨r, ⟨u, Finset.mem_insert_self _ _, rfl⟩, fires⟩⟩

/-- No additional one-step results appear at a point that already has
all its readable descriptions installed. -/
theorem complete_at (a : Installed L O) (t : State Tm O) :
    (theory (diagram L O E P)).Step (inject (diagram L O E P) a.stage a.space)
      (inject (diagram L O E P) a.stage t) ↔
      ((diagram L O E P).obj a.stage).theory.Step a.space t := by
  rw [limit_step]
  change Step E P L.reads a.space t ↔ Step E P (contents a.stage) a.space t
  rw [Installed.at_stage]
  exact (cache_exact a.covered a.valid).symm

/-- Universal absence for any of the five tests is equivalent to absence
at all later stages. -/
theorem no_answer (i : Stage L) (test : Test) (s : State Tm O) :
    (∀ y, ¬ test.holds (theory (diagram L O E P)) (inject (diagram L O E P) i s) y) ↔
      ∀ j : Stage L, i ⊆ j → ∀ t : State Tm O,
        ¬ test.holds ((diagram L O E P).obj j).theory s t := by
  refine (nothing_iff (diagram L O E P) (i := i) test s).trans ?_
  exact ⟨fun h j inc => h (homOfLE inc), fun h _ f => h _ (leOfHom f)⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Reflection.Acting
