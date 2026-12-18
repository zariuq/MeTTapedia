module

public import Mettapedia.CategoryTheory.OccurrenceGraphs
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ScopedAnswerSeries

/-!
# Which sets of typed occurrences can be programmed?

A graph is presented independently as a set of positions and pairs
of raw terms. Fibres include the annotation itself. A separate
condition imposes shape, a common type and native admission.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.ScopedComputation.Answers

open _root_.CategoryTheory Opposite FormationSensitiveContextual
open Mettapedia.CategoryTheory.OccurrenceGraphs

variable {H O S I : Type} {R : Rules H} {Γ Δ : Context R}

abbrev PairAt (Γ : Context R) := Tm H Γ.arity × Tm H Γ.arity

def reindexPair (f : Δ ⟶ Γ) (a : PairAt Γ) : PairAt Δ :=
  (subst f.substitution a.1,subst f.substitution a.2)

def pairs (R : Rules H) : (Context R)ᵒᵖ ⥤ Type where
  obj Γ := PairAt Γ.unop
  map f := TypeCat.ofHom (reindexPair f.unop)
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Prod.ext (subst_ids _) (subst_ids _)
  map_comp _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Prod.ext (subst_subComp ..).symm (subst_subComp ..).symm

def entries (a : Answers Γ) : List (PairAt Γ) := a.rows.map (Prod.mk a.type)

abbrev sets (R : Rules H) := graphs (pairs R)

def toSets (R : Rules H) : batches R ⟶ sets R where
  app Γ := TypeCat.ofHom (fun a => graph (entries a))
  naturality {X Y} f := by
    apply ConcreteCategory.hom_ext
    intro a
    change graph (entries (reindex a f.unop)) = push (reindexPair f.unop) (graph (entries a))
    rw [push_graph]
    simp only [entries,reindex,List.map_map]
    rfl

/-- The nonempty condition is essential for retrieving the type
from the graph itself. -/
theorem faithful (x y : Answers Γ) (same : graph x.entries = graph y.entries) : x = y := by
  have eq := injective same
  obtain ⟨A,_ | ⟨a,as⟩,hx,_⟩ := x
  · contradiction
  obtain ⟨B,_ | ⟨b,bs⟩,hy,_⟩ := y
  · contradiction
  simp only [entries, List.map_cons, List.cons.injEq, Prod.mk.injEq] at eq
  obtain ⟨⟨rfl,rfl⟩,tail⟩ := eq
  have agree : as = bs := List.map_injective_iff.mpr
    (fun _ _ h => (Prod.mk.inj h).2) tail
  cases agree
  rfl

def Legal (Γ : Context R) (g : Set (ℕ × PairAt Γ)) : Prop :=
  (∃ n, 0 < n ∧ Segment g n) ∧
  ∃ A, ∀ i B t, (i,B,t) ∈ g → B = A ∧ FormationSensitive.Typing R Γ.raw t B

theorem legal (a : Answers Γ) : Legal Γ (graph a.entries) := by
  refine ⟨⟨a.entries.length, ?_, segment _⟩,a.type,?_⟩
  · simpa only [entries, List.length_map] using List.length_pos_iff.mpr a.live
  · intro i B t mem
    have row : (B,t) ∈ a.entries := List.mem_iff_getElem?.mpr ⟨i,mem⟩
    obtain ⟨x, hit, eq⟩ := List.mem_map.mp row
    cases eq
    exact ⟨rfl,a.typed _ hit⟩

theorem legal_iff (g : Set (ℕ × PairAt Γ)) :
    Legal Γ g ↔ ∃! a : Answers Γ, graph a.entries = g := by
  constructor
  · rintro ⟨⟨n, pos, seg⟩,A,ok⟩
    obtain ⟨xs, ⟨len, rfl⟩, _⟩ := (represents _ _).mp seg
    have sound (x : PairAt Γ) (h : x ∈ xs) :
        x.1 = A ∧ FormationSensitive.Typing R Γ.raw x.2 x.1 := by
      obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp h
      exact ok i _ _ hi
    have live : xs.map Prod.snd ≠ [] :=
      List.length_pos_iff.mp (by rwa [List.length_map,len])
    have checked : ∀ t ∈ xs.map Prod.snd, FormationSensitive.Typing R Γ.raw t A := by
      intro t ht
      obtain ⟨x, h, rfl⟩ := List.mem_map.mp ht
      exact (sound x h).1 ▸ (sound x h).2
    let a : Answers Γ := ⟨A,xs.map Prod.snd,live,checked⟩
    have rows : a.entries = xs := by
      change (xs.map Prod.snd).map (Prod.mk A) = xs
      rw [List.map_map]
      exact List.map_congr_left (f := Prod.mk A ∘ Prod.snd) (g := id)
        (fun x hx => Prod.ext (sound x hx).1.symm rfl) |>.trans (List.map_id _)
    exact ⟨a,congrArg graph rows,fun b e =>
      faithful _ _ (e.trans (congrArg graph rows).symm)⟩
  · rintro ⟨a,rfl,_⟩
    exact legal a

theorem Legal.map {g : Set (ℕ × PairAt Γ)} (law : Legal Γ g) (f : Δ ⟶ Γ) :
    Legal Δ (push (reindexPair f) g) := by
  obtain ⟨a,rfl,_⟩ := (legal_iff _).mp law
  rw [push_graph]
  have change : (a.reindex f).entries = a.entries.map (reindexPair f) := by
    simp only [entries,reindex,List.map_map]
    rfl
  rw [← change]
  exact legal _

theorem empty_not_legal (Γ : Context R) : ¬ Legal Γ ∅ := by
  rintro ⟨⟨_,pos,dom,_⟩,_⟩
  obtain ⟨_,h⟩ := (dom 0).mp pos
  exact h

theorem two_values (A x y : Tm H Γ.arity) (h : x ≠ y) :
    ¬ Legal Γ {(0,A,x),(0,A,y)} := by
  rintro ⟨⟨_,_,_,single⟩,_⟩
  exact h (Prod.mk.inj (single 0 (A,x) (A,y) (by simp) (by simp))).2

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.ScopedComputation.Answers
