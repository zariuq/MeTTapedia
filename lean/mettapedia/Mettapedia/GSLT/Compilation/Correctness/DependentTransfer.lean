module

public import Mettapedia.GSLT.Compilation.Correctness.DependentResponses

/-!
# Sending a family of dependent requests along an ind-morphism

The source can have an arbitrary filtered shape. Only the destination
needs to be presented for execution. There is one representative of
the morphism per selected origin, and the receiving search also checks
the coherence squares of the requested source arrows. The response
uses the actual local assumptions and the mapped expression fields.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Public.Probe

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (Represents)
open ChannelMap (Support)
open Mixed (holds origin atSource position)

variable {n : Nat} {S T : Type}
  {F : S → View n} {H : T → View n}

def send (dst : S → T) (a : ∀ i, F i ⟶ H (dst i)) (names : ∀ i, Support (a i)) (q : Question F) :
    Question H :=
  ⟨Mixed.image dst a q.ask,imageTables dst a names q.ask q.tables⟩

variable (X : IndDiagram (View n)) (s : S → X.I)

abbrev Edge := Σ i j : S, s i ⟶ s j

def square (u : Edge X s) (names : Support (X.F.map u.2.2)) : Question (origin X s) :=
  ⟨.compare (X.F.obj (s u.1)) u.1 u.2.1 (𝟙 _) (X.F.map u.2.2),Support.identity _,names⟩

theorem square_holds (u : Edge X s) (names : Support (X.F.map u.2.2)) :
    holds X s (square X s u names).ask := by
  simp only [square,holds,Ind.yoneda.map_id,Category.id_comp,IndDiagram.ι_naturality]

variable {J : Type} [SmallCategory J] [DecidableEq J] (P : PresentedRoutes.Presentation J)
  (G : J ⥤ View n) (support : Supports G) (sites : List J) (ne : sites ≠ [])
  (links : List Nat) (dst : S → sites.toFinset)
  (a : ∀ i, X.F.obj (s i) ⟶ G.obj (dst i).val) (names : ∀ i, Support (a i))
  (edges : List (Σ u : Edge X s, Support (X.F.map u.2.2)))
  (qs : List (Question (origin X s)))

def batch : List (Question (atSource G sites.toFinset)) :=
  (qs ++ edges.map (fun p => square X s p.1 p.2)).map (send dst a names)

def arrived :=
  ∃ rank answer, response P G support sites ne links (batch X s G sites dst a names edges qs).get
    rank = some answer

variable (free : P.Free) (certs : P.Supported) (respects : P.Respects G)
  (inside : P.Inside sites.toFinset links)

include inside in
theorem receiving_iff :
    arrived X s P G support sites ne links dst a names edges qs ↔
      ∀ q ∈ qs ++ edges.map (fun p => square X s p.1 p.2),
        holds (P.diagram free certs G respects) (position P sites.toFinset)
          (Mixed.image (G := atSource G sites.toFinset) dst a q.ask) := by
  unfold arrived
  rw [complete _ _ _ _ _ _ _ free certs respects inside]
  let source := qs ++ edges.map (fun p => square X s p.1 p.2)
  let data := batch X s G sites dst a names edges qs
  constructor
  · intro yes q mem
    have sent : send (H := atSource G sites.toFinset) dst a names q ∈ data :=
      List.mem_map_of_mem mem
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp sent
    have item := yes i
    change holds (P.diagram free certs G respects) (position P sites.toFinset) (data.get i).ask at item
    rw [hi] at item
    exact item
  · intro yes i
    obtain ⟨q,mem,eq⟩ := List.mem_map.mp (show data.get i ∈ source.map
      (send (H := atSource G sites.toFinset) dst a names) from List.get_mem _ _)
    change holds (P.diagram free certs G respects) (position P sites.toFinset) (data.get i).ask
    rw [← eq]
    exact yes q mem

include inside in
theorem carry (f : X.value ⟶ (P.diagram free certs G respects).value)
    (rep : ∀ i, Represents f (s i) (P.project.obj (dst i).val) (a i))
    (ok : ∀ q ∈ qs, holds X s q.ask) :
    arrived X s P G support sites ne links dst a names edges qs := by
  apply (receiving_iff X s P G support sites ne links dst a names edges qs free certs respects inside).mpr
  intro q hq
  apply Mixed.carries (X := X) (Y := P.diagram free certs G respects) s (position P sites.toFinset) dst a f rep q.ask
  rcases List.mem_append.mp hq with mem | edge
  · exact ok q mem
  · obtain ⟨p,_,rfl⟩ := List.mem_map.mp edge
    exact square_holds X s _ _

include inside in
theorem iso (e : X.value ≅ (P.diagram free certs G respects).value)
    (rep : ∀ i, Represents e.hom (s i) (P.project.obj (dst i).val) (a i)) :
    arrived X s P G support sites ne links dst a names edges qs ↔ ∀ q ∈ qs, holds X s q.ask := by
  refine ⟨fun result q mem => ?_,carry X s P G support sites ne links dst a names edges qs
    free certs respects inside e.hom rep⟩
  apply (Mixed.iso_iff (X := X) (Y := P.diagram free certs G respects) s (position P sites.toFinset) dst a e rep q.ask).mpr
  exact (receiving_iff X s P G support sites ne links dst a names edges qs free certs respects inside).mp
    result q (List.mem_append_left _ mem)

#print axioms receiving_iff
#print axioms carry
#print axioms iso

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Public.Probe
