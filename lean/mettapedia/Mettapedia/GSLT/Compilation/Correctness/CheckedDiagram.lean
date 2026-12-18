module

public import Mettapedia.GSLT.Compilation.Correctness.DiagramReader

/-!
# Receiving a filtered diagram from its object and arrow syntax

One word chooses all the vertex readings, all the arrows between
them and one candidate cone. A successful answer determines the
ind-object. The theorem covers each reading independently of any
others, even when several vertex readings fit the same files.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes.Scheme

open _root_.CategoryTheory
open scoped _root_.CategoryTheory
open Mettapedia.Computability.PrefixEnumeration (Enumeration)
open Mettapedia.CategoryTheory (IndDiagram)

universe u

variable {E T : Type} {C : Type u} [Category.{0} C] {test : ArrowEquality C}
  {n : Nat} (D : Scheme n E) (read : DiagramReader T E test) (files : Fin (n+1) → T)

structure Issued where
  data : D.Reading test
  spelling : D.spells read files data
  coherent : D.agrees data.interpreted
  rank : Nat
  found : D.cone rank

def present (selections : D.Choices) (tip : Nat) : Option (D.Issued read files) :=
  match chosen : D.interpret read files selections with
  | none => none
  | some q =>
    let used := (D.interpret_iff read files selections q).mp chosen
    if ok : D.agrees q.interpreted then
      if found : D.cone tip then
        some ⟨q,⟨fun i => ⟨_,used.1 i⟩,fun i => ⟨_,used.2 i⟩⟩,ok,tip,found⟩
      else none
    else none

def all : Enumeration (D.Choices × Nat) :=
  D.indices.product (.encodable Nat)

def search (rank : Nat) : Option (D.Issued read files) :=
  (D.all.atRank rank).bind fun trial => D.present read files trial.1 trial.2

theorem reached (w : D.Choices) (d : Nat) :
    ∃ k, D.search read files k = D.present read files w d := by
  obtain ⟨k,seen⟩ := D.all.reaches (w,d)
  exact ⟨k,by rw [search,seen];rfl⟩

theorem search_iff (q : D.Reading test) :
    (∃ k p, D.search read files k = some p ∧ p.data = q) ↔
      D.spells read files q ∧ q.interpreted.agrees ∧ IsFiltered (Quotient D.index.relation) := by
  constructor
  · rintro ⟨_,p,_,rfl⟩
    exact ⟨p.spelling,(D.agrees_iff _).mp p.coherent,D.cone_iff.mp ⟨p.rank,p.found⟩⟩
  · rintro ⟨parsed,compatible,filtered⟩
    obtain ⟨ix,readAll⟩ := (D.interprets_iff read files _).mpr parsed
    obtain ⟨w,_,chosen⟩ := Option.bind_eq_some_iff.mp readAll
    obtain ⟨d,hd⟩ := D.cone_iff.mpr filtered
    obtain ⟨k,hk⟩ := D.reached read files w d
    refine ⟨k,⟨q,parsed,(D.agrees_iff _).mpr compatible,d,hd⟩,?_,rfl⟩
    rw [hk]
    unfold present
    split
    · rename_i h
      rw [chosen] at h; contradiction
    · rename_i r h
      obtain rfl := Option.some.inj (h.symm.trans chosen)
      rw [dite_eq_left ((D.agrees_iff _).mpr compatible),dite_eq_left hd]

namespace Issued

variable {D read files} (p : D.Issued read files)

def checked : D.Checked (test := test) :=
  ⟨p.data.interpreted,p.coherent,p.rank,p.found⟩

noncomputable abbrev diagram : IndDiagram C := p.checked.diagram

abbrev origin (i : Fin (n+1)) : p.diagram.I := D.index.project.obj (D.graph.point i)

abbrev link (i : Fin D.arrows.length) :
    p.origin (D.arrows.get i).source ⟶ p.origin (D.arrows.get i).target :=
  D.index.project.map ((Paths.of _).map (Reading.site (D := D) i))

theorem object (i : Fin (n+1)) :
    ∃ level, read.vertex (files i) level = some (p.diagram.F.obj (p.origin i)) :=
  p.spelling.1 i

theorem arrow (i : Fin D.arrows.length) :
    ∃ level s, read.edge (p.diagram.F.obj (p.origin (D.arrows.get i).source))
      (p.diagram.F.obj (p.origin (D.arrows.get i).target)) (D.arrows.get i).label level =
        some ⟨p.diagram.F.map (p.link i),s⟩ := by
  have eq : p.diagram.F.map (p.link i) = (p.data.arrows i).1 :=
    (p.checked.generator (Reading.site i)).trans (congrArg Sigma.fst (p.data.at_site i))
  rw [eq]
  obtain ⟨d,r⟩ := p.spelling.2 i
  exact ⟨d,_,r⟩

end Issued

#print axioms search_iff
#print axioms Issued.object
#print axioms Issued.arrow

end Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes.Scheme
