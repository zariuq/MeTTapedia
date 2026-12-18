module

public import Mettapedia.GSLT.Compilation.Correctness.SignatureSearch

/-!
# Filtered search without a common vocabulary

The input presents a term at each origin. A successful trial reads
the term using that origin's declarations, applies the checked map
of the selected path, and tests every observation at the same target.
The search needs no proof about declarations outside the finite cone.

For a filtered presentation every finite family of positive observations
is found. At an ind-morphism each input can use an independently
chosen representative. The target search then transports them along
one jointly coherent family of paths.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Signature

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.OSLF.MeTTaIL Syntax
open Control (Alphabet OperationSupport)
open IndexedOperational (OperationalTheory OperationalTranslation)
open PresentedRoutes (ArrowEquality DiagramReader)

open Control.FairOccurrenceEnumeration (Enumerates boundedEndpoints endpoints_enumerate)
open IndexedOperational.OperationalColimits (Test)

open PresentedRoutes (NamedGraph Words)
open PresentedRoutes.NamedGraph.Selection (Response vertex)
open IndexedOperational.OperationalColimits (inject theory transport transport_inject simultaneous)

universe v

variable {V E T : Type} [DecidableEq V] {G : NamedGraph V E}
    {read : DiagramReader T E equality} (s : G.Selection read)
    (sites : List G.Index) (occupied : sites ≠ []) (links : List Nat)
    {P : Type v} {m : Nat} (origin : P → G.Index) (inside : ∀ i, origin i ∈ sites.toFinset)
    (terms : P → Pattern) (src dst : Fin m → P) (query : Fin m → Test)

def image (a : Response s sites) (i : P) : Option (Expression (a.atTarget s sites)) := do
  let index := (⟨origin i,inside i⟩ : sites.toFinset)
  let t ← select (vertex a.ready index) (terms i)
  return (a.arrival.map index).2.execute t

def passes (a : Response s sites) : Bool :=
  let sent := image s sites origin inside terms a
  (List.finRange m).all fun i =>
    (sent (src i)).any fun x => (sent (dst i)).any fun y =>
      decide (y ∈ answers (a.atTarget s sites) a.depth x (query i))

def answer := s.answer sites occupied links (passes s sites origin inside terms src dst query)

def submit := s.submit sites occupied links (passes s sites origin inside terms src dst query)

theorem localResult {rank : Nat} {a : Response s sites}
    (hit : answer s sites occupied links origin inside terms src dst query rank = some a) :
    G.presentation.Inside sites.toFinset links ∧
    (∃ words, G.presentation.Certified sites.toFinset links a.receiver words a.paths) ∧
    ∀ i, ∃ x y, image s sites origin inside terms a (src i) = some x ∧
      image s sites origin inside terms a (dst i) = some y ∧
      (query i).holds (emitted.obj (a.atTarget s sites)).theory x y := by
  obtain ⟨good,used,checked⟩ := s.inspected sites occupied links _ hit
  refine ⟨good,used,fun i => ?_⟩
  simp only [passes] at checked
  have one := List.all_eq_true.mp checked i (List.mem_finRange i)
  cases first : image s sites origin inside terms a (src i) with
  | none => rw [first] at one; contradiction
  | some x =>
    cases last : image s sites origin inside terms a (dst i) with
    | none => rw [first,Option.any_some,last] at one; contradiction
    | some y =>
      rw [first,Option.any_some,last,Option.any_some,decide_eq_true_eq] at one
      exact ⟨x,y,rfl,rfl,(query i).carry (agreement _).hom ((found _ _ _).sound _ _ one)⟩

variable (h : s.Accepted) (xs : ∀ i, Expression (h.system.obj (origin i)))

def moved (k : G.Index) (r : ∀ i ∈ sites.toFinset, i ⟶ k) (p : P) : Expression (h.system.obj k) :=
  (h.system.map (r _ (inside p))).hom.mapTerm (xs p)

theorem transferred (k : G.Index) (r : ∀ i ∈ sites.toFinset, i ⟶ k) (d : Nat) (p : P) :
    image s sites origin inside (fun i => (xs i).val) (s.issued sites h k r d) p =
      some (moved s sites origin inside h xs k r p) := by
  have read := (select_iff (h.system.obj (origin p)) _ (xs p)).mpr rfl
  unfold image
  dsimp only
  erw [read]
  exact congrArg some (((s.issued sites h k r d).arrival.map ⟨origin p,inside p⟩).2.execution (xs p))

theorem batchAt (k : G.Index) (r : ∀ i ∈ sites.toFinset, i ⟶ k) (d : Nat) :
    passes s sites origin inside (fun i => (xs i).val) src dst query (s.issued sites h k r d) =
      batch (h.system.obj k) (moved s sites origin inside h xs k r ∘ src)
        (moved s sites origin inside h xs k r ∘ dst) query d := by
  simp only [passes,transferred,batch,Function.comp_apply]
  rfl

variable [Finite P] (contained : G.presentation.Inside sites.toFinset links)

include contained in
theorem complete :
    (∃ n, (answer s sites occupied links origin inside (fun i => (xs i).val) src dst query n).isSome) ↔
      ∀ e, (query e).holds (theory (h.diagram.F ⋙ original))
        (inject (h.diagram.F ⋙ original) (G.presentation.project.obj (origin (src e))) (xs (src e)))
        (inject (h.diagram.F ⋙ original) (G.presentation.project.obj (origin (dst e))) (xs (dst e))) := by
  unfold answer
  rw [s.eventually _ _ _ _ h,and_iff_right contained]
  refine Iff.trans ?_ (G.presentation.network G.free h.cones (h.diagram.F ⋙ original)
    contained origin inside xs src dst query).symm
  refine exists_congr fun k => exists_congr fun w => exists_congr fun r => and_congr_right (fun _ => ?_)
  simp only [batchAt]
  exact batch_iff _ _ _ _

include contained in
theorem executed :
    (∃ n, (answer s sites occupied links origin inside (fun i => (xs i).val) src dst query n).isSome) ↔
      ∀ e, (query e).holds (theory (h.diagram.F ⋙ emitted))
        (inject (h.diagram.F ⋙ emitted) (G.presentation.project.obj (origin (src e))) (xs (src e)))
        (inject (h.diagram.F ⋙ emitted) (G.presentation.project.obj (origin (dst e))) (xs (dst e))) := by
  unfold answer
  rw [s.eventually _ _ _ _ h,and_iff_right contained]
  refine Iff.trans ?_ (G.presentation.network G.free h.cones (h.diagram.F ⋙ emitted)
    contained origin inside xs src dst query).symm
  refine exists_congr fun k => exists_congr fun w => exists_congr fun r => and_congr_right (fun _ => ?_)
  simp only [batchAt]
  exact compiled _ _ _ _

include contained in
theorem explicit :
    (∃ words d, (submit s sites occupied links origin inside (fun i => (xs i).val) src dst query words d).isSome) ↔
      ∀ e, (query e).holds (theory (h.diagram.F ⋙ emitted))
        (inject (h.diagram.F ⋙ emitted) (G.presentation.project.obj (origin (src e))) (xs (src e)))
        (inject (h.diagram.F ⋙ emitted) (G.presentation.project.obj (origin (dst e))) (xs (dst e))) :=
  (s.submits_iff sites occupied links _).trans
    (executed s sites occupied links origin inside src dst query h xs contained)

private theorem transportAt {X Y : IndDiagram Object} {i : X.I} {j : Y.I}
    {map : X.value ⟶ Y.value} {leg : X.F.obj i ⟶ Y.F.obj j}
    (rep : IndDiagram.Represents map i j leg) (x : Expression (X.F.obj i)) :
    (transport emitted map).mapTerm (inject (X.F ⋙ emitted) i x) =
      inject (Y.F ⋙ emitted) j (leg.hom.mapTerm x) :=
  transport_inject emitted rep x

include contained in
theorem carry {X : IndDiagram Object} (stage : P → X.I)
    (xs : ∀ p, Expression (X.F.obj (stage p)))
    (given : ∀ e, (query e).holds (theory (X.F ⋙ emitted))
      (inject (X.F ⋙ emitted) (stage (src e)) (xs (src e)))
      (inject (X.F ⋙ emitted) (stage (dst e)) (xs (dst e))))
    (map : X.value ⟶ h.diagram.value)
    (leg : ∀ v, X.F.obj (stage v) ⟶ h.system.obj (origin v))
    (rep : ∀ v, IndDiagram.Represents map (stage v)
      (G.presentation.project.obj (origin v)) (leg v)) :
    ∃ n, (answer s sites occupied links origin inside
      (fun v => ((leg v).hom.mapTerm (xs v)).val) src dst query n).isSome := by
  refine (executed s sites occupied links origin inside src dst query h
    (fun v => (leg v).hom.mapTerm (xs v)) contained).mpr ?_
  intro e
  have yes := (query e).carry (transport emitted map) (given e)
  rw [transportAt (rep (src e)),transportAt (rep (dst e))] at yes
  exact yes

#print axioms localResult
#print axioms complete
#print axioms executed
#print axioms explicit
#print axioms carry

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Signature
