module

public import Mettapedia.GSLT.Compilation.Correctness.SignatureNetworks
public import Mettapedia.GSLT.Compilation.Correctness.LocalMaps

/-!
# Moving declared syntax across effective diagrams

An actual transfer checks an interpretation at each requested vertex
and checks every source expression against that vertex's vocabulary.
It works on the finite request alone. If those local interpretations
present a map of ind-objects, the output expressions represent exactly
the images under its action on the compiled operational colimits.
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
open IndexedOperational.OperationalColimits (inject theory transport transport_inject inverse_term)

open PresentedRoutes.NamedGraph.Selection (LocalMaps)
open Mettapedia.CategoryTheory.IndDiagram (Represents)

universe v

variable {V W U E D R S T F : Type}
  {source : DiagramReader S E equality} {target : DiagramReader T D equality}
  {after : DiagramReader F R equality}
  {G : NamedGraph V E} {H : NamedGraph W D} {K : NamedGraph U R}
  {s : G.Selection source} {t : H.Selection target} {r : K.Selection after}
  (a : LocalMaps s t)

variable {i : G.Index} {j : H.Index} {k : K.Index}

def act (leg : s.Restriction t i j) (x : Pattern) : Option Pattern :=
  (select ((s.object (G.name i)).get leg.first) x).map fun p => (leg.arrow.2.execute p).val

theorem act_iff (leg : s.Restriction t i j) (x y : Pattern) :
    act leg x = some y ↔
      ∃ u : Expression ((s.object (G.name i)).get leg.first),
        x = u.val ∧ y = (leg.arrow.1.hom.mapTerm u).val := by
  refine Option.map_eq_some_iff.trans ?_
  refine exists_congr fun u => and_congr (select_iff _ _ u) ?_
  have same := leg.arrow.2.table_at u
  exact ⟨fun h => h.symm.trans same,fun h => same.trans h.symm⟩

theorem act_comp (leg : s.Restriction t i j) (next : t.Restriction r j k) (x : Pattern) :
    act (leg.comp next) x = (act leg x).bind (act next) := by
  cases h : select ((s.object (G.name i)).get leg.first) x with
  | none =>
    unfold act
    erw [h]
    rfl
  | some p =>
    have u := (select_iff _ _ _).mp h
    let v : Expression ((t.object (H.name j)).get leg.last) := leg.arrow.1.hom.mapTerm p
    have l := (act_iff leg x v.val).mpr ⟨p,u,rfl⟩
    rw [l]
    change act (leg.comp next) x = act next v.val
    exact ((act_iff _ _ _).mpr ⟨p,u,rfl⟩).trans
      ((act_iff next v.val (next.arrow.1.hom.mapTerm v).val).mpr ⟨v,rfl,rfl⟩).symm

def transfer (i : G.Index) (x : Pattern) : Option Pattern :=
  (a.inspect i).bind fun l => act l x

theorem transfer_comp (b : LocalMaps t r) (i : G.Index) (x : Pattern) :
    transfer (a.comp b) i x =
      (transfer a i x).bind (transfer b (a.destination i)) := by
  change (((a.inspect i).bind fun l =>
      (b.inspect (a.destination i)).bind fun j => some (l.comp j)).bind fun u => act u x) =
    ((a.inspect i).bind fun l => act l x).bind (fun y =>
      (b.inspect (a.destination i)).bind fun u => act u y)
  cases a.inspect i with
  | none => rfl
  | some l =>
    cases b.inspect (a.destination i) with
    | none =>
      rw [Option.bind_some]
      simp only [Option.bind_some,Option.bind_none]
      cases act l x <;> rfl
    | some j => exact act_comp l j x

variable {P : Type v} [Fintype P] (origin : P → G.Index) (terms : P → Pattern)

def transferAll : Option (P → Pattern) :=
  if ready : ∀ i, (transfer a (origin i) (terms i)).isSome = true then
    some (fun i => (transfer a (origin i) (terms i)).get (ready i))
  else none

theorem transferAll_iff (ys : P → Pattern) :
    transferAll a origin terms = some ys ↔
      ∀ i, transfer a (origin i) (terms i) = some (ys i) := by
  unfold transferAll
  split
  · next ready =>
    constructor
    · rintro h
      cases h
      exact fun _ => (Option.some_get _).symm
    · intro matched
      exact congrArg some (funext fun i => Option.some.inj
        ((Option.some_get (ready i)).trans (matched i)))
  · next missing =>
    exact ⟨by intro h; contradiction,
      fun h => (missing (fun i => Option.isSome_iff_exists.mpr ⟨_,h i⟩)).elim⟩

theorem transferred_iff (i : G.Index) (x y : Pattern) :
    transfer a i x = some y ↔
      ∃ (l : s.Restriction t i (a.destination i))
        (u : Expression ((s.object (G.name i)).get l.first)),
        a.inspect i = some l ∧ x = u.val ∧ y = (l.arrow.1.hom.mapTerm u).val := by
  refine Option.bind_eq_some_iff.trans ?_
  constructor
  · rintro ⟨l,ok,h⟩
    obtain ⟨u,h,e⟩ := (act_iff _ _ _).mp h
    exact ⟨l,u,ok,h,e⟩
  · rintro ⟨l,u,ok,h,e⟩
    exact ⟨l,ok,(act_iff _ _ _).mpr ⟨u,h,e⟩⟩

variable [DecidableEq V] [DecidableEq W] (X : s.Accepted) (Y : t.Accepted)

noncomputable

abbrev point (i : G.Index) (x : Expression (X.system.obj i)) :=
  inject (X.diagram.F ⋙ emitted) (G.presentation.project.obj i) x

theorem deliver (f : X.diagram.value ⟶ Y.diagram.value) (certified : a.realizes X Y f)
    (xs : ∀ v, Expression (X.system.obj (origin v))) :
    ∃ ys : ∀ v, Expression (Y.system.obj (a.destination (origin v))),
      transferAll a origin (fun v => (xs v).val) = some (fun v => (ys v).val) ∧
      ∀ v, point Y _ (ys v) = (transport emitted f).mapTerm (point X _ (xs v)) := by
  choose legs reads acts using fun v => certified (origin v)
  refine ⟨fun v => (legs v).arrow.1.hom.mapTerm (xs v),
    (transferAll_iff ..).mpr (fun v => ?_),fun v => ?_⟩
  · apply (transferred_iff a ..).mpr
    exact ⟨legs v,xs v,reads v,rfl,rfl⟩
  · exact (transport_inject emitted (acts v) (xs v)).symm

#print axioms transfer_comp
#print axioms transferred_iff
#print axioms deliver

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Signature
