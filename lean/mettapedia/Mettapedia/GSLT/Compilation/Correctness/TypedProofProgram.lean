module

public import Mettapedia.GSLT.Compilation.Correctness.TypedProofSupply
public import Mettapedia.GSLT.Compilation.Correctness.TypedProofIndCompilation

/-!
# Search over authored proof diagrams and their maps

A supplied map is read with its exact templates and slots. An open
map is supplied by the enumeration of finite interpreted tables.
A change in its presentation can affect the supporting syntax but
must preserve the arrow on actual proof occurrences.

A search over a finite diagram realizes exactly the compatible
choices of the files, arrows and path equations on a filtered shape.
A single restriction of an ind-morphism is also reachable if the
entire diagram is infinite.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open PresentedRoutes (Scheme DiagramReader)

namespace Source

open Table (Object equality Support)

abbrev Label := Option Table.Code.Data

def mapAt (A B : Object) : Label → Nat → Option (equality.Arrow A B)
  | some d,_ => Table.Code.check A B d
  | none,k => Table.Code.trial A B k

def reader : DiagramReader Source Label equality := ⟨table,mapAt⟩

variable {A B : Object}

def fits (label : Label) (a : A ⟶ B) :=
  ∀ d, label = some d → ∃ h : Support a, Table.Code.check A B d = some ⟨a,h⟩

theorem maps_iff (label : Label) (a : A ⟶ B) :
    (∃ (k : Nat) (h : Support a), mapAt A B label k = some ⟨a,h⟩) ↔ fits label a := by
  cases label with
  | none => exact ⟨fun _ _ h => (nomatch h),fun _ => Table.Code.complete a⟩
  | some d =>
    refine ⟨fun ⟨_,h,seen⟩ _ eq => ?_,fun ok => ⟨0,ok d rfl⟩⟩
    cases eq
    exact ⟨h,seen⟩

section Presented

variable {n : Nat} {D : Scheme n Label} (files : Fin (n+1) → Source)
  (q : D.Reading equality)

abbrev Evidence := ∀ j, Support (q.arrows j).1

def installed (e : Evidence q) : D.Reading equality :=
  ⟨q.objects,fun i => ⟨(q.arrows i).1,e i⟩⟩

theorem unchanged (e : Evidence q) :
    (installed q e).interpreted.functor = q.interpreted.functor := by
  have same {i j} (x : D.graph.Link i j) :
      (installed q e).interpreted.arrow x = q.interpreted.arrow x := by
    obtain ⟨site,label,declared⟩ := x
    change D.arrows[site]? = _ at declared
    obtain ⟨inside,eq⟩ := List.getElem?_eq_some_iff.mp declared
    have l := congrArg PresentedRoutes.Generator.source eq
    have r := congrArg PresentedRoutes.Generator.target eq
    obtain ⟨a⟩ := i
    obtain ⟨b⟩ := j
    dsimp only at l r
    subst a b
    change ((installed q e).atLink _).1 = (q.atLink _).1
    rfl
  change D.graph.paths q.objects (installed q e).interpreted.arrow =
    D.graph.paths q.objects q.interpreted.arrow
  exact congrArg (D.graph.paths q.objects)
    (funext fun _ => funext fun _ => funext fun x => same x)

theorem coherent_iff (e : Evidence q) :
    (installed q e).interpreted.agrees ↔ q.interpreted.agrees := by
  rw [PresentedRoutes.NamedGraph.Reading.agrees_iff,
    PresentedRoutes.NamedGraph.Reading.agrees_iff,unchanged]

theorem search_iff :
    (∃ (k : Nat) (out : D.Issued reader files) (e : Evidence q),
      D.search reader files k = some out ∧ out.data = installed q e) ↔
      (∀ i, (files i).reads (q.objects i).stage) ∧
      (∀ i, fits (D.arrows.get i).label (q.arrows i).1) ∧
      q.interpreted.agrees ∧ IsFiltered (Quotient D.index.relation) := by
  constructor
  · rintro ⟨k,out,e,found,stored⟩
    obtain ⟨⟨objects,arrows⟩,ok,filtered⟩ :=
      (D.search_iff reader files _).mp ⟨k,out,found,stored⟩
    exact ⟨fun i => ((files i).table_iff _).mp (objects i),
      fun i => (maps_iff _ _).mp (by
        obtain ⟨j,h⟩ := arrows i
        exact ⟨j,e i,h⟩),(coherent_iff q e).mp ok,filtered⟩
  · rintro ⟨objects,arrows,ok,filtered⟩
    choose choices evidence checked using fun i => (maps_iff _ _).mpr (arrows i)
    have spells : D.spells reader files (installed q evidence) :=
      ⟨fun i => ((files i).table_iff _).mpr (objects i),fun i => ⟨choices i,checked i⟩⟩
    obtain ⟨k,out,found,stored⟩ := (D.search_iff reader files _).mpr
      ⟨spells,(coherent_iff q evidence).mpr ok,filtered⟩
    exact ⟨k,out,evidence,found,stored⟩

end Presented

abbrev Arrow := Σ A B : Object, equality.Arrow A B

def arrow (d e : Source) (label : Label) (rank : Nat) : Option Arrow := do
  let (s,k) := rank.unpair
  let (t,r) := k.unpair
  let a ← d.table s
  let b ← e.table t
  let f ← mapAt a b label r
  return ⟨a,b,f⟩

theorem arrow_iff (d e : Source) (label : Label) (f : A ⟶ B) :
    (∃ (n : Nat) (h : Support f), arrow d e label n = some ⟨A,B,f,h⟩) ↔
      d.reads A.stage ∧ e.reads B.stage ∧ fits label f := by
  constructor
  · rintro ⟨n,h,seen⟩
    unfold arrow at seen
    dsimp only at seen
    obtain ⟨X,first,found⟩ := Option.bind_eq_some_iff.mp seen
    obtain ⟨Y,last,ok⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨m,checked,same⟩ := Option.bind_eq_some_iff.mp ok
    cases same
    exact ⟨(d.table_iff _).mp ⟨_,first⟩,(e.table_iff _).mp ⟨_,last⟩,
      (maps_iff _ _).mp ⟨_,h,checked⟩⟩
  · rintro ⟨left,right,valid⟩
    obtain ⟨n,x⟩ := (d.table_iff A).mpr left
    obtain ⟨m,y⟩ := (e.table_iff B).mpr right
    obtain ⟨r,h,ok⟩ := (maps_iff _ _).mpr valid
    refine ⟨Nat.pair n (Nat.pair m r),h,?_⟩
    simp [arrow,x,y,ok]

#print axioms unchanged
#print axioms search_iff
#print axioms arrow_iff

end Source

namespace Fragments

variable {X Y : IndDiagram Family} (D : Fragments X) (E : Fragments Y)
    (source : X.I → Source) (target : Y.I → Source)

theorem generated (first : ∀ i, (source i).reads (X.F.obj i).stage)
    (last : ∀ j, (target j).reads (Y.F.obj j).stage)
    (f : X.value ⟶ Y.value) (s : Index X) :
    ∃ (t : Index Y) (a : D.table s ⟶ E.table t) (k : Nat) (h : Table.Support a),
      IndDiagram.Represents (D.compile E f) s t a ∧
      Source.arrow (source s.base) (target t.base) none k =
        some ⟨D.table s,E.table t,a,h⟩ := by
  obtain ⟨t,a,rep⟩ := IndDiagram.exists_rep (D.compile E f) s
  obtain ⟨k,h,ok⟩ := (Source.arrow_iff (source s.base) (target t.base) none a).mpr
    ⟨first _,last _,fun _ eq => nomatch eq⟩
  exact ⟨t,a,k,h,rep,ok⟩

#print axioms generated

end Fragments
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots
