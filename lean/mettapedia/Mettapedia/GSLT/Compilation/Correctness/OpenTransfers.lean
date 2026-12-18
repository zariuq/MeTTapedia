module

public import Mettapedia.GSLT.Compilation.Correctness.ListedPreparation

/-!
# Finite checks of maps between open listings

A generator square uses its two source endpoints, the proposed maps
there, and precisely the two receiving paths chosen in this trial.
A comparison of two proposed interpretations uses just one source
object. Neither procedure requires an admission of either infinite
listing. When the listings are valid the checks agree with the
corresponding tests on their ind-objects.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes.NamedGraph.Selection

open _root_.CategoryTheory

universe u

variable {V W E D S T P L : Type} [DecidableEq V] [DecidableEq W]
  {C : Type u} [Category.{0} C] {test : ArrowEquality C}
  {source : DiagramReader S E test} {target : DiagramReader T D test}
  {G : NamedGraph V E} {H : NamedGraph W D}
  {s : G.Selection source} {t : H.Selection target}

section Compare

variable {A : C} {i j : H.Index}
  {x : (t.object (H.name i)).isSome} {y : (t.object (H.name j)).isSome}
  (a : test.Arrow A ((t.object (H.name i)).get x))
  (b : test.Arrow A ((t.object (H.name j)).get y))

def compareAt (rank : Nat) : Bool :=
  (H.presentation.visit [i,j] (by simp) [] rank).any fun ⟨_,r⟩ =>
    let p := r i (List.mem_toFinset.mpr List.mem_cons_self)
    let q := r j (List.mem_toFinset.mpr (List.mem_cons_of_mem _ List.mem_cons_self))
    (t.path p).any fun u =>
      (t.path q).any fun v =>
        test.compare (test.combine a.2 u.arrow.2) (test.combine b.2 v.arrow.2)

theorem compared (Y : t.Accepted) (rank : Nat) :
    compareAt a b rank = Y.compares (i := i) (j := j) a b rank := by
  unfold compareAt Accepted.compares
  dsimp only
  cases H.presentation.visit [i,j] (by simp) [] rank with
  | none => rfl
  | some p =>
    obtain ⟨k,r⟩ := p
    rw [Option.any_some]
    dsimp only
    erw [path_iff Y.active,path_iff Y.active]
    rfl

end Compare

namespace Translation

variable (q p : Translation V W L) (read : DiagramReader P L test)
  (s : G.Selection source) (t : H.Selection target)

/-- Read one vertex declaration. This also covers vertices with no
incident generators. -/
def leg (i : G.Index) (x : (s.object (G.name i)).isSome)
    (y : (t.object (H.name (q.location H G i))).isSome) :=
  read.edge ((s.object (G.name i)).get x) ((t.object (H.name (q.location H G i))).get y)
    (q.declaration (G.name i)) (q.choice (G.name i))

def offered (i : G.Index) :=
  if x : (s.object (G.name i)).isSome then
    if y : (t.object (H.name (q.location H G i))).isSome then
      (q.leg read s t i x y).isSome
    else false
  else false

/-- An absent generator has no square to test. A failed trial on
a named generator does not rule out a later comparison. -/
def square (n rank : Nat) : Option Bool :=
  match G.presentation.arrows n with
  | none => none
  | some e =>
    some <| (s.path e.arrow).any fun step =>
      if x : (t.object (H.name (q.location H G e.source))).isSome then
        if y : (t.object (H.name (q.location H G e.target))).isSome then
          (q.leg read s t e.source step.first x).any fun a =>
            (q.leg read s t e.target step.last y).any fun b =>
              compareAt (i := q.location H G e.target) (j := q.location H G e.source)
                (x := y) (y := x) ⟨_,test.combine step.arrow.2 b.2⟩ a rank
        else false
      else false

def pair (i : G.Index) (rank : Nat) : Bool :=
  if atSource : (s.object (G.name i)).isSome then
    if x : (t.object (H.name (q.location H G i))).isSome then
      if y : (t.object (H.name (p.location H G i))).isSome then
        (q.leg read s t i atSource x).any fun a =>
          (p.leg read s t i atSource y).any fun b =>
            compareAt (i := q.location H G i) (j := p.location H G i) a b rank
      else false
    else false
  else false

variable {s t} (X : s.Accepted) (Y : t.Accepted)

theorem offered_iff (i : G.Index) :
    q.offered read s t i ↔ (q.atVertex read X Y i).isSome := by
  rw [offered,dite_eq_left (X.active.vertices _),dite_eq_left (Y.active.vertices _)]
  rfl

theorem square_eq (n rank : Nat) :
    (q.square read s t n rank).getD true = q.testSquare read X Y n rank := by
  unfold square testSquare
  cases G.presentation.arrows n with
  | none => rfl
  | some e =>
    dsimp only [Option.getD]
    erw [path_iff X.active,Option.any_some,dite_eq_left (Y.active.vertices _),
      dite_eq_left (Y.active.vertices _)]
    simp only [compared _ _ Y]
    change ((q.atVertex read X Y e.source).any _) = _
    cases q.atVertex read X Y e.source with
    | none => rfl
    | some a =>
      erw [Option.any_some]
      change ((q.atVertex read X Y e.target).any _) = _
      cases q.atVertex read X Y e.target <;> rfl

theorem presents_iff :
    (∃! f, q.presents read X Y f) ↔
      (∀ i, q.offered read s t i) ∧ ∀ n, (G.presentation.arrows n).isSome →
        ∃ r, q.square read s t n r = some true := by
  simp only [admitted_iff,readAt,q.offered_iff read X Y,← q.square_eq read X Y]
  refine and_congr_right fun _ => forall_congr' fun n => ?_
  unfold square
  cases G.presentation.arrows n <;> simp

theorem compares {f g : X.diagram.value ⟶ Y.diagram.value}
    (first : q.presents read X Y f) (second : p.presents read X Y g) :
    (∀ i, ∃ rank, q.pair p read s t i rank) ↔ f = g := by
  have done : ∀ i, ∃ a, q.atVertex read X Y i = some a := fun i =>
    (first i).elim fun a ha => ⟨a,ha.1⟩
  have extra : ∀ i, ∃ b, p.atVertex read X Y i = some b := fun i =>
    (second i).elim fun b hb => ⟨b,hb.1⟩
  have left : q.readAt read X Y := fun i => Option.isSome_iff_exists.mpr (done i)
  have right : p.readAt read X Y := fun i => Option.isSome_iff_exists.mpr (extra i)
  apply Iff.trans _ (Family.agree_iff _ _ ((q.at_all read X Y left f).mp first)
    ((p.at_all read X Y right g).mp second))
  refine forall_congr' fun i => exists_congr fun rank => ?_
  rw [pair,dite_eq_left (X.active.vertices _),dite_eq_left (Y.active.vertices _),
    dite_eq_left (Y.active.vertices _)]
  unfold Family.compare
  change ((q.atVertex read X Y i).any _) = true ↔ _
  erw [← Option.some_get (left i),Option.any_some]
  change ((p.atVertex read X Y i).any _) = true ↔ _
  erw [← Option.some_get (right i),Option.any_some,compared _ _ Y]
  rfl

#print axioms presents_iff
#print axioms compares

end Translation
end Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes.NamedGraph.Selection
