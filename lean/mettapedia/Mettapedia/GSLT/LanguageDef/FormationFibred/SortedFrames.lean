module

public import Mettapedia.Logic.Relation.FibredConversion
public import Mettapedia.GSLT.Control.DeclaredFrames

/-!
# Frames at a sort, and the conversion of a formation-fibred signature

A frame is an argument of a constructor, the body of a binder (a port), or an element of a
collection. **At an occurrence of a sort**, a frame's guard reads the frame's other parts and names
the sort of its hole (`GSLT.Control.SortedFrameSet`); no answer means the position is no frame
there. A declared frame set is the case of one sort (`GSLT.Control.FrameSet`). Two things force the
sort into the guard:

* **The sort of a hole can read the other parts.** In `app(A, B, f, a)` the hole at `f` has sort
  `Tm (A ⇒ B)`.
* **A collection's elements have the sort its declaration gives them**, not one read off the
  collection's kind. A bag of processes and a bag of guards are bags of the same kind, at different
  sorts.

The framed step at a sort (`GSLT.Control.SortedFramed`) contracts at the root or inside a frame, at
the frame's hole sort. A port's body is opened at every list of distinct names outside a finite set,
one name for each bound variable. A cut of a flattening carrier contracts a part at its root, at the
part's sort, and merges the contractum back with the members that stay.

A **formation-fibred signature** (`Signature`) is a frame set at each sort together with formation
at each sort. The content of a frame of a formed term is formed at the frame's hole sort, and
refilling the frame with a term formed there keeps the whole formed. A dependent position is no
frame. Its typed frames (`ArgumentFrame`, `ElementFrame`) are the frame set's frames at formed
terms: formation is the guard. A port's congruence opens its body at fresh names, so it is a law
that reads the relation at the opened bodies (`PortLaw`). A binder of several variables opens at as
many distinct names. A cut is a law that reads the relation at its part, at the part's sort
(`CutLaw`). With laws at each sort, a signature
gives a fibred declaration (`declaration`), and every framed step of its root laws between formed
terms is a fibred conversion (`framed_conversion`).
-/

set_option autoImplicit false

@[expose] public section

namespace Mettapedia.GSLT.LanguageDef.FormationFibred

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.Logic.Relation.Fibred
open Mettapedia.GSLT.Control (SortedFrameSet SortedFramed binderOf withBody packPart)
open Mettapedia.GSLT.LanguageDef.NamedFreeContext (openNames)
open Mettapedia.OSLF.MeTTaIL.CollectionLaws (splice)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions
  (Take Cut Segment partOf restOf)

universe u

variable {I : Type u}

/-! ## Formation-fibred signatures -/

/-- **A formation-fibred signature**: frames at each sort, formation at each sort, and the
dependent argument positions, whose filler the occurrence's sort, or another position's sort,
reads. The content of a frame of a formed term is formed at the frame's hole sort. Refilling a
non-dependent frame with a term formed there keeps the whole formed; a dependent position keeps
it only for a converted filler, so its congruence is a law (`DependentLaw`). -/
structure Signature (I : Type u) where
  frames : SortedFrameSet I
  Formed : I → Pattern → Prop
  dependent : I → String → List Pattern → Nat → Bool
  argument_content : ∀ {s s' : I} {c : String} {args : List Pattern} {i : Nat} {x : Pattern},
    Formed s (.apply c args) → frames.argument s c args i = some s' → args[i]? = some x →
      Formed s' x
  argument_refill : ∀ {s s' : I} {c : String} {args : List Pattern} {i : Nat} {y : Pattern},
    Formed s (.apply c args) → frames.argument s c args i = some s' →
      dependent s c args i = false → Formed s' y → Formed s (.apply c (args.set i y))
  element_content : ∀ {s s' : I} {ct : CollType} {elems : List Pattern} {rest : Option String}
    {i : Nat} {x : Pattern}, Formed s (.collection ct elems rest) →
      frames.element s ct elems rest i = some s' → elems[i]? = some x → Formed s' x
  element_refill : ∀ {s s' : I} {ct : CollType} {elems : List Pattern} {rest : Option String}
    {i : Nat} {y : Pattern}, Formed s (.collection ct elems rest) →
      frames.element s ct elems rest i = some s' → Formed s' y →
      Formed s (.collection ct (elems.set i y) rest)
  port_content : ∀ {s : I} {opened : List String → I} {c : String} {args : List Pattern} {i : Nat}
    {b : Pattern} {n : Nat} {body : Pattern}, Formed s (.apply c args) →
      frames.port s c args i = some opened → args[i]? = some b → binderOf b = some (n, body) →
      ∃ avoid : List String, ∀ xs : List String, xs.length = n → xs.Nodup →
        (∀ name ∈ xs, name ∉ avoid) → Formed (opened xs) (openNames 0 xs body)
  port_refill : ∀ {s : I} {opened : List String → I} {c : String} {args : List Pattern} {i : Nat}
    {b : Pattern} {n : Nat} {body body' : Pattern} (avoid : List String),
      Formed s (.apply c args) → frames.port s c args i = some opened →
      args[i]? = some b → binderOf b = some (n, body) →
      (∀ xs : List String, xs.length = n → xs.Nodup → (∀ name ∈ xs, name ∉ avoid) →
        Formed (opened xs) (openNames 0 xs body')) →
      Formed s (.apply c (args.set i (withBody b body')))
  cut_content : ∀ {s s' : I} {ct : CollType} {elems : List Pattern} {rest : Option String}
    {unit : Option String} {part : List Pattern}, Formed s (.collection ct elems rest) →
      frames.group s ct elems rest = some (unit, s') → (∀ e ∈ part, e ∈ elems) →
      Formed s' (packPart ct unit part)
  cut_refill : ∀ {s s' : I} {ct : CollType} {elems : List Pattern} {rest : Option String}
    {unit : Option String} {pre post : List Pattern} {y : Pattern},
      Formed s (.collection ct elems rest) → frames.group s ct elems rest = some (unit, s') →
      (∀ e ∈ pre ++ post, e ∈ elems) → Formed s' y →
      Formed s (.collection ct (pre ++ splice ⟨ct, unit⟩ y ++ post) rest)

namespace Signature

variable (S : Signature I)

/-- **The formation-indexed carrier**: the terms formed at a sort. -/
abbrev Carrier (s : I) : Type := {p : Pattern // S.Formed s p}

/-- **A typed argument frame**: a declared, non-dependent argument position of a formed term, at
its hole's sort. -/
structure ArgumentFrame (s' s : I) where
  c : String
  args : List Pattern
  i : Nat
  formed : S.Formed s (.apply c args)
  declared : S.frames.argument s c args i = some s'
  independent : S.dependent s c args i = false

/-- **A typed element frame**: a declared element position of a formed collection, at its hole's
sort. -/
structure ElementFrame (s' s : I) where
  ct : CollType
  elems : List Pattern
  rest : Option String
  i : Nat
  formed : S.Formed s (.collection ct elems rest)
  declared : S.frames.element s ct elems rest i = some s'

variable {S}

/-- Refill an argument frame: the frame set's plugging, which keeps formation. -/
def ArgumentFrame.plug {s' s : I} (f : S.ArgumentFrame s' s) (y : S.Carrier s') : S.Carrier s :=
  ⟨.apply f.c (f.args.set f.i y.1), S.argument_refill f.formed f.declared f.independent y.2⟩

/-- Refill an element frame. -/
def ElementFrame.plug {s' s : I} (f : S.ElementFrame s' s) (y : S.Carrier s') : S.Carrier s :=
  ⟨.collection f.ct (f.elems.set f.i y.1) f.rest, S.element_refill f.formed f.declared y.2⟩

variable (S)

/-- **The typed frames of a signature** are its frame set's argument and element frames at formed
terms. -/
def typedFrames : TypedFrames.{u, 0, 0} S.Carrier where
  Frame s' s := S.ArgumentFrame s' s ⊕ S.ElementFrame s' s
  plug
    | .inl f, y => f.plug y
    | .inr f, y => f.plug y

/-- **Port congruence**: a law that reads the relation at the port's bodies, opened at every list
of distinct names outside a finite set, one name for each bound variable. -/
inductive PortLaw (R : SortedRel S.Carrier) : (s : I) → S.Carrier s → S.Carrier s → Prop
  | port {s : I} {opened : List String → I} {c : String} {args : List Pattern} {i : Nat}
      {b : Pattern} {n : Nat} {body body' : Pattern} (avoid : List String) (x y : S.Carrier s) :
      S.frames.port s c args i = some opened → args[i]? = some b → binderOf b = some (n, body) →
      x.1 = .apply c args → y.1 = .apply c (args.set i (withBody b body')) →
      (∀ xs : List String, xs.length = n → xs.Nodup → (∀ name ∈ xs, name ∉ avoid) →
        ∃ (u v : S.Carrier (opened xs)), u.1 = openNames 0 xs body ∧
          v.1 = openNames 0 xs body' ∧ R (opened xs) u v) →
      PortLaw R s x y

theorem PortLaw.mono {R R' : SortedRel S.Carrier} (le : R ≤ R') {s : I} {x y : S.Carrier s}
    (holds : PortLaw S R s x y) : PortLaw S R' s x y := by
  cases holds with
  | port avoid x y frame at' binder hx hy bodies =>
      refine .port avoid x y frame at' binder hx hy fun xs length nodup fresh => ?_
      obtain ⟨u, v, hu, hv, related⟩ := bodies xs length nodup fresh
      exact ⟨u, v, hu, hv, le _ _ _ related⟩

/-- **Dependent congruence**: a law that reads the relation at a dependent position's sort. The
refilled term is a formed term of the original sort, where the language's conversion rule puts
it. -/
inductive DependentLaw (R : SortedRel S.Carrier) : (s : I) → S.Carrier s → S.Carrier s → Prop
  | argument {s s' : I} {c : String} {args : List Pattern} {i : Nat} {a a' : Pattern}
      (x y : S.Carrier s) (u v : S.Carrier s') :
      S.frames.argument s c args i = some s' → S.dependent s c args i = true → args[i]? = some a →
      x.1 = .apply c args → y.1 = .apply c (args.set i a') → u.1 = a → v.1 = a' → R s' u v →
      DependentLaw R s x y

theorem DependentLaw.mono {R R' : SortedRel S.Carrier} (le : R ≤ R') {s : I} {x y : S.Carrier s}
    (holds : DependentLaw S R s x y) : DependentLaw S R' s x y := by
  cases holds with
  | argument x y u v frame dependent at' hx hy hu hv related =>
      exact .argument x y u v frame dependent at' hx hy hu hv (le _ _ _ related)

/-- **Cut congruence**: a law that reads the relation at a cut's part, at the part's sort. A cut of
a bag or a set selects its part by codes: each member stays, is consumed, or, in a set, is retained.
A cut of a vector is a segment. The contractum is merged back with the members that stay. -/
inductive CutLaw (R : SortedRel S.Carrier) : (s : I) → S.Carrier s → S.Carrier s → Prop
  | group {s s' : I} {ct : CollType} {elems : List Pattern} {rest : Option String}
      {unit : Option String} {codes : List Take} (x z : S.Carrier s) (u v : S.Carrier s') :
      S.frames.group s ct elems rest = some (unit, s') → ct ≠ .vec →
      Cut (ct == .hashSet) codes elems.length → x.1 = .collection ct elems rest →
      u.1 = packPart ct unit (partOf codes elems) →
      z.1 = .collection ct (splice ⟨ct, unit⟩ v.1 ++ restOf codes elems) rest → R s' u v →
      CutLaw R s x z
  | segment {s s' : I} {elems : List Pattern} {rest : Option String} {unit : Option String}
      {start len : Nat} (x z : S.Carrier s) (u v : S.Carrier s') :
      S.frames.group s .vec elems rest = some (unit, s') → Segment start len elems.length →
      x.1 = .collection .vec elems rest → u.1 = packPart .vec unit ((elems.drop start).take len) →
      z.1 = .collection .vec
        (elems.take start ++ splice ⟨.vec, unit⟩ v.1 ++ elems.drop (start + len)) rest →
      R s' u v → CutLaw R s x z

theorem CutLaw.mono {R R' : SortedRel S.Carrier} (le : R ≤ R') {s : I} {x y : S.Carrier s}
    (holds : CutLaw S R s x y) : CutLaw S R' s x y := by
  cases holds with
  | group x y u v frame notVec cut hx hu hz related =>
      exact .group x y u v frame notVec cut hx hu hz (le _ _ _ related)
  | segment x y u v frame segment hx hu hz related =>
      exact .segment x y u v frame segment hx hu hz (le _ _ _ related)

/-- **The fibred declaration of a signature** with laws at each sort: its typed frames, its laws,
and the congruences of its ports, its dependent positions and its cuts. -/
def declaration (laws : SortedRel S.Carrier →o SortedRel S.Carrier) :
    Declaration.{u, 0, 0} S.Carrier where
  frames := S.typedFrames
  laws :=
    { toFun := fun R s x y =>
        laws R s x y ∨ PortLaw S R s x y ∨ DependentLaw S R s x y ∨ CutLaw S R s x y
      monotone' := fun _ _ le _ _ _ holds =>
        holds.imp (fun law => laws.monotone le _ _ _ law)
          (Or.imp (fun port => PortLaw.mono S le port)
            (Or.imp (fun dep => DependentLaw.mono S le dep) (fun cut => CutLaw.mono S le cut))) }

theorem set_of_getElem? {α : Type} {l : List α} {i : Nat} {x : α} (h : l[i]? = some x) :
    l.set i x = l := by
  obtain ⟨bound, same⟩ := List.getElem?_eq_some_iff.mp h
  rw [← same]
  exact List.set_getElem_self bound

theorem mem_of_mem_partOf {α : Type} {e : α} :
    ∀ {codes : List Take} {xs : List α}, e ∈ partOf codes xs → e ∈ xs
  | k :: ks, x :: xs, member => by
      by_cases stay : k = .stay
      · simp only [partOf, stay, ite_true] at member
        exact List.mem_cons_of_mem _ (mem_of_mem_partOf member)
      · simp only [partOf, stay, ite_false] at member
        rcases List.mem_cons.mp member with rfl | member
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (mem_of_mem_partOf member)
  | [], _, member => by simp [partOf] at member
  | _ :: _, [], member => by simp [partOf] at member

theorem mem_of_mem_restOf {α : Type} {e : α} :
    ∀ {codes : List Take} {xs : List α}, e ∈ restOf codes xs → e ∈ xs
  | k :: ks, x :: xs, member => by
      by_cases consume : k = .consume
      · simp only [restOf, consume, ite_true] at member
        exact List.mem_cons_of_mem _ (mem_of_mem_restOf member)
      · simp only [restOf, consume, ite_false] at member
        rcases List.mem_cons.mp member with rfl | member
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (mem_of_mem_restOf member)
  | [], _, member => by simp [restOf] at member
  | _ :: _, [], member => by simp [restOf] at member

theorem mem_of_mem_segment_complement {α : Type} {e : α} {xs : List α} {start len : Nat}
    (member : e ∈ xs.take start ++ xs.drop (start + len)) : e ∈ xs := by
  rcases List.mem_append.mp member with inside | inside
  · exact List.mem_of_mem_take inside
  · exact List.mem_of_mem_drop inside

/-- **A framed step of root laws is a fibred conversion.** When the root contractions keep
formation and are laws of the declaration, every framed step from a formed term ends at a formed
term converted to the start. A step through a dependent position keeps formation when the language
puts a converted filler at the original sort, as a conversion rule does (`dependentRefill`).
Keeping an element of a set beside its contractum is a step of sets, not a congruence, so frame
sets with set elements are excluded here. A cut contracts its part at the part's sort, and is a
conversion by cut congruence (`CutLaw`). -/
theorem framed_conversion (laws : SortedRel S.Carrier →o SortedRel S.Carrier)
    {root : I → Pattern → Pattern → Prop}
    (rootFormed : ∀ {s : I} {r r' : Pattern}, root s r r' → S.Formed s r → S.Formed s r')
    (rootLaw : ∀ {s : I} {r r' : Pattern} (hr : S.Formed s r) (hr' : S.Formed s r'), root s r r' →
      laws (Conversion (S.declaration laws)) s ⟨r, hr⟩ ⟨r', hr'⟩)
    (dependentRefill : ∀ {s s' : I} {c : String} {args : List Pattern} {i : Nat} {a a' : Pattern}
      (_ : S.Formed s (.apply c args)) (ha : S.Formed s' a) (ha' : S.Formed s' a'),
      S.frames.argument s c args i = some s' → S.dependent s c args i = true → args[i]? = some a →
      Conversion (S.declaration laws) s' ⟨a, ha⟩ ⟨a', ha'⟩ → S.Formed s (.apply c (args.set i a')))
    (noSets : ∀ s elems rest i, S.frames.element s .hashSet elems rest i = none)
    {s : I} {a b : Pattern} (step : SortedFramed S.frames root s a b) (ha : S.Formed s a) :
    ∃ hb : S.Formed s b, Conversion (S.declaration laws) s ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction step with
  | root contracts =>
      exact ⟨rootFormed contracts ha, contains (D := S.declaration laws) (.inl (rootLaw _ _ contracts))⟩
  | @argument s s' c args i x y frame at' _ ih =>
      have hx := S.argument_content ha frame at'
      obtain ⟨hy, inner⟩ := ih hx
      cases dependence : S.dependent s c args i with
      | false =>
          let f : S.ArgumentFrame s' s := ⟨c, args, i, ha, frame, dependence⟩
          have moved := Mettapedia.Logic.Relation.Fibred.frame (D := S.declaration laws) (.inl f) inner
          have start : (f.plug ⟨x, hx⟩ : S.Carrier s) = ⟨.apply c args, ha⟩ :=
            Subtype.ext (by simp only [ArgumentFrame.plug, f, set_of_getElem? at'])
          refine ⟨(f.plug ⟨y, hy⟩).2, ?_⟩
          have moved' : Conversion (S.declaration laws) s (f.plug ⟨x, hx⟩) (f.plug ⟨y, hy⟩) := moved
          rw [start] at moved'
          exact moved'
      | true =>
          have hb := dependentRefill ha hx hy frame dependence at' inner
          exact ⟨hb, contains (D := S.declaration laws) (.inr (.inr (.inl
            (.argument ⟨_, ha⟩ ⟨_, hb⟩ ⟨x, hx⟩ ⟨y, hy⟩ frame dependence at' rfl rfl rfl rfl inner))))⟩
  | @port s opened c args i b n body body' avoid frame at' binder _ ih =>
      obtain ⟨avoid', formedBodies⟩ := S.port_content ha frame at' binder
      have bodies : ∀ xs : List String, xs.length = n → xs.Nodup →
          (∀ name ∈ xs, name ∉ avoid ++ avoid') →
          ∃ (hu : S.Formed (opened xs) (openNames 0 xs body))
            (hv : S.Formed (opened xs) (openNames 0 xs body')),
            Conversion (S.declaration laws) (opened xs) ⟨_, hu⟩ ⟨_, hv⟩ := by
        intro xs length nodup fresh
        have notAvoid : ∀ name ∈ xs, name ∉ avoid :=
          fun name member inside => fresh name member (List.mem_append_left _ inside)
        have notAvoid' : ∀ name ∈ xs, name ∉ avoid' :=
          fun name member inside => fresh name member (List.mem_append_right _ inside)
        obtain ⟨hv, related⟩ := ih xs length nodup notAvoid (formedBodies xs length nodup notAvoid')
        exact ⟨formedBodies xs length nodup notAvoid', hv, related⟩
      have hb : S.Formed s (.apply c (args.set i (withBody b body'))) :=
        S.port_refill (avoid ++ avoid') ha frame at' binder fun xs length nodup fresh => by
          obtain ⟨_, hv, _⟩ := bodies xs length nodup fresh
          exact hv
      refine ⟨hb, contains (D := S.declaration laws)
        (.inr (.inl (.port (avoid ++ avoid') ⟨_, ha⟩ ⟨_, hb⟩ frame at' binder rfl rfl
          fun xs length nodup fresh => ?_)))⟩
      obtain ⟨hu, hv, related⟩ := bodies xs length nodup fresh
      exact ⟨⟨_, hu⟩, ⟨_, hv⟩, rfl, rfl, related⟩
  | @element s s' ct elems rest i x y frame at' _ ih =>
      obtain ⟨hy, inner⟩ := ih (S.element_content ha frame at')
      let f : S.ElementFrame s' s := ⟨ct, elems, rest, i, ha, frame⟩
      have moved := Mettapedia.Logic.Relation.Fibred.frame (D := S.declaration laws) (.inr f) inner
      have start : (f.plug ⟨x, S.element_content ha frame at'⟩ : S.Carrier s) =
          ⟨.collection ct elems rest, ha⟩ :=
        Subtype.ext (by simp only [ElementFrame.plug, f, set_of_getElem? at'])
      refine ⟨(f.plug ⟨y, hy⟩).2, ?_⟩
      have moved' : Conversion (S.declaration laws) s (f.plug ⟨x, S.element_content ha frame at'⟩)
          (f.plug ⟨y, hy⟩) := moved
      rw [start] at moved'
      exact moved'
  | keep frame => rw [noSets] at frame; cases frame
  | @group s s' ct elems rest unit codes y frame notVec cut contracts =>
      have hu : S.Formed s' (packPart ct unit (partOf codes elems)) :=
        S.cut_content ha frame fun _ member => mem_of_mem_partOf member
      have hy := rootFormed contracts hu
      have hz := S.cut_refill (pre := []) (post := restOf codes elems) ha frame
        (fun _ member => mem_of_mem_restOf (by simpa using member)) hy
      exact ⟨hz, contains (D := S.declaration laws) (.inr (.inr (.inr
        (.group ⟨_, ha⟩ ⟨_, hz⟩ ⟨_, hu⟩ ⟨y, hy⟩ frame notVec cut rfl rfl rfl
          (contains (D := S.declaration laws) (.inl (rootLaw hu hy contracts)))))))⟩
  | @segment s s' elems rest unit start len y frame segment contracts =>
      have hu : S.Formed s' (packPart .vec unit ((elems.drop start).take len)) :=
        S.cut_content ha frame fun _ member => List.mem_of_mem_drop (List.mem_of_mem_take member)
      have hy := rootFormed contracts hu
      have hz := S.cut_refill (pre := elems.take start) (post := elems.drop (start + len)) ha frame
        (fun _ member => mem_of_mem_segment_complement member) hy
      exact ⟨hz, contains (D := S.declaration laws) (.inr (.inr (.inr
        (.segment ⟨_, ha⟩ ⟨_, hz⟩ ⟨_, hu⟩ ⟨y, hy⟩ frame segment rfl rfl rfl
          (contains (D := S.declaration laws) (.inl (rootLaw hu hy contracts)))))))⟩

end Signature

/-! ## Axiom audit -/

#print axioms Signature.framed_conversion

end Mettapedia.GSLT.LanguageDef.FormationFibred
