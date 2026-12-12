module

public import Mettapedia.GSLT.LanguageDef.FormationFibred.SortedFrames

/-!
# The bridge for every formation-fibred signature

A formation-fibred signature determines two conversions, and they agree on formed terms.

**The extrinsic conversion** (`extrinsic`) lives on raw judgments, a pattern claimed at a sort.
* Its raw frames are the signature's argument and element positions, applicable to any
  judgment. A frame fits where it is declared at its sort with the hole's sort, is not dependent,
  and its term is formed, which the guard reads from the relation (`Fits`).
* Its laws are:
  - the formation instances, which relate a formed judgment to itself;
  - the language's raw laws;
  - port congruence and dependent congruence, each reading the relation (`RawPort`,
    `RawDependent`).

**The intrinsic conversion** is the signature's fibred declaration with the raw laws read on
formed terms (`induced`).

**One hypothesis carries the language** (`LawsSound`): a raw law whose premises relate formed
judgments of one sort relates formed judgments of one sort. For beta this is substitution. Every
other fact the bridge needs follows from the signature:
* formation is generated, by the formation instances;
* the guarded conversion is sound (`guarded_sound`);
* a related pair can be read back from the erased relation (`image_judgment`).

Then the guarded conversion of two formed judgments of one sort is their conversion at that sort
(`bridge`), and the formed raw judgments are exactly the formed terms (`formed_iff`).
-/

set_option autoImplicit false

@[expose] public section

namespace Mettapedia.GSLT.LanguageDef.FormationFibred

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.Control (binderOf withBody packPart)
open Mettapedia.GSLT.LanguageDef.NamedFreeContext (openNames)
open Mettapedia.OSLF.MeTTaIL.CollectionLaws (splice)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions
  (Take Cut Segment partOf restOf)
open Mettapedia.Logic.Relation.DeclaredConversion (Frames)
open Mettapedia.Logic.Relation.Fibred
open Mettapedia.Logic.Relation.Guarded (GuardedConversion Formed)

universe u

variable {I : Type u}

/-- **A raw frame**: an argument or an element position at a sort, applicable to any judgment. -/
inductive RawFrame (I : Type u)
  | argument (s : I) (c : String) (args : List Pattern) (i : Nat)
  | element (s : I) (ct : CollType) (elems : List Pattern) (rest : Option String) (i : Nat)

/-- Plug a raw judgment: the result is claimed at the frame's sort. -/
def RawFrame.plug : RawFrame I → I × Pattern → I × Pattern
  | .argument s c args i, (_, p) => (s, .apply c (args.set i p))
  | .element s ct elems rest i, (_, p) => (s, .collection ct (elems.set i p) rest)

/-- The raw frames of judgments. -/
def rawFrames (I : Type u) : Frames.{u, u} (I × Pattern) := ⟨RawFrame I, RawFrame.plug⟩

namespace Signature

variable (S : Signature I)

/-- **The guard of a raw frame**: declared at its sort with the hole's sort, not dependent, and
with its term formed. -/
def Fits (R : I × Pattern → I × Pattern → Prop) : RawFrame I → I × Pattern → Prop
  | .argument s c args i, (s', _) => S.frames.argument s c args i = some s' ∧
      S.dependent s c args i = false ∧ R (s, .apply c args) (s, .apply c args)
  | .element s ct elems rest i, (s', _) => S.frames.element s ct elems rest i = some s' ∧
      R (s, .collection ct elems rest) (s, .collection ct elems rest)

theorem Fits.mono {R R' : I × Pattern → I × Pattern → Prop} (le : R ≤ R') {g : RawFrame I}
    {a : I × Pattern} (fits : S.Fits R g a) : S.Fits R' g a := by
  rcases g with ⟨s, c, args, i⟩ | ⟨s, ct, elems, rest, i⟩ <;> rcases a with ⟨s', p⟩
  · exact ⟨fits.1, fits.2.1, le _ _ fits.2.2⟩
  · exact ⟨fits.1, le _ _ fits.2⟩

/-- **Raw port congruence**: the port's term is formed, and its bodies are related at every list
of distinct names outside a finite set, one name for each bound variable. -/
inductive RawPort (R : I × Pattern → I × Pattern → Prop) : I × Pattern → I × Pattern → Prop
  | port {s : I} {opened : List String → I} {c : String} {args : List Pattern} {i : Nat}
      {b : Pattern} {n : Nat} {body body' : Pattern} (avoid : List String) :
      S.frames.port s c args i = some opened → args[i]? = some b → binderOf b = some (n, body) →
      R (s, .apply c args) (s, .apply c args) →
      (∀ xs : List String, xs.length = n → xs.Nodup → (∀ name ∈ xs, name ∉ avoid) →
        R (opened xs, openNames 0 xs body) (opened xs, openNames 0 xs body')) →
      RawPort R (s, .apply c args) (s, .apply c (args.set i (withBody b body')))

/-- **Raw dependent congruence**: both terms are formed at the original sort, and the fillers are
related at the position's sort. -/
inductive RawDependent (R : I × Pattern → I × Pattern → Prop) : I × Pattern → I × Pattern → Prop
  | argument {s s' : I} {c : String} {args : List Pattern} {i : Nat} {a a' : Pattern} :
      S.frames.argument s c args i = some s' → S.dependent s c args i = true → args[i]? = some a →
      R (s', a) (s', a') → R (s, .apply c args) (s, .apply c args) →
      R (s, .apply c (args.set i a')) (s, .apply c (args.set i a')) →
      RawDependent R (s, .apply c args) (s, .apply c (args.set i a'))

/-- **Raw cut congruence**: the collection is formed, and its part is related at the part's sort to
the contractum merged back. -/
inductive RawCut (R : I × Pattern → I × Pattern → Prop) : I × Pattern → I × Pattern → Prop
  | group {s s' : I} {ct : CollType} {elems : List Pattern} {rest : Option String}
      {unit : Option String} {codes : List Take} {y : Pattern} :
      S.frames.group s ct elems rest = some (unit, s') → ct ≠ .vec →
      Cut (ct == .hashSet) codes elems.length →
      R (s, .collection ct elems rest) (s, .collection ct elems rest) →
      R (s', packPart ct unit (partOf codes elems)) (s', y) →
      RawCut R (s, .collection ct elems rest)
        (s, .collection ct (splice ⟨ct, unit⟩ y ++ restOf codes elems) rest)
  | segment {s s' : I} {elems : List Pattern} {rest : Option String} {unit : Option String}
      {start len : Nat} {y : Pattern} :
      S.frames.group s .vec elems rest = some (unit, s') → Segment start len elems.length →
      R (s, .collection .vec elems rest) (s, .collection .vec elems rest) →
      R (s', packPart .vec unit ((elems.drop start).take len)) (s', y) →
      RawCut R (s, .collection .vec elems rest)
        (s, .collection .vec (elems.take start ++ splice ⟨.vec, unit⟩ y ++ elems.drop (start + len))
          rest)

theorem RawCut.mono {R R' : I × Pattern → I × Pattern → Prop} (le : R ≤ R')
    {a b : I × Pattern} (holds : S.RawCut R a b) : S.RawCut R' a b := by
  cases holds with
  | group frame notVec cut formed related =>
      exact .group frame notVec cut (le _ _ formed) (le _ _ related)
  | segment frame segment formed related =>
      exact .segment frame segment (le _ _ formed) (le _ _ related)

theorem RawPort.mono {R R' : I × Pattern → I × Pattern → Prop} (le : R ≤ R')
    {a b : I × Pattern} (holds : S.RawPort R a b) : S.RawPort R' a b := by
  cases holds with
  | port avoid frame at' binder formed bodies =>
      exact .port avoid frame at' binder (le _ _ formed) fun xs length nodup fresh =>
        le _ _ (bodies xs length nodup fresh)

theorem RawDependent.mono {R R' : I × Pattern → I × Pattern → Prop} (le : R ≤ R')
    {a b : I × Pattern} (holds : S.RawDependent R a b) : S.RawDependent R' a b := by
  cases holds with
  | argument frame dependent at' related formed formed' =>
      exact .argument frame dependent at' (le _ _ related) (le _ _ formed) (le _ _ formed')

/-- **The extrinsic declaration of a signature** with raw laws `L`: its formation instances, `L`,
and port and dependent congruence, under its guarded raw frames. -/
def extrinsic (L : (I × Pattern → I × Pattern → Prop) →o (I × Pattern → I × Pattern → Prop)) :
    Mettapedia.Logic.Relation.Guarded.Declaration (rawFrames I) where
  laws :=
    { toFun := fun R a b => (a = b ∧ S.Formed a.1 a.2) ∨ L R a b ∨ S.RawPort R a b ∨
        S.RawDependent R a b ∨ S.RawCut R a b
      monotone' := fun _ _ le a b holds =>
        holds.imp id (Or.imp (fun law => L.monotone le a b law)
          (Or.imp (fun port => RawPort.mono S le port)
            (Or.imp (fun dep => RawDependent.mono S le dep) (fun cut => RawCut.mono S le cut)))) }
  fits :=
    { toFun := fun R => S.Fits R
      monotone' := fun _ _ le _ _ fits => Fits.mono S le fits }

/-- Two formed judgments of one sort. -/
def Sound (a b : I × Pattern) : Prop :=
  a.1 = b.1 ∧ S.Formed a.1 a.2 ∧ S.Formed b.1 b.2

/-- **The one hypothesis that carries the language**: a raw law whose premises relate formed
judgments of one sort relates formed judgments of one sort. -/
def LawsSound (L : (I × Pattern → I × Pattern → Prop) →o (I × Pattern → I × Pattern → Prop)) :
    Prop :=
  ∀ R : I × Pattern → I × Pattern → Prop, R ≤ S.Sound → L R ≤ S.Sound

variable {S}

/-- **The guarded conversion relates only formed judgments of one sort.** -/
theorem guarded_sound {L : (I × Pattern → I × Pattern → Prop) →o (I × Pattern → I × Pattern → Prop)}
    (sound : S.LawsSound L) {a b : I × Pattern} (related : GuardedConversion (S.extrinsic L) a b) :
    S.Sound a b := by
  refine Mettapedia.Logic.Relation.Guarded.least (D := S.extrinsic L) (R := S.Sound) ?_ ?_ ?_ ?_
    related
  · rintro a b ⟨same, formedA, formedB⟩
    exact ⟨same.symm, formedB, formedA⟩
  · rintro a b c ⟨same, formedA, _⟩ ⟨same', _, formedC⟩
    exact ⟨same.trans same', formedA, formedC⟩
  · intro a b holds
    rcases holds with ⟨rfl, formed⟩ | law | port | dep | cut
    · exact ⟨rfl, formed, formed⟩
    · exact sound S.Sound le_rfl a b law
    · cases port with
      | port avoid frame at' binder formed bodies =>
          refine ⟨rfl, formed.2.1,
            S.port_refill avoid formed.2.1 frame at' binder fun xs length nodup fresh => ?_⟩
          exact (bodies xs length nodup fresh).2.2
    · cases dep with
      | argument frame dependent at' related formed formed' =>
          exact ⟨rfl, formed.2.1, formed'.2.1⟩
    · cases cut with
      | group frame notVec cutCodes formed related =>
          exact ⟨rfl, formed.2.1, S.cut_refill (pre := []) formed.2.1 frame
            (fun _ member => mem_of_mem_restOf (by simpa using member)) related.2.2⟩
      | segment frame segment formed related =>
          exact ⟨rfl, formed.2.1, S.cut_refill formed.2.1 frame
            (fun _ member => mem_of_mem_segment_complement member) related.2.2⟩
  · intro g a b fitsA fitsB related
    rcases a with ⟨sa, p⟩
    rcases b with ⟨sb, q⟩
    rcases g with ⟨s, c, args, i⟩ | ⟨s, ct, elems, rest, i⟩
    · obtain ⟨declared, independent, formed⟩ := fitsA
      exact ⟨rfl, S.argument_refill formed.2.1 declared independent related.2.1,
        S.argument_refill formed.2.1 (related.1 ▸ declared) independent related.2.2⟩
    · obtain ⟨declared, formed⟩ := fitsA
      exact ⟨rfl, S.element_refill formed.2.1 declared related.2.1,
        S.element_refill formed.2.1 (related.1 ▸ declared) related.2.2⟩

/-! ## The intrinsic side -/

variable (S)

/-- Erase a formed term to its raw judgment. -/
def erase (s : I) (x : S.Carrier s) : I × Pattern := (s, x.1)

/-- **The raw laws, read on formed terms.** -/
def induced (L : (I × Pattern → I × Pattern → Prop) →o (I × Pattern → I × Pattern → Prop)) :
    SortedRel S.Carrier →o SortedRel S.Carrier where
  toFun R s x y := L (image S.erase R) (s, x.1) (s, y.1)
  monotone' := fun _ _ le _ _ _ holds => L.monotone (image_mono S.erase le) _ _ holds

variable {S}

theorem erase_injective : Function.Injective (fun p : (s : I) × S.Carrier s => S.erase p.1 p.2) := by
  rintro ⟨_, _, hx⟩ ⟨_, _, hy⟩ same
  simp only [erase, Prod.mk.injEq] at same
  obtain ⟨rfl, rfl⟩ := same
  rfl

/-- **Reading a related pair back from the erased relation.** -/
theorem image_judgment {R : SortedRel S.Carrier} {s : I} {p q : Pattern}
    (h : image S.erase R (s, p) (s, q)) :
    ∃ (x y : S.Carrier s), x.1 = p ∧ y.1 = q ∧ R s x y := by
  obtain ⟨t, x, y, hx, hy, r⟩ := h
  simp only [erase, Prod.mk.injEq] at hx hy
  obtain ⟨rfl, rfl⟩ := hx
  obtain ⟨-, rfl⟩ := hy
  exact ⟨x, y, rfl, rfl, r⟩

theorem formed_of_image {L : (I × Pattern → I × Pattern → Prop) →o (I × Pattern → I × Pattern → Prop)}
    (sound : S.LawsSound L) {R : SortedRel S.Carrier}
    (le : image S.erase R ≤ GuardedConversion (S.extrinsic L)) {a b : I × Pattern}
    (h : image S.erase R a b) : S.Sound a b :=
  guarded_sound sound (le _ _ h)

/-- **Every formation-fibred signature's extrinsic declaration is an erasure of its intrinsic
one.** -/
def erasure {L : (I × Pattern → I × Pattern → Prop) →o (I × Pattern → I × Pattern → Prop)}
    (sound : S.LawsSound L) : Erasure (S.extrinsic L) (S.declaration (S.induced L)) where
  erase := S.erase
  injective := erase_injective
  formed s x := Mettapedia.Logic.Relation.Guarded.contains (D := S.extrinsic L) (.inl ⟨rfl, x.2⟩)
  lawLift := by
    intro s x y holds
    rcases holds with law | port | dep | cut
    · exact .inr (.inl (L.monotone (image_restrict_le S.erase _) _ _ law))
    · cases port with
      | port avoid x y frame at' binder hx hy bodies =>
          refine .inr (.inr (.inl ?_))
          change S.RawPort _ (s, x.1) (s, y.1)
          rw [hx, hy]
          refine .port avoid frame at' binder ?_ fun xs length nodup fresh => ?_
          · rw [← hx]
            exact Mettapedia.Logic.Relation.Guarded.contains (D := S.extrinsic L) (.inl ⟨rfl, x.2⟩)
          · obtain ⟨u, v, hu, hv, related⟩ := bodies xs length nodup fresh
            rw [← hu, ← hv]
            exact related
    · cases dep with
      | argument x y u v frame dependent at' hx hy hu hv related =>
          refine .inr (.inr (.inr (.inl ?_)))
          change S.RawDependent _ (s, x.1) (s, y.1)
          rw [hx, hy]
          refine .argument frame dependent at' ?_ ?_ ?_
          · rw [← hu, ← hv]
            exact related
          · rw [← hx]
            exact Mettapedia.Logic.Relation.Guarded.contains (D := S.extrinsic L) (.inl ⟨rfl, x.2⟩)
          · rw [← hy]
            exact Mettapedia.Logic.Relation.Guarded.contains (D := S.extrinsic L) (.inl ⟨rfl, y.2⟩)
    · cases cut with
      | group x y u v frame notVec cutCodes hx hu hz related =>
          refine .inr (.inr (.inr (.inr ?_)))
          change S.RawCut _ (s, x.1) (s, y.1)
          rw [hx, hz]
          refine .group frame notVec cutCodes ?_ ?_
          · rw [← hx]
            exact Mettapedia.Logic.Relation.Guarded.contains (D := S.extrinsic L) (.inl ⟨rfl, x.2⟩)
          · rw [← hu]
            exact related
      | segment x y u v frame segment hx hu hz related =>
          refine .inr (.inr (.inr (.inr ?_)))
          change S.RawCut _ (s, x.1) (s, y.1)
          rw [hx, hz]
          refine .segment frame segment ?_ ?_
          · rw [← hx]
            exact Mettapedia.Logic.Relation.Guarded.contains (D := S.extrinsic L) (.inl ⟨rfl, x.2⟩)
          · rw [← hu]
            exact related
  frameLift := by
    intro s' s f
    rcases f with f | f
    · refine ⟨.argument s f.c f.args f.i, fun y => ⟨⟨f.declared, f.independent, ?_⟩, rfl⟩⟩
      exact Mettapedia.Logic.Relation.Guarded.contains (D := S.extrinsic L) (.inl ⟨rfl, f.formed⟩)
    · refine ⟨.element s f.ct f.elems f.rest f.i, fun y => ⟨⟨f.declared, ?_⟩, rfl⟩⟩
      exact Mettapedia.Logic.Relation.Guarded.contains (D := S.extrinsic L) (.inl ⟨rfl, f.formed⟩)
  lawErase := by
    intro R le a b holds
    rcases holds with ⟨rfl, formed⟩ | law | port | dep | cut
    · exact ⟨a.1, ⟨a.2, formed⟩, ⟨a.2, formed⟩, rfl, rfl, .inr rfl⟩
    · obtain ⟨same, formedA, formedB⟩ := sound _ (fun _ _ h => formed_of_image sound le h) a b law
      rcases a with ⟨s, p⟩
      rcases b with ⟨t, q⟩
      simp only at same formedA formedB
      subst same
      exact ⟨s, ⟨p, formedA⟩, ⟨q, formedB⟩, rfl, rfl, .inl (.inl law)⟩
    · cases port with
      | @port s opened c args i b n body body' avoid frame at' binder formed bodies =>
          have formedA := (formed_of_image sound le formed).2.1
          have formedB : S.Formed s (.apply c (args.set i (withBody b body'))) :=
            S.port_refill avoid formedA frame at' binder fun xs length nodup fresh =>
              (formed_of_image sound le (bodies xs length nodup fresh)).2.2
          refine ⟨s, ⟨_, formedA⟩, ⟨_, formedB⟩, rfl, rfl,
            .inl (.inr (.inl (.port avoid _ _ frame at' binder rfl rfl
              fun xs length nodup fresh => ?_)))⟩
          exact image_judgment (bodies xs length nodup fresh)
    · cases dep with
      | @argument s s' c args i a a' frame dependent at' related formed formed' =>
          obtain ⟨u, v, hu, hv, r⟩ := image_judgment related
          refine ⟨s, ⟨_, (formed_of_image sound le formed).2.1⟩,
            ⟨_, (formed_of_image sound le formed').2.1⟩, rfl, rfl,
            .inl (.inr (.inr (.inl (.argument _ _ u v frame dependent at' rfl rfl hu hv r))))⟩
    · cases cut with
      | @group s s' ct elems rest unit codes y frame notVec cutCodes formed related =>
          have formedA := (formed_of_image sound le formed).2.1
          obtain ⟨u, v, hu, hv, r⟩ := image_judgment related
          have formedB : S.Formed s (.collection ct (splice ⟨ct, unit⟩ y ++ restOf codes elems) rest) :=
            S.cut_refill (pre := []) formedA frame
              (fun _ member => mem_of_mem_restOf (by simpa using member)) (hv ▸ v.2)
          exact ⟨s, ⟨_, formedA⟩, ⟨_, formedB⟩, rfl, rfl,
            .inl (.inr (.inr (.inr (.group _ _ u v frame notVec cutCodes rfl hu (by rw [hv]) r))))⟩
      | @segment s s' elems rest unit start len y frame segment formed related =>
          have formedA := (formed_of_image sound le formed).2.1
          obtain ⟨u, v, hu, hv, r⟩ := image_judgment related
          have formedB : S.Formed s (.collection .vec
              (elems.take start ++ splice ⟨.vec, unit⟩ y ++ elems.drop (start + len)) rest) :=
            S.cut_refill formedA frame (fun _ member => mem_of_mem_segment_complement member)
              (hv ▸ v.2)
          exact ⟨s, ⟨_, formedA⟩, ⟨_, formedB⟩, rfl, rfl,
            .inl (.inr (.inr (.inr (.segment _ _ u v frame segment rfl hu (by rw [hv]) r))))⟩
  frameErase := by
    intro R le g s a b fitsA _ _
    rcases g with ⟨s0, c, args, i⟩ | ⟨s0, ct, elems, rest, i⟩
    · obtain ⟨declared, independent, formed⟩ := fitsA
      exact ⟨s0, .inl ⟨c, args, i, (formed_of_image sound le formed).2.1, declared, independent⟩,
        rfl, rfl⟩
    · obtain ⟨declared, formed⟩ := fitsA
      exact ⟨s0, .inr ⟨ct, elems, rest, i, (formed_of_image sound le formed).2.1, declared⟩,
        rfl, rfl⟩

/-- **The bridge for every formation-fibred signature**: the guarded conversion of two formed
judgments of one sort is their conversion at that sort. -/
theorem bridge {L : (I × Pattern → I × Pattern → Prop) →o (I × Pattern → I × Pattern → Prop)}
    (sound : S.LawsSound L) {s : I} {x y : S.Carrier s} :
    GuardedConversion (S.extrinsic L) (s, x.1) (s, y.1) ↔
      Conversion (S.declaration (S.induced L)) s x y :=
  (erasure sound).bridge (i := s) (a := x) (b := y)

/-- **Formation is the carrier**: a raw judgment is formed in the guarded conversion exactly when
its pattern is formed at its sort. -/
theorem formed_iff {L : (I × Pattern → I × Pattern → Prop) →o (I × Pattern → I × Pattern → Prop)}
    (sound : S.LawsSound L) {a : I × Pattern} :
    Mettapedia.Logic.Relation.Guarded.Formed (S.extrinsic L) a ↔ S.Formed a.1 a.2 :=
  ⟨fun formed => (guarded_sound sound formed).2.1,
    fun formed => Mettapedia.Logic.Relation.Guarded.contains (D := S.extrinsic L) (.inl ⟨rfl, formed⟩)⟩

end Signature

/-! ## Axiom audit -/

#print axioms Signature.guarded_sound
#print axioms Signature.bridge
#print axioms Signature.formed_iff

end Mettapedia.GSLT.LanguageDef.FormationFibred
