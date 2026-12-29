module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScopeSubstitution
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScopeOccurrences
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The seven introductions for selecting a field

Two walk an ordinary telescope, three walk a telescope with a
universe guard and two recover a selection from the applicable
record. Each reading is checked against the source in its own
binding context.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level)
open FieldIndices (Scope)
open Elimination (under)
open ConstructorLookup (pos first following)
open Mettapedia.Languages.Lean

namespace ProjectionInputs

open CodedDerivations
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open scoped UnseenValues
open Articles (name)
open UnseenValues (convert sortAt sameLevel)
open ConstructorLookup (eta)
open AppliedFamily (field)
open FieldLevels (sup)
open ContainerInstance (beneath)

def ordinarySites : List Nat := evaluated% (["PartHere", "PartAfter"].map names.idxOf)
def guardedSites : List Nat := evaluated% (["ProofHere", "ProofSkip", "ProofThrough"].map names.idxOf)
def selectionSites : List Nat := evaluated% (["StructureField", "EarlierFieldAt"].map names.idxOf)

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)}

noncomputable section

section
variable (τ : Parameter [] → Ty H V)

/-- The ordinal can also be a contextual unknown. -/
def projectAt (c : T B Γ name) (k i : T B Γ pos) (e : T B Γ expr) : T B Γ expr :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Field"), τ⟩, rfl⟩)
    (.cons c (.cons k (.cons i (.cons e .nil))))

def productAt (m l : T B Γ level) : T B Γ level :=
  .op (.inl ⟨.declared ⟨.inl (operation% "lean:imax"), τ⟩, rfl⟩) (.cons m (.cons l .nil))

def ordinaryAt (c : T B Γ name) (k : T B Γ pos) (e : T B Γ expr) (n i : T B Γ pos)
    (t a : T B Γ expr) : J B Γ :=
  ⟨⟨.inl (judgment% "part"), τ⟩,
    .cons c (.cons k (.cons e (.cons n (.cons i (.cons t (.cons a .nil))))))⟩

def guardedAt (c : T B Γ name) (k : T B Γ pos) (e : T B Γ expr) (n i : T B Γ pos)
    (t : T B Γ expr) (l : T B Γ level) (a : T B Γ expr) : J B Γ :=
  ⟨⟨.inl (judgment% "proofPart"), τ⟩,
    .cons c (.cons k (.cons e (.cons n (.cons i (.cons t (.cons l (.cons a .nil)))))))⟩

def selectionAt (s : T B Γ expr) (c : T B Γ name) (k : T B Γ pos)
    (e : T B Γ expr) (n : T B Γ pos) (b a : T B Γ expr) : J B Γ :=
  ⟨⟨.inl (judgment% "selectField"), τ⟩,
    .cons s (.cons c (.cons k (.cons e (.cons n (.cons b (.cons a .nil))))))⟩

def structureAt (s : T B Γ expr) (c : T B Γ name) (k : T B Γ pos)
    (w : T B Γ eta) (b t : T B Γ expr) : J B Γ :=
  ⟨⟨.inl (judgment% "structure"), τ⟩, .cons s (.cons c (.cons k (.cons w (.cons b (.cons t .nil)))))⟩

def earlierAt (s : T B Γ expr) (c : T B Γ name) (k : T B Γ pos)
    (b t : T B Γ expr) (l : T B Γ level) : J B Γ :=
  ⟨⟨.inl (judgment% "earlierRecord"), τ⟩, .cons s (.cons c (.cons k (.cons b (.cons t (.cons l .nil)))))⟩

end

abbrev project (c : T B Γ name) (k i : T B Γ pos) (e : T B Γ expr) := projectAt noSorts c k i e
abbrev guard (m l : T B Γ level) := sameLevel (productAt noSorts m l) (sup m l)
abbrev domain (a : T B Γ expr) (m : T B Γ level) := convert a a (sortAt noSorts m)
abbrev ordinary (c : T B Γ name) (k : T B Γ pos) (e : T B Γ expr)
    (n i : T B Γ pos) (t a : T B Γ expr) := ordinaryAt noSorts c k e n i t a
abbrev guarded (c : T B Γ name) (k : T B Γ pos) (e : T B Γ expr)
    (n i : T B Γ pos) (t : T B Γ expr) (l : T B Γ level) (a : T B Γ expr) :=
  guardedAt noSorts c k e n i t l a
abbrev selection (s : T B Γ expr) (c : T B Γ name) (k : T B Γ pos)
    (e : T B Γ expr) (n : T B Γ pos) (b a : T B Γ expr) := selectionAt noSorts s c k e n b a
abbrev record (s : T B Γ expr) (c : T B Γ name) (k : T B Γ pos)
    (w : T B Γ eta) (b t : T B Γ expr) := structureAt noSorts s c k w b t
abbrev earlier (s : T B Γ expr) (c : T B Γ name) (k : T B Γ pos)
    (b t : T B Γ expr) (l : T B Γ level) := earlierAt noSorts s c k b t l

abbrev rulesAt (is : List Nat) := part logicText.rules is
abbrev Rule (is : List Nat) := Reading (withRules logicText (rulesAt is))

def here : Rule ordinarySites :=
  let E := beneath (selection := rulesAt ordinarySites) [("C",[expr])] <|
    scope (names := [])
    [("c", name), ("k", pos), ("e", expr), ("n", pos), ("A", expr), ("C", .arrow expr expr)]
    [("C",1),("c",0),("k",0),("e",0),("n",0),("A",0),("C",0)]
  let c : T (unknowns E) [] name := .op (.inr (.mk (0 : Fin 6))) .nil
  let k : T (unknowns E) [] pos := .op (.inr (.mk (1 : Fin 6))) .nil
  let e : T (unknowns E) [] expr := .op (.inr (.mk (2 : Fin 6))) .nil
  let n : T (unknowns E) [] pos := .op (.inr (.mk (3 : Fin 6))) .nil
  let a : T (unknowns E) [] expr := .op (.inr (.mk (4 : Fin 6))) .nil
  let t {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (5 : Fin 6))) (.cons x .nil)
  .mk [] E ([],
    ordinary c k e n n (field a (t (.var .zero))) a)

def later : Rule ordinarySites :=
  let E := scope (names := [])
    [("c", name), ("k", pos), ("e", expr), ("n", pos), ("i", pos), ("A", expr), ("C", .arrow expr expr), ("U", expr)]
    [("C",1),("C",1),("c",0),("k",0),("e",0),("n",0),("i",0),("A",0),("C",0),("U",0)]
  let c : T (unknowns E) [] name := .op (.inr (.mk (0 : Fin 8))) .nil
  let k : T (unknowns E) [] pos := .op (.inr (.mk (1 : Fin 8))) .nil
  let e : T (unknowns E) [] expr := .op (.inr (.mk (2 : Fin 8))) .nil
  let n : T (unknowns E) [] pos := .op (.inr (.mk (3 : Fin 8))) .nil
  let i : T (unknowns E) [] pos := .op (.inr (.mk (4 : Fin 8))) .nil
  let a : T (unknowns E) [] expr := .op (.inr (.mk (5 : Fin 8))) .nil
  let t {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (6 : Fin 8))) (.cons x .nil)
  let u : T (unknowns E) [] expr := .op (.inr (.mk (7 : Fin 8))) .nil
  .mk [] E ([premise [] (ordinary c k e n (following i) (t (project c k i e)) u)],
    ordinary c k e n i (field a (t (.var .zero))) u)

def proofHere : Rule guardedSites :=
  let E := beneath (selection := rulesAt guardedSites) [("C",[expr])] <|
    scope (names := [])
    [("c", name), ("k", pos), ("e", expr), ("n", pos), ("A", expr), ("C", .arrow expr expr), ("l", level), ("m", level)]
    [("C",1),("c",0),("k",0),("e",0),("n",0),("A",0),("C",0),("l",0),("m",0)]
  let c : T (unknowns E) [] name := .op (.inr (.mk (0 : Fin 8))) .nil
  let k : T (unknowns E) [] pos := .op (.inr (.mk (1 : Fin 8))) .nil
  let e : T (unknowns E) [] expr := .op (.inr (.mk (2 : Fin 8))) .nil
  let n : T (unknowns E) [] pos := .op (.inr (.mk (3 : Fin 8))) .nil
  let a : T (unknowns E) [] expr := .op (.inr (.mk (4 : Fin 8))) .nil
  let t {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (5 : Fin 8))) (.cons x .nil)
  let l : T (unknowns E) [] level := .op (.inr (.mk (6 : Fin 8))) .nil
  let m : T (unknowns E) [] level := .op (.inr (.mk (7 : Fin 8))) .nil
  .mk [] E ([premise [] (domain a m),
    premise [] (guard m l)],
    guarded c k e n n (field a (t (.var .zero))) l a)

def skip : Rule guardedSites :=
  let E := scope (names := [])
    [("c", name), ("k", pos), ("e", expr), ("n", pos), ("i", pos), ("A", expr), ("C", expr), ("U", expr), ("l", level)]
  let c : T (unknowns E) [] name := .op (.inr (.mk (0 : Fin 9))) .nil
  let k : T (unknowns E) [] pos := .op (.inr (.mk (1 : Fin 9))) .nil
  let e : T (unknowns E) [] expr := .op (.inr (.mk (2 : Fin 9))) .nil
  let n : T (unknowns E) [] pos := .op (.inr (.mk (3 : Fin 9))) .nil
  let i : T (unknowns E) [] pos := .op (.inr (.mk (4 : Fin 9))) .nil
  let a : T (unknowns E) [] expr := .op (.inr (.mk (5 : Fin 9))) .nil
  let t {Ω} : T (unknowns E) Ω expr := .op (.inr (.mk (6 : Fin 9))) .nil
  let u : T (unknowns E) [] expr := .op (.inr (.mk (7 : Fin 9))) .nil
  let l : T (unknowns E) [] level := .op (.inr (.mk (8 : Fin 9))) .nil
  .mk [] E ([premise [] (guarded c k e n (following i) t l u)],
    guarded c k e n i (field a t) l u)

def through : Rule guardedSites :=
  let E := scope (names := [])
    [("c", name), ("k", pos), ("e", expr), ("n", pos), ("i", pos), ("A", expr), ("C", .arrow expr expr), ("U", expr), ("l", level), ("m", level)]
    [("C",1),("C",1),("c",0),("k",0),("e",0),("n",0),("i",0),("A",0),("C",0),("U",0),("l",0),("m",0)]
  let c : T (unknowns E) [] name := .op (.inr (.mk (0 : Fin 10))) .nil
  let k : T (unknowns E) [] pos := .op (.inr (.mk (1 : Fin 10))) .nil
  let e : T (unknowns E) [] expr := .op (.inr (.mk (2 : Fin 10))) .nil
  let n : T (unknowns E) [] pos := .op (.inr (.mk (3 : Fin 10))) .nil
  let i : T (unknowns E) [] pos := .op (.inr (.mk (4 : Fin 10))) .nil
  let a : T (unknowns E) [] expr := .op (.inr (.mk (5 : Fin 10))) .nil
  let t {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (6 : Fin 10))) (.cons x .nil)
  let u : T (unknowns E) [] expr := .op (.inr (.mk (7 : Fin 10))) .nil
  let l : T (unknowns E) [] level := .op (.inr (.mk (8 : Fin 10))) .nil
  let m : T (unknowns E) [] level := .op (.inr (.mk (9 : Fin 10))) .nil
  .mk [] E ([premise [] (domain a m),
    premise [] (guard m l),
    premise [] (guarded c k e n (following i) (t (project c k i e)) l u)],
    guarded c k e n i (field a (t (.var .zero))) l u)

def recordField : Rule selectionSites :=
  let E := scope (names := [])
    [("S", expr), ("c", name), ("k", pos), ("e", expr), ("n", pos), ("w", eta), ("b", expr), ("C", expr), ("A", expr)]
  let s : T (unknowns E) [] expr := .op (.inr (.mk (0 : Fin 9))) .nil
  let c : T (unknowns E) [] name := .op (.inr (.mk (1 : Fin 9))) .nil
  let k : T (unknowns E) [] pos := .op (.inr (.mk (2 : Fin 9))) .nil
  let e : T (unknowns E) [] expr := .op (.inr (.mk (3 : Fin 9))) .nil
  let n : T (unknowns E) [] pos := .op (.inr (.mk (4 : Fin 9))) .nil
  let w : T (unknowns E) [] eta := .op (.inr (.mk (5 : Fin 9))) .nil
  let b : T (unknowns E) [] expr := .op (.inr (.mk (6 : Fin 9))) .nil
  let t : T (unknowns E) [] expr := .op (.inr (.mk (7 : Fin 9))) .nil
  let a : T (unknowns E) [] expr := .op (.inr (.mk (8 : Fin 9))) .nil
  .mk [] E ([premise [] (record s c k w b t),
    premise [] (ordinary c k e n first t a)],
    selection s c k e n b a)

def earlierField : Rule selectionSites :=
  let E := scope (names := [])
    [("S", expr), ("c", name), ("k", pos), ("e", expr), ("n", pos), ("b", expr), ("C", expr), ("l", level), ("A", expr)]
  let s : T (unknowns E) [] expr := .op (.inr (.mk (0 : Fin 9))) .nil
  let c : T (unknowns E) [] name := .op (.inr (.mk (1 : Fin 9))) .nil
  let k : T (unknowns E) [] pos := .op (.inr (.mk (2 : Fin 9))) .nil
  let e : T (unknowns E) [] expr := .op (.inr (.mk (3 : Fin 9))) .nil
  let n : T (unknowns E) [] pos := .op (.inr (.mk (4 : Fin 9))) .nil
  let b : T (unknowns E) [] expr := .op (.inr (.mk (5 : Fin 9))) .nil
  let t : T (unknowns E) [] expr := .op (.inr (.mk (6 : Fin 9))) .nil
  let l : T (unknowns E) [] level := .op (.inr (.mk (7 : Fin 9))) .nil
  let a : T (unknowns E) [] expr := .op (.inr (.mk (8 : Fin 9))) .nil
  .mk [] E ([premise [] (earlier s c k b t l),
    premise [] (guarded c k e n first t l a)],
    selection s c k e n b a)

theorem ordinary_read :
    readings (withRules logicText (rulesAt ordinarySites)) = .ok [here, later] := by
  kernel_reflexivity

theorem guarded_read :
    readings (withRules logicText (rulesAt guardedSites)) = .ok [proofHere, skip, through] := by
  kernel_reflexivity

theorem selection_read :
    readings (withRules logicText (rulesAt selectionSites)) = .ok [recordField, earlierField] := by
  kernel_reflexivity

end

end ProjectionInputs
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
