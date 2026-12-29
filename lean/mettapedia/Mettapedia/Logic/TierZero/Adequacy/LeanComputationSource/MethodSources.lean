module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EquationRendering
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The seven ways through the constructor table

The two constructor entries bind a method locally. They differ in
how the constructor of a restored nested family is obtained. End
queries ask either for the recursor type or a constructor equation.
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
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts unit empty)
open CodedDerivations FamilyFormation
open ParametricSource (objects)
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open UnseenValues (expr level sameLevel sameLevelAt zeroAt)
open scoped UnseenValues
open Ordinary (From from_iff)
open EquationPermission (elimination large small unbounded withK inferred)
open ConstructorLookup (seqTy eta)
open Lean4Lean (VLevel)
open Mettapedia.Languages.Lean.Spec

namespace MethodSources

open Elimination (under family markedAt)
open AppliedFamily (appAt field)
open UnseenValues (head sortAt)
open InductiveAdmission (abstractHead memberAt typeOfAt firstAt goal)
open ContainerInstance (beneath)
open DeclaredFeatures (recTy)
open ConstructorLookup (pos first following ctor done stop marker)
open ConstructorFormation (repeatAt entryAt closeAt endAt repeats)
open RepeatedRows (row rowAt)
open CopiedConstructors (nameAt nextAt)
open RecursorFacts (fresh motive method)
open FieldIndices.Scope (lam)

def sites : List Nat := evaluated%
  (["MethodsConstructor","MethodsComplete","MethodsStructure","MethodsType","MethodsRule",
     "MethodsRepeats","MethodsRepeated"].map names.idxOf)

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)}

noncomputable section

def ruleOfAt (τ : Parameter [] → Ty H V) (c : T B Γ head) : T B Γ goal :=
  .op (.inl ⟨.declared ⟨.inl (operation% "RuleOf"),τ⟩,rfl⟩) (.cons c .nil)

def askAt (τ : Parameter [] → Ty H V)
    (h : T B Γ head) (k i : T B Γ pos) (r : T B Γ recTy)
    (p s : T B (head :: Γ) expr) (b : T B (head :: Γ) seqTy)
    (d : T B Γ seqTy) (g : T B Γ goal) (l v y : T B Γ expr) : J B Γ :=
  ⟨⟨.inl (judgment% "methods"),τ⟩, .cons h (.cons k (.cons i (.cons r
    (.cons (abstractHead p) (.cons (abstractHead s) (.cons (abstractHead b)
      (.cons d (.cons g (.cons l (.cons v (.cons y .nil)))))))))))⟩

abbrev ask (h : T B Γ head) (k i : T B Γ pos) (r : T B Γ recTy)
    (p s : T B (head :: Γ) expr) (b : T B (head :: Γ) seqTy)
    (d : T B Γ seqTy) (g : T B Γ goal) (l v y : T B Γ expr) :=
  askAt noSorts h k i r p s b d g l v y

abbrev sourceRules : List (Scheme H ParametricDecode.Rule) := part logicText.rules sites
abbrev Rule := Reading (withRules logicText sourceRules)

def ordinary : Rule :=
  let E := beneath (selection := sourceRules) [("s",[head]),("C",[head]),("B",[head])] <|
    scope (names := []) [("h",head),("k",pos),("i",pos),("r",recTy),
      ("p",.arrow head expr),("s",.arrow head expr),("C",.arrow head expr),("D",expr),
      ("N",expr),("B",.arrow head seqTy),("H",seqTy),("G",goal),
      ("L",.arrow expr expr),("R",.arrow expr expr),("Y",.arrow expr expr)]
    [("C",1),("p",1),("C",1),("p",1),("p",1),("s",1),("B",1),
      ("L",1),("R",1),("Y",1),("p",1),("s",1),("C",1),("B",1),
      ("L",1),("R",1),("Y",1),("h",0),("k",0),("i",0),("r",0),
      ("p",0),("s",0),("C",0),("D",0),("N",0),("B",0),("H",0),
      ("G",0),("L",0),("R",0),("Y",0)]
  let h {Ω} : T (unknowns E) Ω head := .op (.inr (.mk (0 : Fin 15))) .nil
  let k {Ω} : T (unknowns E) Ω pos := .op (.inr (.mk (1 : Fin 15))) .nil
  let i {Ω} : T (unknowns E) Ω pos := .op (.inr (.mk (2 : Fin 15))) .nil
  let r {Ω} : T (unknowns E) Ω recTy := .op (.inr (.mk (3 : Fin 15))) .nil
  let p {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (4 : Fin 15))) (.cons x .nil)
  let s {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (5 : Fin 15))) (.cons x .nil)
  let f {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (6 : Fin 15))) (.cons x .nil)
  let w {Ω} : T (unknowns E) Ω expr := .op (.inr (.mk (7 : Fin 15))) .nil
  let n : T (unknowns E) [] expr := .op (.inr (.mk (8 : Fin 15))) .nil
  let b {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω seqTy :=
    .op (.inr (.mk (9 : Fin 15))) (.cons x .nil)
  let d {Ω} : T (unknowns E) Ω seqTy := .op (.inr (.mk (10 : Fin 15))) .nil
  let g {Ω} : T (unknowns E) Ω goal := .op (.inr (.mk (11 : Fin 15))) .nil
  let l {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (12 : Fin 15))) (.cons x .nil)
  let v {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (13 : Fin 15))) (.cons x .nil)
  let y {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (14 : Fin 15))) (.cons x .nil)
  .mk [] E ([premise [] (fresh (memberAt noSorts h k)),
    premise [] (MinorInputs.ask r (memberAt noSorts h k) (f (.var .zero)) w (p (nameAt noSorts h k i))
      (.var .zero) n),
    .claim ⟨[expr],[method (nameAt noSorts h k i) (f (.var .zero)) w (p (nameAt noSorts h k i)) (.var .zero)],
      ask h k (following i) r (p (.var .zero)) (appAt noSorts (s (.var .zero)) (.var (.succ .zero)))
        (b (.var .zero)) d g (l (.var .zero)) (v (.var .zero)) (y (.var .zero))⟩],
    ask h k i r (p (.var .zero)) (s (.var .zero)) (ctor (f (.var .zero)) (b (.var .zero))) (ctor w d) g
      (lam n (l (.var .zero))) (lam n (v (.var .zero))) (field n (y (.var .zero))))

def nextFamily : Rule :=
  let E := beneath (selection := sourceRules) [("p",[head]),("s",[head]),("B",[head])] <|
    scope (names := []) [("h",head),("k",pos),("i",pos),("r",recTy),
      ("p",.arrow head expr),("s",.arrow head expr),("B",.arrow head seqTy),("H",seqTy),
      ("G",goal),("L",expr),("R",expr),("Y",expr)]
    [("p",1),("s",1),("B",1),("p",1),("s",1),("B",1),("h",0),
      ("k",0),("i",0),("r",0),("p",0),("s",0),("B",0),("H",0),
      ("G",0),("L",0),("R",0),("Y",0)]
  let h : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 12))) .nil
  let k : T (unknowns E) [] pos := .op (.inr (.mk (1 : Fin 12))) .nil
  let i : T (unknowns E) [] pos := .op (.inr (.mk (2 : Fin 12))) .nil
  let r : T (unknowns E) [] recTy := .op (.inr (.mk (3 : Fin 12))) .nil
  let p {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (4 : Fin 12))) (.cons x .nil)
  let s {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (5 : Fin 12))) (.cons x .nil)
  let b {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω seqTy :=
    .op (.inr (.mk (6 : Fin 12))) (.cons x .nil)
  let d : T (unknowns E) [] seqTy := .op (.inr (.mk (7 : Fin 12))) .nil
  let g : T (unknowns E) [] goal := .op (.inr (.mk (8 : Fin 12))) .nil
  let l : T (unknowns E) [] expr := .op (.inr (.mk (9 : Fin 12))) .nil
  let v : T (unknowns E) [] expr := .op (.inr (.mk (10 : Fin 12))) .nil
  let y : T (unknowns E) [] expr := .op (.inr (.mk (11 : Fin 12))) .nil
  .mk [] E ([premise [] (ask h (following k) first r (p (.var .zero)) (s (.var .zero))
      (b (.var .zero)) d g l v y)],
    ask h k i r (p (.var .zero)) (s (.var .zero)) (stop (b (.var .zero))) (stop d) g l v y)

def record : Rule :=
  let E := beneath (selection := sourceRules) [("p",[head]),("s",[head]),("F",[head]),("C",[head]),
      ("B",[head])] <|
    scope (names := []) [("h",head),("k",pos),("r",recTy),("p",.arrow head expr),
      ("s",.arrow head expr),("w",eta),("n",level),("F",.arrow head expr),
      ("S",expr),("P",expr),("C",.arrow head expr),("D",expr),
      ("B",.arrow head seqTy),("H",seqTy),("G",goal),("L",expr),
      ("R",expr),("Y",expr)]
    [("F",1),("p",1),("s",1),("C",1),("B",1),("p",1),("s",1),
      ("C",1),("B",1),("h",0),("k",0),("r",0),("p",0),("s",0),
      ("w",0),("n",0),("F",0),("S",0),("P",0),("C",0),("D",0),
      ("B",0),("H",0),("G",0),("L",0),("R",0),("Y",0)]
  let h : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 18))) .nil
  let k : T (unknowns E) [] pos := .op (.inr (.mk (1 : Fin 18))) .nil
  let r : T (unknowns E) [] recTy := .op (.inr (.mk (2 : Fin 18))) .nil
  let p {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (3 : Fin 18))) (.cons x .nil)
  let s {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (4 : Fin 18))) (.cons x .nil)
  let w {Ω} : T (unknowns E) Ω eta := .op (.inr (.mk (5 : Fin 18))) .nil
  let n : T (unknowns E) [] level := .op (.inr (.mk (6 : Fin 18))) .nil
  let f {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (7 : Fin 18))) (.cons x .nil)
  let witness : T (unknowns E) [] expr := .op (.inr (.mk (8 : Fin 18))) .nil
  let q : T (unknowns E) [] expr := .op (.inr (.mk (9 : Fin 18))) .nil
  let c {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (10 : Fin 18))) (.cons x .nil)
  let t : T (unknowns E) [] expr := .op (.inr (.mk (11 : Fin 18))) .nil
  let b {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω seqTy :=
    .op (.inr (.mk (12 : Fin 18))) (.cons x .nil)
  let d : T (unknowns E) [] seqTy := .op (.inr (.mk (13 : Fin 18))) .nil
  let g : T (unknowns E) [] goal := .op (.inr (.mk (14 : Fin 18))) .nil
  let l : T (unknowns E) [] expr := .op (.inr (.mk (15 : Fin 18))) .nil
  let v : T (unknowns E) [] expr := .op (.inr (.mk (16 : Fin 18))) .nil
  let y : T (unknowns E) [] expr := .op (.inr (.mk (17 : Fin 18))) .nil
  .mk [] E ([premise [] (DeclaredFeatures.askAt noSorts w r),
    premise [] (motive (memberAt noSorts h k) (sortAt noSorts n) (f (.var .zero)) witness q),
    premise [] (ask h k first r (p (.var .zero)) (s (.var .zero))
      (ctor (c (.var .zero)) (stop (b (.var .zero)))) (ctor t (stop d)) g l v y)],
    ask h k first r (p (.var .zero)) (s (.var .zero))
      (marker w (ctor (c (.var .zero)) (stop (b (.var .zero))))) (marker w (ctor t (stop d))) g l v y)

def typeGoal : Rule :=
  let E := beneath (selection := sourceRules) [("p",[head]),("F",[head])] <|
    scope (names := []) [("h",head),("k",pos),("i",pos),("r",recTy),
      ("p",.arrow head expr),("s",.arrow head expr),("d",head),("T",expr),
      ("F",.arrow head expr),("S",expr),("P",expr),("Y",expr)]
    [("F",1),("p",1),("s",1),("s",1),("s",1),("h",0),("k",0),
      ("i",0),("r",0),("p",0),("s",0),("d",0),("T",0),("F",0),
      ("S",0),("P",0),("Y",0)]
  let h : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 12))) .nil
  let k : T (unknowns E) [] pos := .op (.inr (.mk (1 : Fin 12))) .nil
  let i : T (unknowns E) [] pos := .op (.inr (.mk (2 : Fin 12))) .nil
  let r : T (unknowns E) [] recTy := .op (.inr (.mk (3 : Fin 12))) .nil
  let p {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (4 : Fin 12))) (.cons x .nil)
  let s {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (5 : Fin 12))) (.cons x .nil)
  let d : T (unknowns E) [] head := .op (.inr (.mk (6 : Fin 12))) .nil
  let t : T (unknowns E) [] expr := .op (.inr (.mk (7 : Fin 12))) .nil
  let f {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (8 : Fin 12))) (.cons x .nil)
  let w : T (unknowns E) [] expr := .op (.inr (.mk (9 : Fin 12))) .nil
  let q : T (unknowns E) [] expr := .op (.inr (.mk (10 : Fin 12))) .nil
  let y : T (unknowns E) [] expr := .op (.inr (.mk (11 : Fin 12))) .nil
  .mk [] E ([premise [] (motive d t (f (.var .zero)) w q),
    premise [] (MotiveTelescope.ask t w q (.var .zero) y)],
    ask h k i r (p (.var .zero)) (s (.var .zero)) done done (typeOfAt noSorts d) (s d) (s d) y)

def ruleGoal : Rule :=
  let E := beneath (selection := sourceRules) [("p",[head]),("s",[head]),("C",[head])] <|
    scope (names := []) [("h",head),("k",pos),("i",pos),("r",recTy),
      ("p",.arrow head expr),("s",.arrow head expr),("c",head),("C",.arrow head expr),
      ("D",expr),("b",expr),("z",expr),("L",expr),
      ("R",expr),("Y",expr)]
    [("C",1),("s",1),("C",1),("p",1),("s",1),("h",0),("k",0),
      ("i",0),("r",0),("p",0),("s",0),("c",0),("C",0),("D",0),
      ("b",0),("z",0),("L",0),("R",0),("Y",0)]
  let h : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 14))) .nil
  let k : T (unknowns E) [] pos := .op (.inr (.mk (1 : Fin 14))) .nil
  let i : T (unknowns E) [] pos := .op (.inr (.mk (2 : Fin 14))) .nil
  let r : T (unknowns E) [] recTy := .op (.inr (.mk (3 : Fin 14))) .nil
  let p {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (4 : Fin 14))) (.cons x .nil)
  let s {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (5 : Fin 14))) (.cons x .nil)
  let c : T (unknowns E) [] head := .op (.inr (.mk (6 : Fin 14))) .nil
  let f {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (7 : Fin 14))) (.cons x .nil)
  let w : T (unknowns E) [] expr := .op (.inr (.mk (8 : Fin 14))) .nil
  let b : T (unknowns E) [] expr := .op (.inr (.mk (9 : Fin 14))) .nil
  let z : T (unknowns E) [] expr := .op (.inr (.mk (10 : Fin 14))) .nil
  let l : T (unknowns E) [] expr := .op (.inr (.mk (11 : Fin 14))) .nil
  let v : T (unknowns E) [] expr := .op (.inr (.mk (12 : Fin 14))) .nil
  let y : T (unknowns E) [] expr := .op (.inr (.mk (13 : Fin 14))) .nil
  .mk [] E ([premise [] (method c (f (.var .zero)) w b z),
    premise [] (EquationInputs.ask (s (.var .zero)) (f (.var .zero)) w b z (.var .zero) l v y)],
    ask h k i r (p (.var .zero)) (s (.var .zero)) done done (ruleOfAt noSorts c) l v y)

def repeatGroup : Rule :=
  let E := beneath (selection := sourceRules) [("p",[head]),("s",[head]),("B",[head])] <|
    scope (names := []) [("h",head),("k",pos),("i",pos),("r",recTy),
      ("p",.arrow head expr),("s",.arrow head expr),("B",.arrow head seqTy),("H",seqTy),
      ("G",goal),("L",expr),("R",expr),("Y",expr)]
    [("p",1),("s",1),("B",1),("p",1),("s",1),("B",1),("h",0),
      ("k",0),("i",0),("r",0),("p",0),("s",0),("B",0),("H",0),
      ("G",0),("L",0),("R",0),("Y",0)]
  let h : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 12))) .nil
  let k : T (unknowns E) [] pos := .op (.inr (.mk (1 : Fin 12))) .nil
  let i : T (unknowns E) [] pos := .op (.inr (.mk (2 : Fin 12))) .nil
  let r : T (unknowns E) [] recTy := .op (.inr (.mk (3 : Fin 12))) .nil
  let p {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (4 : Fin 12))) (.cons x .nil)
  let s {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (5 : Fin 12))) (.cons x .nil)
  let b {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω seqTy :=
    .op (.inr (.mk (6 : Fin 12))) (.cons x .nil)
  let d : T (unknowns E) [] seqTy := .op (.inr (.mk (7 : Fin 12))) .nil
  let g : T (unknowns E) [] goal := .op (.inr (.mk (8 : Fin 12))) .nil
  let l : T (unknowns E) [] expr := .op (.inr (.mk (9 : Fin 12))) .nil
  let v : T (unknowns E) [] expr := .op (.inr (.mk (10 : Fin 12))) .nil
  let y : T (unknowns E) [] expr := .op (.inr (.mk (11 : Fin 12))) .nil
  .mk [] E ([premise [] (ask h k i r (p (.var .zero)) (s (.var .zero)) (b (.var .zero)) d g l v y)],
    ask h k i r (p (.var .zero)) (s (.var .zero)) (repeats (b (.var .zero))) (repeats d) g l v y)

def restored : Rule :=
  let E := beneath (selection := sourceRules) [("p",[head]),("s",[head]),("b",[head]),("C",[head]),
      ("B",[head])] <|
    scope (names := []) [("h",head),("k",pos),("i",pos),("r",recTy),
      ("p",.arrow head expr),("s",.arrow head expr),("b",.arrow head expr),("c",expr),
      ("C",.arrow head expr),("D",expr),("N",expr),("B",.arrow head seqTy),
      ("H",seqTy),("G",goal),("L",.arrow expr expr),("R",.arrow expr expr),
      ("Y",.arrow expr expr)]
    [("C",1),("C",1),("p",1),("s",1),("B",1),("L",1),("R",1),
      ("Y",1),("p",1),("s",1),("b",1),("C",1),("B",1),("L",1),
      ("R",1),("Y",1),("h",0),("k",0),("i",0),("r",0),("p",0),
      ("s",0),("b",0),("c",0),("C",0),("D",0),("N",0),("B",0),
      ("H",0),("G",0),("L",0),("R",0),("Y",0)]
  let h {Ω} : T (unknowns E) Ω head := .op (.inr (.mk (0 : Fin 17))) .nil
  let k {Ω} : T (unknowns E) Ω pos := .op (.inr (.mk (1 : Fin 17))) .nil
  let i {Ω} : T (unknowns E) Ω pos := .op (.inr (.mk (2 : Fin 17))) .nil
  let r {Ω} : T (unknowns E) Ω recTy := .op (.inr (.mk (3 : Fin 17))) .nil
  let p {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (4 : Fin 17))) (.cons x .nil)
  let s {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (5 : Fin 17))) (.cons x .nil)
  let a {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (6 : Fin 17))) (.cons x .nil)
  let c {Ω} : T (unknowns E) Ω expr := .op (.inr (.mk (7 : Fin 17))) .nil
  let f {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (8 : Fin 17))) (.cons x .nil)
  let w {Ω} : T (unknowns E) Ω expr := .op (.inr (.mk (9 : Fin 17))) .nil
  let n : T (unknowns E) [] expr := .op (.inr (.mk (10 : Fin 17))) .nil
  let b {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω seqTy :=
    .op (.inr (.mk (11 : Fin 17))) (.cons x .nil)
  let d {Ω} : T (unknowns E) Ω seqTy := .op (.inr (.mk (12 : Fin 17))) .nil
  let g {Ω} : T (unknowns E) Ω goal := .op (.inr (.mk (13 : Fin 17))) .nil
  let l {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (14 : Fin 17))) (.cons x .nil)
  let v {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (15 : Fin 17))) (.cons x .nil)
  let y {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (16 : Fin 17))) (.cons x .nil)
  .mk [] E ([premise [] (MinorInputs.ask r (memberAt noSorts h k) (f (.var .zero)) w c (.var .zero) n),
    .claim ⟨[expr],[method (nameAt noSorts h k i) (f (.var .zero)) w c (.var .zero)],
      ask h k (following i) r (p (.var .zero)) (appAt noSorts (s (.var .zero)) (.var (.succ .zero)))
        (b (.var .zero)) d g (l (.var .zero)) (v (.var .zero)) (y (.var .zero))⟩],
    ask h k i r (p (.var .zero)) (s (.var .zero))
      (row (a (.var .zero)) (f (.var .zero)) (b (.var .zero))) (row c w d) g
      (lam n (l (.var .zero))) (lam n (v (.var .zero))) (field n (y (.var .zero))))

abbrev allSites := [ordinary,nextFamily,record,typeGoal,ruleGoal,repeatGroup,restored]

theorem read : readings (withRules logicText sourceRules) = .ok allSites := by kernel_reflexivity

end

end MethodSources
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
