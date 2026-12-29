module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MethodPass
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The recursor clauses in the authored block presentation

A parameter supplies both head functions. A motive supplies only the
recursor. The motive for a restored family does not give that family
a fresh public name.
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

namespace RecursionInputs

open Elimination (under block paramAt formerAt whereAt)
open BlockFormation (nestedAt)
open AppliedFamily (appAt field)
open UnseenValues (head sortAt)
open InductiveAdmission (abstractHead memberAt firstAt goal recursionAt)
open ContainerInstance (beneath)
open DeclaredFeatures (recTy)
open ConstructorLookup (pos first following)
open RecursorFacts (fresh motive)
open FieldIndices.Scope (lam)

def sites : List Nat := evaluated%
  (["RecursionParameter","RecursionType","RecursionWhere","RecursionNested"].map names.idxOf)

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)}

noncomputable section

abbrev askAt (τ : Parameter [] → Ty H V)
    (h : T B Γ head) (m : T B Γ level) (k : T B Γ pos) (r : T B Γ recTy)
    (p s : T B (head :: Γ) expr) (b : T B (head :: Γ) block)
    (d : T B Γ block) (g : T B Γ goal) (l v y : T B Γ expr) : J B Γ :=
  recursionAt τ h m k r (abstractHead p) (abstractHead s) (abstractHead b) d g l v y

abbrev ask (h : T B Γ head) (m : T B Γ level) (k : T B Γ pos) (r : T B Γ recTy)
    (p s : T B (head :: Γ) expr) (b : T B (head :: Γ) block)
    (d : T B Γ block) (g : T B Γ goal) (l v y : T B Γ expr) :=
  askAt noSorts h m k r p s b d g l v y

abbrev sourceRules : List (Scheme H ParametricDecode.Rule) := part logicText.rules sites
abbrev Rule := Reading (withRules logicText sourceRules)

def parameter : Rule :=
  let E := beneath (selection := sourceRules) [("p",[head]),("s",[head]),("B",[head])] <|
    scope (names := []) [("h",head),("m",level),("r",recTy),("p",.arrow head expr),
      ("s",.arrow head expr),("A",expr),("B",.arrow head (.arrow expr block)),("D",.arrow expr block),
      ("G",goal),("L",.arrow expr expr),("R",.arrow expr expr),("Y",.arrow expr expr)]
    [("p",1),("s",1),("B",2),("D",1),("L",1),("R",1),("Y",1),
      ("p",1),("s",1),("B",2),("D",1),("L",1),("R",1),("Y",1),
      ("h",0),("m",0),("r",0),("p",0),("s",0),("A",0),("B",0),
      ("D",0),("G",0),("L",0),("R",0),("Y",0)]
  let h {Ω} : T (unknowns E) Ω head := .op (.inr (.mk (0 : Fin 12))) .nil
  let m {Ω} : T (unknowns E) Ω level := .op (.inr (.mk (1 : Fin 12))) .nil
  let r {Ω} : T (unknowns E) Ω recTy := .op (.inr (.mk (2 : Fin 12))) .nil
  let p {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (3 : Fin 12))) (.cons x .nil)
  let s {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (4 : Fin 12))) (.cons x .nil)
  let a {Ω} : T (unknowns E) Ω expr := .op (.inr (.mk (5 : Fin 12))) .nil
  let b {Ω} (x : T (unknowns E) Ω head) (y : T (unknowns E) Ω expr) : T (unknowns E) Ω block :=
    .op (.inr (.mk (6 : Fin 12))) (.cons x (.cons y .nil))
  let d {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω block :=
    .op (.inr (.mk (7 : Fin 12))) (.cons x .nil)
  let g {Ω} : T (unknowns E) Ω goal := .op (.inr (.mk (8 : Fin 12))) .nil
  let l {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (9 : Fin 12))) (.cons x .nil)
  let v {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (10 : Fin 12))) (.cons x .nil)
  let y {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (11 : Fin 12))) (.cons x .nil)
  .mk [] E ([.claim ⟨[expr],[],ask h m first r
      (appAt noSorts (p (.var .zero)) (.var (.succ .zero)))
      (appAt noSorts (s (.var .zero)) (.var (.succ .zero)))
      (b (.var .zero) (.var (.succ .zero))) (d (.var .zero)) g
      (l (.var .zero)) (v (.var .zero)) (y (.var .zero))⟩],
    ask h m first r (p (.var .zero)) (s (.var .zero))
      (paramAt noSorts a (b (.var (.succ .zero)) (.var .zero))) (paramAt noSorts a (d (.var .zero))) g
      (lam a (l (.var .zero))) (lam a (v (.var .zero))) (field a (y (.var .zero))))

def member : Rule :=
  let E := beneath (selection := sourceRules) [("s",[head]),("B",[head])] <|
    scope (names := []) [("h",head),("m",level),("k",pos),("r",recTy),
      ("p",.arrow head expr),("s",.arrow head expr),("T",expr),("M",expr),
      ("B",.arrow head (.arrow expr block)),("D",.arrow expr block),("G",goal),("L",.arrow expr expr),
      ("R",.arrow expr expr),("Y",.arrow expr expr)]
    [("p",1),("p",1),("p",1),("p",1),("p",1),("s",1),("B",2),
      ("p",1),("D",1),("p",1),("L",1),("R",1),("Y",1),("p",1),
      ("s",1),("B",2),("D",1),("L",1),("R",1),("Y",1),("h",0),
      ("m",0),("k",0),("r",0),("p",0),("s",0),("T",0),("M",0),
      ("B",0),("D",0),("G",0),("L",0),("R",0),("Y",0)]
  let h {Ω} : T (unknowns E) Ω head := .op (.inr (.mk (0 : Fin 14))) .nil
  let m {Ω} : T (unknowns E) Ω level := .op (.inr (.mk (1 : Fin 14))) .nil
  let k {Ω} : T (unknowns E) Ω pos := .op (.inr (.mk (2 : Fin 14))) .nil
  let r {Ω} : T (unknowns E) Ω recTy := .op (.inr (.mk (3 : Fin 14))) .nil
  let p {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (4 : Fin 14))) (.cons x .nil)
  let s {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (5 : Fin 14))) (.cons x .nil)
  let t {Ω} : T (unknowns E) Ω expr := .op (.inr (.mk (6 : Fin 14))) .nil
  let a {Ω} : T (unknowns E) Ω expr := .op (.inr (.mk (7 : Fin 14))) .nil
  let b {Ω} (x : T (unknowns E) Ω head) (y : T (unknowns E) Ω expr) : T (unknowns E) Ω block :=
    .op (.inr (.mk (8 : Fin 14))) (.cons x (.cons y .nil))
  let d {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω block :=
    .op (.inr (.mk (9 : Fin 14))) (.cons x .nil)
  let g {Ω} : T (unknowns E) Ω goal := .op (.inr (.mk (10 : Fin 14))) .nil
  let l {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (11 : Fin 14))) (.cons x .nil)
  let v {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (12 : Fin 14))) (.cons x .nil)
  let y {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (13 : Fin 14))) (.cons x .nil)
  .mk [] E ([premise [] (MotiveTelescope.ask t (p (memberAt noSorts h k)) (p (memberAt noSorts h k))
      (sortAt noSorts m) a),
    .claim ⟨[expr],[fresh (memberAt noSorts h k),
        motive (memberAt noSorts h k) t (p (memberAt noSorts (.var .zero) k))
          (p (memberAt noSorts h k)) (.var .zero)],
      ask h m (following k) r (p (.var .zero)) (appAt noSorts (s (.var .zero)) (.var (.succ .zero)))
        (b (.var .zero) (p (memberAt noSorts (.var .zero) k))) (d (p (memberAt noSorts h k))) g
        (l (.var .zero)) (v (.var .zero)) (y (.var .zero))⟩],
    ask h m k r (p (.var .zero)) (s (.var .zero))
      (formerAt noSorts t (b (.var (.succ .zero)) (.var .zero))) (formerAt noSorts t (d (.var .zero))) g
      (lam a (l (.var .zero))) (lam a (v (.var .zero))) (field a (y (.var .zero))))

def methods : Rule :=
  let E := beneath (selection := sourceRules) [("p",[head]),("s",[head]),("B",[head])] <|
    scope (names := []) [("h",head),("m",level),("k",pos),("r",recTy),
      ("p",.arrow head expr),("s",.arrow head expr),("B",.arrow head seqTy),("D",seqTy),
      ("G",goal),("L",expr),("R",expr),("Y",expr)]
    [("p",1),("s",1),("B",1),("p",1),("s",1),("B",1),("h",0),
      ("m",0),("k",0),("r",0),("p",0),("s",0),("B",0),("D",0),
      ("G",0),("L",0),("R",0),("Y",0)]
  let h {Ω} : T (unknowns E) Ω head := .op (.inr (.mk (0 : Fin 12))) .nil
  let m {Ω} : T (unknowns E) Ω level := .op (.inr (.mk (1 : Fin 12))) .nil
  let k {Ω} : T (unknowns E) Ω pos := .op (.inr (.mk (2 : Fin 12))) .nil
  let r {Ω} : T (unknowns E) Ω recTy := .op (.inr (.mk (3 : Fin 12))) .nil
  let p {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (4 : Fin 12))) (.cons x .nil)
  let s {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (5 : Fin 12))) (.cons x .nil)
  let b {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω seqTy :=
    .op (.inr (.mk (6 : Fin 12))) (.cons x .nil)
  let d : T (unknowns E) [] seqTy := .op (.inr (.mk (7 : Fin 12))) .nil
  let g {Ω} : T (unknowns E) Ω goal := .op (.inr (.mk (8 : Fin 12))) .nil
  let l : T (unknowns E) [] expr := .op (.inr (.mk (9 : Fin 12))) .nil
  let v : T (unknowns E) [] expr := .op (.inr (.mk (10 : Fin 12))) .nil
  let y : T (unknowns E) [] expr := .op (.inr (.mk (11 : Fin 12))) .nil
  .mk [] E ([premise [] (MethodSources.ask h first first r (p (.var .zero)) (s (.var .zero))
      (b (.var .zero)) d g l v y)],
    ask h m k r (p (.var .zero)) (s (.var .zero))
      (whereAt noSorts (b (.var .zero))) (whereAt noSorts d) g l v y)

def nested : Rule :=
  let E := beneath (selection := sourceRules) [("p",[head]),("s",[head]),("K",[head]),("B",[head])] <|
    scope (names := []) [("h",head),("m",level),("k",pos),("r",recTy),
      ("p",.arrow head expr),("s",.arrow head expr),("K",.arrow head expr),("F",expr),
      ("T",expr),("M",expr),("B",.arrow head (.arrow expr block)),("D",.arrow expr block),
      ("G",goal),("L",.arrow expr expr),("R",.arrow expr expr),("Y",.arrow expr expr)]
    [("p",1),("p",1),("s",1),("B",2),("p",1),("D",1),("L",1),
      ("R",1),("Y",1),("p",1),("s",1),("K",1),("B",2),("D",1),
      ("L",1),("R",1),("Y",1),("h",0),("m",0),("k",0),("r",0),
      ("p",0),("s",0),("K",0),("F",0),("T",0),("M",0),("B",0),
      ("D",0),("G",0),("L",0),("R",0),("Y",0)]
  let h {Ω} : T (unknowns E) Ω head := .op (.inr (.mk (0 : Fin 16))) .nil
  let m {Ω} : T (unknowns E) Ω level := .op (.inr (.mk (1 : Fin 16))) .nil
  let k {Ω} : T (unknowns E) Ω pos := .op (.inr (.mk (2 : Fin 16))) .nil
  let r {Ω} : T (unknowns E) Ω recTy := .op (.inr (.mk (3 : Fin 16))) .nil
  let p {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (4 : Fin 16))) (.cons x .nil)
  let s {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (5 : Fin 16))) (.cons x .nil)
  let f {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (6 : Fin 16))) (.cons x .nil)
  let w {Ω} : T (unknowns E) Ω expr := .op (.inr (.mk (7 : Fin 16))) .nil
  let t {Ω} : T (unknowns E) Ω expr := .op (.inr (.mk (8 : Fin 16))) .nil
  let a {Ω} : T (unknowns E) Ω expr := .op (.inr (.mk (9 : Fin 16))) .nil
  let b {Ω} (x : T (unknowns E) Ω head) (y : T (unknowns E) Ω expr) : T (unknowns E) Ω block :=
    .op (.inr (.mk (10 : Fin 16))) (.cons x (.cons y .nil))
  let d {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω block :=
    .op (.inr (.mk (11 : Fin 16))) (.cons x .nil)
  let g {Ω} : T (unknowns E) Ω goal := .op (.inr (.mk (12 : Fin 16))) .nil
  let l {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (13 : Fin 16))) (.cons x .nil)
  let v {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (14 : Fin 16))) (.cons x .nil)
  let y {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (15 : Fin 16))) (.cons x .nil)
  .mk [] E ([premise [] (MotiveTelescope.ask t w w (sortAt noSorts m) a),
    .claim ⟨[expr],[motive (memberAt noSorts h k) t (p (memberAt noSorts (.var .zero) k)) w (.var .zero)],
      ask h m (following k) r (p (.var .zero)) (appAt noSorts (s (.var .zero)) (.var (.succ .zero)))
        (b (.var .zero) (p (memberAt noSorts (.var .zero) k))) (d w) g
        (l (.var .zero)) (v (.var .zero)) (y (.var .zero))⟩],
    ask h m k r (p (.var .zero)) (s (.var .zero))
      (nestedAt noSorts (f (.var .zero)) t (b (.var (.succ .zero)) (.var .zero)))
      (nestedAt noSorts w t (d (.var .zero))) g
      (lam a (l (.var .zero))) (lam a (v (.var .zero))) (field a (y (.var .zero))))

abbrev allSites := [parameter,member,methods,nested]

theorem read : readings (withRules logicText sourceRules) = .ok allSites := by kernel_reflexivity

end

end RecursionInputs
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
