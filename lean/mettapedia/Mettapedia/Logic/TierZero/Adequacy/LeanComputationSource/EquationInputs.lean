module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MinorInputs
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The two sides and type of a computation equation

These are the three simultaneous outputs of the constructor's rule
judgment. Each field introduces a binder on all three. Its recursive
call is an argument of the method on the right.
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

namespace EquationInputs

open Elimination (under family)
open AppliedFamily (appAt field)
open Returned (fieldAt)
open UnseenValues (head)
open InductiveAdmission (abstractHead)
open ContainerInstance (beneath shift substitute)
open Introductions (Predicate ReadingOf)
open ParametricSource (ParameterTerms)
open MotiveTelescope (applied)
open FieldIndices.Scope (lam)
open RecursiveOccurrences (lamAt)

def sites : List Nat := evaluated% (["RuleField","RuleRecursive","RuleEnd"].map names.idxOf)

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)}

noncomputable section

def askAt (τ : Parameter [] → Ty H V)
    (s f : T B (head :: Γ) expr) (t c z : T B Γ expr)
    (k : T B (expr :: Γ) expr) (l r y : T B Γ expr) : J B Γ :=
  ⟨⟨.inl (judgment% "rule"),τ⟩,
    .cons (abstractHead s) (.cons (abstractHead f) (.cons t (.cons c (.cons z
      (.cons (family k) (.cons l (.cons r (.cons y .nil))))))))⟩

abbrev ask (s f : T B (head :: Γ) expr) (t c z : T B Γ expr)
    (k : T B (expr :: Γ) expr) (l r y : T B Γ expr) :=
  askAt noSorts s f t c z k l r y

abbrev sourceRules : List (Scheme H ParametricDecode.Rule) := part logicText.rules sites
abbrev Rule := Reading (withRules logicText sourceRules)

def plain : Rule :=
  let E := beneath (selection := sourceRules) [("s",[head]),("C",[head]),("k",[expr])] <|
    scope (names := []) [("s",.arrow head expr),("A",expr),("C",.arrow head (.arrow expr expr)),("D",.arrow expr expr),
      ("c",expr),("z",expr),("k",.arrow expr expr),("L",.arrow expr expr),
      ("R",.arrow expr expr),("Y",.arrow expr expr)]
    [("s",1),("C",2),("D",1),("k",1),("L",1),("R",1),("Y",1),
      ("s",1),("C",2),("D",1),("k",1),("L",1),("R",1),("Y",1),
      ("s",0),("A",0),("C",0),("D",0),("c",0),("z",0),("k",0),
      ("L",0),("R",0),("Y",0)]
  let s {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (0 : Fin 10))) (.cons x .nil)
  let w {Ω} : T (unknowns E) Ω expr := .op (.inr (.mk (1 : Fin 10))) .nil
  let f {Ω} (x : T (unknowns E) Ω head) (y : T (unknowns E) Ω expr) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (2 : Fin 10))) (.cons x (.cons y .nil))
  let t {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (3 : Fin 10))) (.cons x .nil)
  let c {Ω} : T (unknowns E) Ω expr := .op (.inr (.mk (4 : Fin 10))) .nil
  let z {Ω} : T (unknowns E) Ω expr := .op (.inr (.mk (5 : Fin 10))) .nil
  let k {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (6 : Fin 10))) (.cons x .nil)
  let l {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (7 : Fin 10))) (.cons x .nil)
  let r {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (8 : Fin 10))) (.cons x .nil)
  let y {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (9 : Fin 10))) (.cons x .nil)
  .mk [] E ([.claim ⟨[expr],[],ask (s (.var .zero)) (f (.var .zero) (.var (.succ .zero))) (t (.var .zero))
      (appAt noSorts c (.var .zero)) (appAt noSorts z (.var .zero)) (k (.var .zero))
      (l (.var .zero)) (r (.var .zero)) (y (.var .zero))⟩],
    ask (s (.var .zero)) (field w (f (.var (.succ .zero)) (.var .zero))) (field w (t (.var .zero))) c z
      (k (.var .zero)) (lam w (l (.var .zero))) (lam w (r (.var .zero))) (field w (y (.var .zero))))

def recursive : Rule :=
  let E := beneath (selection := sourceRules) [("F",[head]),("C",[head]),("k",[expr]),("E",[expr]),
      ("v",[expr])] <|
    scope (names := []) [("s",.arrow head expr),("F",.arrow head expr),("S",expr),("C",.arrow head (.arrow expr expr)),
      ("D",.arrow expr expr),("c",expr),("z",expr),("k",.arrow expr expr),
      ("e",head),("P",expr),("E",.arrow expr (.arrow expr expr)),("v",.arrow expr (.arrow expr expr)),
      ("L",.arrow expr expr),("R",.arrow expr expr),("Y",.arrow expr expr)]
    [("F",1),("E",2),("v",2),("s",1),("C",2),("D",1),("k",1),
      ("v",2),("s",1),("L",1),("R",1),("Y",1),("s",1),("F",1),
      ("C",2),("D",1),("k",1),("L",1),("R",1),("Y",1),("s",0),
      ("F",0),("S",0),("C",0),("D",0),("c",0),("z",0),("k",0),
      ("e",0),("P",0),("E",0),("v",0),("L",0),("R",0),("Y",0)]
  let s {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (0 : Fin 15))) (.cons x .nil)
  let b {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (1 : Fin 15))) (.cons x .nil)
  let w : T (unknowns E) [] expr := .op (.inr (.mk (2 : Fin 15))) .nil
  let f {Ω} (x : T (unknowns E) Ω head) (y : T (unknowns E) Ω expr) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (3 : Fin 15))) (.cons x (.cons y .nil))
  let t {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (4 : Fin 15))) (.cons x .nil)
  let c {Ω} : T (unknowns E) Ω expr := .op (.inr (.mk (5 : Fin 15))) .nil
  let z {Ω} : T (unknowns E) Ω expr := .op (.inr (.mk (6 : Fin 15))) .nil
  let k {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (7 : Fin 15))) (.cons x .nil)
  let d {Ω} : T (unknowns E) Ω head := .op (.inr (.mk (8 : Fin 15))) .nil
  let p {Ω} : T (unknowns E) Ω expr := .op (.inr (.mk (9 : Fin 15))) .nil
  let e {Ω} (x : T (unknowns E) Ω expr) (y : T (unknowns E) Ω expr) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (10 : Fin 15))) (.cons x (.cons y .nil))
  let v {Ω} (x : T (unknowns E) Ω expr) (y : T (unknowns E) Ω expr) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (11 : Fin 15))) (.cons x (.cons y .nil))
  let l {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (12 : Fin 15))) (.cons x .nil)
  let r {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (13 : Fin 15))) (.cons x .nil)
  let y {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (14 : Fin 15))) (.cons x .nil)
  .mk [] E ([.claim ⟨[expr],[],RecursiveOccurrences.ask (b (.var .zero)) (.var .zero) d p
      (e (.var .zero) (.var (.succ .zero))) (v (.var .zero) (.var (.succ .zero)))⟩,
    .claim ⟨[expr],[],ask (s (.var .zero)) (f (.var .zero) (.var (.succ .zero))) (t (.var .zero))
      (appAt noSorts c (.var .zero)) (appAt noSorts z (.var .zero))
      (appAt noSorts (k (.var .zero)) (v (s d) (.var (.succ .zero))))
      (l (.var .zero)) (r (.var .zero)) (y (.var .zero))⟩],
    ask (s (.var .zero)) (field (b (.var .zero)) (f (.var (.succ .zero)) (.var .zero)))
      (field w (t (.var .zero))) c z (k (.var .zero)) (lam w (l (.var .zero)))
      (lam w (r (.var .zero))) (field w (y (.var .zero))))

def finish : Rule :=
  let E := beneath (selection := sourceRules) [("F",[head])] <|
    scope (names := []) [("s",.arrow head expr),("F",.arrow head expr),("S",expr),("c",expr),
      ("z",expr),("k",.arrow expr expr),("d",head),("P",expr),
      ("i",.arrow expr expr)]
    [("F",1),("i",1),("s",1),("F",1),("k",1),("i",1),("s",1),
      ("k",1),("i",1),("s",0),("F",0),("S",0),("c",0),("z",0),
      ("k",0),("d",0),("P",0),("i",0)]
  let s {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (0 : Fin 9))) (.cons x .nil)
  let f {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (1 : Fin 9))) (.cons x .nil)
  let w : T (unknowns E) [] expr := .op (.inr (.mk (2 : Fin 9))) .nil
  let c : T (unknowns E) [] expr := .op (.inr (.mk (3 : Fin 9))) .nil
  let z : T (unknowns E) [] expr := .op (.inr (.mk (4 : Fin 9))) .nil
  let k {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (5 : Fin 9))) (.cons x .nil)
  let d : T (unknowns E) [] head := .op (.inr (.mk (6 : Fin 9))) .nil
  let p : T (unknowns E) [] expr := .op (.inr (.mk (7 : Fin 9))) .nil
  let i {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (8 : Fin 9))) (.cons x .nil)
  .mk [] E ([premise [] (AtMotive.ask (f (.var .zero)) d p (i (.var .zero)))],
    ask (s (.var .zero)) (f (.var .zero)) w c z (k (.var .zero))
      (appAt noSorts (i (s d)) c) (k z) (appAt noSorts (i p) c))

abbrev allSites := [plain,recursive,finish]

theorem read : readings (withRules logicText sourceRules) = .ok allSites := by kernel_reflexivity

/-- Under the newly opened field, the call is an extra argument at
the end of the pending application. The two slots do not coincide. -/
def add (k : T B (expr :: Γ) expr) (v : T B Γ expr) := appAt noSorts k (under v)

theorem add_spec (k : T B (expr :: Γ) expr) (v g : T B Γ expr) :
    substitute (add k v) g = appAt noSorts (substitute k g) v := by
  change appAt noSorts (substitute k g) (inst (S := ParameterTerms Terms B) (weaken v) g) = _
  rw [inst_weaken]

end


variable [DecidableEq V] {C : GuardedPremises.Interpretation B} {D : Predicate B}

section
variable (hs : Facts Judged B Γ) (σ : Parameter [] → Ty H V)

theorem plain_use (θ : Given plain σ B Γ) :
    let s : T B (head :: Γ) expr := kernel! θ (0 : Fin 10)
    let w : T B Γ expr := kernel! θ (1 : Fin 10)
    let f : T B (head :: expr :: Γ) expr := kernel! θ (2 : Fin 10)
    let t : T B (expr :: Γ) expr := kernel! θ (3 : Fin 10)
    let c : T B Γ expr := kernel! θ (4 : Fin 10)
    let z : T B Γ expr := kernel! θ (5 : Fin 10)
    let k : T B (expr :: Γ) expr := kernel! θ (6 : Fin 10)
    let l : T B (expr :: Γ) expr := kernel! θ (7 : Fin 10)
    let r : T B (expr :: Γ) expr := kernel! θ (8 : Fin 10)
    let y : T B (expr :: Γ) expr := kernel! θ (9 : Fin 10)
    Goes C D hs plain σ θ ↔
      (D ⟨expr :: Γ,FamilyFormation.below expr hs,
          ask (reopenUnder expr s) f t (applied c) (applied z) (reopenUnder expr k) l r y⟩ →
       D ⟨Γ,hs,ask s (field (shift head w) (swapFirst f)) (field w t) c z k
          (lam w l) (lam w r) (field w y)⟩) := by
  intro s w f t c z k l r y
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨expr :: Γ,FamilyFormation.below expr hs,askAt (image σ)
        (writtenUnderVar expr s) (beneathPair (.var .zero) (.var (.succ .zero)) f) (writtenAtVar t)
        (appAt (image σ) (writtenBelow expr c) (.var .zero))
        (appAt (image σ) (writtenBelow expr z) (.var .zero))
        (writtenUnderVar expr k) (writtenAtVar l) (writtenAtVar r) (writtenAtVar y)⟩)
      (by kernel_rfl) (by
        simp only [sorts_none (image σ),writtenBelow_eq,writtenAtVar_eq,writtenUnderVar_eq]
        erw [beneathPair_keep f])
  · exact .trans (b := askAt (image σ) (writtenAtVar s)
        (fieldAt (image σ) (writtenBelow head w) (beneathPair (.var (.succ .zero)) (.var .zero) f))
        (fieldAt (image σ) (written w) (writtenAtVar t)) (written c) (written z) (writtenAtVar k)
        (lamAt (image σ) (written w) (writtenAtVar l)) (lamAt (image σ) (written w) (writtenAtVar r))
        (fieldAt (image σ) (written w) (writtenAtVar y)))
      (by kernel_rfl) (by
        simp only [sorts_none (image σ),written_eq,writtenAtVar_eq,writtenBelow_eq]
        erw [beneathPair_swap f]
        rfl)

theorem recursive_use (θ : Given recursive σ B Γ) :
    let s : T B (head :: Γ) expr := kernel! θ (0 : Fin 15)
    let b : T B (head :: Γ) expr := kernel! θ (1 : Fin 15)
    let w : T B Γ expr := kernel! θ (2 : Fin 15)
    let f : T B (head :: expr :: Γ) expr := kernel! θ (3 : Fin 15)
    let t : T B (expr :: Γ) expr := kernel! θ (4 : Fin 15)
    let c : T B Γ expr := kernel! θ (5 : Fin 15)
    let z : T B Γ expr := kernel! θ (6 : Fin 15)
    let k : T B (expr :: Γ) expr := kernel! θ (7 : Fin 15)
    let d : T B Γ head := kernel! θ (8 : Fin 15)
    let p : T B Γ expr := kernel! θ (9 : Fin 15)
    let e : T B (expr :: expr :: Γ) expr := kernel! θ (10 : Fin 15)
    let v : T B (expr :: expr :: Γ) expr := kernel! θ (11 : Fin 15)
    let l : T B (expr :: Γ) expr := kernel! θ (12 : Fin 15)
    let r : T B (expr :: Γ) expr := kernel! θ (13 : Fin 15)
    let y : T B (expr :: Γ) expr := kernel! θ (14 : Fin 15)
    Goes C D hs recursive σ θ ↔
      (D ⟨expr :: Γ,FamilyFormation.below expr hs,
          RecursiveOccurrences.ask (reopenUnder expr b) (.var .zero) (under d) (under p) e v⟩ ∧
       D ⟨expr :: Γ,FamilyFormation.below expr hs,
          ask (reopenUnder expr s) f t (applied c) (applied z)
            (add (reopenUnder expr k) (substitute v (under (substitute s d)))) l r y⟩ →
       D ⟨Γ,hs,ask s (field b (swapFirst f)) (field w t) c z k
          (lam w l) (lam w r) (field w y)⟩) := by
  intro s b w f t c z k d p e v l r y
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨expr :: Γ,FamilyFormation.below expr hs,RecursiveOccurrences.askAt (image σ)
        (writtenUnderVar expr b) (.var .zero) (writtenBelow expr d) (writtenBelow expr p)
        (beneathPair (.var .zero) (.var (.succ .zero)) e)
        (beneathPair (.var .zero) (.var (.succ .zero)) v)⟩)
      (by kernel_rfl) (by
        simp only [sorts_none (image σ),writtenBelow_eq,writtenUnderVar_eq]
        erw [beneathPair_keep e,beneathPair_keep v])
  · let extra := beneathPair (underPair (skipPair expr expr d) s) (.var (.succ .zero)) v
    exact .trans (b := ⟨expr :: Γ,FamilyFormation.below expr hs,askAt (image σ)
        (writtenUnderVar expr s) (beneathPair (.var .zero) (.var (.succ .zero)) f) (writtenAtVar t)
        (appAt (image σ) (writtenBelow expr c) (.var .zero))
        (appAt (image σ) (writtenBelow expr z) (.var .zero))
        (appAt (image σ) (writtenUnderVar expr k) extra)
        (writtenAtVar l) (writtenAtVar r) (writtenAtVar y)⟩)
      (by kernel_rfl) (by
        simp only [extra,sorts_none (image σ),writtenBelow_eq,writtenAtVar_eq,writtenUnderVar_eq]
        erw [beneathPair_keep f,underPair_outer,skipPair_eq,
          supply_beneath expr (under (substitute s d)) v]
        rfl)
  · exact .trans (b := askAt (image σ) (writtenAtVar s)
        (fieldAt (image σ) (writtenAtVar b) (beneathPair (.var (.succ .zero)) (.var .zero) f))
        (fieldAt (image σ) (written w) (writtenAtVar t)) (written c) (written z) (writtenAtVar k)
        (lamAt (image σ) (written w) (writtenAtVar l)) (lamAt (image σ) (written w) (writtenAtVar r))
        (fieldAt (image σ) (written w) (writtenAtVar y)))
      (by kernel_rfl) (by
        simp only [sorts_none (image σ),written_eq,writtenAtVar_eq]
        erw [beneathPair_swap f]
        rfl)

theorem finish_use (θ : Given finish σ B Γ) :
    let s : T B (head :: Γ) expr := kernel! θ (0 : Fin 9)
    let f : T B (head :: Γ) expr := kernel! θ (1 : Fin 9)
    let w : T B Γ expr := kernel! θ (2 : Fin 9)
    let c : T B Γ expr := kernel! θ (3 : Fin 9)
    let z : T B Γ expr := kernel! θ (4 : Fin 9)
    let k : T B (expr :: Γ) expr := kernel! θ (5 : Fin 9)
    let d : T B Γ head := kernel! θ (6 : Fin 9)
    let p : T B Γ expr := kernel! θ (7 : Fin 9)
    let i : T B (expr :: Γ) expr := kernel! θ (8 : Fin 9)
    Goes C D hs finish σ θ ↔
      (D ⟨Γ,hs,AtMotive.ask f d p i⟩ →
       D ⟨Γ,hs,ask s f w c z k (MinorInputs.atIndex i (substitute s d) c)
          (substitute k z) (MinorInputs.atIndex i p c)⟩) := by
  intro s f w c z k d p i
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,
        AtMotive.askAt (image σ) (writtenAtVar f) (written d) (written p) (writtenAtVar i)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq,writtenAtVar_eq])
  · exact .trans (b := askAt (image σ) (writtenAtVar s) (writtenAtVar f) (written w) (written c)
        (written z) (writtenAtVar k)
        (appAt (image σ) (writtenAt (writtenAt (written d) s) i) (written c))
        (writtenAt (written z) k) (appAt (image σ) (writtenAt (written p) i) (written c)))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenAtVar_eq,writtenAt_eq]; rfl)
end

inductive Needed (D : Predicate B) : Predicate B
  | plain {Ω : List (Ty H V)} {hs : Facts Judged B Ω} (s : T B (head :: Ω) expr)
      (w : T B Ω expr) {f : T B (head :: expr :: Ω) expr}
      {t : T B (expr :: Ω) expr} (c z : T B Ω expr) (k : T B (expr :: Ω) expr) {l r y} :
      D ⟨expr :: Ω,FamilyFormation.below expr hs,
          ask (reopenUnder expr s) f t (applied c) (applied z) (reopenUnder expr k) l r y⟩ →
      Needed D ⟨Ω,hs,ask s (field (shift head w) (swapFirst f)) (field w t) c z k
        (lam w l) (lam w r) (field w y)⟩
  | recursive {Ω : List (Ty H V)} {hs : Facts Judged B Ω} (s b : T B (head :: Ω) expr)
      (w : T B Ω expr) {f : T B (head :: expr :: Ω) expr}
      {t : T B (expr :: Ω) expr} (c z : T B Ω expr) (k : T B (expr :: Ω) expr)
      (d : T B Ω head) (p : T B Ω expr) {e v : T B (expr :: expr :: Ω) expr} {l r y} :
      D ⟨expr :: Ω,FamilyFormation.below expr hs,
          RecursiveOccurrences.ask (reopenUnder expr b) (.var .zero) (under d) (under p) e v⟩ →
      D ⟨expr :: Ω,FamilyFormation.below expr hs,
          ask (reopenUnder expr s) f t (applied c) (applied z)
            (add (reopenUnder expr k) (substitute v (under (substitute s d)))) l r y⟩ →
      Needed D ⟨Ω,hs,ask s (field b (swapFirst f)) (field w t) c z k
        (lam w l) (lam w r) (field w y)⟩
  | finish {Ω : List (Ty H V)} {hs : Facts Judged B Ω} (s : T B (head :: Ω) expr)
      {f} (w c z : T B Ω expr) (k : T B (expr :: Ω) expr) {d p i} :
      D ⟨Ω,hs,AtMotive.ask f d p i⟩ →
      Needed D ⟨Ω,hs,ask s f w c z k (MinorInputs.atIndex i (substitute s d) c)
          (substitute k z) (MinorInputs.atIndex i p c)⟩

theorem introductions : ReadingOf (B := B) (judgment% "rule") sites Needed where
  cover := ⟨by kernel_reflexivity,by simp⟩
  weaken := by
    intro _ _ lift _ step
    cases step with
    | plain s w c z k sub => exact .plain s w c z k (lift _ sub)
    | recursive s b w c z k d p arg sub => exact .recursive s b w c z k d p (lift _ arg) (lift _ sub)
    | finish s w c z k sub => exact .finish s w c z k (lift _ sub)
  exactRead := by
    intro C D
    rw [Introductions.selected read (by kernel_reflexivity) C D]
    simp only [allSites,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    constructor
    · rintro ⟨ordinary,call,last⟩ u step
      cases step with
      | @plain Ω hs s w f t c z k l r y sub =>
        exact (plain_use hs noSorts
          (Fin.cons (kernel! s) (Fin.cons (kernel! w)
          (Fin.cons (kernel! f) (Fin.cons (kernel! t)
          (Fin.cons (kernel! c) (Fin.cons (kernel! z)
          (four (kernel! k) (kernel! l) (kernel! r) (kernel! y))))))))).mp
          (ordinary _ _ _ hs) sub
      | @recursive Ω hs s b w f t c z k d p e v l r y arg sub =>
        exact (recursive_use hs noSorts
          (Fin.cons (kernel! s) (Fin.cons (kernel! b)
          (Fin.cons (kernel! w) (Fin.cons (kernel! f)
          (Fin.cons (kernel! t) (Fin.cons (kernel! c)
          (Fin.cons (kernel! z) (Fin.cons (kernel! k)
          (Fin.cons (kernel! d) (Fin.cons (kernel! p)
          (Fin.cons (kernel! e) (four (kernel! v) (kernel! l) (kernel! r) (kernel! y)))))))))))))).mp
          (call _ _ _ hs) ⟨arg,sub⟩
      | @finish Ω hs s f w c z k d p i sub =>
        exact (finish_use hs noSorts
          (Fin.cons (kernel! s) (Fin.cons (kernel! f)
          (Fin.cons (kernel! w) (Fin.cons (kernel! c)
          (Fin.cons (kernel! z) (four (kernel! k) (kernel! d) (kernel! p) (kernel! i)))))))).mp
          (last _ _ _ hs) sub
    · intro use
      exact ⟨fun _ σ θ hs => (plain_use hs σ θ).mpr (fun s => use (.plain _ _ _ _ _ s)),
        fun _ σ θ hs => (recursive_use hs σ θ).mpr (fun s => use (.recursive _ _ _ _ _ _ _ _ s.1 s.2)),
        fun _ σ θ hs => (finish_use hs σ θ).mpr (fun s => use (.finish _ _ _ _ _ s))⟩

abbrev Clear (a : J B Γ) := Introductions.Clear (judgment% "rule") a

variable {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Γ}
    (clean : ∀ a, A a → Clear a) (quiet : ∀ a ∈ hs, Clear a)

include clean quiet

theorem recovers_iff (s f : T B (head :: Γ) expr) (t c z : T B Γ expr)
    (k : T B (expr :: Γ) expr) (l r y : T B Γ expr) :
    From A ⟨Γ,hs,ask s f t c z k l r y⟩ ↔ Needed (From A) ⟨Γ,hs,ask s f t c z k l r y⟩ :=
  introductions.recover clean quiet rfl

end EquationInputs
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
