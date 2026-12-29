module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecursiveOccurrences
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The constructor method premises

The type of a method quantifies over fields, then over the
inductive hypotheses of the recursive fields, in their original
order. The continuation inserts only the second telescope.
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

namespace MinorInputs
open Elimination (under family)
open AppliedFamily (appAt field)
open Returned (fieldAt)
open UnseenValues (head)
open InductiveAdmission (abstractHead)
open ContainerInstance (beneath shift substitute)
open Introductions (Predicate ReadingOf)
open DeclaredFeatures (recTy recurs)
open ParametricSource (ParameterTerms)
open MotiveTelescope (applied)

def sites : List Nat := evaluated% (["MinorField","MinorRecursive","MinorEnd"].map names.idxOf)

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)}

noncomputable section

def askAt (τ : Parameter [] → Ty H V)
    (r : T B Γ recTy) (d : T B Γ head) (f : T B (head :: Γ) expr)
    (t c : T B Γ expr) (h : T B (expr :: Γ) expr) (n : T B Γ expr) : J B Γ :=
  ⟨⟨.inl (judgment% "minor"),τ⟩,
    .cons r (.cons d (.cons (abstractHead f) (.cons t (.cons c (.cons (family h) (.cons n .nil))))))⟩

abbrev ask (r : T B Γ recTy) (d : T B Γ head) (f : T B (head :: Γ) expr)
    (t c : T B Γ expr) (h : T B (expr :: Γ) expr) (n : T B Γ expr) :=
  askAt noSorts r d f t c h n

def recAt (τ : Parameter [] → Ty H V) : T B Γ recTy :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Recursive"),τ⟩,rfl⟩) .nil

abbrev sourceRules : List (Scheme H ParametricDecode.Rule) := part logicText.rules sites
abbrev Rule := Reading (withRules logicText sourceRules)

def plain : Rule :=
  let E := beneath (selection := sourceRules) [("C",[head]),("H",[expr])] <|
    scope (names := []) [("r",recTy),("d",head),("A",expr),("C",.arrow head (.arrow expr expr)),
      ("D",.arrow expr expr),("c",expr),("H",.arrow expr expr),("N",.arrow expr expr)]
    [("C",2),("D",1),("H",1),("N",1),("C",2),("D",1),("H",1),
      ("N",1),("r",0),("d",0),("A",0),("C",0),("D",0),("c",0),
      ("H",0),("N",0)]
  let r {Ω} : T (unknowns E) Ω recTy := .op (.inr (.mk (0 : Fin 8))) .nil
  let d {Ω} : T (unknowns E) Ω head := .op (.inr (.mk (1 : Fin 8))) .nil
  let w {Ω} : T (unknowns E) Ω expr := .op (.inr (.mk (2 : Fin 8))) .nil
  let f {Ω} (x : T (unknowns E) Ω head) (y : T (unknowns E) Ω expr) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (3 : Fin 8))) (.cons x (.cons y .nil))
  let t {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (4 : Fin 8))) (.cons x .nil)
  let c {Ω} : T (unknowns E) Ω expr := .op (.inr (.mk (5 : Fin 8))) .nil
  let h {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (6 : Fin 8))) (.cons x .nil)
  let n {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (7 : Fin 8))) (.cons x .nil)
  .mk [] E ([.claim ⟨[expr],[],ask r d (f (.var .zero) (.var (.succ .zero))) (t (.var .zero))
      (appAt noSorts c (.var .zero)) (h (.var .zero)) (n (.var .zero))⟩],
    ask r d (field w (f (.var (.succ .zero)) (.var .zero))) (field w (t (.var .zero))) c
      (h (.var .zero)) (field w (n (.var .zero))))

def recursive : Rule :=
  let E := beneath (selection := sourceRules) [("F",[head]),("C",[head]),("H",[expr]),("E",[expr]),
      ("v",[expr])] <|
    scope (names := []) [("d",head),("F",.arrow head expr),("S",expr),("C",.arrow head (.arrow expr expr)),
      ("D",.arrow expr expr),("c",expr),("H",.arrow expr expr),("e",head),
      ("P",expr),("E",.arrow expr (.arrow expr expr)),("v",.arrow expr (.arrow expr expr)),("N",.arrow expr expr)]
    [("F",1),("E",2),("v",2),("C",2),("D",1),("H",1),("E",2),
      ("N",1),("F",1),("C",2),("D",1),("H",1),("N",1),("d",0),
      ("F",0),("S",0),("C",0),("D",0),("c",0),("H",0),("e",0),
      ("P",0),("E",0),("v",0),("N",0)]
  let d {Ω} : T (unknowns E) Ω head := .op (.inr (.mk (0 : Fin 12))) .nil
  let b {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (1 : Fin 12))) (.cons x .nil)
  let w : T (unknowns E) [] expr := .op (.inr (.mk (2 : Fin 12))) .nil
  let f {Ω} (x : T (unknowns E) Ω head) (y : T (unknowns E) Ω expr) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (3 : Fin 12))) (.cons x (.cons y .nil))
  let t {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (4 : Fin 12))) (.cons x .nil)
  let c {Ω} : T (unknowns E) Ω expr := .op (.inr (.mk (5 : Fin 12))) .nil
  let h {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (6 : Fin 12))) (.cons x .nil)
  let z {Ω} : T (unknowns E) Ω head := .op (.inr (.mk (7 : Fin 12))) .nil
  let p {Ω} : T (unknowns E) Ω expr := .op (.inr (.mk (8 : Fin 12))) .nil
  let e {Ω} (x : T (unknowns E) Ω expr) (y : T (unknowns E) Ω expr) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (9 : Fin 12))) (.cons x (.cons y .nil))
  let v {Ω} (x : T (unknowns E) Ω expr) (y : T (unknowns E) Ω expr) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (10 : Fin 12))) (.cons x (.cons y .nil))
  let n {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (11 : Fin 12))) (.cons x .nil)
  .mk [] E ([.claim ⟨[expr],[],RecursiveOccurrences.ask (b (.var .zero)) (.var .zero) z p
      (e (.var .zero) (.var (.succ .zero))) (v (.var .zero) (.var (.succ .zero)))⟩,
    .claim ⟨[expr],[],ask recurs d (f (.var .zero) (.var (.succ .zero))) (t (.var .zero))
      (appAt noSorts c (.var .zero)) (h (field (e p (.var (.succ .zero))) (.var (.succ .zero))))
      (n (.var .zero))⟩],
    ask recurs d (field (b (.var .zero)) (f (.var (.succ .zero)) (.var .zero))) (field w (t (.var .zero))) c
      (h (.var .zero)) (field w (n (.var .zero))))

def finish : Rule :=
  let E := beneath (selection := sourceRules) [("F",[head])] <|
    scope (names := []) [("r",recTy),("d",head),("F",.arrow head expr),("S",expr),
      ("c",expr),("H",.arrow expr expr),("P",expr),("i",.arrow expr expr)]
    [("F",1),("i",1),("F",1),("H",1),("H",1),("i",1),("r",0),
      ("d",0),("F",0),("S",0),("c",0),("H",0),("P",0),("i",0)]
  let r : T (unknowns E) [] recTy := .op (.inr (.mk (0 : Fin 8))) .nil
  let d : T (unknowns E) [] head := .op (.inr (.mk (1 : Fin 8))) .nil
  let f {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (2 : Fin 8))) (.cons x .nil)
  let w : T (unknowns E) [] expr := .op (.inr (.mk (3 : Fin 8))) .nil
  let c : T (unknowns E) [] expr := .op (.inr (.mk (4 : Fin 8))) .nil
  let h {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (5 : Fin 8))) (.cons x .nil)
  let p : T (unknowns E) [] expr := .op (.inr (.mk (6 : Fin 8))) .nil
  let i {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (7 : Fin 8))) (.cons x .nil)
  .mk [] E ([premise [] (AtMotive.ask (f (.var .zero)) d p (i (.var .zero)))],
    ask r d (f (.var .zero)) w c (h (.var .zero)) (h (appAt noSorts (i p) c)))

abbrev allSites := [plain,recursive,finish]

theorem read : readings (withRules logicText sourceRules) = .ok allSites := by kernel_reflexivity

end


/-- Add one last hypothesis after those already in the continuation. -/
noncomputable def add (h : T B (expr :: Γ) expr) (a : T B Γ expr) : T B (expr :: Γ) expr :=
  substitute (reopenUnder expr h) (field (under a) (.var (.succ .zero)))

theorem add_spec (h : T B (expr :: Γ) expr) (a g : T B Γ expr) :
    substitute (add h a) g = substitute h (field a (under g)) := by
  unfold add substitute
  rw [fill_reopened,supply_writtenUnderAt]
  change inst (S := ParameterTerms Terms B) h
    (field (inst (S := ParameterTerms Terms B) (weaken a) g) (under g)) = _
  rw [inst_weaken]

noncomputable def atIndex (i : T B (expr :: Γ) expr) (p c : T B Γ expr) :=
  appAt noSorts (substitute i p) c

variable [DecidableEq V] {C : GuardedPremises.Interpretation B} {D : Predicate B}

section
variable (hs : Facts Judged B Γ) (σ : Parameter [] → Ty H V)

theorem plain_use (θ : Given plain σ B Γ) :
    let r : T B Γ recTy := kernel! θ (0 : Fin 8)
    let d : T B Γ head := kernel! θ (1 : Fin 8)
    let w : T B Γ expr := kernel! θ (2 : Fin 8)
    let f : T B (head :: expr :: Γ) expr := kernel! θ (3 : Fin 8)
    let t : T B (expr :: Γ) expr := kernel! θ (4 : Fin 8)
    let c : T B Γ expr := kernel! θ (5 : Fin 8)
    let h : T B (expr :: Γ) expr := kernel! θ (6 : Fin 8)
    let n : T B (expr :: Γ) expr := kernel! θ (7 : Fin 8)
    Goes C D hs plain σ θ ↔
      (D ⟨expr :: Γ,FamilyFormation.below expr hs,
          ask (under r) (under d) f t (applied c) (reopenUnder expr h) n⟩ →
       D ⟨Γ,hs,ask r d (field (shift head w) (swapFirst f)) (field w t) c h (field w n)⟩) := by
  intro r d w f t c h n
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨expr :: Γ,FamilyFormation.below expr hs,askAt (image σ)
        (writtenBelow expr r) (writtenBelow expr d)
        (beneathPair (.var .zero) (.var (.succ .zero)) f) (writtenAtVar t)
        (appAt (image σ) (writtenBelow expr c) (.var .zero)) (writtenUnderVar expr h)
        (writtenAtVar n)⟩)
      (by kernel_rfl) (by
        simp only [sorts_none (image σ),writtenBelow_eq,writtenAtVar_eq,writtenUnderVar_eq]
        erw [beneathPair_keep f])
  · exact .trans (b := askAt (image σ) (written r) (written d)
        (fieldAt (image σ) (writtenBelow head w) (beneathPair (.var (.succ .zero)) (.var .zero) f))
        (fieldAt (image σ) (written w) (writtenAtVar t)) (written c) (writtenAtVar h)
        (fieldAt (image σ) (written w) (writtenAtVar n)))
      (by kernel_rfl) (by
        simp only [sorts_none (image σ),written_eq,writtenAtVar_eq,writtenBelow_eq]
        erw [beneathPair_swap f]
        rfl)


theorem recursive_use (θ : Given recursive σ B Γ) :
    let d : T B Γ head := kernel! θ (0 : Fin 12)
    let b : T B (head :: Γ) expr := kernel! θ (1 : Fin 12)
    let w : T B Γ expr := kernel! θ (2 : Fin 12)
    let f : T B (head :: expr :: Γ) expr := kernel! θ (3 : Fin 12)
    let t : T B (expr :: Γ) expr := kernel! θ (4 : Fin 12)
    let c : T B Γ expr := kernel! θ (5 : Fin 12)
    let h : T B (expr :: Γ) expr := kernel! θ (6 : Fin 12)
    let z : T B Γ head := kernel! θ (7 : Fin 12)
    let p : T B Γ expr := kernel! θ (8 : Fin 12)
    let e : T B (expr :: expr :: Γ) expr := kernel! θ (9 : Fin 12)
    let v : T B (expr :: expr :: Γ) expr := kernel! θ (10 : Fin 12)
    let n : T B (expr :: Γ) expr := kernel! θ (11 : Fin 12)
    Goes C D hs recursive σ θ ↔
      (D ⟨expr :: Γ,FamilyFormation.below expr hs,
          RecursiveOccurrences.ask (reopenUnder expr b) (.var .zero) (under z) (under p) e v⟩ ∧
       D ⟨expr :: Γ,FamilyFormation.below expr hs,
          ask recurs (under d) f t (applied c)
            (add (reopenUnder expr h) (substitute e (under p))) n⟩ →
       D ⟨Γ,hs,ask recurs d (field b (swapFirst f)) (field w t) c h (field w n)⟩) := by
  intro d b w f t c h z p e v n
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨expr :: Γ,FamilyFormation.below expr hs,RecursiveOccurrences.askAt (image σ)
        (writtenUnderVar expr b) (.var .zero) (writtenBelow expr z) (writtenBelow expr p)
        (beneathPair (.var .zero) (.var (.succ .zero)) e)
        (beneathPair (.var .zero) (.var (.succ .zero)) v)⟩)
      (by kernel_rfl) (by
        simp only [sorts_none (image σ),writtenBelow_eq,writtenUnderVar_eq]
        erw [beneathPair_keep e,beneathPair_keep v])
  · let extra := fieldAt (image σ)
      (beneathPair (skipPair expr expr p) (.var (.succ .zero)) e) (.var (.succ .zero))
    exact .trans (b := ⟨expr :: Γ,FamilyFormation.below expr hs,askAt (image σ) (recAt (image σ))
        (writtenBelow expr d) (beneathPair (.var .zero) (.var (.succ .zero)) f)
        (writtenAtVar t) (appAt (image σ) (writtenBelow expr c) (.var .zero))
        (underPair extra h) (writtenAtVar n)⟩)
      (by kernel_rfl) (by
        simp only [extra,sorts_none (image σ),writtenBelow_eq,writtenAtVar_eq]
        erw [beneathPair_keep f,underPair_eq,skipPair_eq,
          supply_beneath expr (under p) e]
        rfl)
  · exact .trans (b := askAt (image σ) (recAt (image σ)) (written d)
        (fieldAt (image σ) (writtenAtVar b) (beneathPair (.var (.succ .zero)) (.var .zero) f))
        (fieldAt (image σ) (written w) (writtenAtVar t)) (written c) (writtenAtVar h)
        (fieldAt (image σ) (written w) (writtenAtVar n)))
      (by kernel_rfl) (by
        simp only [sorts_none (image σ),written_eq,writtenAtVar_eq]
        erw [beneathPair_swap f]
        rfl)

theorem finish_use (θ : Given finish σ B Γ) :
    let r : T B Γ recTy := kernel! θ (0 : Fin 8)
    let d : T B Γ head := kernel! θ (1 : Fin 8)
    let f : T B (head :: Γ) expr := kernel! θ (2 : Fin 8)
    let w : T B Γ expr := kernel! θ (3 : Fin 8)
    let c : T B Γ expr := kernel! θ (4 : Fin 8)
    let h : T B (expr :: Γ) expr := kernel! θ (5 : Fin 8)
    let p : T B Γ expr := kernel! θ (6 : Fin 8)
    let i : T B (expr :: Γ) expr := kernel! θ (7 : Fin 8)
    Goes C D hs finish σ θ ↔
      (D ⟨Γ,hs,AtMotive.ask f d p i⟩ →
       D ⟨Γ,hs,ask r d f w c h (substitute h (atIndex i p c))⟩) := by
  intro r d f w c h p i
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,
        AtMotive.askAt (image σ) (writtenAtVar f) (written d) (written p) (writtenAtVar i)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq,writtenAtVar_eq])
  · exact .trans (b := askAt (image σ) (written r) (written d) (writtenAtVar f) (written w)
        (written c) (writtenAtVar h)
        (writtenAt (appAt (image σ) (writtenAt (written p) i) (written c)) h))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenAtVar_eq,writtenAt_eq]; rfl)
end

inductive Needed (D : Predicate B) : Predicate B
  | plain {Ω : List (Ty H V)} {hs : Facts Judged B Ω} (r : T B Ω recTy)
      (d : T B Ω head) (w : T B Ω expr) {f : T B (head :: expr :: Ω) expr}
      {t : T B (expr :: Ω) expr} (c : T B Ω expr) (h : T B (expr :: Ω) expr) {n} :
      D ⟨expr :: Ω,FamilyFormation.below expr hs,
          ask (under r) (under d) f t (applied c) (reopenUnder expr h) n⟩ →
      Needed D ⟨Ω,hs,ask r d (field (shift head w) (swapFirst f)) (field w t) c h (field w n)⟩
  | recursive {Ω : List (Ty H V)} {hs : Facts Judged B Ω} (d : T B Ω head)
      (b : T B (head :: Ω) expr) (w : T B Ω expr) {f : T B (head :: expr :: Ω) expr}
      {t : T B (expr :: Ω) expr} (c : T B Ω expr) (h : T B (expr :: Ω) expr)
      (z : T B Ω head) (p : T B Ω expr) {e v : T B (expr :: expr :: Ω) expr} {n} :
      D ⟨expr :: Ω,FamilyFormation.below expr hs,
          RecursiveOccurrences.ask (reopenUnder expr b) (.var .zero) (under z) (under p) e v⟩ →
      D ⟨expr :: Ω,FamilyFormation.below expr hs,
          ask recurs (under d) f t (applied c)
            (add (reopenUnder expr h) (substitute e (under p))) n⟩ →
      Needed D ⟨Ω,hs,ask recurs d (field b (swapFirst f)) (field w t) c h (field w n)⟩
  | finish {Ω : List (Ty H V)} {hs : Facts Judged B Ω} (r : T B Ω recTy)
      {d f} (w c : T B Ω expr) (h : T B (expr :: Ω) expr) {p i} :
      D ⟨Ω,hs,AtMotive.ask f d p i⟩ →
      Needed D ⟨Ω,hs,ask r d f w c h (substitute h (atIndex i p c))⟩

theorem introductions : ReadingOf (B := B) (judgment% "minor") sites Needed where
  cover := ⟨by kernel_reflexivity,by simp⟩
  weaken := by
    intro _ _ lift _ step
    cases step with
    | plain r d w c h sub => exact .plain r d w c h (lift _ sub)
    | recursive d b w c h z p arg sub => exact .recursive d b w c h z p (lift _ arg) (lift _ sub)
    | finish r w c h sub => exact .finish r w c h (lift _ sub)
  exactRead := by
    intro C D
    rw [Introductions.selected read (by kernel_reflexivity) C D]
    simp only [allSites,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    constructor
    · rintro ⟨ordinary,call,last⟩ u step
      cases step with
      | @plain Ω hs r d w f t c h n sub =>
        exact (plain_use hs noSorts
          (Fin.cons (kernel! r) (Fin.cons (kernel! d)
          (Fin.cons (kernel! w) (Fin.cons (kernel! f)
          (four (kernel! t) (kernel! c) (kernel! h) (kernel! n))))))).mp
          (ordinary _ _ _ hs) sub
      | @recursive Ω hs d b w f t c h z p e v n arg sub =>
        exact (recursive_use hs noSorts
          (Fin.cons (kernel! d) (Fin.cons (kernel! b)
          (Fin.cons (kernel! w) (Fin.cons (kernel! f)
          (Fin.cons (kernel! t) (Fin.cons (kernel! c)
          (Fin.cons (kernel! h) (Fin.cons (kernel! z)
          (four (kernel! p) (kernel! e) (kernel! v) (kernel! n))))))))))).mp
          (call _ _ _ hs) ⟨arg,sub⟩
      | @finish Ω hs r d f w c h p i sub =>
        exact (finish_use hs noSorts
          (Fin.cons (kernel! r) (Fin.cons (kernel! d)
          (Fin.cons (kernel! f) (Fin.cons (kernel! w)
          (four (kernel! c) (kernel! h) (kernel! p) (kernel! i))))))).mp
          (last _ _ _ hs) sub
    · intro use
      exact ⟨fun _ σ θ hs => (plain_use hs σ θ).mpr (fun s => use (.plain _ _ _ _ _ s)),
        fun _ σ θ hs => (recursive_use hs σ θ).mpr (fun s => use (.recursive _ _ _ _ _ _ _ s.1 s.2)),
        fun _ σ θ hs => (finish_use hs σ θ).mpr (fun s => use (.finish _ _ _ _ s))⟩

abbrev Clear (a : J B Γ) := Introductions.Clear (judgment% "minor") a

variable {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Γ}
    (clean : ∀ a, A a → Clear a) (quiet : ∀ a ∈ hs, Clear a)

include clean quiet

theorem recovers_iff (r : T B Γ recTy) (d : T B Γ head) (f : T B (head :: Γ) expr)
    (t c : T B Γ expr) (h : T B (expr :: Γ) expr) (n : T B Γ expr) :
    From A ⟨Γ,hs,ask r d f t c h n⟩ ↔ Needed (From A) ⟨Γ,hs,ask r d f t c h n⟩ :=
  introductions.recover clean quiet rfl

end MinorInputs
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
