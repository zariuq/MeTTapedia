module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ContainerInstance
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RepeatedRows
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Expanding a nested family at its source

Each group starts with the first member of a previously declared
container. The fresh view and the applied view converge at the table
of constructors, where the accumulated open suffix receives Done.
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

namespace NestedExpansion
open ConstructorLookup (pos done)
open ConstructorFormation (repeatAt formsAt forms repeats endAt)
open DeclaredFeatures (recTy)
open Elimination (block whereAt)
open UnseenValues (head saysAt headSays)
open InductiveAdmission (abstractHead firstAt declarationAt declaration)
open ContainerInstance (beneath substitute)
open BlockFormation (nestedAt)
open MutualFeatures (nested)
open Introductions (Predicate ReadingOf)

def sites : List Nat := evaluated%
  (["NestedCopy","NestedWhere"].map names.idxOf)

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)}

noncomputable section

def tailFunction (x : T B (seqTy :: Γ) seqTy) : T B Γ (.arrow seqTy seqTy) :=
  .op (.inl ⟨.lambda seqTy seqTy,rfl⟩)
    (kernel! (show Args (ParametricSource.ParameterTerms Terms B) [([seqTy],seqTy)] Γ from
      .cons x .nil))

def askAt (τ : Parameter [] → Ty H V)
    (l : T B Γ level) (e : T B Γ elimination) (b v : T B Γ block)
    (x : T B (seqTy :: Γ) seqTy) : J B Γ :=
  ⟨⟨.inl (judgment% "nested"),τ⟩,.cons l (.cons e (.cons b (.cons v (.cons (tailFunction x) .nil))))⟩

def copyAt (τ : Parameter [] → Ty H V)
    (l : T B Γ level) (e : T B Γ elimination) (g : T B Γ head) (k : T B Γ pos)
    (q : T B (head :: Γ) expr) (i b v : T B Γ block) (x : T B (seqTy :: Γ) seqTy) : J B Γ :=
  ⟨⟨.inl (judgment% "copy"),τ⟩,.cons l (.cons e (.cons g (.cons k
    (.cons (abstractHead q) (.cons i (.cons b (.cons v (.cons (tailFunction x) .nil))))))))⟩

def plainAt (τ : Parameter [] → Ty H V) (e : T B Γ elimination) : J B Γ :=
  ⟨⟨.inl (judgment% "plain"),τ⟩,.cons e .nil⟩

abbrev ask (l : T B Γ level) (e : T B Γ elimination) (b v : T B Γ block)
    (x : T B (seqTy :: Γ) seqTy) := askAt noSorts l e b v x

abbrev copy (l : T B Γ level) (e : T B Γ elimination) (g : T B Γ head) (k : T B Γ pos)
    (q : T B (head :: Γ) expr) (i b v : T B Γ block) (x : T B (seqTy :: Γ) seqTy) :=
  copyAt noSorts l e g k q i b v x

abbrev sourceRules : List (Scheme H ParametricDecode.Rule) := part logicText.rules sites
abbrev Rule := Reading (withRules logicText sourceRules)

def beginCopy : Rule :=
  let E := beneath (selection := sourceRules) [("V",[expr]),("X",[seqTy]),("q",[head])] <|
    scope (names := []) [("l",level),("E",elimination),("B",block),("F",expr),
      ("T",expr),("V",.arrow expr block),("X",.arrow seqTy seqTy),("g",head),
      ("q",.arrow head expr),("I",block),("n",level),("O",elimination),
      ("r",recTy),("A",block)]
    [("q",1),("q",1),("V",1),("X",1),("V",1),("X",1),("l",0),
      ("E",0),("B",0),("F",0),("T",0),("V",0),("X",0),("g",0),
      ("q",0),("I",0),("n",0),("O",0),("r",0),("A",0)]
  let l : T (unknowns E) [] level := .op (.inr (.mk (0 : Fin 14))) .nil
  let e : T (unknowns E) [] elimination := .op (.inr (.mk (1 : Fin 14))) .nil
  let b : T (unknowns E) [] block := .op (.inr (.mk (2 : Fin 14))) .nil
  let f : T (unknowns E) [] expr := .op (.inr (.mk (3 : Fin 14))) .nil
  let t : T (unknowns E) [] expr := .op (.inr (.mk (4 : Fin 14))) .nil
  let v {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω block :=
    .op (.inr (.mk (5 : Fin 14))) (.cons x .nil)
  let x {Ω} (x : T (unknowns E) Ω seqTy) : T (unknowns E) Ω seqTy :=
    .op (.inr (.mk (6 : Fin 14))) (.cons x .nil)
  let g : T (unknowns E) [] head := .op (.inr (.mk (7 : Fin 14))) .nil
  let q {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (8 : Fin 14))) (.cons x .nil)
  let i : T (unknowns E) [] block := .op (.inr (.mk (9 : Fin 14))) .nil
  let n : T (unknowns E) [] level := .op (.inr (.mk (10 : Fin 14))) .nil
  let o : T (unknowns E) [] elimination := .op (.inr (.mk (11 : Fin 14))) .nil
  let r : T (unknowns E) [] recTy := .op (.inr (.mk (12 : Fin 14))) .nil
  let a : T (unknowns E) [] block := .op (.inr (.mk (13 : Fin 14))) .nil
  let body := nested f t (v (.var .zero))
  .mk [] E ([premise [] (ContainerInstance.ask f g (firstAt noSorts) (q (.var .zero)) i),
    premise [] (headSays g (declaration n o r a)),premise [] (EliminationTags.ask .plain o),
    premise [] (copy l e g (firstAt noSorts) (q (.var .zero)) i b body (x (.var .zero)))],
    ask l e b body (x (.var .zero)))

def finishCopy : Rule :=
  let E := scope (names := []) [("l",level),("E",elimination),("G",seqTy),("H",seqTy),
      ("R",seqTy),("S",seqTy),("X",.arrow seqTy seqTy)]
    [("X",1),("X",1),("l",0),("E",0),("G",0),("H",0),("R",0),
      ("S",0),("X",0)]
  let l : T (unknowns E) [] level := .op (.inr (.mk (0 : Fin 7))) .nil
  let e : T (unknowns E) [] elimination := .op (.inr (.mk (1 : Fin 7))) .nil
  let g : T (unknowns E) [] seqTy := .op (.inr (.mk (2 : Fin 7))) .nil
  let h : T (unknowns E) [] seqTy := .op (.inr (.mk (3 : Fin 7))) .nil
  let r : T (unknowns E) [] seqTy := .op (.inr (.mk (4 : Fin 7))) .nil
  let s : T (unknowns E) [] seqTy := .op (.inr (.mk (5 : Fin 7))) .nil
  let x {Ω} (x : T (unknowns E) Ω seqTy) : T (unknowns E) Ω seqTy :=
    .op (.inr (.mk (6 : Fin 7))) (.cons x .nil)
  .mk [] E ([premise [] (forms l e g (repeats r)),premise [] (RepeatedTail.ask h s),
    premise [] (RepeatedRows.ask l e r s (x done))],
    ask l e (whereAt noSorts g) (whereAt noSorts h) (x (.var .zero)))

abbrev allSites := [beginCopy,finishCopy]

theorem read : readings (withRules logicText sourceRules) = .ok allSites := by kernel_reflexivity

end

variable [DecidableEq V] {C : GuardedPremises.Interpretation B} {D : Predicate B}
section
variable (hs : Facts Judged B Γ) (σ : Parameter [] → Ty H V)

private theorem four_premises {α : Type} {P : α → Prop} {a b c d : α} :
    (∀ p ∈ [a,b,c,d], P p) ↔ P a ∧ P b ∧ P c ∧ P d := by simp

theorem begin_use (θ : Given beginCopy σ B Γ) :
    let l : T B Γ level := kernel! θ (0 : Fin 14)
    let e : T B Γ elimination := kernel! θ (1 : Fin 14)
    let b : T B Γ block := kernel! θ (2 : Fin 14)
    let f : T B Γ expr := kernel! θ (3 : Fin 14)
    let t : T B Γ expr := kernel! θ (4 : Fin 14)
    let v : T B (expr :: Γ) block := kernel! θ (5 : Fin 14)
    let x : T B (seqTy :: Γ) seqTy := kernel! θ (6 : Fin 14)
    let g : T B Γ head := kernel! θ (7 : Fin 14)
    let q : T B (head :: Γ) expr := kernel! θ (8 : Fin 14)
    let i : T B Γ block := kernel! θ (9 : Fin 14)
    let n : T B Γ level := kernel! θ (10 : Fin 14)
    let o : T B Γ elimination := kernel! θ (11 : Fin 14)
    let r : T B Γ recTy := kernel! θ (12 : Fin 14)
    let a : T B Γ block := kernel! θ (13 : Fin 14)
    Goes C D hs beginCopy σ θ ↔
      (D ⟨Γ,hs,ContainerInstance.ask f g (firstAt noSorts) q i⟩ ∧
       D ⟨Γ,hs,headSays g (declaration n o r a)⟩ ∧ D ⟨Γ,hs,EliminationTags.ask .plain o⟩ ∧
       D ⟨Γ,hs,copy l e g (firstAt noSorts) q i b (nested f t v) x⟩ →
       D ⟨Γ,hs,ask l e b (nested f t v) x⟩) := by
  intro l e b f t v x g q i n o r a
  refine imp_congr (four_premises.trans (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_)
      (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,ContainerInstance.askAt (image σ) (written f) (written g)
      (firstAt (image σ)) (writtenAtVar q) (written i)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq,writtenAtVar_eq])
  · exact .trans (b := ⟨Γ,writtenHyps hs,saysAt (image σ) (written g)
      (declarationAt (image σ) (written n) (written o) (written r) (written a))⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨Γ,writtenHyps hs,plainAt (image σ) (written o)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq]; rfl)
  · exact .trans (b := ⟨Γ,writtenHyps hs,copyAt (image σ) (written l) (written e)
      (written g) (firstAt (image σ)) (writtenAtVar q) (written i) (written b)
      (nestedAt (image σ) (written f) (written t) (writtenAtVar v)) (writtenAtVar x)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq,writtenAtVar_eq]; rfl)
  · exact .trans (b := askAt (image σ) (written l) (written e) (written b)
      (nestedAt (image σ) (written f) (written t) (writtenAtVar v)) (writtenAtVar x))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenAtVar_eq]; rfl)

theorem finish_use (θ : Given finishCopy σ B Γ) :
    let l : T B Γ level := kernel! θ (0 : Fin 7)
    let e : T B Γ elimination := kernel! θ (1 : Fin 7)
    let g : T B Γ seqTy := kernel! θ (2 : Fin 7)
    let h : T B Γ seqTy := kernel! θ (3 : Fin 7)
    let r : T B Γ seqTy := kernel! θ (4 : Fin 7)
    let s : T B Γ seqTy := kernel! θ (5 : Fin 7)
    let x : T B (seqTy :: Γ) seqTy := kernel! θ (6 : Fin 7)
    Goes C D hs finishCopy σ θ ↔
      (D ⟨Γ,hs,forms l e g (repeats r)⟩ ∧ D ⟨Γ,hs,RepeatedTail.ask h s⟩ ∧
        D ⟨Γ,hs,RepeatedRows.ask l e r s (substitute x done)⟩ →
       D ⟨Γ,hs,ask l e (whereAt noSorts g) (whereAt noSorts h) x⟩) := by
  intro l e g h r s x
  refine imp_congr (forall_three.trans (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_))))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,formsAt (image σ) (written l) (written e)
      (written g) (repeatAt (image σ) (written r))⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨Γ,writtenHyps hs,RepeatedTail.askAt (image σ) (written h) (written s)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨Γ,writtenHyps hs,RepeatedRows.askAt (image σ) (written l) (written e)
      (written r) (written s) (writtenAt (endAt (image σ)) x)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq,writtenAt_eq]; rfl)
  · exact .trans (b := askAt (image σ) (written l) (written e)
      (whereAt (image σ) (written g)) (whereAt (image σ) (written h)) (writtenAtVar x))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenAtVar_eq])

end


inductive Needed (D : Predicate B) : Predicate B
  | start {Ω : List (Ty H V)} {hs : Facts Judged B Ω} {l e b f t v x g q i n o r a} :
      D ⟨Ω,hs,ContainerInstance.ask f g (firstAt noSorts) q i⟩ →
      D ⟨Ω,hs,headSays g (declaration n o r a)⟩ → D ⟨Ω,hs,EliminationTags.ask .plain o⟩ →
      D ⟨Ω,hs,copy l e g (firstAt noSorts) q i b (nested f t v) x⟩ →
      Needed D ⟨Ω,hs,ask l e b (nested f t v) x⟩
  | endBlock {Ω : List (Ty H V)} {hs : Facts Judged B Ω} {l e g h r s x} :
      D ⟨Ω,hs,forms l e g (repeats r)⟩ → D ⟨Ω,hs,RepeatedTail.ask h s⟩ →
      D ⟨Ω,hs,RepeatedRows.ask l e r s (substitute x done)⟩ →
      Needed D ⟨Ω,hs,ask l e (whereAt noSorts g) (whereAt noSorts h) x⟩

private def fourteen {P : Fin 14 → Type}
    (a0 : P 0) (a1 : P 1) (a2 : P 2) (a3 : P 3) (a4 : P 4) (a5 : P 5)
    (a6 : P 6) (a7 : P 7) (a8 : P 8) (a9 : P 9) (a10 : P 10) (a11 : P 11)
    (a12 : P 12) (a13 : P 13) :
    ∀ x, P x := fun
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5
  | 6 => a6 | 7 => a7 | 8 => a8 | 9 => a9 | 10 => a10 | 11 => a11
  | 12 => a12 | 13 => a13

private def seven {P : Fin 7 → Type}
    (a0 : P 0) (a1 : P 1) (a2 : P 2) (a3 : P 3) (a4 : P 4) (a5 : P 5)
    (a6 : P 6) :
    ∀ x, P x := fun
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5
  | 6 => a6

theorem introductions : ReadingOf (B := B) (judgment% "nested") sites Needed where
  cover := ⟨by kernel_reflexivity,by simp⟩
  weaken := by
    intro _ _ lift _ step
    cases step with
    | start i s p c => exact .start (lift _ i) (lift _ s) (lift _ p) (lift _ c)
    | endBlock a b c => exact .endBlock (lift _ a) (lift _ b) (lift _ c)
  exactRead := by
    intro C D
    rw [Introductions.selected read (by kernel_reflexivity) C D]
    simp only [allSites,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    constructor
    · rintro ⟨first,last⟩ q step
      cases step with
      | @start Ω hs l e b f t v x g q i n o r a instantiated declared modeAllowed pending =>
        exact (begin_use hs noSorts (fourteen (kernel! l) (kernel! e) (kernel! b) (kernel! f)
          (kernel! t) (kernel! v) (kernel! x) (kernel! g) (kernel! q) (kernel! i)
          (kernel! n) (kernel! o) (kernel! r) (kernel! a))).mp (first _ _ _ hs)
            ⟨instantiated,declared,modeAllowed,pending⟩
      | @endBlock Ω hs l e g h r s x formed picked restored =>
        exact (finish_use hs noSorts (seven (kernel! l) (kernel! e) (kernel! g) (kernel! h)
          (kernel! r) (kernel! s) (kernel! x))).mp (last _ _ _ hs) ⟨formed,picked,restored⟩
    · intro step
      exact ⟨fun _ σ θ hs => (begin_use hs σ θ).mpr (fun h => step (.start h.1 h.2.1 h.2.2.1 h.2.2.2)),
        fun _ σ θ hs => (finish_use hs σ θ).mpr (fun h => step (.endBlock h.1 h.2.1 h.2.2))⟩

abbrev Clear (a : J B Γ) := Introductions.Clear (judgment% "nested") a

variable {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Γ}
    (clean : ∀ a, A a → Clear a) (quiet : ∀ a ∈ hs, Clear a)
    (l : T B Γ level) (e : T B Γ elimination)

include clean quiet

theorem recovers_iff (b v : T B Γ block) (x : T B (seqTy :: Γ) seqTy) :
    From A ⟨Γ,hs,ask l e b v x⟩ ↔ Needed (From A) ⟨Γ,hs,ask l e b v x⟩ :=
  introductions.recover clean quiet rfl

theorem begin_iff (b : T B Γ block) (f t : T B Γ expr) (v : T B (expr :: Γ) block)
    (x : T B (seqTy :: Γ) seqTy) :
    From A ⟨Γ,hs,ask l e b (nested f t v) x⟩ ↔ ∃ g q i n o r a,
      From A ⟨Γ,hs,ContainerInstance.ask f g (firstAt noSorts) q i⟩ ∧
      From A ⟨Γ,hs,headSays g (declaration n o r a)⟩ ∧ From A ⟨Γ,hs,EliminationTags.ask .plain o⟩ ∧
      From A ⟨Γ,hs,copy l e g (firstAt noSorts) q i b (nested f t v) x⟩ := by
  rw [recovers_iff clean quiet]
  constructor
  · intro step
    cases step with
    | start i s p c => exact ⟨_,_,_,_,_,_,_,i,s,p,c⟩
  · rintro ⟨_,_,_,_,_,_,_,i,s,p,c⟩
    exact .start i s p c

theorem end_iff (g h : T B Γ seqTy) (x : T B (seqTy :: Γ) seqTy) :
    From A ⟨Γ,hs,ask l e (whereAt noSorts g) (whereAt noSorts h) x⟩ ↔ ∃ r s,
      From A ⟨Γ,hs,forms l e g (repeats r)⟩ ∧ From A ⟨Γ,hs,RepeatedTail.ask h s⟩ ∧
      From A ⟨Γ,hs,RepeatedRows.ask l e r s (substitute x done)⟩ := by
  rw [recovers_iff clean quiet]
  constructor
  · intro step
    cases step with
    | endBlock f s r => exact ⟨_,_,f,s,r⟩
  · rintro ⟨_,_,f,s,r⟩
    exact .endBlock f s r


open ContainerInstance (applyArgs underHead Consumes shift)
open ConstructorLookup (Row)
open RepeatedRows (Item group Aligned Admissible)

noncomputable section

def raised (item : Item B Γ) : Item B (seqTy :: Γ) :=
  (shift seqTy item.1,shift seqTy item.2)

/-- The accumulated constructor groups are an open term with one
place for a further table. -/
def prepend (rows : List (List (Item B Γ))) : T B (seqTy :: Γ) seqTy :=
  (rows.map (List.map raised)).foldr group (.var .zero)

end

omit clean quiet [DecidableEq V] in
theorem supply_group (items : List (Item B Γ)) (tail : T B (seqTy :: Γ) seqTy)
    (value : T B Γ seqTy) :
    substitute (group (items.map raised) tail) value =
      group items (substitute tail value) := by
  induction items with
  | nil => rfl
  | cons p xs ih =>
    change RepeatedRows.row (substitute (shift seqTy p.1) value) (substitute (shift seqTy p.2) value)
      (substitute (group (xs.map raised) tail) value) = RepeatedRows.row p.1 p.2 (group xs (substitute tail value))
    rw [ih,show substitute (shift seqTy p.1) value = p.1 from inst_weaken _ _,
      show substitute (shift seqTy p.2) value = p.2 from inst_weaken _ _]

omit clean quiet [DecidableEq V] in
theorem supply (rows : List (List (Item B Γ))) (value : T B Γ seqTy) :
    substitute (prepend rows) value = rows.foldr group value := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    change substitute (group (row.map raised) (prepend rows)) value = _
    rw [supply_group,ih,List.foldr_cons]

theorem finish_tables
    (formed : ∀ a, A a → ConstructorFormation.Clear a)
    (scope : ∀ a ∈ hs, ConstructorFormation.Clear a)
    (visible : ∀ a, A a → RepeatedTail.Clear a)
    (locals : ∀ a ∈ hs, RepeatedTail.Clear a)
    (checked : ∀ a, A a → RepeatedRows.Clear a)
    (present : ∀ a ∈ hs, RepeatedRows.Clear a)
    (left right : List (Row B Γ)) (fresh actual stored : List (List (Item B Γ))) :
    From A ⟨Γ,hs,ask l e
      (whereAt noSorts (left.foldr Row.write (repeats (RepeatedRows.table fresh))))
      (whereAt noSorts (right.foldr Row.write (repeats (RepeatedRows.table actual)))) (prepend stored)⟩ ↔
      (∀ a ∈ left, ConstructorFormation.RowReady (From A) hs l e a) ∧
        Aligned (Aligned (Admissible (From A) hs l e)) fresh actual stored := by
  rw [end_iff clean quiet,supply]
  constructor
  · rintro ⟨r,s,first,second,rest⟩
    obtain ⟨ready,rfl,rfl⟩ := (RepeatedTail.boundary_iff visible locals formed scope
      l e left right _ _ r s).mp ⟨first,second⟩
    exact ⟨ready,(RepeatedRows.table_iff checked present l e _ _ _).mp rest⟩
  · rintro ⟨ready,aligned⟩
    have pair := (RepeatedTail.boundary_iff visible locals formed scope l e left right
      (RepeatedRows.table fresh) (RepeatedRows.table actual) _ _).mpr ⟨ready,rfl,rfl⟩
    exact ⟨_,_,pair.1,pair.2,(RepeatedRows.table_iff checked present l e _ _ _).mpr aligned⟩

theorem requires_repeats
    (visible : ∀ a, A a → RepeatedTail.Clear a) (locals : ∀ a ∈ hs, RepeatedTail.Clear a)
    (g : T B Γ seqTy) (right : List (Row B Γ)) (x : T B (seqTy :: Γ) seqTy) :
    ¬ From A ⟨Γ,hs,ask l e (whereAt noSorts g)
      (whereAt noSorts (ConstructorLookup.tableOfRows right)) x⟩ := by
  rw [end_iff clean quiet]
  rintro ⟨_,s,_,hit,_⟩
  exact RepeatedTail.no_tail visible locals right s hit

open UnseenValues (const)
open InductiveAdmission (memberAt)

theorem first_member (known : ∀ a, A a → ContainerInstance.Clear a)
    (localFacts : ∀ a ∈ hs, ContainerInstance.Clear a)
    (b : T B Γ block) (g : T B Γ head) (k : T B Γ pos)
    (xs : List (T B Γ expr)) (t : T B Γ expr) (v : T B (expr :: Γ) block)
    (x : T B (seqTy :: Γ) seqTy)
    (step : From A ⟨Γ,hs,ask l e b (nested (applyArgs (const (memberAt noSorts g k)) xs) t v) x⟩) :
    k = firstAt noSorts ∧ ∃ n o r a i,
      From A ⟨Γ,hs,headSays g (declaration n o r a)⟩ ∧ Consumes a xs i ∧
      From A ⟨Γ,hs,copy l e g k (underHead xs) i b
        (nested (applyArgs (const (memberAt noSorts g k)) xs) t v) x⟩ := by
  obtain ⟨h,q,i,_,_,_,_,seen,_,_,next⟩ := (begin_iff clean quiet l e _ _ _ _ _).mp step
  obtain ⟨rfl,same,rfl,n,o,r,a,published,params⟩ :=
    (ContainerInstance.spine_iff known localFacts g h k _ xs q i).mp seen
  exact ⟨same,n,o,r,a,i,published,params,by subst k; exact next⟩


/-- With a single visible scheme at g, the two uses of says in a
nested expansion select the same declaration, including its mode. -/
theorem anchored (known : ∀ a, A a → ContainerInstance.Clear a)
    (localFacts : ∀ a ∈ hs, ContainerInstance.Clear a)
    (b : T B Γ block) (g : T B Γ head) (k : T B Γ pos)
    (xs : List (T B Γ expr)) (t : T B Γ expr) (v : T B (expr :: Γ) block)
    (x : T B (seqTy :: Γ) seqTy)
    {n : T B Γ level} {o : T B Γ elimination} {r : T B Γ recTy} {a : T B Γ block}
    (source : ∀ s, From A ⟨Γ,hs,headSays g s⟩ ↔ s = declaration n o r a) :
    From A ⟨Γ,hs,ask l e b (nested (applyArgs (const (memberAt noSorts g k)) xs) t v) x⟩ ↔
      k = firstAt noSorts ∧ From A ⟨Γ,hs,EliminationTags.ask .plain o⟩ ∧
        ∃ i, Consumes a xs i ∧ From A ⟨Γ,hs,copy l e g k (underHead xs) i b
          (nested (applyArgs (const (memberAt noSorts g k)) xs) t v) x⟩ := by
  rw [begin_iff clean quiet]
  constructor
  · rintro ⟨h,q,i,_,_,_,_,obtainType,seen,allowed,step⟩
    obtain ⟨rfl,same,rfl,_,_,_,_,look,params⟩ :=
      (ContainerInstance.spine_iff known localFacts g h k _ xs q i).mp obtainType
    cases (source _).mp look
    cases (source _).mp seen
    subst k
    exact ⟨rfl,allowed,_,params,step⟩
  · rintro ⟨rfl,allowed,i,params,step⟩
    have lookup := (source _).mpr rfl
    exact ⟨g,underHead xs,i,n,o,r,a,(ContainerInstance.spine_iff known localFacts
      g g _ _ xs _ _).mpr ⟨rfl,rfl,rfl,_,_,_,_,lookup,params⟩,lookup,allowed,step⟩

omit clean quiet in
/-- The extra place in the accumulated table is a real binder. The
identity continuation of the initial nested request is exactly the
one given by the authored introduction of formed. -/
theorem entrance {f t : T B Γ expr} {v : T B (expr :: Γ) block}
    (clear : ∀ a, A a → BlockFormation.Clear a)
    (locals : ∀ a ∈ hs, BlockFormation.Clear a) :
    From A ⟨Γ,hs,BlockFormation.formed l e (nested f t v)⟩ ↔
    From A ⟨Γ,hs,ask l e (nested f t v) (nested f t v) (prepend [])⟩ := by
  rw [BlockFormation.recovers_iff clear locals]
  constructor
  · intro step
    cases step with
    | auxiliary h => exact h
  · exact fun h => .auxiliary h

end NestedExpansion
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
