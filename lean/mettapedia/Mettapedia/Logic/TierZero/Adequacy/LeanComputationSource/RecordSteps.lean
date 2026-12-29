module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecordInstances
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Exhaustive cases for the record judgments

Each description is derived from all introductions of a judgment.
It can be used both to build a derivation and to decompose any
answer from a context that only supplies the permitted facts.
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

namespace RecordSteps

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open GuardedPremises (Query Facts unit empty)
open CodedDerivations
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open scoped UnseenValues
open Articles (name)
open UnseenValues (head declared atLevel declaredAt atLevelAt sameLevel sameLevelAt headSays saysAt)
open ConstructorLookup (seqTy eta after ctor stop marker flag)
open ConstructorFormation (entryAt closeAt)
open CopiedConstructors (nameAt nextAt)
open InductiveAdmission (abstractHead memberAt firstAt declarationAt declaration)
open DeclaredFeatures (recTy)
open EquationPermission (elimination)
open Elimination (block whereAt formerAt markedAt oneAt)
open BlockFormation (nestedAt)
open AppliedFamily (appAt)
open ContainerInstance (beneath substitute)
open ProjectionInputs (structureAt earlierAt record earlier Rule rulesAt)
open RecordSources
open Introductions (Predicate ReadingOf)
open RecordInstances
open Ordinary (From)

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)}

inductive Root (D : Predicate B) : Predicate B
  | start {Ω : List (Ty H V)} {hs : Facts Judged B Ω}
      (c : T B Ω name) :
      Root D ⟨Ω, hs, named (declared c) c⟩
  | more {Ω : List (Ty H V)} {hs : Facts Judged B Ω}
      (h : T B Ω head) (l : T B Ω level) (c : T B Ω name) :
      D ⟨Ω, hs, named h c⟩ →
      Root D ⟨Ω, hs, named (atLevel h l) c⟩

variable [DecidableEq V] in
theorem root_steps : ReadingOf (B := B) (judgment% "named") rootSites Root where
  cover := ⟨by kernel_reflexivity, by simp⟩
  weaken := by
    intro _ _ lift _ step
    cases step with
    | start c =>
      exact .start c
    | more h l c h0 =>
      exact .more h l c (lift _ h0)
  exactRead := by
    intro C D
    rw [Introductions.selected root_read (by kernel_reflexivity) C D]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    constructor
    · rintro ⟨case0, case1⟩ q step
      cases step with
      | @start Ω hs c =>
        exact (start_use hs noSorts
          (one (kernel! c))).mp
          (case0 _ _ _ hs)
      | @more Ω hs h l c h0 =>
        exact (more_use hs noSorts
          (three (kernel! h) (kernel! l) (kernel! c))).mp
          (case1 _ _ _ hs) h0
    · intro use
      exact ⟨fun _ σ θ hs => (start_use hs σ θ).mpr
          (use (.start _)),
        fun _ σ θ hs => (more_use hs σ θ).mpr
          (fun h => use (.more _ _ _ h))⟩

inductive Rows (D : Predicate B) : Predicate B
  | family {Ω : List (Ty H V)} {hs : Facts Judged B Ω}
      (h : T B Ω head) (k : T B Ω pos) (p : T B (head :: Ω) expr) (t : T B Ω expr)
      (b : T B (expr :: Ω) block) (cs : T B Ω seqTy) :
      D ⟨Ω, hs, rows h (following k) p (substitute b (substitute p (memberAt noSorts h k))) cs⟩ →
      Rows D ⟨Ω, hs, rows h k p (formerAt noSorts t b) cs⟩
  | finish {Ω : List (Ty H V)} {hs : Facts Judged B Ω}
      (h : T B Ω head) (k : T B Ω pos) (p : T B (head :: Ω) expr) (cs : T B Ω seqTy) :
      Rows D ⟨Ω, hs, rows h k p (whereAt noSorts cs) cs⟩
  | nested {Ω : List (Ty H V)} {hs : Facts Judged B Ω}
      (h : T B Ω head) (k : T B Ω pos) (p : T B (head :: Ω) expr) (f t : T B Ω expr)
      (b : T B (expr :: Ω) block) (cs : T B Ω seqTy) :
      D ⟨Ω, hs, rows h (following k) p (substitute b f) cs⟩ →
      Rows D ⟨Ω, hs, rows h k p (nestedAt noSorts f t b) cs⟩

variable [DecidableEq V] in
theorem rows_steps : ReadingOf (B := B) (judgment% "inside") rowsSites Rows where
  cover := ⟨by kernel_reflexivity, by simp⟩
  weaken := by
    intro _ _ lift _ step
    cases step with
    | family h k p t b cs h0 =>
      exact .family h k p t b cs (lift _ h0)
    | finish h k p cs =>
      exact .finish h k p cs
    | nested h k p f t b cs h0 =>
      exact .nested h k p f t b cs (lift _ h0)
  exactRead := by
    intro C D
    rw [Introductions.selected rows_read (by kernel_reflexivity) C D]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    constructor
    · rintro ⟨case0, case1, case2⟩ q step
      cases step with
      | @family Ω hs h k p t b cs h0 =>
        exact (family_use hs noSorts
          (Fin.cons (kernel! h) (Fin.cons (kernel! k)
            (four (kernel! p) (kernel! t) (kernel! b) (kernel! cs))))).mp
          (case0 _ _ _ hs) h0
      | @finish Ω hs h k p cs =>
        exact (finish_use hs noSorts
          (four (kernel! h) (kernel! k) (kernel! p) (kernel! cs))).mp
          (case1 _ _ _ hs)
      | @nested Ω hs h k p f t b cs h0 =>
        exact (nested_use hs noSorts
          (Fin.cons (kernel! h)
            (Fin.cons (kernel! k) (Fin.cons (kernel! p)
            (four (kernel! f) (kernel! t) (kernel! b) (kernel! cs)))))).mp
          (case2 _ _ _ hs) h0
    · intro use
      exact ⟨fun _ σ θ hs => (family_use hs σ θ).mpr
          (fun h => use (.family _ _ _ _ _ _ h)),
        fun _ σ θ hs => (finish_use hs σ θ).mpr
          (use (.finish _ _ _ _)),
        fun _ σ θ hs => (nested_use hs σ θ).mpr
          (fun h => use (.nested _ _ _ _ _ _ _ h))⟩

inductive Inferred (D : Predicate B) : Predicate B
  | fromBlock {Ω : List (Ty H V)} {hs : Facts Judged B Ω}
      (s : T B Ω expr) (g : T B Ω head) (k : T B Ω pos) (q : T B (head :: Ω) expr)
      (b : T B Ω block) (c : T B Ω name) (cs : T B Ω seqTy) (l : T B Ω level) (e : T B Ω elimination) (r : T B Ω recTy) (init : T B Ω block) (t : T B Ω expr) (rest : T B Ω seqTy) :
      D ⟨Ω, hs, ContainerInstance.ask s g k q b⟩ →
      D ⟨Ω, hs, headSays g (declaration l e r init)⟩ →
      D ⟨Ω, hs, EliminationTags.ask .earlier e⟩ →
      D ⟨Ω, hs, named g c⟩ →
      D ⟨Ω, hs, rows g first q b cs⟩ →
      D ⟨Ω, hs, after k cs (ctor t (stop rest))⟩ →
      Inferred D ⟨Ω, hs, earlier s c k (substitute q (nameAt noSorts g k first)) t l⟩
  | index {Ω : List (Ty H V)} {hs : Facts Judged B Ω}
      (f i : T B Ω expr) (c : T B Ω name) (k : T B Ω pos) (b t : T B Ω expr) (l : T B Ω level) :
      D ⟨Ω, hs, earlier f c k b t l⟩ →
      Inferred D ⟨Ω, hs, earlier (appAt noSorts f i) c k b t l⟩

variable [DecidableEq V] in
theorem inferred_steps : ReadingOf (B := B) (judgment% "earlierRecord") inferredSites Inferred where
  cover := ⟨by kernel_reflexivity, by simp⟩
  weaken := by
    intro _ _ lift _ step
    cases step with
    | fromBlock s g k q b c cs l e r init t rest h0 h1 h2 h3 h4 h5 =>
      exact .fromBlock s g k q b c cs l e r init t rest (lift _ h0) (lift _ h1) (lift _ h2) (lift _ h3) (lift _ h4) (lift _ h5)
    | index f i c k b t l h0 =>
      exact .index f i c k b t l (lift _ h0)
  exactRead := by
    intro C D
    rw [Introductions.selected inferred_read (by kernel_reflexivity) C D]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    constructor
    · rintro ⟨case0, case1⟩ q step
      cases step with
      | @fromBlock Ω hs s g k q b c cs l e r init t rest h0 h1 h2 h3 h4 h5 =>
        exact (fromBlock_use hs noSorts
          (Fin.cons (kernel! s)
            (Fin.cons (kernel! g) (Fin.cons (kernel! k)
            (Fin.cons (kernel! q) (Fin.cons (kernel! b)
            (Fin.cons (kernel! c) (Fin.cons (kernel! cs)
            (Fin.cons (kernel! l) (Fin.cons (kernel! e)
            (four (kernel! r) (kernel! init) (kernel! t) (kernel! rest)))))))))))).mp
          (case0 _ _ _ hs) ⟨h0, h1, h2, h3, h4, h5⟩
      | @index Ω hs f i c k b t l h0 =>
        exact (index_use hs noSorts
          (Fin.cons (kernel! f)
            (Fin.cons (kernel! i) (Fin.cons (kernel! c)
            (four (kernel! k) (kernel! b) (kernel! t) (kernel! l)))))).mp
          (case1 _ _ _ hs) h0
    · intro use
      exact ⟨fun _ σ θ hs => (fromBlock_use hs σ θ).mpr
          (fun h => use (.fromBlock _ _ _ _ _ _ _ _ _ _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2)),
        fun _ σ θ hs => (index_use hs σ θ).mpr
          (fun h => use (.index _ _ _ _ _ _ _ h))⟩

inductive View (D : Predicate B) : Predicate B
  | explicit {Ω : List (Ty H V)} {hs : Facts Judged B Ω}
      (s : T B Ω expr) (g : T B Ω head) (k : T B Ω pos) (q : T B (head :: Ω) expr)
      (init : T B Ω block) (c : T B Ω name) (cs : T B Ω seqTy) (w : T B Ω eta) (t : T B Ω expr) (rest : T B Ω seqTy) :
      D ⟨Ω, hs, ContainerInstance.ask s g k q init⟩ →
      D ⟨Ω, hs, named g c⟩ →
      D ⟨Ω, hs, rows g first q init cs⟩ →
      D ⟨Ω, hs, after k cs (marker w (ctor t rest))⟩ →
      View D ⟨Ω, hs, record s c k w (substitute q (nameAt noSorts g k first)) t⟩
  | bounded {Ω : List (Ty H V)} {hs : Facts Judged B Ω}
      (s : T B Ω expr) (c : T B Ω name) (k : T B Ω pos) (b t : T B Ω expr) (l : T B Ω level) :
      D ⟨Ω, hs, earlier s c k b t l⟩ →
      D ⟨Ω, hs, sameLevel (FieldLevels.sup (oneAt noSorts) l) l⟩ →
      View D ⟨Ω, hs, record s c k (flag false) b t⟩

variable [DecidableEq V] in
theorem view_steps : ReadingOf (B := B) (judgment% "structure") viewSites View where
  cover := ⟨by kernel_reflexivity, by simp⟩
  weaken := by
    intro _ _ lift _ step
    cases step with
    | explicit s g k q init c cs w t rest h0 h1 h2 h3 =>
      exact .explicit s g k q init c cs w t rest (lift _ h0) (lift _ h1) (lift _ h2) (lift _ h3)
    | bounded s c k b t l h0 h1 =>
      exact .bounded s c k b t l (lift _ h0) (lift _ h1)
  exactRead := by
    intro C D
    rw [Introductions.selected view_read (by kernel_reflexivity) C D]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    constructor
    · rintro ⟨case0, case1⟩ q step
      cases step with
      | @explicit Ω hs s g k q init c cs w t rest h0 h1 h2 h3 =>
        exact (explicit_use hs noSorts
          (Fin.cons (kernel! s) (Fin.cons (kernel! g)
            (Fin.cons (kernel! k) (Fin.cons (kernel! q)
            (Fin.cons (kernel! init) (Fin.cons (kernel! c)
            (four (kernel! cs) (kernel! w) (kernel! t) (kernel! rest))))))))).mp
          (case0 _ _ _ hs) ⟨h0, h1, h2, h3⟩
      | @bounded Ω hs s c k b t l h0 h1 =>
        exact (bounded_use hs noSorts
          (Fin.cons (kernel! s) (Fin.cons (kernel! c)
            (four (kernel! k) (kernel! b) (kernel! t) (kernel! l))))).mp
          (case1 _ _ _ hs) ⟨h0, h1⟩
    · intro use
      exact ⟨fun _ σ θ hs => (explicit_use hs σ θ).mpr
          (fun h => use (.explicit _ _ _ _ _ _ _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2)),
        fun _ σ θ hs => (bounded_use hs σ θ).mpr
          (fun h => use (.bounded _ _ _ _ _ _ h.1 h.2))⟩

end RecordSteps
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
