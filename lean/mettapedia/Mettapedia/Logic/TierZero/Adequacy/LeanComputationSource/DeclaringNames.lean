module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicDirectory
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ArticleEncoding
import all Init.Data.Repr
import all Lean.Level

/-!
# Identifying an encoded declaration under a change of directories

The order of the declaration parameters and the type of the declaration are recoverable even when the proof uses a public recursor. The name is explicitly supplied by the article.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr Theory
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

namespace DeclaringNames

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open CodedDerivations (Places)
open Articles (scheme Policy)
open UnseenValues (saying)
open LevelTransport (publish)
open Files (Names)
open Ordinary (params Expression)
open OriginalArticle (Steps published)
open ArticleEncoding (Vocabulary Written Emits File)
open ScopeReflection (Separates)
open _root_.Lean (Name)
open Spec (ConstInfo Expr)

variable {N : Type} {M : Places N} {U V : Nat} {left right : Vocabulary N}
    {L R : Name → N} {l r : N → Name} {c d : ConstInfo} {S T₀ : Files.Says N}
    {a b : Expr} {x : Expression N U}

def Assigned (dir : Name → N) (back : N → Name) (c : Name) := back (dir c) = c

def Compatible (left right : Vocabulary N) (L R : Name → N) (l r : N → Name) :=
  ∀ n, Separates n (Assigned L l) (Assigned R r) (left n) (right n)

theorem term (same : Compatible left right L R l r)
    (aRead : Written left L l U a x) (bRead : Written right R r U b x) : a = b :=
  ScopeReflection.reflect (same U) aRead.levels bRead.levels aRead.names bRead.names aRead.word bRead.word

theorem count (M : Places N) {a : Expression N U} {b : Expression N V}
    {x : T (Names N) (params U) UnseenValues.value} {y : T (Names N) (params V) UnseenValues.value}
    (eq : publish (saying a x) = publish (saying b y)) : U = V := by
  have observed := congrArg (FirstFamily.code M) eq
  rw [ArticleEncoding.displayed,ArticleEncoding.displayed] at observed
  exact (ArticleIdentity.shape observed).1

theorem reopen (M : Places N) {x y : T (Names N) (params U) scheme}
    (eq : publish x = publish y) : x = y := by
  have first := LevelTransport.original M x
  rw [eq] at first
  exact HeadInstantiation.Opens.functional first (LevelTransport.original M y)

theorem parts {a b : Expression N U} {x y : T (Names N) (params U) UnseenValues.value}
    (eq : saying a x = saying b y) : a = b ∧ x = y := by
  cases eq
  exact ⟨rfl,rfl⟩

/-- Two occurrences of the same encoded declaration, in directories
which agree on the relevant references, determine the same record.
The name of a declaration is stored separately from its scheme. -/
theorem record (M : Places N) (same : Compatible left right L R l r)
    (first : Emits left L l c S) (second : Emits right R r d T₀)
    (label : c.name = d.name) (schemeEq : S = T₀) : c = d := by
  cases first <;> cases second <;> obtain rfl := count M schemeEq <;>
    obtain ⟨rfl,h⟩ := parts (reopen M schemeEq) <;> cases h
  all_goals
    simp only [ConstInfo.name] at label
    subst_vars
    congr 1 <;> solve_by_elim [term]

/-- The active addresses may use different numbers and text owners.
Equality of a written literal already recovers its payload. -/
theorem books (M : Places N) {D E : PublicDirectory.Book N}
    (shared : PublicDirectory.Shared (Assigned L l) (Assigned R r) D E) :
    Compatible (D.scope M) (E.scope M) L R l r :=
  fun U => shared.separates M U

section
variable [DecidableEq N] {p : Policy} {ss : Steps N p} {cs ds : List ConstInfo}

/-- A requirement is checked without extending the name table.
The positions of the other entries and all declaration bodies are
preserved, including hidden and proof bodies in the original file. -/
theorem entries (M : Places N) (same : Compatible left right L R l r)
    (first : File left L l p ss cs) (second : File right R r p ss ds)
    (labels : ∀ i ∈ published ss, l i = r i) : cs = ds := by
  induction first generalizing ds with
  | empty => cases second; rfl
  | require _ _ ih =>
    cases second with
    | require _ read => exact ih read labels
  | @publish i S ci ss cs named sent _ ih =>
    cases second with
    | publish also received read =>
      have label := named.trans ((labels i List.mem_cons_self).trans also.symm)
      exact congrArg₂ List.cons (record M same sent received label rfl)
        (ih read fun _ mem => labels _ (List.mem_cons_of_mem _ mem))


/-- Recover the transmitted list, also when the sender and reader
use distinct directories for names outside the article. -/
theorem received (M : Places N) {D E : PublicDirectory.Book N}
    (shared : PublicDirectory.Shared (Assigned L l) (Assigned R r) D E)
    (first : File (D.scope M) L l p ss cs) (second : File (E.scope M) R r p ss ds)
    (labels : ∀ i ∈ published ss, l i = r i) : cs = ds :=
  entries M (books M shared) first second labels

end

/-- Names of earlier declarations are part of the terms. The name
of this declaration must be read from its publication. -/
theorem needs_label (env : Vocabulary N) (L : Name → N) (l : N → Name)
    {i j : Name} (ne : i ≠ j) :
    ∃ a b S, Emits env L l a S ∧ Emits env L l b S ∧
      a.name = i ∧ b.name = j ∧ a ≠ b := by
  let t := Expr.sort .zero
  let sign : Expression N 0 := UnseenValues.sortAt noSorts ((env 0).universeAt .zero)
  have read : Written env L l 0 t sign := ⟨by rw [show t = .sort .zero from rfl,Scope.write],
    trivial,trivial⟩
  exact ⟨.axiomInfo i 0 t false,.axiomInfo j 0 t false,_,.assumption read,.assumption read,
    rfl,rfl,fun eq => ne (congrArg ConstInfo.name eq)⟩

end DeclaringNames
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
