module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecordSteps
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Opening a family block preserves its group name and gives at most one table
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

namespace RecordOpening

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open GuardedPremises (Query Facts)
open CodedDerivations
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open scoped UnseenValues
open UnseenValues (head declared atLevel)
open Articles (name)
open InductiveAdmission (memberAt)
open ConstructorLookup (seqTy)
open Elimination (block whereAt formerAt paramAt)
open BlockFormation (nestedAt)
open ContainerInstance (substitute)
open RecordSources (rows named)
open RecordSteps (rows_steps root_steps)
open Ordinary (From)
open FieldIndices.Scope (position)

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)}
  {h : T B Γ head} {k : T B Γ pos} {p : T B (head :: Γ) expr} {b : T B Γ block}
  {cs ds : T B Γ seqTy}

/-- A block exposes a table after opening type families. A nested
type supplies its original application. An ordinary family uses the
current component of the group with the supplied parameters. -/
inductive Opens (h : T B Γ head) (p : T B (head :: Γ) expr) :
    T B Γ pos → T B Γ block → T B Γ seqTy → Prop
  | finish {k cs : _} : Opens h p k (whereAt noSorts cs) cs
  | family {k t b cs : _} :
    Opens h p (following k) (substitute b (substitute p (memberAt noSorts h k))) cs →
    Opens h p k (formerAt noSorts t b) cs
  | nested {k f t b cs : _} :
    Opens h p (following k) (substitute b f) cs →
    Opens h p k (nestedAt noSorts f t b) cs

theorem Opens.unique (a : Opens h p k b cs) (d : Opens h p k b ds) : cs = ds := by
  induction a generalizing ds with
  | finish => cases d; rfl
  | family _ ih => cases d with | family t => exact ih t
  | nested _ ih => cases d with | nested t => exact ih t

theorem Opens.saturated (a : Opens h p k b cs)
    (t : T B Γ expr) (u : T B (expr :: Γ) block) : b ≠ paramAt noSorts t u := by
  rintro rfl
  cases a

inductive Opened : Introductions.Predicate B
  | table {Ω : List (Ty H V)} {hs : Facts Judged B Ω} {h k p b cs : _} :
    Opens h p k b cs → Opened ⟨Ω, hs, rows h k p b cs⟩

abbrev Clear (j : J B Γ) := Introductions.Clear (judgment% "inside") j ∧
  Introductions.Clear (judgment% "named") j

variable [DecidableEq V] {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Γ}
    (clean : ∀ a, A a → Clear a) (quiet : ∀ a ∈ hs, Clear a)

theorem Opens.read (a : Opens h p k b cs) : From A ⟨Γ, hs, rows h k p b cs⟩ := by
  induction a with
  | finish =>
    exact rows_steps.generate (D := From A) (pageOf logicText).derivesBy_closed
      (.finish _ _ _ _)
  | family _ ih =>
    exact rows_steps.generate (D := From A) (pageOf logicText).derivesBy_closed
      (.family _ _ _ _ _ _ ih)
  | nested _ ih =>
    exact rows_steps.generate (D := From A) (pageOf logicText).derivesBy_closed
      (.nested _ _ _ _ _ _ _ ih)

include clean quiet in
theorem rows_iff : From A ⟨Γ, hs, rows h k p b cs⟩ ↔ Opens h p k b cs := by
  refine ⟨?_, Opens.read⟩
  intro answer
  have opened := rows_steps.induct (fun a ha => (clean a ha).1) Opened (by
    intro q r facts _
    cases r with
    | finish => exact .table .finish
    | family _ _ _ _ _ _ step =>
      cases step.2 facts rfl with | table s => exact .table (.family s)
    | nested _ _ _ _ _ _ _ step =>
      cases step.2 facts rfl with | table s => exact .table (.nested s)) answer
      (fun a ha => (quiet a ha).1) rfl
  cases opened with | table r => exact r

section Names

open Files (Names)
open Lean4Lean (VLevel)
open HeadLevels (fromOutside spine)


variable {N : Type} {Ω : List (Ty H Empty)} {fs : Facts Judged (Names N) Ω}
    {old : ClosedJudgment Judged (Names N) → Prop}
    (lines : ∀ a, old a → Clear a) (localFacts : ∀ a ∈ fs, Clear a)

include lines localFacts

theorem outside (f : VLevel → T (Names N) Ω level) (c : N) (us : List VLevel)
    (n : T (Names N) Ω name) :
    From old ⟨Ω, fs, named (fromOutside f c us) n⟩ ↔ n = constant c := by
  induction us with
  | nil =>
    rw [fromOutside, root_steps.recover (fun a h => (lines a h).2)
      (fun a h => (localFacts a h).2) rfl]
    constructor
    · intro step; cases step; rfl
    · rintro rfl; exact .start _
  | cons u us ih =>
    rw [fromOutside, root_steps.recover (fun a h => (lines a h).2)
      (fun a h => (localFacts a h).2) rfl]
    constructor
    · intro step
      cases step with | more _ _ _ before => exact ih.mp before
    · exact fun eq => .more _ _ _ (ih.mpr eq)

theorem name_iff (f : VLevel → T (Names N) Ω level) (c : N) (us : List VLevel)
    (n : T (Names N) Ω name) :
    From old ⟨Ω, fs, named (spine f c us) n⟩ ↔ n = constant c :=
  outside lines localFacts f c us.reverse n

end Names


section Table

open ConstructorLookup (Row tableOfRows after index chosen tree after_code skip_row cover
  available ctor stop marker flag eta)
open Ordinary (from_iff)

variable (X : Places V) (M : Places B.Names)
    (issued : ∀ a, A a → Isolation.apart chosen a)
    (safe : ∀ a ∈ hs, Isolation.apart chosen a)

omit [DecidableEq V] in
theorem offset (i : Nat) :
    position (B := B) (Ω := Γ) i = index i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg following ih

/-- The suffix after the public rows may hold groups of copied
constructors. No assertion about their representation is needed
for a lookup within the public prefix. -/
noncomputable def rowsBefore (rs : List (Row B Γ)) (tail : T B Γ seqTy) :=
  rs.foldr Row.write tail

omit [DecidableEq V] in
theorem peel (rs : List (Row B Γ)) (tail : T B Γ seqTy) (k : Nat) (out : T B Γ seqTy)
    (path : ConstructorLookup.Written.Skip (tree X M (index (B := B) (Γ := Γ) k))
      (tree X M (rowsBefore rs tail)) (tree X M out)) :
    (k ≤ rs.length ∧ out = rowsBefore (rs.drop k) tail) ∨
      ∃ i, k = rs.length + (i+1) ∧
        ConstructorLookup.Written.Skip (tree X M (index (B := B) (Γ := Γ) (i+1)))
          (tree X M tail) (tree X M out) := by
  induction k generalizing rs with
  | zero =>
    change ConstructorLookup.Written.Skip ConstructorLookup.Written.zero _ _ at path
    have eq : tree X M (rowsBefore rs tail) = tree X M out := by
      generalize tree X M out = s at *
      cases path
      rfl
    exact .inl ⟨Nat.zero_le _, (coding LogicRange.numbers X M).tree_injective eq.symm⟩
  | succ k ih =>
    cases rs with
    | nil => exact .inr ⟨k,by simp,path⟩
    | cons r rs =>
      rcases ih rs (skip_row X M r (rowsBefore rs tail) (index k) (tree X M out) path) with
        ⟨le,e⟩ | ⟨i,eq,outside⟩
      · exact .inl ⟨Nat.succ_le_succ le,e⟩
      · exact .inr ⟨i,by rw [List.length_cons]; omega,outside⟩

omit [DecidableEq V] in
theorem suffix (rs : List (Row B Γ)) (k : Nat) (out : T B Γ seqTy)
    (path : ConstructorLookup.Written.Skip (tree X M (index (B := B) (Γ := Γ) k))
      (tree X M (tableOfRows rs)) (tree X M out)) :
    k ≤ rs.length ∧ out = tableOfRows (rs.drop k) := by
  rcases peel X M rs ConstructorLookup.done k out path with h | ⟨_,_,other⟩
  · exact h
  · change ConstructorLookup.Written.Skip (ConstructorLookup.Written.next _)
      (.node (.operation 37 []) .nil) _ at other
    cases other

include X M issued safe

theorem before_end (rs : List (Row B Γ)) (tail : T B Γ seqTy) (k : Nat)
    (within : k ≤ rs.length) (out : T B Γ seqTy) :
    From A ⟨Γ, hs, after (position k) (rowsBefore rs tail) out⟩ ↔
      out = rowsBefore (rs.drop k) tail := by
  rw [offset]
  constructor
  · intro step
    obtain ⟨C⟩ := exists_interpretation B
    have path := ConstructorLookup.Written.meaning.necessary X M cover.contains issued safe ((from_iff C _).mp step)
    rcases peel X M rs tail k out (path.1 _ _ _ (after_code X M _ _ _)) with h | ⟨i,eq,_⟩
    · exact h.2
    · omega
  · rintro rfl
    have laws := available X M (D := From A) (pageOf logicText).derivesBy_closed hs
    induction rs generalizing k with
    | nil =>
      cases k with
      | zero => exact laws.here _
      | succ k => cases within
    | cons r rs ih =>
      cases k with
      | zero => exact laws.here _
      | succ k => exact laws.leave r (index k) (rowsBefore rs tail) _ (ih _ (Nat.le_of_succ_le_succ within))

/-- At the boundary the answer is the empty table. Beyond the boundary
there is no answer. A constructor in a preceding row cannot be selected. -/
theorem after_iff (rs : List (Row B Γ)) (k : Nat) (out : T B Γ seqTy) :
    From A ⟨Γ, hs, after (position k) (tableOfRows rs) out⟩ ↔
      k ≤ rs.length ∧ out = tableOfRows (rs.drop k) := by
  constructor
  · intro step
    rw [offset] at step
    obtain ⟨C⟩ := exists_interpretation B
    have path := ConstructorLookup.Written.meaning.necessary X M cover.contains issued safe ((from_iff C _).mp step)
    exact suffix X M rs k out (path.1 _ _ _ (after_code X M _ _ _))
  · rintro ⟨le,eq⟩
    exact (before_end X M issued safe rs ConstructorLookup.done k le out).mpr eq

variable {tail : T B Γ seqTy}

/-- Selecting a known row of a mutual declaration fixes the entire
remaining suffix. In particular there is no search for a convenient
constructor among the constructors of another family. -/
theorem row_iff {rs : List (Row B Γ)} {k : Nat} {r : Row B Γ}
    (member : rs[k]? = some r) (out : T B Γ seqTy) :
    From A ⟨Γ, hs, after (position k) (rowsBefore rs tail) out⟩ ↔
      out = r.write (rowsBefore (rs.drop (k+1)) tail) := by
  obtain ⟨lt,atIndex⟩ := List.getElem?_eq_some_iff.mp member
  rw [before_end X M issued safe rs tail k (Nat.le_of_lt lt),
    List.drop_eq_getElem_cons lt, atIndex]
  rfl

theorem single {rs : List (Row B Γ)} {k : Nat} {r : Row B Γ}
    (member : rs[k]? = some r) (t : T B Γ expr) :
    (∃ rest, From A ⟨Γ, hs, after (position k) (rowsBefore rs tail) (ctor t (stop rest))⟩) ↔
      r.permission = none ∧ r.fields = [t] := by
  simp only [row_iff X M issued safe member]
  constructor
  · rintro ⟨y,h⟩
    rcases r with ⟨_ | mark, _ | ⟨a, _ | ⟨b, xs⟩⟩⟩ <;> cases h
    exact ⟨rfl,rfl⟩
  · cases r with
    | mk permission fields =>
      change permission = none ∧ fields = [t] → _
      rintro ⟨rfl,rfl⟩
      exact ⟨rowsBefore (rs.drop (k+1)) tail,rfl⟩

theorem marked {rs : List (Row B Γ)} {k : Nat} {r : Row B Γ}
    (member : rs[k]? = some r) (w : T B Γ eta) (t : T B Γ expr) :
    (∃ rest, From A ⟨Γ, hs, after (position k) (rowsBefore rs tail) (marker w (ctor t rest))⟩) ↔
      (∃ m, r.permission = some m ∧ w = flag m) ∧ r.fields.head? = some t := by
  simp only [row_iff X M issued safe member]
  constructor
  · rintro ⟨y,h⟩
    rcases r with ⟨_ | mark, _ | ⟨a, xs⟩⟩ <;> cases h
    exact ⟨⟨_,rfl,rfl⟩,rfl⟩
  · cases r with
    | mk permission fields =>
      change (∃ m, permission = some m ∧ w = flag m) ∧ fields.head? = some t → _
      rintro ⟨⟨m,rfl,rfl⟩,eq⟩
      cases fields with
      | nil => cases eq
      | cons a xs =>
        cases eq
        exact ⟨ConstructorLookup.emitRow xs (rowsBefore (rs.drop (k+1)) tail),rfl⟩

end Table

end RecordOpening
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
