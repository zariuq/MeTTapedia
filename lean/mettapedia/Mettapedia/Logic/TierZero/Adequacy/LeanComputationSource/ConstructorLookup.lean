module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Isolation
public import Mettapedia.Languages.Lean.Spec.InductDecl
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Levels
import all Init.Data.Repr

/-!
# Constructor lookup in an inductive block

The declaration stores constructors of a mutual family in one sequence.
The two places in a lookup count different things. A family ends at
a separator, even when it has no constructors. A structure mark does
not occupy a place in either numbering. The second count cannot cross
a separator. The proofs use all introductions of these judgments in
the authored source.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ConstructorLookup

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme (fill fillFields children lift_nothing)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts)
open CodedDerivations FamilyFormation
open FamilyFormation.WrittenOut (T noSorts)
open Mettapedia.Languages.Lean.Spec
open LogicRange
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

def afterId : Nat := evaluated% (judgmentNames.idxOf "after")
def nthId : Nat := evaluated% (judgmentNames.idxOf "nth")
def start : Nat := evaluated% (names.idxOf "AfterNone")
def entries : List InferenceCode := evaluated%
  (["AfterNone", "AfterConstructor", "AfterStructure", "AfterComplete",
    "NthFirst", "NthNext", "NthStructure"].map codeOf)
def chosen (i : Nat) := Nat.beq i afterId || Nat.beq i nthId

theorem cover : Covers chosen start entries where
  read := by kernel_reflexivity
  only := by kernel_reflexivity

namespace Written

def zero : Tree := .node (.operation 48 []) .nil
def next (i : Tree) : Tree := .node (.operation 49 []) (.cons 0 i .nil)
def entry (a g : Tree) : Tree := .node (.operation 34 []) (.cons 0 a (.cons 0 g .nil))
def mark (w g : Tree) : Tree := .node (.operation 36 []) (.cons 0 w (.cons 0 g .nil))
def stop (g : Tree) : Tree := .node (.operation 35 []) (.cons 0 g .nil)
def question (j : Nat) (i g a : Tree) : Tree :=
  .node (.judgment j []) (.cons 0 i (.cons 0 g (.cons 0 a .nil)))

inductive Skip : Tree → Tree → Tree → Prop
  | here (g) : Skip zero g g
  | ctor {k g h} (a) : Skip (next k) g h → Skip (next k) (entry a g) h
  | structureMark {k g h} (w) : Skip (next k) g h → Skip (next k) (mark w g) h
  | through {k g h} : Skip k g h → Skip (next k) (stop g) h

inductive Pick : Tree → Tree → Tree → Prop
  | first (a g) : Pick zero (entry a g) a
  | tail {i g a} (d) : Pick i g a → Pick (next i) (entry d g) a
  | structureMark {i g a} (w) : Pick i g a → Pick i (mark w g) a

def agrees (t : Tree) : Prop :=
  (∀ i g a, t = question afterId i g a → Skip i g a) ∧
  (∀ i g a, t = question nthId i g a → Pick i g a)

set_option smartUnfolding false in
theorem introductions : ∀ r ∈ entries, r.Keeps fun q => (∀ h ∈ q.hypotheses, agrees h) → agrees q.conclusion := by
  simp only [entries, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intro sorts values Δ hs premises given
    simp [agrees, instanceOf, fill, HeadCode.subst, SortCode.substAll,
      question, afterId, nthId]
  · exact .here _
  · exact .ctor _ ((premises _ List.mem_cons_self (by simpa [PremiseCode.sequent, lift_nothing] using given)).1 _ _ _
      (by simp [PremiseCode.sequent, instanceOf, fill, HeadCode.subst, SortCode.substAll,
                question, afterId, next]))
  · exact .structureMark _ ((premises _ List.mem_cons_self
      (by simpa [PremiseCode.sequent, lift_nothing] using given)).1 _ _ _
      (by simp [PremiseCode.sequent, instanceOf, fill, HeadCode.subst, SortCode.substAll,
                question, afterId, next]))
  · exact .through ((premises _ List.mem_cons_self (by simpa [PremiseCode.sequent, lift_nothing] using given)).1 _ _ _
      (by simp [PremiseCode.sequent, instanceOf, fill, HeadCode.subst, SortCode.substAll,
                question, afterId]))
  · exact .first _ _
  · exact .tail _ ((premises _ List.mem_cons_self (by simpa [PremiseCode.sequent, lift_nothing] using given)).2 _ _ _
      (by simp [PremiseCode.sequent, instanceOf, fill, HeadCode.subst, SortCode.substAll,
                question, nthId]))
  · exact .structureMark _ ((premises _ List.mem_cons_self
      (by simpa [PremiseCode.sequent, lift_nothing] using given)).2 _ _ _
      (by simp [PremiseCode.sequent, instanceOf, fill, HeadCode.subst, SortCode.substAll,
                question, nthId]))

def meaning : Isolation.Meaning chosen entries where
  accepts := agrees
  external := by rintro (⟨_ | _⟩ | _ | _) <;> decide +kernel
  outside := by
    intro t i tag outside
    constructor
    · rintro k g a rfl
      change some afterId = some i at tag
      rw [← Option.some.inj tag] at outside
      contradiction
    · rintro k g a rfl
      change some nthId = some i at tag
      rw [← Option.some.inj tag] at outside
      contradiction
  respects := introductions

end Written

set_option smartUnfolding false

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)}
  (X : Places V) (M : Places B.Names)

theorem pos_arity : H "Place" = some 0 := by decide +kernel
abbrev pos {V : Type} : Ty H V := .con "Place" [] pos_arity
theorem seqTy_arity : H "Constructors" = some 0 := by decide +kernel
abbrev seqTy {V : Type} : Ty H V := .con "Constructors" [] seqTy_arity
theorem expr_arity : H "Expr" = some 0 := by decide +kernel
abbrev expr {V : Type} : Ty H V := .con "Expr" [] expr_arity
theorem eta_arity : H "Eta" = some 0 := by decide +kernel
abbrev eta {V : Type} : Ty H V := .con "Eta" [] eta_arity
abbrev count : Nat := evaluated% logicText.constructors.length
abbrev PlaceT (B : Frame (Constructor.signature Terms V)) (Γ : List (Ty H V)) := T B Γ pos
abbrev SeqT (B : Frame (Constructor.signature Terms V)) (Γ : List (Ty H V)) := T B Γ seqTy
abbrev ExprT (B : Frame (Constructor.signature Terms V)) (Γ : List (Ty H V)) := T B Γ expr
abbrev EtaT (B : Frame (Constructor.signature Terms V)) (Γ : List (Ty H V)) := T B Γ eta

noncomputable section

def first : PlaceT B Γ := .op (.inl ⟨.declared ⟨.inl (48 : Fin count), noSorts⟩, rfl⟩) .nil

def following (i : PlaceT B Γ) : PlaceT B Γ :=
  .op (.inl ⟨.declared ⟨.inl (49 : Fin count), noSorts⟩, rfl⟩) (.cons i .nil)

def ctor (a : ExprT B Γ) (g : SeqT B Γ) : SeqT B Γ :=
  .op (.inl ⟨.declared ⟨.inl (34 : Fin count), noSorts⟩, rfl⟩) (.cons a (.cons g .nil))

def marker (w : EtaT B Γ) (g : SeqT B Γ) : SeqT B Γ :=
  .op (.inl ⟨.declared ⟨.inl (36 : Fin count), noSorts⟩, rfl⟩) (.cons w (.cons g .nil))

def stop (g : SeqT B Γ) : SeqT B Γ :=
  .op (.inl ⟨.declared ⟨.inl (35 : Fin count), noSorts⟩, rfl⟩) (.cons g .nil)

def done : SeqT B Γ := .op (.inl ⟨.declared ⟨.inl (37 : Fin count), noSorts⟩, rfl⟩) .nil

def flag (b : Bool) : EtaT B Γ :=
  if b then .op (.inl ⟨.declared ⟨.inl (38 : Fin count), noSorts⟩, rfl⟩) .nil
  else .op (.inl ⟨.declared ⟨.inl (39 : Fin count), noSorts⟩, rfl⟩) .nil

def index : Nat → PlaceT B Γ
  | 0 => first
  | k+1 => following (index k)

def after (i : PlaceT B Γ) (g h : SeqT B Γ) : J B Γ :=
  ⟨⟨.inl (⟨afterId, by decide +kernel⟩ : Fin judgmentCount), noSorts⟩, .cons i (.cons g (.cons h .nil))⟩

def nth (i : PlaceT B Γ) (g : SeqT B Γ) (a : ExprT B Γ) : J B Γ :=
  ⟨⟨.inl (⟨nthId, by decide +kernel⟩ : Fin judgmentCount), noSorts⟩, .cons i (.cons g (.cons a .nil))⟩

abbrev tree {α : Ty H V} (a : T B Γ α) := (coding numbers X M).tree a

theorem after_code (k : PlaceT B Γ) (g h : SeqT B Γ) :
    codeJudgment numbers X M (plain (after k g h)) = Written.question afterId (tree X M k) (tree X M g) (tree X M h) := rfl

theorem nth_code (i : PlaceT B Γ) (g : SeqT B Γ) (a : ExprT B Γ) :
    codeJudgment numbers X M (plain (nth i g a)) = Written.question nthId (tree X M i) (tree X M g) (tree X M a) := rfl

structure Available (D : Query Judged B → Prop) (hs : Facts Judged B Γ) : Prop where
  here : ∀ g, D ⟨Γ, hs, after first g g⟩
  atEntry : ∀ k a g h, D ⟨Γ, hs, after (following k) g h⟩ → D ⟨Γ, hs, after (following k) (ctor a g) h⟩
  mark : ∀ k w g h, D ⟨Γ, hs, after (following k) g h⟩ → D ⟨Γ, hs, after (following k) (marker w g) h⟩
  skip : ∀ k g h, D ⟨Γ, hs, after k g h⟩ → D ⟨Γ, hs, after (following k) (stop g) h⟩
  head : ∀ a g, D ⟨Γ, hs, nth first (ctor a g) a⟩
  tail : ∀ i d g a, D ⟨Γ, hs, nth i g a⟩ → D ⟨Γ, hs, nth (following i) (ctor d g) a⟩
  flag : ∀ i w g a, D ⟨Γ, hs, nth i g a⟩ → D ⟨Γ, hs, nth i (marker w g) a⟩

set_option smartUnfolding true in
include X M in
theorem available {D : Query Judged B → Prop} (d : (pageOf logicText).Closed B D) (hs : Facts Judged B Γ) :
    Available D hs := by
  have kept : ∀ r ∈ entries, r.KeptBy numbers X M (Recorded D) :=
    fun r mem => Isolation.available X M d (site_of_code cover.read mem)
  have plainRules : ∀ r ∈ entries, r.isPlain = true := by decide +kernel
  have all := fun r mem => (keptBy_iff_plain (plainRules r mem)).mp (kept r mem) hs
  have posMode {P : List Tree → Prop} {fields : List Arity} :
      ForValues numbers X M Γ P (([], .former 16 []) :: fields) ↔
        ∀ a : T B Γ pos, ForValues numbers X M Γ (fun us => P (tree X M a :: us)) fields :=
    forValues_cons ([], pos)
  have seqTyMode {P : List Tree → Prop} {fields : List Arity} :
      ForValues numbers X M Γ P (([], .former 12 []) :: fields) ↔
        ∀ a : T B Γ seqTy, ForValues numbers X M Γ (fun us => P (tree X M a :: us)) fields :=
    forValues_cons ([], seqTy)
  have exprMode {P : List Tree → Prop} {fields : List Arity} :
      ForValues numbers X M Γ P (([], .former 0 []) :: fields) ↔
        ∀ a : T B Γ expr, ForValues numbers X M Γ (fun us => P (tree X M a :: us)) fields :=
    forValues_cons ([], expr)
  have etaMode {P : List Tree → Prop} {fields : List Arity} :
      ForValues numbers X M Γ P (([], .former 13 []) :: fields) ↔
        ∀ a : T B Γ eta, ForValues numbers X M Γ (fun us => P (tree X M a :: us)) fields :=
    forValues_cons ([], eta)
  simp only [entries, List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_implies,
    fieldAt, SortCode.substAll, SortCode.subst, posMode, exprMode, seqTyMode, etaMode, forValues_nil,
    instanceOf, fill, fillFields, children, HeadCode.subst, here, Nat.reduceAdd,
    List.getElem?_cons_zero, Option.getD_some] at all
  have code (j : J B Γ) := hasTree_iff (N := numbers) (X := X) (M := M) (D := D) (hs := hs) j
  obtain ⟨a, b, c, e, f, g, h⟩ := all
  exact {
    here := fun x => (code _).mp (a x)
    atEntry := fun i t x y ok => (code _).mp (b i t x y ((code _).mpr ok))
    mark := fun i t x y ok => (code _).mp (c i t x y ((code _).mpr ok))
    skip := fun i x y ok => (code _).mp (e i x y ((code _).mpr ok))
    head := fun t x => (code _).mp (f t x)
    tail := fun i t x y ok => (code _).mp (g i t x y ((code _).mpr ok))
    flag := fun i t x y ok => (code _).mp (h i t x y ((code _).mpr ok)) }

/-- A row of the constructor table. The optional mark records the
structure permission. Its presence and its value have no effect on
lookup. Constructors may mention any variable of the current context. -/
structure Row (B : Frame (Constructor.signature Terms V)) (Γ : List (Ty H V)) where
  permission : Option Bool
  fields : List (ExprT B Γ)

def emitRow (ts : List (ExprT B Γ)) (rest : SeqT B Γ) : SeqT B Γ :=
  ts.foldr ctor (stop rest)

def Row.write (r : Row B Γ) (rest : SeqT B Γ) : SeqT B Γ :=
  match r.permission with
  | none => emitRow r.fields rest
  | some b => marker (flag b) (emitRow r.fields rest)

def tableOfRows (rs : List (Row B Γ)) : SeqT B Γ := rs.foldr Row.write done

theorem skip_prefix (ts : List (ExprT B Γ)) (g : SeqT B Γ) (k : PlaceT B Γ) (h : Tree) :
    Written.Skip (tree X M (following k)) (tree X M (emitRow ts g)) h →
      Written.Skip (tree X M k) (tree X M g) h := by
  induction ts with
  | nil =>
    change Written.Skip (Written.next (tree X M k)) (Written.stop (tree X M g)) h → _
    intro s
    cases s with | through step => exact step
  | cons a ts ih =>
    change Written.Skip (Written.next (tree X M k)) (Written.entry (tree X M a) (tree X M (emitRow ts g))) h → _
    intro s
    cases s with | ctor _ step => exact ih step

theorem skip_row (r : Row B Γ) (g : SeqT B Γ) (k : PlaceT B Γ) (h : Tree) :
    Written.Skip (tree X M (following k)) (tree X M (r.write g)) h →
      Written.Skip (tree X M k) (tree X M g) h := by
  unfold Row.write
  split
  · exact skip_prefix X M _ _ _ _
  · next b _ =>
    change Written.Skip (Written.next (tree X M k))
      (Written.mark (tree X M (flag (B := B) (Γ := Γ) b)) (tree X M (emitRow r.fields g))) h → _
    intro s
    cases s with | structureMark _ step => exact skip_prefix X M _ _ _ _ step

theorem pick_prefix (ts : List (ExprT B Γ)) (g : SeqT B Γ) (i : Nat) (a : ExprT B Γ) :
    Written.Pick (tree X M (index (B := B) (Γ := Γ) i)) (tree X M (emitRow ts g)) (tree X M a) →
      ts[i]? = some a := by
  induction ts generalizing i with
  | nil =>
    intro h
    change Written.Pick _ (Written.stop (tree X M g)) _ at h
    generalize tree X M (index (B := B) (Γ := Γ) i) = ia at h
    cases h
  | cons b ts ih =>
    cases i with
    | zero =>
      intro h
      change Written.Pick Written.zero (Written.entry (tree X M b) (tree X M (emitRow ts g))) _ at h
      have same : tree X M a = tree X M b := by
        generalize tree X M a = t at *
        cases h
        rfl
      exact congrArg some ((coding numbers X M).tree_injective same.symm)
    | succ i =>
      intro h
      change Written.Pick (Written.next (tree X M (index (B := B) (Γ := Γ) i)))
        (Written.entry (tree X M b) (tree X M (emitRow ts g))) _ at h
      cases h with | tail _ step => exact ih i step

theorem pick_row (r : Row B Γ) (g : SeqT B Γ) (i : Nat) (a : ExprT B Γ) :
    Written.Pick (tree X M (index (B := B) (Γ := Γ) i)) (tree X M (r.write g)) (tree X M a) →
      r.fields[i]? = some a := by
  unfold Row.write
  split
  · exact pick_prefix X M _ _ _ _
  · next b _ =>
    intro h
    change Written.Pick _ (Written.mark (tree X M (flag (B := B) (Γ := Γ) b)) (tree X M (emitRow r.fields g))) _ at h
    generalize he : tree X M (index (B := B) (Γ := Γ) i) = ia at h
    cases h with
    | structureMark _ step =>
      rw [← he] at step
      exact pick_prefix X M _ _ _ _ step

/-- An empty family cannot borrow a constructor from the next family. -/
theorem located (rs : List (Row B Γ)) (k i : Nat) (a : ExprT B Γ) (h : Tree)
    (s : Written.Skip (tree X M (index (B := B) (Γ := Γ) k)) (tree X M (tableOfRows rs)) h)
    (t : Written.Pick (tree X M (index (B := B) (Γ := Γ) i)) h (tree X M a)) :
    ∃ r, rs[k]? = some r ∧ r.fields[i]? = some a := by
  induction rs generalizing k with
  | nil =>
    change Written.Skip _ (.node (.operation 37 []) .nil) h at s
    generalize tree X M (index (B := B) (Γ := Γ) k) = ka at s
    cases s
    generalize tree X M (index (B := B) (Γ := Γ) i) = ia at t
    cases t
  | cons r rs ih =>
    cases k with
    | zero =>
      change Written.Skip Written.zero (tree X M (r.write (tableOfRows rs))) h at s
      cases s
      exact ⟨r, rfl, pick_row X M _ _ _ _ t⟩
    | succ k =>
      exact ih k (skip_row X M r (tableOfRows rs) (index k) h s)

namespace Available

variable {D : Query Judged B → Prop} {hs : Facts Judged B Γ}
  (a : Available D hs)

include a

theorem pass (ts : List (ExprT B Γ)) (k : PlaceT B Γ) (g h : SeqT B Γ)
    (step : D ⟨Γ, hs, after k g h⟩) :
    D ⟨Γ, hs, after (following k) (emitRow ts g) h⟩ := by
  induction ts with
  | nil => exact a.skip k g h step
  | cons t ts ih => exact a.atEntry k t _ _ ih

theorem leave (r : Row B Γ) (k : PlaceT B Γ) (g h : SeqT B Γ)
    (step : D ⟨Γ, hs, after k g h⟩) :
    D ⟨Γ, hs, after (following k) (r.write g) h⟩ := by
  unfold Row.write
  split
  · exact a.pass _ k g h step
  · exact a.mark k _ _ _ (a.pass _ k g h step)

theorem read (ts : List (ExprT B Γ)) (g : SeqT B Γ) (i : Nat) (t : ExprT B Γ)
    (found : ts[i]? = some t) : D ⟨Γ, hs, nth (index i) (emitRow ts g) t⟩ := by
  induction ts generalizing i with
  | nil => simp at found
  | cons v ts ih =>
    cases i with
    | zero =>
      have : v = t := Option.some.inj found
      subst v
      exact a.head _ _
    | succ i => exact a.tail _ _ _ _ (ih i found)

theorem read_row (r : Row B Γ) (g : SeqT B Γ) (i : Nat) (t : ExprT B Γ)
    (found : r.fields[i]? = some t) :
    D ⟨Γ, hs, nth (index i) (r.write g) t⟩ := by
  unfold Row.write
  split
  · exact a.read _ _ _ _ found
  · exact a.flag _ _ _ _ (a.read _ _ _ _ found)

theorem lookup (rs : List (Row B Γ)) (k i : Nat) (t : ExprT B Γ) {r : Row B Γ}
    (member : rs[k]? = some r) (found : r.fields[i]? = some t) :
    D ⟨Γ, hs, after (index k) (tableOfRows rs) (tableOfRows (rs.drop k))⟩ ∧
    D ⟨Γ, hs, nth (index i) (tableOfRows (rs.drop k)) t⟩ := by
  induction rs generalizing k with
  | nil => simp at member
  | cons b rs ih =>
    cases k with
    | zero =>
      have : b = r := Option.some.inj member
      subst b
      exact ⟨a.here _, a.read_row r (tableOfRows rs) _ _ found⟩
    | succ k =>
      obtain ⟨s, n⟩ := ih k member
      exact ⟨a.leave b (index k) (tableOfRows rs) _ s, n⟩

end Available

variable [DecidableEq V] (C : GuardedPremises.Interpretation B)
  {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Γ}

def Lookup (A : ClosedJudgment Judged B → Prop) (hs : Facts Judged B Γ)
    (rs : List (Row B Γ)) (k i : Nat) (a : ExprT B Γ) : Prop :=
  ∃ h : SeqT B Γ, DerivesWith (reconstructed logicText) B C (EqualityLaw ⊔ Lines A)
      ⟨Γ, hs, after (index k) (tableOfRows rs) h⟩ ∧
    DerivesWith (reconstructed logicText) B C (EqualityLaw ⊔ Lines A) ⟨Γ, hs, nth (index i) h a⟩

include X M in
/-- Actual queries under arbitrary binders and prior declarations. No answer
may come from an outside assumption about either of these two judgments. -/
theorem lookup_iff (issued : ∀ j, A j → Isolation.apart chosen j)
    (localFacts : ∀ j ∈ hs, Isolation.apart chosen j)
    (rs : List (Row B Γ)) (k i : Nat) (a : ExprT B Γ) :
    Lookup C A hs rs k i a ↔ ∃ r, rs[k]? = some r ∧ r.fields[i]? = some a := by
  constructor
  · rintro ⟨h, s, t⟩
    have skip := Written.meaning.necessary X M cover.contains issued localFacts s
    have pick := Written.meaning.necessary X M cover.contains issued localFacts t
    exact located X M rs k i a (tree X M h) (skip.1 _ _ _ (after_code X M _ _ _)) (pick.2 _ _ _ (nth_code X M _ _ _))
  · rintro ⟨r, mem, selected⟩
    refine ⟨tableOfRows (rs.drop k), ?_, ?_⟩
    · intro D under _
      have steps := available X M (((pageOf logicText).closed_logic B C D).mp
         ((closedOf_split _ C (ofClaims_of_fits fits_logic) D).mpr under)) hs
      exact (steps.lookup rs k i a mem selected).1
    · intro D under _
      have steps := available X M (((pageOf logicText).closed_logic B C D).mp
         ((closedOf_split _ C (ofClaims_of_fits fits_logic) D).mpr under)) hs
      exact (steps.lookup rs k i a mem selected).2

/-- Constructor rows of the independent specification, in mutual order.
The calling context supplies the interpretation of constructor types
at its parameters. The index calculation is uniform in that interpretation. -/
def rows (d : InductDecl) (marks : Nat → Option Bool)
    (write : Mettapedia.Languages.Lean.Spec.Expr → ExprT B Γ) : List (Row B Γ) :=
  (d.types.take d.norig).mapIdx fun k t => ⟨marks k, t.ctors.map (fun c => write (d.ctorType k c))⟩

include X M in
theorem specification (issued : ∀ j, A j → Isolation.apart chosen j)
    (localFacts : ∀ j ∈ hs, Isolation.apart chosen j)
    (d : InductDecl) (marks : Nat → Option Bool)
    (write : Mettapedia.Languages.Lean.Spec.Expr → ExprT B Γ)
    (k i : Nat) (a : ExprT B Γ) :
    Lookup C A hs (rows d marks write) k i a ↔ k < d.norig ∧
      ∃ t c, d.types[k]? = some t ∧ t.ctors[i]? = some c ∧ write (d.ctorType k c) = a := by
  rw [lookup_iff X M C issued localFacts]
  simp only [rows, List.getElem?_mapIdx, List.getElem?_take]
  split
  · next valid =>
    simp [valid, Option.map_eq_some_iff]
  · next invalid =>
    simp [invalid]

include X M in
/-- All and only the constructor types from the specification are
reachable, including a type with no constructors before one with many.
The auxiliary types used to define a nested eliminator publish no names. -/
theorem published (issued : ∀ j, A j → Isolation.apart chosen j)
    (localFacts : ∀ j ∈ hs, Isolation.apart chosen j)
    (d : InductDecl) (marks : Nat → Option Bool)
    (write : Mettapedia.Languages.Lean.Spec.Expr → ExprT B Γ) (a : ExprT B Γ) :
    (∃ k i, Lookup C A hs (rows d marks write) k i a) ↔
      ∃ c ∈ d.ctorConstants, write c.2.2 = a := by
  constructor
  · rintro ⟨k, i, h⟩
    obtain ⟨ok, t, c, ht, hc, eq⟩ := (specification X M C issued localFacts _ _ _ _ _ _).mp h
    refine ⟨(c.name, d.uvars, d.ctorType k c), ?_, eq⟩
    exact List.mem_map.mpr ⟨(k,c), List.mem_filter.mpr
      ⟨d.mem_ctors.mpr ⟨t, ht, List.mem_of_getElem? hc⟩, decide_eq_true ok⟩, rfl⟩
  · rintro ⟨v, h, eq⟩
    obtain ⟨⟨k, c⟩, mem, rfl⟩ := List.mem_map.mp h
    obtain ⟨source, ok⟩ := List.mem_filter.mp mem
    obtain ⟨t, ht, hc⟩ := d.mem_ctors.mp source
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hc
    exact ⟨k, i, (specification X M C issued localFacts _ _ _ _ _ _).mpr
      ⟨of_decide_eq_true ok, t, c, ht, hi, eq⟩⟩

include X M in
theorem boundaries (issued : ∀ j, A j → Isolation.apart chosen j)
    (localFacts : ∀ j ∈ hs, Isolation.apart chosen j)
    (e : Option Bool) (a b : ExprT B Γ) :
    let rs := [Row.mk none [], Row.mk e [a,b]]
    ¬ Lookup C A hs rs 0 0 a ∧ Lookup C A hs rs 1 1 b ∧
      ¬ Lookup C A hs rs 1 2 a ∧ ¬ Lookup C A hs rs 2 0 b := by
  simp [lookup_iff X M C issued localFacts]

end

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ConstructorLookup
