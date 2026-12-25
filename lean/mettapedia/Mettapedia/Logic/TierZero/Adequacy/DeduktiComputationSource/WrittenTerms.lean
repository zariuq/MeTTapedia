module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.AnswersInNumbers
public import Mathlib.Logic.Equiv.List
public import Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.RewriteRules
public meta import Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.Page
import all Init.Data.Repr

/-!
# The answers of Dedukti's kernel and the terms of a file

A file can leave out the type of a function's variable: `x => t` instead of `x : A => t`. `Written` are the terms as a
file writes them, and `Completes w t` says that the term `t` of the λΠ-calculus is the written term `w`, where every
function without a type for its variable has got one. Nothing else is changed. So a term in which nothing is left out is
completed only by itself (`completes_full`).

The kernel answers `type(w, u, A)`, `sorted(w, u, s)` and `checks(w, A, u)`, where the file writes `w`. In each of these
answers `u` completes `w` (`completes_of_type`, `completes_of_sorted`, `completes_of_checks`), whatever the file has
told. A rewrite rule that the kernel answers is the rule of the file in the same sense (`completed_of_keeps`).

This is shown by a test of the inferences in numbers (`completes`). An inference passes it if the answer in its
conclusion is put together from the answers in its premises as the term of the question is put together from the terms
of their questions. All 149 inferences pass (`inferences_complete`). An inference that forgets to check the body of a
function does not, and neither does one that answers `a f` for `f a` (`body_needed`, `places_needed`).
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.LFTyping (Ctx)
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Fields)
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme (fill fillFields)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding hiding instantiate Ctx
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open CodedDerivations
open FamilyFormation.WrittenOut (T noSorts)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

/-! ## Terms as a file writes them -/

/-- **A term as a file writes it**: a term of the λΠ-calculus, but a function can leave out the type of its
variable. -/
inductive Written
  | con (c : String)
  | srt (s : LF.Srt)
  | var (i : Nat)
  | pi (A B : Written)
  | lam (A t : Written)
  /-- A function that does not say the type of its variable. -/
  | function (t : Written)
  | app (f a : Written)

namespace Written

/-- A term in which nothing is left out. -/
def full : LF.Term → Written
  | .con c => .con c
  | .srt s => .srt s
  | .var i => .var i
  | .pi A B => .pi (full A) (full B)
  | .lam A t => .lam (full A) (full t)
  | .app f a => .app (full f) (full a)

/-- All variables are bound, or among the first `n`. -/
inductive WellScoped : Nat → Written → Prop
  | con {n : Nat} {c : String} : WellScoped n (.con c)
  | srt {n : Nat} {s : LF.Srt} : WellScoped n (.srt s)
  | var {n i : Nat} : i < n → WellScoped n (.var i)
  | pi {n : Nat} {A B : Written} : WellScoped n A → WellScoped (n + 1) B → WellScoped n (.pi A B)
  | lam {n : Nat} {A t : Written} : WellScoped n A → WellScoped (n + 1) t → WellScoped n (.lam A t)
  | function {n : Nat} {t : Written} : WellScoped (n + 1) t → WellScoped n (.function t)
  | app {n : Nat} {f a : Written} : WellScoped n f → WellScoped n a → WellScoped n (.app f a)

theorem wellScoped_full {n : Nat} {t : LF.Term} (inScope : LF.WellScoped n t) : (full t).WellScoped n := by
  induction inScope with
  | srt => exact .srt
  | con => exact .con
  | var small => exact .var small
  | pi _ _ first second => exact .pi first second
  | lam _ _ first second => exact .lam first second
  | app _ _ first second => exact .app first second
end Written

/-- **The term `t` completes the written term `w`**: it is `w`, and where a function in `w` does not say the type of its
variable, it has some type there. -/
inductive Completes : Written → LF.Term → Prop
  | con (c : String) : Completes (.con c) (.con c)
  | srt (s : LF.Srt) : Completes (.srt s) (.srt s)
  | var (i : Nat) : Completes (.var i) (.var i)
  | pi {A B : Written} {A' B' : LF.Term} : Completes A A' → Completes B B' → Completes (.pi A B) (.pi A' B')
  | lam {A t : Written} {A' t' : LF.Term} : Completes A A' → Completes t t' → Completes (.lam A t) (.lam A' t')
  | function {t : Written} {t' : LF.Term} (A : LF.Term) : Completes t t' → Completes (.function t) (.lam A t')
  | app {f a : Written} {f' a' : LF.Term} : Completes f f' → Completes a a' → Completes (.app f a) (.app f' a')

theorem completes_itself : ∀ t : LF.Term, Completes (.full t) t
  | .con c => .con c
  | .srt s => .srt s
  | .var i => .var i
  | .pi A B => .pi (completes_itself A) (completes_itself B)
  | .lam A t => .lam (completes_itself A) (completes_itself t)
  | .app f a => .app (completes_itself f) (completes_itself a)

/-- **A term in which nothing is left out is completed only by itself.** -/
theorem completes_full : ∀ {t u : LF.Term}, Completes (.full t) u ↔ u = t := by
  refine fun {t u} => ⟨fun completes => ?_, fun same => same ▸ completes_itself t⟩
  induction t generalizing u with
  | con c => cases completes; rfl
  | srt s => cases completes; rfl
  | var i => cases completes; rfl
  | pi A B first second => cases completes with | pi hA hB => rw [first hA, second hB]
  | lam A t first second => cases completes with | lam hA ht => rw [first hA, second ht]
  | app f a first second => cases completes with | app hf ha => rw [first hf, second ha]

/-- `\ x => x` can stand for the identity on `nat`. -/
example : Completes (.function (.var 0)) (.lam (.con "nat") (.var 0)) := .function _ (.var 0)

/-- It cannot stand for a constant function, whatever the type of the variable is. -/
example (A : LF.Term) : ¬ Completes (.function (.var 0)) (.lam A (.con "nat")) := fun completes => by
  cases completes with | function _ inner => cases inner

/-- And a type that is written is not changed. -/
example (A : LF.Term) (other : A ≠ .con "nat") : ¬ Completes (.lam (.con "nat") (.var 0)) (.lam A (.var 0)) :=
  fun completes => by cases completes with | lam type _ => cases type; exact other rfl

/-! ## On the page -/

section
variable {U : Type} {F : Frame (Constructor.signature Terms U)} {Γ : List (Ty K U)}

/-- A function without the type of its variable, on the page. -/
def FunAt (τ : Parameter [] → Ty K U) (t : T F (expr :: Γ) expr) : T F Γ expr :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Fun"), τ⟩, rfl⟩)
    (show Args (ParametricSource.ParameterTerms Terms F) [([expr], expr)] Γ from .cons t .nil)

/-- A function without the type of its variable, on the page. -/
abbrev Fun (t : T F (expr :: Γ) expr) : T F Γ expr := FunAt noSorts t
end

variable {V : Type}

/-- **A written term on the kernel's page**, where its variables stand for the expressions `κ`. -/
def Written.instanceAt : {Γ : List (Ty K V)} → Choice Γ → Written → T (names (V := V)) Γ expr
  | _, κ, .var i => κ i
  | _, _, .con c => constant c
  | _, _, .srt s => sort (universeOf s)
  | _, κ, .pi A B => Pi (A.instanceAt κ) (B.instanceAt κ.bound)
  | _, κ, .lam A t => Lam (A.instanceAt κ) (t.instanceAt κ.bound)
  | _, κ, .function t => Fun (t.instanceAt κ.bound)
  | _, κ, .app f a => App (f.instanceAt κ) (a.instanceAt κ)

/-- A term in which nothing is left out stands on the page as before. -/
theorem instanceAt_full : ∀ (t : LF.Term) {Γ : List (Ty K V)} (κ : Choice Γ),
    (Written.full t).instanceAt κ = instanceAt κ t
  | .var _, _, _ | .con _, _, _ | .srt _, _, _ => rfl
  | .pi A B, _, κ => congrArg₂ Pi (instanceAt_full A κ) (instanceAt_full B κ.bound)
  | .lam A t, _, κ => congrArg₂ Lam (instanceAt_full A κ) (instanceAt_full t κ.bound)
  | .app f a, _, κ => congrArg₂ App (instanceAt_full f κ) (instanceAt_full a κ)

/-! ## In numbers -/

/-- The operation with this name, in numbers. -/
local macro "head% " name:str : term => `(HeadCode.operation (evaluated% (operationNames.idxOf $name)) [])

/-- A written term in numbers, where the constants have the numbers `m`. -/
def Written.tree (m : String → Nat) : Written → Tree
  | .con c => .node (.unknown (m c)) .nil
  | .srt .type => .node (head% "Sort") (.cons 0 (.node (head% "Type") .nil) .nil)
  | .srt .kind => .node (head% "Sort") (.cons 0 (.node (head% "Kind") .nil) .nil)
  | .var i => .idx i
  | .pi A B => .node (head% "Pi") (.cons 0 (A.tree m) (.cons 1 (B.tree m) .nil))
  | .lam A t => .node (head% "Lam") (.cons 0 (A.tree m) (.cons 1 (t.tree m) .nil))
  | .function t => .node (head% "Fun") (.cons 1 (t.tree m) .nil)
  | .app f a => .node (head% "App") (.cons 0 (f.tree m) (.cons 0 (a.tree m) .nil))

section
variable (m : String → Nat) {Γ : List (Ty K V)}

/-- The numbers of everything that has a name on the page. -/
abbrev pageNumbers := provedNumbers formers kernel.constructors kernel.judgments

/-- An expression of the page in numbers. -/
abbrev treeOf {s : Ty K V} (t : T (names (V := V)) Γ s) : Tree := numbered pageNumbers (fun _ => 0) m t

theorem treeOf_constant (c : String) : treeOf m (constant (V := V) (Γ := Γ) c) = .node (.unknown (m c)) .nil := by
  kernel_rfl

theorem treeOf_sort (s : LF.Srt) : treeOf m (sort (universeOf (V := V) (Γ := Γ) s)) = (Written.srt s).tree m := by
  cases s <;> kernel_rfl

theorem treeOf_Pi (A : T (names (V := V)) Γ expr) (B : T names (expr :: Γ) expr) :
    treeOf m (Pi A B) = .node (head% "Pi") (.cons 0 (treeOf m A) (.cons 1 (treeOf m B) .nil)) := by kernel_rfl

theorem treeOf_Lam (A : T (names (V := V)) Γ expr) (t : T names (expr :: Γ) expr) :
    treeOf m (Lam A t) = .node (head% "Lam") (.cons 0 (treeOf m A) (.cons 1 (treeOf m t) .nil)) := by kernel_rfl

theorem treeOf_Fun (t : T (names (V := V)) (expr :: Γ) expr) :
    treeOf m (Fun t) = .node (head% "Fun") (.cons 1 (treeOf m t) .nil) := by kernel_rfl

theorem treeOf_App (f a : T (names (V := V)) Γ expr) :
    treeOf m (App f a) = .node (head% "App") (.cons 0 (treeOf m f) (.cons 0 (treeOf m a) .nil)) := by kernel_rfl

/-- The first `n` expressions are the first `n` variables. -/
def Variables (κ : Choice Γ) (n : Nat) : Prop := ∀ i < n, 
  ∃ v, κ i = .var v ∧ CommonABT.index (S := ParametricSource.ParameterTerms Terms names) v = i

theorem Variables.bound {κ : Choice Γ} {n : Nat} (are : Variables κ n) : Variables κ.bound (n + 1)
  | 0, _ => ⟨.zero, rfl, rfl⟩
  | i + 1, small => by
      obtain ⟨v, same, place⟩ := are i (Nat.lt_of_succ_lt_succ small)
      exact ⟨.succ v, congrArg weaken same, congrArg (· + 1) place⟩

/-- **A written term on the page has the tree of the term.** -/
theorem treeOf_instanceAt : ∀ (w : Written) {n : Nat}, w.WellScoped n → ∀ {Γ : List (Ty K V)} {κ : Choice Γ},
    Variables κ n → treeOf m (w.instanceAt κ) = w.tree m
  | .con c, _, _, _, _, _ => treeOf_constant m c
  | .srt s, _, _, _, _, _ => treeOf_sort m s
  | .var i, _, .var small, _, κ, are => by
      obtain ⟨v, same, place⟩ := are i small
      exact (congrArg (treeOf m) same).trans (congrArg SignatureIndexedABT.Term.idx place)
  | .pi A B, _, .pi first second, _, κ, are => (treeOf_Pi m _ _).trans (by
      rw [treeOf_instanceAt A first are, treeOf_instanceAt B second are.bound, Written.tree])
  | .lam A t, _, .lam first second, _, κ, are => (treeOf_Lam m _ _).trans (by
      rw [treeOf_instanceAt A first are, treeOf_instanceAt t second are.bound, Written.tree])
  | .function t, _, .function inner, _, κ, are => (treeOf_Fun m _).trans (by
      rw [treeOf_instanceAt t inner are.bound, Written.tree])
  | .app f a, _, .app first second, _, κ, are => (treeOf_App m _ _).trans (by
      rw [treeOf_instanceAt f first are, treeOf_instanceAt a second are, Written.tree])
end

/-! ## Completing, for trees -/

mutual
/-- **The second tree completes the first one.** It is the same tree, but a function can have got a type for its
variable. A rewrite rule with a type for a variable has become one without it. -/
inductive Completed : Tree → Tree → Prop
  | variable (i : Nat) : Completed (.idx i) (.idx i)
  | node (h : HeadCode) {ts us : Fields HeadCode} (inner : CompletedAll ts us) : Completed (.node h ts) (.node h us)
  | function (C : Tree) {ts us : Fields HeadCode} (inner : CompletedAll ts us) :
      Completed (.node (head% "Fun") ts) (.node (head% "Lam") (.cons 0 C us))
  | rule (A : Tree) {ts us : Fields HeadCode} (inner : CompletedAll ts us) :
      Completed (.node (head% "Annotated") (.cons 0 A ts)) (.node (head% "Variable") us)

/-- The same for the arguments of an operation, one after the other. -/
inductive CompletedAll : Fields HeadCode → Fields HeadCode → Prop
  | nil : CompletedAll .nil .nil
  | cons (n : Nat) {t u : Tree} {ts us : Fields HeadCode} (first : Completed t u) (others : CompletedAll ts us) :
      CompletedAll (.cons n t ts) (.cons n u us)
end

mutual
theorem Completed.refl : ∀ t : Tree, Completed t t
  | .idx i => .variable i
  | .node h ts => .node h (CompletedAll.refl ts)

theorem CompletedAll.refl : ∀ ts : Fields HeadCode, CompletedAll ts ts
  | .nil => .nil
  | .cons n t ts => .cons n (Completed.refl t) (CompletedAll.refl ts)
end

theorem Completed.same_head {h k : HeadCode} {ts us : Fields HeadCode} (completed : Completed (.node h ts) (.node k us))
    (function : h ≠ head% "Fun") (rule : h ≠ head% "Annotated") : h = k ∧ CompletedAll ts us := by
  cases completed with
  | node _ inner => exact ⟨rfl, inner⟩
  | function => exact absurd rfl function
  | rule => exact absurd rfl rule

/-- **If the tree of a term completes the tree of a written term, then the term completes the written term.** -/
theorem completes_of_trees {m : String → Nat} (apart : Function.Injective m) : ∀ {w : Written} {t : LF.Term},
    Completed (w.tree m) ((Written.full t).tree m) → Completes w t := by
  intro w
  induction w with
  | con c =>
    intro t completed
    cases t with
    | con c' =>
      obtain ⟨same, _⟩ := completed.same_head (fun no => by cases no) (fun no => by cases no)
      obtain rfl := apart (HeadCode.unknown.inj same)
      exact .con c
    | srt s => cases s <;> cases completed
    | _ => cases completed
  | srt s =>
    intro t completed
    cases t with
    | srt s' =>
      cases s <;> cases s' <;> first
        | exact .srt _
        | (cases completed with | node _ inner => cases inner with | cons _ first _ => cases first)
    | _ => cases s <;> cases completed
  | var i =>
    intro t completed
    cases t with
    | var j => cases completed; exact .var i
    | srt s => cases s <;> cases completed
    | _ => cases completed
  | pi A B hA hB =>
    intro t completed
    cases t with
    | pi A' B' =>
      cases completed with | node _ inner => cases inner with | cons _ first others => cases others with
        | cons _ second _ => exact .pi (hA first) (hB second)
    | srt s => cases s <;> cases completed
    | _ => cases completed
  | lam A t hA ht =>
    intro t completed
    cases t with
    | lam A' t' =>
      cases completed with | node _ inner => cases inner with | cons _ first others => cases others with
        | cons _ second _ => exact .lam (hA first) (ht second)
    | srt s => cases s <;> cases completed
    | _ => cases completed
  | function t ht =>
    intro t completed
    cases t with
    | lam A' t' =>
      cases completed with | function _ inner => cases inner with | cons _ first _ => exact .function A' (ht first)
    | srt s => cases s <;> cases completed
    | _ => cases completed
  | app f a hf ha =>
    intro t completed
    cases t with
    | app f' a' =>
      cases completed with | node _ inner => cases inner with | cons _ first others => cases others with
        | cons _ second _ => exact .app (hf first) (ha second)
    | srt s => cases s <;> cases completed
    | _ => cases completed

/-! ## The test -/

/-- A term of a question and the term of the answer. The first part says whether the term of the question stands in a
goal `W and t of B`. -/
structure Pair (I : Type) where
  goal : Bool
  question : SignatureIndexedABT.Term I
  answer : SignatureIndexedABT.Term I

/-- **The judgments that answer with a term**: the place of the term in the question, the place of the answer, and
whether the first is a goal. -/
def answering : List (String × Nat × Nat × Bool) := [("type", 0, 1, false), ("sorted", 0, 1, false),
  ("product", 0, 1, false), ("checks", 0, 2, false), ("pattern", 0, 1, false), ("suits", 0, 2, false),
  ("keeps", 0, 3, false), ("under", 3, 4, true), ("last", 1, 2, true)]

/-- The same for the judgments by their numbers. -/
def answerPlaces : List (Option (Nat × Nat × Bool)) := evaluated%
  (judgmentNames.map fun name => List.lookup name answering)

section
variable {I : Type}

/-- The argument at this place, if no variable is bound in it. -/
def argumentAt : Nat → Fields I → Option (SignatureIndexedABT.Term I)
  | 0, .cons 0 t _ => some t
  | n + 1, .cons _ _ rest => argumentAt n rest
  | _, _ => none

/-- The two terms of the judgment with the number `i`. -/
def pairAt (i : Nat) (arguments : Fields I) : Option (Pair I) :=
  (answerPlaces[i]?.join).bind fun places => (argumentAt places.1 arguments).bind fun t =>
    (argumentAt places.2.1 arguments).map fun u => ⟨places.2.2, t, u⟩
end

/-- The answer completes the term of the question. -/
def Pair.Right (p : Pair HeadCode) : Prop :=
  if p.goal then ∀ W t B, p.question = .node (head% "Wanted") (.cons 0 W (.cons 0 t (.cons 0 B .nil))) →
    Completed t p.answer
  else Completed p.question p.answer

/-- The two terms of a judgment in numbers. -/
def termsOf : Tree → Option (Pair HeadCode)
  | .node (.judgment i _) arguments => pairAt i arguments
  | _ => none

/-- **The claim about a judgment in numbers**: if it answers with a term, then the answer completes the term of the
question. -/
def AnswerCompletes (j : Tree) : Prop := ∀ p, termsOf j = some p → p.Right

/-- The two terms of a judgment of an inference. -/
def pairOf : SchemeTree → Option (Pair (HeadCode ⊕ Nat))
  | .node (.inl (.judgment i _)) arguments => pairAt i arguments
  | _ => none

/-- An instance of two terms. -/
def Pair.instanceOf (sorts : List SortCode) (values : List Tree) (depth : Nat) (p : Pair (HeadCode ⊕ Nat)) :
    Pair HeadCode :=
  ⟨p.goal, CodedDerivations.instanceOf sorts values depth p.question,
    CodedDerivations.instanceOf sorts values depth p.answer⟩

/-- If the goal is written out, then its term stands in the question. -/
def Pair.opened (p : Pair (HeadCode ⊕ Nat)) : Pair (HeadCode ⊕ Nat) :=
  match p.goal, p.question with
  | true, .node (.inl h) (.cons 0 _ (.cons 0 t (.cons 0 _ .nil))) =>
      if h.same (head% "Wanted") then ⟨false, t, p.answer⟩ else p
  | _, _ => p

mutual
/-- **Whether an answer is put together from known answers as the term of the question is from their questions**, below
so many variables. -/
def completing (known : List (Nat × Pair (HeadCode ⊕ Nat))) (depth : Nat) : SchemeTree → SchemeTree → Bool
  | t, u => known.any (fun k => !k.2.goal && Nat.beq k.1 depth && (k.2.question.equal t && k.2.answer.equal u)) ||
      (t.equal u || match t, u with
        | .node (.inl h) ts, .node (.inl h') us => (h.same h' && completingAll known depth ts us) ||
            ((h.same (head% "Fun") && h'.same (head% "Lam") && match us with
                | .cons 0 _ us => completingAll known depth ts us
                | _ => false) ||
              (h.same (head% "Annotated") && h'.same (head% "Variable") && match ts with
                | .cons 0 _ ts => completingAll known depth ts us
                | _ => false))
        | _, _ => false)
termination_by structural t => t

/-- The same for the arguments of an operation. -/
def completingAll (known : List (Nat × Pair (HeadCode ⊕ Nat))) (depth : Nat) :
    Fields (HeadCode ⊕ Nat) → Fields (HeadCode ⊕ Nat) → Bool
  | .nil, .nil => true
  | .cons n t ts, .cons n' u us => Nat.beq n n' && (completing known (depth + n) t u && completingAll known depth ts us)
  | _, _ => false
termination_by structural ts => ts
end

section Right
variable (sorts : List SortCode) (values : List Tree)

theorem argumentAt_fill (depth : Nat) : ∀ (n : Nat) (ts : Fields (HeadCode ⊕ Nat)),
    argumentAt n (fillFields (HeadCode.subst sorts) (fun n => values[n]?.getD (.idx 0)) depth ts) =
      (argumentAt n ts).map (instanceOf sorts values depth)
  | 0, .nil => rfl
  | 0, .cons 0 _ _ => rfl
  | 0, .cons (_ + 1) _ _ => rfl
  | _ + 1, .nil => rfl
  | n + 1, .cons _ _ rest => argumentAt_fill depth n rest

/-- The two terms of an instance are the instances of the two terms. -/
theorem pairAt_fill (depth i : Nat) (ts : Fields (HeadCode ⊕ Nat)) :
    pairAt i (fillFields (HeadCode.subst sorts) (fun n => values[n]?.getD (.idx 0)) depth ts) =
      (pairAt i ts).map (Pair.instanceOf sorts values depth) := by
  unfold pairAt
  cases answerPlaces[i]?.join with
  | none => rfl
  | some places =>
    simp only [Option.bind_some, argumentAt_fill]
    cases argumentAt places.1 ts with
    | none => rfl
    | some t => cases argumentAt places.2.1 ts <;> rfl

/-- It is the same whether the goal or the term in it is looked at. -/
theorem opened_right (depth : Nat) (p : Pair (HeadCode ⊕ Nat)) :
    (p.opened.instanceOf sorts values depth).Right ↔ (p.instanceOf sorts values depth).Right := by
  obtain ⟨goal, question, answer⟩ := p
  unfold Pair.opened
  split
  · next h W t B isGoal written =>
    obtain rfl : goal = true := isGoal
    split
    · next wanted =>
      obtain rfl := (HeadCode.same_iff _ _).mp wanted
      obtain rfl : question = _ := written
      refine ⟨fun right W t B same => ?_, fun right => right _ _ _ rfl⟩
      injection same with _ same
      injection same with _ _ same
      injection same with _ same _
      exact same ▸ right
    · rfl
  · rfl

variable {sorts values} {known : List (Nat × Pair (HeadCode ⊕ Nat))}

mutual
/-- **What passes the test is right for all sorts and values** for which the known answers are right. -/
theorem completing_right (right : ∀ k ∈ known, (k.2.instanceOf sorts values k.1).Right) (depth : Nat)
    (t u : SchemeTree) (passes : completing known depth t u = true) :
    Completed (instanceOf sorts values depth t) (instanceOf sorts values depth u) := by
  unfold completing at passes
  rcases Bool.or_eq_true_iff.mp passes with found | passes
  · obtain ⟨⟨n, goal, question, answer⟩, mem, all⟩ := List.any_eq_true.mp found
    obtain ⟨both, terms⟩ := Bool.and_eq_true_iff.mp all
    obtain ⟨plain, place⟩ := Bool.and_eq_true_iff.mp both
    obtain ⟨first, second⟩ := Bool.and_eq_true_iff.mp terms
    obtain rfl : goal = false := (Bool.not_eq_true' _).mp plain
    obtain rfl : n = depth := Nat.eq_of_beq_eq_true place
    obtain rfl : question = t := (SignatureIndexedABT.Term.equal_iff _ _).mp first
    obtain rfl : answer = u := (SignatureIndexedABT.Term.equal_iff _ _).mp second
    exact right _ mem
  rcases Bool.or_eq_true_iff.mp passes with same | passes
  · obtain rfl := (SignatureIndexedABT.Term.equal_iff _ _).mp same
    exact .refl _
  match t, u, passes with
  | .node (.inl h) ts, .node (.inl h') us, passes =>
      rcases Bool.or_eq_true_iff.mp passes with alike | passes
      · obtain ⟨heads, inner⟩ := Bool.and_eq_true_iff.mp alike
        obtain rfl := (HeadCode.same_iff _ _).mp heads
        exact .node _ (completingAll_right right depth ts us inner)
      rcases Bool.or_eq_true_iff.mp passes with function | rule
      · obtain ⟨heads, inner⟩ := Bool.and_eq_true_iff.mp function
        obtain ⟨first, second⟩ := Bool.and_eq_true_iff.mp heads
        obtain rfl := (HeadCode.same_iff _ _).mp first
        obtain rfl := (HeadCode.same_iff _ _).mp second
        match us, inner with
        | .cons 0 C us, inner => exact .function _ (completingAll_right right depth ts us inner)
      · obtain ⟨heads, inner⟩ := Bool.and_eq_true_iff.mp rule
        obtain ⟨first, second⟩ := Bool.and_eq_true_iff.mp heads
        obtain rfl := (HeadCode.same_iff _ _).mp first
        obtain rfl := (HeadCode.same_iff _ _).mp second
        match ts, inner with
        | .cons 0 A ts, inner => exact .rule _ (completingAll_right right depth ts us inner)

theorem completingAll_right (right : ∀ k ∈ known, (k.2.instanceOf sorts values k.1).Right) (depth : Nat)
    (ts us : Fields (HeadCode ⊕ Nat)) (passes : completingAll known depth ts us = true) :
    CompletedAll (fillFields (HeadCode.subst sorts) (fun n => values[n]?.getD (.idx 0)) depth ts)
      (fillFields (HeadCode.subst sorts) (fun n => values[n]?.getD (.idx 0)) depth us) := by
  match ts, us, passes with
  | .nil, .nil, _ => exact .nil
  | .cons n t ts, .cons n' u us, passes =>
      obtain ⟨count, passes⟩ := Bool.and_eq_true_iff.mp passes
      obtain ⟨first, others⟩ := Bool.and_eq_true_iff.mp passes
      obtain rfl := Nat.eq_of_beq_eq_true count
      exact .cons n (completing_right right (depth + n) t u first) (completingAll_right right depth ts us others)
end
end Right

/-! ### The inferences -/

/-- The answers in the premises of an inference that are judgments with a number in `p`. -/
def knownAnswers (p : Nat → Bool) (c : InferenceCode) : List (Nat × Pair (HeadCode ⊕ Nat)) :=
  c.premises.filterMap fun a =>
    if (judgmentOf a.judgment).any p then (pairOf a.judgment).map fun q => (a.binders.length, q.opened) else none

/-- **Whether an inference completes what the file writes**: the answer in its conclusion is put together from the
answers in its premises, and no premise assumes a judgment that answers. The number of its judgment is in `p`. -/
def completes (p : Nat → Bool) (c : InferenceCode) : Bool :=
  !c.concludes p || ((c.premises.all fun a => a.hypotheses.all fun h => !(judgmentOf h).any p) &&
    match (pairOf c.conclusion).map Pair.opened with
    | none => true
    | some q => if q.goal then (knownAnswers p c).any fun k => k.2.goal && Nat.beq k.1 0 &&
          (k.2.question.equal q.question && k.2.answer.equal q.answer)
        else completing (knownAnswers p c) 0 q.question q.answer)

/-- **An inference that passes the test keeps the claim.** -/
theorem keeps_of_completes {p : Nat → Bool} {c : InferenceCode} (passes : completes p c = true) :
    c.KeepsClaimed p AnswerCompletes := by
  intro concluded
  rcases Bool.or_eq_true_iff.mp passes with not | passes
  · rw [concluded] at not
    cases not
  obtain ⟨free, passes⟩ := Bool.and_eq_true_iff.mp passes
  refine ⟨fun a mem h inside => ?_, fun sorts values premises => ?_⟩
  · have here := List.all_eq_true.mp (List.all_eq_true.mp free a mem) h inside
    exact (Bool.not_eq_true' _).mp here
  have known : ∀ k ∈ knownAnswers p c, (k.2.instanceOf sorts values k.1).Right := by
    intro k mem
    obtain ⟨a, inside, same⟩ := List.mem_filterMap.mp mem
    split at same
    · next is =>
      have claim := premises a inside is
      obtain ⟨bs, hs, j⟩ := a
      match j, is, same, claim with
      | .node (.inl (.judgment i as)) ts, is, same, claim =>
        obtain ⟨q, there, rfl⟩ := Option.map_eq_some_iff.mp same
        exact (opened_right sorts values _ q).mpr (claim _
          ((pairAt_fill sorts values _ i ts).trans (congrArg (Option.map _) there)))
    · cases same
  obtain ⟨parameters, unknowns, asks, conclusion⟩ := c
  match conclusion, concluded, passes with
  | .node (.inl (.judgment i as)) ts, concluded, passes =>
    intro q there
    obtain ⟨q, found, rfl⟩ := Option.map_eq_some_iff.mp ((pairAt_fill sorts values 0 i ts).symm.trans there)
    refine (opened_right sorts values 0 q).mp ?_
    have passes : (if q.opened.goal then
        (knownAnswers p ⟨parameters, unknowns, asks, .node (.inl (.judgment i as)) ts⟩).any fun k =>
          k.2.goal && Nat.beq k.1 0 && (k.2.question.equal q.opened.question && k.2.answer.equal q.opened.answer)
        else completing (knownAnswers p ⟨parameters, unknowns, asks, .node (.inl (.judgment i as)) ts⟩) 0
          q.opened.question q.opened.answer) = true := by
      have here : pairOf (.node (.inl (.judgment i as)) ts) = some q := found
      simpa only [here, Option.map_some] using passes
    split at passes
    · next goal =>
      obtain ⟨⟨n, isGoal, question, answer⟩, mem, all⟩ := List.any_eq_true.mp passes
      obtain ⟨both, terms⟩ := Bool.and_eq_true_iff.mp all
      obtain ⟨plain, place⟩ := Bool.and_eq_true_iff.mp both
      obtain ⟨first, second⟩ := Bool.and_eq_true_iff.mp terms
      obtain rfl : n = 0 := Nat.eq_of_beq_eq_true place
      obtain rfl : question = _ := (SignatureIndexedABT.Term.equal_iff _ _).mp first
      obtain rfl : answer = _ := (SignatureIndexedABT.Term.equal_iff _ _).mp second
      obtain rfl : isGoal = q.opened.goal := plain.trans goal.symm
      exact known _ mem
    · next plain =>
      have right := completing_right known 0 _ _ passes
      unfold Pair.Right Pair.instanceOf
      rw [ite_eq_right plain]
      exact right

/-! ### The page -/

/-- Whether a judgment answers with a term. -/
def answers (i : Nat) : Bool := (answerPlaces[i]?.join).isSome

/-- Whether a judgment answers with a term of the file. The others that answer with a term are about rewrite rules. -/
def answersTerm (i : Nat) : Bool := answers i && claimed i

/-- **In every inference of the page the answer completes what the file writes**, if the answers in its premises do. -/
theorem inferences_complete : inferences.all (completes answers) = true ∧
    inferences.all (completes answersTerm) = true := by
  constructor <;> kernel_reflexivity

/-- Of the 149 inferences, 35 answer with a term, 13 of them with a term of the file. -/
theorem answers_counted : (inferences.filter (·.concludes answers)).length = 35 ∧
    (inferences.filter (·.concludes answersTerm)).length = 13 := by
  constructor <;> kernel_reflexivity

section
variable [DecidableEq V] {m : (names (V := V)).Names → Nat} {C : GuardedPremises.Interpretation (names (V := V))}
  {told : FamilyFormation.Instances Judged (names (V := V))}

set_option smartUnfolding false in
/-- **What every answer of the kernel keeps**: it completes the term of the question. What the kernel is told must not
conclude a judgment with a number in `p`. -/
theorem completed_of_answer {p : Nat → Bool} (passes : inferences.all (completes p) = true)
    (apart : p kernel.judgments.length = false)
    (silent : ∀ ps q, told ps q → ¬ Concerns formers p q) {q : GuardedPremises.Query Judged (names (V := V))}
    (answered : AnswersWith kernel C told q) : ClaimHolds formers p AnswerCompletes (fun _ => 0) m q :=
  claimed_of_answer inferences_read.1 (fun _ mem => keeps_of_completes (List.all_eq_true.mp passes _
      (inferences_eq ▸ List.mem_map_of_mem mem))) apart
    (fun ps q it _ => fun _ concerns => absurd concerns (silent ps q it)) answered
end

/-! ## What the kernel answers -/

/-- Constants can be numbered. -/
theorem exists_numbers : ∃ m : String → Nat, Function.Injective m := by
  have : Countable Char := Function.Injective.countable (f := Char.toNat) fun _ _ => Char.toNat_inj.mp
  have : Countable String := Function.Injective.countable (f := String.toList) fun _ _ => String.toList_inj.mp
  exact exists_injective_nat String

/-- **A written term on the kernel's page**, in a context. -/
def Written.expression (Δ : Ctx) (w : Written) : T (names (V := V)) (scopeIn Δ) expr :=
  w.instanceAt fun i => DeduktiComputationSource.expression Δ (.var i)

theorem expression_full (Δ : Ctx) (t : LF.Term) : (Written.full t).expression (V := V) Δ = expression Δ t :=
  (instanceAt_full t _).trans (expression_eq Δ t).symm

theorem variables_expression : (Δ : Ctx) → Variables (fun i => expression (V := V) Δ (.var i)) Δ.length
  | [] => fun _ impossible => absurd impossible (Nat.not_lt_zero _)
  | _ :: Δ => fun
    | 0, _ => ⟨.zero, rfl, rfl⟩
    | i + 1, small => by
        obtain ⟨v, same, place⟩ := variables_expression Δ i (Nat.lt_of_succ_lt_succ small)
        exact ⟨.succ v, (read_weaken (DeduktiLogicSource.variableAt Δ i)).trans (congrArg weaken same),
          congrArg (· + 1) place⟩

section
variable {Δ : Ctx} {w : Written} {u : LF.Term} (question : w.WellScoped Δ.length) (answer : LF.WellScoped Δ.length u)
include question answer

/-- What `Completed` says of the expressions of a written term and of a term. -/
theorem completes_of_expressions {m : String → Nat} (apart : Function.Injective m)
    (completed : Completed (treeOf m (w.expression (V := V) Δ)) (treeOf m (expression (V := V) Δ u))) :
    Completes w u := by
  refine completes_of_trees apart ?_
  rw [← treeOf_instanceAt m w question (variables_expression (V := V) Δ),
    ← treeOf_instanceAt m (.full u) (Written.wellScoped_full answer) (variables_expression (V := V) Δ)]
  exact (congrArg (fun e => Completed (treeOf m (w.expression Δ)) (treeOf m e)) (expression_full (V := V) Δ u)).mpr
    completed
end

section
set_option smartUnfolding false

/-- What a file may tell is never an answer to a question about a term. -/
theorem tells_no_answer {Θ : GSLT.Dedukti.Theory} {ps : List (GuardedPremises.Query Judged (names (V := V)))}
    {q : GuardedPremises.Query Judged (names (V := V))} (told : Tells Θ ps q) :
    ¬ Concerns formers answersTerm q := by
  cases told with
  | claimless nothing => exact fun concerns => nothing (Bool.and_eq_true_iff.mp concerns).2
  | _ =>
    refine Bool.eq_false_iff.mp ?_
    kernel_rfl

variable [DecidableEq V] {Θ : GSLT.Dedukti.Theory} {C : GuardedPremises.Interpretation (names (V := V))}
  {told : FamilyFormation.Instances Judged (names (V := V))} (from_file : ∀ ps q, told ps q → Tells Θ ps q)
  {Δ : Ctx} {hs : GuardedPremises.Facts Judged (names (V := V)) (scopeIn Δ)} (declared : HasContext Δ hs)
  {w : Written} {u : LF.Term} (question : w.WellScoped Δ.length) (answer : LF.WellScoped Δ.length u)
include from_file declared question answer

/-- A judgment that answers with a term. Its places are given. -/
theorem completes_of_answer {j : J (names (V := V)) (scopeIn Δ)}
    (answered : AnswersWith kernel C told ⟨scopeIn Δ, hs, j⟩) (answering : answersTerm (numberOf formers j) = true)
    (places : ∀ m, termsOf (numberedJudgment pageNumbers (fun _ => 0) m (plain j)) =
      some ⟨false, treeOf m (w.expression (V := V) Δ), treeOf m (expression (V := V) Δ u)⟩) : Completes w u := by
  obtain ⟨m, apart⟩ := exists_numbers
  have claim := completed_of_answer (m := m) inferences_complete.2 (by kernel_rfl)
    (fun ps q it => tells_no_answer (from_file ps q it)) answered
    (fun h mem => by
      obtain ⟨_, _, _, rfl⟩ := declared h mem
      kernel_rfl) answering
  exact completes_of_expressions (V := V) question answer apart (claim _ (places m))

/-- **The type that the kernel computes is the type of the term in the file**: if it answers `type(w, u, A)`, then `u`
completes `w`. -/
theorem completes_of_type {A : T names (scopeIn Δ) expr}
    (computed : AnswersWith kernel C told ⟨scopeIn Δ, hs, typeOf (w.expression Δ) (expression Δ u) A⟩) :
    Completes w u :=
  completes_of_answer from_file declared question answer computed (by kernel_rfl) fun _ => by kernel_rfl

/-- **What it accepts as a type is the type in the file**: if it answers `sorted(w, u, s)`, then `u` completes `w`. -/
theorem completes_of_sorted {s : T names (scopeIn Δ) univ}
    (accepted : AnswersWith kernel C told ⟨scopeIn Δ, hs, sorted (w.expression Δ) (expression Δ u) s⟩) :
    Completes w u :=
  completes_of_answer from_file declared question answer accepted (by kernel_rfl) fun _ => by kernel_rfl

/-- **What it checks is the term in the file**: if it answers `checks(w, A, u)`, then `u` completes `w`. -/
theorem completes_of_checks {A : T names (scopeIn Δ) expr}
    (checked : AnswersWith kernel C told ⟨scopeIn Δ, hs, checks (w.expression Δ) A (expression Δ u)⟩) :
    Completes w u :=
  completes_of_answer from_file declared question answer checked (by kernel_rfl) fun _ => by kernel_rfl
end

/-! ### Rewrite rules -/

section
variable {U : Type}

theorem rule_arity : K "Rule" = some 0 := by decide +kernel
theorem fact_arity : K "Fact" = some 0 := by decide +kernel

/-- Rewrite rules with their variables. -/
def rule : Ty K U := .con "Rule" [] rule_arity
/-- Facts about the variables of a rule. -/
def fact : Ty K U := .con "Fact" [] fact_arity

/-- `keeps(R, S, W, Q)`: the rule `R` keeps types if the facts `S` and `W` hold, and `Q` is `R` with all its parts. -/
def keeps {F : Frame (Constructor.signature Terms U)} {Γ : List (Ty K U)} (R : T F Γ rule) (S W : T F Γ fact)
    (Q : T F Γ rule) : J F Γ := ⟨⟨.inl (judgment% "keeps"), noSorts⟩, .cons R (.cons S (.cons W (.cons Q .nil)))⟩
end

section
set_option smartUnfolding false
variable [DecidableEq V] {C : GuardedPremises.Interpretation (names (V := V))}
  {told : FamilyFormation.Instances Judged (names (V := V))}

/-- **A rule that the kernel answers is the rule in the file.** Only the types of functions have been filled in, and the
types of the variables of the rule have been left out. The kernel must not be told such an answer. -/
theorem completed_of_keeps (silent : ∀ ps q, told ps q → ¬ Concerns formers answers q) {R Q : T names [] rule}
    {S W : T names [] fact} (answered : AnswersWith kernel C told ⟨[], [], keeps R S W Q⟩)
    (m : (names (V := V)).Names → Nat) : Completed (treeOf m R) (treeOf m Q) := by
  have claim := completed_of_answer (m := m) inferences_complete.1 (by kernel_rfl) silent answered
    (fun _ mem => (List.not_mem_nil mem).elim) (by show answers _ = true; kernel_rfl)
  exact claim ⟨false, treeOf m R, treeOf m Q⟩ (by kernel_rfl)
end

/-! ## Inferences that change what the file writes -/

/-- The inference of the page with this name, in numbers. -/
local macro "code% " name:str : term =>
  `((inferences[evaluated% (inferenceNames.idxOf $name)]'(by decide +kernel)))

/-- The term of the answer is the term of the question. -/
def unchanged (j : Tree) : Bool := (termsOf j).all fun p => !p.goal && p.question.equal p.answer

theorem completes_of_unchanged {j : Tree} (same : unchanged j = true) : AnswerCompletes j := by
  intro p found
  rw [unchanged, found] at same
  obtain ⟨plain, terms⟩ := Bool.and_eq_true_iff.mp same
  unfold Pair.Right
  rw [ite_eq_right (Bool.ne_true_of_eq_false ((Bool.not_eq_true' _).mp plain)),
    (SignatureIndexedABT.Term.equal_iff _ _).mp terms]
  exact .refl _

/-- **An inference that does not keep the claim**: at some values its premises answer with the terms of the questions,
and what it answers does not complete the term of its question. -/
theorem not_keeps {c : InferenceCode} (values : List Tree) (concluded : c.concludes answersTerm = true)
    (premises : (c.premises.all fun a => unchanged (instanceOf [] values a.binders.length a.judgment)) = true)
    {t u : Tree} (terms : termsOf (instanceOf [] values 0 c.conclusion) = some ⟨false, t, u⟩)
    (apart : ¬ Completed t u) : ¬ c.KeepsClaimed answersTerm AnswerCompletes := fun keeps =>
  apart ((keeps concluded).2 [] values
    (fun a mem _ => completes_of_unchanged (List.all_eq_true.mp premises a mem)) _ terms)

/-- `ChecksFunction` without its last premise, which checks the body of the function. -/
def bodyForgotten : InferenceCode :=
  { code% "ChecksFunction" with premises := (code% "ChecksFunction").premises.dropLast }

/-- `TypeApplication`, but in the answer the argument stands before the function. -/
def applicationExchanged : InferenceCode :=
  { code% "TypeApplication" with conclusion := match (code% "TypeApplication").conclusion with
      | .node j (.cons 0 question (.cons 0 (.node app (.cons 0 g (.cons 0 b .nil))) type)) =>
          .node j (.cons 0 question (.cons 0 (.node app (.cons 0 b (.cons 0 g .nil))) type))
      | other => other }

/-- Neither passes the test. -/
example : completes answersTerm bodyForgotten = false ∧ completes answersTerm applicationExchanged = false := by
  constructor <;> kernel_reflexivity

/-- **The answer needs the premise on the body**: without it a constant function is answered for `\ x => x`. -/
theorem body_needed : ¬ bodyForgotten.KeepsClaimed answersTerm AnswerCompletes := by
  refine not_keeps (t := .node (head% "Fun") (.cons 1 (.idx 0) .nil))
    (u := .node (head% "Lam") (.cons 0 (.node (.unknown 0) .nil) (.cons 1 (.node (.unknown 0) .nil) .nil)))
    (.idx 0 :: List.replicate 6 (.node (.unknown 0) .nil)) (by kernel_reflexivity) (by kernel_reflexivity)
    (by kernel_rfl) fun completed => ?_
  cases completed with | function _ inner => cases inner with | cons _ first _ => cases first

/-- **The parts of an answer stand where the file writes them**: otherwise `a f` is answered for `f a`. -/
theorem places_needed : ¬ applicationExchanged.KeepsClaimed answersTerm AnswerCompletes := by
  refine not_keeps
    (t := .node (head% "App") (.cons 0 (.node (.unknown 0) .nil) (.cons 0 (.node (.unknown 1) .nil) .nil)))
    (u := .node (head% "App") (.cons 0 (.node (.unknown 1) .nil) (.cons 0 (.node (.unknown 0) .nil) .nil)))
    [.node (.unknown 0) .nil, .node (.unknown 1) .nil, .node (.unknown 0) .nil, .node (.unknown 1) .nil,
      .node (.unknown 2) .nil, .node (.unknown 2) .nil] (by kernel_reflexivity) (by kernel_reflexivity)
    (by kernel_rfl) fun completed => ?_
  cases completed with | node _ inner => cases inner with | cons _ first _ => cases first

end Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource
