module

public import Mettapedia.GSLT.Compilation.Correctness.Families.Questions

/-!
# Common contexts for the parts of an authored question

Each origin uses its own de Bruijn numbers. Join the contexts in
declaration order, interpreting earlier dependencies before deciding
whether the next slot is shared. A rigid object retains its name and
its sort. Caller slots and rigid objects have disjoint names.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation.QuestionContexts

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open IndCompiler.Contextual DependentJudgments
open LbnfDecode (Decode)

inductive Label
  | rigid (name : Atom)
  | caller (name : String)
  deriving DecidableEq

structure Frame where
  size : Nat
  context : Context size
  names : Fin size → Label

namespace Frame

def empty : Frame := ⟨0,.nil,Fin.elim0⟩
def snoc (f : Frame) (t : Term f.size) (x : Label) : Frame :=
  ⟨_,f.context.snoc t,Fin.cases x f.names⟩

end Frame

/-- Two distinct original names cannot become one by accident, even
if the declared action identifies their types. Equal rigid names of
different original sorts can meet when the sorts do. -/
structure Placement (s t : Frame) where
  map : Ren s.size t.size
  named : ∀ j, t.names (map j) = s.names j
  typed : ∀ j, t.context.lookup (map j) = rename map (s.context.lookup j)

namespace Placement

variable {s t u : Frame}

theorem distinct (p : Placement s t) (i j : Fin s.size)
    (diff : s.names i ≠ s.names j) : p.map i ≠ p.map j := by
  intro eq
  apply diff
  rw [← p.named,← p.named j,eq]

theorem valid (p : Placement s t) (e : Entry) :
    FormationSensitive.CtxMor (rules e) s.context t.context (renSub p.map) := by
  intro j
  rw [subst_renSub,← p.typed]
  exact .var _

def identity (s : Frame) : Placement s s where
  map := idRen
  named _ := rfl
  typed _ := by simp; rfl

def compose (a : Placement s t) (b : Placement t u) : Placement s u where
  map := b.map ∘ a.map
  named i := (b.named _).trans (a.named _)
  typed _ := by simp only [Function.comp_apply,b.typed,a.typed,rename_comp]; rfl

def prior (s : Frame) (a : Term s.size) (x : Label) : Placement s (s.snoc a x) where
  map := wk
  named _ := rfl
  typed _ := rfl

def extend (p : Placement s t) (a : Term s.size) (x : Label)
    (j : Fin t.size) (label : t.names j = x)
    (fit : t.context.lookup j = rename p.map a) : Placement (s.snoc a x) t where
  map := Fin.cases j p.map
  named i := by
    cases i using Fin.cases
    · exact label
    · exact p.named _
  typed i := by
    cases i using Fin.cases
    · simpa only [Frame.snoc,Ctx.lookup_snoc_zero,rename_comp] using! fit
    · rename_i i
      simpa only [Frame.snoc,Ctx.lookup_snoc_succ,rename_comp] using! p.typed i

end Placement

structure Join (s t : Frame) where
  frame : Frame
  left : Placement s frame
  right : Placement t frame

/-- Lookup is sensitive to the complete dependent type. In particular
two instances of an indexed sort do not share a slot on the strength
of an equal spelling alone. -/
def append (s : Frame) (a : Term s.size) (x : Label)
    {t : Frame} (j : Join t s) : Decode (Join t (s.snoc a x)) := do
  let b := rename j.right.map a
  let choices := List.finRange j.frame.size
  match found : choices.find? (fun i =>
    decide (j.frame.names i = x ∧ j.frame.context.lookup i = b)) with
  | some i =>
    have selected := List.find?_some found
    have yes := of_decide_eq_true selected
    return ⟨j.frame,j.left,j.right.extend a x i yes.1 yes.2⟩
  | none =>
    if (match x with | .caller _ => true | _ => false) &&
        choices.any (fun i => decide (j.frame.names i = x)) then
      throw "a caller slot was assigned two different types"
    let add := Placement.prior j.frame b x
    let before := j.right.compose add
    return ⟨_,j.left.compose add,before.extend a x (0 : Fin (j.frame.size+1)) rfl (by
      change rename wk (rename j.right.map a) = _
      rw [rename_comp]; rfl)⟩

def joinInto (t : Frame) :
    {n : Nat} → (Γ : Context n) → (xs : Fin n → Label) → Decode (Join t ⟨n,Γ,xs⟩)
  | 0,.nil,_ => pure ⟨t,.identity t,⟨Fin.elim0,fun j => Fin.elim0 j,fun j => Fin.elim0 j⟩⟩
  | n+1,.snoc Γ a,xs => do
    let s : Frame := ⟨_,Γ,fun i => xs i.succ⟩
    let j ← joinInto t Γ s.names
    have same : s.snoc a (xs 0) = Frame.mk _ (Γ.snoc a) xs := by
      have names : (Fin.cases (xs 0) s.names : Fin (n+1) → Label) = xs := by
        funext i; cases i using Fin.cases <;> rfl
      exact congrArg (Frame.mk _ (Γ.snoc a)) names
    return same ▸ (← append s a (xs 0) j)

def join (s t : Frame) : Decode (Join s t) := joinInto s t.context t.names

#print axioms Placement.valid
#print axioms Placement.distinct

end Mettapedia.GSLT.FamilyInterpretation.QuestionContexts
