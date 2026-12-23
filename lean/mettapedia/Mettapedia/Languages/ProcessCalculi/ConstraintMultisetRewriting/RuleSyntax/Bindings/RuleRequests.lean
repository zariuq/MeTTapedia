module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.OpenRule

/-!
# A fixed request signature for open rules

The caller supplies a frame extension. An opening returns a jointly fresh
substitution in that extension.
Three address queries choose linear inputs, read-only inputs and output
locations. Each guard asks one entailment question and each collection
binds its actual observed set. None of these primitives takes a program,
a rule index, a firing or an admission certificate as an argument.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.OpenRule

open Interface (Frames)
open Bulk (Board visible)
open Adaptive (Returns ask thenDo done returns_ask returns_then returns_done)
open MeTTaCalculus.OccurrenceCommits

universe uObj uExt uSite
variable {Obj : Type uObj} {O Q : Type} {Tm : Obj → Type} {Hom : Obj → Obj → Type}
  {a b : Obj} {E : Extensions.{uObj,0,uExt} Hom} {P : Program.{uObj,0,uSite} Tm}

/-- Address choices are requests for ordered witnesses, preserving the
pattern order and the multiplicity of repeated reads. -/
inductive Solver (Tm : Obj → Type) (E : Extensions.{uObj,0,uExt} Hom)
    (O Q : Type) (a : Obj) : Type → Type → Type (max 1 uObj uExt)
  | openAt (e : E.Ext a) (b : Obj) :
      Solver Tm E O Q a (Board (Tm a) O Q × List (Tm b)) (Hom b (E.target e))
  | take : Solver Tm E O Q a (ℕ × Finset O) (List O)
  | read : Solver Tm E O Q a (ℕ × Finset O × List O) (List O)
  | create : Solver Tm E O Q a (ℕ × Finset O) (List O)
  | checkAt (b : Obj) : Solver Tm E O Q a (Problem (Tm b) O × Check (Tm b)) PUnit
  | collectAt (b : Obj) : Solver Tm E O Q a (Problem (Tm b) O × Tm b) (Finset O)

abbrev Ops (Tm : Obj → Type) (E : Extensions.{uObj,0,uExt} Hom) (O Q : Type) (a : Obj) :=
  Access.Op (Tm a) O Q (Solver Tm E O Q a)

abbrev Code (Tm : Obj → Type) (E : Extensions.{uObj,0,uExt} Hom) (O Q : Type) (a : Obj) :=
  Adaptive.Program (Ops Tm E O Q a)

variable (X : Frames Tm Hom) [DecidableEq O]

def service (E : Extensions.{uObj,0,uExt} Hom) (a : Obj) : Meaning (Solver Tm E O Q a) := fun op =>
  match op with
  | .openAt e _ => fun p σ => fresh X (E := E) p.1 p.2 ⟨e,σ⟩
  | .take => fun p l => p.1 = l.length ∧ l.Nodup ∧ l.toFinset ⊆ p.2
  | .read => fun p l => p.1 = l.length ∧ l.toFinset ⊆ p.2.1 ∧ Disjoint p.2.2.toFinset l.toFinset
  | .create => fun p l => p.1 = l.length ∧ l.Nodup ∧ Disjoint l.toFinset p.2
  | .checkAt _ => fun p _ => guard X p.1 p.2
  | .collectAt _ => fun p => collects X p.1 p.2

abbrev interp (E : Extensions.{uObj,0,uExt} Hom) (a : Obj) (read : Access.Readout (Tm a) O Q) :
    Meaning (Ops Tm E O Q a) := Access.meaning (service X E a) read

def locations (r : Rule Tm) (live : Finset O) : Code Tm E O Q a (Selection O) :=
  ask (.call .take) (r.body.take.length,live) fun taken =>
  ask (.call .read) (r.body.read.length,live,taken) fun read =>
  ask (.call .create) (r.body.produce.length,live) fun made =>
  done ⟨taken,read,made⟩

theorem locations_iff (read : Access.Readout (Tm a) O Q) (r : Rule Tm) (live : Finset O)
    (sel : Selection O) :
    Returns (interp X E a read) (locations r live) sel ↔
      (sel.taken.Nodup ∧ sel.made.Nodup ∧
        r.body.take.length = sel.taken.length ∧ r.body.read.length = sel.read.length ∧
        r.body.produce.length = sel.made.length) ∧
      Enabled (fun _ : O => ()) live (sel.commit (T := Unit)) := by
  simp only [locations,returns_ask,returns_done,interp,Access.meaning,service]
  constructor
  · rintro ⟨l,⟨tl,nl,pl⟩,v,⟨tv,pv,sep⟩,w,⟨tw,nw,free⟩,rfl⟩
    exact ⟨⟨nl,nw,tl,tv,tw⟩,pl,pv,sep,free,fun _ h => nomatch h⟩
  · rintro ⟨⟨nl,nw,tl,tv,tw⟩,e⟩
    exact ⟨_,⟨tl,nl,e.taken_subset⟩,_,⟨tv,e.kept_subset,e.apart⟩,_,⟨tw,nw,e.fresh⟩,rfl⟩

def checkAll (p : Problem (Tm b) O) : List (Check (Tm b)) → Code Tm E O Q a PUnit.{1}
  | [] => done PUnit.unit
  | c :: cs => ask (.call (.checkAt b)) (p,c) fun _ => checkAll p cs

theorem checkAll_iff (read : Access.Readout (Tm a) O Q) (p : Problem (Tm b) O)
    (cs : List (Check (Tm b))) :
    Returns (interp X E a read) (checkAll p cs) PUnit.unit ↔
      ∀ c ∈ cs, guard X p c := by
  induction cs with
  | nil => simp [checkAll]
  | cons c cs ih =>
    rw [checkAll,returns_ask]
    change (∃ _ : PUnit, guard X p c ∧
      Returns (interp X E a read) (checkAll p cs) PUnit.unit) ↔ _
    simp [ih]

def gatherAll (p : Problem (Tm b) O) : List (Tm b) → Code Tm E O Q a (List (Finset O))
  | [] => done []
  | t :: ts => ask (.call (.collectAt b)) (p,t) fun seen =>
      thenDo (gatherAll p ts) fun tail => done (seen :: tail)

theorem gatherAll_iff (read : Access.Readout (Tm a) O Q) (p : Problem (Tm b) O)
    (ts : List (Tm b)) (xs : List (Finset O)) :
    Returns (interp X E a read) (gatherAll p ts) xs ↔
      ts.length = xs.length ∧ ∀ q ∈ ts.zip xs, collects X p q.1 q.2 := by
  induction ts generalizing xs with
  | nil => cases xs <;> simp [gatherAll]
  | cons t ts ih =>
    rw [gatherAll,returns_ask]
    change (∃ z, collects X p t z ∧ Returns (interp X E a read)
      (thenDo (gatherAll p ts) fun rest => done (z :: rest)) xs) ↔ _
    simp only [returns_then,returns_done,ih]
    cases xs with
    | nil => simp
    | cons x xs =>
      simp only [List.length_cons,Nat.succ.injEq,List.zip_cons_cons,List.forall_mem_cons,
        List.cons.injEq]
      constructor
      · rintro ⟨z,h,ys,⟨len,tail⟩,rfl,rfl⟩
        exact ⟨len,h,tail⟩
      · rintro ⟨len,h,tail⟩
        exact ⟨x,h,xs,⟨len,tail⟩,rfl,rfl⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.OpenRule
