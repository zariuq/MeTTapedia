module

public import Mettapedia.OSLF.Syntax.ScopedPartTransfer
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PartPaths

/-! # Independent addresses in a signature with binding
Read and replace use the existing typed locator. A write rebuilds the
context in the current root; a context retained from an older root need
not have the current siblings. No substitution into live unknowns is
part of either operation. -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedAddress
open Mettapedia.OSLF.Binding
open ScopedEncoding (Scope BindingContext fillContext argumentsAt assembleArguments)
open PartTransfer (atAs? locate frame)
variable {S : Signature} [DecidableEq S.Srt] {Γ : Ctx S} {s : S.Srt}
local instance : Quiver (Scope S) := ScopedEncoding.bindingFrameQuiver S

abbrev At (h : Scope S) := Term S h.1 h.2

def read (t : Term S Γ s) (p : Path) (h : Scope S) := (atAs? t p h).map Prod.snd
def put (t : Term S Γ s) (p : Path) (h : Scope S) (v : At h) :=
  (atAs? t p h).map (fun (ctx,_) => fillContext ctx v)

def setArg {as_ : List (MetaArity S)} (xs : Args S as_ Γ) (i : Fin as_.length)
    (v : Term S ((as_.get i).1 ++ Γ) (as_.get i).2) : Args S as_ Γ :=
  assembleArguments Γ as_ (Function.update (argumentsAt xs) i v)

omit [DecidableEq S.Srt] in
theorem get_set {as_ : List (MetaArity S)} (xs : Args S as_ Γ) (i : Fin as_.length)
    (v : Term S ((as_.get i).1 ++ Γ) (as_.get i).2) :
    argumentsAt (setArg xs i v) = Function.update (argumentsAt xs) i v := by
  exact ScopedEncoding.argumentsAt_assemble ..

omit [DecidableEq S.Srt] in
theorem set_twice {as_ : List (MetaArity S)} (xs : Args S as_ Γ) (i j : Fin as_.length)
    (x : Term S ((as_.get i).1 ++ Γ) (as_.get i).2) (y : Term S ((as_.get j).1 ++ Γ) (as_.get j).2)
    (apart : i ≠ j) : setArg (setArg xs i x) j y = setArg (setArg xs j y) i x := by
  unfold setArg; simp only [show ∀ (k : Fin as_.length) (v : Term S ((as_.get k).1 ++ Γ) (as_.get k).2),
    argumentsAt (assembleArguments Γ as_ (Function.update (argumentsAt xs) k v)) =
      Function.update (argumentsAt xs) k v from get_set xs]
  rw [Function.update_comm apart]

omit [DecidableEq S.Srt] in
theorem set_again {as_ : List (MetaArity S)} (xs : Args S as_ Γ) (i : Fin as_.length)
    (x y : Term S ((as_.get i).1 ++ Γ) (as_.get i).2) : setArg (setArg xs i x) i y = setArg xs i y := by
  change assembleArguments _ _ (Function.update (argumentsAt (setArg xs i x)) i y) = _
  rw [get_set,Function.update_idem]; rfl

theorem at_child (op : S.Op s) (xs : Args S (S.arity op) Γ) (i : Fin (S.arity op).length)
    (p : Path) (h : Scope S) :
    atAs? (.op op xs) (i.val::p) h =
      (atAs? (argumentsAt xs i) p h).map (fun (ctx,v) => (ctx.cons (frame op xs i),v)) := by
  cases a : locate (argumentsAt xs i) p with
  | none => simp [atAs?,locate,i.isLt,a]
  | some l =>
    rcases l with ⟨depth,v,ctx⟩
    by_cases same : depth=h
    · subst h; simp [atAs?,locate,i.isLt,a]
    · simp [atAs?,locate,i.isLt,a,same]

theorem read_child (op : S.Op s) (xs : Args S (S.arity op) Γ) (i : Fin (S.arity op).length)
    (p : Path) (h : Scope S) : read (.op op xs) (i.val::p) h = read (argumentsAt xs i) p h := by
  simp [read,at_child,Option.map_map,Function.comp_def]

theorem put_child (op : S.Op s) (xs : Args S (S.arity op) Γ) (i : Fin (S.arity op).length)
    (p : Path) (h : Scope S) (v : At h) :
    put (.op op xs) (i.val::p) h v =
      (put (argumentsAt xs i) p h v).map (fun z => Term.op op (setArg xs i z)) := by
  unfold put; rw [at_child]; cases a : atAs? (argumentsAt xs i) p h with
  | none => rfl
  | some pair =>
    rcases pair with ⟨ctx,value⟩
    rfl

theorem outside (op : S.Op s) (xs : Args S (S.arity op) Γ) {i : Nat} (p : Path) (h : Scope S)
    (bad : ¬ i < (S.arity op).length) : atAs? (.op op xs) (i::p) h = none := by simp [atAs?,locate,bad]

theorem put_cons_iff (op : S.Op s) (xs : Args S (S.arity op) Γ) (i : Nat) (p : Path) (h : Scope S)
    (v : At h) (out : Term S Γ s) : put (.op op xs) (i::p) h v = some out ↔
      ∃ (inBounds : i < (S.arity op).length) (child : Term S (((S.arity op).get ⟨i,inBounds⟩).1 ++ Γ)
          ((S.arity op).get ⟨i,inBounds⟩).2),
        put (argumentsAt xs ⟨i,inBounds⟩) p h v = some child ∧
        out = .op op (setArg xs ⟨i,inBounds⟩ child) := by
  by_cases hi : i < (S.arity op).length
  · rw [put_child op xs ⟨i,hi⟩]
    constructor
    · intro yes; obtain ⟨y,step,rfl⟩ := Option.map_eq_some_iff.mp yes; exact ⟨hi,y,step,rfl⟩
    · rintro ⟨_,y,step,rfl⟩; rw [step]; rfl
  · simp [put,outside op xs p h hi,hi]

/-- Every checked read, including a missing target or a wrong declared
scope, remains the same after a write on a separate branch of this root. -/
theorem read_away {p q : Path} (apart : Apart p q) {h : Scope S} {v : At h}
    {t out : Term S Γ s} (done_ : put t p h v = some out) (other : Scope S) :
    read out q other = read t q other := by
  induction apart generalizing Γ s with
  | @branch i j p q ne =>
    cases t with
    | var => simp [put,atAs?,locate] at done_
    | op op xs =>
      obtain ⟨hi,y,_,rfl⟩ := (put_cons_iff ..).mp done_
      by_cases hj : j < (S.arity op).length
      · let ii : Fin _ := ⟨i,hi⟩
        let jj : Fin _ := ⟨j,hj⟩
        have different : jj ≠ ii := fun e => ne (congrArg Fin.val e).symm
        rw [read_child op _ jj,read_child op xs jj,get_set,Function.update_of_ne different]
      · simp [read,outside op _ q other hj]
  | @underPart i p q apart ih =>
    cases t with
    | var => simp [put,atAs?,locate] at done_
    | op op xs =>
      obtain ⟨hi,y,step,rfl⟩ := (put_cons_iff ..).mp done_
      let ii : Fin _ := ⟨i,hi⟩
      rw [read_child op _ ii,read_child op xs ii,get_set,Function.update_self]
      exact ih step

/-- Two well-scoped replacements at incomparable paths commute even when
the paths cross a common binder. The new zipper is recovered in each
reached root, not reused from the entry root. -/
theorem diamond {p q : Path} (apart : Apart p q) {h k : Scope S} {v : At h} {w : At k}
    {t a b : Term S Γ s} (first : put t p h v = some a) (second : put t q k w = some b) :
    ∃ out, put a q k w = some out ∧ put b p h v = some out := by
  induction apart generalizing Γ s with
  | @branch i j p q ne =>
    cases t with
    | var => simp [put,atAs?,locate] at first
    | op op xs =>
      obtain ⟨hi,y,stepY,rfl⟩ := (put_cons_iff ..).mp first
      obtain ⟨hj,z,stepZ,rfl⟩ := (put_cons_iff ..).mp second
      let ii : Fin _ := ⟨i,hi⟩
      let jj : Fin _ := ⟨j,hj⟩
      have diff : ii ≠ jj := fun e => ne (congrArg Fin.val e)
      refine ⟨.op op (setArg (setArg xs ii y) jj z),?_,?_⟩
      · rw [put_child op _ jj,get_set,Function.update_of_ne diff.symm,stepZ]; rfl
      · rw [put_child op _ ii,get_set,Function.update_of_ne diff,stepY]
        exact congrArg (fun args => some (Term.op op args)) (set_twice xs jj ii z y diff.symm)
  | @underPart i p q apart ih =>
    cases t with
    | var => simp [put,atAs?,locate] at first
    | op op xs =>
      obtain ⟨hi,y,stepY,rfl⟩ := (put_cons_iff ..).mp first
      obtain ⟨_,z,stepZ,rfl⟩ := (put_cons_iff ..).mp second
      obtain ⟨inner,one,two⟩ := ih stepY stepZ
      let ii : Fin _ := ⟨i,hi⟩
      refine ⟨.op op (setArg xs ii inner),?_,?_⟩
      · rw [put_child op _ ii,get_set,Function.update_self,one]
        exact congrArg (fun args => some (Term.op op args)) (set_again xs ii y inner)
      · rw [put_child op _ ii,get_set,Function.update_self,two]
        exact congrArg (fun args => some (Term.op op args)) (set_again xs ii z inner)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedAddress
