module

public import Mettapedia.OSLF.Syntax.VariableArgumentRecognition
public import Mettapedia.OSLF.Syntax.PartialRenaming
public import Mettapedia.OSLF.Syntax.ScopedBindingFrameCancellation

/-! # Moving an open part between two binding contexts
At the capture site the formal parameters must be distinct variables. At the
use site their actual arguments can be arbitrary well-sorted terms. The
existing strengthening and simultaneous substitution do the work. Neither
heap identity nor the number of enclosing binders specifies this movement. -/

@[expose] public section
namespace Mettapedia.OSLF.Binding.PartTransfer
open ScopedEncoding (Scope BindingContext BindingFrame fillContext argumentsAt assembleArguments)
variable {S : Signature} {Δ Γ Θ : Ctx S} {s : S.Srt}

abbrev Spine (S : Signature) (Δ Γ : Ctx S) := Args S (Δ.map (fun v => ([],v))) Γ

private theorem typed_same : ∀ {Γ : Ctx S} {a b : S.Srt} (x : Var Γ a) (y : Var Γ b),
    sameVar x y = true → ∃ eq : a = b, eq ▸ x = y
  | _,_,_,.zero,.zero,_ => ⟨rfl,rfl⟩
  | _,_,_,.succ x,.succ y,hit => by
      obtain ⟨rfl,rfl⟩ := typed_same x y hit
      exact ⟨rfl,rfl⟩

def Covered {rho : Ren S Δ Γ} (inv : Strengthener rho) (v : Term S Γ s) : Prop :=
  ∀ r (x : Var Γ r), inv.un r x = none → countVar x v = 0

theorem recovers_iff_covered {rho : Ren S Δ Γ} (inv : Strengthener rho) (v : Term S Γ s) :
    (∃ b, strengthenT inv v = some b) ↔ Covered inv v := by
  constructor
  · rintro ⟨body,recovered⟩ r x absent
    have eq := rename_strengthenT inv v body recovered
    rw [← eq]
    apply countVar_rename_of_miss
    intro sort i
    cases hit : sameVar x (rho sort i) with
    | false => rfl
    | true =>
      obtain ⟨rfl,same⟩ := typed_same x (rho sort i) hit
      have eqx : x = rho r i := same
      rw [eqx,inv.un_rho] at absent
      cases absent
  · exact strengthenT_isSome inv v

/-- Only the *capture* spine is restricted. No unification search or
narrowing is performed when recognition or strengthening fails. -/
def move? [DecidableEq S.Srt] (captureArgs : Spine S Δ Γ) (useArgs : Spine S Δ Θ)
    (value : Term S Γ s) : Option (Term S Θ s) :=
  (recognizeVariableArguments captureArgs).bind fun selected =>
    (strengthenT selected.inverse value).map (bind (argsToSub useArgs))

theorem move_exact [DecidableEq S.Srt] (captureArgs : Spine S Δ Γ) (useArgs : Spine S Δ Θ)
    (v : Term S Γ s) (out : Term S Θ s) :
    move? captureArgs useArgs v = some out ↔
      ∃ (selected : VariableArguments captureArgs) (body : Term S Δ s),
        recognizeVariableArguments captureArgs = some selected ∧
        rename selected.rho body = v ∧ bind (argsToSub useArgs) body = out := by
  unfold move?
  cases h : recognizeVariableArguments captureArgs with
  | none => simp
  | some sel =>
    simp only [Option.bind_some,Option.some.injEq,exists_and_left,exists_eq_left']
    cases test : strengthenT sel.inverse v with
    | none =>
      simp only [Option.map_none,reduceCtorEq]
      have absent := (strengthenT_eq_none_iff sel.inverse v).mp test
      grind
    | some b =>
      have right := (strengthenT_eq_some_iff sel.inverse v b).mp test
      constructor
      · intro hit; exact ⟨b,right,Option.some.inj hit⟩
      · rintro ⟨body,eq,read⟩
        have same := rename_injective sel.inverse (right.trans eq.symm)
        cases same; exact congrArg some read

theorem move_defined [DecidableEq S.Srt] (cs : Spine S Δ Γ) (us : Spine S Δ Θ) (v : Term S Γ s) :
    (move? cs us v).isSome ↔ ∃ sel : VariableArguments cs,
      recognizeVariableArguments cs = some sel ∧ Covered sel.inverse v := by
  cases h : recognizeVariableArguments cs with
  | none => simp [move?,h]
  | some sel =>
    simp only [move?,h,Option.bind_some,Option.some.injEq,exists_eq_left']
    rw [← recovers_iff_covered]
    cases strengthenT sel.inverse v <;> simp

/-- The locator records the actual typed hole and siblings. It does not
introduce a new representation of object-language terms. -/
structure Located (S : Signature) (outer : Scope S) where
  focus : Scope S
  value : Term S focus.1 focus.2
  context : BindingContext S focus outer

def frame (op : S.Op s) (xs : Args S (S.arity op) Γ) (i : Fin (S.arity op).length) :=
  BindingFrame.slot Γ s op i (fun j _ => argumentsAt xs j)

theorem frame_readback (op : S.Op s) (xs : Args S (S.arity op) Γ) (i : Fin (S.arity op).length) :
    (frame op xs i).fill (argumentsAt xs i) = Term.op op xs := by
  unfold frame BindingFrame.fill
  apply congrArg (Term.op op)
  rw [← ScopedEncoding.assemble_argumentsAt xs]
  congr 1
  funext j
  split
  · rename_i same; subst j; simp [ScopedEncoding.argumentsAt_assemble]
  · simp [ScopedEncoding.argumentsAt_assemble]

local instance : Quiver (Scope S) := ScopedEncoding.bindingFrameQuiver S

def locate : {Γ : Ctx S} → {s : S.Srt} → Term S Γ s → List Nat → Option (Located S (Γ,s))
  | Γ,s,t,[] => some ⟨(Γ,s),t,.nil⟩
  | _,_,t,i::ps => match t with
    | .var _ => none
    | .op op xs => if hi : i < (S.arity op).length then do
        let child ← locate (argumentsAt xs ⟨i,hi⟩) ps
        return ⟨child.focus,child.value,child.context.cons (frame op xs ⟨i,hi⟩)⟩
      else none

theorem locate_readback (t : Term S Γ s) (p : List Nat) (at_ : Located S (Γ,s))
    (ok : locate t p = some at_) : fillContext at_.context at_.value = t := by
  induction p generalizing Γ s with
  | nil => cases ok; rfl
  | cons i ps ih =>
    cases t with
    | var => cases ok
    | op op xs =>
      by_cases good : i < (S.arity op).length
      · cases child : locate (argumentsAt xs ⟨i,good⟩) ps with
        | none => simp [locate,good,child] at ok
        | some part =>
          simp [locate,good,child] at ok
          subst at_
          change (frame op xs ⟨i,good⟩).fill (fillContext part.context part.value) = _
          rw [ih _ part child, frame_readback]
      · simp [locate,good] at ok

/-- Rebuild the destination only. A successful answer identifies exactly
which body over the declared formals was used and how it was instantiated. -/
def place? [DecidableEq S.Srt] {z : Scope S} (to_ : BindingContext S (Θ,s) z)
    (cs : Spine S Δ Γ) (us : Spine S Δ Θ) (v : Term S Γ s) : Option (Term S z.1 z.2) :=
  (move? cs us v).map (fillContext to_)

theorem place_exact [DecidableEq S.Srt] {z : Scope S} (to_ : BindingContext S (Θ,s) z)
    (cs : Spine S Δ Γ) (us : Spine S Δ Θ) (v : Term S Γ s) (out : Term S Θ s) :
    place? to_ cs us v = some (fillContext to_ out) ↔ move? cs us v = some out := by
  unfold place?
  cases h : move? cs us v with
  | none => simp
  | some actual => simp [ScopedEncoding.fillContext_injective to_ |>.eq_iff]

/-- Check the discovered scope at an address before applying a rule formal
whose type specifies the hole. Scope tags are derived from the signature. -/
def atAs? [DecidableEq S.Srt] (host : Term S Γ s) (path : List Nat) (hole : Scope S) :
    Option (BindingContext S hole (Γ,s) × Term S hole.1 hole.2) := do
  let l ← locate host path
  if h : l.focus = hole then return (h ▸ l.context,h ▸ l.value) else none

theorem checked_readback [DecidableEq S.Srt] (host : Term S Γ s) (path : List Nat) (hole : Scope S)
    {context : BindingContext S hole (Γ,s)} {v : Term S hole.1 hole.2}
    (h : atAs? host path hole = some (context,v)) : fillContext context v = host := by
  unfold atAs? at h
  cases at_ : locate host path with
  | none => simp [at_] at h
  | some l =>
    have reads := locate_readback host path l at_
    by_cases ok : l.focus = hole
    · subst hole
      simp [at_] at h
      obtain ⟨rfl,rfl⟩ := h; exact reads
    · simp [at_,ok] at h

/-- Snapshot read at one typed address followed by occurrence-local
publication at another. The roots may be the very same value. -/
def editBetween? [DecidableEq S.Srt] {A B : Ctx S} {i j : S.Srt}
    (source : Term S A i) (p : List Nat) (target : Term S B j) (q : List Nat)
    (sort : S.Srt) (cs : Spine S Δ Γ) (us : Spine S Δ Θ) : Option (Term S B j) := do
  let (_,v) ← atAs? source p (Γ,sort)
  let (ctx,_) ← atAs? target q (Θ,sort)
  place? ctx cs us v

theorem edit_exact [DecidableEq S.Srt] {A B : Ctx S} {i j : S.Srt}
    (source : Term S A i) (p : List Nat) (target : Term S B j) (q : List Nat)
    (sort : S.Srt) (cs : Spine S Δ Γ) (us : Spine S Δ Θ) (out : Term S B j) :
    editBetween? source p target q sort cs us = some out ↔
      ∃ (readCtx : BindingContext S (Γ,sort) (A,i)) (v : Term S Γ sort)
        (writeCtx : BindingContext S (Θ,sort) (B,j)) (old : Term S Θ sort)
        (sel : VariableArguments cs) (body : Term S Δ sort),
        atAs? source p (Γ,sort) = some (readCtx,v) ∧ atAs? target q (Θ,sort) = some (writeCtx,old) ∧
        recognizeVariableArguments cs = some sel ∧ rename sel.rho body = v ∧
        fillContext writeCtx (bind (argsToSub us) body) = out := by
  unfold editBetween?
  cases first : atAs? source p (Γ,sort) with
  | none => simp
  | some readPair =>
    rcases readPair with ⟨ctx,v⟩
    cases second : atAs? target q (Θ,sort) with
    | none => simp
    | some writePair =>
      rcases writePair with ⟨dest,old⟩
      simp only [Option.bind_eq_bind,Option.bind_some,Option.some.injEq,Prod.mk.injEq,place?,Option.map_eq_some_iff]
      constructor
      · rintro ⟨result,move,rfl⟩
        obtain ⟨sel,b,accepted,found,rfl⟩ := (move_exact cs us v result).mp move
        exact ⟨ctx,v,dest,old,sel,b,⟨rfl,rfl⟩,⟨rfl,rfl⟩,accepted,found,rfl⟩
      · rintro ⟨_,_,_,_,sel,b,⟨rfl,rfl⟩,⟨rfl,rfl⟩,accepted,found,rfl⟩
        exact ⟨_,(move_exact ..).mpr ⟨sel,b,accepted,found,rfl⟩,rfl⟩

end Mettapedia.OSLF.Binding.PartTransfer
