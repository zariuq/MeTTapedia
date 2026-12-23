module

public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.TypedTerms

/-!
# Terms of the page as terms of the kernel

`write` gives the kernel's term for a term of the page, once a term of the kernel is given for each symbol: a symbol is
this term, applied to its arguments, each of them with an abstraction for every variable that the symbol binds in it. So
`exists x, p` at the sort `a` is `ex a (fun x => p)`, when `ex a` is given for the operation.

`Codes m u` says that `u` is the kernel's term for the simply typed term `m`. When the terms that are given for the
symbols are those for their meanings, `write t` is the kernel's term for the simply typed term of `t` (`codes_write`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric (Constructor)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.Languages.Megalodon MathdataKernel
open Mettapedia.Logic.HOL (ClosedTerm weakenCtx rename_weakenCtx)
open Mettapedia.Logic.HOL.BetaEtaConfluence (varIdx)
open HenkinTermInterpretation (native_shift_zero)

variable {ks : List (Parametric.Scheme H Constructor)} {d : Nat} {environment : Environment} {Γ : List (Srt d)}
  {a b s : Srt d} {B : Frame (Constructor.signature (Terms ks) (Params d))}

/-! ## The kernel's term -/

/-- The number of a variable, counted from the innermost one. -/
def index : {Γ : List (Srt d)} → {s : Srt d} → Var Γ s → Nat
  | _, _, .zero => 0
  | _, _, .succ x => index x + 1

/-- A proposition that stands for the operations of the framework. -/
def blank : Tm := .all .prop (.db 0)

/-- A term with an abstraction for each binder above it, the nearest one first. -/
def lambdas : List (Srt d) → Tm → Tm
  | [], t => t
  | b :: bs, t => lambdas bs (.lam (reify (kind b)) t)

/-- A function applied to the arguments of a symbol, each abstracted over the variables that are bound in it. -/
def applications : Tm → List (List (Srt d) × Srt d) → List Tm → Tm
  | f, (bs, _) :: places, x :: xs => applications (.app f (lambdas bs x)) places xs
  | f, _, _ => f

/-- A former of the kernel with one argument. -/
def unary (f : Tm → Tm) : List Tm → Tm
  | [x] => f x
  | _ => blank

/-- A former of the kernel with two arguments. -/
def binary (f : Tm → Tm → Tm) : List Tm → Tm
  | [x, y] => f x y
  | _ => blank

/-- A term of the kernel for each symbol. -/
abbrev Heads (B : Frame (Constructor.signature (Terms ks) (Params d))) := Symbol B → Tm

/-- **The operations in the kernel**: the four of the core, and a given term for each symbol, in front of its
arguments. The operations that belong to the framework, and which no line of the page speaks about, are written as terms
with the right type. -/
def form (heads : Heads B) : {s : Srt d} → (Ops B).Op s → List Tm → Tm
  | _, .inr (.mk n) => applications (heads (.name n)) (Symbol.name n).arguments
  | _, .inl ⟨.declared ⟨.inl ⟨0, _⟩, _⟩, _⟩ => binary .app
  | _, .inl ⟨.declared ⟨.inl ⟨1, _⟩, τ⟩, _⟩ => unary (.lam (reify (kind (τ A₂))))
  | _, .inl ⟨.declared ⟨.inl ⟨2, _⟩, _⟩, _⟩ => binary .imp
  | _, .inl ⟨.declared ⟨.inl ⟨3, _⟩, τ⟩, _⟩ => unary (.all (reify (kind (τ A₁))))
  | _, .inl ⟨.declared ⟨.inl ⟨k + 4, h⟩, τ⟩, _⟩ =>
    let y : Symbol B := .operation ⟨k, lt_of_further h⟩ (kernel! τ)
    applications (heads y) y.arguments
  | _, .inl ⟨.declared ⟨.inr _, _⟩, _⟩ => fun _ => blank
  | _, .inl ⟨.lambda _ _, _⟩ => fun _ => blank
  | _, .inl ⟨.multiLambda _ _ _, _⟩ => fun _ => blank
  | _, .inl ⟨.substitute a _, _⟩ => binary fun t x => .app (.lam (reify (kind a)) t) x
  | _, .inl ⟨.collection _ _ _, _⟩ => fun _ => blank

mutual
/-- **The kernel's term for a term of the page**, with a given term for each symbol. -/
def write (heads : Heads B) : {Γ : List (Srt d)} → {s : Srt d} → T B Γ s → Tm
  | _, _, .var x => .db (index x)
  | _, _, .op o xs => form heads o (writeArgs heads xs)

def writeArgs (heads : Heads B) : {places : List (List (Srt d) × Srt d)} → {Γ : List (Srt d)} →
    Args (Ops B) places Γ → List Tm
  | _, _, .nil => []
  | _, _, .cons x xs => write heads x :: writeArgs heads xs
end

/-! ## The kernel's term is that of the simply typed term -/

/-- `m` is written with the constructors of the page, and `u` is the kernel's term for it. -/
def Codes {Δ : HOL.Ctx (Fin d ⊕ Nat)} {a : Simple d} (m : STerm environment Δ a) (u : Tm) : Prop := Pure m ∧ erase m = u

/-- A closed term is the same term of the kernel in every context. -/
theorem codes_closed {a : Simple d} {s : ClosedTerm (Constant environment) a} {u : Tm} (h : Codes s u)
    (Δ : HOL.Ctx (Fin d ⊕ Nat)) : Codes (weakenCtx Δ s) u := by
  refine ⟨((reads_erase h.1).inContext Δ).pure, Eq.trans ?_ h.2⟩
  rw [← rename_weakenCtx (Γ' := []) (Δ' := Δ) (fun v => nomatch v) s]
  exact (erase_rename (c := 0) (k := 0) s (fun _ v => nomatch v) h.1).trans (native_shift_zero _ _)

/-- The same for the values of the arguments of an operation. -/
inductive CodesArgs : {places : List (List (Srt d) × Srt d)} → Vals B environment places Γ → List Tm → Prop
  | nil : CodesArgs .nil []
  | cons {bs : List (Srt d)} {s : Srt d} {places : List (List (Srt d) × Srt d)} {x : Val environment (bs ++ Γ) s}
      {xs : Vals B environment places Γ} {u : Tm} {us : List Tm} :
      Codes x u → CodesArgs xs us → CodesArgs (.cons x xs) (u :: us)

theorem codes_lamB : ∀ (bs : List (Srt d)) {s : Srt d} {t : Val environment (bs ++ Γ) s} {u : Tm}, Codes t u →
    Codes (lamB bs t) (lambdas bs u)
  | [], _, _, _, h => h
  | b :: bs, s, _, _, h => codes_lamB bs (s := fn b s) ⟨h.1, congrArg (Tm.lam (reify (kind b))) h.2⟩

theorem codes_apps : ∀ {places : List (List (Srt d) × Srt d)} {b : Srt d} {f : Val environment Γ (funs id places b)}
    {xs : Vals B environment places Γ} {v : Tm} {us : List Tm}, Codes f v → CodesArgs xs us →
      Codes (apps f xs) (applications v places us)
  | [], _, _, _, _, _, h, .nil => h
  | (bs, _) :: places, b, _, _, _, _, h, .cons one rest =>
    codes_apps (places := places) (b := b)
      ⟨⟨h.1, (codes_lamB bs one).1⟩, congrArg₂ Tm.app h.2 (codes_lamB bs one).2⟩ rest

namespace CodesArgs
variable {us : List Tm}

theorem ap {xs : Vals B environment [([], fn a b), ([], a)] Γ} (h : CodesArgs xs us) :
    Codes (Vals.ap xs) (binary .app us) := by
  obtain _ | ⟨f, _ | ⟨x, _ | _⟩⟩ := h
  exact ⟨⟨f.1, x.1⟩, congrArg₂ Tm.app f.2 x.2⟩

theorem lam {xs : Vals B environment [([a], b)] Γ} (h : CodesArgs xs us) :
    Codes (Vals.lam xs) (unary (.lam (reify (kind a))) us) := by
  obtain _ | ⟨t, _ | _⟩ := h
  exact ⟨t.1, congrArg (Tm.lam _) t.2⟩

theorem imp {xs : Vals B environment [([], prop), ([], prop)] Γ} (h : CodesArgs xs us) :
    Codes (Vals.imp xs) (binary .imp us) := by
  obtain _ | ⟨p, _ | ⟨q, _ | _⟩⟩ := h
  exact ⟨⟨p.1, q.1⟩, congrArg₂ Tm.imp p.2 q.2⟩

theorem all {xs : Vals B environment [([a], prop)] Γ} (h : CodesArgs xs us) :
    Codes (Vals.all xs) (unary (.all (reify (kind a))) us) := by
  obtain _ | ⟨p, _ | _⟩ := h
  exact ⟨p.1, congrArg (Tm.all _) p.2⟩

theorem substituted {xs : Vals B environment [([a], b), ([], a)] Γ} (h : CodesArgs xs us) :
    Codes (Vals.substituted xs) (binary (fun t x => .app (.lam (reify (kind a)) t) x) us) := by
  obtain _ | ⟨t, _ | ⟨x, _ | _⟩⟩ := h
  exact ⟨⟨t.1, x.1⟩, congrArg₂ Tm.app (congrArg (Tm.lam _) t.2) x.2⟩
end CodesArgs

theorem codes_blank : Codes (blankVal (environment := environment) (Γ := Γ)) blank := ⟨trivial, rfl⟩

theorem varIdx_variable : ∀ {Γ : List (Srt d)} {s : Srt d} (x : Var Γ s), varIdx (variable' x) = index x
  | _, _, .zero => rfl
  | _, _, .succ x => congrArg (· + 1) (varIdx_variable x)

section
variable {g : Meanings B environment} {heads : Heads B}

/-- Every operation of the page is the kernel's former for it, when the terms for the symbols are those for their
meanings. -/
theorem codes_operate (agree : ∀ y, Codes (g y) (heads y)) : {Γ : List (Srt d)} → {s : Srt d} → (o : (Ops B).Op s) →
    {xs : Vals B environment ((Ops B).arity o) Γ} → {us : List Tm} → CodesArgs xs us →
      Codes (operate g o xs) (form heads o us)
  | Γ, _, .inr (.mk n), _, _, h => codes_apps (codes_closed (agree (.name n)) (Γ.map kind)) h
  | _, _, .inl ⟨.declared ⟨.inl ⟨0, _⟩, τ⟩, rfl⟩, xs, us, h =>
    kernel! CodesArgs.ap (a := τ A₂) (b := τ B₂) (xs := xs) (us := us) h
  | _, _, .inl ⟨.declared ⟨.inl ⟨1, _⟩, τ⟩, rfl⟩, xs, us, h =>
    kernel! CodesArgs.lam (a := τ A₂) (b := τ B₂) (xs := xs) (us := us) h
  | _, _, .inl ⟨.declared ⟨.inl ⟨2, _⟩, _⟩, rfl⟩, xs, us, h => kernel! CodesArgs.imp (xs := xs) (us := us) h
  | _, _, .inl ⟨.declared ⟨.inl ⟨3, _⟩, τ⟩, rfl⟩, xs, us, h =>
    kernel! CodesArgs.all (a := τ A₁) (xs := xs) (us := us) h
  | Γ, _, .inl ⟨.declared ⟨.inl ⟨k + 4, less⟩, τ⟩, rfl⟩, xs, us, h => by
    let y : Symbol B := .operation ⟨k, lt_of_further less⟩ (kernel! τ)
    have same : CodesArgs (B := B) (environment := environment) (Γ := Γ) (places := y.arguments) (kernel! xs) us :=
      kernel! h
    exact kernel! codes_apps (codes_closed (agree y) (Γ.map kind)) same
  | Γ, _, .inl ⟨.declared ⟨.inr _, _⟩, rfl⟩, _, _, _ => kernel! codes_blank (environment := environment) (Γ := Γ)
  | Γ, _, .inl ⟨.lambda _ _, rfl⟩, _, _, _ => kernel! codes_blank (environment := environment) (Γ := Γ)
  | Γ, _, .inl ⟨.multiLambda _ _ _, rfl⟩, _, _, _ => kernel! codes_blank (environment := environment) (Γ := Γ)
  | _, _, .inl ⟨.substitute a b, rfl⟩, xs, us, h =>
    kernel! CodesArgs.substituted (a := a) (b := b) (xs := xs) (us := us) h
  | Γ, _, .inl ⟨.collection _ _ _, rfl⟩, _, _, _ => kernel! codes_blank (environment := environment) (Γ := Γ)

mutual
/-- **`write` gives the kernel's term for the simply typed term**, when the terms for the symbols are those for their
meanings. -/
theorem codes_write (agree : ∀ y, Codes (g y) (heads y)) : {Γ : List (Srt d)} → {s : Srt d} → (t : T B Γ s) →
    Codes (mean g t) (write heads t)
  | _, _, .var x => ⟨trivial, congrArg Tm.db (varIdx_variable x)⟩
  | _, _, .op o xs => codes_operate agree o (codes_writeArgs agree xs)

theorem codes_writeArgs (agree : ∀ y, Codes (g y) (heads y)) : {places : List (List (Srt d) × Srt d)} →
    {Γ : List (Srt d)} → (xs : Args (Ops B) places Γ) → CodesArgs (meanArgs g xs) (writeArgs heads xs)
  | _, _, .nil => .nil
  | _, _, .cons x xs => .cons (codes_write agree x) (codes_writeArgs agree xs)
end

/-- The simply typed term of a term of the page is written with the constructors of the page, when the meanings of the
symbols are. -/
theorem pure_mean (pure : ∀ y, Pure (g y)) (t : T B Γ s) : Pure (mean g t) :=
  (codes_write (heads := fun y => erase (g y)) (fun y => ⟨pure y, rfl⟩) t).1
end

end Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
