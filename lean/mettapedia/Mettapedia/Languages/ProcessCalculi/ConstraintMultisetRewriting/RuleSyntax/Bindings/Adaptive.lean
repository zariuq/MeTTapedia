module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Nesting
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Interpretation
public import Mettapedia.GSLT.Dynamics.ResumptionDegrees

/-!
# Ordered rules as adaptive request programs

The next request is chosen by the actual response. A request packages
its operation, its input and its response type. An open logical call can
therefore return a scoped substitution and a value together. An operation
with proof data returns that data in the same response.

The general program is the free resumption already used by the language
implementations. The inspectable typed syntax compiles into this program.
Recording a run retains just the requests on the path actually taken.
Branch selection is internal and recoverable from the preceding replies.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Adaptive

open Mettapedia.GSLT.Dynamics.ResumptionAlgebra
open Bindings.Search (Trace Last Valid)

universe uOp uResult

section General

structure Request (Op : Type → Type → Type uOp) where
  {Input : Type}
  {Reply : Type}
  symbol : Op Input Reply
  argument : Input

abbrev Program (Op : Type → Type → Type uOp) (A : Type uResult) :=
  Computation (Request Op) Request.Reply A

abbrev History (Op : Type → Type → Type uOp) :=
  Transcript (Request.Reply (Op := Op))

variable {Op : Type → Type → Type uOp} {A B : Type} {Z : Type uResult} (I : Meaning Op)

def admits (q : Request Op) (b : q.Reply) := I q.symbol q.argument b

def ask (op : Op A B) (a : A) (next : B → Program Op Z) : Program Op Z :=
  perform (Response := Request.Reply (Op := Op)) ⟨op,a⟩ next

def entry (op : Op A B) (a : A) (b : B) : Sigma (Request.Reply (Op := Op)) :=
  ⟨⟨op,a⟩,b⟩

theorem asks (op : Op A B) (a : A) (next : B → Program Op Z) (xs : History Op) (z : Z) :
    Authorized (admits I) (ask op a next) xs z ↔
      ∃ (b : B) (ts : History Op), I op a b ∧ xs = entry op a b :: ts ∧
        Authorized (admits I) (next b) ts z := by
  constructor
  · rintro ⟨run,allowed⟩
    obtain ⟨b,ts,rfl,tail⟩ := (records_perform (R := Request.Reply (Op := Op)) ⟨op,a⟩ next xs z).mp run
    obtain ⟨h,g⟩ := (available_cons ..).mp allowed
    exact ⟨b,ts,h,rfl,tail,g⟩
  · rintro ⟨b,ts,h,rfl,tail,g⟩
    refine ⟨(records_perform (R := Request.Reply (Op := Op)) ⟨op,a⟩ next _ z).mpr
      ⟨b,ts,rfl,tail⟩,?_⟩
    exact (available_cons (admits I) (q := ⟨op,a⟩) b ts).mpr ⟨h,g⟩

end General

variable {Op : Type → Type → Type 1} {G Z : Type} (I : Meaning Op)

def compile : {Γ : Type} → Body Op Γ Z → Γ → Program Op Z
  | _, .ret e, g => Mettapedia.GSLT.Dynamics.ResumptionAlgebra.pure (e.get g)
  | _, .bind op e rest, g => ask op (e.get g) fun b => compile rest (g,b)
  | _, .branch e l r, g =>
    match e.get g with
    | .inl a => compile l (g,a)
    | .inr b => compile r (g,b)

def history : {Γ : Type} → (p : Body Op Γ Z) → Γ → Trace p → History Op
  | _, .ret _, _, _ => []
  | _, .bind op e rest, g, t => entry op (e.get g) t.1 :: history rest (g,t.1) t.2
  | _, .branch _ l r, g, t => Sum.elim
      (fun x => history l (g,x.1) x.2)
      (fun y => history r (g,y.1) y.2) t

theorem emitted (p : Body Op G Z) (g : G) (t : Trace p) (h : Valid I p g t) :
    Authorized (admits I) (compile p g) (history p g t) (Last p t) := by
  induction p with
  | ret e =>
    obtain rfl : e.get g = t := h
    exact ⟨.done _, by simp [Available,history]⟩
  | bind op e rest ih =>
    exact (asks I op (e.get g) (fun b => compile rest (g,b)) _ _).mpr
      ⟨t.1,_,h.1,rfl,ih _ _ h.2⟩
  | branch e l r il ir =>
    rw [compile]
    change (_ × Trace l) ⊕ (_ × Trace r) at t
    rcases t with ⟨a,t⟩ | ⟨b,t⟩
    · change e.get g = .inl a ∧ Valid I l (g,a) t at h
      rw [h.1]
      exact il _ _ h.2
    · change e.get g = .inr b ∧ Valid I r (g,b) t at h
      rw [h.1]
      exact ir _ _ h.2

theorem exact (p : Body Op G Z) (g : G) (xs : History Op) (z : Z) :
    Authorized (admits I) (compile p g) xs z ↔
      ∃ t, Valid I p g t ∧ history p g t = xs ∧ Last p t = z := by
  constructor
  · induction p generalizing xs with
    | ret e =>
      rintro ⟨run,_⟩
      obtain ⟨rfl,rfl⟩ := (records_pure _ _ _).mp run
      exact ⟨_,rfl,rfl,rfl⟩
    | bind op e rest ih =>
      rw [compile,asks]
      rintro ⟨b,ts,h,rfl,tail⟩
      obtain ⟨t,ok,eq,last⟩ := ih _ _ _ tail
      exact ⟨⟨b,t⟩,⟨h,ok⟩,congrArg (List.cons _) eq,last⟩
    | branch e l r il ir =>
      rw [compile]
      cases he : e.get g with
      | inl a =>
        intro run
        obtain ⟨t,ok,eq,last⟩ := il _ _ _ run
        exact ⟨Sum.inl (a,t),⟨he,ok⟩,eq,last⟩
      | inr b =>
        intro run
        obtain ⟨t,ok,eq,last⟩ := ir _ _ _ run
        exact ⟨Sum.inr (b,t),⟨he,ok⟩,eq,last⟩
  · rintro ⟨t,h,rfl,rfl⟩
    exact emitted I p g t h

theorem yields (p : Body Op G Z) (g : G) (z : Z) :
    p.Yields I g z ↔ ∃ xs, Authorized (admits I) (compile p g) xs z := by
  rw [Search.yields_iff]
  constructor
  · rintro ⟨t,h,rfl⟩; exact ⟨_,emitted I p g t h⟩
  · rintro ⟨xs,h⟩
    obtain ⟨t,ok,_,last⟩ := (exact I p g xs z).mp h
    exact ⟨t,ok,last⟩


/-- The selected alternative and bound payload are recoverable from the
earlier responses. The two runs may even be checked in different worlds. -/
theorem faithful (J : Meaning Op) (p : Body Op G Z) (g : G) (x y : Trace p)
    (hx : Valid I p g x) (hy : Valid J p g y) (same : history p g x = history p g y) :
    x = y := by
  induction p with
  | ret e => exact hx.symm.trans hy
  | @bind Γ U W Z op e rest ih =>
    change (Σ _ : W, Trace rest) at x y
    obtain ⟨a,t⟩ := x
    obtain ⟨b,u⟩ := y
    change entry op (e.get g) a :: history rest (g,a) t =
      entry op (e.get g) b :: history rest (g,b) u at same
    obtain ⟨first,tail⟩ := List.cons.inj same
    have eq : a = b := by
      simpa only [entry, Sigma.mk.injEq, heq_eq_eq, true_and] using first
    subst b
    exact congrArg (fun r : Trace rest => (⟨a,r⟩ : Trace (.bind op e rest)))
      (ih _ _ _ hx.2 hy.2 tail)
  | branch e l r il ir =>
    change (_ × Trace l) ⊕ (_ × Trace r) at x y
    rcases x with ⟨a,t⟩ | ⟨b,t⟩ <;> rcases y with ⟨u,v⟩ | ⟨u,v⟩
    · change e.get g = .inl a ∧ Valid I l (g,a) t at hx
      change e.get g = .inl u ∧ Valid J l (g,u) v at hy
      obtain rfl := Sum.inl.inj (hx.1.symm.trans hy.1)
      exact congrArg (fun s : Trace l => (Sum.inl (a,s) : Trace (.branch e l r)))
        (il _ _ _ hx.2 hy.2 same)
    · change e.get g = .inl a ∧ Valid I l (g,a) t at hx
      change e.get g = .inr u ∧ Valid J r (g,u) v at hy
      cases hx.1.symm.trans hy.1
    · change e.get g = .inr b ∧ Valid I r (g,b) t at hx
      change e.get g = .inl u ∧ Valid J l (g,u) v at hy
      cases hx.1.symm.trans hy.1
    · change e.get g = .inr b ∧ Valid I r (g,b) t at hx
      change e.get g = .inr u ∧ Valid J r (g,u) v at hy
      obtain rfl := Sum.inr.inj (hx.1.symm.trans hy.1)
      exact congrArg (fun s : Trace r => (Sum.inr (b,s) : Trace (.branch e l r)))
        (ir _ _ _ hx.2 hy.2 same)

def record {I : Meaning Op} {p : Body Op G Z} {g : G} {z : Z}
    (d : Derivation I p g z) := history p g (Nesting.encode d).val

theorem proof_retained {p : Body Op G Z} {g : G} {z : Z}
    (d e : Derivation I p g z) (same : record d = record e) : d = e := by
  have eq : Nesting.encode d = Nesting.encode e :=
    Subtype.ext (faithful I I p g _ _ (Nesting.encode d).property.1 (Nesting.encode e).property.1 same)
  exact (Nesting.recover d).symm.trans ((congrArg Nesting.unpack eq).trans (Nesting.recover e))

theorem footprint_iff (J : Meaning Op) (p : Body Op G Z) (g : G) (t : Trace p)
    (ok : Valid I p g t) :
    Valid J p g t ↔ Available (admits J) (history p g t) := by
  constructor
  · intro h; exact (emitted J p g t h).2
  · intro h
    obtain ⟨u,live,same,_⟩ := (exact J p g (history p g t) (Last p t)).mp
      ⟨(emitted I p g t ok).1,h⟩
    exact (faithful J I p g u t live ok same) ▸ live

/-- This counts questions. The syntax bound also counts case decisions
and so can be strict even for an execution that returns normally. -/
theorem count (p : Body Op G Z) (g : G) (t : Trace p) :
    (history p g t).length ≤ p.length := by
  induction p with
  | ret e => exact Nat.le_refl _
  | bind op e rest ih =>
    exact Nat.succ_le_succ (ih (g,t.1) t.2)
  | branch e l r il ir =>
    change (_ × Trace l) ⊕ (_ × Trace r) at t
    rcases t with ⟨a,t⟩ | ⟨b,t⟩
    · exact Nat.le_succ_of_le (le_trans (il (g,a) t) (le_max_left _ _))
    · exact Nat.le_succ_of_le (le_trans (ir (g,b) t) (le_max_right _ _))

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Adaptive
