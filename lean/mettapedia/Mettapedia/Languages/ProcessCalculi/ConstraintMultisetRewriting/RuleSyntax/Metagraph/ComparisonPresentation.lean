module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ComparableFiringFrame
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ComparisonHandleShortcuts
public import Mettapedia.Logic.LP.FirstOrderRewriting

/-! # Presentations of one logical variable in a term graph
A retained source spelling or ground name key can distinguish physical
records without distinguishing the variable in the language. Decode only
for this observer; the physical representations remain available. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ComparisonPresentation
open Mettapedia.Logic.LP FirstOrderRewriting PartialTermComparison
variable {σ : LPSignature.{0,0,0,0}} {P K : Type}

def stored (σ : LPSignature.{0,0,0,0}) (P : Type) : LPSignature := {σ with vars := P}

def read (name : P → σ.vars) : Term (stored σ P) → Term σ
  | .var p => .var (name p)
  | .const c => .const c
  | .app f args => .app f (fun i => read name (args i))

/-- The state may retain source spelling. An implementation substitution
commutes with logical readback exactly if all presentations of each variable
are read through the same logical binding. -/
theorem subst_exact (name : P → σ.vars) (raw : Subst (stored σ P)) (θ : Subst σ) :
    (∀ t, read name (raw.applyTerm t) = θ.applyTerm (read name t)) ↔
      ∀ p, read name (raw p) = θ (name p) := by
  constructor
  · intro h p; exact h (.var p)
  · intro atVar t
    induction t with
    | var p => exact atVar p
    | const => rfl
    | app f a ih => exact congrArg (Term.app (σ := σ) f) (funext ih)

def safeOutside (key : σ.constants → Option K) : Context σ → Prop
  | .hole => True
  | .app _ args pos inner => (∀ i, i ≠ pos → Good key (args i)) ∧ safeOutside key inner

private theorem app_iff (key : σ.constants → Option K) {f : σ.functionSymbols}
    (a b : Fin (σ.functionArity f) → Term σ) :
    Rel key (.app f a) (.app f b) ↔ ∀ i, Rel key (a i) (b i) := by
  constructor
  · intro h; cases h with | app children => exact children
  · exact .app

/-- In a context with an incomparable sibling even equal fillings need
not compare equal. With comparable siblings a hole both preserves and
reflects the literal comparison. -/
theorem context_exact (key : σ.constants → Option K) (c : Context σ) (a b : Term σ) :
    Rel key (c.fill a) (c.fill b) ↔ safeOutside key c ∧ Rel key a b := by
  induction c with
  | hole => simp [Context.fill,safeOutside]
  | app f args pos inner ih =>
    rw [Context.fill,Context.fill,app_iff]
    constructor
    · intro h
      have inside := ih.mp (by simpa using h pos)
      exact ⟨⟨fun i ne => (self_iff _).mp (by simpa [Function.update_of_ne ne] using h i),inside.1⟩,inside.2⟩
    · rintro ⟨⟨outside,innerOk⟩,same⟩ i
      by_cases eq : i = pos
      · subst i; simpa using ih.mpr ⟨innerOk,same⟩
      · simpa [Function.update_of_ne eq] using (self_iff _).mpr (outside i eq)

def readContext (name : P → σ.vars) : Context (stored σ P) → Context σ
  | .hole => .hole
  | .app f args pos c => .app f (fun i => read name (args i)) pos (readContext name c)

theorem read_fill (name : P → σ.vars) (c : Context (stored σ P)) (t : Term (stored σ P)) :
    read name (c.fill t) = (readContext name c).fill (read name t) := by
  induction c with
  | hole => rfl
  | app f args pos inner ih =>
    simp only [Context.fill,read,readContext]
    congr 1; funext i
    by_cases h : i = pos
    · subst i
      exact (congrArg (read name) (Function.update_self pos _ _)).trans
        (ih.trans (Function.update_self (β := fun _ : Fin (σ.functionArity f) => Term σ)
          pos ((readContext name inner).fill (read name t)) (fun j => read name (args j))).symm)
    · exact (congrArg (read name) (Function.update_of_ne h ..)).trans
        (Function.update_of_ne (β := fun _ : Fin (σ.functionArity f) => Term σ) h
          ((readContext name inner).fill (read name t)) (fun j => read name (args j))).symm

theorem fill_injective (c : Context σ) : Function.Injective c.fill := by
  induction c with
  | hole => exact fun _ _ h => h
  | app f args pos inner ih =>
    intro a b h
    have same := congrFun (eq_of_heq (Term.app.inj h).2) pos
    apply ih
    simpa using same

/-- An intern table faithful to *physical* trees can therefore have unequal
node IDs for logically equal terms at every safe containing context. -/
theorem distinct_handles_equal_in_context {H : Type} (idOf : Term (stored σ P) → H)
    (faithful : Function.Injective idOf) (name : P → σ.vars) {p q : P}
    (different : p ≠ q) (alias_ : name p = name q) (key : σ.constants → Option K)
    (c : Context (stored σ P)) (outside : safeOutside key (readContext name c)) :
    idOf (c.fill (.var p)) ≠ idOf (c.fill (.var q)) ∧
    Rel key (read name (c.fill (.var p))) (read name (c.fill (.var q))) := by
  constructor
  · exact fun eq => different (Term.var.inj (fill_injective c (faithful eq)))
  · rw [read_fill,read_fill,context_exact]
    exact ⟨outside,by simp only [read,alias_]; exact .var _⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ComparisonPresentation
