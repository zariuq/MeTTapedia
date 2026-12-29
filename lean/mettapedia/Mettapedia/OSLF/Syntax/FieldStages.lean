module

public import Mettapedia.OSLF.Syntax.FieldInduction
public import Mettapedia.OSLF.Syntax.DisplayedFields

/-!
# Local assumptions at fresh stages

An inference introduces one local assumption per binder. Resetting a field
keeps all the assumptions but changes the stage at which lookup is made.
The proof tree records the actual stages and typed occurrences. Its subject
is reconstructed from the proof; admission is not a premise of any rule.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.FieldScopes.Stages

open ArgumentSlots TypeModel

variable {K : Type} {Δ : List K}

abbrev Locals (Δ : List K) := Valuation (fun _ => Nat) Δ

def constant (Δ : List K) (n : Nat) : Locals Δ := fun _ _ => n

def enter (L : Locals Δ) (n : Nat) (bs : List K) : Locals (bs ++ Δ) :=
  Valuation.append (constant bs n) L

abbrev Rule (K : Type) := {Δ : List K} → Locals Δ → Nat → Nat → Prop

/-- Only the stages still mentioned by local hypotheses matter to lookup. -/
def unused (L : Locals Δ) (n : Nat) : Prop := ∀ s x, L s x ≠ n

def fresh : Rule K := fun L _ n => unused L n

def move (R : Rule K) (L : Locals Δ) (n : Nat) (reset : Bool) (k : Nat) : Prop :=
  if reset then R L n k else k = n

def visible (L : Locals Δ) (n : Nat) : Access Δ := fun s x => decide (L s x = n)

theorem hidden_iff (L : Locals Δ) (k : Nat) :
    visible L k = shut ↔ unused L k := by
  constructor
  · intro h s x e
    have := congrFun (congrFun h s) x
    simp [visible, shut, e] at this
  · intro h
    funext s x
    simp [visible, shut, h s x]

theorem visible_enter (L : Locals Δ) (n : Nat) (bs : List K) :
    visible (enter L n bs) n = under (visible L n) bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    funext s x
    cases x with
    | zero => exact decide_eq_true rfl
    | succ y => exact congrFun (congrFun ih s) y

theorem at_field {L : Locals Δ} {n k : Nat} {c : Bool} (h : move fresh L n c k)
    (bs : List K) :
    visible (enter L k bs) k = under (if c then shut else visible L n) bs := by
  rw [visible_enter]
  cases c with
  | false => change k = n at h; rw [h]; rfl
  | true => rw [(hidden_iff L k).mpr h]; rfl

variable {S : Signature} {P : Policy S} {Γ : Ctx S} {s : S.Srt}
  {R : Rule S.Srt} {L : Locals Γ} {n : Nat}

/-- A read uses a local at this stage. A node selects stages for its
premises, then opens each field under its own block of assumptions. -/
inductive Visit {S : Signature} (P : Policy S) (R : Rule S.Srt) :
    {Γ : Ctx S} → Locals Γ → Nat → S.Srt → Type where
  | read {Γ : Ctx S} {L : Locals Γ} {n s} (x : Var Γ s) (here : L s x = n) :
      Visit (@P) (@R) L n s
  | node {Γ : Ctx S} {L : Locals Γ} {n s} (op : S.Op s)
      (st : Fin (S.arity op).length → Nat)
      (law : ∀ j, move R L n (P op j) (st j))
      (children : ∀ a (i : Var (S.arity op) a),
        Visit (@P) (@R) (enter L (st (ordinal i)) a.1) (st (ordinal i)) a.2) :
      Visit (@P) (@R) L n s

def subject : {Γ : Ctx S} → {L : Locals Γ} → {n : Nat} → {s : S.Srt} →
    Visit P R L n s → Term S Γ s
  | _, _, _, _, .read x _ => .var x
  | _, _, _, _, .node op _ _ ds => .op op (tabulate _ fun a i => subject (ds a i))

theorem no_invention (d : Visit P fresh L n s) :
    check P (visible L n) (subject d) = true := by
  induction d with
  | read x h => simp [subject, check, visible, h]
  | node op st law ds ih =>
    rw [subject, check, check_fields_at]
    intro a i
    rw [get_tabulate, ← at_field (law (ordinal i))]
    exact ih a i

/-- An executable witness. A compiler may instead use a single monotonically
increasing supply for unrelated branches. -/
def above : {Δ : List K} → Locals Δ → Nat
  | [], _ => 0
  | _ :: _, L => max (L _ .zero + 1) (above (fun s x => L s (.succ x)))

theorem below : ∀ {Δ : List K} (L : Locals Δ) s x, L s x < above L
  | _ :: _, _, _, .zero => Nat.le_max_left _ _
  | _ :: _, L, _, .succ x =>
    Nat.lt_of_lt_of_le (below (fun s v => L s (.succ v)) _ x) (Nat.le_max_right _ _)

def select (L : Locals Δ) (n offset : Nat) (c : Bool) : Nat :=
  if c then above L + offset else n

theorem selects (L : Locals Δ) (n offset : Nat) (c : Bool) :
    move fresh L n c (select L n offset c) := by
  cases c with
  | false => rfl
  | true => exact fun s x => (Nat.lt_of_lt_of_le (below L s x) (Nat.le_add_right ..)).ne

/-- Build the proof itself, including all its variable witnesses and
premise positions. No choice of an inhabitant of a guest sort. -/
def realize : {Γ : Ctx S} → (L : Locals Γ) → (n : Nat) → {s : S.Srt} →
    (t : Term S Γ s) → check P (visible L n) t = true →
      {d : Visit P fresh L n s // subject d = t}
  | _, L, n, _, .var x, ok =>
    ⟨.read x (of_decide_eq_true ok), rfl⟩
  | Γ, L, n, _, .op op ts, ok => by
    let st := fun j : Fin (S.arity op).length => select L n j.val (P op j)
    have law : ∀ j, move fresh L n (P op j) (st j) := fun j => selects L n j.val (P op j)
    have access (a : MetaArity S) (i : Var (S.arity op) a) :
        check P (visible (enter L (st (ordinal i)) a.1) (st (ordinal i))) (get ts a i) = true := by
      rw [at_field (law (ordinal i))]
      exact (check_fields_at _ _ _).mp ok a i
    let ds := fun a (i : Var (S.arity op) a) =>
      realize (enter L (st (ordinal i)) a.1) (st (ordinal i)) (get ts a i) (access a i)
    refine ⟨.node op st law (fun a i => (ds a i).val), ?_⟩
    rw [subject]
    apply congrArg (Term.op op)
    apply ArgumentSlots.ext
    intro a i
    rw [get_tabulate]
    exact (ds a i).property
termination_by _ _ _ _ t _ => termSize t
decreasing_by exact Nat.lt_succ_of_le (size_field ts a i)

theorem exact_image (L : Locals Γ) (n : Nat) (t : Term S Γ s) :
    (∃ d : Visit P fresh L n s, subject d = t) ↔ check P (visible L n) t = true := by
  constructor
  · rintro ⟨d, rfl⟩
    exact no_invention d
  · intro ok
    exact ⟨_, (realize L n t ok).property⟩

theorem at_root (n : Nat) (t : Term S Γ s) :
    (∃ d : Visit P fresh (constant Γ n) n s, subject d = t) ↔ check P full t = true := by
  have e : visible (constant Γ n) n = full := by
    funext a x
    exact decide_eq_true rfl
  rw [exact_image, e]

universe u

/-- Only supply a value when the stage of the assumption actually matches. -/
abbrev Inputs (V : K → Type u) (L : Locals Δ) (n : Nat) :=
  ∀ s (x : Var Δ s), L s x = n → V s

variable {V : K → Type u}

def provide (L : Locals Δ) (n : Nat) (ρ : Valuation V Δ) : Inputs V L n :=
  fun s x _ => ρ s x

theorem earlier {A : Locals Δ} {m k : Nat} {c : Bool} (h : move fresh A m c k)
    {s : K} {x : Var Δ s} (e : A s x = k) : A s x = m := by
  cases c with
  | false => exact e.trans h
  | true => exact False.elim (h s x e)

def descend {A : Locals Δ} {m k : Nat} {c : Bool} (h : move fresh A m c k)
    (ρ : Inputs V A m) : Inputs V A k :=
  fun s x e => ρ s x (earlier h e)

def supply {A : Locals Δ} {k : Nat} (ρ : Inputs V A k) :
    {bs : List K} → Valuation V bs → Inputs V (enter A k bs) k
  | [], _, s, x, e => ρ s x e
  | _ :: _, β, _, .zero, _ => β _ .zero
  | _ :: bs, β, s, .succ x, e =>
    supply ρ (bs := bs) (fun a v => β a (.succ v)) s x e

theorem supply_provide (A : Locals Δ) (k : Nat) (ρ : Valuation V Δ) :
    ∀ {bs : List K} (β : Valuation V bs),
      supply (provide A k ρ) β = provide (enter A k bs) k (β.append ρ)
  | [], _ => rfl
  | _ :: bs, β => by
    funext s x e
    cases x with
    | zero => rfl
    | succ y =>
      exact congrFun (congrFun (congrFun
        (supply_provide A k ρ (bs := bs) (fun a v => β a (.succ v))) s) y) e

variable (M : TypeModel.{u} S)

/-- Assemble the model's ordinary argument product in signature order. -/
def gather : (as : List (MetaArity S)) →
    (∀ a, Var as a → Valuation M.value a.1 → M.value a.2) →
    ArgumentValues M.value as
  | [], _ => .unit
  | (_, _) :: rest, f => (f _ .zero, gather rest (fun a i => f a (.succ i)))

theorem gather_eq : ∀ {as : List (MetaArity S)}
    (f : ∀ a, Var as a → Valuation M.value a.1 → M.value a.2)
    (ys : ArgumentValues M.value as),
    (∀ a i β, f a i β = Displayed.field ys a i β) → gather M as f = ys
  | [], _, _, _ => rfl
  | (_, _) :: _, f, ys, h =>
    Prod.ext (funext (h _ .zero)) (gather_eq (fun a i => f a (.succ i)) ys.2
      (fun a i => h a (.succ i)))

/-- Interpret the inference tree directly, without rebuilding a term. -/
def run : {Γ : Ctx S} → {L : Locals Γ} → {n : Nat} → {s : S.Srt} →
    Visit P fresh L n s → Inputs M.value L n → M.value s
  | _, _, _, _, .read x h, ρ => ρ _ x h
  | _, _, _, _, .node op _ law ds, ρ =>
    M.operation op (gather M _ fun a i β =>
      run (ds a i) (supply (descend (law (ordinal i)) ρ) β))

theorem run_eq (d : Visit P fresh L n s) (ρ : Valuation M.value Γ) :
    run M d (provide L n ρ) = M.eval (subject d) ρ := by
  induction d with
  | read => rfl
  | node op st law ds ih =>
    rw [run, subject, M.eval_op]
    apply congrArg (M.operation op)
    apply gather_eq
    intro a i β
    rw [Displayed.field_eval, get_tabulate, ← ih a i, ← supply_provide]
    rfl

/-- Two runs need agree only on inputs they can both read. Unmentioned
sorts need not be inhabited, and the two policies may differ. -/
def Agree {A B : Locals Δ} {m k : Nat} (ρ : Inputs V A m) (σ : Inputs V B k) :=
  ∀ s x h g, ρ s x h = σ s x g

theorem Agree.supply_both {A B : Locals Δ} {m k : Nat}
    {ρ : Inputs V A m} {σ : Inputs V B k} (h : Agree ρ σ) :
    ∀ {bs : List K} (β : Valuation V bs), Agree (supply ρ β) (supply σ β)
  | [], _ => h
  | _ :: bs, β => by
    intro s x a b
    cases x with
    | zero => rfl
    | succ y =>
      exact Agree.supply_both h (bs := bs) (fun u v => β u (.succ v)) s y a b

theorem Agree.descend_both {A B : Locals Δ} {m k i j : Nat} {c d : Bool}
    {ρ : Inputs V A m} {σ : Inputs V B k} (h : Agree ρ σ)
    (l : move fresh A m c i) (r : move fresh B k d j) :
    Agree (descend l ρ) (descend r σ) :=
  fun s x a b => h s x (earlier l a) (earlier r b)

theorem gather_congr {as : List (MetaArity S)}
    {f g : ∀ a, Var as a → Valuation M.value a.1 → M.value a.2}
    (h : ∀ a i β, f a i β = g a i β) : gather M as f = gather M as g :=
  congrArg (gather M as) (funext fun a => funext fun i => funext (h a i))

theorem common_meaning {Q : Policy S} {A : Locals Γ} {k : Nat}
    (d : Visit P fresh L n s) (e : Visit Q fresh A k s)
    (same : subject d = subject e)
    {ρ : Inputs M.value L n} {σ : Inputs M.value A k} (h : Agree ρ σ) :
    run M d ρ = run M e σ := by
  induction d generalizing k with
  | read x here =>
    cases e with
    | read y there =>
      cases Term.var.inj same
      exact h _ x here there
    | node => cases same
  | node op st law ds ih =>
    cases e with
    | read => cases same
    | node other ts legal es =>
      have heads := (Term.op.inj same).1
      subst other
      have args := eq_of_heq (Term.op.inj same).2
      rw [run, run]
      apply congrArg (M.operation op)
      apply gather_congr
      intro a i β
      have bodies := congrArg (fun xs => get xs a i) args
      simp only [get_tabulate] at bodies
      exact ih a i (es a i) bodies
        ((h.descend_both (law (ordinal i)) (legal (ordinal i))).supply_both β)

end Mettapedia.OSLF.Binding.FieldScopes.Stages

