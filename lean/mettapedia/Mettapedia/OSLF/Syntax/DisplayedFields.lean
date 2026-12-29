module

public import Mettapedia.OSLF.Syntax.FieldInduction
public import Mettapedia.OSLF.Syntax.BindingTypeModel

/-!
# Displayed interpretations for syntax with binders and resets

An operation takes one semantic function per field. Its method has
to lift those functions to evidence, with values and evidence for
every newly bound variable. A field that resets its context cannot
borrow evidence from outside. This construction lies over the
existing type model: forgetting the evidence needs no second evaluator.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.TypeModel.Displayed

open FieldScopes

universe u v
variable {S : Signature} {P : Policy S} {Γ : Ctx S} {s : S.Srt}
  {M : TypeModel.{u} S}

abbrev Motive (M : TypeModel.{u} S) := (s : S.Srt) → M.value s → Sort v

abbrev Evidence (D : Motive M) (ρ : Valuation M.value Γ) :=
  ∀ s (x : Var Γ s), D s (ρ s x)

def ambient (ρ : Valuation M.value Γ) : (reset : Bool) → Valuation M.value (Base Γ reset)
  | false => ρ
  | true => Valuation.nil

variable (D : Motive M)

def restrict {ρ : Valuation M.value Γ} (h : Evidence D ρ) :
    (c : Bool) → Evidence D (ambient ρ c)
  | false => h
  | true => fun _ x => nomatch x

def extend {ρ : Valuation M.value Γ} (h : Evidence D ρ) :
    ∀ {bs : Ctx S} {β : Valuation M.value bs}, Evidence D β → Evidence D (β.append ρ)
  | [], _, _, _, x => h _ x
  | _ :: _, _, e, _, .zero => e _ .zero
  | _ :: bs, β, e, _, .succ i =>
    extend h (bs := bs) (β := fun a v => β a (.succ v)) (fun a v => e a (.succ v)) _ i

/-- Retrieve a semantic function by position, not by sort. -/
def field {value : S.Srt → Type u} : ∀ {as : List (MetaArity S)},
    ArgumentValues value as → ∀ a, Var as a → Valuation value a.1 → value a.2
  | (_, _) :: _, xs, _, .zero => xs.1
  | (_, _) :: _, xs, a, .succ i => field xs.2 a i

theorem field_eval (ρ : Valuation M.value Γ) : ∀ {as : List (MetaArity S)}
    (ts : Args S as Γ) (a : MetaArity S) (i : Var as a) (β : Valuation M.value a.1),
    field (M.evalArgs ts ρ) a i β = M.eval (ArgumentSlots.get ts a i) (β.append ρ)
  | _, .nil, _, i, _ => nomatch i
  | _, .cons _ _, _, .zero, _ => rfl
  | _, .cons _ ts, a, .succ i, β => field_eval ρ ts a i β

/-- Each child is a function of its local inputs. A method can use
its induction hypothesis only after supplying their evidence. -/
abbrev Hypotheses {as : List (MetaArity S)} (args : ArgumentValues M.value as) :=
  ∀ a (i : Var as a) (β : Valuation M.value a.1), Evidence D β → D a.2 (field args a i β)

abbrev Methods :=
  ∀ {s : S.Srt} (op : S.Op s) (args : ArgumentValues M.value (S.arity op)),
    Hypotheses D args → D s (M.operation op args)

theorem cut_append (ρ : Valuation M.value Γ) :
    ∀ {bs : Ctx S} (β : Valuation M.value bs) (s) (x : Var (bs ++ []) s),
      β.append ρ s (liftRen (emptyRen S Γ) bs s x) = β.append Valuation.nil s x
  | [], _, _, x => nomatch x
  | _ :: _, _, _, .zero => rfl
  | _ :: bs, β, _, .succ i =>
    cut_append ρ (bs := bs) (fun a v => β a (.succ v)) _ i

theorem store_eval (ρ : Valuation M.value Γ) {bs : Ctx S} (β : Valuation M.value bs)
    (reset : Bool) (x : Scoped P (bs ++ Base Γ reset) s) :
    M.eval (store (Γ := Γ) reset bs x).val (β.append ρ) =
      M.eval x.val (β.append (ambient ρ reset)) := by
  cases reset with
  | false => rfl
  | true =>
    exact (M.eval_rename _ _ _).trans (congrArg (M.eval x.val)
      (funext fun a => funext (cut_append ρ β a)))

theorem packed_eval (ρ : Valuation M.value Γ) {op : S.Op s} (xs : Fields P Γ op)
    (a : MetaArity S) (i : Var (S.arity op) a) (β : Valuation M.value a.1) :
    field (M.evalArgs (pack xs) ρ) a i β =
      M.eval (xs a i).val (β.append (ambient ρ (P op (ordinal i)))) := by
  rw [field_eval, pack, ArgumentSlots.get_tabulate]
  exact store_eval ρ β _ (xs a i)

abbrev Lifts (t : Scoped P Γ s) :=
  ∀ (ρ : Valuation M.value Γ), Evidence D ρ → D s (M.eval t.val ρ)

variable (methods : Methods D)

/-- The displayed operation at an arbitrary constructor. Each hypothesis
is taken at precisely the base specified by the field policy. -/
def assemble (op : S.Op s) (xs : Fields P Γ op)
    (ih : ∀ a i, Lifts D (xs a i)) : Lifts D (node op xs) :=
  fun ρ env => methods op (M.evalArgs (pack xs) ρ) fun a i β localEvidence =>
    (packed_eval ρ xs a i β).symm ▸
      ih a i _ (extend D (restrict D env (P op (ordinal i))) localEvidence)

def atVariable (x : Var Γ s) : Lifts (P := P) D (Scoped.var x) :=
  fun ρ env => (M.eval_var x ρ).symm ▸ env _ x

/-- A witness over the ordinary evaluation of every admitted open term. -/
def lift (t : Scoped P Γ s) : Lifts D t :=
  eliminate (fun t => Lifts D t) (atVariable D) (assemble D methods) t

theorem lift_node (op : S.Op s) (xs : Fields P Γ op) :
    lift D methods (node op xs) =
      assemble D methods op xs (fun a i => lift D methods (xs a i)) := by
  unfold lift
  rw [eliminate_node]

/-- Uniqueness concerns implementations of the same proof methods,
not arbitrary proofs of the same conclusion. -/
theorem unique_lift
    (other : ∀ {Γ : Ctx S} {s} (t : Scoped P Γ s), Lifts D t)
    (var_eq : ∀ {Γ : Ctx S} {s} (x : Var Γ s),
      other (Scoped.var x) = atVariable D x)
    (node_eq : ∀ {Γ : Ctx S} {s} (op : S.Op s) (xs : Fields P Γ op),
      other (node op xs) = assemble D methods op xs (fun a i => other (xs a i)))
    (t : Scoped P Γ s) : other t = lift D methods t :=
  FieldScopes.unique (fun t => Lifts D t) (atVariable D) (assemble D methods)
    other var_eq node_eq t

/-- Compose two open derivations by feeding the first the interpretations
and witnesses of the substitution terms. No new method is needed. -/
def substitute {Δ : Ctx S} (t : Scoped P Γ s) (h : Lifts D t)
    (σ : ∀ a, Var Γ a → Scoped P Δ a)
    (proofs : ∀ a x, Lifts D (σ a x)) : Lifts D (Scoped.replace σ t) :=
  fun ρ env =>
    (M.eval_bind (fun a x => (σ a x).val) t.val ρ).symm ▸
      h (fun a x => M.eval (σ a x).val ρ) (fun a x => proofs a x ρ env)

/-- No variable-evidence obligation remains at a closed term. -/
def closed (t : Scoped P [] s) : D s (M.eval t.val Valuation.nil) :=
  lift D methods t Valuation.nil (fun _ x => nomatch x)

end Mettapedia.OSLF.Binding.TypeModel.Displayed
