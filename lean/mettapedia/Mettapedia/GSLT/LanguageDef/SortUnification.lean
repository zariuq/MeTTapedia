module

public import Mettapedia.GSLT.LanguageDef.ParametricSignature
public import Mettapedia.Logic.LP.TotalUnificationStructural

/-!
# Solving sort constraints for polymorphic occurrences

Declared parameters in the current rule are rigid. Each occurrence of a
constructor or judgment gets its own fresh unknowns. The equations between
sorts live in a free algebra with the declared family arities. Its variables
are precisely those fresh unknowns. The ordinary occurs-checked unifier
therefore suffices, even for operators binding higher-order terms.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Parametric.Unification
open Mettapedia.Logic.LP
open Mettapedia.OSLF.MeTTaIL.Syntax

/-- Only declared applications have a symbol. Arrows, multiple binders and
collections remain different constructors throughout unification. -/
inductive Symbol (H : Sorts) where
  | family (head : String) (arity : Nat) (valid : H head = some arity)
  | arrow
  | multiBinder
  | collection (k : CollType)
  deriving DecidableEq

variable {H : Sorts} {V : Type}

abbrev Symbol.arity : Symbol H → Nat
  | .family _ n _ => n
  | .arrow => 2
  | .multiBinder | .collection _ => 1

abbrev signature (H : Sorts) (V : Type) : LPSignature where
  constants := V
  vars := Nat
  relationSymbols := Empty
  relationArity := Empty.elim
  functionSymbols := Symbol H
  functionArity := Symbol.arity

/-- The left summand contains the formal sort parameters and the right
summand contains unknowns of the inference problem. -/
abbrev Open (H : Sorts) (V : Type) := Ty H (V ⊕ Nat)

abbrev Tree (H : Sorts) (V : Type) := Term (signature H V)

def node {W : Type} : (s : Symbol H) → (Fin s.arity → Ty H W) → Ty H W
  | .family c n ok, ts => Ty.con c (List.ofFn ts) (by rw [List.length_ofFn]; exact ok)
  | .arrow, ts => Ty.arrow (ts 0) (ts 1)
  | .multiBinder, ts => Ty.multiBinder (ts 0)
  | .collection k, ts => Ty.collection k (ts 0)

def decode : Tree H V → Open H V
  | .const x => Ty.param (.inl x)
  | .var n => Ty.param (.inr n)
  | .app c ts => node c (fun i => decode (ts i))

def encodeExpr (H : Sorts) (t : SortExpr (V ⊕ Nat))
    (ok : t.formed H (fun _ => true)) : Tree H V :=
  match t with
  | .param (.inl x) => .const x
  | .param (.inr n) => .var n
  | .con c as =>
    have valid : H c = some as.length ∧ ∀ a ∈ as, a.formed H (fun _ => true) := by
      simpa [SortExpr.formed, List.all_eq_true] using ok
    .app (.family c as.length valid.1)
      (fun i => encodeExpr H (as.get i) (valid.2 _ (List.get_mem as i)))
  | .arrow a b =>
    have valid : a.formed H (fun _ => true) ∧ b.formed H (fun _ => true) := by
      simpa [SortExpr.formed] using ok
    .app .arrow ![encodeExpr H a valid.1, encodeExpr H b valid.2]
  | .multiBinder a => .app .multiBinder (fun _ => encodeExpr H a
      (by simpa only [SortExpr.formed] using ok))
  | .collection k a => .app (.collection k) (fun _ => encodeExpr H a
      (by simpa only [SortExpr.formed] using ok))
termination_by sizeOf t
decreasing_by
  all_goals try decreasing_tactic
  have := List.sizeOf_lt_of_mem (List.get_mem as i)
  simp only [SortExpr.con.sizeOf_spec]
  omega

def encode (t : Open H V) : Tree H V := encodeExpr H t.expr t.valid

theorem decode_encodeExpr (t : SortExpr (V ⊕ Nat)) (ok : t.formed H (fun _ => true)) :
    (decode (encodeExpr H t ok)).expr = t := by
  induction t using SortExpr.structuralCases with
  | variableCase x => cases x <;> rw [encodeExpr] <;> rfl
  | constructorCase c as ih =>
    rw [encodeExpr]
    simp only [decode, node, Ty.con, SortExpr.con.injEq, true_and]
    apply List.ext_getElem
    · simp
    · intro i h j
      simp only [List.getElem_map, List.getElem_ofFn]
      exact ih (as.get ⟨i,j⟩) (List.get_mem as _) _
  | arrowCase a b i j =>
    rw [encodeExpr]; simp [decode, node, Ty.arrow, i, j]
  | binderCase a i =>
    rw [encodeExpr]; simp [decode, node, Ty.multiBinder]
    exact i _
  | collectionCase k a i =>
    rw [encodeExpr]; simp [decode, node, Ty.collection]
    exact i _

@[simp] theorem decode_encode (t : Open H V) : decode (encode t) = t :=
  Ty.ext (decode_encodeExpr _ _)

private theorem family_ext {c : String} {n m : Nat} {hn : H c = some n} {hm : H c = some m}
    (xs : Fin n → Tree H V) (ys : Fin m → Tree H V)
    (eq : ∀ i j, i.val = j.val → xs i = ys j) :
    Term.app (σ := signature H V) (.family c n hn) xs = .app (.family c m hm) ys := by
  have e := Option.some.inj (hn.symm.trans hm)
  subst m
  rw [show xs = ys from funext (fun i => eq i i rfl)]

@[simp] theorem encode_decode (t : Tree H V) : encode (decode t) = t := by
  induction t with
  | var n => simp [decode, encode, Ty.param, encodeExpr]
  | const x => simp [decode, encode, Ty.param, encodeExpr]
  | app f ts ih =>
    cases f with
    | family c n ok =>
      simp only [decode, node, Ty.con, encode, encodeExpr]
      apply family_ext
      intro i j h
      simpa only [List.get_eq_getElem, List.getElem_map, List.getElem_ofFn,
        show (⟨i.val, by omega⟩ : Fin n) = j from Fin.ext h, encode] using ih j
    | arrow =>
      simp only [decode, node, Ty.arrow, encode, encodeExpr]
      congr 1
      funext i
      have : i = 0 ∨ i = 1 := by
        have : i.val = 0 ∨ i.val = 1 := by omega
        exact this.imp (fun h => Fin.ext h) (fun h => Fin.ext h)
      rcases this with rfl | rfl <;> exact ih _
    | multiBinder =>
      simp only [decode, node, Ty.multiBinder, encode, encodeExpr]
      congr 1
      funext i
      have : i = 0 := Subsingleton.elim _ _
      subst i; exact ih _
    | collection k =>
      simp only [decode, node, Ty.collection, encode, encodeExpr]
      congr 1
      funext i
      have : i = 0 := Subsingleton.elim _ _
      subst i; exact ih _

theorem subst_node {A B : Type} (σ : A → Ty H B) (s : Symbol H)
    (ts : Fin s.arity → Ty H A) :
    (node s ts).subst σ = node s (Ty.subst σ ∘ ts) := by
  cases s with
  | family c n ok =>
    apply Ty.ext
    simp [node, Ty.con, Ty.subst, SortExpr.subst, Function.comp_def, List.map_ofFn]
  | _ => simp [node]

/-- A solution may leave unknowns open, but can never specialize a
parameter of the source rule. -/
abbrev Assignment (H : Sorts) (V : Type) := Nat → Open H V
abbrev System (H : Sorts) (V : Type) := List (Open H V × Open H V)

def apply (σ : Assignment H V) (t : Open H V) : Open H V :=
  t.subst (Sum.elim (fun x => .param (.inl x)) σ)

theorem decode_apply (θ : Subst (signature H V)) (t : Tree H V) :
    decode (θ.applyTerm t) = apply (decode ∘ θ) (decode t) := by
  induction t with
  | var n => simp [apply, decode]; rfl
  | const x => simp [apply, decode]
  | app f ts ih =>
    simp [apply, decode, subst_node, ih, Function.comp_def]

def Solves (σ : Assignment H V) (eqs : System H V) : Prop :=
  ∀ p ∈ eqs, apply σ p.1 = apply σ p.2

def equations (eqs : System H V) := eqs.map (Prod.map encode encode)

theorem solvable_iff (θ : Subst (signature H V)) (eqs : System H V) :
    Unifies θ (equations eqs) ↔ Solves (decode ∘ θ) eqs := by
  have inj : Function.Injective (decode (H := H) (V := V)) :=
    Function.LeftInverse.injective encode_decode
  simp only [Unifies, equations, List.forall_mem_map, Solves]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro _
  rw [← inj.eq_iff]
  simp [decode_apply]

/-- The inferred arguments are a most general solution in sort syntax. -/
def solve [DecidableEq V] (eqs : System H V) : Option (Assignment H V) :=
  (unifyTotalStructural (equations eqs)).map (fun θ => decode ∘ θ)

/-- Closed constraints reduce in the kernel. The structurally bounded
implementation returns the same principal solution, including any
unresolved variables, as the total unifier. -/
theorem solve_eq [DecidableEq V] (eqs : System H V) :
    solve eqs = (unifyTotal (equations eqs)).map (fun θ => decode ∘ θ) := by
  rw [solve, unifyTotalStructural_eq_unifyTotal]

theorem solve_most_general [DecidableEq V] {eqs : System H V} {σ : Assignment H V}
    (found : solve eqs = some σ) :
    Solves σ eqs ∧ ∀ τ, Solves τ eqs → ∃ ρ, τ = apply ρ ∘ σ := by
  rw [solve_eq] at found
  obtain ⟨θ,accepted,rfl⟩ := Option.map_eq_some_iff.mp found
  refine ⟨(solvable_iff θ eqs).mp (unifyTotal_sound _ _ accepted), ?_⟩
  intro τ hτ
  let δ : Subst (signature H V) := encode ∘ τ
  have hδ : Unifies δ (equations eqs) := by
    rw [solvable_iff]
    simpa [δ, Function.comp_def] using hτ
  obtain ⟨ρ,more⟩ := unifyTotal_mgu _ _ accepted δ hδ
  refine ⟨decode ∘ ρ, ?_⟩
  funext i
  have h := congrArg decode (more i)
  simpa [δ, Subst.comp, decode_apply, Function.comp_def] using h

/-- Success is equivalent to satisfiability in an extension by free sort
parameters. An unresolved argument is retained as a variable. -/
theorem solve_iff [DecidableEq V] (eqs : System H V) :
    (solve eqs).isSome ↔ ∃ σ, Solves σ eqs := by
  constructor
  · intro h
    obtain ⟨σ,found⟩ := Option.isSome_iff_exists.mp h
    exact ⟨σ, (solve_most_general found).1⟩
  · rintro ⟨σ,valid⟩
    let δ : Subst (signature H V) := encode ∘ σ
    have h : Unifies δ (equations eqs) := by
      rw [solvable_iff]
      simpa [δ, Function.comp_def] using valid
    obtain ⟨θ,found⟩ := unifyTotal_complete ⟨_,h⟩
    rw [solve_eq, found]; rfl

/-- Embed the rigid sorts in a context that also allows unknowns. -/
def rigid (s : Ty H V) : Open H V := s.subst (fun x => .param (.inl x))

@[simp] theorem apply_rigid (σ : Assignment H V) (s : Ty H V) :
    apply σ (rigid s) = rigid s := by
  simp [apply, rigid, Ty.subst_comp]

mutual

def closeExpr : SortExpr (V ⊕ Nat) → Option (SortExpr V)
  | .param (.inl x) => some (.param x)
  | .param (.inr _) => none
  | .con c as => return .con c (← closeArguments as)
  | .arrow a b => return .arrow (← closeExpr a) (← closeExpr b)
  | .multiBinder a => return .multiBinder (← closeExpr a)
  | .collection k a => return .collection k (← closeExpr a)

def closeArguments : List (SortExpr (V ⊕ Nat)) → Option (List (SortExpr V))
  | [] => some []
  | a :: as => return (← closeExpr a) :: (← closeArguments as)

end

theorem closeExpr_iff (s : SortExpr (V ⊕ Nat)) (t : SortExpr V) :
    closeExpr s = some t ↔ s = t.subst fun x => .param (.inl x) := by
  induction s using SortExpr.structuralCases generalizing t with
  | variableCase x => cases x <;> cases t <;> simp [closeExpr, SortExpr.subst]
  | constructorCase c as ih =>
    have hs (bs : List (SortExpr V)) :
        closeArguments as = some bs ↔
          as = bs.map (SortExpr.subst (fun x => .param (.inl x))) := by
      induction as generalizing bs with
      | nil => cases bs <;> simp [closeArguments]
      | cons a as i =>
        have head := ih a (by simp)
        have tail := i (fun x hx => ih x (by simp [hx]))
        cases bs <;> simp [closeArguments, Option.bind_eq_some_iff, head, tail]
    cases t <;> simp [closeExpr, SortExpr.subst, Option.bind_eq_some_iff, hs, and_comm]
  | _ => cases t <;> simp_all [closeExpr, SortExpr.subst, Option.bind_eq_some_iff, and_comm]

/-- A residual unknown is never guessed. -/
def close? (s : Open H V) : Option (Ty H V) :=
  match closeExpr s.expr with
  | none => none
  | some t => if h : t.formed H (fun _ => true) then some ⟨t,h⟩ else none

theorem close?_iff (s : Open H V) (t : Ty H V) :
    close? s = some t ↔ s = rigid t := by
  unfold close?
  constructor
  · intro k
    cases h : closeExpr s.expr with
    | none => simp [h] at k
    | some v =>
      simp only [h] at k
      split at k
      · obtain rfl := Option.some.inj k
        exact Ty.ext ((closeExpr_iff _ _).mp h)
      · contradiction
  · rintro rfl
    have good : closeExpr (rigid t).expr = some t.expr := (closeExpr_iff _ _).mpr rfl
    simp [good, t.valid]

/-- If the principal assignment determines an argument, that argument is
the same in every solution. -/
theorem determined [DecidableEq V] {eqs : System H V} {σ : Assignment H V}
    (found : solve eqs = some σ) {i : Nat} {s : Ty H V} (fixed : close? (σ i) = some s)
    {τ : Assignment H V} (valid : Solves τ eqs) : τ i = rigid s := by
  obtain ⟨ρ,rfl⟩ := (solve_most_general found).2 τ valid
  rw [Function.comp_apply, (close?_iff _ _).mp fixed, apply_rigid]

end Mettapedia.GSLT.LanguageDef.Parametric.Unification
