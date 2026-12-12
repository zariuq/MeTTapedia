module

public import Mettapedia.Languages.Lean.Spec.Expr

/-!
# Telescopes and application spines over the kernel's expressions

A telescope is a list of binder types, outermost first: its `i`-th type lies in the context of the
`i` binders before it. The operations are lean4lean's (`Lean4Lean.VExpr.forallTel`, …), over
`Spec.Expr`:

* **Binders and spines**: iterated binders (`forallTel`, `lamTel`), the variables bound by a run of
  binders (`bvarsFrom`), lifting and instantiation along a telescope (`liftTel`, `instTel`), a list
  of types read as a telescope (`indepTel`), substitution of arguments for the binders of a
  telescope (`substArgs`, `substTel`), and the occurrence of a constant named in a list
  (`mentions`, names compared by `nameEqB`, so that it computes in the kernel).
* **lean4lean's telescopes inside**: each operation commutes with `ofV` (`ofV_forallTel`, …,
  `mentions_ofV`).
* **Closedness**: a telescope closed over `k` binders (`TelClosed`), and how the operations keep
  closedness.
* **Readers**: the binder types and body of `n` abstractions or products (`peelLam`,
  `peelForall`) and the head and arguments of an application (`unApp`), inverse to `lamTel`,
  `forallTel` and `appN`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

open Lean4Lean

namespace Expr

/-! ## 1. The operations -/

/-- `∀ (x₁ : A₁) … (xₙ : Aₙ), B`. -/
def forallTel : List Expr → Expr → Expr
  | [], B => B
  | A :: Δ, B => .forallE A (forallTel Δ B)

/-- `fun (x₁ : A₁) … (xₙ : Aₙ) => b`. -/
def lamTel : List Expr → Expr → Expr
  | [], b => b
  | A :: Δ, b => .lam A (lamTel Δ b)

/-- The variables bound by the `n` binders just above cutoff `k`, outermost first:
`bvar (k+n-1), …, bvar k`. -/
def bvarsFrom (k : Nat) : Nat → List Expr
  | 0 => []
  | n + 1 => .bvar (k + n) :: bvarsFrom k n

/-- Lift every type of a telescope by `n` at cutoff `k`, the cutoff growing along the telescope. -/
def liftTel (n : Nat) : Nat → List Expr → List Expr
  | _, [] => []
  | k, A :: Δ => A.liftN n k :: liftTel n (k + 1) Δ

/-- Substitute `a` for the variable `k` of every type of a telescope, the cutoff growing along the
telescope. -/
def instTel (a : Expr) : Nat → List Expr → List Expr
  | _, [] => []
  | k, A :: Δ => A.inst a k :: instTel a (k + 1) Δ

/-- Types of one context as a telescope: each is lifted past the binders before it, starting `k`
binders up. -/
def indepTel : Nat → List Expr → List Expr
  | _, [] => []
  | k, M :: Ms => M.liftN k :: indepTel (k + 1) Ms

/-- Substitute arguments for the binders of a telescope in a term under it: the first argument for
the outermost binder. -/
def substArgs (B : Expr) : List Expr → Expr
  | [] => B
  | a :: as => substArgs (B.inst a as.length) as

/-- A telescope with its outer variables replaced by arguments, the first argument for the
outermost variable; the arguments live in the context outside the telescope. -/
def substTel (Δ : List Expr) : List Expr → List Expr
  | [] => Δ
  | a :: as => substTel (instTel a as.length Δ) as

/-- Whether a constant named in `ns` occurs. A projection mentions what its structure argument
mentions, and a literal mentions nothing, as the kernel's occurrence test reads them. -/
def mentions (ns : List Name) : Expr → Bool
  | .const c _ => ns.any (nameEqB · c)
  | .app f a => f.mentions ns || a.mentions ns
  | .lam A b | .forallE A b => A.mentions ns || b.mentions ns
  | .letE A v b => A.mentions ns || v.mentions ns || b.mentions ns
  | .proj _ _ s => s.mentions ns
  | .bvar _ | .sort _ | .lit _ => false

/-! ## 2. Their algebra -/

@[simp] theorem appN_nil (e : Expr) : e.appN [] = e := rfl
@[simp] theorem appN_cons (e a : Expr) (as : List Expr) : e.appN (a :: as) = (e.app a).appN as :=
  rfl

theorem appN_append : ∀ (e : Expr) (as bs : List Expr), e.appN (as ++ bs) = (e.appN as).appN bs
  | _, [], _ => rfl
  | e, a :: as, bs => appN_append (e.app a) as bs

@[simp] theorem forallTel_nil (B : Expr) : forallTel [] B = B := rfl
@[simp] theorem forallTel_cons (A : Expr) (Δ : List Expr) (B : Expr) :
    forallTel (A :: Δ) B = .forallE A (forallTel Δ B) := rfl

theorem forallTel_append : ∀ (Δ₁ Δ₂ : List Expr) (B : Expr),
    forallTel (Δ₁ ++ Δ₂) B = forallTel Δ₁ (forallTel Δ₂ B)
  | [], _, _ => rfl
  | A :: Δ₁, Δ₂, B => by simp [forallTel_append Δ₁ Δ₂ B]

@[simp] theorem lamTel_nil (b : Expr) : lamTel [] b = b := rfl
@[simp] theorem lamTel_cons (A : Expr) (Δ : List Expr) (b : Expr) :
    lamTel (A :: Δ) b = .lam A (lamTel Δ b) := rfl

theorem lamTel_append : ∀ (Δ₁ Δ₂ : List Expr) (b : Expr),
    lamTel (Δ₁ ++ Δ₂) b = lamTel Δ₁ (lamTel Δ₂ b)
  | [], _, _ => rfl
  | A :: Δ₁, Δ₂, b => by simp [lamTel_append Δ₁ Δ₂ b]

@[simp] theorem bvarsFrom_zero (k : Nat) : bvarsFrom k 0 = [] := rfl
@[simp] theorem bvarsFrom_succ (k n : Nat) : bvarsFrom k (n + 1) = .bvar (k + n) :: bvarsFrom k n :=
  rfl

@[simp] theorem length_bvarsFrom (k : Nat) : ∀ n, (bvarsFrom k n).length = n
  | 0 => rfl
  | n + 1 => by simp [length_bvarsFrom k n]

@[simp] theorem liftTel_nil (n k : Nat) : liftTel n k [] = [] := rfl
@[simp] theorem liftTel_cons (n k : Nat) (A : Expr) (Δ : List Expr) :
    liftTel n k (A :: Δ) = A.liftN n k :: liftTel n (k + 1) Δ := rfl

@[simp] theorem length_liftTel (n : Nat) : ∀ (k : Nat) (Δ : List Expr), (liftTel n k Δ).length = Δ.length
  | _, [] => rfl
  | k, _ :: Δ => by simp [length_liftTel n (k + 1) Δ]

@[simp] theorem instTel_nil (a : Expr) (k : Nat) : instTel a k [] = [] := rfl
@[simp] theorem instTel_cons (a : Expr) (k : Nat) (A : Expr) (Δ : List Expr) :
    instTel a k (A :: Δ) = A.inst a k :: instTel a (k + 1) Δ := rfl

@[simp] theorem length_instTel (a : Expr) : ∀ (k : Nat) (Δ : List Expr), (instTel a k Δ).length = Δ.length
  | _, [] => rfl
  | k, _ :: Δ => by simp [length_instTel a (k + 1) Δ]

@[simp] theorem indepTel_nil (k : Nat) : indepTel k [] = [] := rfl
@[simp] theorem indepTel_cons (k : Nat) (M : Expr) (Ms : List Expr) :
    indepTel k (M :: Ms) = M.liftN k :: indepTel (k + 1) Ms := rfl

@[simp] theorem length_indepTel : ∀ (k : Nat) (Ms : List Expr), (indepTel k Ms).length = Ms.length
  | _, [] => rfl
  | k, _ :: Ms => by simp [length_indepTel (k + 1) Ms]

@[simp] theorem substArgs_nil (B : Expr) : substArgs B [] = B := rfl
@[simp] theorem substArgs_cons (B a : Expr) (as : List Expr) :
    substArgs B (a :: as) = substArgs (B.inst a as.length) as := rfl

@[simp] theorem substTel_nil (Δ : List Expr) : substTel Δ [] = Δ := rfl
theorem substTel_cons (Δ : List Expr) (a : Expr) (as : List Expr) :
    substTel Δ (a :: as) = substTel (instTel a as.length Δ) as := rfl

@[simp] theorem length_substTel : ∀ (Δ as : List Expr), (substTel Δ as).length = Δ.length
  | _, [] => rfl
  | Δ, a :: as => by rw [substTel_cons, length_substTel, length_instTel]

theorem instL_forallTel (ls : List VLevel) : ∀ (Δ : List Expr) (B : Expr),
    (forallTel Δ B).instL ls = forallTel (Δ.map (·.instL ls)) (B.instL ls)
  | [], _ => rfl
  | A :: Δ, B => by simp [instL, instL_forallTel ls Δ B]

theorem instL_lamTel (ls : List VLevel) : ∀ (Δ : List Expr) (b : Expr),
    (lamTel Δ b).instL ls = lamTel (Δ.map (·.instL ls)) (b.instL ls)
  | [], _ => rfl
  | A :: Δ, b => by simp [instL, instL_lamTel ls Δ b]

theorem map_instL_bvarsFrom (ls : List VLevel) (k : Nat) :
    ∀ n, (bvarsFrom k n).map (·.instL ls) = bvarsFrom k n
  | 0 => rfl
  | n + 1 => by simp [instL, map_instL_bvarsFrom ls k n]

/-- A name occurs exactly when it is listed. -/
theorem any_nameEqB (ns : List Name) (c : Name) : ns.any (nameEqB · c) = ns.contains c := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.contains_iff_mem]
  simp [nameEqB_iff]

theorem mentions_liftN (ns : List Name) (n : Nat) :
    ∀ (e : Expr) (k : Nat), (e.liftN n k).mentions ns = e.mentions ns
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f a, k => by simp only [liftN, mentions, mentions_liftN ns n f, mentions_liftN ns n a]
  | .lam A b, k => by simp only [liftN, mentions, mentions_liftN ns n A, mentions_liftN ns n b]
  | .forallE A b, k => by
    simp only [liftN, mentions, mentions_liftN ns n A, mentions_liftN ns n b]
  | .letE A v b, k => by
    simp only [liftN, mentions, mentions_liftN ns n A, mentions_liftN ns n v,
      mentions_liftN ns n b]
  | .proj _ _ s, k => by simp only [liftN, mentions, mentions_liftN ns n s]

theorem mentions_instL (ns : List Name) (ls : List VLevel) :
    ∀ e : Expr, (e.instL ls).mentions ns = e.mentions ns
  | .bvar _ | .sort _ | .const _ _ | .lit _ => rfl
  | .app f a => by simp only [instL, mentions, mentions_instL ns ls f, mentions_instL ns ls a]
  | .lam A b => by simp only [instL, mentions, mentions_instL ns ls A, mentions_instL ns ls b]
  | .forallE A b => by simp only [instL, mentions, mentions_instL ns ls A, mentions_instL ns ls b]
  | .letE A v b => by
    simp only [instL, mentions, mentions_instL ns ls A, mentions_instL ns ls v,
      mentions_instL ns ls b]
  | .proj _ _ s => by simp only [instL, mentions, mentions_instL ns ls s]

end Expr

/-! ## 3. lean4lean's telescopes inside -/

open Expr

theorem ofV_forallTel : ∀ (Δ : List VExpr) (B : VExpr),
    ofV (VExpr.forallTel Δ B) = forallTel (Δ.map ofV) (ofV B)
  | [], _ => rfl
  | A :: Δ, B => by simp [VExpr.forallTel, ofV, ofV_forallTel Δ B]

theorem ofV_lamTel : ∀ (Δ : List VExpr) (b : VExpr),
    ofV (VExpr.lamTel Δ b) = lamTel (Δ.map ofV) (ofV b)
  | [], _ => rfl
  | A :: Δ, b => by simp [VExpr.lamTel, ofV, ofV_lamTel Δ b]

theorem map_ofV_bvarsFrom (k : Nat) : ∀ n, (VExpr.bvarsFrom k n).map ofV = bvarsFrom k n
  | 0 => rfl
  | n + 1 => by simp [VExpr.bvarsFrom, ofV, map_ofV_bvarsFrom k n]

theorem map_ofV_liftTel (n : Nat) : ∀ (k : Nat) (Δ : List VExpr),
    (VExpr.liftTel n k Δ).map ofV = liftTel n k (Δ.map ofV)
  | _, [] => rfl
  | k, A :: Δ => by simp [VExpr.liftTel, ofV_liftN, map_ofV_liftTel n (k + 1) Δ]

theorem map_ofV_instTel (a : VExpr) : ∀ (k : Nat) (Δ : List VExpr),
    (VExpr.instTel a k Δ).map ofV = instTel (ofV a) k (Δ.map ofV)
  | _, [] => rfl
  | k, A :: Δ => by simp [VExpr.instTel, ofV_inst, map_ofV_instTel a (k + 1) Δ]

theorem map_ofV_indepTel : ∀ (k : Nat) (Ms : List VExpr),
    (VExpr.indepTel k Ms).map ofV = indepTel k (Ms.map ofV)
  | _, [] => rfl
  | k, M :: Ms => by simp [VExpr.indepTel, ofV_liftN, map_ofV_indepTel (k + 1) Ms]

theorem ofV_substArgs : ∀ (B : VExpr) (as : List VExpr),
    ofV (VExpr.substArgs B as) = substArgs (ofV B) (as.map ofV)
  | _, [] => rfl
  | B, a :: as => by
    simp only [VExpr.substArgs, substArgs, List.map_cons, List.length_map]
    rw [ofV_substArgs, ofV_inst]

theorem map_ofV_substTel : ∀ (Δ as : List VExpr),
    (VExpr.substTel Δ as).map ofV = substTel (Δ.map ofV) (as.map ofV)
  | _, [] => rfl
  | Δ, a :: as => by
    rw [VExpr.substTel_cons, List.map_cons, substTel_cons, map_ofV_substTel, map_ofV_instTel,
      List.length_map]

theorem mentions_ofV (ns : List Name) : ∀ e : VExpr, (ofV e).mentions ns = e.mentions ns
  | .bvar _ | .sort _ => rfl
  | .const c _ => any_nameEqB ns c
  | .app f a => by simp only [ofV, Expr.mentions, VExpr.mentions, mentions_ofV ns f, mentions_ofV ns a]
  | .lam A b => by simp only [ofV, Expr.mentions, VExpr.mentions, mentions_ofV ns A, mentions_ofV ns b]
  | .forallE A b => by
    simp only [ofV, Expr.mentions, VExpr.mentions, mentions_ofV ns A, mentions_ofV ns b]

theorem ofV_sort (u : VLevel) : ofV (.sort u) = .sort u := rfl

theorem ofV_const (c : Name) (ls : List VLevel) : ofV (.const c ls) = .const c ls := rfl

/-- An application that is lean4lean's has lean4lean's head and argument. -/
theorem app_eq_ofV {f a : Expr} {v : VExpr} (h : Expr.app f a = ofV v) :
    (∃ vf, f = ofV vf) ∧ ∃ va, a = ofV va := by
  cases v with
  | app vf va =>
    simp only [ofV, Expr.app.injEq] at h
    exact ⟨⟨vf, h.1⟩, ⟨va, h.2⟩⟩
  | _ => simp [ofV] at h

/-- A spine that is lean4lean's has lean4lean's head and arguments. -/
theorem appN_eq_ofV : ∀ {f : Expr} {as : List Expr} {v : VExpr}, f.appN as = ofV v →
    (∃ vf, f = ofV vf) ∧ ∀ a ∈ as, ∃ va, a = ofV va
  | _, [], _, h => ⟨⟨_, h⟩, fun _ h => nomatch h⟩
  | f, a :: _, _, h => by
    obtain ⟨⟨vfa, hvfa⟩, has⟩ := appN_eq_ofV (f := .app f a) h
    obtain ⟨hf, ha⟩ := app_eq_ofV hvfa
    exact ⟨hf, fun b hb => (List.mem_cons.mp hb).elim (fun e => e ▸ ha) (has b)⟩

/-- The terms of a list are lean4lean's exactly when the list is the image of lean4lean's. -/
theorem forall_eq_ofV_iff {l : List Expr} :
    (∀ e ∈ l, ∃ v, e = ofV v) ↔ ∃ vl : List VExpr, l = vl.map ofV := by
  constructor
  · intro h
    induction l with
    | nil => exact ⟨[], rfl⟩
    | cons e l ih =>
      obtain ⟨v, rfl⟩ := h e List.mem_cons_self
      obtain ⟨vl, rfl⟩ := ih fun e' he' => h e' (List.mem_cons_of_mem _ he')
      exact ⟨v :: vl, rfl⟩
  · rintro ⟨vl, rfl⟩ e he
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp he
    exact ⟨v, rfl⟩

/-! ## 4. Closedness -/

/-- A telescope closed over `k` binders: its `i`-th type is closed over `k + i`. -/
def TelClosed : Nat → List Expr → Prop
  | _, [] => True
  | k, A :: Δ => A.ClosedN k ∧ TelClosed (k + 1) Δ

theorem TelClosed.mono : ∀ {k k' : Nat} {Δ : List Expr}, k ≤ k' → TelClosed k Δ → TelClosed k' Δ
  | _, _, [], _, _ => trivial
  | _, _, _ :: _, hk, ⟨hA, hΔ⟩ => And.intro (hA.mono hk) (TelClosed.mono (by omega) hΔ)

theorem TelClosed.append : ∀ {k : Nat} {Δ₁ Δ₂ : List Expr},
    TelClosed k Δ₁ → TelClosed (k + Δ₁.length) Δ₂ → TelClosed k (Δ₁ ++ Δ₂)
  | _, [], _, _, h₂ => by simpa using h₂
  | k, _ :: Δ₁, _, ⟨hA, h₁⟩, h₂ => And.intro hA (TelClosed.append h₁ (by
      simp only [List.length_cons] at h₂
      rwa [show k + 1 + Δ₁.length = k + (Δ₁.length + 1) by omega]))

theorem TelClosed.of_append : ∀ {k : Nat} {Δ₁ Δ₂ : List Expr},
    TelClosed k (Δ₁ ++ Δ₂) → TelClosed k Δ₁ ∧ TelClosed (k + Δ₁.length) Δ₂
  | _, [], _, h => ⟨trivial, by simpa using h⟩
  | k, _ :: Δ₁, _, ⟨hA, h⟩ => by
    obtain ⟨h₁, h₂⟩ := TelClosed.of_append h
    refine ⟨⟨hA, h₁⟩, ?_⟩
    simp only [List.length_cons]
    rwa [show k + (Δ₁.length + 1) = k + 1 + Δ₁.length by omega]

theorem TelClosed.forallTel : ∀ {k : Nat} {Δ : List Expr} {B : Expr},
    TelClosed k Δ → B.ClosedN (k + Δ.length) → (forallTel Δ B).ClosedN k
  | _, [], _, _, hB => by simpa using hB
  | k, _ :: Δ, _, ⟨hA, hΔ⟩, hB => And.intro hA (TelClosed.forallTel hΔ (by
      simp only [List.length_cons] at hB
      rwa [show k + 1 + Δ.length = k + (Δ.length + 1) by omega]))

theorem TelClosed.lamTel : ∀ {k : Nat} {Δ : List Expr} {b : Expr},
    TelClosed k Δ → b.ClosedN (k + Δ.length) → (lamTel Δ b).ClosedN k
  | _, [], _, _, hb => by simpa using hb
  | k, _ :: Δ, _, ⟨hA, hΔ⟩, hb => And.intro hA (TelClosed.lamTel hΔ (by
      simp only [List.length_cons] at hb
      rwa [show k + 1 + Δ.length = k + (Δ.length + 1) by omega]))

theorem TelClosed.map {f : Expr → Expr} (hf : ∀ {e : Expr} {k : Nat}, e.ClosedN k → (f e).ClosedN k) :
    ∀ {k : Nat} {Δ : List Expr}, TelClosed k Δ → TelClosed k (Δ.map f)
  | _, [], _ => trivial
  | _, _ :: _, ⟨hA, hΔ⟩ => And.intro (hf hA) (TelClosed.map hf hΔ)

theorem TelClosed.liftTel {n : Nat} : ∀ {k j : Nat} {Δ : List Expr},
    TelClosed k Δ → TelClosed (k + n) (liftTel n j Δ)
  | _, _, [], _ => trivial
  | k, j, _ :: Δ, ⟨hA, hΔ⟩ => And.intro (hA.liftN n j) (by
      have := TelClosed.liftTel (n := n) (j := j + 1) hΔ
      rwa [show k + 1 + n = k + n + 1 by omega] at this)

theorem TelClosed.indepTel : ∀ {k j : Nat} {Ms : List Expr},
    (∀ M ∈ Ms, M.ClosedN k) → TelClosed (k + j) (indepTel j Ms)
  | _, _, [], _ => trivial
  | k, j, M :: Ms, h => And.intro ((h M (List.mem_cons_self ..)).liftN j 0) (by
      have := TelClosed.indepTel (j := j + 1) (fun M' hM' => h M' (List.mem_cons_of_mem _ hM'))
      rwa [show k + (j + 1) = k + j + 1 by omega] at this)

theorem TelClosed.instTel {a : Expr} {k : Nat} (ha : a.ClosedN k) : ∀ {j : Nat} {Δ : List Expr},
    TelClosed (k + j + 1) Δ → TelClosed (k + j) (instTel a j Δ)
  | _, [], _ => trivial
  | j, _ :: Δ, ⟨hA, hΔ⟩ => And.intro (hA.inst ha) (by
      have := TelClosed.instTel ha (j := j + 1) (Δ := Δ)
        (by rwa [show k + (j + 1) + 1 = k + j + 1 + 1 by omega])
      rwa [show k + (j + 1) = k + j + 1 by omega] at this)

theorem TelClosed.substTel : ∀ {k : Nat} {Δ as : List Expr},
    TelClosed (k + as.length) Δ → (∀ a ∈ as, a.ClosedN k) → TelClosed k (substTel Δ as)
  | _, _, [], h, _ => by simpa using h
  | k, Δ, a :: as, h, has => by
    rw [substTel_cons]
    refine TelClosed.substTel (TelClosed.instTel (has a (List.mem_cons_self ..)) ?_)
      (fun a' h' => has a' (List.mem_cons_of_mem _ h'))
    simp only [List.length_cons] at h
    rwa [show k + as.length + 1 = k + (as.length + 1) by omega]

theorem closedN_substArgs : ∀ {k : Nat} {B : Expr} {as : List Expr},
    B.ClosedN (k + as.length) → (∀ a ∈ as, a.ClosedN k) → (substArgs B as).ClosedN k
  | _, _, [], h, _ => by simpa using h
  | k, B, a :: as, h, has => by
    rw [substArgs_cons]
    refine closedN_substArgs (ClosedN.inst (k := as.length) ?_ (has a (List.mem_cons_self ..)))
      (fun a' h' => has a' (List.mem_cons_of_mem _ h'))
    simp only [List.length_cons] at h
    rwa [show k + as.length + 1 = k + (as.length + 1) by omega]

theorem closedN_appN {k : Nat} : ∀ {f : Expr} {as : List Expr},
    f.ClosedN k → (∀ a ∈ as, a.ClosedN k) → (f.appN as).ClosedN k
  | _, [], hf, _ => hf
  | f, a :: as, hf, has => closedN_appN (f := Expr.app f a) (as := as)
      (And.intro hf (has a (List.mem_cons_self ..)))
      (fun a' h' => has a' (List.mem_cons_of_mem _ h'))

theorem closedN_appN_inv {k : Nat} : ∀ {f : Expr} {as : List Expr},
    (f.appN as).ClosedN k → f.ClosedN k ∧ ∀ a ∈ as, a.ClosedN k
  | _, [], h => ⟨h, fun _ h => nomatch h⟩
  | f, a :: as, h => by
    obtain ⟨⟨hf, ha⟩, has⟩ := closedN_appN_inv (f := Expr.app f a) (as := as) h
    refine ⟨hf, fun a' h' => ?_⟩
    rcases List.mem_cons.mp h' with rfl | h'
    · exact ha
    · exact has a' h'

theorem closedN_bvarsFrom {j n k : Nat} (h : j + n ≤ k) : ∀ a ∈ bvarsFrom j n, a.ClosedN k := by
  induction n with
  | zero => intro a ha; cases ha
  | succ n ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · show j + n < k; omega
    · exact ih (by omega) a ha

theorem closedN_bvar {i k : Nat} (h : i < k) : (Expr.bvar i).ClosedN k := h

theorem closedN_sort {l : VLevel} {k : Nat} : (Expr.sort l).ClosedN k := trivial

theorem closedN_const {c : Name} {ls : List VLevel} {k : Nat} : (Expr.const c ls).ClosedN k :=
  trivial

/-! ## 5. Readers -/

namespace Expr

/-- The binder types and the body of `n` abstractions. -/
def peelLam : Nat → Expr → Option (List Expr × Expr)
  | 0, e => some ([], e)
  | n + 1, .lam A b => (peelLam n b).map fun p => (A :: p.1, p.2)
  | _ + 1, _ => none

/-- The binder types and the body of `n` products. -/
def peelForall : Nat → Expr → Option (List Expr × Expr)
  | 0, e => some ([], e)
  | n + 1, .forallE A b => (peelForall n b).map fun p => (A :: p.1, p.2)
  | _ + 1, _ => none

/-- The head and the arguments of an application. -/
def unApp : Expr → Expr × List Expr
  | .app f a => ((unApp f).1, (unApp f).2 ++ [a])
  | e => (e, [])

theorem peelLam_lamTel : ∀ (bs : List Expr) (b : Expr), peelLam bs.length (lamTel bs b) = some (bs, b)
  | [], _ => rfl
  | A :: bs, b => by simp [peelLam, peelLam_lamTel bs b]

theorem peelForall_forallTel : ∀ (bs : List Expr) (b : Expr),
    peelForall bs.length (forallTel bs b) = some (bs, b)
  | [], _ => rfl
  | A :: bs, b => by simp [peelForall, peelForall_forallTel bs b]

theorem unApp_appN : ∀ (args : List Expr) (h : Expr),
    unApp (h.appN args) = ((unApp h).1, (unApp h).2 ++ args)
  | [], h => by simp
  | a :: args, h => by
    rw [appN_cons, unApp_appN args (h.app a)]
    simp [unApp]

end Expr

end Mettapedia.Languages.Lean.Spec
