module

public import Lean4Lean.Theory.VExpr

@[expose] public section

/-!
# Telescopes and application spines

A telescope is a list of binder types, outermost first: its `i`-th type lies in the context of
the `i` binders before it. Contexts (`List VExpr`) list binders innermost first, so a telescope
`Δ` extends a context `Γ` to `Δ.reverse ++ Γ`.
-/

namespace Lean4Lean

deriving instance DecidableEq for VLevel
deriving instance DecidableEq for VExpr

namespace VExpr

/-- Application to a list of arguments, leftmost-first: `e a₁ … aₙ`. -/
def appN (e : VExpr) : List VExpr → VExpr
  | [] => e
  | a :: as => (e.app a).appN as

/-- `∀ (x₁ : A₁) … (xₙ : Aₙ), B`. -/
def forallTel : List VExpr → VExpr → VExpr
  | [], B => B
  | A :: Δ, B => .forallE A (forallTel Δ B)

/-- `fun (x₁ : A₁) … (xₙ : Aₙ) => b`. -/
def lamTel : List VExpr → VExpr → VExpr
  | [], b => b
  | A :: Δ, b => .lam A (lamTel Δ b)

/-- The variables bound by the `n` binders just above cutoff `k`, outermost first:
`bvar (k+n-1), …, bvar k`. -/
def bvarsFrom (k : Nat) : Nat → List VExpr
  | 0 => []
  | n+1 => .bvar (k + n) :: bvarsFrom k n

/-- Lift every type of a telescope by `n` at cutoff `k`; each type lies under the binders
before it, so the cutoff grows along the telescope. -/
def liftTel (n : Nat) : Nat → List VExpr → List VExpr
  | _, [] => []
  | k, A :: Δ => A.liftN n k :: liftTel n (k+1) Δ

/-- Substitute `a` for the variable `k` of every type of a telescope, the cutoff growing along
the telescope. -/
def instTel (a : VExpr) : Nat → List VExpr → List VExpr
  | _, [] => []
  | k, A :: Δ => A.inst a k :: instTel a (k+1) Δ

/-- Types of one context as a telescope: each is lifted past the binders before it, starting
`k` binders up. -/
def indepTel : Nat → List VExpr → List VExpr
  | _, [] => []
  | k, M :: Ms => M.liftN k :: indepTel (k+1) Ms

/-- Substitute arguments for the binders of a telescope in a term under it: the first argument
for the outermost binder. -/
def substArgs (B : VExpr) : List VExpr → VExpr
  | [] => B
  | a :: as => substArgs (B.inst a as.length) as

/-- Whether a constant named in `ns` occurs. -/
def mentions (ns : List Name) : VExpr → Bool
  | .const c _ => ns.contains c
  | .app f a => f.mentions ns || a.mentions ns
  | .lam A b | .forallE A b => A.mentions ns || b.mentions ns
  | .bvar _ | .sort _ => false

@[simp] theorem appN_nil (e : VExpr) : e.appN [] = e := rfl

theorem appN_append : ∀ (e : VExpr) (as bs : List VExpr),
    e.appN (as ++ bs) = (e.appN as).appN bs
  | _, [], _ => rfl
  | e, a :: as, bs => appN_append (e.app a) as bs

@[simp] theorem forallTel_nil (B : VExpr) : forallTel [] B = B := rfl
@[simp] theorem forallTel_cons (A : VExpr) (Δ B) :
    forallTel (A :: Δ) B = .forallE A (forallTel Δ B) := rfl

theorem forallTel_append : ∀ (Δ₁ Δ₂ : List VExpr) (B : VExpr),
    forallTel (Δ₁ ++ Δ₂) B = forallTel Δ₁ (forallTel Δ₂ B)
  | [], _, _ => rfl
  | A :: Δ₁, Δ₂, B => by simp [forallTel_append Δ₁ Δ₂ B]

theorem forallTel_snoc (L : List VExpr) (M C : VExpr) :
    forallTel (L ++ [M]) C = forallTel L (.forallE M C) := by
  rw [forallTel_append]; rfl

@[simp] theorem lamTel_nil (b : VExpr) : lamTel [] b = b := rfl
@[simp] theorem lamTel_cons (A : VExpr) (Δ b) : lamTel (A :: Δ) b = .lam A (lamTel Δ b) := rfl

theorem lamTel_append : ∀ (Δ₁ Δ₂ : List VExpr) (b : VExpr),
    lamTel (Δ₁ ++ Δ₂) b = lamTel Δ₁ (lamTel Δ₂ b)
  | [], _, _ => rfl
  | A :: Δ₁, Δ₂, b => by simp [lamTel_append Δ₁ Δ₂ b]

@[simp] theorem bvarsFrom_zero (k : Nat) : bvarsFrom k 0 = [] := rfl
@[simp] theorem bvarsFrom_succ (k n : Nat) : bvarsFrom k (n+1) = .bvar (k + n) :: bvarsFrom k n := rfl

@[simp] theorem length_bvarsFrom (k : Nat) : ∀ n, (bvarsFrom k n).length = n
  | 0 => rfl
  | n+1 => by simp [length_bvarsFrom k n]

@[simp] theorem liftTel_nil (n k : Nat) : liftTel n k [] = [] := rfl
@[simp] theorem liftTel_cons (n k : Nat) (A Δ) :
    liftTel n k (A :: Δ) = A.liftN n k :: liftTel n (k+1) Δ := rfl

@[simp] theorem length_liftTel (n : Nat) : ∀ k (Δ : List VExpr), (liftTel n k Δ).length = Δ.length
  | _, [] => rfl
  | k, _ :: Δ => by simp [length_liftTel n (k+1) Δ]

@[simp] theorem instTel_nil (a : VExpr) (k : Nat) : instTel a k [] = [] := rfl
@[simp] theorem instTel_cons (a : VExpr) (k : Nat) (A Δ) :
    instTel a k (A :: Δ) = A.inst a k :: instTel a (k+1) Δ := rfl

@[simp] theorem length_instTel (a : VExpr) : ∀ k (Δ : List VExpr), (instTel a k Δ).length = Δ.length
  | _, [] => rfl
  | k, _ :: Δ => by simp [length_instTel a (k+1) Δ]

@[simp] theorem indepTel_nil (k : Nat) : indepTel k [] = [] := rfl
@[simp] theorem indepTel_cons (k : Nat) (M Ms) : indepTel k (M :: Ms) = M.liftN k :: indepTel (k+1) Ms := rfl

@[simp] theorem length_indepTel : ∀ k (Ms : List VExpr), (indepTel k Ms).length = Ms.length
  | _, [] => rfl
  | k, _ :: Ms => by simp [length_indepTel (k+1) Ms]

theorem bvarsFrom_add (k : Nat) : ∀ m n, bvarsFrom k (m + n) = bvarsFrom (k + n) m ++ bvarsFrom k n
  | 0, n => by simp
  | m+1, n => by
    rw [show m + 1 + n = (m + n) + 1 by omega, bvarsFrom_succ, bvarsFrom_add k m n, bvarsFrom_succ]
    simp only [List.cons_append]; congr 2; omega

@[simp] theorem substArgs_nil (B : VExpr) : substArgs B [] = B := rfl
@[simp] theorem substArgs_cons (B a : VExpr) (as) :
    substArgs B (a :: as) = substArgs (B.inst a as.length) as := rfl

/-! ### Lifting, level substitution and substitution through spines and telescopes -/

theorem liftN_appN (n k : Nat) : ∀ (f : VExpr) (as : List VExpr),
    (appN f as).liftN n k = appN (f.liftN n k) (as.map (·.liftN n k))
  | _, [] => rfl
  | f, a :: as => liftN_appN n k (f.app a) as

theorem instL_appN (ls : List VLevel) : ∀ (f : VExpr) (as : List VExpr),
    (appN f as).instL ls = appN (f.instL ls) (as.map (·.instL ls))
  | _, [] => rfl
  | f, a :: as => instL_appN ls (f.app a) as

theorem inst_appN (a : VExpr) (k : Nat) : ∀ (f : VExpr) (as : List VExpr),
    (appN f as).inst a k = appN (f.inst a k) (as.map (·.inst a k))
  | _, [] => rfl
  | f, b :: as => inst_appN a k (f.app b) as

theorem liftN_forallTel (n : Nat) : ∀ (Δ : List VExpr) (B : VExpr) (k : Nat),
    (forallTel Δ B).liftN n k = forallTel (liftTel n k Δ) (B.liftN n (k + Δ.length))
  | [], B, k => rfl
  | A :: Δ, B, k => by
    simp only [forallTel_cons, liftN, liftTel_cons, liftN_forallTel n Δ B (k+1), List.length_cons]
    congr 3; omega

theorem liftN_lamTel (n : Nat) : ∀ (Δ : List VExpr) (b : VExpr) (k : Nat),
    (lamTel Δ b).liftN n k = lamTel (liftTel n k Δ) (b.liftN n (k + Δ.length))
  | [], b, k => rfl
  | A :: Δ, b, k => by
    simp only [lamTel_cons, liftN, liftTel_cons, liftN_lamTel n Δ b (k+1), List.length_cons]
    congr 3; omega

theorem instL_forallTel (ls : List VLevel) : ∀ (Δ : List VExpr) (B : VExpr),
    (forallTel Δ B).instL ls = forallTel (Δ.map (·.instL ls)) (B.instL ls)
  | [], _ => rfl
  | A :: Δ, B => by simp [instL, instL_forallTel ls Δ B]

theorem instL_lamTel (ls : List VLevel) : ∀ (Δ : List VExpr) (b : VExpr),
    (lamTel Δ b).instL ls = lamTel (Δ.map (·.instL ls)) (b.instL ls)
  | [], _ => rfl
  | A :: Δ, b => by simp [instL, instL_lamTel ls Δ b]

theorem inst_forallTel (a : VExpr) : ∀ (Δ : List VExpr) (B : VExpr) (k : Nat),
    (forallTel Δ B).inst a k = forallTel (instTel a k Δ) (B.inst a (k + Δ.length))
  | [], B, k => rfl
  | A :: Δ, B, k => by
    simp only [forallTel_cons, inst, instTel_cons, inst_forallTel a Δ B (k+1), List.length_cons]
    congr 3; omega

theorem inst_lamTel (a : VExpr) : ∀ (Δ : List VExpr) (b : VExpr) (k : Nat),
    (lamTel Δ b).inst a k = lamTel (instTel a k Δ) (b.inst a (k + Δ.length))
  | [], b, k => rfl
  | A :: Δ, b, k => by
    simp only [lamTel_cons, inst, instTel_cons, inst_lamTel a Δ b (k+1), List.length_cons]
    congr 3; omega

theorem instL_liftTel (ls : List VLevel) (n : Nat) : ∀ k (Δ : List VExpr),
    (liftTel n k Δ).map (·.instL ls) = liftTel n k (Δ.map (·.instL ls))
  | _, [] => rfl
  | k, A :: Δ => by simp [instL_liftTel ls n (k+1) Δ]

theorem instL_instTel (ls : List VLevel) (a : VExpr) : ∀ j (Δ : List VExpr),
    (instTel a j Δ).map (·.instL ls) = instTel (a.instL ls) j (Δ.map (·.instL ls))
  | _, [] => rfl
  | j, A :: Δ => by simp [instL_instTel ls a (j+1) Δ]

theorem liftTel_instTel (n k : Nat) (a : VExpr) : ∀ j (Δ : List VExpr),
    liftTel n (k + j) (instTel a j Δ) = instTel (a.liftN n k) j (liftTel n (k + j + 1) Δ)
  | _, [] => rfl
  | j, A :: Δ => by
    simp only [instTel_cons, liftTel_cons, liftN_instN_hi]
    congr 1
    have := liftTel_instTel n k a (j+1) Δ
    rw [show k + (j + 1) = k + j + 1 by omega] at this
    rw [this]

theorem map_instL_bvarsFrom (ls : List VLevel) (k : Nat) : ∀ n,
    (bvarsFrom k n).map (·.instL ls) = bvarsFrom k n
  | 0 => rfl
  | n+1 => by simp [instL, map_instL_bvarsFrom ls k n]

/-- Lifting at a cutoff at or below the variables moves them up. -/
theorem map_liftN_bvarsFrom_le {n k j : Nat} (h : k ≤ j) : ∀ m,
    (bvarsFrom j m).map (·.liftN n k) = bvarsFrom (j + n) m
  | 0 => rfl
  | m+1 => by
    simp only [bvarsFrom_succ, List.map_cons, liftN, map_liftN_bvarsFrom_le h m,
      liftVar_le (show k ≤ j + m by omega)]
    congr 2; omega

/-- Lifting at a cutoff above the variables leaves them. -/
theorem map_liftN_bvarsFrom_ge {n k j : Nat} : ∀ m, j + m ≤ k →
    (bvarsFrom j m).map (·.liftN n k) = bvarsFrom j m
  | 0, _ => rfl
  | m+1, h => by
    have ih := map_liftN_bvarsFrom_ge (n := n) (k := k) (j := j) m (by omega)
    simp only [bvarsFrom_succ, List.map_cons, liftN, ih, liftVar_lt (show j + m < k by omega)]

theorem liftTel_liftTel {n1 n2 : Nat} : ∀ {k1 k2 : Nat} (Δ : List VExpr), k1 ≤ k2 → k2 ≤ n1 + k1 →
    liftTel n2 k2 (liftTel n1 k1 Δ) = liftTel (n1 + n2) k1 Δ
  | _, _, [], _, _ => rfl
  | _, _, A :: Δ, h1, h2 => by
    simp only [liftTel_cons, liftN'_liftN' h1 h2,
      liftTel_liftTel (n1 := n1) (n2 := n2) Δ (Nat.succ_le_succ h1) (by omega)]

@[simp] theorem substArgs_sort (u : VLevel) : ∀ bs, substArgs (.sort u) bs = .sort u
  | [] => rfl
  | _ :: bs => substArgs_sort u bs

@[simp] theorem substArgs_const (c : Name) (us : List VLevel) :
    ∀ bs, substArgs (.const c us) bs = .const c us
  | [] => rfl
  | _ :: bs => substArgs_const c us bs

theorem substArgs_app (f a : VExpr) : ∀ bs, substArgs (.app f a) bs = .app (substArgs f bs) (substArgs a bs)
  | [] => rfl
  | _ :: bs => substArgs_app _ _ bs

theorem substArgs_appN (bs : List VExpr) : ∀ (f : VExpr) (as : List VExpr),
    substArgs (appN f as) bs = appN (substArgs f bs) (as.map (substArgs · bs))
  | _, [] => rfl
  | f, a :: as => by
    show substArgs (appN (f.app a) as) bs = _
    rw [substArgs_appN bs (f.app a) as, substArgs_app]; rfl

/-- Substituting for binders a term was lifted past leaves it unchanged. -/
theorem substArgs_liftN_self (e : VExpr) : ∀ bs : List VExpr, substArgs (e.liftN bs.length) bs = e
  | [] => by simp
  | b :: bs => by
    simp only [substArgs_cons, List.length_cons]
    rw [inst_liftN_lo]; exact substArgs_liftN_self e bs

theorem substArgs_liftN (e : VExpr) (K : Nat) (bs : List VExpr) :
    substArgs (e.liftN (bs.length + K)) bs = e.liftN K := by
  rw [Nat.add_comm, ← liftN_liftN]; exact substArgs_liftN_self _ bs

theorem substArgs_bvar_ge : ∀ (bs : List VExpr) {i : Nat}, bs.length ≤ i →
    substArgs (.bvar i) bs = .bvar (i - bs.length)
  | [], _, _ => rfl
  | b :: bs, i, h => by
    simp only [substArgs_cons, List.length_cons] at *
    simp only [inst, instVar, show ¬ i < bs.length by omega, show i ≠ bs.length by omega, ↓reduceIte]
    rw [substArgs_bvar_ge bs (by omega)]; congr 1; omega

theorem substArgs_bvar_lt : ∀ (bs : List VExpr) {i : Nat} (h : i < bs.length),
    substArgs (.bvar i) bs = bs[bs.length - 1 - i]'(by omega)
  | b :: bs, i, h => by
    simp only [List.length_cons] at h
    simp only [substArgs_cons]
    by_cases hi : i < bs.length
    · simp only [inst, instVar, hi, ↓reduceIte]
      rw [substArgs_bvar_lt bs hi]
      have e : bs.length + 1 - 1 - i = (bs.length - 1 - i) + 1 := by omega
      simp only [List.length_cons, e, List.getElem_cons_succ]
    · have : i = bs.length := by omega
      subst this
      simp only [inst, instVar, Nat.lt_irrefl, ↓reduceIte, substArgs_liftN_self]
      simp

theorem getElem_bvarsFrom (k : Nat) : ∀ n i (h : i < (bvarsFrom k n).length),
    (bvarsFrom k n)[i] = .bvar (k + (n - 1 - i))
  | n+1, 0, _ => by simp
  | n+1, i+1, h => by
    simp only [bvarsFrom_succ, List.getElem_cons_succ]
    rw [getElem_bvarsFrom k n i]; congr 2; omega

theorem map_substArgs_bvarsFrom_self (as : List VExpr) :
    (bvarsFrom 0 as.length).map (substArgs · as) = as := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, getElem_bvarsFrom, Nat.zero_add]
  rw [substArgs_bvar_lt as (by simp at h1; omega)]
  congr 1; simp at h1; omega

theorem map_substArgs_bvarsFrom_ge (as : List VExpr) (K : Nat) : ∀ m,
    (bvarsFrom (as.length + K) m).map (substArgs · as) = bvarsFrom K m
  | 0 => rfl
  | m+1 => by
    simp only [bvarsFrom_succ, List.map_cons]
    rw [substArgs_bvar_ge as (by omega), map_substArgs_bvarsFrom_ge as K m]
    congr 2; omega

theorem getElem_indepTel : ∀ (k : Nat) (Ms : List VExpr) (i : Nat) (h : i < (indepTel k Ms).length),
    (indepTel k Ms)[i] = (Ms[i]'(by simpa using h)).liftN (k + i)
  | k, M :: Ms, 0, _ => by simp
  | k, M :: Ms, i+1, h => by
    simp only [indepTel_cons, List.getElem_cons_succ]
    rw [getElem_indepTel (k+1) Ms i]; congr 1; omega

theorem instL_substArgs (ls : List VLevel) : ∀ (e : VExpr) (as : List VExpr),
    (substArgs e as).instL ls = substArgs (e.instL ls) (as.map (·.instL ls))
  | _, [] => rfl
  | e, a :: as => by
    simp only [substArgs_cons, List.map_cons, List.length_map]
    rw [instL_substArgs ls _ as, instL_instN]

theorem substArgs_forallE_sort (A : VExpr) (u : VLevel) : ∀ bs,
    substArgs (.forallE A (.sort u)) bs = .forallE (substArgs A bs) (.sort u)
  | [] => rfl
  | _ :: bs => by
    simp only [substArgs_cons, inst]
    exact substArgs_forallE_sort _ u bs

theorem liftTel_append (n : Nat) : ∀ (k : Nat) (A B : List VExpr),
    liftTel n k (A ++ B) = liftTel n k A ++ liftTel n (k + A.length) B
  | _, [], _ => by simp
  | k, a :: A, B => by
    simp only [List.cons_append, liftTel_cons, liftTel_append n (k+1) A B, List.length_cons]
    rw [show k + 1 + A.length = k + (A.length + 1) by omega]

theorem getElem_liftTel (n : Nat) : ∀ (k : Nat) (Δ : List VExpr) (i : Nat) (h : i < (liftTel n k Δ).length),
    (liftTel n k Δ)[i] = (Δ[i]'(by simpa using h)).liftN n (k + i)
  | k, A :: Δ, 0, _ => by simp
  | k, A :: Δ, i+1, h => by
    simp only [liftTel_cons, List.getElem_cons_succ]
    rw [getElem_liftTel n (k+1) Δ i]; congr 1; omega

theorem instTel_append (a : VExpr) : ∀ (k : Nat) (A B : List VExpr),
    instTel a k (A ++ B) = instTel a k A ++ instTel a (k + A.length) B
  | _, [], _ => by simp
  | k, x :: A, B => by
    simp only [List.cons_append, instTel_cons, instTel_append a (k+1) A B, List.length_cons]
    rw [show k + 1 + A.length = k + (A.length + 1) by omega]

theorem map_substArgs_bvarsFrom_prefix (as bs : List VExpr) :
    (bvarsFrom bs.length as.length).map (substArgs · (as ++ bs)) = as := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, getElem_bvarsFrom]
  simp only [List.length_map, length_bvarsFrom] at h1
  rw [substArgs_bvar_lt (as ++ bs) (by simp; omega)]
  simp only [List.length_append]
  rw [List.getElem_append_left (by omega)]
  congr 1; omega

/-- Lifts at a cutoff and above the binders of another lift commute with it. -/
theorem liftTel_liftTel_comm (n1 n2 : Nat) : ∀ (k1 k2 : Nat) (Δ : List VExpr), k2 ≤ k1 →
    liftTel n1 (k1 + n2) (liftTel n2 k2 Δ) = liftTel n2 k2 (liftTel n1 k1 Δ)
  | _, _, [], _ => rfl
  | k1, k2, A :: Δ, h => by
    simp only [liftTel_cons]
    rw [liftN'_comm A n1 n2 k1 k2 h,
      show k1 + n2 + 1 = (k1 + 1) + n2 by omega,
      liftTel_liftTel_comm n1 n2 (k1 + 1) (k2 + 1) Δ (by omega), Nat.add_comm n2 k1]

theorem liftTel_indepTel (n c : Nat) : ∀ (k : Nat) (Ms : List VExpr),
    liftTel n (k + c) (indepTel k Ms) = indepTel k (Ms.map (·.liftN n c))
  | _, [] => rfl
  | k, M :: Ms => by
    simp only [indepTel_cons, liftTel_cons, List.map_cons]
    rw [← liftN'_comm M n k c 0 (Nat.zero_le _),
      show k + c + 1 = (k + 1) + c by omega, liftTel_indepTel n c (k+1) Ms]

theorem instTel_indepTel (a : VExpr) : ∀ (k : Nat) (Ms : List VExpr),
    instTel a k (indepTel (k + 1) Ms) = indepTel k Ms
  | _, [] => rfl
  | k, M :: Ms => by
    simp only [indepTel_cons, instTel_cons]
    rw [inst_liftN_lo, instTel_indepTel a (k+1) Ms]

theorem liftN_substArgs (n : Nat) : ∀ (k : Nat) (B : VExpr) (as : List VExpr),
    (substArgs B as).liftN n k = substArgs (B.liftN n (k + as.length)) (as.map (·.liftN n k))
  | _, _, [] => by simp
  | k, B, a :: as => by
    simp only [substArgs_cons, List.map_cons, List.length_cons, List.length_map]
    rw [liftN_substArgs n k _ as, show k + as.length = k + as.length from rfl, liftN_instN_hi,
      show k + as.length + 1 = k + (as.length + 1) by omega]

theorem inst_substArgs (e : VExpr) : ∀ (k : Nat) (B : VExpr) (as : List VExpr),
    (substArgs B as).inst e k = substArgs (B.inst e (k + as.length)) (as.map (·.inst e k))
  | _, _, [] => by simp
  | k, B, a :: as => by
    simp only [substArgs_cons, List.map_cons, List.length_cons, List.length_map]
    rw [inst_substArgs e k _ as, inst_inst_hi, show k + as.length + 1 = k + (as.length + 1) by omega]

theorem instTel_liftTel_succ (a : VExpr) (n : Nat) : ∀ (k : Nat) (Δ : List VExpr),
    instTel a k (liftTel (n+1) k Δ) = liftTel n k Δ
  | _, [] => rfl
  | k, A :: Δ => by simp [inst_liftN', instTel_liftTel_succ a n (k+1) Δ]

/-- Substituting at a cutoff below the variables lowers them. -/
theorem map_inst_bvarsFrom_gt (a : VExpr) {j k : Nat} (h : j < k) : ∀ m,
    (bvarsFrom k m).map (·.inst a j) = bvarsFrom (k - 1) m
  | 0 => rfl
  | m+1 => by
    simp only [bvarsFrom_succ, List.map_cons, inst, instVar, map_inst_bvarsFrom_gt a h m,
      show ¬ k + m < j by omega, show k + m ≠ j by omega, ↓reduceIte]
    congr 2; omega

/-- Substituting at a cutoff above the variables leaves them. -/
theorem map_inst_bvarsFrom_lt (a : VExpr) {j k : Nat} : ∀ m, k + m ≤ j →
    (bvarsFrom k m).map (·.inst a j) = bvarsFrom k m
  | 0, _ => rfl
  | m+1, h => by
    have ih := map_inst_bvarsFrom_lt a (j := j) (k := k) m (by omega)
    simp only [bvarsFrom_succ, List.map_cons, inst, instVar, ih, show k + m < j by omega, ↓reduceIte]

@[simp] theorem liftTel_zero : ∀ (k : Nat) (Δ : List VExpr), liftTel 0 k Δ = Δ
  | _, [] => rfl
  | k, A :: Δ => by simp [liftTel_zero (k+1) Δ]

/-- Substituting a variable that a lift of a telescope introduced, `n` binders past the lift's
cutoff, consumes it. -/
theorem instTel_liftTel_lo (a : VExpr) (n : Nat) : ∀ (k : Nat) (Δ : List VExpr),
    instTel a (n + k) (liftTel (n+1) k Δ) = liftTel n k Δ
  | _, [] => rfl
  | k, A :: Δ => by
    have ih := instTel_liftTel_lo a n (k+1) Δ
    simp only [liftTel_cons, instTel_cons, inst_liftN_lo', show n + k + 1 = n + (k + 1) by omega, ih]

theorem instVar_of_lt {i k : Nat} (h : i < k) (e : VExpr) : instVar i e k = .bvar i := by
  simp [instVar, h]

/-- A telescope with its outer variables replaced by arguments, the first argument for the
outermost variable; the arguments live in the context outside the telescope. -/
def substTel (Δ : List VExpr) : List VExpr → List VExpr
  | [] => Δ
  | a :: as => substTel (instTel a as.length Δ) as

@[simp] theorem substTel_nil (Δ : List VExpr) : substTel Δ [] = Δ := rfl

theorem substTel_cons (Δ : List VExpr) (a : VExpr) (as : List VExpr) :
    substTel Δ (a :: as) = substTel (instTel a as.length Δ) as := rfl

@[simp] theorem length_substTel : ∀ (Δ as : List VExpr), (substTel Δ as).length = Δ.length
  | _, [] => rfl
  | Δ, a :: as => by rw [substTel_cons, length_substTel, length_instTel]

/-- Substituting above a lift of a telescope commutes with the lift. -/
theorem instTel_liftTel_hi (a : VExpr) (k m : Nat) : ∀ (c : Nat) (Δ : List VExpr),
    instTel a (k + m + c) (liftTel k c Δ) = liftTel k c (instTel a (m + c) Δ)
  | _, [] => rfl
  | c, A :: Δ => by
    have ih := instTel_liftTel_hi a k m (c+1) Δ
    simp only [liftTel_cons, instTel_cons, show k + m + c + 1 = k + m + (c + 1) by omega,
      show m + c + 1 = m + (c + 1) by omega, ih]
    congr 1
    rw [liftN_instN_lo k A a (m + c) c (by omega), show k + (m + c) = k + m + c by omega]

/-- Substituting variables that a lift introduced removes the lift. -/
theorem substTel_liftTel_self : ∀ (Δ as : List VExpr), substTel (liftTel as.length 0 Δ) as = Δ
  | Δ, [] => by simp
  | Δ, a :: as => by
    rw [substTel_cons, List.length_cons]
    have := instTel_liftTel_lo a as.length 0 Δ
    rw [Nat.add_zero] at this
    rw [this, substTel_liftTel_self]

/-- Arguments for variables a lift skipped over leave the rest of the substitution. -/
theorem substTel_liftTel_append : ∀ (Δ ps as : List VExpr),
    substTel (liftTel as.length 0 Δ) (ps ++ as) = substTel Δ ps
  | Δ, [], as => by simpa using substTel_liftTel_self Δ as
  | Δ, p :: ps, as => by
    rw [List.cons_append, substTel_cons, List.length_append, substTel_cons]
    have := instTel_liftTel_hi p as.length ps.length 0 Δ
    simp only [Nat.add_zero] at this
    rw [Nat.add_comm ps.length as.length, this, substTel_liftTel_append _ ps as]

/-- Substituting the variable just below a lift of `m+1` by `bvar m` lowers the lift by one. -/
theorem inst_liftN_succ_bvar : ∀ (e : VExpr) (m k : Nat),
    (e.liftN (m+1) (k+1)).inst (.bvar m) k = e.liftN m k
  | .bvar i, m, k => by
    simp only [liftN, inst, instVar, liftVar]
    by_cases h : i < k
    · simp [h, show i < k + 1 by omega]
    · by_cases h' : i = k
      · subst h'; simp [Nat.add_comm]
      · simp [h, show ¬ i < k + 1 by omega, show ¬ m + 1 + i < k by omega,
          show m + 1 + i ≠ k by omega]
  | .sort _, _, _ | .const _ _, _, _ => rfl
  | .app f a, m, k => by simp only [liftN, inst, inst_liftN_succ_bvar f, inst_liftN_succ_bvar a]
  | .lam A b, m, k | .forallE A b, m, k => by
    simp only [liftN, inst, inst_liftN_succ_bvar A m k, inst_liftN_succ_bvar b m (k+1)]

theorem substArgs_liftN_bvarsFrom (B : VExpr) : ∀ n, substArgs (B.liftN n n) (bvarsFrom 0 n) = B
  | 0 => by simp
  | n+1 => by
    simp only [bvarsFrom_succ, substArgs_cons, length_bvarsFrom, Nat.zero_add]
    rw [inst_liftN_succ_bvar]; exact substArgs_liftN_bvarsFrom B n

/-- Substituting, for the `i` innermost binders, the variables `a` binders further up. -/
theorem substArgs_liftN_bvarsFrom_add (C : VExpr) (a i : Nat) :
    substArgs (C.liftN (i + a) i) (bvarsFrom a i) = C.liftN a := by
  have h1 := liftN_substArgs a 0 (C.liftN i i) (bvarsFrom 0 i)
  rw [substArgs_liftN_bvarsFrom, Nat.zero_add, length_bvarsFrom,
    liftN'_liftN' (Nat.le_refl _) (by omega), map_liftN_bvarsFrom_le (Nat.le_refl 0),
    Nat.zero_add] at h1
  exact h1.symm


theorem instTel_liftTel_bvar (m : Nat) : ∀ (Δ : List VExpr) (k : Nat),
    instTel (.bvar m) k (liftTel (m+1) (k+1) Δ) = liftTel m k Δ
  | [], _ => rfl
  | D :: Δ, k => by simp [inst_liftN_succ_bvar, instTel_liftTel_bvar m Δ (k+1)]


/-- Substituting a telescope's own outer variables. -/
theorem substTel_liftTel_bvarsFrom : ∀ (n : Nat) (Δ : List VExpr),
    substTel (liftTel n n Δ) (bvarsFrom 0 n) = Δ
  | 0, Δ => by simp
  | n+1, Δ => by
    rw [bvarsFrom_succ, substTel_cons, length_bvarsFrom, Nat.zero_add]
    rw [instTel_liftTel_bvar, substTel_liftTel_bvarsFrom n Δ]

/-- Arguments substituted for the variables `k`, `k+1`, …, under `k` binders, the first for the
outermost; the arguments live in the context outside those variables. -/
def substArgsAt (k : Nat) (B : VExpr) : List VExpr → VExpr
  | [] => B
  | a :: as => substArgsAt k (B.inst a (k + as.length)) as

@[simp] theorem substArgsAt_nil (k : Nat) (B : VExpr) : substArgsAt k B [] = B := rfl

theorem substArgsAt_zero (B : VExpr) : ∀ as, substArgsAt 0 B as = substArgs B as
  | [] => rfl
  | a :: as => by
    show substArgsAt 0 (B.inst a (0 + as.length)) as = substArgs (B.inst a as.length) as
    rw [Nat.zero_add, substArgsAt_zero]

theorem substArgsAt_app (k : Nat) : ∀ (f a : VExpr) (as : List VExpr),
    substArgsAt k (.app f a) as = .app (substArgsAt k f as) (substArgsAt k a as)
  | _, _, [] => rfl
  | f, a, b :: as => by
    show substArgsAt k (.app (f.inst b (k + as.length)) (a.inst b (k + as.length))) as = _
    rw [substArgsAt_app]; rfl

theorem substArgsAt_forallE (k : Nat) : ∀ (A B : VExpr) (as : List VExpr),
    substArgsAt k (.forallE A B) as = .forallE (substArgsAt k A as) (substArgsAt (k+1) B as)
  | _, _, [] => rfl
  | A, B, b :: as => by
    show substArgsAt k (.forallE (A.inst b (k + as.length)) (B.inst b (k + as.length + 1))) as = _
    rw [substArgsAt_forallE, show k + as.length + 1 = k + 1 + as.length by omega]; rfl

theorem substArgsAt_lam (k : Nat) : ∀ (A B : VExpr) (as : List VExpr),
    substArgsAt k (.lam A B) as = .lam (substArgsAt k A as) (substArgsAt (k+1) B as)
  | _, _, [] => rfl
  | A, B, b :: as => by
    show substArgsAt k (.lam (A.inst b (k + as.length)) (B.inst b (k + as.length + 1))) as = _
    rw [substArgsAt_lam, show k + as.length + 1 = k + 1 + as.length by omega]; rfl

theorem substArgsAt_sort (k : Nat) (l : VLevel) : ∀ as, substArgsAt k (.sort l) as = .sort l
  | [] => rfl
  | _ :: as => substArgsAt_sort k l as

theorem substArgsAt_const (k : Nat) (c : Name) (ls : List VLevel) :
    ∀ as, substArgsAt k (.const c ls) as = .const c ls
  | [] => rfl
  | _ :: as => substArgsAt_const k c ls as

theorem substArgsAt_appN (k : Nat) (f : VExpr) : ∀ (bs as : List VExpr),
    substArgsAt k (appN f bs) as = appN (substArgsAt k f as) (bs.map (substArgsAt k · as))
  | [], _ => rfl
  | b :: bs, as => by
    show substArgsAt k (appN (.app f b) bs) as = _
    rw [substArgsAt_appN k (.app f b) bs as, substArgsAt_app]; rfl

/-- A variable below the substituted ones is unchanged. -/
theorem substArgsAt_bvar_lt {k i : Nat} (h : i < k) : ∀ as, substArgsAt k (.bvar i) as = .bvar i
  | [] => rfl
  | a :: as => by
    show substArgsAt k (instVar i a (k + as.length)) as = _
    rw [instVar_of_lt (by omega), substArgsAt_bvar_lt h as]

/-- A variable above the substituted ones is lowered past them. -/
theorem substArgsAt_bvar_ge {k i : Nat} : ∀ as, k + as.length ≤ i →
    substArgsAt k (.bvar i) as = .bvar (i - as.length)
  | [], _ => rfl
  | a :: as, h => by
    show substArgsAt k (instVar i a (k + as.length)) as = _
    simp only [List.length_cons] at h
    simp only [instVar, show ¬ i < k + as.length by omega, show i ≠ k + as.length by omega,
      ↓reduceIte]
    rw [substArgsAt_bvar_ge as (by omega)]
    congr 1; simp only [List.length_cons]; omega

/-- Substituting variables that a lift introduced removes the lift. -/
theorem substArgsAt_liftN_self (k : Nat) (B : VExpr) :
    ∀ as : List VExpr, substArgsAt k (B.liftN as.length k) as = B
  | [] => by simp
  | a :: as => by
    show substArgsAt k ((B.liftN (as.length + 1) k).inst a (k + as.length)) as = B
    rw [show k + as.length = as.length + k by omega, inst_liftN_lo', substArgsAt_liftN_self k B as]

/-- A substituted variable becomes its argument, lifted over the `k` binders. -/
theorem substArgsAt_bvar_mid {k : Nat} : ∀ (as : List VExpr) (p : Nat) (h : p < as.length),
    substArgsAt k (.bvar (k + p)) as = (as[as.length - 1 - p]'(by omega)).liftN k
  | a :: as, p, h => by
    show substArgsAt k (instVar (k + p) a (k + as.length)) as = _
    simp only [List.length_cons] at h
    by_cases hp : p = as.length
    · subst hp
      simp only [instVar, Nat.lt_irrefl, ↓reduceIte, List.length_cons, Nat.add_sub_cancel,
        Nat.sub_self, List.getElem_cons_zero]
      rw [show (a.liftN (k + as.length) 0) = (a.liftN k 0).liftN as.length k by
        rw [liftN'_liftN' (Nat.zero_le _) (by omega)]]
      exact substArgsAt_liftN_self _ _ _
    · simp only [instVar, show k + p < k + as.length by omega, ↓reduceIte]
      rw [substArgsAt_bvar_mid as p (by omega)]
      congr 1
      simp only [List.length_cons, show as.length + 1 - 1 - p = (as.length - 1 - p) + 1 by omega,
        List.getElem_cons_succ]

theorem substArgs_forallTel : ∀ (Δ : List VExpr) (B : VExpr) (as : List VExpr),
    substArgs (forallTel Δ B) as = forallTel (substTel Δ as) (substArgsAt Δ.length B as)
  | _, _, [] => rfl
  | Δ, B, a :: as => by
    rw [substArgs_cons, inst_forallTel, substArgs_forallTel, substTel_cons, length_instTel]
    show _ = forallTel _ (substArgsAt Δ.length (B.inst a (Δ.length + as.length)) as)
    rw [Nat.add_comm]

theorem substArgs_lamTel : ∀ (Δ : List VExpr) (B : VExpr) (as : List VExpr),
    substArgs (lamTel Δ B) as = lamTel (substTel Δ as) (substArgsAt Δ.length B as)
  | _, _, [] => rfl
  | Δ, B, a :: as => by
    rw [substArgs_cons, inst_lamTel, substArgs_lamTel, substTel_cons, length_instTel]
    show _ = lamTel _ (substArgsAt Δ.length (B.inst a (Δ.length + as.length)) as)
    rw [Nat.add_comm]

theorem instTel_indepTel_hi (a : VExpr) (m : Nat) : ∀ (c : Nat) (Ms : List VExpr),
    instTel a (c + m) (indepTel c Ms) = indepTel c (Ms.map (·.inst a m))
  | _, [] => rfl
  | c, M :: Ms => by
    have ih := instTel_indepTel_hi a m (c+1) Ms
    simp only [indepTel_cons, instTel_cons, List.map_cons,
      show c + m + 1 = c + 1 + m by omega, ih]
    congr 1
    rw [liftN_instN_lo c M a m 0 (Nat.zero_le _)]

theorem substTel_indepTel : ∀ (Ms as : List VExpr),
    substTel (indepTel 0 Ms) as = indepTel 0 (Ms.map (substArgs · as))
  | Ms, [] => by simp
  | Ms, a :: as => by
    rw [substTel_cons]
    have := instTel_indepTel_hi a as.length 0 Ms
    rw [Nat.zero_add] at this
    rw [this, substTel_indepTel, List.map_map]
    rfl

/-- Lifting a telescope's outside context and its arguments together. -/
theorem substTel_liftTel_map_liftN (n : Nat) : ∀ (Δ as : List VExpr),
    substTel (liftTel n as.length Δ) (as.map (·.liftN n)) = liftTel n 0 (substTel Δ as)
  | Δ, [] => by simp
  | Δ, b :: bs => by
    rw [List.map_cons, substTel_cons, List.length_map, List.length_cons]
    have := liftTel_instTel n 0 b bs.length Δ
    rw [Nat.zero_add] at this
    rw [← this, substTel_liftTel_map_liftN n _ bs, substTel_cons]

/-- Substituting a telescope's own outer variables, seen `a` binders further out. -/
theorem substTel_liftTel_bvarsFrom_add (a n : Nat) (Δ : List VExpr) :
    substTel (liftTel (n + a) n Δ) (bvarsFrom a n) = liftTel a 0 Δ := by
  have h1 := substTel_liftTel_map_liftN a (liftTel n n Δ) (bvarsFrom 0 n)
  rw [map_liftN_bvarsFrom_le (Nat.le_refl 0), Nat.zero_add, length_bvarsFrom,
    substTel_liftTel_bvarsFrom, liftTel_liftTel _ (Nat.le_refl _) (by omega)] at h1
  exact h1

theorem instL_indepTel (ls : List VLevel) : ∀ (k : Nat) (Ms : List VExpr),
    (indepTel k Ms).map (·.instL ls) = indepTel k (Ms.map (·.instL ls))
  | _, [] => rfl
  | k, M :: Ms => by simp [instL_indepTel ls (k+1) Ms]

theorem substTel_singleton (A : VExpr) : ∀ as : List VExpr, substTel [A] as = [substArgs A as]
  | [] => rfl
  | a :: as => by rw [substTel_cons, instTel_cons, instTel_nil, substTel_singleton]; rfl

/-- Substituting a variable in a telescope instantiated at a term. -/
theorem instTel_instTel (e a : VExpr) (k : Nat) : ∀ (j : Nat) (Δ : List VExpr),
    instTel e (k + j) (instTel a j Δ) = instTel (a.inst e k) j (instTel e (k + j + 1) Δ)
  | _, [] => rfl
  | j, A :: Δ => by
    have ih := instTel_instTel e a k (j+1) Δ
    simp only [instTel_cons, show k + j + 1 = k + (j + 1) by omega] at ih ⊢
    rw [ih, inst_inst_hi, show k + j + 1 = k + (j + 1) by omega]

/-- Arguments substituted into a telescope whose outer variables lie `k` binders further out. -/
def substTelAt (k : Nat) (Δ : List VExpr) : List VExpr → List VExpr
  | [] => Δ
  | a :: as => substTelAt k (instTel a (k + as.length) Δ) as

theorem substTelAt_zero : ∀ (Δ as : List VExpr), substTelAt 0 Δ as = substTel Δ as
  | _, [] => rfl
  | Δ, a :: as => by
    show substTelAt 0 (instTel a (0 + as.length) Δ) as = substTel (instTel a as.length Δ) as
    rw [Nat.zero_add, substTelAt_zero]

@[simp] theorem length_substTelAt (k : Nat) : ∀ (Δ as : List VExpr), (substTelAt k Δ as).length = Δ.length
  | _, [] => rfl
  | Δ, a :: as => by
    show (substTelAt k (instTel a (k + as.length) Δ) as).length = _
    rw [length_substTelAt, length_instTel]

/-- Substituting into an appended telescope: the second part's outer variables lie past the first. -/
theorem substTelAt_append (k : Nat) : ∀ (A B as : List VExpr),
    substTelAt k (A ++ B) as = substTelAt k A as ++ substTelAt (k + A.length) B as
  | A, B, [] => rfl
  | A, B, a :: as => by
    show substTelAt k (instTel a (k + as.length) (A ++ B)) as = substTelAt k (instTel a (k + as.length) A) as ++
      substTelAt (k + A.length) (instTel a (k + A.length + as.length) B) as
    rw [instTel_append, substTelAt_append, length_instTel,
      show k + as.length + A.length = k + A.length + as.length by omega]

theorem substTel_append (A B as : List VExpr) :
    substTel (A ++ B) as = substTel A as ++ substTelAt A.length B as := by
  rw [← substTelAt_zero, substTelAt_append, substTelAt_zero, Nat.zero_add]

theorem substTelAt_singleton (k : Nat) (B : VExpr) : ∀ as : List VExpr,
    substTelAt k [B] as = [substArgsAt k B as]
  | [] => rfl
  | a :: as => by
    show substTelAt k [B.inst a (k + as.length)] as = [substArgsAt k (B.inst a (k + as.length)) as]
    exact substTelAt_singleton k _ as

/-- A variable below some arguments is substituted only by them. -/
theorem substArgs_bvar_append_lt {i : Nat} : ∀ (pre rest : List VExpr), i < rest.length →
    substArgs (.bvar i) (pre ++ rest) = substArgs (.bvar i) rest
  | [], _, _ => rfl
  | a :: pre, rest, h => by
    rw [List.cons_append, substArgs_cons, List.length_append]
    show substArgs (instVar i a (pre.length + rest.length)) (pre ++ rest) = _
    rw [instVar_of_lt (by omega), substArgs_bvar_append_lt pre rest h]

theorem map_substArgs_bvarsFrom_append (pre rest : List VExpr) {k : Nat} : ∀ n, k + n ≤ rest.length →
    (bvarsFrom k n).map (substArgs · (pre ++ rest)) = (bvarsFrom k n).map (substArgs · rest)
  | 0, _ => rfl
  | n+1, h => by
    simp only [bvarsFrom_succ, List.map_cons]
    rw [substArgs_bvar_append_lt pre rest (by omega), map_substArgs_bvarsFrom_append pre rest n (by omega)]

/-- Lifting a telescope with arguments substituted: the lift moves past the substituted
variables, and the arguments are lifted where they live. -/
theorem liftTel_substTel (n k : Nat) : ∀ (Δ as : List VExpr),
    liftTel n k (substTel Δ as) = substTel (liftTel n (k + as.length) Δ) (as.map (·.liftN n k))
  | Δ, [] => by simp
  | Δ, a :: as => by
    rw [substTel_cons, liftTel_substTel n k _ as, liftTel_instTel, List.map_cons, substTel_cons,
      List.length_map, List.length_cons, Nat.add_assoc]

/-- Substituting a variable in a telescope with arguments substituted: the substitution moves
past the substituted variables, and applies to the arguments where they live. -/
theorem instTel_substTel (e : VExpr) (k : Nat) : ∀ (Δ as : List VExpr),
    instTel e k (substTel Δ as) = substTel (instTel e (k + as.length) Δ) (as.map (·.inst e k))
  | Δ, [] => by simp
  | Δ, a :: as => by
    rw [substTel_cons, instTel_substTel e k _ as, instTel_instTel, List.map_cons, substTel_cons,
      List.length_map, List.length_cons, Nat.add_assoc]

/-- Substituting an appended argument list: the outer arguments at the offset of the inner
ones, then the inner ones. -/
theorem substTel_append_args : ∀ (Δ ps as : List VExpr),
    substTel Δ (ps ++ as) = substTel (substTelAt as.length Δ ps) as
  | Δ, [], as => rfl
  | Δ, p :: ps, as => by
    rw [List.cons_append, substTel_cons, substTel_append_args _ ps as]
    show substTel (substTelAt as.length (instTel p (ps ++ as).length Δ) ps) as =
      substTel (substTelAt as.length (instTel p (as.length + ps.length) Δ) ps) as
    rw [List.length_append, Nat.add_comm ps.length]

/-- Variables substituted for the variables `k`, …, `k + n - 1` of a telescope whose outer
variables lie `a` further out: a lift at `k`. -/
theorem substTelAt_liftTel_bvarsFrom_add (a k : Nat) : ∀ (n : Nat) (Δ : List VExpr),
    substTelAt k (liftTel (n + a) (k + n) Δ) (bvarsFrom a n) = liftTel a k Δ
  | 0, Δ => by simp [substTelAt]
  | n+1, Δ => by
    rw [bvarsFrom_succ]
    show substTelAt k (instTel (.bvar (a + n)) (k + (bvarsFrom a n).length)
      (liftTel (n + 1 + a) (k + (n + 1)) Δ)) (bvarsFrom a n) = liftTel a k Δ
    rw [length_bvarsFrom, show n + 1 + a = (a + n) + 1 by omega,
      show k + (n + 1) = (k + n) + 1 by omega, instTel_liftTel_bvar,
      show a + n = n + a by omega, substTelAt_liftTel_bvarsFrom_add a k n Δ]

/-- Substituting above a lift below the substituted variables: the substitution moves past the
lift. -/
theorem substArgsAt_liftN_lo (n j : Nat) : ∀ (k : Nat) (B : VExpr) (as : List VExpr), j ≤ k →
    substArgsAt (n + k) (B.liftN n j) as = (substArgsAt k B as).liftN n j
  | _, _, [], _ => rfl
  | k, B, a :: as, h => by
    show substArgsAt (n + k) ((B.liftN n j).inst a (n + k + as.length)) as =
      (substArgsAt k (B.inst a (k + as.length)) as).liftN n j
    rw [show n + k + as.length = n + (k + as.length) by omega, ← liftN_instN_lo n B a _ j (by omega)]
    exact substArgsAt_liftN_lo n j k _ as h

/-- Arguments for variables a term was lifted past are not substituted into it. -/
theorem substArgs_liftN_append (e : VExpr) : ∀ (as bs : List VExpr),
    substArgs (e.liftN bs.length) (as ++ bs) = substArgs e as
  | [], bs => substArgs_liftN_self e bs
  | a :: as, bs => by
    show substArgs ((e.liftN bs.length).inst a (as ++ bs).length) (as ++ bs) =
      substArgs (e.inst a as.length) as
    rw [List.length_append, Nat.add_comm, ← liftN_instN_lo _ e a _ 0 (Nat.zero_le _),
      substArgs_liftN_append _ as bs]

/-- A telescope over `nt` variables and `np` outer ones, the outer ones lifted past a value,
with arguments `ms` for the `nt` variables and then the value replaced by `C` under `nf + 1`
new binders: the same as the telescope at the outer variables' new positions and the arguments
with the value replaced. -/
theorem instTel_liftTel_substTel (X ms : List VExpr) (C : VExpr) (nf np : Nat)
    (hX : liftTel (np + (nf + 1)) (ms.length + np) X = X) :
    instTel C 0 (liftTel (nf + 1) 1 (substTel (liftTel 1 ms.length X) ms)) =
      substTel X (bvarsFrom (nf + 1) np ++ ms.map fun x => (x.liftN (nf + 1) 1).inst C) := by
  rw [liftTel_substTel, instTel_substTel, List.length_map, Nat.zero_add, List.map_map,
    liftTel_liftTel (n1 := 1) (n2 := nf + 1) _ (by omega) (by omega),
    show 1 + (nf + 1) = (nf + 1) + 1 by omega, instTel_liftTel_succ,
    substTel_append_args, List.length_map]
  congr 1
  have := substTelAt_liftTel_bvarsFrom_add (nf + 1) ms.length np X
  rw [hX] at this
  exact this.symm

end VExpr
end Lean4Lean
