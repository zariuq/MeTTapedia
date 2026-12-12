module

public import Mettapedia.Logic.TierZero.Adequacy.LeanPres

/-!
# Lean's terms in the kernel: the encoding and the framework's term functions

The encoding `encN` of `LeanPres` turns lean4lean's de Bruijn operations into the framework's
binder-correct term functions, so that the rules of `LeanPres` can compute with the framework's
side conditions what lean4lean's rules compute on `VExpr`:

* `abstract_encN`: abstracting the name of the innermost context variable from a term of the
  extended context gives the body of a binder: `abstract x (enc (x :: ns) e) = enc ns e` under one
  more binder;
* `instantiate_encN`: opening a binder's body at a value is lean4lean's instantiation
  `VExpr.inst`;
* `encN_liftN`, `encN_cons_liftN`: lean4lean's lifting is invisible in the encoding, under binders
  (`eta`) and across a context extension (`Lookup`);
* `supported_encN`: every encoded term is locally closed below its binders; `occurs_encN`: a name
  outside the context occurs in no encoded term;
* `encN_inj`: in distinct names the encoding is injective; `encN_eq_sortT`, `encN_eq_piT`: an
  encoded sort or product is the encoding of a sort or product;
* `inst_patE`: a closed term of a declaration, as a pattern, instantiates at the encodings of its
  level arguments to the encoding of `VExpr.instL`.

Negative examples: abstracting a name that also occurs further out in the context would capture
it, so `abstract_encN` asks the name fresh; an open term of the environment would not instantiate
to an encoding, so `inst_patE` asks it closed.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanCore

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Sources
open Mettapedia.Logic.TierZero.LogicalFramework
open Lean4Lean

/-! ## Shapes -/

theorem flds_cons (t : Tm) (ts : List Tm) : flds (t :: ts) = .cons 0 t (flds ts) := rfl

theorem flds_inj : ∀ {ts ts' : List Tm}, flds ts = flds ts' → ts = ts'
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [flds] at h
  | _ :: _, [], h => by simp [flds] at h
  | t :: ts, t' :: ts', h => by
      simp only [flds, Fields.cons.injEq, true_and] at h
      rw [h.1, flds_inj h.2]

theorem ex_inj {ts ts' : List Tm} : ex ts = ex ts' ↔ ts = ts' :=
  ⟨fun h => flds_inj (by simpa [ex] using h), fun h => h ▸ rfl⟩

theorem sym_inj {s s' : String} : sym s = sym s' ↔ s = s' := by simp [sym]

theorem num_inj {k k' : ℕ} : num k = num k' ↔ k = k' := by simp [num]

theorem str_inj {s s' : String} : str s = str s' ↔ s = s' := by simp [str]

theorem fvar_inj {n m : ℕ} : fvar n = fvar m ↔ n = m := by simp [fvar, flds]

theorem fvar_ne_ex (n : ℕ) (ts : List Tm) : fvar n ≠ ex ts := by simp [fvar, ex, flds]

theorem idx_ne_ex (i : ℕ) (ts : List Tm) : (.idx i : Tm) ≠ ex ts := by simp [ex]

theorem idx_ne_fvar (i n : ℕ) : (.idx i : Tm) ≠ fvar n := by simp [fvar]

theorem lift_fvar (c k n : ℕ) : Term.lift c k (fvar n) = fvar n := rfl

theorem fvar_eq (n : ℕ) : fvar n = .node (.fv n) .nil := rfl

theorem lift_fv (c k n : ℕ) : Term.lift c k (.node (.fv n) .nil : Tm) = .node (.fv n) .nil := rfl

/-! ## Abstraction on the shapes -/

theorem abstractFields_flds (x : Tm) (d : ℕ) (ts : List Tm) :
    abstractFields x d (flds ts) = flds (ts.map (abstractAt x d)) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [flds, abstractFields, List.map_cons, Nat.add_zero, ih]

theorem abstract_ex (n d : ℕ) (ts : List Tm) :
    abstractAt (fvar n) d (ex ts) = ex (ts.map (abstractAt (fvar n) d)) := by
  have ne : ¬ (fvar n = ex ts) := fvar_ne_ex n ts
  simp only [ex] at ne ⊢
  simp only [abstractAt, lift_fvar, ne, ↓reduceIte, abstractFields_flds]

theorem abstract_bnd (n d : ℕ) (a b : Tm) :
    abstractAt (fvar n) d (bnd a b) = bnd (abstractAt (fvar n) d a) (abstractAt (fvar n) (d + 1) b) := by
  have ne : ¬ (fvar n = bnd a b) := by simp [fvar, bnd]
  simp only [bnd] at ne ⊢
  simp only [abstractAt, lift_fvar, ne, ↓reduceIte, abstractFields, Nat.add_zero]

theorem abstract_sym (n d : ℕ) (s : String) : abstractAt (fvar n) d (sym s) = sym s := by
  have ne : ¬ (fvar n = sym s) := by simp [fvar, sym]
  simp only [sym] at ne ⊢
  simp only [abstractAt, lift_fvar, ne, ↓reduceIte, abstractFields]

theorem abstract_num (n d k : ℕ) : abstractAt (fvar n) d (num k) = num k := by
  have ne : ¬ (fvar n = num k) := by simp [fvar, num]
  simp only [num] at ne ⊢
  simp only [abstractAt, lift_fvar, ne, ↓reduceIte, abstractFields]

theorem abstract_str (n d : ℕ) (s : String) : abstractAt (fvar n) d (str s) = str s := by
  have ne : ¬ (fvar n = str s) := by simp [fvar, str]
  simp only [str] at ne ⊢
  simp only [abstractAt, lift_fvar, ne, ↓reduceIte, abstractFields]

theorem abstract_fvar (n d m : ℕ) :
    abstractAt (fvar n) d (fvar m) = if m = n then .idx d else fvar m := by
  rw [fvar_eq n, fvar_eq m]
  by_cases e : m = n
  · subst e
    simp [abstractAt, lift_fv]
  · have ne : ¬ ((.node (.fv n) .nil : Tm) = .node (.fv m) .nil) := by
      simp only [Term.node.injEq, Head.fv.injEq, and_true]
      exact fun h => e h.symm
    simp only [abstractAt, lift_fv, ne, e, ↓reduceIte, abstractFields]

theorem abstract_idx (n d k : ℕ) :
    abstractAt (fvar n) d (.idx k) = if k < d then .idx k else .idx (k + 1) := by
  rw [fvar_eq n]
  simp [abstractAt, lift_fv]

/-! ## Instantiation on the shapes -/

theorem instantiateFields_flds (d : ℕ) (v : Tm) (ts : List Tm) :
    Term.Fields.instantiateAt d v (flds ts) = flds (ts.map (Term.instantiateAt d v)) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [flds, Term.Fields.instantiateAt, List.map_cons, Nat.add_zero, ih]

theorem instantiate_ex (d : ℕ) (v : Tm) (ts : List Tm) :
    Term.instantiateAt d v (ex ts) = ex (ts.map (Term.instantiateAt d v)) := by
  simp only [ex, Term.instantiateAt, instantiateFields_flds]

theorem instantiate_bnd (d : ℕ) (v a b : Tm) :
    Term.instantiateAt d v (bnd a b) = bnd (Term.instantiateAt d v a) (Term.instantiateAt (d + 1) v b) := by
  simp only [bnd, Term.instantiateAt, Term.Fields.instantiateAt, Nat.add_zero]

theorem instantiate_sym (d : ℕ) (v : Tm) (s : String) : Term.instantiateAt d v (sym s) = sym s := rfl

theorem instantiate_num (d : ℕ) (v : Tm) (k : ℕ) : Term.instantiateAt d v (num k) = num k := rfl

theorem instantiate_str (d : ℕ) (v : Tm) (s : String) : Term.instantiateAt d v (str s) = str s := rfl

theorem instantiate_fvar (d : ℕ) (v : Tm) (n : ℕ) : Term.instantiateAt d v (fvar n) = fvar n := rfl

/-! ## Occurrence on the shapes -/

theorem occursFields_flds (x : Tm) (d : ℕ) (ts : List Tm) :
    occursFields x d (flds ts) = ts.any (occursAt x d) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [flds, occursFields, List.any_cons, Nat.add_zero, ih]

theorem occurs_ex (n d : ℕ) (ts : List Tm) :
    occursAt (fvar n) d (ex ts) = ts.any (occursAt (fvar n) d) := by
  have ne : ¬ (fvar n = ex ts) := fvar_ne_ex n ts
  simp only [ex] at ne ⊢
  simp only [occursAt, lift_fvar, ne, decide_false, Bool.false_or, occursFields_flds]

theorem occurs_bnd (n d : ℕ) (a b : Tm) :
    occursAt (fvar n) d (bnd a b) = (occursAt (fvar n) d a || occursAt (fvar n) (d + 1) b) := by
  have ne : ¬ (fvar n = bnd a b) := by simp [fvar, bnd]
  simp only [bnd] at ne ⊢
  simp only [occursAt, lift_fvar, ne, decide_false, Bool.false_or, occursFields, Nat.add_zero,
    Bool.or_false]

theorem occurs_sym (n d : ℕ) (s : String) : occursAt (fvar n) d (sym s) = false := by
  rw [fvar_eq n]
  simp [occursAt, lift_fv, sym, occursFields]

theorem occurs_num (n d k : ℕ) : occursAt (fvar n) d (num k) = false := by
  rw [fvar_eq n]
  simp [occursAt, lift_fv, num, occursFields]

theorem occurs_str (n d : ℕ) (s : String) : occursAt (fvar n) d (str s) = false := by
  rw [fvar_eq n]
  simp [occursAt, lift_fv, str, occursFields]

theorem occurs_fvar (n d m : ℕ) : occursAt (fvar n) d (fvar m) = decide (m = n) := by
  have e : (fvar n = fvar m) ↔ m = n := fvar_inj.trans eq_comm
  simp only [fvar, flds, List.map_nil] at e ⊢
  simp only [occursAt, occursFields, Bool.or_false]
  exact decide_eq_decide.mpr e

theorem occurs_idx (n d k : ℕ) : occursAt (fvar n) d (.idx k) = false := by
  rw [fvar_eq n]
  simp [occursAt, lift_fv]

/-! ## Local closedness on the shapes -/

theorem supportedFields_flds (d : ℕ) (ts : List Tm) :
    Term.Fields.supportedAt d (flds ts) = ts.all (Term.supportedAt d) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [flds, Term.Fields.supportedAt, List.all_cons, Nat.add_zero, ih]

theorem supported_ex (d : ℕ) (ts : List Tm) : Term.supportedAt d (ex ts) = ts.all (Term.supportedAt d) := by
  simp only [ex, Term.supportedAt, supportedFields_flds]

theorem supported_bnd (d : ℕ) (a b : Tm) :
    Term.supportedAt d (bnd a b) = (Term.supportedAt d a && Term.supportedAt (d + 1) b) := by
  simp only [bnd, Term.supportedAt, Term.Fields.supportedAt, Nat.add_zero, Bool.and_true]

theorem supported_sym (d : ℕ) (s : String) : Term.supportedAt d (sym s) = true := rfl

theorem supported_num (d k : ℕ) : Term.supportedAt d (num k) = true := rfl

theorem supported_str (d : ℕ) (s : String) : Term.supportedAt d (str s) = true := rfl

theorem supported_fvar (d n : ℕ) : Term.supportedAt d (fvar n) = true := rfl

/-! ## Levels and names -/

theorem abstract_encL (n d : ℕ) : ∀ l, abstractAt (fvar n) d (encL l) = encL l
  | .zero => by simp [encL, abstract_ex, abstract_sym]
  | .succ l => by simp [encL, abstract_ex, abstract_sym, abstract_encL n d l]
  | .max l l' => by simp [encL, abstract_ex, abstract_sym, abstract_encL n d l, abstract_encL n d l']
  | .imax l l' => by simp [encL, abstract_ex, abstract_sym, abstract_encL n d l, abstract_encL n d l']
  | .param i => by simp [encL, abstract_ex, abstract_sym, abstract_num]

theorem abstract_encName (n d : ℕ) : ∀ c, abstractAt (fvar n) d (encName c) = encName c
  | .anonymous => by simp [encName, abstract_ex, abstract_sym]
  | .str p s => by simp [encName, abstract_ex, abstract_sym, abstract_str, abstract_encName n d p]
  | .num p k => by simp [encName, abstract_ex, abstract_sym, abstract_num, abstract_encName n d p]

theorem instantiate_encL (d : ℕ) (v : Tm) : ∀ l, Term.instantiateAt d v (encL l) = encL l
  | .zero => by simp [encL, instantiate_ex, instantiate_sym]
  | .succ l => by simp [encL, instantiate_ex, instantiate_sym, instantiate_encL d v l]
  | .max l l' => by
      simp [encL, instantiate_ex, instantiate_sym, instantiate_encL d v l, instantiate_encL d v l']
  | .imax l l' => by
      simp [encL, instantiate_ex, instantiate_sym, instantiate_encL d v l, instantiate_encL d v l']
  | .param i => by simp [encL, instantiate_ex, instantiate_sym, instantiate_num]

theorem instantiate_encName (d : ℕ) (v : Tm) : ∀ c, Term.instantiateAt d v (encName c) = encName c
  | .anonymous => by simp [encName, instantiate_ex, instantiate_sym]
  | .str p s => by
      simp [encName, instantiate_ex, instantiate_sym, instantiate_str, instantiate_encName d v p]
  | .num p k => by
      simp [encName, instantiate_ex, instantiate_sym, instantiate_num, instantiate_encName d v p]

theorem occurs_encL (n d : ℕ) : ∀ l, occursAt (fvar n) d (encL l) = false
  | .zero => by simp [encL, occurs_ex, occurs_sym]
  | .succ l => by simp [encL, occurs_ex, occurs_sym, occurs_encL n d l]
  | .max l l' => by simp [encL, occurs_ex, occurs_sym, occurs_encL n d l, occurs_encL n d l']
  | .imax l l' => by simp [encL, occurs_ex, occurs_sym, occurs_encL n d l, occurs_encL n d l']
  | .param i => by simp [encL, occurs_ex, occurs_sym, occurs_num]

theorem occurs_encName (n d : ℕ) : ∀ c, occursAt (fvar n) d (encName c) = false
  | .anonymous => by simp [encName, occurs_ex, occurs_sym]
  | .str p s => by simp [encName, occurs_ex, occurs_sym, occurs_str, occurs_encName n d p]
  | .num p k => by simp [encName, occurs_ex, occurs_sym, occurs_num, occurs_encName n d p]

theorem supported_encL (d : ℕ) : ∀ l, Term.supportedAt d (encL l) = true
  | .zero => by simp [encL, supported_ex, supported_sym]
  | .succ l => by simp [encL, supported_ex, supported_sym, supported_encL d l]
  | .max l l' => by simp [encL, supported_ex, supported_sym, supported_encL d l, supported_encL d l']
  | .imax l l' => by simp [encL, supported_ex, supported_sym, supported_encL d l, supported_encL d l']
  | .param i => by simp [encL, supported_ex, supported_sym, supported_num]

theorem supported_encName (d : ℕ) : ∀ c, Term.supportedAt d (encName c) = true
  | .anonymous => by simp [encName, supported_ex, supported_sym]
  | .str p s => by simp [encName, supported_ex, supported_sym, supported_str, supported_encName d p]
  | .num p k => by simp [encName, supported_ex, supported_sym, supported_num, supported_encName d p]

theorem encL_inj : ∀ {l l' : VLevel}, encL l = encL l' → l = l'
  | .zero, .zero, _ => rfl
  | .succ l, .succ l', h => by
      simp only [encL, ex_inj, List.cons.injEq, true_and, and_true] at h
      rw [encL_inj h]
  | .max l₁ l₂, .max l₁' l₂', h => by
      simp only [encL, ex_inj, List.cons.injEq, true_and, and_true] at h
      rw [encL_inj h.1, encL_inj h.2]
  | .imax l₁ l₂, .imax l₁' l₂', h => by
      simp only [encL, ex_inj, List.cons.injEq, true_and, and_true] at h
      rw [encL_inj h.1, encL_inj h.2]
  | .param i, .param j, h => by
      simp only [encL, ex_inj, List.cons.injEq, true_and, and_true, num_inj] at h
      rw [h]
  | .zero, .succ _, h | .zero, .max _ _, h | .zero, .imax _ _, h | .zero, .param _, h
  | .succ _, .zero, h | .succ _, .max _ _, h | .succ _, .imax _ _, h | .succ _, .param _, h
  | .max _ _, .zero, h | .max _ _, .succ _, h | .max _ _, .imax _ _, h | .max _ _, .param _, h
  | .imax _ _, .zero, h | .imax _ _, .succ _, h | .imax _ _, .max _ _, h | .imax _ _, .param _, h
  | .param _, .zero, h | .param _, .succ _, h | .param _, .max _ _, h | .param _, .imax _ _, h => by
      simp [encL, ex_inj, sym_inj] at h

theorem encL_list_inj : ∀ {ls ls' : List VLevel}, ls.map encL = ls'.map encL → ls = ls'
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | l :: ls, l' :: ls', h => by
      simp only [List.map_cons, List.cons.injEq] at h
      rw [encL_inj h.1, encL_list_inj h.2]

theorem encName_inj : ∀ {c c' : Name}, encName c = encName c' → c = c'
  | .anonymous, .anonymous, _ => rfl
  | .str p s, .str p' s', h => by
      simp only [encName, ex_inj, List.cons.injEq, true_and, and_true, str_inj] at h
      rw [encName_inj h.1, h.2]
  | .num p k, .num p' k', h => by
      simp only [encName, ex_inj, List.cons.injEq, true_and, and_true, num_inj] at h
      rw [encName_inj h.1, h.2]
  | .anonymous, .str _ _, h | .anonymous, .num _ _, h | .str _ _, .anonymous, h
  | .str _ _, .num _ _, h | .num _ _, .anonymous, h | .num _ _, .str _ _, h => by
      simp [encName, ex_inj, sym_inj] at h

/-! ## Variables -/

theorem encVar_lt {ns : List ℕ} {d i : ℕ} (h : i < d) : encVar ns d i = .idx i := by
  simp [encVar, h]

theorem encVar_name {ns : List ℕ} {d i n : ℕ} (h : d ≤ i) (hn : ns[i - d]? = some n) :
    encVar ns d i = fvar n := by
  simp [encVar, Nat.not_lt.mpr h, hn]

theorem encVar_outer {ns : List ℕ} {d i : ℕ} (h : d ≤ i) (hn : ns[i - d]? = none) :
    encVar ns d i = outerT (i - d - ns.length) := by
  simp [encVar, Nat.not_lt.mpr h, hn]

/-- The three shapes of a variable. -/
theorem encVar_cases (ns : List ℕ) (d i : ℕ) :
    (i < d ∧ encVar ns d i = .idx i) ∨
      (d ≤ i ∧ ∃ n, ns[i - d]? = some n ∧ encVar ns d i = fvar n) ∨
      (d ≤ i ∧ ns[i - d]? = none ∧ encVar ns d i = outerT (i - d - ns.length)) := by
  by_cases h : i < d
  · exact Or.inl ⟨h, encVar_lt h⟩
  · have h' : d ≤ i := Nat.le_of_not_lt h
    cases hn : ns[i - d]? with
    | some n => exact Or.inr (Or.inl ⟨h', n, rfl, encVar_name h' hn⟩)
    | none => exact Or.inr (Or.inr ⟨h', rfl, encVar_outer h' hn⟩)

theorem encVar_inj {ns : List ℕ} (nodup : ns.Nodup) {d i j : ℕ} (h : encVar ns d i = encVar ns d j) :
    i = j := by
  rcases encVar_cases ns d i with ⟨hi, ei⟩ | ⟨hi, n, hn, ei⟩ | ⟨hi, hn, ei⟩ <;>
    rcases encVar_cases ns d j with ⟨hj, ej⟩ | ⟨hj, m, hm, ej⟩ | ⟨hj, hm, ej⟩ <;>
    rw [ei, ej] at h
  · simpa using h
  · exact absurd h (idx_ne_fvar i m)
  · exact absurd h (idx_ne_ex i _)
  · exact absurd h.symm (idx_ne_fvar j n)
  · have e := fvar_inj.mp h
    subst e
    obtain ⟨li, gi⟩ := List.getElem?_eq_some_iff.mp hn
    obtain ⟨lj, gj⟩ := List.getElem?_eq_some_iff.mp hm
    have := (List.Nodup.getElem_inj_iff nodup).mp (gi.trans gj.symm)
    omega
  · exact absurd h (fvar_ne_ex n _)
  · exact absurd h.symm (idx_ne_ex j _)
  · exact absurd h.symm (fvar_ne_ex m _)
  · simp only [outerT, ex_inj, List.cons.injEq, num_inj, true_and, and_true] at h
    have li := List.getElem?_eq_none_iff.mp hn
    have lj := List.getElem?_eq_none_iff.mp hm
    omega

/-- A variable is no expression headed by a symbol other than `lean:outer`. -/
theorem encVar_ne {ns : List ℕ} {d i : ℕ} {s : String} (hs : s ≠ "lean:outer") (ts : List Tm) :
    encVar ns d i ≠ ex (sym s :: ts) := by
  rcases encVar_cases ns d i with ⟨_, e⟩ | ⟨_, n, _, e⟩ | ⟨_, _, e⟩ <;> rw [e]
  · exact idx_ne_ex i _
  · exact fvar_ne_ex n _
  · intro h
    simp only [outerT, ex_inj, List.cons.injEq, sym_inj] at h
    exact hs h.1.symm

/-! ## The encoding of terms -/

theorem encN_bvar (ns : List ℕ) (d i : ℕ) : encN ns d (.bvar i) = encVar ns d i := rfl

theorem supported_encVar (ns : List ℕ) (d i : ℕ) : Term.supportedAt d (encVar ns d i) = true := by
  rcases encVar_cases ns d i with ⟨h, e⟩ | ⟨_, n, _, e⟩ | ⟨_, _, e⟩ <;> rw [e]
  · simpa [Term.supportedAt] using h
  · rfl
  · simp [outerT, supported_ex, supported_sym, supported_num]

/-- **Every encoded term is locally closed below its binders.** -/
theorem supported_encN (ns : List ℕ) : ∀ (e : VExpr) (d : ℕ), Term.supportedAt d (encN ns d e) = true
  | .bvar i, d => supported_encVar ns d i
  | .sort l, d => by simp [encN, sortT, supported_ex, supported_sym, supported_encL]
  | .const c ls, d => by
      simp [encN, constT, supported_ex, supported_sym, supported_encName, supported_encL]
  | .app f a, d => by
      simp [encN, appT, supported_ex, supported_sym, supported_encN ns f d, supported_encN ns a d]
  | .lam a b, d => by
      simp [encN, lamT, supported_ex, supported_sym, supported_bnd, supported_encN ns a d,
        supported_encN ns b (d + 1)]
  | .forallE a b, d => by
      simp [encN, piT, supported_ex, supported_sym, supported_bnd, supported_encN ns a d,
        supported_encN ns b (d + 1)]

theorem closed_encN (ns : List ℕ) (e : VExpr) : Closed (encN ns 0 e) :=
  closed_of_supportedAt_zero (supported_encN ns e 0)

/-- **Lifting is invisible**: a term lifted past `k` new binders at cutoff `c`, read under those
binders, is the term. -/
theorem encN_liftN (ns : List ℕ) : ∀ (e : VExpr) (c k : ℕ), encN ns (c + k) (e.liftN k c) = encN ns c e
  | .bvar i, c, k => by
      simp only [VExpr.liftN, encN, liftVar]
      by_cases h : i < c
      · simp only [h, ↓reduceIte]
        rw [encVar_lt (by omega), encVar_lt h]
      · simp only [h, ↓reduceIte]
        have e1 : k + i - (c + k) = i - c := by omega
        simp only [encVar, Nat.not_lt.mpr (by omega : c + k ≤ k + i), h, ↓reduceIte, e1]
  | .sort l, c, k => rfl
  | .const n ls, c, k => rfl
  | .app f a, c, k => by
      simp only [VExpr.liftN, encN, encN_liftN ns f c k, encN_liftN ns a c k]
  | .lam a b, c, k => by
      have hb := encN_liftN ns b (c + 1) k
      rw [Nat.add_right_comm] at hb
      simp only [VExpr.liftN, encN, encN_liftN ns a c k, hb]
  | .forallE a b, c, k => by
      have hb := encN_liftN ns b (c + 1) k
      rw [Nat.add_right_comm] at hb
      simp only [VExpr.liftN, encN, encN_liftN ns a c k, hb]

/-- **Lifting across a context extension is invisible**: a term of the context, lifted into the
context extended by the name `n`, is the same term. -/
theorem encN_cons_liftN (n : ℕ) (ns : List ℕ) :
    ∀ (e : VExpr) (c : ℕ), encN (n :: ns) c (e.liftN 1 c) = encN ns c e
  | .bvar i, c => by
      simp only [VExpr.liftN, encN, liftVar]
      by_cases h : i < c
      · simp only [h, ↓reduceIte]
        rw [encVar_lt h, encVar_lt h]
      · simp only [h, ↓reduceIte]
        have e1 : 1 + i - c = (i - c) + 1 := by omega
        simp only [encVar, Nat.not_lt.mpr (by omega : c ≤ 1 + i), h, ↓reduceIte, e1,
          List.getElem?_cons_succ, List.length_cons]
        cases ns[i - c]? with
        | some m => rfl
        | none =>
            simp only [outerT, ex_inj, List.cons.injEq, num_inj, true_and, and_true]
            omega
  | .sort l, c => rfl
  | .const m ls, c => rfl
  | .app f a, c => by simp only [VExpr.liftN, encN, encN_cons_liftN n ns f c, encN_cons_liftN n ns a c]
  | .lam a b, c => by
      simp only [VExpr.liftN, encN, encN_cons_liftN n ns a c, encN_cons_liftN n ns b (c + 1)]
  | .forallE a b, c => by
      simp only [VExpr.liftN, encN, encN_cons_liftN n ns a c, encN_cons_liftN n ns b (c + 1)]

theorem encN_lift (ns : List ℕ) (e : VExpr) : encN ns 1 e.lift = encN ns 0 e := by
  simpa using encN_liftN ns e 0 1

theorem encN_cons_lift (n : ℕ) (ns : List ℕ) (e : VExpr) : encN (n :: ns) 0 e.lift = encN ns 0 e :=
  encN_cons_liftN n ns e 0

/-- **Abstracting the innermost name makes a binder's body**: a term of the context extended by a
fresh name `n`, with `n` abstracted, is the term under one more binder. -/
theorem abstract_encN {n : ℕ} {ns : List ℕ} (fresh : n ∉ ns) :
    ∀ (e : VExpr) (d : ℕ), abstractAt (fvar n) d (encN (n :: ns) d e) = encN ns (d + 1) e
  | .bvar i, d => by
      simp only [encN]
      rcases Nat.lt_trichotomy i d with h | rfl | h
      · rw [encVar_lt h, abstract_idx, encVar_lt (by omega)]
        simp [h]
      · rw [encVar_name (n := n) (Nat.le_refl i) (by simp), abstract_fvar, encVar_lt (by omega)]
        simp
      · have e1 : i - d = (i - (d + 1)) + 1 := by omega
        cases hm : ns[i - (d + 1)]? with
        | some m =>
            have hm' : (n :: ns)[i - d]? = some m := by rw [e1, List.getElem?_cons_succ, hm]
            have ne : m ≠ n := fun e => fresh (e ▸ List.mem_of_getElem? hm)
            rw [encVar_name (Nat.le_of_lt h) hm', abstract_fvar, encVar_name (by omega) hm]
            simp [ne]
        | none =>
            have hm' : (n :: ns)[i - d]? = none := by rw [e1, List.getElem?_cons_succ, hm]
            rw [encVar_outer (Nat.le_of_lt h) hm', encVar_outer (by omega) hm]
            simp only [outerT, abstract_ex, List.map_cons, abstract_sym, abstract_num, List.map_nil,
              List.length_cons, ex_inj, List.cons.injEq, num_inj, true_and, and_true]
            omega
  | .sort l, d => by simp [encN, sortT, abstract_ex, abstract_sym, abstract_encL]
  | .const c ls, d => by
      simp [encN, constT, abstract_ex, abstract_sym, abstract_encName, abstract_encL, Function.comp_def]
  | .app f a, d => by
      simp [encN, appT, abstract_ex, abstract_sym, abstract_encN fresh f d, abstract_encN fresh a d]
  | .lam a b, d => by
      simp [encN, lamT, abstract_ex, abstract_sym, abstract_bnd, abstract_encN fresh a d,
        abstract_encN fresh b (d + 1)]
  | .forallE a b, d => by
      simp [encN, piT, abstract_ex, abstract_sym, abstract_bnd, abstract_encN fresh a d,
        abstract_encN fresh b (d + 1)]

theorem abstractT_encN {n : ℕ} {ns : List ℕ} (fresh : n ∉ ns) (e : VExpr) :
    abstractT (fvar n) (encN (n :: ns) 0 e) = encN ns 1 e :=
  abstract_encN fresh e 0

/-- **Opening a binder's body is lean4lean's instantiation.** -/
theorem instantiate_encN (ns : List ℕ) (v : VExpr) :
    ∀ (b : VExpr) (d : ℕ), Term.instantiateAt d (encN ns 0 v) (encN ns (d + 1) b) = encN ns d (b.inst v d)
  | .bvar i, d => by
      rw [encN_bvar]
      simp only [VExpr.inst, VExpr.instVar]
      rcases Nat.lt_trichotomy i d with h | rfl | h
      · simp only [encVar_lt (by omega : i < d + 1), h, ↓reduceIte, encN_bvar, encVar_lt h,
          Term.instantiateAt]
      · simp only [encVar_lt (by omega : i < i + 1), Nat.lt_irrefl, ↓reduceIte, Term.instantiateAt]
        rw [lift_of_closed (closed_encN ns v)]
        have := encN_liftN ns v 0 i
        rw [Nat.zero_add] at this
        exact this.symm
      · have n1 : ¬ i < d := by omega
        have n2 : ¬ i = d := by omega
        simp only [n1, n2, ↓reduceIte, encN_bvar]
        have e1 : i - 1 - d = i - (d + 1) := by omega
        rcases encVar_cases ns (d + 1) i with ⟨hi, _⟩ | ⟨_, m, hm, em⟩ | ⟨_, hm, em⟩
        · omega
        · rw [em, instantiate_fvar, encVar_name (by omega) (by rw [e1]; exact hm)]
        · rw [em, encVar_outer (by omega) (by rw [e1]; exact hm)]
          simp only [outerT, instantiate_ex, List.map_cons, instantiate_sym, instantiate_num,
            List.map_nil, ex_inj, List.cons.injEq, num_inj, true_and, and_true]
          omega
  | .sort l, d => by simp [encN, sortT, VExpr.inst, instantiate_ex, instantiate_sym, instantiate_encL]
  | .const c ls, d => by
      simp [encN, constT, VExpr.inst, instantiate_ex, instantiate_sym, instantiate_encName,
        instantiate_encL, Function.comp_def]
  | .app f a, d => by
      simp [encN, appT, VExpr.inst, instantiate_ex, instantiate_sym, instantiate_encN ns v f d,
        instantiate_encN ns v a d]
  | .lam a b, d => by
      simp [encN, lamT, VExpr.inst, instantiate_ex, instantiate_sym, instantiate_bnd,
        instantiate_encN ns v a d, instantiate_encN ns v b (d + 1)]
  | .forallE a b, d => by
      simp [encN, piT, VExpr.inst, instantiate_ex, instantiate_sym, instantiate_bnd,
        instantiate_encN ns v a d, instantiate_encN ns v b (d + 1)]

theorem openT_encN (ns : List ℕ) (b v : VExpr) : openT (encN ns 1 b) (encN ns 0 v) = encN ns 0 (b.inst v) :=
  instantiate_encN ns v b 0

/-- **A name outside the context occurs in no encoded term.** -/
theorem occurs_encN {n : ℕ} {ns : List ℕ} (out : n ∉ ns) :
    ∀ (e : VExpr) (d k : ℕ), occursAt (fvar n) k (encN ns d e) = false
  | .bvar i, d, k => by
      simp only [encN]
      rcases encVar_cases ns d i with ⟨_, e⟩ | ⟨_, m, hm, e⟩ | ⟨_, _, e⟩ <;> rw [e]
      · exact occurs_idx n k i
      · rw [occurs_fvar]
        have ne : m ≠ n := fun h => out (h ▸ List.mem_of_getElem? hm)
        simp [ne]
      · simp [outerT, occurs_ex, occurs_sym, occurs_num]
  | .sort l, d, k => by simp [encN, sortT, occurs_ex, occurs_sym, occurs_encL]
  | .const c ls, d, k => by simp [encN, constT, occurs_ex, occurs_sym, occurs_encName, occurs_encL]
  | .app f a, d, k => by
      simp [encN, appT, occurs_ex, occurs_sym, occurs_encN out f d k, occurs_encN out a d k]
  | .lam a b, d, k => by
      simp [encN, lamT, occurs_ex, occurs_sym, occurs_bnd, occurs_encN out a d k,
        occurs_encN out b (d + 1) (k + 1)]
  | .forallE a b, d, k => by
      simp [encN, piT, occurs_ex, occurs_sym, occurs_bnd, occurs_encN out a d k,
        occurs_encN out b (d + 1) (k + 1)]

/-! ## Contexts -/

theorem occurs_encCtx {n : ℕ} : ∀ {ns : List ℕ} (Γ : List VExpr), n ∉ ns → ∀ k,
    occursAt (fvar n) k (encCtx ns Γ) = false
  | [], _, _, k => by simp [encCtx, nilT, occurs_ex, occurs_sym]
  | _ :: _, [], _, k => by simp [encCtx, nilT, occurs_ex, occurs_sym]
  | m :: ns, a :: Γ, out, k => by
      have ne : m ≠ n := fun h => out (h ▸ List.mem_cons_self)
      have out' : n ∉ ns := fun h => out (List.mem_cons_of_mem _ h)
      simp [encCtx, snocT, occurs_ex, occurs_sym, occurs_fvar, ne, occurs_encCtx Γ out' k,
        occurs_encN out' a 0 k]

/-- **Every name of the context occurs in it.** -/
theorem occurs_encCtx_mem {m : ℕ} : ∀ {ns : List ℕ} {Γ : List VExpr}, ns.length = Γ.length → m ∈ ns →
    occursAt (fvar m) 0 (encCtx ns Γ) = true
  | [], _, _, h => by simp at h
  | _ :: _, [], len, _ => by simp at len
  | n :: ns, a :: Γ, len, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at len
      simp only [encCtx, snocT, occurs_ex, List.any_cons, occurs_sym, occurs_fvar, Bool.false_or,
        List.any_nil, Bool.or_false]
      rcases List.mem_cons.mp h with rfl | h
      · simp
      · rw [occurs_encCtx_mem len h]
        simp

/-- **A fresh name is absent from the context.** -/
theorem absent_encCtx {n : ℕ} {ns : List ℕ} (Γ : List VExpr) (out : n ∉ ns) :
    absentOk (fvar n) (encCtx ns Γ) = true := by
  simp [absentOk, occursIn, occurs_encCtx Γ out 0]

/-- **A name absent from the context is fresh for it.** -/
theorem fresh_of_absent {n : ℕ} {ns : List ℕ} {Γ : List VExpr} (len : ns.length = Γ.length)
    (h : absentOk (fvar n) (encCtx ns Γ) = true) : n ∉ ns := by
  intro m
  have := occurs_encCtx_mem len m
  simp [absentOk, occursIn, this] at h

/-! ## Injectivity and inversion -/

/-- **In distinct names the encoding is injective.** -/
theorem encN_inj {ns : List ℕ} (nodup : ns.Nodup) :
    ∀ {e₁ e₂ : VExpr} {d : ℕ}, encN ns d e₁ = encN ns d e₂ → e₁ = e₂
  | .bvar i, .bvar j, d, h => by rw [encVar_inj nodup h]
  | .bvar i, .sort _, d, h | .bvar i, .const _ _, d, h | .bvar i, .app _ _, d, h
  | .bvar i, .lam _ _, d, h | .bvar i, .forallE _ _, d, h => by
      exact absurd h (encVar_ne (by decide) _)
  | .sort _, .bvar j, d, h | .const _ _, .bvar j, d, h | .app _ _, .bvar j, d, h
  | .lam _ _, .bvar j, d, h | .forallE _ _, .bvar j, d, h => by
      exact absurd h.symm (encVar_ne (by decide) _)
  | .sort l, .sort l', d, h => by
      simp only [encN, sortT, ex_inj, List.cons.injEq, true_and, and_true] at h
      rw [encL_inj h]
  | .const c ls, .const c' ls', d, h => by
      simp only [encN, constT, ex_inj, List.cons.injEq, true_and, and_true] at h
      rw [encName_inj h.1, encL_list_inj h.2]
  | .app f a, .app f' a', d, h => by
      simp only [encN, appT, ex_inj, List.cons.injEq, true_and, and_true] at h
      rw [encN_inj nodup h.1, encN_inj nodup h.2]
  | .lam a b, .lam a' b', d, h => by
      simp only [encN, lamT, bnd, ex_inj, List.cons.injEq, true_and, and_true, Term.node.injEq,
        Fields.cons.injEq] at h
      rw [encN_inj nodup h.1, encN_inj nodup h.2]
  | .forallE a b, .forallE a' b', d, h => by
      simp only [encN, piT, bnd, ex_inj, List.cons.injEq, true_and, and_true, Term.node.injEq,
        Fields.cons.injEq] at h
      rw [encN_inj nodup h.1, encN_inj nodup h.2]
  | .sort _, .const _ _, _, h | .sort _, .app _ _, _, h | .sort _, .lam _ _, _, h
  | .sort _, .forallE _ _, _, h | .const _ _, .sort _, _, h | .const _ _, .app _ _, _, h
  | .const _ _, .lam _ _, _, h | .const _ _, .forallE _ _, _, h | .app _ _, .sort _, _, h
  | .app _ _, .const _ _, _, h | .app _ _, .lam _ _, _, h | .app _ _, .forallE _ _, _, h
  | .lam _ _, .sort _, _, h | .lam _ _, .const _ _, _, h | .lam _ _, .app _ _, _, h
  | .lam _ _, .forallE _ _, _, h | .forallE _ _, .sort _, _, h | .forallE _ _, .const _ _, _, h
  | .forallE _ _, .app _ _, _, h | .forallE _ _, .lam _ _, _, h => by
      simp [encN, sortT, constT, appT, lamT, piT, ex_inj, sym_inj] at h

/-- An encoded sort is the encoding of a sort. -/
theorem encN_eq_sortT {ns : List ℕ} {d : ℕ} {e : VExpr} {L : Tm} (h : encN ns d e = sortT L) :
    ∃ l, e = .sort l ∧ L = encL l := by
  cases e with
  | bvar i => exact absurd h (encVar_ne (by decide) _)
  | sort l =>
      simp only [encN, sortT, ex_inj, List.cons.injEq, true_and, and_true] at h
      exact ⟨l, rfl, h.symm⟩
  | const _ _ | app _ _ | lam _ _ | forallE _ _ => simp [encN, sortT, constT, appT, lamT, piT, ex_inj, sym_inj] at h

/-- An encoded product is the encoding of a product. -/
theorem encN_eq_piT {ns : List ℕ} {d : ℕ} {e : VExpr} {A B : Tm} (h : encN ns d e = piT A B) :
    ∃ a b, e = .forallE a b ∧ A = encN ns d a ∧ B = encN ns (d + 1) b := by
  cases e with
  | bvar i => exact absurd h (encVar_ne (by decide) _)
  | forallE a b =>
      simp only [encN, piT, bnd, ex_inj, List.cons.injEq, true_and, and_true, Term.node.injEq,
        Fields.cons.injEq] at h
      exact ⟨a, b, rfl, h.1.symm, h.2.symm⟩
  | sort _ | const _ _ | app _ _ | lam _ _ => simp [encN, sortT, constT, appT, lamT, piT, ex_inj, sym_inj] at h

/-! ## Patterns -/

theorem inst_pflds (σ : Subst ℕ Tm) : ∀ ps : List Pat,
    TreePatFields.inst σ (pflds ps) = (ps.mapM (TreePat.inst σ)).map flds
  | [] => rfl
  | p :: ps => by
      simp only [pflds, TreePatFields.inst, inst_pflds σ ps, List.mapM_cons, Option.bind_eq_bind,
        Option.pure_def]
      cases p.inst σ <;> cases ps.mapM (TreePat.inst σ) <;> rfl

theorem inst_pex (σ : Subst ℕ Tm) (ps : List Pat) : (pex ps).inst σ = (ps.mapM (TreePat.inst σ)).map ex := by
  simp only [pex, TreePat.inst, inst_pflds, Option.map_map]
  rfl

theorem inst_pbnd (σ : Subst ℕ Tm) (a b : Pat) :
    (pbnd a b).inst σ = (a.inst σ).bind fun x => (b.inst σ).map fun y => bnd x y := by
  simp only [pbnd, TreePat.inst, TreePatFields.inst]
  cases a.inst σ <;> cases b.inst σ <;> rfl

theorem inst_pv (σ : Subst ℕ Tm) (v : ℕ) : (pv v).inst σ = σ v := rfl

theorem inst_psym (σ : Subst ℕ Tm) (s : String) : (psym s).inst σ = some (sym s) := rfl

theorem inst_pnum (σ : Subst ℕ Tm) (k : ℕ) : (pnum k).inst σ = some (num k) := rfl

theorem inst_pstr (σ : Subst ℕ Tm) (s : String) : (pstr s).inst σ = some (str s) := rfl

theorem inst_idx (σ : Subst ℕ Tm) (k : ℕ) : (TreePat.idx k : Pat).inst σ = some (.idx k) := rfl

theorem inst_levelPat (σ : Subst ℕ Tm) : ∀ l, (levelPat l).inst σ = some (encL l)
  | .zero => by simp [levelPat, zeroP, encL, inst_pex, inst_psym]
  | .succ l => by simp [levelPat, succP, encL, inst_pex, inst_psym, inst_levelPat σ l]
  | .max l l' => by simp [levelPat, encL, inst_pex, inst_psym, inst_levelPat σ l, inst_levelPat σ l']
  | .imax l l' => by
      simp [levelPat, imaxP, encL, inst_pex, inst_psym, inst_levelPat σ l, inst_levelPat σ l']
  | .param i => by simp [levelPat, encL, inst_pex, inst_psym, inst_pnum]

theorem inst_nameP (σ : Subst ℕ Tm) : ∀ c, (nameP c).inst σ = some (encName c)
  | .anonymous => by simp [nameP, encName, inst_pex, inst_psym]
  | .str p s => by simp [nameP, encName, inst_pex, inst_psym, inst_pstr, inst_nameP σ p]
  | .num p k => by simp [nameP, encName, inst_pex, inst_psym, inst_pnum, inst_nameP σ p]

/-- The level arguments of a declaration's instance, as values of its formals `off, …`. -/
def LevelArgs (σ : Subst ℕ Tm) (off : ℕ) (ls : List VLevel) : Prop :=
  ∀ i (h : i < ls.length), σ (off + i) = some (encL ls[i])

/-- **A level of a declaration instantiates to the encoding of `VLevel.inst`.** -/
theorem inst_patL {σ : Subst ℕ Tm} {off : ℕ} {ls : List VLevel} (args : LevelArgs σ off ls) :
    ∀ l, (patL off ls.length l).inst σ = some (encL (l.inst ls))
  | .zero => by simp [patL, zeroP, VLevel.inst, encL, inst_pex, inst_psym]
  | .succ l => by simp [patL, succP, VLevel.inst, encL, inst_pex, inst_psym, inst_patL args l]
  | .max l l' => by
      simp [patL, VLevel.inst, encL, inst_pex, inst_psym, inst_patL args l, inst_patL args l']
  | .imax l l' => by
      simp [patL, imaxP, VLevel.inst, encL, inst_pex, inst_psym, inst_patL args l, inst_patL args l']
  | .param i => by
      by_cases h : i < ls.length
      · simp [patL, h, VLevel.inst, inst_pv, args i h, List.getD_eq_getElem?_getD]
      · simp [patL, h, VLevel.inst, zeroP, encL, inst_pex, inst_psym, List.getD_eq_getElem?_getD]

theorem inst_patL_map {σ : Subst ℕ Tm} {off : ℕ} {ls : List VLevel} (args : LevelArgs σ off ls) :
    ∀ us : List VLevel,
      (us.map (patL off ls.length)).mapM (TreePat.inst σ) = some (us.map (fun u => encL (u.inst ls)))
  | [] => rfl
  | u :: us => by simp [List.mapM_cons, inst_patL args u, inst_patL_map args us]

/-- **A closed term of a declaration instantiates to the encoding of `VExpr.instL`**, under the
binders it is read under. -/
theorem inst_patE {σ : Subst ℕ Tm} {off : ℕ} {ls : List VLevel} (args : LevelArgs σ off ls)
    (ns : List ℕ) : ∀ (e : VExpr) (d : ℕ), e.ClosedN d →
      (patE off ls.length e).inst σ = some (encN ns d (e.instL ls))
  | .bvar i, d, h => by
      simp only [VExpr.ClosedN] at h
      simp [patE, VExpr.instL, encN, inst_idx, encVar_lt h]
  | .sort l, d, _ => by
      simp [patE, sortP, VExpr.instL, encN, sortT, inst_pex, inst_psym, inst_patL args l]
  | .const c us, d, _ => by
      simp [patE, constP, VExpr.instL, encN, constT, inst_pex, inst_psym, inst_nameP,
        inst_patL_map args us, List.map_map, Function.comp_def]
  | .app f a, d, h => by
      simp only [VExpr.ClosedN] at h
      simp [patE, appP, VExpr.instL, encN, appT, inst_pex, inst_psym, inst_patE args ns f d h.1,
        inst_patE args ns a d h.2]
  | .lam a b, d, h => by
      simp only [VExpr.ClosedN] at h
      simp [patE, lamP, VExpr.instL, encN, lamT, inst_pex, inst_psym, inst_pbnd,
        inst_patE args ns a d h.1, inst_patE args ns b (d + 1) h.2]
  | .forallE a b, d, h => by
      simp only [VExpr.ClosedN] at h
      simp [patE, piP, VExpr.instL, encN, piT, inst_pex, inst_psym, inst_pbnd,
        inst_patE args ns a d h.1, inst_patE args ns b (d + 1) h.2]

/-! ## Instances of the presentation's patterns -/

theorem inst_eqJ_of {σ : Subst ℕ Tm} {g e e' t : Pat} {G E E' T : Tm} (hg : g.inst σ = some G)
    (he : e.inst σ = some E) (he' : e'.inst σ = some E') (ht : t.inst σ = some T) :
    (eqJ g e e' t).inst σ = some (eqT G E E' T) := by
  simp [eqJ, pjd, inst_pex, inst_psym, hg, he, he', ht, eqT, jd]

theorem inst_lookupJ_of {σ : Subst ℕ Tm} {g x t : Pat} {G X T : Tm} (hg : g.inst σ = some G)
    (hx : x.inst σ = some X) (ht : t.inst σ = some T) :
    (lookupJ g x t).inst σ = some (lookupT G X T) := by
  simp [lookupJ, pjd, inst_pex, inst_psym, hg, hx, ht, lookupT, jd]

theorem inst_levelJ_of {σ : Subst ℕ Tm} {l l' : Pat} {L L' : Tm} (hl : l.inst σ = some L)
    (hl' : l'.inst σ = some L') : (levelJ l l').inst σ = some (levelT L L') := by
  simp [levelJ, pjd, inst_pex, inst_psym, hl, hl', levelT, jd]

theorem inst_constP_of {σ : Subst ℕ Tm} {c : Name} {ps : List Pat} {as : List Tm}
    (h : ps.mapM (TreePat.inst σ) = some as) : (constP (nameP c) ps).inst σ = some (constT (encName c) as) := by
  simp [constP, inst_pex, inst_psym, inst_nameP, h, constT]

/-- The formals `off, off + 1, …` instantiate to the values they are given. -/
theorem inst_formals {σ : Subst ℕ Tm} : ∀ (off : ℕ) (as : List Tm),
    (∀ i, i < as.length → σ (off + i) = as[i]?) →
      ((List.range as.length).map (fun i => pv (off + i))).mapM (TreePat.inst σ) = some as
  | _, [], _ => rfl
  | off, t :: ts, h => by
      have h0 : σ off = some t := by simpa using h 0 (by simp)
      have hs : ∀ i, i < ts.length → σ (off + 1 + i) = ts[i]? := fun i hi => by
        have := h (i + 1) (by simp; omega)
        rw [show off + (i + 1) = off + 1 + i by omega] at this
        simpa using this
      have rest := inst_formals (off + 1) ts hs
      have eqf : ((fun i => pv (off + i)) ∘ Nat.succ) = fun i => pv (off + 1 + i) := by
        funext i
        simp only [Function.comp_apply, Nat.succ_eq_add_one, show off + (i + 1) = off + 1 + i by omega]
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, eqf, List.mapM_cons,
        rest, inst_pv, Nat.add_zero, h0]
      rfl

theorem inst_formals_of {σ : Subst ℕ Tm} {off k : ℕ} {as : List Tm} (len : as.length = k)
    (h : ∀ i, i < k → σ (off + i) = as[i]?) :
    ((List.range k).map (fun i => pv (off + i))).mapM (TreePat.inst σ) = some as := by
  subst len
  exact inst_formals off as h

end Mettapedia.Logic.TierZero.Adequacy.LeanCore
