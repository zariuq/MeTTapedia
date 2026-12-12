module

public import Mettapedia.Logic.TierZero.Adequacy.RhoPres

/-!
# The rho calculus in the kernel: the encoding and the framework's term functions

The encoding `procT` of `RhoPres` is injective, and on sealed processes the framework's side
conditions compute the paper's substitution:

* `procT_inj`, and the inversions `procT_eq_parT` …: an encoded parallel composition, output,
  input or drop is the encoding of one; `IsProc`, `IsName`: the image of the encoding;
* `instantiateAt_procT`: opening at a closed value is `openPr`, the paper's de Bruijn opening;
* `sealed_supported`: a sealed process is locally closed below its depth;
* `binderIndex_sealed`: on a sealed name the paper's whole-name binder test is syntactic: a sealed
  name denotes the binder `i` exactly when it is the bound name `i`;
* `substAt_openPr`: replacing `(rho:drop rho:hole)` by `Q` and `rho:hole` by `@Q` in a sealed body
  opened at the marker is the paper's `substitute`; `subst_fires`: the rule `rho:subst` computes
  it, and `subst_value`: whatever it computes on a sealed body is it.

Negative example (`Controls.alias_differs`): on the unsealed body `*(@*y)` the syntactic
replacement leaves `*@Q`, while the paper's whole-name test runs `Q`.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.Rho

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings
open Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.GSLT.Contracts.PaperRho

/-! ## Shapes -/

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

theorem idx_ne_ex (i : ℕ) (ts : List Tm) : (.idx i : Tm) ≠ ex ts := by simp [ex]

theorem sym_ne_ex (s : String) (ts : List Tm) : sym s ≠ ex ts := by simp [sym, ex]

theorem idx_ne_sym (i : ℕ) (s : String) : (.idx i : Tm) ≠ sym s := by simp [sym]

theorem bnd_inj {a b a' b' : Tm} : bnd a b = bnd a' b' ↔ a = a' ∧ b = b' := by simp [bnd]

theorem ex_ne_bnd (ts : List Tm) (a b : Tm) : ex ts ≠ bnd a b := by simp [ex, bnd]

/-! ## The encoding is injective -/

theorem nameT_ne_parT (x : Name) (p q : Tm) : nameT x ≠ parT p q := by
  cases x <;> simp [nameT, parT, quoteT, ex_inj, sym_inj, idx_ne_ex]

theorem nameT_ne_holeT (x : Name) : nameT x ≠ holeT := by
  cases x <;> simp [nameT, holeT, quoteT, idx_ne_sym, (sym_ne_ex _ _).symm]

theorem procT_ne_holeT (p : Process) : procT p ≠ holeT := by
  cases p <;> simp [procT, holeT, nilT, parT, sendT, recvT, dropT, sym_inj, (sym_ne_ex _ _).symm]

theorem procT_ne_idx (p : Process) (i : ℕ) : procT p ≠ .idx i := by
  cases p <;> simp [procT, nilT, parT, sendT, recvT, dropT, sym, ex]

mutual

theorem nameT_inj : ∀ {x y : Name}, nameT x = nameT y → x = y
  | .bound i, .bound j, h => by simpa [nameT] using h
  | .bound i, .quote q, h => by simp [nameT, quoteT, idx_ne_ex] at h
  | .quote p, .bound j, h => by simp [nameT, quoteT, (idx_ne_ex _ _).symm] at h
  | .quote p, .quote q, h => by
      simp only [nameT, quoteT, ex_inj, List.cons.injEq, true_and, and_true] at h
      rw [procT_inj h]

theorem procT_inj : ∀ {p q : Process}, procT p = procT q → p = q
  | .zero, .zero, _ => rfl
  | .par a b, .par a' b', h => by
      simp only [procT, parT, ex_inj, List.cons.injEq, true_and, and_true] at h
      rw [procT_inj h.1, procT_inj h.2]
  | .send x a, .send x' a', h => by
      simp only [procT, sendT, ex_inj, List.cons.injEq, true_and, and_true] at h
      rw [nameT_inj h.1, procT_inj h.2]
  | .receive x a, .receive x' a', h => by
      simp only [procT, recvT, absT, ex_inj, List.cons.injEq, true_and, and_true, bnd_inj] at h
      rw [nameT_inj h.1, procT_inj h.2]
  | .drop x, .drop x', h => by
      simp only [procT, dropT, ex_inj, List.cons.injEq, true_and, and_true] at h
      rw [nameT_inj h]
  | .zero, .par _ _, h | .zero, .send _ _, h | .zero, .receive _ _, h | .zero, .drop _, h
  | .par _ _, .zero, h | .send _ _, .zero, h | .receive _ _, .zero, h | .drop _, .zero, h => by
      simp [procT, nilT, parT, sendT, recvT, dropT, sym_ne_ex, (sym_ne_ex _ _).symm] at h
  | .par _ _, .send _ _, h | .par _ _, .receive _ _, h | .par _ _, .drop _, h
  | .send _ _, .par _ _, h | .send _ _, .receive _ _, h | .send _ _, .drop _, h
  | .receive _ _, .par _ _, h | .receive _ _, .send _ _, h | .receive _ _, .drop _, h
  | .drop _, .par _ _, h | .drop _, .send _ _, h | .drop _, .receive _ _, h => by
      simp [procT, parT, sendT, recvT, dropT, ex_inj, sym_inj] at h

end

/-! ## Inversions: the image of the encoding -/

theorem procT_eq_nilT {p : Process} : procT p = nilT ↔ p = .zero := by
  constructor
  · intro h
    cases p <;> simp_all [procT, nilT, parT, sendT, recvT, dropT, (sym_ne_ex _ _).symm]
  · rintro rfl; rfl

theorem procT_eq_parT {p : Process} {X Y : Tm} :
    procT p = parT X Y ↔ ∃ a b, p = .par a b ∧ X = procT a ∧ Y = procT b := by
  constructor
  · intro h
    cases p with
    | par a b =>
        simp only [procT, parT, ex_inj, List.cons.injEq, true_and, and_true] at h
        exact ⟨a, b, rfl, h.1.symm, h.2.symm⟩
    | _ => simp [procT, nilT, parT, sendT, recvT, dropT, sym_ne_ex, ex_inj, sym_inj] at h
  · rintro ⟨a, b, rfl, rfl, rfl⟩; rfl

theorem procT_eq_sendT {p : Process} {X Y : Tm} :
    procT p = sendT X Y ↔ ∃ x a, p = .send x a ∧ X = nameT x ∧ Y = procT a := by
  constructor
  · intro h
    cases p with
    | send x a =>
        simp only [procT, sendT, ex_inj, List.cons.injEq, true_and, and_true] at h
        exact ⟨x, a, rfl, h.1.symm, h.2.symm⟩
    | _ => simp [procT, nilT, parT, sendT, recvT, dropT, sym_ne_ex, ex_inj, sym_inj] at h
  · rintro ⟨x, a, rfl, rfl, rfl⟩; rfl

theorem procT_eq_recvT {p : Process} {X B : Tm} :
    procT p = recvT X B ↔ ∃ x b, p = .receive x b ∧ X = nameT x ∧ B = procT b := by
  constructor
  · intro h
    cases p with
    | receive x b =>
        simp only [procT, recvT, absT, ex_inj, List.cons.injEq, true_and, and_true, bnd_inj] at h
        exact ⟨x, b, rfl, h.1.symm, h.2.symm⟩
    | _ => simp [procT, nilT, parT, sendT, recvT, dropT, sym_ne_ex, ex_inj, sym_inj] at h
  · rintro ⟨x, b, rfl, rfl, rfl⟩; rfl

theorem procT_eq_dropT {p : Process} {X : Tm} :
    procT p = dropT X ↔ ∃ x, p = .drop x ∧ X = nameT x := by
  constructor
  · intro h
    cases p with
    | drop x =>
        simp only [procT, dropT, ex_inj, List.cons.injEq, true_and, and_true] at h
        exact ⟨x, rfl, h.symm⟩
    | _ => simp [procT, nilT, parT, sendT, recvT, dropT, sym_ne_ex, ex_inj, sym_inj] at h
  · rintro ⟨x, rfl, rfl⟩; rfl

theorem nameT_eq_quoteT {x : Name} {P : Tm} :
    nameT x = quoteT P ↔ ∃ c, x = .quote c ∧ P = procT c := by
  constructor
  · intro h
    cases x with
    | bound i => simp [nameT, quoteT, idx_ne_ex] at h
    | quote c =>
        simp only [nameT, quoteT, ex_inj, List.cons.injEq, true_and, and_true] at h
        exact ⟨c, rfl, h.symm⟩
  · rintro ⟨c, rfl, rfl⟩; rfl

/-- A term is the encoding of a process. -/
def IsProc (t : Tm) : Prop := ∃ p, t = procT p

/-- A term is the encoding of a name. -/
def IsName (t : Tm) : Prop := ∃ x, t = nameT x

theorem isProc_nilT : IsProc nilT := ⟨.zero, rfl⟩

theorem isProc_parT {X Y : Tm} : IsProc (parT X Y) ↔ IsProc X ∧ IsProc Y := by
  constructor
  · rintro ⟨p, h⟩
    obtain ⟨a, b, -, rfl, rfl⟩ := procT_eq_parT.mp h.symm
    exact ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
  · rintro ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    exact ⟨.par a b, rfl⟩

theorem isProc_sendT {X Y : Tm} : IsProc (sendT X Y) ↔ IsName X ∧ IsProc Y := by
  constructor
  · rintro ⟨p, h⟩
    obtain ⟨x, a, -, rfl, rfl⟩ := procT_eq_sendT.mp h.symm
    exact ⟨⟨x, rfl⟩, ⟨a, rfl⟩⟩
  · rintro ⟨⟨x, rfl⟩, ⟨a, rfl⟩⟩
    exact ⟨.send x a, rfl⟩

theorem isProc_recvT {X B : Tm} : IsProc (recvT X B) ↔ IsName X ∧ IsProc B := by
  constructor
  · rintro ⟨p, h⟩
    obtain ⟨x, b, -, rfl, rfl⟩ := procT_eq_recvT.mp h.symm
    exact ⟨⟨x, rfl⟩, ⟨b, rfl⟩⟩
  · rintro ⟨⟨x, rfl⟩, ⟨b, rfl⟩⟩
    exact ⟨.receive x b, rfl⟩

theorem isProc_dropT {X : Tm} : IsProc (dropT X) ↔ IsName X := by
  constructor
  · rintro ⟨p, h⟩
    obtain ⟨x, -, rfl⟩ := procT_eq_dropT.mp h.symm
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨.drop x, rfl⟩

theorem isName_quoteT {P : Tm} : IsName (quoteT P) ↔ IsProc P := by
  constructor
  · rintro ⟨x, h⟩
    obtain ⟨c, -, rfl⟩ := nameT_eq_quoteT.mp h.symm
    exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩
    exact ⟨.quote c, rfl⟩

/-! ## Sealed terms are locally closed -/

mutual

theorem sealedN_supported : ∀ {d : ℕ} {x : Name}, sealedN d x = true → Term.supportedAt d (nameT x) = true
  | d, .bound i, h => by simpa [sealedN, nameT, Term.supportedAt] using h
  | d, .quote p, h => by
      have h0 : Term.supportedAt 0 (procT p) = true := sealedP_supported (by simpa [sealedN] using h)
      have hd := Term.supportedAt_mono 0 d (Nat.zero_le d) _ h0
      simpa [nameT, quoteT, ex, flds, sym, Term.supportedAt, Term.Fields.supportedAt] using hd

theorem sealedP_supported : ∀ {d : ℕ} {p : Process}, sealedP d p = true → Term.supportedAt d (procT p) = true
  | _, .zero, _ => rfl
  | d, .par a b, h => by
      simp only [sealedP, Bool.and_eq_true] at h
      have ha := sealedP_supported h.1
      have hb := sealedP_supported h.2
      simp [procT, parT, ex, flds, sym, Term.supportedAt, Term.Fields.supportedAt, ha, hb]
  | d, .send x a, h => by
      simp only [sealedP, Bool.and_eq_true] at h
      have hx := sealedN_supported h.1
      have ha := sealedP_supported h.2
      simp [procT, sendT, ex, flds, sym, Term.supportedAt, Term.Fields.supportedAt, hx, ha]
  | d, .receive x b, h => by
      simp only [sealedP, Bool.and_eq_true] at h
      have hx := sealedN_supported h.1
      have hb := sealedP_supported h.2
      simp [procT, recvT, absT, bnd, ex, flds, sym, Term.supportedAt, Term.Fields.supportedAt, hx, hb]
  | d, .drop x, h => by
      have hx := sealedN_supported (by simpa [sealedP] using h)
      simp [procT, dropT, ex, flds, sym, Term.supportedAt, Term.Fields.supportedAt, hx]

end


/-! ## Monotonicity of sealing -/

mutual

theorem sealedN_mono : ∀ {k d : ℕ} {x : Name}, sealedN k x = true → k ≤ d → sealedN d x = true
  | k, d, .bound i, h, le => by
      simp only [sealedN, decide_eq_true_eq] at h ⊢
      omega
  | _, _, .quote _, h, _ => by simpa [sealedN] using h

theorem sealedP_mono : ∀ {k d : ℕ} {p : Process}, sealedP k p = true → k ≤ d → sealedP d p = true
  | _, _, .zero, _, _ => rfl
  | k, d, .par a b, h, le => by
      simp only [sealedP, Bool.and_eq_true] at h ⊢
      exact ⟨sealedP_mono h.1 le, sealedP_mono h.2 le⟩
  | k, d, .send x a, h, le => by
      simp only [sealedP, Bool.and_eq_true] at h ⊢
      exact ⟨sealedN_mono h.1 le, sealedP_mono h.2 le⟩
  | k, d, .receive x b, h, le => by
      simp only [sealedP, Bool.and_eq_true] at h ⊢
      exact ⟨sealedN_mono h.1 le, sealedP_mono h.2 (Nat.succ_le_succ le)⟩
  | k, d, .drop x, h, le => by
      simp only [sealedP] at h ⊢
      exact sealedN_mono h le

end

/-! ## Sealed processes are scoped in the paper's sense -/

mutual

theorem sealedN_scoped : ∀ {d : ℕ} {x : Name}, sealedN d x = true → ScopedName d x
  | d, .bound i, h => .bound (by simpa [sealedN] using h)
  | _, .quote p, h => .literal (sealedP_scoped (by simpa [sealedN] using h))

theorem sealedP_scoped : ∀ {d : ℕ} {p : Process}, sealedP d p = true → ScopedProcess d p
  | _, .zero, _ => .zero
  | d, .par a b, h => by
      simp only [sealedP, Bool.and_eq_true] at h
      exact .par (sealedP_scoped h.1) (sealedP_scoped h.2)
  | d, .send x a, h => by
      simp only [sealedP, Bool.and_eq_true] at h
      exact .send (sealedN_scoped h.1) (sealedP_scoped h.2)
  | d, .receive x b, h => by
      simp only [sealedP, Bool.and_eq_true] at h
      exact .receive (sealedN_scoped h.1) (sealedP_scoped h.2)
  | d, .drop x, h => .drop (sealedN_scoped (by simpa [sealedP] using h))

end

/-! ## The whole-name binder test on sealed names -/

theorem combine_single {a b : BinderView} {i : Option ℕ} (h : a.combine b = .singleDrop i) :
    (a = .empty ∧ b = .singleDrop i) ∨ (a = .singleDrop i ∧ b = .empty) := by
  cases a <;> cases b <;> simp_all [BinderView.combine]

mutual

/-- **On a sealed name the binder test is syntactic.** -/
theorem binderIndex_sealed : ∀ {k : ℕ} {x : Name} {i : ℕ}, sealedN k x = true →
    binderIndex x = some i → x = .bound i ∧ i < k
  | k, .bound j, i, h, e => by
      simp only [binderIndex, Option.some.injEq] at e
      subst e
      exact ⟨rfl, by simpa [sealedN] using h⟩
  | k, .quote c, i, h, e => by
      have hc : sealedP 0 c = true := by simpa [sealedN] using h
      rw [binderIndex] at e
      cases hv : binderView c with
      | singleDrop idx =>
          rw [hv] at e
          change idx = some i at e
          subst e
          exact absurd (binderView_sealed hc hv) (Nat.not_lt_zero _)
      | empty => rw [hv] at e; cases e
      | other => rw [hv] at e; cases e

theorem binderView_sealed : ∀ {k : ℕ} {c : Process} {i : ℕ}, sealedP k c = true →
    binderView c = .singleDrop (some i) → i < k
  | _, .zero, _, _, e => by simp [binderView] at e
  | k, .par a b, i, h, e => by
      simp only [sealedP, Bool.and_eq_true] at h
      rw [binderView] at e
      rcases combine_single e with ⟨-, hb⟩ | ⟨ha, -⟩
      · exact binderView_sealed h.2 hb
      · exact binderView_sealed h.1 ha
  | _, .send _ _, _, _, e => by simp [binderView] at e
  | _, .receive _ _, _, _, e => by simp [binderView] at e
  | k, .drop x, i, h, e => by
      rw [binderView] at e
      simp only [BinderView.singleDrop.injEq] at e
      exact (binderIndex_sealed (by simpa [sealedP] using h) e).2

end

theorem bindName_bound_self (q : Process) (d : ℕ) : bindName q d (.bound d) = .quote q := by
  simp [bindName, binderIndex]

theorem bindName_sealed_miss {q : Process} {d : ℕ} {x : Name} (h : sealedN (d + 1) x = true)
    (ne : x ≠ .bound d) : bindName q d x = x := by
  unfold bindName
  split
  · rename_i hit
    exact absurd (binderIndex_sealed h hit).1 ne
  · rfl

/-! ## Substitution keeps sealing -/

theorem substitute_sealed {q : Process} (hq : sealedP 0 q = true) :
    ∀ (d : ℕ) (b : Process), sealedP (d + 1) b = true → sealedP d (substitute q d b) = true
  | _, .zero, _ => by simp [substitute, sealedP]
  | d, .par a b, h => by
      simp only [sealedP, Bool.and_eq_true] at h
      simp only [substitute, sealedP, Bool.and_eq_true]
      exact ⟨substitute_sealed hq d a h.1, substitute_sealed hq d b h.2⟩
  | d, .send x a, h => by
      simp only [sealedP, Bool.and_eq_true] at h
      simp only [substitute, sealedP, Bool.and_eq_true]
      exact ⟨bindName_sealed hq h.1, substitute_sealed hq d a h.2⟩
  | d, .receive x b, h => by
      simp only [sealedP, Bool.and_eq_true] at h
      simp only [substitute, sealedP, Bool.and_eq_true]
      exact ⟨bindName_sealed hq h.1, substitute_sealed hq (d + 1) b h.2⟩
  | d, .drop x, h => by
      simp only [sealedP] at h
      simp only [substitute]
      split
      · exact sealedP_mono hq (Nat.zero_le d)
      · rename_i miss
        by_cases e : x = .bound d
        · subst e; simp [binderIndex] at miss
        · have := bindName_sealed_miss (q := q) h e
          rw [← this]
          simp only [sealedP]
          exact bindName_sealed hq h
where
  bindName_sealed {q : Process} (hq : sealedP 0 q = true) {d : ℕ} {x : Name}
      (h : sealedN (d + 1) x = true) : sealedN d (bindName q d x) = true := by
    by_cases e : x = .bound d
    · subst e
      rw [bindName_bound_self]
      simpa [sealedN] using hq
    · rw [bindName_sealed_miss h e]
      cases x with
      | bound i =>
          simp only [sealedN, decide_eq_true_eq] at h ⊢
          have : i ≠ d := fun h' => e (by rw [h'])
          omega
      | quote c => simpa [sealedN] using h

/-! ## Opening -/

mutual

/-- A name of a body opened at `v`: the bound name `d` becomes `v`, names past it move down. -/
def openN (v : Tm) (d : ℕ) : Name → Tm
  | .bound i => if i < d then .idx i else if i = d then v else .idx (i - 1)
  | .quote p => quoteT (openPr v d p)

/-- A body opened at `v`, under `d` binders: the paper's de Bruijn opening, in kernel terms. -/
def openPr (v : Tm) (d : ℕ) : Process → Tm
  | .zero => nilT
  | .par p q => parT (openPr v d p) (openPr v d q)
  | .send x p => sendT (openN v d x) (openPr v d p)
  | .receive x p => recvT (openN v d x) (openPr v (d + 1) p)
  | .drop x => dropT (openN v d x)

end

theorem instantiateFields_flds (d : ℕ) (v : Tm) (ts : List Tm) :
    Term.Fields.instantiateAt d v (flds ts) = flds (ts.map (Term.instantiateAt d v)) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [flds, Term.Fields.instantiateAt, List.map_cons, Nat.add_zero, ih]

theorem instantiate_ex (d : ℕ) (v : Tm) (ts : List Tm) :
    Term.instantiateAt d v (ex ts) = ex (ts.map (Term.instantiateAt d v)) := by
  simp only [ex, Term.instantiateAt, instantiateFields_flds]

theorem instantiate_sym (d : ℕ) (v : Tm) (s : String) : Term.instantiateAt d v (sym s) = sym s := rfl

theorem instantiate_bnd (d : ℕ) (v a b : Tm) :
    Term.instantiateAt d v (bnd a b) = bnd (Term.instantiateAt d v a) (Term.instantiateAt (d + 1) v b) := by
  simp [bnd, Term.instantiateAt, Term.Fields.instantiateAt]

mutual

theorem instantiateAt_nameT {v : Tm} (hv : Term.supportedAt 0 v = true) :
    ∀ (d : ℕ) (x : Name), Term.instantiateAt d v (nameT x) = openN v d x
  | d, .bound i => by
      simp only [nameT, openN, Term.instantiateAt]
      split_ifs <;> simp_all [Term.lift_of_supported 0 d v hv]
  | d, .quote p => by
      simp [nameT, openN, quoteT, instantiate_ex, instantiate_sym, instantiateAt_procT hv d p]

theorem instantiateAt_procT {v : Tm} (hv : Term.supportedAt 0 v = true) :
    ∀ (d : ℕ) (p : Process), Term.instantiateAt d v (procT p) = openPr v d p
  | d, .zero => rfl
  | d, .par a b => by
      simp [procT, openPr, parT, instantiate_ex, instantiate_sym, instantiateAt_procT hv d a,
        instantiateAt_procT hv d b]
  | d, .send x a => by
      simp [procT, openPr, sendT, instantiate_ex, instantiate_sym, instantiateAt_nameT hv d x,
        instantiateAt_procT hv d a]
  | d, .receive x b => by
      simp [procT, openPr, recvT, absT, instantiate_ex, instantiate_sym, instantiate_bnd,
        instantiateAt_nameT hv d x, instantiateAt_procT hv (d + 1) b]
  | d, .drop x => by
      simp [procT, openPr, dropT, instantiate_ex, instantiate_sym, instantiateAt_nameT hv d x]

end

mutual

theorem openN_sealed (v : Tm) : ∀ {k d : ℕ} {x : Name}, sealedN k x = true → k ≤ d → openN v d x = nameT x
  | k, d, .bound i, h, le => by
      simp only [sealedN, decide_eq_true_eq] at h
      simp [openN, nameT, show i < d by omega]
  | _, d, .quote c, h, _ => by
      simp [openN, nameT, openPr_sealed v (by simpa [sealedN] using h) (Nat.zero_le d)]

theorem openPr_sealed (v : Tm) : ∀ {k d : ℕ} {p : Process}, sealedP k p = true → k ≤ d → openPr v d p = procT p
  | _, _, .zero, _, _ => rfl
  | k, d, .par a b, h, le => by
      simp only [sealedP, Bool.and_eq_true] at h
      simp [openPr, procT, openPr_sealed v h.1 le, openPr_sealed v h.2 le]
  | k, d, .send x a, h, le => by
      simp only [sealedP, Bool.and_eq_true] at h
      simp [openPr, procT, openN_sealed v h.1 le, openPr_sealed v h.2 le]
  | k, d, .receive x b, h, le => by
      simp only [sealedP, Bool.and_eq_true] at h
      simp [openPr, procT, openN_sealed v h.1 le, openPr_sealed v h.2 (Nat.succ_le_succ le)]
  | k, d, .drop x, h, le => by
      simp only [sealedP] at h
      simp [openPr, procT, openN_sealed v h le]

end

/-! ## The marker does not occur in an encoding -/

theorem holeT_closed : Term.supportedAt 0 holeT = true := rfl

theorem occursFields_flds (x : Tm) (d : ℕ) (ts : List Tm) :
    occursFields x d (flds ts) = ts.any (occursAt x d) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [flds, occursFields, Nat.add_zero, ih, List.any_cons]

theorem occurs_hole_ex (d : ℕ) (ts : List Tm) (ne : holeT ≠ ex ts) :
    occursAt holeT d (ex ts) = ts.any (occursAt holeT d) := by
  have lifted : Term.lift 0 d holeT = holeT := rfl
  simp only [ex] at ne ⊢
  simp only [occursAt, lifted, ne, decide_false, Bool.false_or, occursFields_flds]

theorem occurs_hole_sym (d : ℕ) (s : String) (ne : s ≠ "rho:hole") : occursAt holeT d (sym s) = false := by
  have lifted : Term.lift 0 d holeT = holeT := rfl
  have ne' : ¬ (holeT = sym s) := by simp [holeT, sym_inj]; exact fun h => ne h.symm
  simp only [sym] at ne' ⊢
  simp [occursAt, lifted, ne', occursFields]

mutual

theorem occurs_hole_nameT : ∀ (d : ℕ) (x : Name), occursAt holeT d (nameT x) = false
  | d, .bound i => by
      have lifted : Term.lift 0 d holeT = holeT := rfl
      simp only [nameT, occursAt, lifted]
      simp [holeT, sym]
  | d, .quote p => by
      rw [nameT, quoteT, occurs_hole_ex d _ (by simp [holeT, sym_ne_ex])]
      simp [occurs_hole_sym, occurs_hole_procT d p]

theorem occurs_hole_procT : ∀ (d : ℕ) (p : Process), occursAt holeT d (procT p) = false
  | d, .zero => by simp [procT, nilT, occurs_hole_sym]
  | d, .par a b => by
      rw [procT, parT, occurs_hole_ex d _ (by simp [holeT, sym_ne_ex])]
      simp [occurs_hole_sym, occurs_hole_procT d a, occurs_hole_procT d b]
  | d, .send x a => by
      rw [procT, sendT, occurs_hole_ex d _ (by simp [holeT, sym_ne_ex])]
      simp [occurs_hole_sym, occurs_hole_nameT d x, occurs_hole_procT d a]
  | d, .receive x b => by
      rw [procT, recvT, occurs_hole_ex d _ (by simp [holeT, sym_ne_ex])]
      have lifted : Term.lift 0 d holeT = holeT := rfl
      have neb : ¬ (holeT = absT (procT b)) := by simp [holeT, absT, sym, bnd]
      simp only [absT, bnd] at neb
      simp [occurs_hole_sym, occurs_hole_nameT d x, absT, bnd, occursAt, occursFields, lifted, neb,
        occurs_hole_procT (d + 1) b]
  | d, .drop x => by
      rw [procT, dropT, occurs_hole_ex d _ (by simp [holeT, sym_ne_ex])]
      simp [occurs_hole_sym, occurs_hole_nameT d x]

end

theorem absent_hole_procT (p : Process) : absentOk holeT (procT p) = true := by
  simp [absentOk, occursIn, occurs_hole_procT]

/-! ## The COMM substitution -/

/-- The pairs of the COMM substitution at a received process `Q`. -/
def commPairs (Q : Tm) : List (Tm × Tm) := [(dropT holeT, Q), (holeT, quoteT Q)]

/-- `(((rho:drop rho:hole) Q) (rho:hole (rho:quote Q)))`. -/
def commPairsT (Q : Tm) : Tm := ex [ex [dropT holeT, Q], ex [holeT, quoteT Q]]

theorem decodePairs_commPairsT (Q : Tm) : decodePairs (commPairsT Q) = some (commPairs Q) := by
  simp [decodePairs, commPairsT, ex, flds, fieldsToList, pairOf, commPairs]

theorem dropT_hole_closed : Term.supportedAt 0 (dropT holeT) = true := rfl

theorem pairsClosed_commPairs {Q : Tm} (hQ : Term.supportedAt 0 Q = true) :
    pairsClosed (commPairs Q) = true := by
  simp [pairsClosed, commPairs, dropT_hole_closed, holeT_closed, hQ, quoteT, ex, flds, sym,
    Term.supportedAt, Term.Fields.supportedAt]

theorem lookup_commPairs {Q : Tm} (hQ : Term.supportedAt 0 Q = true) (d : ℕ) (t : Tm) :
    lookupAt (commPairs Q) d t =
      if t = dropT holeT then some Q else if t = holeT then some (quoteT Q) else none := by
  have l1 : Term.lift 0 d (dropT holeT) = dropT holeT := Term.lift_of_supported 0 d _ rfl
  have l2 : Term.lift 0 d holeT = holeT := rfl
  have l3 : Term.lift 0 d Q = Q := Term.lift_of_supported 0 d _ hQ
  have hq : Term.supportedAt 0 (quoteT Q) = true := by
    simp [quoteT, ex, flds, sym, Term.supportedAt, Term.Fields.supportedAt, hQ]
  have l4 : Term.lift 0 d (quoteT Q) = quoteT Q := Term.lift_of_supported 0 d _ hq
  have dh : dropT holeT ≠ holeT := by simp [dropT, holeT, (sym_ne_ex _ _).symm]
  simp only [lookupAt, commPairs, List.find?_cons, List.find?_nil, l1, l2]
  by_cases e1 : t = dropT holeT
  · subst e1; simp [l3]
  · by_cases e2 : t = holeT
    · subst e2
      have nd : decide (dropT holeT = holeT) = false := decide_eq_false dh
      simp [nd, l4, e1]
    · simp [e1, e2, Ne.symm e1, Ne.symm e2]

theorem substFields_flds (s : List (Tm × Tm)) (d : ℕ) (ts : List Tm) :
    substFields s d (flds ts) = flds (ts.map (substAt s d)) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [flds, substFields, Nat.add_zero, List.map_cons, ih]

theorem subst_ex {Q : Tm} (hQ : Term.supportedAt 0 Q = true) (d : ℕ) (ts : List Tm)
    (n1 : ex ts ≠ dropT holeT) (n2 : ex ts ≠ holeT) :
    substAt (commPairs Q) d (ex ts) = ex (ts.map (substAt (commPairs Q) d)) := by
  have hl := lookup_commPairs hQ d (ex ts)
  rw [ite_eq_right n1, ite_eq_right n2] at hl
  simp only [ex] at hl n1 n2 ⊢
  simp only [substAt, hl, substFields_flds]

theorem subst_sym {Q : Tm} (hQ : Term.supportedAt 0 Q = true) (d : ℕ) (s : String) (ne : s ≠ "rho:hole") :
    substAt (commPairs Q) d (sym s) = sym s := by
  have hl := lookup_commPairs hQ d (sym s)
  rw [ite_eq_right (by simp [dropT, sym_ne_ex]), ite_eq_right (by simp [holeT, sym_inj, ne])] at hl
  simp only [sym] at hl ⊢
  simp only [substAt, hl, substFields]

theorem subst_bnd {Q : Tm} (hQ : Term.supportedAt 0 Q = true) (d : ℕ) (a b : Tm) :
    substAt (commPairs Q) d (bnd a b) = bnd (substAt (commPairs Q) d a) (substAt (commPairs Q) (d + 1) b) := by
  have hl := lookup_commPairs hQ d (bnd a b)
  rw [ite_eq_right (by simp [dropT, (ex_ne_bnd _ _ _).symm]), ite_eq_right (by simp [holeT, bnd, sym])] at hl
  simp only [bnd] at hl ⊢
  simp [substAt, hl, substFields]

theorem subst_idx {Q : Tm} (hQ : Term.supportedAt 0 Q = true) (d i : ℕ) :
    substAt (commPairs Q) d (.idx i) = .idx i := by
  have hl := lookup_commPairs hQ d (.idx i)
  rw [ite_eq_right (by simp [dropT, idx_ne_ex]), ite_eq_right (by simp [holeT, idx_ne_sym])] at hl
  simp [substAt, hl]

theorem nameT_ne_dropT (x : Name) (y : Tm) : nameT x ≠ dropT y := by
  cases x <;> simp [nameT, quoteT, dropT, idx_ne_ex, ex_inj, sym_inj]

theorem procT_ne_dropT_hole (p : Process) : procT p ≠ dropT holeT := by
  intro h
  obtain ⟨x, -, e⟩ := procT_eq_dropT.mp h
  exact nameT_ne_holeT x e.symm

mutual

/-- The substitution leaves an encoding alone: no encoding contains the marker. -/
theorem subst_nameT {Q : Tm} (hQ : Term.supportedAt 0 Q = true) :
    ∀ (d : ℕ) (x : Name), substAt (commPairs Q) d (nameT x) = nameT x
  | d, .bound i => subst_idx hQ d i
  | d, .quote p => by
      rw [nameT, quoteT, subst_ex hQ d _ (by simp [dropT, ex_inj, sym_inj]) (by simp [holeT, (sym_ne_ex _ _).symm])]
      simp [subst_sym hQ d "rho:quote" (by decide), subst_procT hQ d p]

theorem subst_procT {Q : Tm} (hQ : Term.supportedAt 0 Q = true) :
    ∀ (d : ℕ) (p : Process), substAt (commPairs Q) d (procT p) = procT p
  | d, .zero => subst_sym hQ d "rho:nil" (by decide)
  | d, .par a b => by
      rw [procT, parT, subst_ex hQ d _ (by simp [dropT, ex_inj, sym_inj]) (by simp [holeT, (sym_ne_ex _ _).symm])]
      simp [subst_sym hQ d "rho:par" (by decide), subst_procT hQ d a, subst_procT hQ d b]
  | d, .send x a => by
      rw [procT, sendT, subst_ex hQ d _ (by simp [dropT, ex_inj, sym_inj]) (by simp [holeT, (sym_ne_ex _ _).symm])]
      simp [subst_sym hQ d "rho:send" (by decide), subst_nameT hQ d x, subst_procT hQ d a]
  | d, .receive x b => by
      rw [procT, recvT, subst_ex hQ d _ (by simp [dropT, ex_inj, sym_inj]) (by simp [holeT, (sym_ne_ex _ _).symm])]
      simp [subst_sym hQ d "rho:recv" (by decide), subst_sym hQ d "rho:name" (by decide), subst_nameT hQ d x,
        absT, subst_bnd hQ, subst_procT hQ (d + 1) b]
  | d, .drop x => by
      rw [procT, dropT, subst_ex hQ d _ (by simp [dropT, ex_inj, nameT_ne_holeT x]) (by simp [holeT, (sym_ne_ex _ _).symm])]
      simp [subst_sym hQ d "rho:drop" (by decide), subst_nameT hQ d x]

end

mutual

theorem subst_openN {q : Process} (hq : sealedP 0 q = true) :
    ∀ (e d : ℕ) (x : Name), sealedN (d + 1) x = true →
      substAt (commPairs (procT q)) e (openN holeT d x) = nameT (bindName q d x)
  | e, d, .bound i, h => by
      have hQ := sealedP_supported hq
      simp only [sealedN, decide_eq_true_eq] at h
      by_cases lt : i < d
      · have ne : (Name.bound i) ≠ .bound d := by simp; omega
        rw [bindName_sealed_miss (by simpa [sealedN] using h) ne]
        simp [openN, lt, subst_idx hQ, nameT]
      · have eq : i = d := by omega
        subst eq
        rw [bindName_bound_self]
        have hl := lookup_commPairs hQ e holeT
        rw [ite_eq_right (by simp [dropT, holeT, sym_ne_ex]), ite_eq_left rfl] at hl
        simp only [openN, lt_irrefl, ↓reduceIte, nameT]
        simp only [holeT, sym] at hl ⊢
        simp [substAt, hl]
  | e, d, .quote c, h => by
      have hQ := sealedP_supported hq
      have hc : sealedP 0 c = true := by simpa [sealedN] using h
      have miss : bindName q d (.quote c) = .quote c :=
        bindName_sealed_miss (by simpa [sealedN] using hc) (by simp)
      rw [miss, openN, openPr_sealed holeT hc (Nat.zero_le d)]
      exact subst_nameT hQ e (.quote c)

theorem subst_openPr {q : Process} (hq : sealedP 0 q = true) :
    ∀ (e d : ℕ) (b : Process), sealedP (d + 1) b = true →
      substAt (commPairs (procT q)) e (openPr holeT d b) = procT (substitute q d b)
  | e, d, .zero, _ => by
      have hQ := sealedP_supported hq
      simp [openPr, substitute, procT, nilT, subst_sym hQ e "rho:nil" (by decide)]
  | e, d, .par a b, h => by
      have hQ := sealedP_supported hq
      simp only [sealedP, Bool.and_eq_true] at h
      rw [openPr, parT, subst_ex hQ e _ (by simp [dropT, ex_inj, sym_inj]) (by simp [holeT, (sym_ne_ex _ _).symm])]
      simp [subst_sym hQ e "rho:par" (by decide), subst_openPr hq e d a h.1, subst_openPr hq e d b h.2,
        substitute, procT, parT]
  | e, d, .send x a, h => by
      have hQ := sealedP_supported hq
      simp only [sealedP, Bool.and_eq_true] at h
      rw [openPr, sendT, subst_ex hQ e _ (by simp [dropT, ex_inj, sym_inj]) (by simp [holeT, (sym_ne_ex _ _).symm])]
      simp [subst_sym hQ e "rho:send" (by decide), subst_openN hq e d x h.1, subst_openPr hq e d a h.2,
        substitute, procT, sendT]
  | e, d, .receive x b, h => by
      have hQ := sealedP_supported hq
      simp only [sealedP, Bool.and_eq_true] at h
      rw [openPr, recvT, subst_ex hQ e _ (by simp [dropT, ex_inj, sym_inj]) (by simp [holeT, (sym_ne_ex _ _).symm])]
      simp [subst_sym hQ e "rho:recv" (by decide), subst_sym hQ e "rho:name" (by decide),
        subst_openN hq e d x h.1, absT, subst_bnd hQ,
        subst_openPr hq (e + 1) (d + 1) b h.2, substitute, procT, recvT]
  | e, d, .drop x, h => by
      have hQ := sealedP_supported hq
      have hx : sealedN (d + 1) x = true := by simpa [sealedP] using h
      by_cases hit : x = .bound d
      · subst hit
        have hl := lookup_commPairs hQ e (dropT holeT)
        rw [ite_eq_left rfl] at hl
        have o : openPr holeT d (.drop (.bound d)) = dropT holeT := by simp [openPr, openN]
        rw [o]
        simp only [substitute, binderIndex, ↓reduceIte]
        simp only [dropT, ex] at hl ⊢
        simp [substAt, hl]
      · have nb : openN holeT d x ≠ holeT := by
          cases x with
          | bound i =>
              simp only [sealedN, decide_eq_true_eq] at hx
              have : i ≠ d := fun h' => hit (by rw [h'])
              simp [openN, show i < d by omega, holeT, idx_ne_sym]
          | quote c =>
              simp [openN, quoteT, holeT, (sym_ne_ex _ _).symm]
        rw [openPr, dropT, subst_ex hQ e _ (by simp [dropT, ex_inj, nb]) (by simp [holeT, (sym_ne_ex _ _).symm])]
        have miss : binderIndex x ≠ some d := fun hb => hit (binderIndex_sealed hx hb).1
        simp only [substitute, miss, ↓reduceIte]
        have nm := subst_openN hq e d x hx
        rw [bindName_sealed_miss hx hit] at nm
        simp [subst_sym hQ e "rho:drop" (by decide), nm, procT, dropT]

end

/-- **The rule `rho:subst` fires on a sealed body and a sealed closed payload**, and computes the
paper's substitution. -/
theorem subst_fires {q b : Process} (hq : sealedP 0 q = true) (hb : sealedP 1 b = true) :
    absentOk holeT (procT b) = true ∧
      openVal (procT b) holeT = some (openPr holeT 0 b) ∧
      substVal (commPairsT (procT q)) (openPr holeT 0 b) = some (procT (substitute q 0 b)) := by
  have hQ := sealedP_supported hq
  have hB := sealedP_supported hb
  have opened : openT (procT b) holeT = openPr holeT 0 b := instantiateAt_procT holeT_closed 0 b
  have closedOpen : Term.supportedAt 0 (openPr holeT 0 b) = true := by
    rw [← opened]
    exact Term.supportedAt_instantiate_outermost 0 holeT (procT b) holeT_closed hB
  refine ⟨absent_hole_procT b, ?_, ?_⟩
  · simp [openVal, hB, holeT_closed, opened]
  · simp only [substVal, decodePairs_commPairsT, pairsClosed_commPairs hQ, closedOpen, Bool.and_self,
      ↓reduceIte, Option.some.injEq]
    exact subst_openPr hq 0 0 b hb

/-- **Whatever `rho:subst` computes on a sealed body is the paper's substitution.** -/
theorem subst_value {q b : Process} (hq : sealedP 0 q = true) (hb : sealedP 1 b = true) {b₁ r : Tm}
    (ho : openVal (procT b) holeT = some b₁) (hs : substVal (commPairsT (procT q)) b₁ = some r) :
    r = procT (substitute q 0 b) := by
  obtain ⟨-, o, s⟩ := subst_fires hq hb
  rw [o] at ho
  cases ho
  rw [s] at hs
  exact (Option.some.inj hs).symm

end Mettapedia.Logic.TierZero.Adequacy.Rho
