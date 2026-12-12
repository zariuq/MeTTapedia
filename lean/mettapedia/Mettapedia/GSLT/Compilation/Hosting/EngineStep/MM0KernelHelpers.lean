module

public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.RuleFileReader
public import Mettapedia.Languages.MM0.Kernel.SpecificationChecking
public import Mettapedia.Languages.MM0.Kernel.DerivedTheoremExtension
public import Mettapedia.Languages.MM0.Kernel.ContextExtension
import Batteries.Data.UInt

/-!
# Total Translation and Proof-System Helpers for `MM0Kernel.tcalc`

Provides the kernel-verified infrastructure connecting `TCalcSpec.Term` representations
and `TCalcSpec.Theory.SDerivable` derivations of `MM0Kernel.tcalc` to
`Mettapedia.Languages.MM0.Kernel`:

* **Injective global identifier encoding (`encTermNat`, `encTermNat_inj`)** mapping
  arbitrary `TCalcSpec.Term` sort, term, and theorem identifiers injectively into `Nat`.
* **Single total positional translation** (`toList?`, `toSortInfo`, `toRawBinder?`,
  `toRawCtx?`, `toDepSet`, `toBinder`, `toContextFrom`, `toPreterm?`, `toPreterm`,
  `toHCtx?`, `toSpecEntry?`) converting both `.mmu` proof declarations and `.mm0`
  specification declarations into `Mettapedia.Languages.MM0.Kernel` structures.
  `toSortInfo` is exact on `{tt, ff}` (`tt ↦ true`, `ff ↦ false`) and polarity-conservative
  on arbitrary terms (`pure`, `strict`, `free` default to `true`; `provable` defaults to
  `false`).
* **Side-condition bridge lemmas** linking the declarative rules' list/lookup predicates
  directly to `Context.WellFormed`, `Preterm.HasType`, `Preterm.FitsBinder`,
  `Preterm.HasVar`, `Substitution.Admissible`, `Definition.FreshDummies`,
  `Preterm.Substitutes`, and `Preterm.FreeVars` (via the Galois adjunction
  `A \ B ⊆ C ↔ A ⊆ B ∪ C` used by `fv-sub`).
* **Alpha-equivalence and injective dummy matching bridges** (`alphaBinders_sound`,
  `alphaExpr_nodum_eq`, `alphaExpr_dum_sound`), proving exact `Kernel.Context` and
  `Kernel.Preterm` equality for parameter-only items (`term`, `def` signature, `axiom`,
  `theorem`) and injective sort-preserving dummy renaming for concrete definition bodies
  (with literal `Definition.Body` equality when dummy order matches).
* **Fresh-dummy-aware theorem elimination (`derives_replaceTheorems_withDummies`)**,
  eliminating every derived theorem (both public and `local`) in favor of the base axiom
  signature while threading finite lists of non-strict, non-free dummy sorts.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EngineStep.MM0KernelHelpers

open TCalcSpec TCalcSpec.HigherOrder TCalcSpec.Theory
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.RuleFileReader
open Mettapedia.Languages.MM0.Kernel

abbrev TTerm := TCalcSpec.Term

/-! ## Elementary injective encodings (`Nat`, `Int`, `String`, `Term`) -/

/-- Triangular number `n * (n + 1) / 2`. -/
def tri (n : Nat) : Nat := n * (n + 1) / 2

theorem tri_succ (n : Nat) : tri (n + 1) = tri n + n + 1 := by
  unfold tri
  have h : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by
    induction n with
    | zero => rfl
    | succ k _ =>
        simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
        omega
  rw [h, Nat.add_mul_div_left _ _ (by omega)]
  omega

theorem tri_mono {a b : Nat} (h : a ≤ b) : tri a ≤ tri b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [tri_succ]; omega

/-- Cantor pairing function `Nat × Nat → Nat`. -/
def natPair (a b : Nat) : Nat := tri (a + b) + b

theorem natPair_inj {a₁ b₁ a₂ b₂ : Nat} (h : natPair a₁ b₁ = natPair a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  unfold natPair at h
  have hsum : a₁ + b₁ = a₂ + b₂ := by
    by_cases hlt : a₁ + b₁ < a₂ + b₂
    · have h1 : tri (a₁ + b₁ + 1) ≤ tri (a₂ + b₂) := tri_mono hlt
      rw [tri_succ] at h1
      omega
    · by_cases hgt : a₂ + b₂ < a₁ + b₁
      · have h1 : tri (a₂ + b₂ + 1) ≤ tri (a₁ + b₁) := tri_mono hgt
        rw [tri_succ] at h1
        omega
      · omega
  rw [hsum] at h
  omega

/-- Bijective encoding of integers into `Nat`. -/
def encInt : Int → Nat
  | .ofNat n => 2 * n
  | .negSucc n => 2 * n + 1

theorem encInt_inj {x y : Int} (h : encInt x = encInt y) : x = y := by
  cases x <;> cases y <;> simp only [encInt] at h ⊢ <;>
    (first | exact congrArg Int.ofNat (by omega) | exact congrArg Int.negSucc (by omega) | omega)

/-- Injective encoding of `List Nat` into `Nat`. -/
def encListNat : List Nat → Nat
  | [] => 0
  | x :: xs => natPair x (encListNat xs) + 1

theorem encListNat_inj {xs ys : List Nat} (h : encListNat xs = encListNat ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => rfl
      | cons _ _ => simp [encListNat] at h
  | cons x xs ih =>
      cases ys with
      | nil => simp [encListNat] at h
      | cons y ys =>
          simp only [encListNat, Nat.add_right_cancel_iff] at h
          have hp := natPair_inj h
          rw [hp.1, ih hp.2]

/-- Injective encoding of `String` into `Nat`. -/
def encString (s : String) : Nat :=
  encListNat (s.toList.map Char.toNat)

theorem encString_inj {s₁ s₂ : String} (h : encString s₁ = encString s₂) : s₁ = s₂ := by
  unfold encString at h
  have hl := encListNat_inj h
  have hc : s₁.toList = s₂.toList := by
    have go : ∀ (a b : List Char), a.map Char.toNat = b.map Char.toNat → a = b := by
      intro a
      induction a with
      | nil => intro b hb; cases b <;> simp_all
      | cons x xs ih =>
          intro b hb
          cases b with
          | nil => simp at hb
          | cons y ys =>
              simp only [List.map_cons, List.cons.injEq] at hb
              exact congrArg₂ List.cons (Char.ext (UInt32.ext hb.1)) (ih ys hb.2)
    exact go _ _ hl
  exact String.ext_iff.mpr hc

mutual
/-- Total injective encoding of arbitrary `TCalcSpec.Term` values into `Nat`. -/
def encTermNat : TTerm → Nat
  | .app s args => natPair 0 (natPair (encString s) (encTermListNat args))
  | .code n => natPair 1 (encInt n)
  | .str s => natPair 2 (encString s)
  | .name k => natPair 3 k
  | .var k => natPair 4 k
  | .loc k => natPair 5 k
  | .fresh k => natPair 6 k
  | .bvar k => natPair 7 k
  | .lam b => natPair 8 (encTermNat b)

/-- Companion injective encoding for lists of `TCalcSpec.Term`. -/
def encTermListNat : List TTerm → Nat
  | [] => 0
  | t :: ts => natPair (encTermNat t) (encTermListNat ts) + 1
end

mutual
theorem encTermNat_inj {t₁ t₂ : TTerm} (h : encTermNat t₁ = encTermNat t₂) : t₁ = t₂ := by
  cases t₁ <;> cases t₂ <;> simp only [encTermNat] at h
  all_goals first
    | exact absurd (natPair_inj h).1 (by decide)
    | (have hp := natPair_inj (natPair_inj h).2
       exact congrArg₂ TCalcSpec.Term.app (encString_inj hp.1) (encTermListNat_inj hp.2))
    | exact congrArg TCalcSpec.Term.code (encInt_inj (natPair_inj h).2)
    | exact congrArg TCalcSpec.Term.str (encString_inj (natPair_inj h).2)
    | exact congrArg TCalcSpec.Term.name (natPair_inj h).2
    | exact congrArg TCalcSpec.Term.var (natPair_inj h).2
    | exact congrArg TCalcSpec.Term.loc (natPair_inj h).2
    | exact congrArg TCalcSpec.Term.fresh (natPair_inj h).2
    | exact congrArg TCalcSpec.Term.bvar (natPair_inj h).2
    | exact congrArg TCalcSpec.Term.lam (encTermNat_inj (natPair_inj h).2)

theorem encTermListNat_inj {xs ys : List TTerm}
    (h : encTermListNat xs = encTermListNat ys) : xs = ys := by
  cases xs with
  | nil =>
      cases ys with
      | nil => rfl
      | cons _ _ => simp [encTermListNat] at h
  | cons x xs =>
      cases ys with
      | nil => simp [encTermListNat] at h
      | cons y ys =>
          simp only [encTermListNat, Nat.add_right_cancel_iff] at h
          have hp := natPair_inj h
          exact congrArg₂ List.cons (encTermNat_inj hp.1) (encTermListNat_inj hp.2)
end

/-- Computable decidable equality on `TTerm` witnessed by `encTermNat_inj`. -/
def decEqTTerm (a b : TTerm) : Decidable (a = b) :=
  decidable_of_iff (encTermNat a = encTermNat b) ⟨encTermNat_inj, congrArg encTermNat⟩

/-- Boolean equality on `TTerm` agreeing with propositional equality. -/
def termEqB (a b : TTerm) : Bool := decide (encTermNat a = encTermNat b)

@[simp] theorem termEqB_eq_true (a b : TTerm) : termEqB a b = true ↔ a = b := by
  simp only [termEqB, decide_eq_true_eq]
  exact ⟨encTermNat_inj, congrArg encTermNat⟩

@[simp] theorem termEqB_eq_false (a b : TTerm) : termEqB a b = false ↔ a ≠ b := by
  simp only [termEqB, decide_eq_false_iff_not]
  exact ⟨fun h heq => h (congrArg encTermNat heq), fun h heq => h (encTermNat_inj heq)⟩

@[simp] theorem termEqB_refl (a : TTerm) : termEqB a a = true :=
  (termEqB_eq_true a a).mpr rfl

/-! ## Spine lists, booleans, binders, and contexts -/

/-- Decode a `cons`/`nil` spine list. -/
def toList? : TTerm → Option (List TTerm)
  | .app "nil" [] => some []
  | .app "cons" [x, xs] => (toList? xs).map (x :: ·)
  | _ => none

/-- Encode a `List TTerm` as a `cons`/`nil` spine list. -/
def ofList : List TTerm → TTerm
  | [] => .app "nil" []
  | x :: xs => .app "cons" [x, ofList xs]

@[simp] theorem toList?_ofList (xs : List TTerm) : toList? (ofList xs) = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ofList, toList?, ih]

/-- Option `mapM` helper on `cons`. -/
theorem mapM_opt_cons_iff {α β : Type} (f : α → Option β) (x : α) (xs : List α) (ys : List β) :
    (x :: xs).mapM f = some ys ↔
      ∃ y ys', f x = some y ∧ xs.mapM f = some ys' ∧ ys = y :: ys' := by
  simp only [List.mapM_cons]
  cases hx : f x with
  | none => simp
  | some y =>
      cases hxs : xs.mapM f with
      | none => simp
      | some ys' => simp [eq_comm]

theorem mapM_opt_getElem? {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) {k : Nat} {x : α} (hk : xs[k]? = some x) :
    ∃ y, ys[k]? = some y ∧ f x = some y := by
  induction xs generalizing ys k with
  | nil => simp at hk
  | cons a rest ih =>
      obtain ⟨y, rest', hy, hrest, rfl⟩ := (mapM_opt_cons_iff f a rest ys).mp h
      cases k with
      | zero => simp at hk; subst hk; exact ⟨y, rfl, hy⟩
      | succ k' => exact ih hrest (by simpa using hk)

theorem mapM_opt_length {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => simp at h; subst h; rfl
  | cons a rest ih =>
      obtain ⟨y, rest', _, hrest, rfl⟩ := (mapM_opt_cons_iff f a rest ys).mp h
      simp [ih hrest]

theorem mapM_opt_mem_left {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) {y : β} (hy : y ∈ ys) :
    ∃ x ∈ xs, f x = some y := by
  induction xs generalizing ys with
  | nil => simp at h; subst h; cases hy
  | cons a rest ih =>
      obtain ⟨b, rest', hb, hrest, rfl⟩ := (mapM_opt_cons_iff f a rest ys).mp h
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact ⟨a, List.mem_cons_self, hb⟩
      · obtain ⟨x, hx, hfx⟩ := ih hrest hy'
        exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩

theorem ofList_of_toList? {t : TTerm} {xs : List TTerm} (h : toList? t = some xs) :
    t = ofList xs := by
  induction xs generalizing t with
  | nil =>
      cases t with
      | app s args =>
          cases args with
          | nil =>
              by_cases hs : s = "nil"
              · subst hs; rfl
              · simp [toList?, hs] at h
          | cons a r1 =>
              cases r1 with
              | nil => simp [toList?] at h
              | cons b r2 =>
                  cases r2 with
                  | nil =>
                      by_cases hs : s = "cons"
                      · subst hs; simp [toList?] at h
                      · simp [toList?, hs] at h
                  | cons _ _ => simp [toList?] at h
      | _ => simp [toList?] at h
  | cons x xs ih =>
      cases t with
      | app s args =>
          cases args with
          | nil =>
              by_cases hs : s = "nil"
              · subst hs; simp [toList?] at h
              · simp [toList?, hs] at h
          | cons a r1 =>
              cases r1 with
              | nil => simp [toList?] at h
              | cons b r2 =>
                  cases r2 with
                  | nil =>
                      by_cases hs : s = "cons"
                      · subst hs
                        simp only [toList?, Option.map_eq_some_iff, List.cons.injEq] at h
                        obtain ⟨ys, hys, rfl, rfl⟩ := h
                        simp only [ofList, ih hys]
                      · simp [toList?, hs] at h
                  | cons _ _ => simp [toList?] at h
      | _ => simp [toList?] at h

theorem toList?_inj {t1 t2 : TTerm} {xs : List TTerm}
    (h1 : toList? t1 = some xs) (h2 : toList? t2 = some xs) : t1 = t2 := by
  rw [ofList_of_toList? h1, ofList_of_toList? h2]

/-- Total, polarity-conservative sort-modifier translation.
    Exact on `{tt, ff}` (`tt ↦ true`, `ff ↦ false`); non-boolean terms default to the
    restrictive polarity (`pure/strict/free = true`, `provable = false`). -/
def toSortInfo (pure strict prov free : TTerm) : SortInfo where
  pure := !termEqB pure (.app "ff" [])
  strict := !termEqB strict (.app "ff" [])
  provable := termEqB prov (.app "tt" [])
  free := !termEqB free (.app "ff" [])

theorem toSortInfo_pure_false_iff (p s pr f : TTerm) :
    (toSortInfo p s pr f).pure = false ↔ p = .app "ff" [] := by
  simp [toSortInfo]

theorem toSortInfo_strict_false_iff (p s pr f : TTerm) :
    (toSortInfo p s pr f).strict = false ↔ s = .app "ff" [] := by
  simp [toSortInfo]

theorem toSortInfo_provable_true_iff (p s pr f : TTerm) :
    (toSortInfo p s pr f).provable = true ↔ pr = .app "tt" [] := by
  simp [toSortInfo]

theorem toSortInfo_free_false_iff (p s pr f : TTerm) :
    (toSortInfo p s pr f).free = false ↔ f = .app "ff" [] := by
  simp [toSortInfo]

/-- Decoded binder from `b-bound` or `b-reg`, preserving raw variable and sort terms. -/
inductive RawBinder where
  | bound (var sort : TTerm)
  | reg (var sort : TTerm) (deps : List TTerm)

namespace RawBinder

def name : RawBinder → TTerm
  | .bound v _ => v
  | .reg v _ _ => v

def sort : RawBinder → TTerm
  | .bound _ s => s
  | .reg _ s _ => s

def toTerm : RawBinder → TTerm
  | .bound v s => .app "b-bound" [v, s]
  | .reg v s ds => .app "b-reg" [v, s, ofList ds]

def ofTerm? : TTerm → Option RawBinder
  | .app "b-bound" [v, s] => some (.bound v s)
  | .app "b-reg" [v, s, ds] => (toList? ds).map (.reg v s)
  | _ => none

@[simp] theorem ofTerm?_toTerm (b : RawBinder) : ofTerm? b.toTerm = some b := by
  cases b <;> simp [toTerm, ofTerm?]

theorem toTerm_of_ofTerm? {t : TTerm} {b : RawBinder} (h : ofTerm? t = some b) :
    t = b.toTerm := by
  cases t with
  | app s args =>
      cases args with
      | nil => simp [ofTerm?] at h
      | cons a r1 =>
          cases r1 with
          | nil => simp [ofTerm?] at h
          | cons c r2 =>
              cases r2 with
              | nil =>
                  by_cases hs : s = "b-bound"
                  · subst hs; simp only [ofTerm?, Option.some.injEq] at h; subst h; rfl
                  · simp [ofTerm?, hs] at h
              | cons d r3 =>
                  cases r3 with
                  | nil =>
                      by_cases hs : s = "b-reg"
                      · subst hs
                        simp only [ofTerm?, Option.map_eq_some_iff] at h
                        obtain ⟨l, hl, rfl⟩ := h
                        simp [toTerm, ofList_of_toList? hl]
                      · simp [ofTerm?, hs] at h
                  | cons _ _ => simp [ofTerm?] at h
  | _ => simp [ofTerm?] at h

end RawBinder

/-- Decode a raw binder list from a `cons`/`nil` spine. -/
def toRawCtx? (t : TTerm) : Option (List RawBinder) := do
  let xs ← toList? t
  xs.mapM RawBinder.ofTerm?

/-- Encode a raw binder list as a `cons`/`nil` spine. -/
def ofRawCtx (rbs : List RawBinder) : TTerm :=
  ofList (rbs.map RawBinder.toTerm)

@[simp] theorem toRawCtx?_ofRawCtx (rbs : List RawBinder) :
    toRawCtx? (ofRawCtx rbs) = some rbs := by
  simp only [toRawCtx?, ofRawCtx, toList?_ofList]
  change (rbs.map RawBinder.toTerm).mapM RawBinder.ofTerm? = some rbs
  induction rbs with
  | nil => rfl
  | cons b bs ih =>
      rw [List.map_cons]
      exact (mapM_opt_cons_iff _ _ _ _).mpr ⟨b, bs, RawBinder.ofTerm?_toTerm b, ih, rfl⟩

theorem ofRawCtx_of_toRawCtx? {t : TTerm} {rbs : List RawBinder} (h : toRawCtx? t = some rbs) :
    t = ofRawCtx rbs := by
  unfold toRawCtx? at h
  cases hxs : toList? t with
  | none => simp [hxs] at h
  | some xs =>
      have hmap : xs.mapM RawBinder.ofTerm? = some rbs := by simpa [hxs] using h
      have heq : xs = rbs.map RawBinder.toTerm := by
        clear h hxs
        induction xs generalizing rbs with
        | nil => simp at hmap; subst hmap; rfl
        | cons x xs ih =>
            obtain ⟨b, bs, hbx, hbs, rfl⟩ := (mapM_opt_cons_iff _ _ _ _).mp hmap
            exact congrArg₂ List.cons (RawBinder.toTerm_of_ofTerm? hbx) (ih hbs)
      rw [ofList_of_toList? hxs, heq, ofRawCtx]

/-- Variable names of a raw binder list in declaration order. -/
def rawCtxNames (rbs : List RawBinder) : List TTerm :=
  rbs.map RawBinder.name

/-- Bound-variable names of a raw binder list in declaration order. -/
def rawCtxBounds : List RawBinder → List TTerm
  | [] => []
  | .bound v _ :: rest => v :: rawCtxBounds rest
  | .reg _ _ _ :: rest => rawCtxBounds rest

@[simp] theorem rawCtxNames_append (a b : List RawBinder) :
    rawCtxNames (a ++ b) = rawCtxNames a ++ rawCtxNames b :=
  List.map_append

theorem mem_rawCtxBounds_iff (rbs : List RawBinder) (v : TTerm) :
    v ∈ rawCtxBounds rbs ↔ ∃ s, .bound v s ∈ rbs := by
  induction rbs with
  | nil => simp [rawCtxBounds]
  | cons b rest ih =>
      cases b with
      | bound w s =>
          simp only [rawCtxBounds, List.mem_cons, ih]
          constructor
          · rintro (rfl | ⟨s', h'⟩)
            · exact ⟨s, .inl rfl⟩
            · exact ⟨s', .inr h'⟩
          · rintro ⟨s', h | h⟩
            · cases h; exact .inl rfl
            · exact .inr ⟨s', h⟩
      | reg w s ds =>
          simp only [rawCtxBounds, List.mem_cons, ih, reduceCtorEq, false_or]

theorem rawCtxBounds_sub_names {rbs : List RawBinder} {v : TTerm}
    (hv : v ∈ rawCtxBounds rbs) : v ∈ rawCtxNames rbs := by
  obtain ⟨s, hm⟩ := (mem_rawCtxBounds_iff rbs v).mp hv
  exact List.mem_map.mpr ⟨.bound v s, hm, rfl⟩

/-- First positional lookup of a `TTerm` in a variable-name list. -/
def idxOf? (x : TTerm) : List TTerm → Option Nat
  | [] => none
  | y :: ys => if termEqB x y then some 0 else (idxOf? x ys).map (· + 1)

theorem idxOf?_getElem? {x : TTerm} {xs : List TTerm} {i : Nat}
    (h : idxOf? x xs = some i) : xs[i]? = some x := by
  induction xs generalizing i with
  | nil => simp [idxOf?] at h
  | cons y ys ih =>
      simp only [idxOf?] at h
      split at h
      · next hxy =>
          have r := (termEqB_eq_true x y).mp hxy
          cases h; simp [r]
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨j, hj, rfl⟩ := h
        simpa using ih hj

theorem idxOf?_lt {x : TTerm} {xs : List TTerm} {i : Nat}
    (h : idxOf? x xs = some i) : i < xs.length :=
  (List.getElem?_eq_some_iff.mp (idxOf?_getElem? h)).1

theorem idxOf?_isSome_of_mem {x : TTerm} {xs : List TTerm} (h : x ∈ xs) :
    ∃ i, idxOf? x xs = some i := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
      by_cases hxy : x = y
      · subst hxy; exact ⟨0, by simp [idxOf?]⟩
      · rcases List.mem_cons.mp h with rfl | hmem
        · exact absurd rfl hxy
        · obtain ⟨j, hj⟩ := ih hmem
          exact ⟨j + 1, by simp [idxOf?, (termEqB_eq_false x y).mpr hxy, hj]⟩

theorem idxOf?_eq_some_of_nodup {x : TTerm} {xs : List TTerm} {i : Nat}
    (hnd : xs.Nodup) (hget : xs[i]? = some x) : idxOf? x xs = some i := by
  induction xs generalizing i with
  | nil => simp at hget
  | cons y ys ih =>
      rw [List.nodup_cons] at hnd
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
          subst hget; simp [idxOf?]
      | succ j =>
          simp only [List.getElem?_cons_succ] at hget
          have hmem : x ∈ ys := List.mem_of_getElem? hget
          have hne : x ≠ y := fun heq => hnd.1 (heq ▸ hmem)
          simp [idxOf?, (termEqB_eq_false x y).mpr hne, ih hnd.2 hget]

theorem idxOf?_eq_some_iff_nodup {x : TTerm} {xs : List TTerm} {i : Nat}
    (hnd : xs.Nodup) : idxOf? x xs = some i ↔ xs[i]? = some x :=
  ⟨idxOf?_getElem?, idxOf?_eq_some_of_nodup hnd⟩

theorem idxOf?_inj {x y : TTerm} {xs : List TTerm} {i : Nat}
    (hx : idxOf? x xs = some i) (hy : idxOf? y xs = some i) : x = y := by
  have h1 := idxOf?_getElem? hx
  have h2 := idxOf?_getElem? hy
  rw [h1] at h2
  exact Option.some.inj h2

theorem idxOf?_append_left {x : TTerm} {xs ys : List TTerm} {i : Nat}
    (h : idxOf? x xs = some i) : idxOf? x (xs ++ ys) = some i := by
  induction xs generalizing i with
  | nil => simp [idxOf?] at h
  | cons z zs ih =>
      simp only [List.cons_append, idxOf?] at h ⊢
      split at h
      · next hxz => simp [hxz, h]
      · next hxz =>
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨j, hj, rfl⟩ := h
          simp [hxz, ih hj]

theorem idxOf?_append_right {x : TTerm} {xs ys : List TTerm} {i : Nat}
    (hnot : x ∉ xs) (h : idxOf? x ys = some i) :
    idxOf? x (xs ++ ys) = some (xs.length + i) := by
  induction xs with
  | nil => simpa using h
  | cons z zs ih =>
      have hne : x ≠ z := fun heq => hnot (heq ▸ List.mem_cons_self)
      have hnot' : x ∉ zs := fun hm => hnot (List.mem_cons_of_mem _ hm)
      simp only [List.cons_append, idxOf?, (termEqB_eq_false x z).mpr hne,
        Bool.false_eq_true, ↓reduceIte, ih hnot', Option.map_some, List.length_cons]
      congr 1; omega

/-- Translate a raw variable-dependency list into a positional `Finset Nat`. -/
def toDepSet (names deps : List TTerm) : Finset Nat :=
  (deps.filterMap (idxOf? · names)).toFinset

theorem mem_toDepSet_iff (names deps : List TTerm) (i : Nat) :
    i ∈ toDepSet names deps ↔ ∃ v ∈ deps, idxOf? v names = some i := by
  simp [toDepSet, List.mem_toFinset, List.mem_filterMap]

theorem toDepSet_append_left {names extra deps : List TTerm}
    (hsub : ∀ v ∈ deps, v ∈ names) :
    toDepSet (names ++ extra) deps = toDepSet names deps := by
  ext i
  simp only [mem_toDepSet_iff]
  constructor
  · rintro ⟨v, hv, hi⟩
    obtain ⟨j, hj⟩ := idxOf?_isSome_of_mem (hsub v hv)
    have h1 := idxOf?_append_left (ys := extra) hj
    rw [hi] at h1
    cases h1
    exact ⟨v, hv, hj⟩
  · rintro ⟨v, hv, hi⟩
    exact ⟨v, hv, idxOf?_append_left hi⟩

theorem toDepSet_subset_of_sub {names ds1 ds2 : List TTerm}
    (hsub : ∀ v ∈ ds1, v ∈ ds2) : toDepSet names ds1 ⊆ toDepSet names ds2 := by
  intro i hi
  obtain ⟨v, hv, hidx⟩ := (mem_toDepSet_iff names ds1 i).mp hi
  exact (mem_toDepSet_iff names ds2 i).mpr ⟨v, hsub v hv, hidx⟩

/-- Translate a single `RawBinder` relative to a full positional name table. -/
def toBinder (names : List TTerm) : RawBinder → Binder
  | .bound _ s => .bound (encTermNat s)
  | .reg _ s ds => .regular (encTermNat s) (toDepSet names ds)

/-- Translate a raw binder list relative to a positional name table. -/
def toContextFrom (names : List TTerm) (rbs : List RawBinder) : Context :=
  rbs.map (toBinder names)

/-- Canonical positional translation of a raw binder list into `Kernel.Context`. -/
def toContext (rbs : List RawBinder) : Context :=
  toContextFrom (rawCtxNames rbs) rbs

@[simp] theorem toContextFrom_length (names : List TTerm) (rbs : List RawBinder) :
    (toContextFrom names rbs).length = rbs.length :=
  List.length_map _

@[simp] theorem toContext_length (rbs : List RawBinder) :
    (toContext rbs).length = rbs.length :=
  List.length_map _

theorem toContextFrom_getElem? (names : List TTerm) (rbs : List RawBinder) (i : Nat) :
    (toContextFrom names rbs)[i]? = rbs[i]?.map (toBinder names) :=
  List.getElem?_map

theorem toContextFrom_append_names {names extra : List TTerm} {rbs : List RawBinder}
    (hdeps : ∀ v s ds, .reg v s ds ∈ rbs → ∀ d ∈ ds, d ∈ names) :
    toContextFrom (names ++ extra) rbs = toContextFrom names rbs := by
  unfold toContextFrom
  apply List.map_congr_left
  intro b hb
  cases b with
  | bound v s => rfl
  | reg v s ds =>
      simp only [toBinder, toDepSet_append_left (hdeps v s ds hb)]

/-- Extract the encoded sort list of a pure dummy (`b-bound`) binder list. -/
def dummySortsOf (dms : List RawBinder) : List Nat :=
  dms.map fun b => encTermNat b.sort

theorem toContext_append_dummies {rbs dms : List RawBinder}
    (hdeps : ∀ v s ds, .reg v s ds ∈ rbs → ∀ d ∈ ds, d ∈ rawCtxNames rbs)
    (hdms : ∀ b ∈ dms, ∃ d s, b = .bound d s) :
    toContext (rbs ++ dms) = toContext rbs ++ (dummySortsOf dms).map Binder.bound := by
  unfold toContext toContextFrom
  rw [rawCtxNames_append, List.map_append]
  congr 1
  · exact toContextFrom_append_names hdeps
  · rw [dummySortsOf, List.map_map]
    apply List.map_congr_left
    intro b hb
    obtain ⟨d, s, rfl⟩ := hdms b hb
    rfl

/-! ## Single total preterm and hypothesis-context translation -/

mutual
/-- Positional translation of a first-order MM0 expression (`Var` / `TApp`) into `Kernel.Preterm`. -/
def toPreterm? (names : List TTerm) : TTerm → Option Preterm
  | .app "Var" [v] => (idxOf? v names).map Preterm.var
  | .app "TApp" [c, args] =>
      (toPretermSpine? names args).map (Preterm.applyArgs (.term (encTermNat c)))
  | _ => none

/-- Structural helper translating a `cons`/`nil` argument spine of expressions. -/
def toPretermSpine? (names : List TTerm) : TTerm → Option (List Preterm)
  | .app "nil" [] => some []
  | .app "cons" [e, es] =>
      match toPreterm? names e, toPretermSpine? names es with
      | some e', some es' => some (e' :: es')
      | _, _ => none
  | _ => none
end

/-- Total wrapper around `toPreterm?` (agreeing with `toPreterm?` on all well-typed expressions). -/
def toPreterm (names : List TTerm) (t : TTerm) : Preterm :=
  (toPreterm? names t).getD (.term 0)

theorem toPretermSpine?_eq_mapM (names : List TTerm) (t : TTerm) (es' : List Preterm) :
    toPretermSpine? names t = some es' ↔
      ∃ es, toList? t = some es ∧ es.mapM (toPreterm? names) = some es' := by
  induction es' generalizing t with
  | nil =>
      constructor
      · intro h
        cases t with
        | app s args =>
            cases args with
            | nil =>
                by_cases hs : s = "nil"
                · subst hs; exact ⟨[], rfl, rfl⟩
                · simp [toPretermSpine?, hs] at h
            | cons e r1 =>
                cases r1 with
                | nil => simp [toPretermSpine?] at h
                | cons es r2 =>
                    cases r2 with
                    | nil =>
                        by_cases hs : s = "cons"
                        · subst hs
                          cases he : toPreterm? names e <;> cases hes : toPretermSpine? names es <;>
                            simp [toPretermSpine?, he, hes] at h
                        · simp [toPretermSpine?, hs] at h
                    | cons _ _ => simp [toPretermSpine?] at h
        | _ => simp [toPretermSpine?] at h
      · rintro ⟨es, hlist, hmap⟩
        cases es with
        | nil => rw [ofList_of_toList? hlist]; rfl
        | cons a rest =>
            obtain ⟨_, _, _, _, hbad⟩ := (mapM_opt_cons_iff _ _ _ _).mp hmap
            cases hbad
  | cons x xs ih =>
      constructor
      · intro h
        cases t with
        | app s args =>
            cases args with
            | nil =>
                by_cases hs : s = "nil"
                · subst hs; simp [toPretermSpine?] at h
                · simp [toPretermSpine?, hs] at h
            | cons e r1 =>
                cases r1 with
                | nil => simp [toPretermSpine?] at h
                | cons es r2 =>
                    cases r2 with
                    | nil =>
                        by_cases hs : s = "cons"
                        · subst hs
                          cases he : toPreterm? names e with
                          | none => simp [toPretermSpine?, he] at h
                          | some e' =>
                              cases hes : toPretermSpine? names es with
                              | none => simp [toPretermSpine?, he, hes] at h
                              | some rest' =>
                                  simp only [toPretermSpine?, he, hes, Option.some.injEq,
                                    List.cons.injEq] at h
                                  rcases h with ⟨rfl, rfl⟩
                                  obtain ⟨rest, hrest, hmap⟩ := (ih es).mp hes
                                  exact ⟨e :: rest, by simp [toList?, hrest],
                                    (mapM_opt_cons_iff _ _ _ _).mpr ⟨e', rest', he, hmap, rfl⟩⟩
                        · simp [toPretermSpine?, hs] at h
                    | cons _ _ => simp [toPretermSpine?] at h
        | _ => simp [toPretermSpine?] at h
      · rintro ⟨es, hlist, hmap⟩
        cases es with
        | nil => simp at hmap
        | cons e rest =>
            obtain ⟨e', rest', he, hrest', hEq⟩ := (mapM_opt_cons_iff _ _ _ _).mp hmap
            cases hEq
            rw [ofList_of_toList? hlist]
            have hs := (ih (ofList rest)).mpr ⟨rest, toList?_ofList rest, hrest'⟩
            simp [ofList, toPretermSpine?, he, hs]

mutual
theorem toPreterm?_append_left {names extra : List TTerm} :
    ∀ {t : TTerm} {p : Preterm}, toPreterm? names t = some p →
      toPreterm? (names ++ extra) t = some p
  | .app "Var" [v], p, h => by
      simp only [toPreterm?, Option.map_eq_some_iff] at h ⊢
      obtain ⟨i, hi, rfl⟩ := h
      exact ⟨i, idxOf?_append_left hi, rfl⟩
  | .app "TApp" [c, args], p, h => by
      simp only [toPreterm?, Option.map_eq_some_iff] at h ⊢
      obtain ⟨ps, hps, rfl⟩ := h
      exact ⟨ps, toPretermSpine?_append_left hps, rfl⟩
  | t, p, h => by
      unfold toPreterm? at h
      split at h
      · rename_i v
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨i, hi, rfl⟩ := h
        simp [toPreterm?, idxOf?_append_left hi]
      · rename_i c args
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨ps, hps, rfl⟩ := h
        simp [toPreterm?, toPretermSpine?_append_left hps]
      · cases h

theorem toPretermSpine?_append_left {names extra : List TTerm} :
    ∀ {t : TTerm} {ps : List Preterm}, toPretermSpine? names t = some ps →
      toPretermSpine? (names ++ extra) t = some ps
  | .app "nil" [], ps, h => h
  | .app "cons" [e, es], ps, h => by
      cases he : toPreterm? names e with
      | none => simp [toPretermSpine?, he] at h
      | some e' =>
          cases hes : toPretermSpine? names es with
          | none => simp [toPretermSpine?, he, hes] at h
          | some es' =>
              simp only [toPretermSpine?, he, hes, Option.some.injEq] at h
              subst h
              simp [toPretermSpine?, toPreterm?_append_left he,
                toPretermSpine?_append_left hes]
  | t, ps, h => by
      unfold toPretermSpine? at h
      split at h
      · exact h
      · rename_i e es
        cases he : toPreterm? names e with
        | none => simp [he] at h
        | some e' =>
            cases hes : toPretermSpine? names es with
            | none => simp [he, hes] at h
            | some es' =>
                simp only [he, hes, Option.some.injEq] at h
                subst h
                simp [toPretermSpine?, toPreterm?_append_left he,
                  toPretermSpine?_append_left hes]
      · cases h
end

theorem toPreterm?_list_append_left {names extra : List TTerm} {es : List TTerm}
    {ps : List Preterm} (h : es.mapM (toPreterm? names) = some ps) :
    es.mapM (toPreterm? (names ++ extra)) = some ps := by
  induction es generalizing ps with
  | nil => exact h
  | cons e es ih =>
      obtain ⟨e', ps', he, hps', rfl⟩ := (mapM_opt_cons_iff _ _ _ _).mp h
      exact (mapM_opt_cons_iff _ _ _ _).mpr
        ⟨e', ps', toPreterm?_append_left he, ih hps', rfl⟩

/-- Decode an `hbind`/`hnil` named hypothesis context. -/
def toHCtx? : TTerm → Option (List (TTerm × TTerm))
  | .app "hnil" [] => some []
  | .app "hbind" [k, e, rest] => (toHCtx? rest).map ((k, e) :: ·)
  | _ => none

/-! ## Raw `.mm0` specification entries & injective dummy-renaming matching -/

/-- One raw `.mm0` specification declaration as fed to `mm0/spec-*`. -/
inductive RawSpecEntry where
  | sort (name pure strict prov free : TTerm)
  | term (name : TTerm) (binders : List RawBinder) (retSort : TTerm) (retDeps : List TTerm)
  | defAbs (name : TTerm) (binders : List RawBinder) (retSort : TTerm) (retDeps : List TTerm)
  | defBody (name : TTerm) (binders : List RawBinder) (retSort : TTerm) (retDeps : List TTerm)
      (dummies : List RawBinder) (body : TTerm)
  | axiomDecl (name : TTerm) (binders : List RawBinder) (hyps : List TTerm) (concl : TTerm)
  | theoremDecl (name : TTerm) (binders : List RawBinder) (hyps : List TTerm) (concl : TTerm)

namespace RawSpecEntry

/-- Syntactic `.mm0` binder-distinctness contract enforced by the `.mm0` parser
    (distinct tokens for named binders and distinct fresh tokens for blank `_` binders). -/
def bindersNodup : RawSpecEntry → Prop
  | .sort .. => True
  | .term _ sbs _ _ => (rawCtxNames sbs).Nodup
  | .defAbs _ sbs _ _ => (rawCtxNames sbs).Nodup
  | .defBody _ sbs _ _ sdms _ =>
      (rawCtxNames sbs ++ rawCtxNames sdms).Nodup ∧
        ∀ b ∈ sdms, ∃ d s, b = .bound d s
  | .axiomDecl _ sbs _ _ => (rawCtxNames sbs).Nodup
  | .theoremDecl _ sbs _ _ => (rawCtxNames sbs).Nodup

/-- Single total translation of a raw `.mm0` specification entry into `Kernel.SpecificationEntry`. -/
def toSpecEntry? : RawSpecEntry → Option SpecificationEntry
  | .sort s p st pr f =>
      some (.sort (encTermNat s) (toSortInfo p st pr f))
  | .term c sbs rs rds =>
      some (.term (encTermNat c) ⟨toContext sbs, encTermNat rs, toDepSet (rawCtxNames sbs) rds⟩)
  | .defAbs c sbs rs rds =>
      some (.definition (encTermNat c)
        ⟨toContext sbs, encTermNat rs, toDepSet (rawCtxNames sbs) rds⟩ none)
  | .defBody c sbs rs rds sdms body =>
      (toPreterm? (rawCtxNames sbs ++ rawCtxNames sdms) body).map fun body' =>
        .definition (encTermNat c)
          ⟨toContext sbs, encTermNat rs, toDepSet (rawCtxNames sbs) rds⟩
          (some ⟨dummySortsOf sdms, body'⟩)
  | .axiomDecl t sbs hyps concl => do
      let hyps' ← hyps.mapM (toPreterm? (rawCtxNames sbs))
      let concl' ← toPreterm? (rawCtxNames sbs) concl
      pure (.axiomDecl (encTermNat t) ⟨toContext sbs, hyps', concl'⟩)
  | .theoremDecl t sbs hyps concl => do
      let hyps' ← hyps.mapM (toPreterm? (rawCtxNames sbs))
      let concl' ← toPreterm? (rawCtxNames sbs) concl
      pure (.theoremDecl (encTermNat t) ⟨toContext sbs, hyps', concl'⟩)

end RawSpecEntry

/-- Predicate asserting that `rename : Nat → Option Nat` is an injective, sort-preserving
    dummy renaming fixing every parameter index `i < arity` and carrying `specBody` to
    `proofBody`. -/
structure DefBodyRenamingOk (arity : Nat) (rename : Nat → Option Nat)
    (specBody proofBody : Definition.Body) : Prop where
  fixParam : ∀ i < arity, rename i = some i
  dummySort : ∀ d j, d < specBody.dummies.length → rename (arity + d) = some j →
    ∃ k < proofBody.dummies.length, j = arity + k ∧
      specBody.dummies[d]? = proofBody.dummies[k]?
  dummyRange : ∀ i j, rename i = some j → i < arity + specBody.dummies.length
  injective : ∀ i₁ i₂ j, rename i₁ = some j → rename i₂ = some j → i₁ = i₂
  subst : Preterm.Substitutes (fun i => (rename i).map Preterm.var)
    specBody.expression proofBody.expression

/-- A concrete `.mm0` definition body matches an admitted `.mmu` `Definition.Body` up to an
    injective, sort-preserving dummy renaming that fixes every parameter index `i < arity`. -/
def DefBodyAlphaMatches (arity : Nat) (specBody proofBody : Definition.Body) : Prop :=
  ∃ rename, DefBodyRenamingOk arity rename specBody proofBody

theorem Preterm.substitutes_id_of_eq {s : Substitution} {e e' : Preterm}
    (h : Preterm.Substitutes s e e')
    (hid : ∀ i v, s i = some v → v = .var i) : e' = e := by
  induction h with
  | var hlook => exact hid _ _ hlook
  | term => rfl
  | app _ _ ih1 ih2 => rw [ih1, ih2]

/-- If the dummy renaming is the identity on occurring indices and dummy sort lists match,
    `DefBodyRenamingOk` collapses to literal `Definition.Body` equality. -/
theorem DefBodyRenamingOk.eq_of_identity {arity : Nat} {rename : Nat → Option Nat}
    {sBody pBody : Definition.Body}
    (hm : DefBodyRenamingOk arity rename sBody pBody)
    (hsorts : sBody.dummies = pBody.dummies)
    (hid : ∀ i j, rename i = some j → j = i) : sBody = pBody := by
  cases sBody with | mk sd se =>
  cases pBody with | mk pd pe =>
  simp only at hsorts
  subst hsorts
  congr 1
  symm
  apply Preterm.substitutes_id_of_eq hm.subst
  intro i v hv
  simp only [Option.map_eq_some_iff] at hv
  obtain ⟨j, hj, rfl⟩ := hv
  rw [hid i j hj]

/-- Specification-entry matching against an admitted `.mmu` declaration: literal `Kernel`
    equality on every `sort`, `term`, `def` signature, `axiom`, and `theorem`, and
    `DefBodyAlphaMatches` on concrete `def` bodies (matching `aed/dum` in `MM0Kernel.tcalc`). -/
inductive SpecEntryMatchesAlpha : SpecificationEntry → Admission → Prop where
  | sort (idx : Nat) (info : SortInfo) :
      SpecEntryMatchesAlpha (.sort idx info) (.sort idx info)
  | term (idx : Nat) (decl : TermDecl) :
      SpecEntryMatchesAlpha (.term idx decl) (.term idx decl)
  | defAbs (idx : Nat) (decl : TermDecl) (actual : Definition.Body) :
      SpecEntryMatchesAlpha (.definition idx decl none) (.definition idx decl actual)
  | defBody (idx : Nat) (decl : TermDecl) (expected actual : Definition.Body) :
      DefBodyAlphaMatches decl.arguments.length expected actual →
      SpecEntryMatchesAlpha (.definition idx decl (some expected)) (.definition idx decl actual)
  | axiomDecl (idx : Nat) (decl : TheoremDecl) :
      SpecEntryMatchesAlpha (.axiomDecl idx decl) (.axiomDecl idx decl)
  | theoremDecl (idx : Nat) (decl : TheoremDecl) (dummies : List Nat) (proof : ProofWitness) :
      SpecEntryMatchesAlpha (.theoremDecl idx decl) (.theoremDecl idx decl dummies proof)

theorem SpecEntryMatchesAlpha.toExact {entry : SpecificationEntry} {adm : Admission}
    (hm : SpecEntryMatchesAlpha entry adm)
    (hDefEq : ∀ idx decl exp act,
      entry = .definition idx decl (some exp) →
      adm = .definition idx decl act → exp = act) :
    SpecificationEntry.Matches entry adm := by
  cases hm with
  | sort => exact .sort _ _
  | term => exact .term _ _
  | defAbs => exact .definition _ _ _ _ (.inl rfl)
  | defBody idx decl exp act _ =>
      exact .definition _ _ _ _ (.inr (congrArg some (hDefEq idx decl exp act rfl rfl)))
  | axiomDecl => exact .axiomDecl _ _
  | theoremDecl => exact .theoremDecl _ _ _ _

/-- `SpecEntryMatchesAlpha` preserves the ordered axiom list identically. -/
theorem specificationAxioms_eq_of_alphaMatches
    {specs : List SpecificationEntry} {pubs : List Admission}
    (hm : List.Forall₂ SpecEntryMatchesAlpha specs pubs) :
    SpecificationAdmission.specificationAxioms specs =
      SpecificationAdmission.declarationAxioms
        (pubs.map fun a => (⟨a, false⟩ : ProofDeclaration)) := by
  induction hm with
  | nil => rfl
  | cons h _ ih =>
      cases h <;>
        simp [SpecificationAdmission.specificationAxioms,
              SpecificationAdmission.declarationAxioms, ih]

/-- Auxiliary (`local`) declarations contribute zero axioms. -/
theorem declarationAxioms_filter_public (decls : List ProofDeclaration)
    (hAux : ∀ d ∈ decls, d.isLocal = true → ProofDeclaration.Auxiliary d.admission) :
    SpecificationAdmission.declarationAxioms decls =
      SpecificationAdmission.declarationAxioms (decls.filter fun d => !d.isLocal) := by
  induction decls with
  | nil => rfl
  | cons d rest ih =>
      have ih' := ih (fun x hx => hAux x (List.mem_cons_of_mem _ hx))
      rcases d with ⟨adm, loc⟩
      cases loc with
      | false =>
          cases adm <;> simp [SpecificationAdmission.declarationAxioms, ih']
      | true =>
          have ha := hAux ⟨adm, true⟩ List.mem_cons_self rfl
          cases ha <;> simp [SpecificationAdmission.declarationAxioms, ih']

/-- Build a `SpecificationAdmission.Runs` sequence from a checked `Theory.Runs` sequence
    whose public declarations match `specs` via exact `SpecificationEntry.Matches`. -/
theorem specAdmission_runs_of_theory_runs
    {before after : Theory} {decls : List ProofDeclaration} {specs : List SpecificationEntry}
    (hRun : Theory.Runs before (decls.map ProofDeclaration.admission) after)
    (hAux : ∀ d ∈ decls, d.isLocal = true → ProofDeclaration.Auxiliary d.admission)
    (hMatch : List.Forall₂ SpecificationEntry.Matches specs
      ((decls.filter fun d => !d.isLocal).map ProofDeclaration.admission)) :
    SpecificationAdmission.Runs ⟨before, specs⟩ decls ⟨after, []⟩ := by
  induction decls generalizing before specs with
  | nil =>
      cases hRun
      cases hMatch
      exact .nil _
  | cons d rest ih =>
      cases hRun with
      | cons hstep hrest =>
          have hAux' : ∀ x ∈ rest, x.isLocal = true → ProofDeclaration.Auxiliary x.admission :=
            fun x hx => hAux x (List.mem_cons_of_mem _ hx)
          rcases d with ⟨adm, loc⟩
          cases loc with
          | true =>
              have ha := hAux ⟨adm, true⟩ List.mem_cons_self rfl
              simp only [List.filter_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hMatch
              exact .cons (.auxiliary ha hstep) (ih hrest hAux' hMatch)
          | false =>
              simp only [List.filter_cons, Bool.not_false, ↓reduceIte, List.map_cons] at hMatch
              cases hMatch with
              | cons hm hmt =>
                  exact .cons (.publicDecl hm hstep) (ih hrest hAux' hmt)

/-! ## Side-condition bridges: `wf-ctx`, `wf-dummies`, `absent-var`, `check-indep` -/

/-- Exact invariant carried by `wf-ctx $seen $bnds $bs`. -/
def WfCtxRel (sorts : SortSignature) (seen bnds : List TTerm) : List RawBinder → Prop
  | [] => True
  | .bound v s :: rest =>
      v ∉ seen ∧
      (∃ info, sorts (encTermNat s) = some info ∧ info.strict = false) ∧
      WfCtxRel sorts (v :: seen) (v :: bnds) rest
  | .reg v s ds :: rest =>
      v ∉ seen ∧
      (∃ info, sorts (encTermNat s) = some info) ∧
      (∀ d ∈ ds, d ∈ bnds) ∧
      WfCtxRel sorts (v :: seen) bnds rest

theorem wfCtxRel_nodup_disjoint {sorts : SortSignature} {seen bnds : List TTerm}
    {rbs : List RawBinder} (hw : WfCtxRel sorts seen bnds rbs) :
    (rawCtxNames rbs).Nodup ∧ ∀ v ∈ rawCtxNames rbs, v ∉ seen := by
  induction rbs generalizing seen bnds with
  | nil => exact ⟨List.nodup_nil, fun _ h => by cases h⟩
  | cons b rest ih =>
      cases b with
      | bound v s =>
          rcases hw with ⟨hv, _, hrest⟩
          obtain ⟨hnd, hdisj⟩ := ih hrest
          refine ⟨List.nodup_cons.mpr ⟨fun hm => hdisj v hm List.mem_cons_self, hnd⟩, ?_⟩
          intro w hw
          rcases List.mem_cons.mp hw with rfl | hmem
          · exact hv
          · exact fun hs => hdisj w hmem (List.mem_cons_of_mem _ hs)
      | reg v s ds =>
          rcases hw with ⟨hv, _, _, hrest⟩
          obtain ⟨hnd, hdisj⟩ := ih hrest
          refine ⟨List.nodup_cons.mpr ⟨fun hm => hdisj v hm List.mem_cons_self, hnd⟩, ?_⟩
          intro w hw
          rcases List.mem_cons.mp hw with rfl | hmem
          · exact hv
          · exact fun hs => hdisj w hmem (List.mem_cons_of_mem _ hs)

theorem wfCtxRel_deps_in {sorts : SortSignature} {seen bnds : List TTerm}
    {rbs : List RawBinder} (hw : WfCtxRel sorts seen bnds rbs)
    (hbSub : ∀ d ∈ bnds, d ∈ seen) :
    ∀ v s ds, .reg v s ds ∈ rbs → ∀ d ∈ ds, d ∈ seen ∨ d ∈ rawCtxNames rbs := by
  induction rbs generalizing seen bnds with
  | nil => intro _ _ _ h; cases h
  | cons b rest ih =>
      cases b with
      | bound w s0 =>
          rcases hw with ⟨_, _, hrest⟩
          intro v s ds hm d hd
          rcases List.mem_cons.mp hm with h | h
          · cases h
          · have hbSub' : ∀ x ∈ w :: bnds, x ∈ w :: seen := by
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (hbSub x hx')
            rcases ih hrest hbSub' v s ds h d hd with h1 | h2
            · rcases List.mem_cons.mp h1 with rfl | h1'
              · exact .inr List.mem_cons_self
              · exact .inl h1'
            · exact .inr (List.mem_cons_of_mem _ h2)
      | reg w s0 ds0 =>
          rcases hw with ⟨_, _, hds0, hrest⟩
          intro v s ds hm d hd
          rcases List.mem_cons.mp hm with h | h
          · cases h; exact .inl (hbSub d (hds0 d hd))
          · have hbSub' : ∀ x ∈ bnds, x ∈ w :: seen :=
              fun x hx => List.mem_cons_of_mem _ (hbSub x hx)
            rcases ih hrest hbSub' v s ds h d hd with h1 | h2
            · rcases List.mem_cons.mp h1 with rfl | h1'
              · exact .inr List.mem_cons_self
              · exact .inl h1'
            · exact .inr (List.mem_cons_of_mem _ h2)

theorem wfCtxRel_extension_fixed {sorts : SortSignature} {fullNames : List TTerm}
    {pref rest : List RawBinder} {seen bnds : List TTerm}
    (hFull : ∃ suf, fullNames = rawCtxNames pref ++ rawCtxNames rest ++ suf)
    (hPrefNd : (rawCtxNames pref).Nodup)
    (hSeen : ∀ v, v ∈ rawCtxNames pref ↔ v ∈ seen)
    (hBnds : ∀ v, v ∈ bnds → ∃ (i : Nat) (s : Nat), (rawCtxNames pref)[i]? = some v ∧
      (toContextFrom fullNames pref)[i]? = some (Binder.bound s))
    (hw : WfCtxRel sorts seen bnds rest) :
    Context.Extension sorts (toContextFrom fullNames pref)
      (toContextFrom fullNames rest) := by
  induction rest generalizing pref seen bnds with
  | nil => exact .nil _
  | cons b bs ih =>
      obtain ⟨suf, hfullEq⟩ := hFull
      have hFullNext : ∃ suf', fullNames = rawCtxNames (pref ++ [b]) ++ rawCtxNames bs ++ suf' :=
        ⟨suf, by simpa [rawCtxNames_append, rawCtxNames, List.append_assoc] using hfullEq⟩
      have hCtxApp : toContextFrom fullNames (pref ++ [b]) =
          toContextFrom fullNames pref ++ [toBinder fullNames b] := by
        simp [toContextFrom]
      cases b with
      | bound v s =>
          rcases hw with ⟨hvNotSeen, ⟨info, hsort, hns⟩, hrest⟩
          have hvNotPref : v ∉ rawCtxNames pref := fun hm => hvNotSeen ((hSeen v).mp hm)
          have hNd' : (rawCtxNames (pref ++ [.bound v s])).Nodup := by
            rw [rawCtxNames_append, List.nodup_append]
            refine ⟨hPrefNd, List.nodup_singleton _, ?_⟩
            intro x hx y hy heq
            simp only [rawCtxNames, List.map_cons, List.map_nil, RawBinder.name,
              List.mem_singleton] at hy
            subst hy heq
            exact hvNotPref hx
          have hSeen' : ∀ w, w ∈ rawCtxNames (pref ++ [.bound v s]) ↔ w ∈ v :: seen := by
            intro w
            rw [rawCtxNames_append, List.mem_append, hSeen w]
            simp [rawCtxNames, RawBinder.name, or_comm]
          have hBnds' : ∀ w, w ∈ v :: bnds → ∃ (i : Nat) (s' : Nat),
              (rawCtxNames (pref ++ [RawBinder.bound v s]))[i]? = some w ∧
              (toContextFrom fullNames (pref ++ [RawBinder.bound v s]))[i]? = some (Binder.bound s') := by
            intro w hw'
            rcases List.mem_cons.mp hw' with rfl | hbold
            · refine ⟨pref.length, encTermNat s, ?_, ?_⟩
              · rw [rawCtxNames_append, List.getElem?_append_right (by simp [rawCtxNames])]
                simp [rawCtxNames, RawBinder.name]
              · rw [hCtxApp, List.getElem?_append_right (by simp [toContextFrom])]
                simp [toContextFrom, toBinder]
            · obtain ⟨i, s', hi1, hi2⟩ := hBnds w hbold
              have hlt : i < (rawCtxNames pref).length := (List.getElem?_eq_some_iff.mp hi1).1
              have hlt2 : i < (toContextFrom fullNames pref).length := by
                simp only [toContextFrom_length]
                simpa [rawCtxNames] using hlt
              exact ⟨i, s',
                by rw [rawCtxNames_append, List.getElem?_append_left hlt]; exact hi1,
                by rw [hCtxApp, List.getElem?_append_left hlt2]; exact hi2⟩
          refine .cons (.bound hsort hns) ?_
          rw [← hCtxApp]
          exact ih hFullNext hNd' hSeen' hBnds' hrest
      | reg v s ds =>
          rcases hw with ⟨hvNotSeen, ⟨info, hsort⟩, hds, hrest⟩
          have hvNotPref : v ∉ rawCtxNames pref := fun hm => hvNotSeen ((hSeen v).mp hm)
          have hNd' : (rawCtxNames (pref ++ [.reg v s ds])).Nodup := by
            rw [rawCtxNames_append, List.nodup_append]
            refine ⟨hPrefNd, List.nodup_singleton _, ?_⟩
            intro x hx y hy heq
            simp only [rawCtxNames, List.map_cons, List.map_nil, RawBinder.name,
              List.mem_singleton] at hy
            subst hy heq
            exact hvNotPref hx
          have hSeen' : ∀ w, w ∈ rawCtxNames (pref ++ [.reg v s ds]) ↔ w ∈ v :: seen := by
            intro w
            rw [rawCtxNames_append, List.mem_append, hSeen w]
            simp [rawCtxNames, RawBinder.name, or_comm]
          have hBnds' : ∀ w, w ∈ bnds → ∃ (i : Nat) (s' : Nat),
              (rawCtxNames (pref ++ [RawBinder.reg v s ds]))[i]? = some w ∧
              (toContextFrom fullNames (pref ++ [RawBinder.reg v s ds]))[i]? = some (Binder.bound s') := by
            intro w hbold
            obtain ⟨i, s', hi1, hi2⟩ := hBnds w hbold
            have hlt : i < (rawCtxNames pref).length := (List.getElem?_eq_some_iff.mp hi1).1
            have hlt2 : i < (toContextFrom fullNames pref).length := by
              simp only [toContextFrom_length]
              simpa [rawCtxNames] using hlt
            exact ⟨i, s',
              by rw [rawCtxNames_append, List.getElem?_append_left hlt]; exact hi1,
              by rw [hCtxApp, List.getElem?_append_left hlt2]; exact hi2⟩
          have hAdmit : Context.AdmitsBinder sorts (toContextFrom fullNames pref)
              (.regular (encTermNat s) (toDepSet fullNames ds)) := by
            apply Context.AdmitsBinder.regular hsort
            intro i hi
            obtain ⟨d, hd, hidx⟩ := (mem_toDepSet_iff fullNames ds i).mp hi
            obtain ⟨j, bs', hj1, hj2⟩ := hBnds d (hds d hd)
            have hjIdx : idxOf? d (rawCtxNames pref) = some j :=
              idxOf?_eq_some_of_nodup hPrefNd hj1
            have hjFull : idxOf? d fullNames = some j := by
              rw [hfullEq, List.append_assoc]
              exact idxOf?_append_left hjIdx
            rw [hidx] at hjFull
            cases hjFull
            exact ⟨bs', hj2⟩
          refine .cons hAdmit ?_
          rw [← hCtxApp]
          exact ih hFullNext hNd' hSeen' hBnds' hrest

/-- Top-level `wf-ctx nil nil rbs` guarantees `Context.WellFormed`, `Nodup` names, and
    in-scope regular dependencies. -/
theorem wfCtxRel_wellFormed {sorts : SortSignature} {rbs : List RawBinder}
    (hw : WfCtxRel sorts [] [] rbs) :
    Context.WellFormed sorts (toContext rbs) ∧
      (rawCtxNames rbs).Nodup ∧
      (∀ v s ds, .reg v s ds ∈ rbs → ∀ d ∈ ds, d ∈ rawCtxNames rbs) := by
  refine ⟨?_, (wfCtxRel_nodup_disjoint hw).1, ?_⟩
  · exact wfCtxRel_extension_fixed (pref := []) (rest := rbs) (seen := []) (bnds := [])
      ⟨[], by simp [rawCtxNames]⟩ List.nodup_nil (by simp [rawCtxNames])
      (fun _ h => by cases h) hw
  · intro v s ds hm d hd
    rcases wfCtxRel_deps_in hw (fun _ h => by cases h) v s ds hm d hd with h | h
    · cases h
    · exact h

/-- Exact invariant carried by `wf-dummies $seen $dms`. -/
def WfDummiesRel (sorts : SortSignature) (seen : List TTerm) : List RawBinder → Prop
  | [] => True
  | .bound d s :: rest =>
      d ∉ seen ∧
      (∃ info, sorts (encTermNat s) = some info ∧ info.strict = false ∧ info.free = false) ∧
      WfDummiesRel sorts (d :: seen) rest
  | .reg _ _ _ :: _ => False

theorem wfDummiesRel_props {sorts : SortSignature} {seen : List TTerm} {dms : List RawBinder}
    (hw : WfDummiesRel sorts seen dms) :
    (rawCtxNames dms).Nodup ∧
      (∀ d ∈ rawCtxNames dms, d ∉ seen) ∧
      (∀ b ∈ dms, ∃ d s, b = .bound d s) ∧
      (∀ s ∈ dummySortsOf dms, ∃ info, sorts s = some info ∧
        info.strict = false ∧ info.free = false) := by
  induction dms generalizing seen with
  | nil =>
      refine ⟨List.nodup_nil, ?_, ?_, ?_⟩ <;> intro _ h <;> cases h
  | cons b rest ih =>
      cases b with
      | reg _ _ _ => exact False.elim hw
      | bound d s =>
          rcases hw with ⟨hd, hs, hrest⟩
          obtain ⟨hnd, hdisj, hallB, hsorts⟩ := ih hrest
          refine ⟨List.nodup_cons.mpr ⟨fun hm => hdisj d hm List.mem_cons_self, hnd⟩, ?_, ?_, ?_⟩
          · intro w hw
            rcases List.mem_cons.mp hw with rfl | hm
            · exact hd
            · exact fun h => hdisj w hm (List.mem_cons_of_mem _ h)
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hm
            · exact ⟨d, s, rfl⟩
            · exact hallB x hm
          · intro s' hs'
            simp only [dummySortsOf, List.map_cons, RawBinder.sort, List.mem_cons] at hs'
            rcases hs' with rfl | hm
            · exact hs
            · exact hsorts s' hm

theorem nodup_append_of_wfDummies {sorts : SortSignature} {rbs dms : List RawBinder}
    (hRbs : (rawCtxNames rbs).Nodup)
    (hDms : WfDummiesRel sorts (rawCtxNames rbs) dms) :
    (rawCtxNames (rbs ++ dms)).Nodup := by
  obtain ⟨hnd, hdisj, _, _⟩ := wfDummiesRel_props hDms
  rw [rawCtxNames_append, List.nodup_append]
  exact ⟨hRbs, hnd, fun x hx y hy heq => hdisj y hy (heq ▸ hx)⟩

theorem context_wellFormed_append_dummies {sorts : SortSignature} {ctx : Context}
    {ds : List Nat} (hCtx : Context.WellFormed sorts ctx)
    (hDs : ∀ s ∈ ds, ∃ info, sorts s = some info ∧ info.strict = false) :
    Context.WellFormed sorts (ctx ++ ds.map Binder.bound) := by
  have ext : ∀ (init : Context) (xs : List Nat),
      (∀ s ∈ xs, ∃ info, sorts s = some info ∧ info.strict = false) →
      Context.Extension sorts init (xs.map Binder.bound) := by
    intro init xs
    induction xs generalizing init with
    | nil => intro _; exact .nil _
    | cons s rest ih =>
        intro hxs
        obtain ⟨info, hso, hns⟩ := hxs s List.mem_cons_self
        exact .cons (.bound hso hns)
          (ih _ (fun x hx => hxs x (List.mem_cons_of_mem _ hx)))
  exact (Context.extension_append_iff sorts [] ctx (ds.map Binder.bound)).mpr
    ⟨hCtx, by simpa using ext ctx ds hDs⟩

/-- Return-dependency subset check yields `TermDecl.Admissible` dependency proof. -/
theorem rdeps_bound_of_sub_bounds {rbs : List RawBinder} {rdeps : List TTerm}
    (hNd : (rawCtxNames rbs).Nodup)
    (hSub : ∀ d ∈ rdeps, d ∈ rawCtxBounds rbs) :
    ∀ i ∈ toDepSet (rawCtxNames rbs) rdeps,
      ∃ s, (toContext rbs)[i]? = some (.bound s) := by
  intro i hi
  obtain ⟨d, hd, hidx⟩ := (mem_toDepSet_iff _ _ _).mp hi
  obtain ⟨s, hmem⟩ := (mem_rawCtxBounds_iff rbs d).mp (hSub d hd)
  obtain ⟨j, hjLt, hjEq⟩ := List.getElem_of_mem hmem
  have hjName : (rawCtxNames rbs)[j]? = some d := by
    simp [rawCtxNames, List.getElem?_eq_getElem hjLt, hjEq, RawBinder.name]
  have hjIdx : idxOf? d (rawCtxNames rbs) = some j := idxOf?_eq_some_of_nodup hNd hjName
  rw [hidx] at hjIdx
  cases hjIdx
  refine ⟨encTermNat s, ?_⟩
  simp [toContext, toContextFrom, List.getElem?_eq_getElem hjLt, hjEq, toBinder]

/-- Raw first-match context lookup (`ctx-lookup`). -/
def ctxLookupRaw (v : TTerm) : List RawBinder → Option RawBinder
  | [] => none
  | b :: rest => if termEqB v b.name then some b else ctxLookupRaw v rest

theorem ctxLookupRaw_sound {rbs : List RawBinder} {v : TTerm} {b : RawBinder}
    (h : ctxLookupRaw v rbs = some b) :
    ∃ i, idxOf? v (rawCtxNames rbs) = some i ∧ rbs[i]? = some b ∧ b.name = v := by
  induction rbs with
  | nil => simp [ctxLookupRaw] at h
  | cons hd rest ih =>
      simp only [ctxLookupRaw] at h
      split at h
      · next hveq =>
          have r := (termEqB_eq_true v hd.name).mp hveq
          cases h
          exact ⟨0, by simp [rawCtxNames, idxOf?, r], rfl, r.symm⟩
      · next hvne =>
          obtain ⟨j, hj, hget, hnm⟩ := ih h
          have hf : termEqB v hd.name = false := Bool.eq_false_iff.mpr hvne
          exact ⟨j + 1, by
            simp only [rawCtxNames, List.map_cons, idxOf?, hf, Bool.false_eq_true, ↓reduceIte]
            exact congrArg (Option.map (· + 1)) hj,
            by simpa using hget, hnm⟩

theorem ctxLookupRaw_toContext {rbs : List RawBinder} {v : TTerm} {b : RawBinder}
    (h : ctxLookupRaw v rbs = some b) :
    ∃ i, idxOf? v (rawCtxNames rbs) = some i ∧
      (toContext rbs)[i]? = some (toBinder (rawCtxNames rbs) b) ∧ b.name = v := by
  obtain ⟨i, hi, hget, hnm⟩ := ctxLookupRaw_sound h
  exact ⟨i, hi, by simp [toContext, toContextFrom_getElem?, hget], hnm⟩

/-- Bridge from `absent-var` to `¬ Preterm.HasVar`. -/
def AbsentVarRel (rbs : List RawBinder) (x : TTerm) (e : TTerm) : Prop :=
  ∀ (ix : Nat) (e' : Preterm),
    idxOf? x (rawCtxNames rbs) = some ix →
    toPreterm? (rawCtxNames rbs) e = some e' →
    ¬ Preterm.HasVar (toContext rbs) ix e'

theorem absentVarRel_bound {rbs : List RawBinder} {x y s : TTerm}
    (hlook : ctxLookupRaw y rbs = some (.bound y s)) (hne : x ≠ y) :
    AbsentVarRel rbs x (.app "Var" [y]) := by
  intro ix e' hix he' hhv
  obtain ⟨iy, hiy, hget, _⟩ := ctxLookupRaw_toContext hlook
  simp only [toPreterm?, hiy, Option.map_some, Option.some.injEq] at he'
  subst he'
  rw [Preterm.hasVar_var_iff] at hhv
  rcases hhv with ⟨_, _, heq⟩ | ⟨_, _, hreg, _⟩
  · subst heq
    exact hne (idxOf?_inj hix hiy)
  · simp [toBinder] at hget
    rw [hget] at hreg
    cases hreg

theorem absentVarRel_reg {rbs : List RawBinder} {x v s : TTerm} {ds : List TTerm}
    (hlook : ctxLookupRaw v rbs = some (.reg v s ds)) (hnot : x ∉ ds) :
    AbsentVarRel rbs x (.app "Var" [v]) := by
  intro ix e' hix he' hhv
  obtain ⟨iv, hiv, hget, _⟩ := ctxLookupRaw_toContext hlook
  simp only [toPreterm?, hiv, Option.map_some, Option.some.injEq] at he'
  subst he'
  rw [Preterm.hasVar_var_iff] at hhv
  rcases hhv with ⟨_, hbnd, _⟩ | ⟨_, deps, hreg, hmem⟩
  · simp [toBinder] at hget
    rw [hget] at hbnd
    cases hbnd
  · simp only [toBinder] at hget
    rw [hget] at hreg
    cases hreg
    obtain ⟨d, hd, hdi⟩ := (mem_toDepSet_iff _ _ _).mp hmem
    have : x = d := idxOf?_inj hix hdi
    subst this
    exact hnot hd

theorem absentVarRel_app {rbs : List RawBinder} {x c args : TTerm} {es : List TTerm}
    (hlist : toList? args = some es)
    (hall : ∀ e ∈ es, AbsentVarRel rbs x e) :
    AbsentVarRel rbs x (.app "TApp" [c, args]) := by
  intro ix e' hix he' hhv
  simp only [toPreterm?, Option.map_eq_some_iff] at he'
  obtain ⟨ps, hps, rfl⟩ := he'
  obtain ⟨es2, hlist2, hmap⟩ := (toPretermSpine?_eq_mapM _ _ _).mp hps
  rw [hlist] at hlist2
  cases hlist2
  rw [Preterm.hasVar_applyArgs_iff] at hhv
  rcases hhv with hterm | ⟨p, hp, hpv⟩
  · exact Preterm.hasVar_term_iff _ _ _ hterm
  · obtain ⟨e, he, hte⟩ := mapM_opt_mem_left hmap hp
    exact hall e he ix p hix hte hpv

/-- Exact invariant for `check-indep-row $G $p $img $all`. -/
def CheckIndepRowRel (gRbs : List RawBinder) (p img : TTerm)
    (pairs : List (RawBinder × TTerm)) : Prop :=
  ∀ b e, (b, e) ∈ pairs →
    match b with
    | .bound q _ => p ≠ q → AbsentVarRel gRbs img e
    | .reg _ _ ds => p ∉ ds → AbsentVarRel gRbs img e

/-- Exact invariant for `check-indep $G $ps $all`. -/
def CheckIndepRel (gRbs : List RawBinder)
    (ps all : List (RawBinder × TTerm)) : Prop :=
  ∀ b e, (b, e) ∈ ps →
    match b with
    | .bound p _ => ∃ img, e = .app "Var" [img] ∧ CheckIndepRowRel gRbs p img all
    | .reg _ _ _ => True

/-- Bridge from `fits-args` + `check-indep` to `Substitution.Admissible`. -/
theorem admissible_of_checkIndep
    {sig : TermSignature} {fRbs gRbs : List RawBinder}
    {args : List TTerm} {args' : List Preterm}
    (fNd : (rawCtxNames fRbs).Nodup)
    (hLen : fRbs.length = args.length)
    (hMap : args.mapM (toPreterm? (rawCtxNames gRbs)) = some args')
    (hFits : List.Forall₂ (Preterm.FitsBinder sig (toContext gRbs)) args' (toContext fRbs))
    (hInd : CheckIndepRel gRbs (fRbs.zip args) (fRbs.zip args)) :
    Substitution.Admissible sig (toContext fRbs) (toContext gRbs) args' := by
  refine ⟨hFits, ?_⟩
  intro entry hMem sort image hBound other hOther hNotDep
  have hMapGet : ∀ (k : Nat) (e : TTerm), args[k]? = some e → ∃ e', args'[k]? = some e' ∧
      toPreterm? (rawCtxNames gRbs) e = some e' :=
    fun _ _ hk => mapM_opt_getElem? hMap hk
  rcases entry with ⟨⟨fb, fe⟩, u⟩
  simp only [Prod.mk.injEq] at hBound
  rcases hBound with ⟨rfl, rfl⟩
  simp only [Substitution.entries, List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some] at hMem
  rcases hMem with ⟨hFbu, hFeu⟩
  have hFuLt : u < fRbs.length := by
    have := (List.getElem?_eq_some_iff.mp hFbu).1; simpa using this
  have hAuLt : u < args.length := hLen ▸ hFuLt
  have hFbuRaw : ∃ p s, fRbs[u]? = some (.bound p s) := by
    rw [toContext, toContextFrom_getElem?, List.getElem?_eq_getElem hFuLt] at hFbu
    cases hbu : fRbs[u] with
    | bound p s => exact ⟨p, s, by simp [List.getElem?_eq_getElem hFuLt, hbu]⟩
    | reg p s ds => simp [hbu, toBinder] at hFbu
  obtain ⟨p, s, hFpu⟩ := hFbuRaw
  have hPairU : (RawBinder.bound p s, args[u]) ∈ fRbs.zip args :=
    List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hFpu, List.getElem?_eq_getElem hAuLt⟩)
  obtain ⟨img, hImgEq, hRow⟩ := hInd (.bound p s) args[u] hPairU
  obtain ⟨eU', hEu'Get, hEu'Tr⟩ := hMapGet u args[u] (List.getElem?_eq_getElem hAuLt)
  rw [hFeu] at hEu'Get
  cases hEu'Get
  rw [hImgEq] at hEu'Tr
  simp only [toPreterm?, Option.map_eq_some_iff, Preterm.var.injEq] at hEu'Tr
  obtain ⟨imgIdx, hImgIdx, rfl⟩ := hEu'Tr
  rcases other with ⟨⟨ob, oe⟩, v⟩
  simp only [Substitution.entries, List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some] at hOther
  rcases hOther with ⟨hObv, hOev⟩
  have hFvLt : v < fRbs.length := by
    have := (List.getElem?_eq_some_iff.mp hObv).1; simpa using this
  have hAvLt : v < args.length := hLen ▸ hFvLt
  obtain ⟨eV', hEv'Get, hEv'Tr⟩ := hMapGet v args[v] (List.getElem?_eq_getElem hAvLt)
  rw [hOev] at hEv'Get
  cases hEv'Get
  have hPairV : (fRbs[v], args[v]) ∈ fRbs.zip args :=
    List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr
      ⟨List.getElem?_eq_getElem hFvLt, List.getElem?_eq_getElem hAvLt⟩)
  have hRowV := hRow fRbs[v] args[v] hPairV
  rw [toContext, toContextFrom_getElem?, List.getElem?_eq_getElem hFvLt] at hObv
  cases hbv : fRbs[v] with
  | bound q sq =>
      simp only [hbv, Option.map_some, toBinder, Option.some.injEq] at hObv
      subst hObv
      simp only [Binder.DependsOn] at hNotDep
      have hpq : p ≠ q := by
        intro heq
        subst heq
        have huName : (rawCtxNames fRbs)[u]? = some p := by
          simp [rawCtxNames, hFpu, RawBinder.name]
        have hvName : (rawCtxNames fRbs)[v]? = some p := by
          simp [rawCtxNames, List.getElem?_eq_getElem hFvLt, hbv, RawBinder.name]
        have h1 := idxOf?_eq_some_of_nodup fNd huName
        have h2 := idxOf?_eq_some_of_nodup fNd hvName
        rw [h1] at h2
        exact hNotDep (Option.some.inj h2)
      rw [hbv] at hRowV
      exact hRowV hpq imgIdx oe hImgIdx hEv'Tr
  | reg q sq ds =>
      simp only [hbv, Option.map_some, toBinder, Option.some.injEq] at hObv
      subst hObv
      simp only [Binder.DependsOn] at hNotDep
      have hpNot : p ∉ ds := by
        intro hmem
        have huName : (rawCtxNames fRbs)[u]? = some p := by
          simp [rawCtxNames, hFpu, RawBinder.name]
        exact hNotDep ((mem_toDepSet_iff _ _ _).mpr
          ⟨p, hmem, idxOf?_eq_some_of_nodup fNd huName⟩)
      rw [hbv] at hRowV
      exact hRowV hpNot imgIdx oe hImgIdx hEv'Tr

/-! ## Bridge for `fresh-dummies` -/

/-- Exact invariant for `fresh-dummies $G $seen $dms $imgs`. -/
def FreshDummiesRaw (gRbs : List RawBinder) :
    List TTerm → List RawBinder → List TTerm → Prop
  | _, [], [] => True
  | seen, .bound _ s :: dms, img :: imgs =>
      ctxLookupRaw img gRbs = some (.bound img s) ∧
      (∀ e ∈ seen, AbsentVarRel gRbs img e) ∧
      FreshDummiesRaw gRbs (.app "Var" [img] :: seen) dms imgs
  | _, _, _ => False

theorem freshDummies_of_raw {gRbs : List RawBinder}
    {seen : List TTerm} {seen' : List Preterm}
    {dms : List RawBinder} {imgs : List TTerm}
    (hSeenMap : ∀ e' ∈ seen', ∃ e ∈ seen, toPreterm? (rawCtxNames gRbs) e = some e')
    (hSeenSup : ∀ e' ∈ seen', ∃ sup, Preterm.Supports (toContext gRbs) e' sup)
    (hRaw : FreshDummiesRaw gRbs seen dms imgs) :
    ∃ imgs' : List Nat,
      imgs.mapM (idxOf? · (rawCtxNames gRbs)) = some imgs' ∧
      Definition.FreshDummies (toContext gRbs) seen' (dummySortsOf dms) imgs' := by
  induction dms generalizing seen seen' imgs with
  | nil =>
      cases imgs with
      | nil => exact ⟨[], rfl, .nil _⟩
      | cons _ _ => exact False.elim hRaw
  | cons b dms ih =>
      cases b with
      | reg _ _ _ => cases imgs <;> exact False.elim hRaw
      | bound d s =>
          cases imgs with
          | nil => exact False.elim hRaw
          | cons img imgs =>
              rcases hRaw with ⟨hlook, habs, hrest⟩
              obtain ⟨i, hi, hget, _⟩ := ctxLookupRaw_toContext hlook
              simp only [toBinder] at hget
              have hFresh : ∀ e' ∈ seen', Preterm.FreshFor (toContext gRbs) i e' := by
                intro e' he'
                obtain ⟨e, he, hte⟩ := hSeenMap e' he'
                exact ⟨hSeenSup e' he', habs e he i e' hi hte⟩
              have hMap' : ∀ e' ∈ seen' ++ [.var i],
                  ∃ e ∈ TCalcSpec.Term.app "Var" [img] :: seen,
                    toPreterm? (rawCtxNames gRbs) e = some e' := by
                intro e' he'
                rcases List.mem_append.mp he' with hm | hm
                · obtain ⟨e, he, hte⟩ := hSeenMap e' hm
                  exact ⟨e, List.mem_cons_of_mem _ he, hte⟩
                · simp only [List.mem_singleton] at hm
                  subst hm
                  exact ⟨.app "Var" [img], List.mem_cons_self, by simp [toPreterm?, hi]⟩
              have hSup' : ∀ e' ∈ seen' ++ [.var i],
                  ∃ sup, Preterm.Supports (toContext gRbs) e' sup := by
                intro e' he'
                rcases List.mem_append.mp he' with hm | hm
                · exact hSeenSup e' hm
                · simp only [List.mem_singleton] at hm
                  subst hm
                  exact ⟨{i}, .bound hget⟩
              obtain ⟨rest', hrestMap, hrestFd⟩ := ih hMap' hSup' hrest
              exact ⟨i :: rest',
                (mapM_opt_cons_iff _ _ _ _).mpr ⟨i, rest', hi, hrestMap, rfl⟩,
                .cons hget hFresh hrestFd⟩

/-! ## Bridges for `sub-lookup`, `subst-expr`, `zip-dum-imgs` -/

/-- Raw first-match substitution lookup (`sub-lookup`). -/
def subLookupRaw (v : TTerm) : List (RawBinder × TTerm) → Option TTerm
  | [] => none
  | (b, e) :: rest => if termEqB v b.name then some e else subLookupRaw v rest

/-- Exact `zip-dum-imgs` accumulator result. -/
def zipDumImgsRaw : List RawBinder → List TTerm → List (RawBinder × TTerm) →
    Option (List (RawBinder × TTerm))
  | [], [], acc => some acc
  | .bound d s :: dms, img :: imgs, acc =>
      zipDumImgsRaw dms imgs ((.bound d s, .app "Var" [img]) :: acc)
  | _, _, _ => none

theorem subLookupRaw_mem {v e : TTerm} {ps : List (RawBinder × TTerm)}
    (h : subLookupRaw v ps = some e) :
    ∃ b, (b, e) ∈ ps ∧ b.name = v := by
  induction ps with
  | nil => simp [subLookupRaw] at h
  | cons hd rest ih =>
      rcases hd with ⟨b, e0⟩
      simp only [subLookupRaw] at h
      split at h
      · next hveq =>
          cases h
          exact ⟨b, List.mem_cons_self, ((termEqB_eq_true v b.name).mp hveq).symm⟩
      · obtain ⟨b', hm, hnm⟩ := ih h
        exact ⟨b', List.mem_cons_of_mem _ hm, hnm⟩

theorem zipDumImgsRaw_eq_rev_append {dms : List RawBinder} {imgs : List TTerm}
    {acc out : List (RawBinder × TTerm)}
    (h : zipDumImgsRaw dms imgs acc = some out) :
    out = (dms.zip (imgs.map fun img => TCalcSpec.Term.app "Var" [img])).reverse ++ acc ∧
      dms.length = imgs.length := by
  induction dms generalizing imgs acc with
  | nil =>
      cases imgs with
      | nil => simp [zipDumImgsRaw] at h; subst h; exact ⟨rfl, rfl⟩
      | cons _ _ => simp [zipDumImgsRaw] at h
  | cons b dms ih =>
      cases b with
      | reg _ _ _ => simp [zipDumImgsRaw] at h
      | bound d s =>
          cases imgs with
          | nil => simp [zipDumImgsRaw] at h
          | cons img imgs =>
              simp only [zipDumImgsRaw] at h
              obtain ⟨heq, hlen⟩ := ih h
              refine ⟨?_, by simp [hlen]⟩
              rw [heq]
              simp [List.reverse_cons, List.append_assoc]

mutual
/-- Inductive relation connecting `subst-expr` to `Preterm.Substitutes`. -/
inductive SubstExprRaw (ps : List (RawBinder × TTerm)) : TTerm → TTerm → Prop where
  | var {v out : TTerm} : subLookupRaw v ps = some out →
      SubstExprRaw ps (.app "Var" [v]) out
  | app {c args args' : TTerm} {es es' : List TTerm} :
      toList? args = some es → toList? args' = some es' →
      SubstListRaw ps es es' →
      SubstExprRaw ps (.app "TApp" [c, args]) (.app "TApp" [c, args'])

/-- Companion relation for `subst-list`. -/
inductive SubstListRaw (ps : List (RawBinder × TTerm)) : List TTerm → List TTerm → Prop where
  | nil : SubstListRaw ps [] []
  | cons {e e' : TTerm} {es es' : List TTerm} :
      SubstExprRaw ps e e' → SubstListRaw ps es es' →
      SubstListRaw ps (e :: es) (e' :: es')
end

theorem substitutes_of_substExprRaw
    {srcNames tgtNames : List TTerm} {ps : List (RawBinder × TTerm)}
    {vals : List Preterm}
    (hAgree : ∀ v out i,
      idxOf? v srcNames = some i →
      subLookupRaw v ps = some out →
      ∃ val, vals[i]? = some val ∧ toPreterm? tgtNames out = some val)
    {e out : TTerm} (hSub : SubstExprRaw ps e out)
    {e' : Preterm} (he' : toPreterm? srcNames e = some e') :
    ∃ out', toPreterm? tgtNames out = some out' ∧
      Preterm.Substitutes (Substitution.ofList vals) e' out' := by
  induction hSub using SubstExprRaw.rec
      (motive_2 := fun xs ys _ =>
        ∀ {xs' : List Preterm}, xs.mapM (toPreterm? srcNames) = some xs' →
          ∃ ys', ys.mapM (toPreterm? tgtNames) = some ys' ∧
            List.Forall₂ (Preterm.Substitutes (Substitution.ofList vals)) xs' ys')
      generalizing e' with
  | var hlk =>
      simp only [toPreterm?, Option.map_eq_some_iff] at he'
      obtain ⟨i, hi, rfl⟩ := he'
      obtain ⟨val, hval, hout⟩ := hAgree _ _ i hi hlk
      exact ⟨val, hout, .var hval⟩
  | @app c args args' es es' hargs hargs' _ ih =>
      simp only [toPreterm?, Option.map_eq_some_iff] at he'
      obtain ⟨ps', hps', rfl⟩ := he'
      obtain ⟨es2, hargs2, hmap⟩ := (toPretermSpine?_eq_mapM _ _ _).mp hps'
      rw [hargs] at hargs2; cases hargs2
      obtain ⟨outArgs', houtMap, hsubList⟩ := ih hmap
      have hspine := (toPretermSpine?_eq_mapM tgtNames args' outArgs').mpr ⟨es', hargs', houtMap⟩
      exact ⟨Preterm.applyArgs (.term (encTermNat c)) outArgs',
        by simp [toPreterm?, hspine],
        Preterm.Substitutes.applyArgs _ _ _ _ _ (.term _) hsubList⟩
  | nil =>
      rename_i xs' hxs'
      simp at hxs'; subst hxs'
      exact ⟨[], rfl, .nil⟩
  | cons _ _ ih1 ih2 =>
      rename_i xs' hxs'
      obtain ⟨x', rest', hx', hrest', rfl⟩ := (mapM_opt_cons_iff _ _ _ _).mp hxs'
      obtain ⟨y', hy', hsubY⟩ := ih1 hx'
      obtain ⟨ys', hys', hsubYs⟩ := ih2 hrest'
      exact ⟨y' :: ys', (mapM_opt_cons_iff _ _ _ _).mpr ⟨y', ys', hy', hys', rfl⟩,
        .cons hsubY hsubYs⟩

theorem substitutes_of_substListRaw
    {srcNames tgtNames : List TTerm} {ps : List (RawBinder × TTerm)}
    {vals : List Preterm}
    (hAgree : ∀ v out i,
      idxOf? v srcNames = some i →
      subLookupRaw v ps = some out →
      ∃ val, vals[i]? = some val ∧ toPreterm? tgtNames out = some val)
    {es outs : List TTerm} (hSub : SubstListRaw ps es outs)
    {es' : List Preterm} (hes' : es.mapM (toPreterm? srcNames) = some es') :
    ∃ outs', outs.mapM (toPreterm? tgtNames) = some outs' ∧
      List.Forall₂ (Preterm.Substitutes (Substitution.ofList vals)) es' outs' := by
  induction hSub using SubstListRaw.rec
      (motive_1 := fun a b _ =>
        ∀ {a' : Preterm}, toPreterm? srcNames a = some a' →
          ∃ b', toPreterm? tgtNames b = some b' ∧
            Preterm.Substitutes (Substitution.ofList vals) a' b')
      generalizing es' with
  | var hlk =>
      rename_i a' ha'
      exact substitutes_of_substExprRaw hAgree (.var hlk) ha'
  | app h1 h2 h3 _ =>
      rename_i a' ha'
      exact substitutes_of_substExprRaw hAgree (.app h1 h2 h3) ha'
  | nil =>
      simp at hes'; subst hes'
      exact ⟨[], rfl, .nil⟩
  | cons _ _ ih1 ih2 =>
      obtain ⟨x', rest', hx', hrest', rfl⟩ := (mapM_opt_cons_iff _ _ _ _).mp hes'
      obtain ⟨y', hy', hsubY⟩ := ih1 hx'
      obtain ⟨ys', hys', hsubYs⟩ := ih2 hrest'
      exact ⟨y' :: ys', (mapM_opt_cons_iff _ _ _ _).mpr ⟨y', ys', hy', hys', rfl⟩,
        .cons hsubY hsubYs⟩

/-- Helper: `subLookupRaw` on a zipped `Nodup` binder list agrees with `ofList`. -/
theorem subLookupRaw_zip_agree
    {fRbs : List RawBinder} {args : List TTerm} {args' : List Preterm} {tgtNames : List TTerm}
    (hNd : (rawCtxNames fRbs).Nodup)
    (hMap : args.mapM (toPreterm? tgtNames) = some args')
    {v out : TTerm} {i : Nat}
    (hi : idxOf? v (rawCtxNames fRbs) = some i)
    (hlook : subLookupRaw v (fRbs.zip args) = some out) :
    ∃ val, args'[i]? = some val ∧ toPreterm? tgtNames out = some val := by
  obtain ⟨b, hmem, hbnm⟩ := subLookupRaw_mem hlook
  obtain ⟨j, hjLt, hjEq⟩ := List.getElem_of_mem hmem
  rw [List.getElem_zip] at hjEq
  have hjF : j < fRbs.length := (Nat.lt_min.mp (by simpa using hjLt)).1
  have hjA : j < args.length := (Nat.lt_min.mp (by simpa using hjLt)).2
  have hbEq : fRbs[j] = b := congrArg Prod.fst hjEq
  have heEq : args[j] = out := congrArg Prod.snd hjEq
  have hjName : (rawCtxNames fRbs)[j]? = some v := by
    simp [rawCtxNames, List.getElem?_eq_getElem hjF, hbEq, hbnm]
  have hij := idxOf?_eq_some_of_nodup hNd hjName
  rw [hi] at hij
  cases hij
  exact mapM_opt_getElem? hMap (by rw [List.getElem?_eq_getElem hjA, heEq])

/-- Helper: `subLookupRaw` on `zipDumImgsRaw` over `Nodup (fRbs ++ dms)` agrees with
    `args' ++ imgs'.map Preterm.var`. -/
theorem subLookupRaw_unfold_agree
    {fRbs dms : List RawBinder} {args imgs : List TTerm}
    {args' : List Preterm} {imgs' : List Nat} {tgtNames : List TTerm}
    (hNd : (rawCtxNames (fRbs ++ dms)).Nodup)
    (hLenF : fRbs.length = args.length)
    (hArgsMap : args.mapM (toPreterm? tgtNames) = some args')
    (hImgsMap : imgs.mapM (idxOf? · tgtNames) = some imgs')
    {outSub : List (RawBinder × TTerm)}
    (hZipD : zipDumImgsRaw dms imgs (fRbs.zip args) = some outSub)
    {v out : TTerm} {i : Nat}
    (hi : idxOf? v (rawCtxNames (fRbs ++ dms)) = some i)
    (hlook : subLookupRaw v outSub = some out) :
    ∃ val, (args' ++ imgs'.map Preterm.var)[i]? = some val ∧
      toPreterm? tgtNames out = some val := by
  have hArgsLen : args'.length = args.length := mapM_opt_length hArgsMap
  obtain ⟨hSubEq, _⟩ := zipDumImgsRaw_eq_rev_append hZipD
  rw [hSubEq] at hlook
  obtain ⟨b, hmem, hbnm⟩ := subLookupRaw_mem hlook
  rw [List.mem_append, List.mem_reverse] at hmem
  rcases hmem with hDum | hArg
  · obtain ⟨j, hjLt, hjEq⟩ := List.getElem_of_mem hDum
    rw [List.getElem_zip] at hjEq
    have hjD : j < dms.length := (Nat.lt_min.mp (by simpa using hjLt)).1
    have hjI : j < imgs.length := by
      have := (Nat.lt_min.mp (by simpa using hjLt)).2; simpa using this
    have hbEq : dms[j] = b := congrArg Prod.fst hjEq
    have heEq : TCalcSpec.Term.app "Var" [imgs[j]] = out := by simpa using congrArg Prod.snd hjEq
    have hjName : (rawCtxNames (fRbs ++ dms))[fRbs.length + j]? = some v := by
      rw [rawCtxNames_append, List.getElem?_append_right (by simp [rawCtxNames])]
      simp [rawCtxNames, List.getElem?_eq_getElem hjD, hbEq, hbnm]
    have hij := idxOf?_eq_some_of_nodup hNd hjName
    rw [hi] at hij
    cases hij
    obtain ⟨imgIdx, hImgGet, hImgIdx⟩ := mapM_opt_getElem? hImgsMap (List.getElem?_eq_getElem hjI)
    refine ⟨.var imgIdx, ?_, ?_⟩
    · rw [List.getElem?_append_right (by omega)]
      have hsub : fRbs.length + j - args'.length = j := by omega
      rw [hsub, List.getElem?_map, hImgGet]; rfl
    · rw [← heEq]; simp [toPreterm?, hImgIdx]
  · obtain ⟨j, hjLt, hjEq⟩ := List.getElem_of_mem hArg
    rw [List.getElem_zip] at hjEq
    have hjF : j < fRbs.length := (Nat.lt_min.mp (by simpa using hjLt)).1
    have hjA : j < args.length := (Nat.lt_min.mp (by simpa using hjLt)).2
    have hbEq : fRbs[j] = b := congrArg Prod.fst hjEq
    have heEq : args[j] = out := congrArg Prod.snd hjEq
    have hjName : (rawCtxNames (fRbs ++ dms))[j]? = some v := by
      rw [rawCtxNames_append, List.getElem?_append_left (by simp [rawCtxNames]; exact hjF)]
      simp [rawCtxNames, List.getElem?_eq_getElem hjF, hbEq, hbnm]
    have hij := idxOf?_eq_some_of_nodup hNd hjName
    rw [hi] at hij
    cases hij
    obtain ⟨val, hValGet, hValTr⟩ :=
      mapM_opt_getElem? hArgsMap (by rw [List.getElem?_eq_getElem hjA, heEq])
    exact ⟨val, by rw [List.getElem?_append_left (by omega)]; exact hValGet, hValTr⟩

/-! ## Bridge for binder-sensitive free variables (`fv-sub`) -/

/-- Invert `FreeSpine` along `Preterm.applyArgs`. -/
theorem freeSpine_applyArgs_inv {sig : TermSignature} {ctx : Context}
    {fn : Preterm} {args acc : List Preterm} {accFrees : List (Finset Nat)} {res : Finset Nat}
    (h : Preterm.FreeSpine sig ctx (Preterm.applyArgs fn args) acc accFrees res) :
    ∃ argFrees,
      List.Forall₂ (Preterm.FreeVars sig ctx) args argFrees ∧
      Preterm.FreeSpine sig ctx fn (args ++ acc) (argFrees ++ accFrees) res := by
  induction args generalizing fn acc accFrees with
  | nil => exact ⟨[], .nil, h⟩
  | cons a rest ih =>
      rw [Preterm.applyArgs] at h
      obtain ⟨restFrees, hRestRel, hHead⟩ := ih h
      cases hHead with
      | app hA hFn =>
          exact ⟨_ :: restFrees, .cons hA hRestRel, by simpa using hFn⟩

/-- Invert `FreeVars` on a saturated term application. -/
theorem freeVars_applyTerm_inv {sig : TermSignature} {ctx : Context}
    {sym : Nat} {args : List Preterm} {res : Finset Nat}
    (h : Preterm.FreeVars sig ctx (Preterm.applyArgs (.term sym) args) res) :
    ∃ decl freeSets contributed returned,
      sig sym = some decl ∧
      List.Forall₂ (Preterm.FitsBinder sig ctx) args decl.arguments ∧
      List.Forall₂ (Preterm.FreeVars sig ctx) args freeSets ∧
      FreeVariables.Contributions ctx decl.arguments args decl.arguments freeSets contributed ∧
      FreeVariables.Images ctx decl.arguments args decl.dependencies returned ∧
      res = contributed ∪ returned := by
  obtain ⟨argFrees, hFrees, hTerm⟩ := freeSpine_applyArgs_inv h
  simp only [List.append_nil] at hTerm
  cases hTerm with
  | term hSig hFits hContrib hImg =>
      exact ⟨_, argFrees, _, _, hSig, hFits, hFrees, hContrib, hImg, rfl⟩

/-- Exact invariant for `collect-imgs $pairs $ps $imgs`. -/
def CollectImgsRel (pairs : List (RawBinder × TTerm)) : List TTerm → List TTerm → Prop
  | [], [] => True
  | p :: ps, img :: imgs =>
      subLookupRaw p pairs = some (.app "Var" [img]) ∧ CollectImgsRel pairs ps imgs
  | _, _ => False

theorem collectImgsRel_images_sub
    {fRbs gRbs : List RawBinder} {args : List TTerm} {args' : List Preterm}
    {ds imgs : List TTerm} {imgSet : Finset Nat}
    (fNd : (rawCtxNames fRbs).Nodup)
    (hArgsMap : args.mapM (toPreterm? (rawCtxNames gRbs)) = some args')
    (hCol : CollectImgsRel (fRbs.zip args) ds imgs)
    (hImgs : FreeVariables.Images (toContext gRbs) (toContext fRbs) args'
      (toDepSet (rawCtxNames fRbs) ds) imgSet) :
    ∀ k ∈ imgSet, ∃ v ∈ imgs, idxOf? v (rawCtxNames gRbs) = some k := by
  intro k hk
  obtain ⟨pos, hposMem, hbi⟩ := (hImgs.members k).mp hk
  obtain ⟨d, hdMem, hdIdx⟩ := (mem_toDepSet_iff _ _ _).mp hposMem
  have hFind : ∃ img ∈ imgs, subLookupRaw d (fRbs.zip args) = some (.app "Var" [img]) := by
    clear hImgs hposMem hk
    induction ds generalizing imgs with
    | nil => cases hdMem
    | cons a rest ih =>
        cases imgs with
        | nil => exact False.elim hCol
        | cons im ims =>
            rcases List.mem_cons.mp hdMem with rfl | hm
            · exact ⟨im, List.mem_cons_self, hCol.1⟩
            · obtain ⟨im', him', hlk⟩ := ih hCol.2 hm
              exact ⟨im', List.mem_cons_of_mem _ him', hlk⟩
  obtain ⟨img, himgMem, hlk⟩ := hFind
  obtain ⟨val, hValGet, hValTr⟩ := subLookupRaw_zip_agree fNd hArgsMap hdIdx hlk
  have hArgEq := hbi.argument
  rw [hArgEq] at hValGet
  cases hValGet
  simp only [toPreterm?, Option.map_eq_some_iff, Preterm.var.injEq] at hValTr
  obtain ⟨k', hk', rfl⟩ := hValTr
  exact ⟨img, himgMem, hk'⟩

/-- Exact invariant for `fv-sub $G $allowed $e`. -/
def FvSubRel (sig : TermSignature) (gRbs : List RawBinder) (allowed : List TTerm)
    (e : TTerm) : Prop :=
  ∀ e' freeSet,
    toPreterm? (rawCtxNames gRbs) e = some e' →
    Preterm.FreeVars sig (toContext gRbs) e' freeSet →
    ∀ k ∈ freeSet, ∃ v ∈ allowed, idxOf? v (rawCtxNames gRbs) = some k

/-- Exact invariant for `fv-sub-args $G $all $allowed $ps`. -/
def FvSubArgsRel (sig : TermSignature) (gRbs : List RawBinder)
    (all : List (RawBinder × TTerm)) (allowed : List TTerm)
    (ps : List (RawBinder × TTerm)) : Prop :=
  ∀ (fRbs : List RawBinder) (fullArgs : List TTerm) (fullArgs' : List Preterm)
    (subArgs : List TTerm) (subFrees : List (Finset Nat)) (contributed : Finset Nat),
    (rawCtxNames fRbs).Nodup →
    all = fRbs.zip fullArgs →
    fullArgs.mapM (toPreterm? (rawCtxNames gRbs)) = some fullArgs' →
    ps.map Prod.snd = subArgs →
    (∃ subArgs', subArgs.mapM (toPreterm? (rawCtxNames gRbs)) = some subArgs' ∧
      List.Forall₂ (Preterm.FreeVars sig (toContext gRbs)) subArgs' subFrees) →
    FreeVariables.Contributions (toContext gRbs) (toContext fRbs) fullArgs'
      (toContextFrom (rawCtxNames fRbs) (ps.map Prod.fst)) subFrees contributed →
    ∀ k ∈ contributed, ∃ v ∈ allowed, idxOf? v (rawCtxNames gRbs) = some k

theorem fvSubRel_bound {sig : TermSignature} {gRbs : List RawBinder} {allowed : List TTerm}
    {y s : TTerm}
    (hlook : ctxLookupRaw y gRbs = some (.bound y s)) (hin : y ∈ allowed) :
    FvSubRel sig gRbs allowed (.app "Var" [y]) := by
  intro e' freeSet he' hfv k hk
  obtain ⟨iy, hiy, hget, _⟩ := ctxLookupRaw_toContext hlook
  simp only [toPreterm?, hiy, Option.map_some, Option.some.injEq] at he'
  subst he'
  cases hfv with
  | var hsup =>
      cases hsup with
      | bound hb =>
          simp only [Finset.mem_singleton] at hk
          subst hk
          exact ⟨y, hin, hiy⟩
      | regular hr =>
          simp only [toBinder] at hget
          rw [hget] at hr
          cases hr

theorem fvSubRel_reg {sig : TermSignature} {gRbs : List RawBinder} {allowed : List TTerm}
    {v s : TTerm} {ds : List TTerm}
    (hlook : ctxLookupRaw v gRbs = some (.reg v s ds))
    (hsub : ∀ d ∈ ds, d ∈ allowed) :
    FvSubRel sig gRbs allowed (.app "Var" [v]) := by
  intro e' freeSet he' hfv k hk
  obtain ⟨iv, hiv, hget, _⟩ := ctxLookupRaw_toContext hlook
  simp only [toPreterm?, hiv, Option.map_some, Option.some.injEq] at he'
  subst he'
  cases hfv with
  | var hsup =>
      cases hsup with
      | bound hb =>
          simp only [toBinder] at hget
          rw [hget] at hb
          cases hb
      | regular hr =>
          simp only [toBinder] at hget
          rw [hget] at hr
          cases hr
          obtain ⟨d, hd, hdi⟩ := (mem_toDepSet_iff _ _ _).mp hk
          exact ⟨d, hsub d hd, hdi⟩

theorem fvSubArgsRel_reg {sig : TermSignature} {gRbs : List RawBinder}
    {all rest : List (RawBinder × TTerm)} {allowed bimgs ds : List TTerm}
    {q s e : TTerm}
    (hCol : CollectImgsRel all ds bimgs)
    (hHead : FvSubRel sig gRbs (bimgs ++ allowed) e)
    (hTail : FvSubArgsRel sig gRbs all allowed rest) :
    FvSubArgsRel sig gRbs all allowed ((.reg q s ds, e) :: rest) := by
  intro fRbs fullArgs fullArgs' subArgs subFrees contributed fNd hAll hFullMap hSubEq
    ⟨subArgs', hSubMap, hSubFrees⟩ hContrib k hk
  subst hAll hSubEq
  simp only [List.map_cons, toContextFrom, toBinder] at hContrib
  cases hContrib with
  | regular hImg hRestC =>
      rename_i free bound restRes restFrees
      cases subArgs' with
      | nil => cases hSubFrees
      | cons a' as' =>
          cases hSubFrees with
          | cons hFreeA hFreeAs =>
              obtain ⟨ea', as0', ha, has0', hEq⟩ := (mapM_opt_cons_iff _ _ _ _).mp hSubMap
              cases hEq
              rcases Finset.mem_union.mp hk with hDiff | hRest
              · rcases Finset.mem_sdiff.mp hDiff with ⟨hkFree, hkNotBound⟩
                obtain ⟨v, hv, hvi⟩ := hHead a' free ha hFreeA k hkFree
                rcases List.mem_append.mp hv with hInB | hInA
                · exfalso
                  have hFindD : ∃ d ∈ ds,
                      subLookupRaw d (fRbs.zip fullArgs) = some (.app "Var" [v]) := by
                    have go : ∀ (xs ys : List TTerm), CollectImgsRel (fRbs.zip fullArgs) xs ys →
                        v ∈ ys → ∃ d ∈ xs,
                          subLookupRaw d (fRbs.zip fullArgs) = some (.app "Var" [v]) := by
                      intro xs
                      induction xs with
                      | nil => intro ys hc hv'; cases ys <;> [cases hv'; exact False.elim hc]
                      | cons d0 ds0 ih =>
                          intro ys hc hv'
                          cases ys with
                          | nil => exact False.elim hc
                          | cons b0 bs0 =>
                              rcases List.mem_cons.mp hv' with rfl | hb'
                              · exact ⟨d0, List.mem_cons_self, hc.1⟩
                              · obtain ⟨d', hd', hlk⟩ := ih bs0 hc.2 hb'
                                exact ⟨d', List.mem_cons_of_mem _ hd', hlk⟩
                    exact go ds bimgs hCol hInB
                  obtain ⟨d, hdMem, hdlk⟩ := hFindD
                  obtain ⟨bd, hbdMem, hbdNm⟩ := subLookupRaw_mem hdlk
                  have hdInNames : d ∈ rawCtxNames fRbs :=
                    List.mem_map.mpr ⟨bd, (List.of_mem_zip hbdMem).1, hbdNm⟩
                  obtain ⟨pos, hposIdx⟩ := idxOf?_isSome_of_mem hdInNames
                  have hposDep : pos ∈ toDepSet (rawCtxNames fRbs) ds :=
                    (mem_toDepSet_iff _ _ _).mpr ⟨d, hdMem, hposIdx⟩
                  obtain ⟨imgK, hbi⟩ := hImg.defined pos hposDep
                  obtain ⟨val, hValGet, hValTr⟩ :=
                    subLookupRaw_zip_agree fNd hFullMap hposIdx hdlk
                  rw [hbi.argument] at hValGet
                  cases hValGet
                  simp only [toPreterm?, hvi, Option.map_some, Option.some.injEq,
                    Preterm.var.injEq] at hValTr
                  subst hValTr
                  exact hkNotBound ((hImg.members k).mpr ⟨pos, hposDep, hbi⟩)
                · exact ⟨v, hInA, hvi⟩
              · exact hTail fRbs fullArgs fullArgs' (rest.map Prod.snd) restFrees restRes
                  fNd rfl hFullMap rfl ⟨as', has0', hFreeAs⟩ hRestC k hRest

theorem fvSubRel_app {sig : TermSignature} {gRbs fRbs : List RawBinder}
    {allowed rdeps rimgs argsList : List TTerm} {c rs args : TTerm}
    (fNd : (rawCtxNames fRbs).Nodup)
    (hSig : sig (encTermNat c) =
      some ⟨toContext fRbs, encTermNat rs, toDepSet (rawCtxNames fRbs) rdeps⟩)
    (hList : toList? args = some argsList)
    (hLen : fRbs.length = argsList.length)
    (hCol : CollectImgsRel (fRbs.zip argsList) rdeps rimgs)
    (hSub : ∀ v ∈ rimgs, v ∈ allowed)
    (hArgs : FvSubArgsRel sig gRbs (fRbs.zip argsList) allowed (fRbs.zip argsList)) :
    FvSubRel sig gRbs allowed (.app "TApp" [c, args]) := by
  intro e' freeSet he' hfv k hk
  simp only [toPreterm?, Option.map_eq_some_iff] at he'
  obtain ⟨args', hSpine, rfl⟩ := he'
  obtain ⟨argsList2, hList2, hMap⟩ := (toPretermSpine?_eq_mapM _ _ _).mp hSpine
  rw [hList] at hList2
  cases hList2
  obtain ⟨decl, freeSets, contributed, returned, hSig2, _, hFrees, hContrib, hImg, hEq⟩ :=
    freeVars_applyTerm_inv hfv
  rw [hSig] at hSig2
  cases hSig2
  subst hEq
  rcases Finset.mem_union.mp hk with hC | hR
  · have hMapFst : (fRbs.zip argsList).map Prod.fst = fRbs :=
      List.map_fst_zip (Nat.le_of_eq hLen)
    have hMapSnd : (fRbs.zip argsList).map Prod.snd = argsList :=
      List.map_snd_zip (Nat.le_of_eq hLen.symm)
    exact hArgs fRbs argsList args' argsList freeSets contributed fNd rfl hMap hMapSnd
      ⟨args', hMap, hFrees⟩ (by rw [hMapFst]; exact hContrib) k hC
  · obtain ⟨v, hv, hvi⟩ := collectImgsRel_images_sub fNd hMap hCol hImg k hR
    exact ⟨v, hSub v hv, hvi⟩

theorem termDecl_dependenciesBound_of_admissible {sorts : SortSignature} {decl : TermDecl}
    (h : TermDecl.Admissible sorts decl) : decl.DependenciesBound := by
  refine ⟨h.dependencies, ?_⟩
  have go : ∀ (init rest : Context),
      (∀ s ds, Binder.regular s ds ∈ init → ∀ i ∈ ds, ∃ bs, init[i]? = some (.bound bs)) →
      Context.Extension sorts init rest →
      ∀ s ds, Binder.regular s ds ∈ init ++ rest →
        ∀ i ∈ ds, ∃ bs, (init ++ rest)[i]? = some (.bound bs) := by
    intro init rest hInit hExt
    induction hExt with
    | nil _ => simpa using hInit
    | @cons init b rem hAdm _ ih =>
        have hInit' : ∀ s ds, Binder.regular s ds ∈ init ++ [b] →
            ∀ i ∈ ds, ∃ bs, (init ++ [b])[i]? = some (.bound bs) := by
          intro s ds hm i hi
          rcases List.mem_append.mp hm with h1 | h2
          · obtain ⟨bs, hbs⟩ := hInit s ds h1 i hi
            have hlt := (List.getElem?_eq_some_iff.mp hbs).1
            exact ⟨bs, by rw [List.getElem?_append_left hlt]; exact hbs⟩
          · simp only [List.mem_singleton] at h2
            subst h2
            cases hAdm with
            | regular _ hbd =>
                obtain ⟨bs, hbs⟩ := hbd i hi
                have hlt := (List.getElem?_eq_some_iff.mp hbs).1
                exact ⟨bs, by rw [List.getElem?_append_left hlt]; exact hbs⟩
        simpa [List.append_assoc] using ih hInit'
  simpa using go [] decl.arguments (fun _ _ hm => by cases hm) h.context

/-! ## Alpha-equivalence and injective dummy-matching bridges -/

/-- First-match forward lookup in a renaming association list (`ren-lookup`). -/
def renLookup (sv : TTerm) : List (TTerm × TTerm) → Option TTerm
  | [] => none
  | (a, b) :: rest => if termEqB sv a then some b else renLookup sv rest

/-- First-match reverse lookup in a renaming association list (`ren-rev-lookup`). -/
def renRevLookup (pv : TTerm) : List (TTerm × TTerm) → Option TTerm
  | [] => none
  | (a, b) :: rest => if termEqB pv b then some a else renRevLookup pv rest

/-- First-match dummy-sort lookup (`dum-sort`). -/
def dumSortRaw (d : TTerm) : List RawBinder → Option TTerm
  | [] => none
  | .bound w s :: rest => if termEqB d w then some s else dumSortRaw d rest
  | .reg _ _ _ :: _ => none

theorem renLookup_mem_iff_nodup {ren : List (TTerm × TTerm)} {sv pv : TTerm}
    (hNd : (ren.map Prod.fst).Nodup) :
    renLookup sv ren = some pv ↔ (sv, pv) ∈ ren := by
  induction ren with
  | nil => simp [renLookup]
  | cons hd rest ih =>
      rcases hd with ⟨a, b⟩
      rw [List.map_cons, List.nodup_cons] at hNd
      simp only [renLookup, List.mem_cons, Prod.mk.injEq]
      split
      · next h =>
          have r := (termEqB_eq_true sv a).mp h
          subst r
          constructor
          · intro heq; cases heq; exact .inl ⟨rfl, rfl⟩
          · rintro (⟨_, rfl⟩ | hm)
            · rfl
            · exact absurd (List.mem_map.mpr ⟨(sv, pv), hm, rfl⟩) hNd.1
      · next h =>
          have hne := (termEqB_eq_false sv a).mp (Bool.eq_false_iff.mpr h)
          rw [ih hNd.2]
          constructor
          · exact .inr
          · rintro (⟨heq, _⟩ | hm)
            · exact absurd heq hne
            · exact hm

theorem renRevLookup_mem_iff_nodup {ren : List (TTerm × TTerm)} {sv pv : TTerm}
    (hNd : (ren.map Prod.snd).Nodup) :
    renRevLookup pv ren = some sv ↔ (sv, pv) ∈ ren := by
  induction ren with
  | nil => simp [renRevLookup]
  | cons hd rest ih =>
      rcases hd with ⟨a, b⟩
      rw [List.map_cons, List.nodup_cons] at hNd
      simp only [renRevLookup, List.mem_cons, Prod.mk.injEq]
      split
      · next h =>
          have r := (termEqB_eq_true pv b).mp h
          subst r
          constructor
          · intro heq; cases heq; exact .inl ⟨rfl, rfl⟩
          · rintro (⟨rfl, _⟩ | hm)
            · rfl
            · exact absurd (List.mem_map.mpr ⟨(sv, pv), hm, rfl⟩) hNd.1
      · next h =>
          have hne := (termEqB_eq_false pv b).mp (Bool.eq_false_iff.mpr h)
          rw [ih hNd.2]
          constructor
          · exact .inr
          · rintro (⟨_, heq⟩ | hm)
            · exact absurd heq hne
            · exact hm

theorem dumSortRaw_sound {dms : List RawBinder} {d s : TTerm}
    (h : dumSortRaw d dms = some s) :
    ∃ i, idxOf? d (rawCtxNames dms) = some i ∧ dms[i]? = some (.bound d s) := by
  induction dms with
  | nil => simp [dumSortRaw] at h
  | cons b rest ih =>
      cases b with
      | reg _ _ _ => simp [dumSortRaw] at h
      | bound w sw =>
          simp only [dumSortRaw] at h
          split at h
          · next heq =>
              have r := (termEqB_eq_true d w).mp heq
              subst r; cases h
              exact ⟨0, by simp [rawCtxNames, RawBinder.name, idxOf?], rfl⟩
          · next hne =>
              obtain ⟨j, hj, hget⟩ := ih h
              have hf : termEqB d w = false := Bool.eq_false_iff.mpr hne
              exact ⟨j + 1, by
                simp only [rawCtxNames, List.map_cons, RawBinder.name, idxOf?, hf,
                  Bool.false_eq_true, ↓reduceIte]
                exact congrArg (Option.map (· + 1)) hj,
                by simpa using hget⟩

/-- Exact relation for `alpha-binders $ren $sbs $pbs $out`. -/
inductive AlphaBindersRel :
    List (TTerm × TTerm) → List RawBinder → List RawBinder → List (TTerm × TTerm) → Prop where
  | nil (ren) : AlphaBindersRel ren [] [] ren
  | bound {ren out sv pv s srs prs} :
      AlphaBindersRel ((sv, pv) :: ren) srs prs out →
      AlphaBindersRel ren (.bound sv s :: srs) (.bound pv s :: prs) out
  | reg {ren out sv pv s sds pds srs prs} :
      (∀ d ∈ sds, ∃ p, renLookup d ren = some p ∧ p ∈ pds) →
      (∀ p ∈ pds, ∃ d, renRevLookup p ren = some d ∧ d ∈ sds) →
      AlphaBindersRel ((sv, pv) :: ren) srs prs out →
      AlphaBindersRel ren (.reg sv s sds :: srs) (.reg pv s pds :: prs) out

theorem alphaVars_depSet_eq {sNames pNames sds pds : List TTerm}
    {ren : List (TTerm × TTerm)}
    (hLen : sNames.length = pNames.length)
    (hSNd : sNames.Nodup) (hPNd : pNames.Nodup)
    (hRen : ren = (sNames.zip pNames).reverse)
    (hFwd : ∀ d ∈ sds, ∃ p, renLookup d ren = some p ∧ p ∈ pds)
    (hRev : ∀ p ∈ pds, ∃ d, renRevLookup p ren = some d ∧ d ∈ sds) :
    toDepSet sNames sds = toDepSet pNames pds := by
  have hFstNd : (ren.map Prod.fst).Nodup := by
    rw [hRen, List.map_reverse, List.map_fst_zip (Nat.le_of_eq hLen)]
    exact List.nodup_reverse.mpr hSNd
  have hSndNd : (ren.map Prod.snd).Nodup := by
    rw [hRen, List.map_reverse, List.map_snd_zip (Nat.le_of_eq hLen.symm)]
    exact List.nodup_reverse.mpr hPNd
  have hMemZip : ∀ a b, (a, b) ∈ ren ↔ ∃ (i : Nat), sNames[i]? = some a ∧ pNames[i]? = some b := by
    intro a b
    rw [hRen, List.mem_reverse]
    constructor
    · intro hm
      obtain ⟨i, hiLt, hiEq⟩ := List.getElem_of_mem hm
      rw [List.getElem_zip] at hiEq
      have hiS : i < sNames.length := (Nat.lt_min.mp (by simpa using hiLt)).1
      have hiP : i < pNames.length := (Nat.lt_min.mp (by simpa using hiLt)).2
      rcases Prod.mk.inj hiEq with ⟨h1, h2⟩
      exact ⟨i, by rw [List.getElem?_eq_getElem hiS, h1],
                by rw [List.getElem?_eq_getElem hiP, h2]⟩
    · rintro ⟨i, hs, hp⟩
      exact List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hs, hp⟩)
  ext i
  simp only [mem_toDepSet_iff]
  constructor
  · rintro ⟨d, hd, hdi⟩
    obtain ⟨p, hlk, hpMem⟩ := hFwd d hd
    have hm := (renLookup_mem_iff_nodup hFstNd).mp hlk
    obtain ⟨j, hjs, hjp⟩ := (hMemZip d p).mp hm
    have hij := idxOf?_eq_some_of_nodup hSNd hjs
    rw [hdi] at hij; cases hij
    exact ⟨p, hpMem, idxOf?_eq_some_of_nodup hPNd hjp⟩
  · rintro ⟨p, hp, hpi⟩
    obtain ⟨d, hlk, hdMem⟩ := hRev p hp
    have hm := (renRevLookup_mem_iff_nodup hSndNd).mp hlk
    obtain ⟨j, hjs, hjp⟩ := (hMemZip d p).mp hm
    have hij := idxOf?_eq_some_of_nodup hPNd hjp
    rw [hpi] at hij; cases hij
    exact ⟨d, hdMem, idxOf?_eq_some_of_nodup hSNd hjs⟩

theorem alphaBinders_aux
    {sPref pPref sRest pRest : List RawBinder} {ren out : List (TTerm × TTerm)}
    (hLen : sPref.length = pPref.length)
    (hSNd : (rawCtxNames (sPref ++ sRest)).Nodup)
    (hPNd : (rawCtxNames (pPref ++ pRest)).Nodup)
    (hRen : ren = ((rawCtxNames sPref).zip (rawCtxNames pPref)).reverse)
    (hRel : AlphaBindersRel ren sRest pRest out) :
    sRest.length = pRest.length ∧
      out = ((rawCtxNames (sPref ++ sRest)).zip (rawCtxNames (pPref ++ pRest))).reverse ∧
      toContextFrom (rawCtxNames (sPref ++ sRest)) sRest =
        toContextFrom (rawCtxNames (pPref ++ pRest)) pRest := by
  induction hRel generalizing sPref pPref with
  | nil _ =>
      refine ⟨rfl, by simpa using hRen, rfl⟩
  | @bound ren0 out0 sv pv s srs prs htail ih =>
      have hSNd' : (rawCtxNames ((sPref ++ [.bound sv s]) ++ srs)).Nodup := by
        simpa [List.append_assoc] using hSNd
      have hPNd' : (rawCtxNames ((pPref ++ [.bound pv s]) ++ prs)).Nodup := by
        simpa [List.append_assoc] using hPNd
      have hRen' : (sv, pv) :: ren0 =
          ((rawCtxNames (sPref ++ [.bound sv s])).zip
            (rawCtxNames (pPref ++ [.bound pv s]))).reverse := by
        rw [rawCtxNames_append, rawCtxNames_append,
            List.zip_append (by simpa [rawCtxNames] using hLen)]
        simp [rawCtxNames, RawBinder.name, hRen]
      obtain ⟨hl, ho, hctx⟩ := ih (by simp [hLen]) hSNd' hPNd' hRen'
      refine ⟨by simp [hl], by simpa [List.append_assoc] using ho, ?_⟩
      simp only [toContextFrom, List.map_cons, toBinder]
      congr 1
      simpa [toContextFrom, List.append_assoc] using hctx
  | @reg ren0 out0 sv pv s sds pds srs prs hFwd hRev htail ih =>
      have hSNd' : (rawCtxNames ((sPref ++ [.reg sv s sds]) ++ srs)).Nodup := by
        simpa [List.append_assoc] using hSNd
      have hPNd' : (rawCtxNames ((pPref ++ [.reg pv s pds]) ++ prs)).Nodup := by
        simpa [List.append_assoc] using hPNd
      have hRen' : (sv, pv) :: ren0 =
          ((rawCtxNames (sPref ++ [.reg sv s sds])).zip
            (rawCtxNames (pPref ++ [.reg pv s pds]))).reverse := by
        rw [rawCtxNames_append, rawCtxNames_append,
            List.zip_append (by simpa [rawCtxNames] using hLen)]
        simp [rawCtxNames, RawBinder.name, hRen]
      have hPrefSNd : (rawCtxNames sPref).Nodup := by
        rw [rawCtxNames_append] at hSNd; exact (List.nodup_append.mp hSNd).1
      have hPrefPNd : (rawCtxNames pPref).Nodup := by
        rw [rawCtxNames_append] at hPNd; exact (List.nodup_append.mp hPNd).1
      have hDepPref : toDepSet (rawCtxNames sPref) sds = toDepSet (rawCtxNames pPref) pds :=
        alphaVars_depSet_eq (by simpa [rawCtxNames] using hLen) hPrefSNd hPrefPNd hRen hFwd hRev
      have hSdsIn : ∀ d ∈ sds, d ∈ rawCtxNames sPref := by
        intro d hd
        obtain ⟨p, hlk, _⟩ := hFwd d hd
        have hFstNd : (ren0.map Prod.fst).Nodup := by
          rw [hRen, List.map_reverse,
              List.map_fst_zip (Nat.le_of_eq (by simpa [rawCtxNames] using hLen))]
          exact List.nodup_reverse.mpr hPrefSNd
        have hm := (renLookup_mem_iff_nodup hFstNd).mp hlk
        rw [hRen, List.mem_reverse] at hm
        exact (List.of_mem_zip hm).1
      have hPdsIn : ∀ p ∈ pds, p ∈ rawCtxNames pPref := by
        intro p hp
        obtain ⟨d, hlk, _⟩ := hRev p hp
        have hSndNd : (ren0.map Prod.snd).Nodup := by
          rw [hRen, List.map_reverse,
              List.map_snd_zip (Nat.le_of_eq (by simpa [rawCtxNames] using hLen.symm))]
          exact List.nodup_reverse.mpr hPrefPNd
        have hm := (renRevLookup_mem_iff_nodup hSndNd).mp hlk
        rw [hRen, List.mem_reverse] at hm
        exact (List.of_mem_zip hm).2
      have hDepFull :
          toDepSet (rawCtxNames (sPref ++ .reg sv s sds :: srs)) sds =
            toDepSet (rawCtxNames (pPref ++ .reg pv s pds :: prs)) pds := by
        rw [rawCtxNames_append, rawCtxNames_append,
            toDepSet_append_left hSdsIn, toDepSet_append_left hPdsIn, hDepPref]
      obtain ⟨hl, ho, hctx⟩ := ih (by simp [hLen]) hSNd' hPNd' hRen'
      refine ⟨by simp [hl], by simpa [List.append_assoc] using ho, ?_⟩
      simp only [toContextFrom, List.map_cons, toBinder, hDepFull]
      congr 1
      simpa [toContextFrom, List.append_assoc] using hctx

/-- Main `alpha-binders` soundness: yields equal lengths, exact reversed-zip renaming,
    and **literal `Kernel.Context` equality** `toContext sbs = toContext pbs`. -/
theorem alphaBinders_sound {sbs pbs : List RawBinder} {out : List (TTerm × TTerm)}
    (hSNd : (rawCtxNames sbs).Nodup) (hPNd : (rawCtxNames pbs).Nodup)
    (hRel : AlphaBindersRel [] sbs pbs out) :
    sbs.length = pbs.length ∧
      out = ((rawCtxNames sbs).zip (rawCtxNames pbs)).reverse ∧
      toContext sbs = toContext pbs :=
  alphaBinders_aux (sPref := []) (pPref := []) rfl hSNd hPNd rfl hRel

/-- Invariant on a concrete dummy-renaming extension `dmap` backing `(ren, used)`. -/
structure DummyRenMapOk (sbs pbs sdms pdms : List RawBinder)
    (dmap : List (TTerm × TTerm)) (ren : List (TTerm × TTerm)) (used : List TTerm) : Prop where
  renEq : ren = dmap ++ ((rawCtxNames sbs).zip (rawCtxNames pbs)).reverse
  usedEq : used = dmap.map Prod.snd
  fstNd : (dmap.map Prod.fst).Nodup
  sndNd : (dmap.map Prod.snd).Nodup
  entriesOk : ∀ sv pv, (sv, pv) ∈ dmap →
    ∃ s, dumSortRaw sv sdms = some s ∧ dumSortRaw pv pdms = some s

/-- Existential invariant on the `(ren, used)` state threaded through `alpha-expr-d`. -/
def DummyRenStateOk (sbs pbs sdms pdms : List RawBinder)
    (ren : List (TTerm × TTerm)) (used : List TTerm) : Prop :=
  ∃ dmap, DummyRenMapOk sbs pbs sdms pdms dmap ren used

mutual
/-- Exact relation for `alpha-expr-d $sdms $pdms ($ren, $used) $se $pe ($ren', $used')`. -/
inductive AlphaExprDRel (sdms pdms : List RawBinder) :
    (List (TTerm × TTerm) × List TTerm) → TTerm → TTerm →
    (List (TTerm × TTerm) × List TTerm) → Prop where
  | bound {ren used sv pv} :
      renLookup sv ren = some pv →
      AlphaExprDRel sdms pdms (ren, used) (.app "Var" [sv]) (.app "Var" [pv]) (ren, used)
  | dum {ren used sv pv s} :
      (∀ w q, (w, q) ∈ ren → sv ≠ w) →
      dumSortRaw sv sdms = some s →
      dumSortRaw pv pdms = some s →
      pv ∉ used →
      AlphaExprDRel sdms pdms (ren, used) (.app "Var" [sv]) (.app "Var" [pv])
        ((sv, pv) :: ren, pv :: used)
  | app {st out c sas pas ses pes} :
      toList? sas = some ses →
      toList? pas = some pes →
      AlphaExprsDRel sdms pdms st ses pes out →
      AlphaExprDRel sdms pdms st (.app "TApp" [c, sas]) (.app "TApp" [c, pas]) out

/-- Exact relation for `alpha-exprs-d`. -/
inductive AlphaExprsDRel (sdms pdms : List RawBinder) :
    (List (TTerm × TTerm) × List TTerm) → List TTerm → List TTerm →
    (List (TTerm × TTerm) × List TTerm) → Prop where
  | nil (st) : AlphaExprsDRel sdms pdms st [] [] st
  | cons {st st1 out se pe ses pes} :
      AlphaExprDRel sdms pdms st se pe st1 →
      AlphaExprsDRel sdms pdms st1 ses pes out →
      AlphaExprsDRel sdms pdms st (se :: ses) (pe :: pes) out
end

/-- Parameter-only `alpha-expr-d nil nil` guarantees **literal `Kernel.Preterm` equality**! -/
theorem alphaExpr_nodum_eq {sNames pNames : List TTerm} {ren : List (TTerm × TTerm)}
    {used : List TTerm} {st' : List (TTerm × TTerm) × List TTerm}
    {se pe : TTerm} {pe' : Preterm}
    (hLen : sNames.length = pNames.length)
    (hSNd : sNames.Nodup) (hPNd : pNames.Nodup)
    (hRen : ren = (sNames.zip pNames).reverse)
    (hRel : AlphaExprDRel [] [] (ren, used) se pe st')
    (hPe : toPreterm? pNames pe = some pe') :
    st' = (ren, used) ∧ toPreterm? sNames se = some pe' := by
  have hFstNd : (ren.map Prod.fst).Nodup := by
    rw [hRen, List.map_reverse, List.map_fst_zip (Nat.le_of_eq hLen)]
    exact List.nodup_reverse.mpr hSNd
  have go : ∀ {st1 st2 : List (TTerm × TTerm) × List TTerm} {a b : TTerm},
      AlphaExprDRel [] [] st1 a b st2 →
      st1.1 = ren →
      ∀ {b' : Preterm}, toPreterm? pNames b = some b' →
      st2 = st1 ∧ toPreterm? sNames a = some b' := by
    intro st1 st2 a b hr
    induction hr using AlphaExprDRel.rec
        (motive_2 := fun s1 xs ys s2 _ =>
          s1.1 = ren → ∀ {ys' : List Preterm}, ys.mapM (toPreterm? pNames) = some ys' →
          s2 = s1 ∧ xs.mapM (toPreterm? sNames) = some ys') with
    | @bound ren1 used1 sv pv hlk =>
        intro hEq b' hb'
        subst hEq
        have hm := (renLookup_mem_iff_nodup hFstNd).mp hlk
        rw [hRen, List.mem_reverse] at hm
        obtain ⟨i, hiLt, hiEq⟩ := List.getElem_of_mem hm
        rw [List.getElem_zip] at hiEq
        have hiS : i < sNames.length := (Nat.lt_min.mp (by simpa using hiLt)).1
        have hiP : i < pNames.length := (Nat.lt_min.mp (by simpa using hiLt)).2
        rcases Prod.mk.inj hiEq with ⟨h1, h2⟩
        have hsi : idxOf? sv sNames = some i :=
          idxOf?_eq_some_of_nodup hSNd (by rw [List.getElem?_eq_getElem hiS, h1])
        have hpi : idxOf? pv pNames = some i :=
          idxOf?_eq_some_of_nodup hPNd (by rw [List.getElem?_eq_getElem hiP, h2])
        simp only [toPreterm?, hpi, Option.map_some, Option.some.injEq] at hb'
        subst hb'
        exact ⟨rfl, by simp [toPreterm?, hsi]⟩
    | dum _ hsd _ _ => simp [dumSortRaw] at hsd
    | @app s1 s2 c sas pas ses pes hsas hpas _ ih =>
        intro hEq b' hb'
        simp only [toPreterm?, Option.map_eq_some_iff] at hb'
        obtain ⟨ps', hsp, rfl⟩ := hb'
        obtain ⟨pes2, hpas2, hmap⟩ := (toPretermSpine?_eq_mapM _ _ _).mp hsp
        rw [hpas] at hpas2; cases hpas2
        obtain ⟨hsEq, hSMap⟩ := ih hEq hmap
        have hSSpine := (toPretermSpine?_eq_mapM sNames sas ps').mpr ⟨ses, hsas, hSMap⟩
        exact ⟨hsEq, by simp [toPreterm?, hSSpine]⟩
    | nil _ =>
        rename_i _ ys' hys'
        simp at hys'; subst hys'
        exact ⟨rfl, rfl⟩
    | cons _ _ ih1 ih2 =>
        rename_i hEq ys' hys'
        obtain ⟨pe0', rest', hpe0, hrest', rfl⟩ := (mapM_opt_cons_iff _ _ _ _).mp hys'
        obtain ⟨h1, hse0⟩ := ih1 hEq hpe0
        subst h1
        obtain ⟨h2, hses0⟩ := ih2 hEq hrest'
        exact ⟨h2, (mapM_opt_cons_iff _ _ _ _).mpr ⟨pe0', rest', hse0, hses0, rfl⟩⟩
  exact go hRel rfl hPe

/-- Parameter-only `alpha-exprs-d nil nil` guarantees literal `List Preterm` equality. -/
theorem alphaExprs_nodum_eq {sNames pNames : List TTerm} {ren : List (TTerm × TTerm)}
    {used : List TTerm} {st' : List (TTerm × TTerm) × List TTerm}
    {ses pes : List TTerm} {pes' : List Preterm}
    (hLen : sNames.length = pNames.length)
    (hSNd : sNames.Nodup) (hPNd : pNames.Nodup)
    (hRen : ren = (sNames.zip pNames).reverse)
    (hRel : AlphaExprsDRel [] [] (ren, used) ses pes st')
    (hPes : pes.mapM (toPreterm? pNames) = some pes') :
    ses.mapM (toPreterm? sNames) = some pes' := by
  have go : ∀ {s1 s2 : List (TTerm × TTerm) × List TTerm} {xs ys : List TTerm},
      AlphaExprsDRel [] [] s1 xs ys s2 → s1.1 = ren →
      ∀ {ys' : List Preterm}, ys.mapM (toPreterm? pNames) = some ys' →
        xs.mapM (toPreterm? sNames) = some ys' := by
    intro s1 s2 xs ys hr
    induction hr using AlphaExprsDRel.rec
        (motive_1 := fun t1 a b t2 _ =>
          t1.1 = ren → ∀ {b' : Preterm}, toPreterm? pNames b = some b' →
            t2 = t1 ∧ toPreterm? sNames a = some b') with
    | @bound ren1 used1 sv pv hlk =>
        rename_i hEq b' hb'
        dsimp only at hEq
        exact alphaExpr_nodum_eq hLen hSNd hPNd (hEq ▸ hRen) (.bound hlk) hb'
    | dum _ hsd _ _ => simp [dumSortRaw] at hsd
    | @app st1 st2 c sas pas ses0 pes0 h1 h2 h3 _ =>
        rename_i hEq b' hb'
        rcases st1 with ⟨r1, u1⟩
        dsimp only at hEq
        exact alphaExpr_nodum_eq hLen hSNd hPNd (hEq ▸ hRen) (.app h1 h2 h3) hb'
    | nil _ =>
        intro _ ys' hys'
        simp at hys'; subst hys'; rfl
    | cons _ _ ih1 ih2 =>
        intro hEq ys' hys'
        obtain ⟨y', rest', hy', hrest', rfl⟩ := (mapM_opt_cons_iff _ _ _ _).mp hys'
        obtain ⟨hst, hx'⟩ := ih1 hEq hy'
        subst hst
        exact (mapM_opt_cons_iff _ _ _ _).mpr ⟨y', rest', hx', ih2 hEq hrest', rfl⟩
  exact go hRel rfl hPes

/-- Concrete definition `alpha-expr-d` produces a valid `DefBodyAlphaMatches`. -/
theorem alphaExpr_dum_sound {sbs pbs sdms pdms : List RawBinder}
    {ren0 : List (TTerm × TTerm)} {stOut : List (TTerm × TTerm) × List TTerm}
    {sbody pbody : TTerm} {pbody' : Preterm}
    (hLen : sbs.length = pbs.length)
    (hSNd : (rawCtxNames sbs ++ rawCtxNames sdms).Nodup)
    (hPNd : (rawCtxNames pbs ++ rawCtxNames pdms).Nodup)
    (hRen0 : ren0 = ((rawCtxNames sbs).zip (rawCtxNames pbs)).reverse)
    (hRel : AlphaExprDRel sdms pdms (ren0, []) sbody pbody stOut)
    (hPbody : toPreterm? (rawCtxNames pbs ++ rawCtxNames pdms) pbody = some pbody') :
    ∃ sbody',
      toPreterm? (rawCtxNames sbs ++ rawCtxNames sdms) sbody = some sbody' ∧
      DefBodyAlphaMatches sbs.length ⟨dummySortsOf sdms, sbody'⟩ ⟨dummySortsOf pdms, pbody'⟩ := by
  let sAll := rawCtxNames sbs ++ rawCtxNames sdms
  let pAll := rawCtxNames pbs ++ rawCtxNames pdms
  have hSbsNd : (rawCtxNames sbs).Nodup := (List.nodup_append.mp hSNd).1
  have hSdmsNd : (rawCtxNames sdms).Nodup := (List.nodup_append.mp hSNd).2.1
  have hSDisj : ∀ a ∈ rawCtxNames sbs, a ∉ rawCtxNames sdms :=
    fun a ha hb => (List.nodup_append.mp hSNd).2.2 a ha a hb rfl
  have hPbsNd : (rawCtxNames pbs).Nodup := (List.nodup_append.mp hPNd).1
  have hPdmsNd : (rawCtxNames pdms).Nodup := (List.nodup_append.mp hPNd).2.1
  have hPDisj : ∀ a ∈ rawCtxNames pbs, a ∉ rawCtxNames pdms :=
    fun a ha hb => (List.nodup_append.mp hPNd).2.2 a ha a hb rfl
  have hZipLen : (rawCtxNames sbs).length = (rawCtxNames pbs).length := by
    simp [rawCtxNames, hLen]
  have hStatePres : ∀ {st1 st2 : List (TTerm × TTerm) × List TTerm} {a b : TTerm},
      AlphaExprDRel sdms pdms st1 a b st2 →
      DummyRenStateOk sbs pbs sdms pdms st1.1 st1.2 →
      DummyRenStateOk sbs pbs sdms pdms st2.1 st2.2 ∧
        (∀ p, p ∈ st1.1 → p ∈ st2.1) ∧
        (∀ {b'}, toPreterm? pAll b = some b' →
          ∃ a', toPreterm? sAll a = some a' ∧
            ∀ (f : Nat → Option Nat),
              (∀ sv pv is ip, (sv, pv) ∈ st2.1 →
                idxOf? sv sAll = some is → idxOf? pv pAll = some ip → f is = some ip) →
              Preterm.Substitutes (fun i => (f i).map Preterm.var) a' b') := by
    intro st1 st2 a b hr
    induction hr using AlphaExprDRel.rec
        (motive_2 := fun s1 xs ys s2 _ =>
          DummyRenStateOk sbs pbs sdms pdms s1.1 s1.2 →
          DummyRenStateOk sbs pbs sdms pdms s2.1 s2.2 ∧
            (∀ p, p ∈ s1.1 → p ∈ s2.1) ∧
            (∀ {ys'}, ys.mapM (toPreterm? pAll) = some ys' →
              ∃ xs', xs.mapM (toPreterm? sAll) = some xs' ∧
                ∀ (f : Nat → Option Nat),
                  (∀ sv pv is ip, (sv, pv) ∈ s2.1 →
                    idxOf? sv sAll = some is → idxOf? pv pAll = some ip → f is = some ip) →
                  List.Forall₂ (Preterm.Substitutes (fun i => (f i).map Preterm.var)) xs' ys')) with
    | @bound ren1 used1 sv pv hlk =>
        rintro ⟨dmap, hOk⟩
        have hReq : ren1 = dmap ++ ((rawCtxNames sbs).zip (rawCtxNames pbs)).reverse := hOk.renEq
        have hFstNd : (ren1.map Prod.fst).Nodup := by
          rw [hReq, List.map_append, List.map_reverse,
              List.map_fst_zip (Nat.le_of_eq hZipLen), List.nodup_append]
          refine ⟨hOk.fstNd, List.nodup_reverse.mpr hSbsNd, ?_⟩
          intro x hx y hy heq
          subst heq
          obtain ⟨⟨x0, q0⟩, hmem, hfst⟩ := List.mem_map.mp hx
          simp only at hfst; subst hfst
          obtain ⟨s, hsd, _⟩ := hOk.entriesOk x0 q0 hmem
          obtain ⟨idx, hidx, _⟩ := dumSortRaw_sound hsd
          exact hSDisj x0 (List.mem_reverse.mp hy) (List.mem_of_getElem? (idxOf?_getElem? hidx))
        have hMem : (sv, pv) ∈ ren1 := (renLookup_mem_iff_nodup hFstNd).mp hlk
        have hSvIn : sv ∈ sAll := by
          rw [hReq, List.mem_append, List.mem_reverse] at hMem
          rcases hMem with hd | hz
          · obtain ⟨_, hsd, _⟩ := hOk.entriesOk sv pv hd
            obtain ⟨idx, hidx, _⟩ := dumSortRaw_sound hsd
            exact List.mem_append_right _ (List.mem_of_getElem? (idxOf?_getElem? hidx))
          · exact List.mem_append_left _ (List.of_mem_zip hz).1
        refine ⟨⟨dmap, hOk⟩, fun _ h => h, ?_⟩
        intro b' hb'
        simp only [toPreterm?, Option.map_eq_some_iff] at hb'
        obtain ⟨ip, hip, rfl⟩ := hb'
        obtain ⟨is, his⟩ := idxOf?_isSome_of_mem hSvIn
        exact ⟨.var is, by simp [toPreterm?, his], fun f hf =>
          .var (by simp [hf sv pv is ip hMem his hip])⟩
    | @dum ren1 used1 sv pv s hAbs hSd hPd hNotUsed =>
        rintro ⟨dmap, hOk⟩
        have hReq : ren1 = dmap ++ ((rawCtxNames sbs).zip (rawCtxNames pbs)).reverse := hOk.renEq
        have hUeq : used1 = dmap.map Prod.snd := hOk.usedEq
        have hOk' : DummyRenStateOk sbs pbs sdms pdms ((sv, pv) :: ren1) (pv :: used1) := by
          refine ⟨(sv, pv) :: dmap, ⟨by simp [hReq], by simp [hUeq], ?_, ?_, ?_⟩⟩
          · rw [List.map_cons, List.nodup_cons]
            refine ⟨?_, hOk.fstNd⟩
            intro hm
            obtain ⟨⟨w, q⟩, hwm, hfst⟩ := List.mem_map.mp hm
            simp only at hfst; subst hfst
            exact hAbs w q (by rw [hReq]; exact List.mem_append_left _ hwm) rfl
          · rw [List.map_cons, List.nodup_cons]
            exact ⟨by rwa [← hUeq], hOk.sndNd⟩
          · intro a b hab
            rcases List.mem_cons.mp hab with h | h
            · cases h; exact ⟨s, hSd, hPd⟩
            · exact hOk.entriesOk a b h
        refine ⟨hOk', fun _ h => List.mem_cons_of_mem _ h, ?_⟩
        intro b' hb'
        simp only [toPreterm?, Option.map_eq_some_iff] at hb'
        obtain ⟨ip, hip, rfl⟩ := hb'
        obtain ⟨idx, hidx, _⟩ := dumSortRaw_sound hSd
        have hSvIn : sv ∈ sAll :=
          List.mem_append_right _ (List.mem_of_getElem? (idxOf?_getElem? hidx))
        obtain ⟨is, his⟩ := idxOf?_isSome_of_mem hSvIn
        exact ⟨.var is, by simp [toPreterm?, his], fun f hf =>
          .var (by simp [hf sv pv is ip List.mem_cons_self his hip])⟩
    | @app s1 s2 c sas pas ses pes hsas hpas _ ih =>
        intro hOk
        obtain ⟨hOk2, hSub, hMapFn⟩ := ih hOk
        refine ⟨hOk2, hSub, ?_⟩
        intro b' hb'
        simp only [toPreterm?, Option.map_eq_some_iff] at hb'
        obtain ⟨ps', hsp, rfl⟩ := hb'
        obtain ⟨pes2, hpas2, hmap⟩ := (toPretermSpine?_eq_mapM _ _ _).mp hsp
        rw [hpas] at hpas2; cases hpas2
        obtain ⟨xs', hxs', hsubFn⟩ := hMapFn hmap
        have hSSpine := (toPretermSpine?_eq_mapM sAll sas xs').mpr ⟨ses, hsas, hxs'⟩
        exact ⟨Preterm.applyArgs (.term (encTermNat c)) xs', by simp [toPreterm?, hSSpine],
          fun f hf => Preterm.Substitutes.applyArgs _ _ _ _ _ (.term _) (hsubFn f hf)⟩
    | nil _ =>
        rename_i hOk
        refine ⟨hOk, fun _ h => h, ?_⟩
        intro ys' hys'
        simp at hys'; subst hys'
        exact ⟨[], rfl, fun _ _ => .nil⟩
    | cons _ _ ih1 ih2 =>
        rename_i hOk
        obtain ⟨hOk1, hSub1, hFn1⟩ := ih1 hOk
        obtain ⟨hOk2, hSub2, hFn2⟩ := ih2 hOk1
        refine ⟨hOk2, fun p hp => hSub2 p (hSub1 p hp), ?_⟩
        intro ys' hys'
        obtain ⟨pe0', rest', hpe0, hrest', rfl⟩ := (mapM_opt_cons_iff _ _ _ _).mp hys'
        obtain ⟨se0', hse0', hsub1⟩ := hFn1 hpe0
        obtain ⟨ses0', hses0', hsub2⟩ := hFn2 hrest'
        exact ⟨se0' :: ses0', (mapM_opt_cons_iff _ _ _ _).mpr ⟨se0', ses0', hse0', hses0', rfl⟩,
          fun f hf =>
            .cons (hsub1 f (fun sv pv is ip hm => hf sv pv is ip (hSub2 _ hm)))
              (hsub2 f hf)⟩
  have hInitOk : DummyRenStateOk sbs pbs sdms pdms ren0 [] :=
    ⟨[], ⟨by simp [hRen0], rfl, List.nodup_nil, List.nodup_nil, fun _ _ h => by cases h⟩⟩
  obtain ⟨⟨dmapOut, hOutOk⟩, _, hBodyFn⟩ := hStatePres hRel hInitOk
  obtain ⟨sbody', hsbody', hSubstFn⟩ := hBodyFn hPbody
  let f : Nat → Option Nat := fun i => do
    let sv ← sAll[i]?
    let pv ← renLookup sv stOut.1
    idxOf? pv pAll
  have hFstNdOut : (stOut.1.map Prod.fst).Nodup := by
    rw [hOutOk.renEq, List.map_append, List.map_reverse,
        List.map_fst_zip (Nat.le_of_eq hZipLen), List.nodup_append]
    refine ⟨hOutOk.fstNd, List.nodup_reverse.mpr hSbsNd, ?_⟩
    intro x hx y hy heq
    subst heq
    obtain ⟨⟨x0, q0⟩, hm, hfst⟩ := List.mem_map.mp hx
    simp only at hfst; subst hfst
    obtain ⟨_, hsd, _⟩ := hOutOk.entriesOk x0 q0 hm
    obtain ⟨idx, hidx, _⟩ := dumSortRaw_sound hsd
    exact hSDisj x0 (List.mem_reverse.mp hy) (List.mem_of_getElem? (idxOf?_getElem? hidx))
  have hSndNdOut : (stOut.1.map Prod.snd).Nodup := by
    rw [hOutOk.renEq, List.map_append, List.map_reverse,
        List.map_snd_zip (Nat.le_of_eq hZipLen.symm), List.nodup_append]
    refine ⟨hOutOk.sndNd, List.nodup_reverse.mpr hPbsNd, ?_⟩
    intro x hx y hy heq
    subst heq
    obtain ⟨⟨w0, x0⟩, hm, hsnd⟩ := List.mem_map.mp hx
    simp only at hsnd; subst hsnd
    obtain ⟨_, _, hpd⟩ := hOutOk.entriesOk w0 x0 hm
    obtain ⟨idx, hidx, _⟩ := dumSortRaw_sound hpd
    exact hPDisj x0 (List.mem_reverse.mp hy) (List.mem_of_getElem? (idxOf?_getElem? hidx))
  refine ⟨sbody', hsbody', f, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · -- fixParam
    intro i hi
    have hiS : i < (rawCtxNames sbs).length := by simpa [rawCtxNames] using hi
    have hiP : i < (rawCtxNames pbs).length := by omega
    have hGetS : sAll[i]? = some (rawCtxNames sbs)[i] := by
      simp [sAll, List.getElem?_append_left hiS]
    have hMemZip : ((rawCtxNames sbs)[i], (rawCtxNames pbs)[i]) ∈ stOut.1 := by
      rw [hOutOk.renEq]
      apply List.mem_append_right
      rw [List.mem_reverse]
      exact List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr
        ⟨List.getElem?_eq_getElem hiS, List.getElem?_eq_getElem hiP⟩)
    have hlk := (renLookup_mem_iff_nodup hFstNdOut).mpr hMemZip
    have hIdxP : idxOf? (rawCtxNames pbs)[i] pAll = some i :=
      idxOf?_eq_some_of_nodup hPNd (by simp [pAll, List.getElem?_append_left hiP])
    simp [f, hGetS, hlk, hIdxP]
  · -- dummySort
    intro d j hd hfj
    have hdLen : d < (rawCtxNames sdms).length := by
      simpa [dummySortsOf, rawCtxNames] using hd
    have hGetS : sAll[sbs.length + d]? = some (rawCtxNames sdms)[d] := by
      rw [show sAll = rawCtxNames sbs ++ rawCtxNames sdms from rfl,
          List.getElem?_append_right (by simp [rawCtxNames])]
      have hsub : sbs.length + d - (rawCtxNames sbs).length = d := by simp [rawCtxNames]
      rw [hsub, List.getElem?_eq_getElem hdLen]
    cases hlk : renLookup (rawCtxNames sdms)[d] stOut.1 with
    | none => simp [f, hGetS, hlk] at hfj
    | some pv =>
        have hjp : idxOf? pv pAll = some j := by simpa [f, hGetS, hlk] using hfj
        have hMem := (renLookup_mem_iff_nodup hFstNdOut).mp hlk
        rw [hOutOk.renEq, List.mem_append, List.mem_reverse] at hMem
        rcases hMem with hDm | hZp
        · obtain ⟨s, hSd, hPd⟩ := hOutOk.entriesOk _ pv hDm
          obtain ⟨d', hd'Idx, hd'Get⟩ := dumSortRaw_sound hSd
          have hdEq : d' = d := by
            have h1 := idxOf?_eq_some_of_nodup hSdmsNd (List.getElem?_eq_getElem hdLen)
            rw [hd'Idx] at h1; exact Option.some.inj h1
          subst hdEq
          obtain ⟨k, hkIdx, hkGet⟩ := dumSortRaw_sound hPd
          have hkLt : k < pdms.length := (List.getElem?_eq_some_iff.mp hkGet).1
          have hpvNotPbs : pv ∉ rawCtxNames pbs :=
            fun h => hPDisj pv h (List.mem_of_getElem? (idxOf?_getElem? hkIdx))
          have hIdxP : idxOf? pv pAll = some (pbs.length + k) := by
            have := idxOf?_append_right hpvNotPbs hkIdx
            simpa [pAll, rawCtxNames] using this
          rw [hjp] at hIdxP
          have hjEq : j = sbs.length + k := by
            have := Option.some.inj hIdxP; omega
          refine ⟨k, by simpa [dummySortsOf] using hkLt, hjEq, ?_⟩
          simp [dummySortsOf, List.getElem?_map, hd'Get, hkGet, RawBinder.sort]
        · exfalso
          exact hSDisj _ (List.of_mem_zip hZp).1 (List.getElem_mem hdLen)
  · -- dummyRange
    intro i j hfij
    cases hs : sAll[i]? with
    | none => simp [f, hs] at hfij
    | some _ =>
        have hlt := (List.getElem?_eq_some_iff.mp hs).1
        simpa [sAll, rawCtxNames, dummySortsOf] using hlt
  · -- injective
    intro i₁ i₂ j h1 h2
    cases hs1 : sAll[i₁]? with
    | none => simp [f, hs1] at h1
    | some sv1 =>
        cases hlk1 : renLookup sv1 stOut.1 with
        | none => simp [f, hs1, hlk1] at h1
        | some pv1 =>
            have hp1 : idxOf? pv1 pAll = some j := by simpa [f, hs1, hlk1] using h1
            cases hs2 : sAll[i₂]? with
            | none => simp [f, hs2] at h2
            | some sv2 =>
                cases hlk2 : renLookup sv2 stOut.1 with
                | none => simp [f, hs2, hlk2] at h2
                | some pv2 =>
                    have hp2 : idxOf? pv2 pAll = some j := by simpa [f, hs2, hlk2] using h2
                    have hpvEq : pv1 = pv2 := idxOf?_inj hp1 hp2
                    subst hpvEq
                    have hm1 := (renLookup_mem_iff_nodup hFstNdOut).mp hlk1
                    have hm2 := (renLookup_mem_iff_nodup hFstNdOut).mp hlk2
                    have hr1 := (renRevLookup_mem_iff_nodup hSndNdOut).mpr hm1
                    have hr2 := (renRevLookup_mem_iff_nodup hSndNdOut).mpr hm2
                    rw [hr1] at hr2
                    have hsvEq : sv1 = sv2 := Option.some.inj hr2
                    subst hsvEq
                    have hi1 := idxOf?_eq_some_of_nodup hSNd hs1
                    have hi2 := idxOf?_eq_some_of_nodup hSNd hs2
                    rw [hi1] at hi2
                    exact Option.some.inj hi2
  · -- subst
    apply hSubstFn
    intro sv pv is ip hm his hip
    simp [f, idxOf?_getElem? his, (renLookup_mem_iff_nodup hFstNdOut).mpr hm, hip]

/-! ## Fresh-dummy-aware theorem elimination (`derives_replaceTheorems_withDummies`) -/

/-- Every variable in the occurrence support of a term in a well-formed context lies below
    the context length. -/
theorem supports_lt_of_wf {sorts : SortSignature} {ctx : Context}
    (hWf : Context.WellFormed sorts ctx) {e : Preterm} {sup : Finset Nat}
    (hSup : Preterm.Supports ctx e sup) : ∀ i ∈ sup, i < ctx.length := by
  have hDepsLt : ∀ s ds, Binder.regular s ds ∈ ctx → ∀ i ∈ ds, i < ctx.length := by
    have hAd := termDecl_dependenciesBound_of_admissible (sorts := sorts)
      (decl := ⟨ctx, 0, ∅⟩)
    -- Direct induction on `Context.Extension` avoids dummy result sort assumption:
    have go : ∀ (init rest : Context),
        (∀ s ds, Binder.regular s ds ∈ init → ∀ i ∈ ds, i < init.length) →
        Context.Extension sorts init rest →
        ∀ s ds, Binder.regular s ds ∈ init ++ rest → ∀ i ∈ ds, i < (init ++ rest).length := by
      intro init rest hInit hExt
      induction hExt with
      | nil _ => simpa using hInit
      | @cons init b rem hAdm _ ih =>
          have hInit' : ∀ s ds, Binder.regular s ds ∈ init ++ [b] →
              ∀ i ∈ ds, i < (init ++ [b]).length := by
            intro s ds hm i hi
            rcases List.mem_append.mp hm with h1 | h2
            · have := hInit s ds h1 i hi; simp; omega
            · simp only [List.mem_singleton] at h2
              subst h2
              cases hAdm with
              | regular _ hbd =>
                  obtain ⟨_, hbs⟩ := hbd i hi
                  have := (List.getElem?_eq_some_iff.mp hbs).1
                  simp; omega
          simpa [List.append_assoc] using ih hInit'
    simpa using go [] ctx (fun _ _ h => by cases h) hWf
  induction hSup with
  | bound hget =>
      intro i hi
      simp only [Finset.mem_singleton] at hi
      subst hi
      exact (List.getElem?_eq_some_iff.mp hget).1
  | regular hget =>
      exact hDepsLt _ _ (List.mem_of_getElem? hget)
  | term => intro _ h; cases h
  | app _ _ ih1 ih2 =>
      intro i hi
      rcases Finset.mem_union.mp hi with h1 | h2
      · exact ih1 i h1
      · exact ih2 i h2

theorem derives_weakenContext {sig : TermSignature} {defs : Definition.Signature}
    {thms : TheoremSignature} {ctx : Context} {hyps : List Preterm} {e : Preterm}
    (h : Derives sig defs thms ctx hyps e) (extra : Context) :
    Derives sig defs thms (ctx ++ extra) hyps e := by
  obtain ⟨w, hw⟩ := h.certificate_exists
  exact (hw.weakenContext extra).derives

theorem derivesList_weakenContext {sig : TermSignature} {defs : Definition.Signature}
    {thms : TheoremSignature} {ctx : Context} {hyps es : List Preterm}
    (h : DerivesList sig defs thms ctx hyps es) (extra : Context) :
    DerivesList sig defs thms (ctx ++ extra) hyps es :=
  (derivesList_iff _ _ _ _ _ _).mpr fun e he =>
    derives_weakenContext ((derivesList_iff _ _ _ _ _ _).mp h e he) extra

theorem converts_weakenContext {sig : TermSignature} {defs : Definition.Signature}
    {ctx : Context} {l r : Preterm} {s : Nat}
    (h : Converts sig defs ctx l r s) (extra : Context) :
    Converts sig defs (ctx ++ extra) l r s := by
  obtain ⟨w, hw⟩ := h.certificate_exists
  exact (hw.weakenContext extra).derives

theorem substitutes_ofList_append_of_varsBelow {args extra : List Preterm} {e e' : Preterm}
    (hVb : Preterm.VarsBelow args.length e)
    (hSub : Preterm.Substitutes (Substitution.ofList args) e e') :
    Preterm.Substitutes (Substitution.ofList (args ++ extra)) e e' := by
  induction hSub with
  | var hget =>
      exact .var (by
        simp only [Substitution.ofList] at hget ⊢
        rw [List.getElem?_append_left hVb]
        exact hget)
  | term => exact .term _
  | app _ _ ih1 ih2 => exact .app (ih1 hVb.1) (ih2 hVb.2)

/-- Extending an admissible substitution with freshly allocated trailing bound dummies
    preserves `Substitution.Admissible`. -/
theorem admissible_append_fresh_dummies
    {sorts : SortSignature} {sig : TermSignature} {formal target : Context}
    {args : List Preterm} {ds : List Nat}
    (hTargetWf : Context.WellFormed sorts target)
    (hAdm : Substitution.Admissible sig formal target args) :
    Substitution.Admissible sig (formal ++ ds.map Binder.bound)
      (target ++ ds.map Binder.bound)
      (args ++ (List.range ds.length).map (fun k => Preterm.var (target.length + k))) := by
  let dVars := (List.range ds.length).map (fun k => Preterm.var (target.length + k))
  let target' := target ++ ds.map Binder.bound
  have hArgsLen : args.length = formal.length := hAdm.length_eq
  have hDVarsFits : List.Forall₂ (Preterm.FitsBinder sig target') dVars (ds.map Binder.bound) := by
    rw [List.forall₂_iff_get]
    refine ⟨by simp [dVars], ?_⟩
    intro k hk1 hk2
    have hk : k < ds.length := by simpa [dVars] using hk1
    change Preterm.FitsBinder sig target'
      (dVars[k]'hk1) ((ds.map Binder.bound)[k]'hk2)
    simp only [dVars, List.getElem_map, List.getElem_range]
    apply Preterm.FitsBinder.bound
    rw [List.getElem?_append_right (Nat.le_add_right _ _)]
    simp [List.getElem?_map, List.getElem?_eq_getElem hk]
  refine ⟨List.rel_append (Substitution.arguments_weakenContext hAdm.typed _) hDVarsFits, ?_⟩
  intro entry hMem sort image hBound other hOther hNotDep
  rcases entry with ⟨⟨fb, fe⟩, u⟩
  simp only [Prod.mk.injEq] at hBound
  rcases hBound with ⟨rfl, rfl⟩
  simp only [Substitution.entries, List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some] at hMem
  rcases hMem with ⟨hFu, hAu⟩
  rcases other with ⟨⟨ob, oe⟩, v⟩
  simp only [Substitution.entries, List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some] at hOther
  rcases hOther with ⟨hFv, hAv⟩
  by_cases hu : u < formal.length
  · rw [List.getElem?_append_left hu] at hFu
    rw [List.getElem?_append_left (hArgsLen ▸ hu)] at hAu
    have hImgLt : image < target.length := by
      have hfit := Substitution.typed_lookup hAdm.typed hFu hAu
      cases hfit with
      | bound hget => exact (List.getElem?_eq_some_iff.mp hget).1
    by_cases hv : v < formal.length
    · rw [List.getElem?_append_left hv] at hFv
      rw [List.getElem?_append_left (hArgsLen ▸ hv)] at hAv
      have hOldMem : ((Binder.bound sort, Preterm.var image), u) ∈
          Substitution.entries formal args := by
        simp [Substitution.entries, List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some,
          hFu, hAu]
      have hOldOther : ((ob, oe), v) ∈ Substitution.entries formal args := by
        simp [Substitution.entries, List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some,
          hFv, hAv]
      have hNotOld := hAdm.independent _ hOldMem sort image rfl _ hOldOther hNotDep
      obtain ⟨sup, hSup⟩ := Substitution.typed_entry_support hAdm.typed _ hOldOther
      exact fun hhv => hNotOld ((hSup.hasVar_append_iff _ image).mp hhv)
    · have hvGe : formal.length ≤ v := Nat.le_of_not_lt hv
      rw [List.getElem?_append_right (hArgsLen ▸ hvGe)] at hAv
      have hvK : v - args.length < ds.length := by
        have := (List.getElem?_eq_some_iff.mp hFv).1
        simp only [List.length_append, List.length_map] at this; omega
      simp only [List.getElem?_map, List.getElem?_range hvK, Option.map_some, Option.some.injEq] at hAv
      subst hAv
      intro hhv
      rw [Preterm.hasVar_var_iff] at hhv
      rcases hhv with ⟨_, _, heq⟩ | ⟨_, _, hreg, _⟩
      · omega
      · rw [List.getElem?_append_right (Nat.le_add_right _ _)] at hreg
        simp [List.getElem?_map, List.getElem?_eq_getElem hvK] at hreg
  · have huGe : formal.length ≤ u := Nat.le_of_not_lt hu
    have huK : u - args.length < ds.length := by
      have := (List.getElem?_eq_some_iff.mp hFu).1
      simp only [List.length_append, List.length_map] at this; omega
    rw [List.getElem?_append_right (hArgsLen ▸ huGe)] at hAu
    simp only [List.getElem?_map, List.getElem?_range huK, Option.map_some,
      Option.some.injEq, Preterm.var.injEq] at hAu
    subst hAu
    by_cases hv : v < formal.length
    · rw [List.getElem?_append_left hv] at hFv
      rw [List.getElem?_append_left (hArgsLen ▸ hv)] at hAv
      have hfit := Substitution.typed_lookup hAdm.typed hFv hAv
      obtain ⟨sup, hSup⟩ := hfit.support_exists
      intro hhv
      have hOldHv := (hSup.hasVar_append_iff _ _).mp hhv
      have hMemSup := (hSup.mem_iff_hasVar _).mpr hOldHv
      have hLt := supports_lt_of_wf hTargetWf hSup _ hMemSup
      omega
    · have hvGe : formal.length ≤ v := Nat.le_of_not_lt hv
      have hvK : v - args.length < ds.length := by
        have := (List.getElem?_eq_some_iff.mp hFv).1
        simp only [List.length_append, List.length_map] at this; omega
      rw [List.getElem?_append_right hvGe] at hFv
      simp only [List.getElem?_map, List.getElem?_eq_getElem (by omega : v - formal.length < ds.length),
        Option.map_some, Option.some.injEq] at hFv
      subst hFv
      simp only [Binder.DependsOn] at hNotDep
      rw [List.getElem?_append_right (hArgsLen ▸ hvGe)] at hAv
      simp only [List.getElem?_map, List.getElem?_range hvK, Option.map_some,
        Option.some.injEq] at hAv
      subst hAv
      intro hhv
      rw [Preterm.hasVar_var_iff] at hhv
      rcases hhv with ⟨_, _, heq⟩ | ⟨_, _, hreg, _⟩
      · omega
      · rw [List.getElem?_append_right (Nat.le_add_right _ _)] at hreg
        simp [List.getElem?_map, List.getElem?_eq_getElem hvK] at hreg

/-- Non-strict, non-free sort predicate matching `MM0.Kernel.Definition.AdmissibleBody.dummies`. -/
def DummySortOk (sorts : SortSignature) (s : Nat) : Prop :=
  ∃ info, sorts s = some info ∧ info.strict = false ∧ info.free = false

/-- **Eliminate derived theorems with fresh dummy allocation:**
    If every theorem in `extended` is either in `base` or derivable from `base` in its formal
    context extended by finite non-strict, non-free dummies, then every derivation in `extended`
    from a well-formed context `context` translates to a derivation in `base` in
    `context ++ ds.map Binder.bound` for a finite list `ds` of non-strict, non-free sorts. -/
theorem derives_replaceTheorems_withDummies
    {sorts : SortSignature} {signature : TermSignature} {definitions : Definition.Signature}
    {base extended : TheoremSignature}
    (extWf : ∀ idx decl, extended idx = some decl →
      TheoremDecl.Admissible sorts signature decl)
    (justified : ∀ idx decl, extended idx = some decl →
      base idx = some decl ∨
        ∃ ds : List Nat,
          (∀ s ∈ ds, DummySortOk sorts s) ∧
          Derives signature definitions base
            (decl.arguments ++ ds.map Binder.bound) decl.hypotheses decl.conclusion)
    {context : Context} (hCtx : Context.WellFormed sorts context)
    {hypotheses : List Preterm} {expression : Preterm}
    (derived : Derives signature definitions extended context hypotheses expression) :
    ∃ ds : List Nat,
      (∀ s ∈ ds, DummySortOk sorts s) ∧
      Derives signature definitions base
        (context ++ ds.map Binder.bound) hypotheses expression := by
  have go : ∀ (pre : List Nat), (∀ s ∈ pre, DummySortOk sorts s) →
      ∃ post : List Nat, (∀ s ∈ post, DummySortOk sorts s) ∧
        Derives signature definitions base
          (context ++ (pre ++ post).map Binder.bound) hypotheses expression := by
    induction derived using Derives.rec
        (motive_2 := fun claims _ =>
          ∀ (pre : List Nat), (∀ s ∈ pre, DummySortOk sorts s) →
            ∃ post : List Nat, (∀ s ∈ post, DummySortOk sorts s) ∧
              DerivesList signature definitions base
                (context ++ (pre ++ post).map Binder.bound) hypotheses claims) with
    | hypothesis member =>
        intro pre _
        refine ⟨[], ?_, .hypothesis member⟩
        intro _ h; cases h
    | conversion converted _ ih =>
        intro pre hpre
        obtain ⟨post, hpost, hder⟩ := ih pre hpre
        exact ⟨post, hpost, .conversion (converts_weakenContext converted _) hder⟩
    | @theoremApp idx decl arguments inst known instantiated _ ih =>
        intro pre hpre
        obtain ⟨post1, hpost1, hchildren⟩ := ih pre hpre
        rcases justified idx decl known with hBase | ⟨dsT, hdsT, hSchema⟩
        · exact ⟨post1, hpost1,
            .theoremApp hBase (instantiated.weakenContext _) hchildren⟩
        · have hPre1 : ∀ s ∈ pre ++ post1, DummySortOk sorts s := by
            intro s hs
            rcases List.mem_append.mp hs with h1 | h2
            · exact hpre s h1
            · exact hpost1 s h2
          let ctx1 := context ++ (pre ++ post1).map Binder.bound
          have hCtx1Wf : Context.WellFormed sorts ctx1 :=
            context_wellFormed_append_dummies hCtx fun s hs => by
              obtain ⟨info, hso, hns, _⟩ := hPre1 s hs
              exact ⟨info, hso, hns⟩
          have hAdm1 : Substitution.Admissible signature decl.arguments ctx1 arguments :=
            instantiated.admissible.weakenContext _
          have hAdm2 := admissible_append_fresh_dummies hCtx1Wf hAdm1 (ds := dsT)
          have hDeclAdm := extWf idx decl known
          have hArgsLen : arguments.length = decl.arguments.length :=
            instantiated.admissible.length_eq
          let dVars := (List.range dsT.length).map (fun k => Preterm.var (ctx1.length + k))
          have hHypsMoved : List.Forall₂
              (Preterm.Substitutes (Substitution.ofList (arguments ++ dVars)))
              decl.hypotheses inst.hypotheses := by
            have goH : ∀ (hs1 hs2 : List Preterm),
                List.Forall₂ (Preterm.Substitutes (Substitution.ofList arguments)) hs1 hs2 →
                (∀ e ∈ hs1, Preterm.IsStatement sorts signature decl.arguments e) →
                List.Forall₂ (Preterm.Substitutes (Substitution.ofList (arguments ++ dVars)))
                  hs1 hs2 := by
              intro hs1 hs2 hh hSt
              induction hh with
              | nil => exact .nil
              | cons hs _ ihh =>
                  obtain ⟨_, _, hty, _, _⟩ := hSt _ List.mem_cons_self
                  exact .cons
                    (substitutes_ofList_append_of_varsBelow (hArgsLen ▸ hty.varsBelow) hs)
                    (ihh fun x hx => hSt x (List.mem_cons_of_mem _ hx))
            exact goH decl.hypotheses inst.hypotheses instantiated.hypotheses hDeclAdm.hypotheses
          have hConclMoved : Preterm.Substitutes (Substitution.ofList (arguments ++ dVars))
              decl.conclusion inst.conclusion := by
            obtain ⟨_, _, hty, _, _⟩ := hDeclAdm.conclusion
            exact substitutes_ofList_append_of_varsBelow (hArgsLen ▸ hty.varsBelow)
              instantiated.conclusion
          have hMoved := hAdm2.derives hHypsMoved hSchema hConclMoved
          have hChildrenW := derivesList_weakenContext hchildren (dsT.map Binder.bound)
          have hCut := hMoved.replaceHypotheses ((derivesList_iff _ _ _ _ _ _).mp hChildrenW)
          have hCtxEq : ctx1 ++ dsT.map Binder.bound =
              context ++ (pre ++ (post1 ++ dsT)).map Binder.bound := by
            simp [ctx1, List.map_append, List.append_assoc]
          refine ⟨post1 ++ dsT, ?_, hCtxEq ▸ hCut⟩
          intro s hs
          rcases List.mem_append.mp hs with h1 | h2
          · exact hpost1 s h1
          · exact hdsT s h2
    | nil =>
        refine ⟨[], ?_, .nil⟩
        intro _ h; cases h
    | cons _ _ ih1 ih2 =>
        rename_i pre hpre
        obtain ⟨post1, hpost1, hd1⟩ := ih1 pre hpre
        have hPre1 : ∀ s ∈ pre ++ post1, DummySortOk sorts s := by
          intro s hs
          rcases List.mem_append.mp hs with h1 | h2
          · exact hpre s h1
          · exact hpost1 s h2
        obtain ⟨post2, hpost2, hd2⟩ := ih2 (pre ++ post1) hPre1
        have hCtxEq : (context ++ (pre ++ post1).map Binder.bound) ++ post2.map Binder.bound =
            context ++ (pre ++ (post1 ++ post2)).map Binder.bound := by
          simp [List.map_append, List.append_assoc]
        have hCtxEq2 : context ++ ((pre ++ post1) ++ post2).map Binder.bound =
            context ++ (pre ++ (post1 ++ post2)).map Binder.bound := by
          simp [List.append_assoc]
        refine ⟨post1 ++ post2, ?_, .cons (hCtxEq ▸ derives_weakenContext hd1 _) (hCtxEq2 ▸ hd2)⟩
        intro s hs
        rcases List.mem_append.mp hs with h1 | h2
        · exact hpost1 s h1
        · exact hpost2 s h2
  obtain ⟨post, hpost, hder⟩ := go [] (fun _ h => by cases h)
  exact ⟨post, hpost, by simpa using hder⟩

private theorem mem_of_nat_lookup {α : Type} {xs : List (Nat × α)} {k : Nat} {v : α}
    (h : xs.lookup k = some v) : (k, v) ∈ xs := by
  induction xs with
  | nil => simp at h
  | cons hd rest ih =>
      rcases hd with ⟨a, b⟩
      by_cases hka : k = a
      · subst hka; simp only [List.lookup_cons, beq_self_eq_true,
          Option.some.injEq] at h; subst h; exact List.mem_cons_self
      · simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr hka] at h
        exact List.mem_cons_of_mem _ (ih h)

private theorem nat_lookup_append {α : Type} (xs ys : List (Nat × α)) (k : Nat) :
    (xs ++ ys).lookup k = match xs.lookup k with | some v => some v | none => ys.lookup k := by
  induction xs with
  | nil => rfl
  | cons hd rest ih =>
      rcases hd with ⟨a, b⟩
      by_cases hka : k = a
      · subst hka; simp
      · simp [List.lookup_cons, beq_eq_false_iff_ne.mpr hka, ih]

/-- Lookup over a reverse-ordered association list with distinct keys equals forward lookup. -/
theorem lookup_reverse_eq_of_nodup {α : Type} {xs : List (Nat × α)}
    (hNd : (xs.map Prod.fst).Nodup) (k : Nat) :
    xs.reverse.lookup k = xs.lookup k := by
  induction xs with
  | nil => rfl
  | cons hd rest ih =>
      rcases hd with ⟨a, v⟩
      rw [List.map_cons, List.nodup_cons] at hNd
      rw [List.reverse_cons, nat_lookup_append]
      by_cases hka : k = a
      · subst hka
        have hNone : rest.reverse.lookup k = none := by
          cases h : rest.reverse.lookup k with
          | none => rfl
          | some w =>
              exfalso
              have hm := mem_of_nat_lookup h
              rw [List.mem_reverse] at hm
              exact hNd.1 (List.mem_map.mpr ⟨(k, w), hm, rfl⟩)
        simp [hNone]
      · rw [ih hNd.2]
        cases h : rest.lookup k <;> simp [List.lookup_cons, beq_eq_false_iff_ne.mpr hka, h]

/-! ## Generic `RuleFileReader` premise-inversion helpers -/

/-- Maximum element of a list of natural numbers (0 if empty). -/
def listMaxNat : List Nat → Nat
  | [] => 0
  | x :: xs => max x (listMaxNat xs)

theorem le_listMaxNat {x : Nat} {xs : List Nat} (h : x ∈ xs) : x ≤ listMaxNat xs := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
      rcases List.mem_cons.mp h with rfl | hm
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih hm) (Nat.le_max_right _ _)

/-- Pick a fresh generative name at least `bound` and outside a finite exclusion list `avoid`. -/
theorem exists_fresh_ge (bound : Nat) (avoid : List Nat) :
    ∃ k, bound ≤ k ∧ k ∉ avoid := by
  refine ⟨max bound (listMaxNat avoid + 1), Nat.le_max_left _ _, ?_⟩
  intro hm
  have hle := le_listMaxNat hm
  have := Nat.le_max_right bound (listMaxNat avoid + 1)
  omega

theorem hoSW_updLoc_ne {τ : HOSolution} {x i : Nat} {v : TTerm} (hne : i ≠ x) :
    hoSW (updLoc τ x v) 0 (.loc i) = hoSW τ 0 (.loc i) := by
  have hb : (VarKey.vLocal i == VarKey.vLocal x) = false := by
    simp [hne]
  simp [hoSW, hoSWKey, updLoc, hb]

theorem inv_prem_nil {store : TTerm → Prop} {famHead : String → String}
    {wild : Nat → Bool} {bound : Nat} {τ : HOSolution} {ps : List (ScopedPrem String TTerm)}
    (h : PremListInst store famHead wild bound τ [] ps) : ps = [] := by
  cases h; rfl

theorem inv_prem_atom {store : TTerm → Prop} {famHead : String → String}
    {wild : Nat → Bool} {bound : Nat} {τ : HOSolution} {p : String} {args : List TTerm}
    {rest : List PaperPrem} {ps : List (ScopedPrem String TTerm)}
    (h : PremListInst store famHead wild bound τ (.atom p args :: rest) ps) :
    ∃ ips, ps = .req (.app p (args.map (hoSW τ 0))) :: ips ∧
      PremListInst store famHead wild bound τ rest ips := by
  cases h with
  | cons hp hps =>
      cases hp
      exact ⟨_, rfl, hps⟩

theorem inv_prem_neq {store : TTerm → Prop} {famHead : String → String}
    {wild : Nat → Bool} {bound : Nat} {τ : HOSolution} {a b : TTerm}
    {rest : List PaperPrem} {ps : List (ScopedPrem String TTerm)}
    (h : PremListInst store famHead wild bound τ (.neq a b :: rest) ps) :
    hoDiffers 0 plainHOState []
      (hoSW (hoMaskWilds wild τ) 0 a) (hoSW (hoMaskWilds wild τ) 0 b) = true ∧
      PremListInst store famHead wild bound τ rest ps := by
  cases h with
  | cons hp hps =>
      cases hp with
      | neq hne => exact ⟨hne, hps⟩

theorem inv_prem_absent {store : TTerm → Prop} {famHead : String → String}
    {wild : Nat → Bool} {bound : Nat} {τ : HOSolution} {g : TTerm}
    {rest : List PaperPrem} {ps : List (ScopedPrem String TTerm)}
    (h : PremListInst store famHead wild bound τ (.absent g :: rest) ps) :
    (∀ a, store a → hoDiffers 0 plainHOState [] (hoSW (hoMaskWilds wild τ) 0 g) a = true) ∧
      PremListInst store famHead wild bound τ rest ps := by
  cases h with
  | cons hp hps =>
      cases hp with
      | absent habs => exact ⟨habs, hps⟩

theorem inv_prem_fresh_atom {store : TTerm → Prop} {famHead : String → String}
    {wild : Nat → Bool} {bound : Nat} {τ : HOSolution} {x : Nat} {p : String} {args : List TTerm}
    {rest : List PaperPrem} {ps : List (ScopedPrem String TTerm)} {M : TTerm → Prop}
    (h : PremListInst store famHead wild bound τ (.fresh x [.atom p args] :: rest) ps)
    (hHolds : ∀ q ∈ ps, PremHolds M q) :
    (∃ k, bound ≤ k ∧ M (.app p (args.map (hoSW (updLoc τ x (freshAtom k)) 0)))) ∧
      ∃ ips, PremListInst store famHead wild bound τ rest ips ∧ ∀ q ∈ ips, PremHolds M q := by
  cases h with
  | cons hp hps =>
      cases hp with
      | @fresh _ _ _ _ count children opened =>
          have h0 := opened bound (Nat.le_refl _)
          generalize hxs0 : List.ofFn (children bound) = xs0 at h0
          obtain ⟨ips0, heq0, hnil0⟩ := inv_prem_atom h0
          have hnil' := inv_prem_nil hnil0
          subst hnil'
          have hcnt : count = 1 := by
            have := congrArg List.length hxs0
            rw [heq0] at this
            simpa using this
          subst hcnt
          rename_i ipsTail
          have hAllMem : ScopedPrem.all (fun k => children k ⟨0, by omega⟩) ∈
              List.ofFn (fun i : Fin 1 => ScopedPrem.all fun k => children k i) ++ ipsTail :=
            List.mem_append_left ipsTail (List.mem_ofFn.mpr ⟨⟨0, by omega⟩, rfl⟩)
          have hAll := hHolds _ hAllMem
          obtain ⟨avoid, havoid⟩ := hAll
          obtain ⟨k, hkb, hkna⟩ := exists_fresh_ge bound avoid
          have hk0 := opened k hkb
          generalize hxsk : List.ofFn (children k) = xsk at hk0
          obtain ⟨ipsk, heqk, hnilk⟩ := inv_prem_atom hk0
          have hnilk' := inv_prem_nil hnilk
          subst hnilk'
          have hch : children k ⟨0, by omega⟩ =
              .req (.app p (args.map (hoSW (updLoc τ x (freshAtom k)) 0))) := by
            have := congrArg (·[0]?) hxsk
            rw [heqk] at this
            simpa using this
          have hmk := havoid k hkna
          dsimp only at hmk
          rw [hch] at hmk
          exact ⟨⟨k, hkb, hmk⟩, _, hps, fun q hq => hHolds q (List.mem_append_right _ hq)⟩

end Mettapedia.GSLT.Compilation.Hosting.EngineStep.MM0KernelHelpers

