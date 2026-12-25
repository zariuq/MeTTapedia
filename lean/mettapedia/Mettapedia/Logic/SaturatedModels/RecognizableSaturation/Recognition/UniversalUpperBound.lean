module

public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.Recognition.Sigma3

/-!
# General finite universal clauses with equality: model bridges and `Σ⁰₃` upper bound

This module establishes the model-theoretic bridges and the general `Σ⁰₃` upper bound for
computable-model existence of **arbitrary finite universal clause theories with equality and
relations** over any fixed finite signature `σ : UFSig`:

1. **Decidable-domain ↔ `Primcodable` bridge** (`primcodableModel_iff_decidableDomainModel`):
   A finite universal theory has a `Primcodable` computable model (nonempty `Primcodable` carrier,
   computable operations and relations) **if and only if** it has a classical computable structure
   on a nonempty decidable subset `dom : ℕ → Bool` of `ℕ`.
   * The finite-domain case maps `dom` computably onto `Fin L.length` via a finite duplicate-free
     list `L`.
   * The infinite-domain case maps `dom` computably onto `ℕ` via its strictly monotone effective
     enumeration `enumD`.
2. **Conservative fresh constant & term-generated substructure bridge**
   (`decidableDomainModel_iff_groundDiagram`):
   Extending `σ` with one fresh 0-ary constant `c₀` (`σ.withConst`, ensuring the Herbrand universe
   is nonempty even when `σ` has no constants) is conservative for nonempty models and for
   computable models. A universal clause list `F` has a classical computable model over `σ`
   **if and only if** `GTerm σ.withConst` admits a computable equality congruence `eqG` and
   computable congruence-respecting ground relation tables `relG` satisfying every ground
   substitution of `F` (its computable **ground atomic diagram**).
   * The reverse direction constructs the term-generated substructure via least Gödel codes
     within each `eqG`-equivalence class.
   * **Scope note:** This characterizes computable models / decidable **ground atomic** diagrams
     for **universal** (quantifier-free) clause theories. It does *not* yield a decidable
     elementary diagram, and it does *not* transfer to arbitrary first-order (`∃`) theories.
3. **General uniform `Σ⁰₃` upper bound** (`universal_computable_model_is_sigma3`):
   For every fixed finite signature `σ`, the set of coded finite universal clause lists `F`
   admitting a `Primcodable` computable model (equivalently a classical decidable-domain computable
   model) is **`Σ⁰₃`** (`Sigma3Pred`), proved uniformly in the coded clause list `F` by checking
   all finite local obligations (reflexivity, symmetry, transitivity, function congruence, relation
   congruence, ground clause satisfaction, and query totality) at a single bounded evaluation fuel.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.Universal

/-! ## Finite first-order signatures, terms, and universal clauses -/

/-- A fixed finite first-order signature: list of function arities and list of relation arities. -/
structure UFSig where
  funArities : List ℕ
  relArities : List ℕ

/-- Extend `σ` conservatively with one fresh 0-ary constant symbol at index `σ.funArities.length`. -/
def UFSig.withConst (σ : UFSig) : UFSig where
  funArities := σ.funArities ++ [0]
  relArities := σ.relArities

/-- Fresh constant index in `σ.withConst`. -/
def UFSig.freshConst (σ : UFSig) : ℕ := σ.funArities.length

/-- Ground terms over natural-numbered function symbols (well-formedness for a specific `σ` is
checked separately by `GTerm.wf`). -/
inductive GTerm : Type
  | app : ℕ → List GTerm → GTerm

/-- Open first-order terms. -/
inductive UTerm : Type
  | var : ℕ → UTerm
  | app : ℕ → List UTerm → UTerm

/-- First-order literals (positive/negative equality or positive/negative relation). -/
inductive ULit : Type
  | eq : Bool → UTerm → UTerm → ULit
  | rel : Bool → ℕ → List UTerm → ULit

/-- A universal clause is a finite list of literals. -/
abbrev UClause : Type := List ULit

/-- Well-formedness of a ground term with respect to `σ`. -/
def GTerm.wf (σ : UFSig) : GTerm → Bool
  | .app f args =>
      decide (f < σ.funArities.length) &&
      decide (args.length = σ.funArities.getD f 0) &&
      args.attach.all fun ⟨t, _⟩ => t.wf σ

/-- Well-formedness of an open term with respect to `σ`. -/
def UTerm.wf (σ : UFSig) : UTerm → Bool
  | .var _ => true
  | .app f args =>
      decide (f < σ.funArities.length) &&
      decide (args.length = σ.funArities.getD f 0) &&
      args.attach.all fun ⟨t, _⟩ => t.wf σ

/-- Well-formedness of a literal with respect to `σ`. -/
def ULit.wf (σ : UFSig) : ULit → Bool
  | .eq _ a b => a.wf σ && b.wf σ
  | .rel _ r args =>
      decide (r < σ.relArities.length) &&
      decide (args.length = σ.relArities.getD r 0) &&
      args.all (UTerm.wf σ)

/-- Well-formedness of a finite universal clause list with respect to `σ`. -/
def UClausesWf (σ : UFSig) (F : List UClause) : Bool :=
  F.all fun C => C.all (ULit.wf σ)

/-- The canonical ground constant term `c₀` in `σ.withConst`. -/
def c0Term (σ : UFSig) : GTerm := .app σ.freshConst []

theorem c0Term_wf (σ : UFSig) : (c0Term σ).wf σ.withConst = true := by
  simp [c0Term, GTerm.wf, UFSig.withConst, UFSig.freshConst, List.getD_eq_getElem?_getD]

private theorem list_all_attach_eq {α : Type} (p : α → Bool) (l : List α) :
    (l.attach.all fun ⟨x, _⟩ => p x) = l.all p := by
  induction l with
  | nil => rfl
  | cons hd tl _ => simp [List.attach_cons]

theorem GTerm.wf_app (σ : UFSig) (f : ℕ) (args : List GTerm) :
    (GTerm.app f args).wf σ =
      (decide (f < σ.funArities.length) &&
        decide (args.length = σ.funArities.getD f 0) &&
        args.all (GTerm.wf σ)) := by
  rw [GTerm.wf, list_all_attach_eq]

theorem UTerm.wf_app (σ : UFSig) (f : ℕ) (args : List UTerm) :
    (UTerm.app f args).wf σ =
      (decide (f < σ.funArities.length) &&
        decide (args.length = σ.funArities.getD f 0) &&
        args.all (UTerm.wf σ)) := by
  rw [UTerm.wf, list_all_attach_eq]

theorem GTerm.wf_withConst_of_wf {σ : UFSig} : ∀ {t : GTerm}, t.wf σ = true → t.wf σ.withConst = true
  | .app f args, h => by
    rw [GTerm.wf_app] at h ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h ⊢
    obtain ⟨⟨hf, hlen⟩, hall⟩ := h
    refine ⟨⟨by simp [UFSig.withConst]; omega, ?_⟩, fun u hu => GTerm.wf_withConst_of_wf (hall u hu)⟩
    simp only [UFSig.withConst, List.getD_eq_getElem?_getD] at hlen ⊢
    rw [List.getElem?_append_left hf]
    exact hlen

/-! ## Semantics of universal clauses -/

/-- Evaluation of an open term under carrier `α`, operations `fn`, and variable assignment `ρ`. -/
def UTerm.eval {α : Type} (fn : ℕ → List α → α) (ρ : ℕ → α) : UTerm → α
  | .var v => ρ v
  | .app f args => fn f (args.attach.map fun ⟨t, _⟩ => t.eval fn ρ)

theorem UTerm.eval_app {α : Type} (fn : ℕ → List α → α) (ρ : ℕ → α) (f : ℕ) (args : List UTerm) :
    (UTerm.app f args).eval fn ρ = fn f (args.map (UTerm.eval fn ρ)) := by
  rw [UTerm.eval]
  congr 1
  induction args with
  | nil => rfl
  | cons hd tl _ => simp [List.attach_cons]

/-- Evaluation of a ground term in `(α, fn)`. -/
def GTerm.eval {α : Type} (fn : ℕ → List α → α) : GTerm → α
  | .app f args => fn f (args.attach.map fun ⟨t, _⟩ => t.eval fn)

theorem GTerm.eval_app {α : Type} (fn : ℕ → List α → α) (f : ℕ) (args : List GTerm) :
    (GTerm.app f args).eval fn = fn f (args.map (GTerm.eval fn)) := by
  rw [GTerm.eval]
  congr 1
  induction args with
  | nil => rfl
  | cons hd tl _ => simp [List.attach_cons]

/-- Ground substitution into an open term. -/
def UTerm.substG (θ : ℕ → GTerm) : UTerm → GTerm
  | .var v => θ v
  | .app f args => .app f (args.attach.map fun ⟨t, _⟩ => t.substG θ)

theorem UTerm.substG_app (θ : ℕ → GTerm) (f : ℕ) (args : List UTerm) :
    (UTerm.app f args).substG θ = .app f (args.map (UTerm.substG θ)) := by
  rw [UTerm.substG]
  congr 1
  induction args with
  | nil => rfl
  | cons hd tl _ => simp [List.attach_cons]

theorem UTerm.substG_wf {σ : UFSig} {θ : ℕ → GTerm} (hθ : ∀ v, (θ v).wf σ.withConst = true) :
    ∀ {t : UTerm}, t.wf σ = true → (t.substG θ).wf σ.withConst = true
  | .var v, _ => by simpa [UTerm.substG] using hθ v
  | .app f args, h => by
    rw [UTerm.wf_app] at h
    rw [UTerm.substG_app, GTerm.wf_app]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.length_map, List.mem_map] at h ⊢
    obtain ⟨⟨hf, hlen⟩, hall⟩ := h
    refine ⟨⟨by simp [UFSig.withConst]; omega, ?_⟩, ?_⟩
    · simp only [UFSig.withConst, List.getD_eq_getElem?_getD] at hlen ⊢
      rw [List.getElem?_append_left hf]; exact hlen
    · rintro _ ⟨u, hu, rfl⟩
      exact UTerm.substG_wf hθ (hall u hu)

/-- Satisfaction of a literal under `(α, fn, rel)` and assignment `ρ`. -/
def ULit.holds {α : Type} (fn : ℕ → List α → α) (rel : ℕ → List α → Bool) (ρ : ℕ → α) : ULit → Prop
  | .eq true a b => a.eval fn ρ = b.eval fn ρ
  | .eq false a b => a.eval fn ρ ≠ b.eval fn ρ
  | .rel true r args => rel r (args.map (UTerm.eval fn ρ)) = true
  | .rel false r args => rel r (args.map (UTerm.eval fn ρ)) = false

/-- Satisfaction of a finite universal clause list on a full carrier `α`. -/
def Satisfies {α : Type} (fn : ℕ → List α → α) (rel : ℕ → List α → Bool) (F : List UClause) : Prop :=
  ∀ C ∈ F, ∀ ρ : ℕ → α, ∃ L ∈ C, L.holds fn rel ρ

/-- Satisfaction of a finite universal clause list restricted to a nonempty decidable domain
`dom : ℕ → Bool` inside `ℕ`. -/
def SatisfiesOn (dom : ℕ → Bool) (fn : ℕ → List ℕ → ℕ) (rel : ℕ → List ℕ → Bool)
    (F : List UClause) : Prop :=
  ∀ C ∈ F, ∀ ρ : ℕ → ℕ, (∀ v, dom (ρ v) = true) → ∃ L ∈ C, L.holds fn rel ρ

/-! ## Three computable model notions and their exact bridges -/

/-- **Model notion 1 (`Primcodable` computable model)**: a nonempty `Primcodable` carrier with
computable operations and computable relations satisfying every universal clause in `F`. -/
def PrimcodableModel (σ : UFSig) (F : List UClause) : Prop :=
  ∃ (α : Type) (_ : Primcodable α) (_ : Nonempty α)
    (fn : ℕ → List α → α) (rel : ℕ → List α → Bool),
    Computable₂ fn ∧ Computable₂ rel ∧ Satisfies fn rel F ∧
    UClausesWf σ F = true

/-- **Model notion 2 (Classical decidable-domain computable structure on `ℕ`)**:
a nonempty computable domain `dom : ℕ → Bool`, computable operations `fn` closed on `dom` for all
valid `σ`-arities, and computable relations `rel`, satisfying `F` on `dom`. -/
def DecidableDomainModel (σ : UFSig) (F : List UClause) : Prop :=
  ∃ (dom : ℕ → Bool) (fn : ℕ → List ℕ → ℕ) (rel : ℕ → List ℕ → Bool),
    Computable dom ∧ (∃ d, dom d = true) ∧
    Computable₂ fn ∧ Computable₂ rel ∧
    (∀ f args, f < σ.funArities.length → args.length = σ.funArities.getD f 0 →
      (∀ a ∈ args, dom a = true) → dom (fn f args) = true) ∧
    SatisfiesOn dom fn rel F ∧
    UClausesWf σ F = true

/-! ## Bijective `Primcodable` coding of `GTerm`, `UTerm`, `ULit` -/

mutual
def gtCode : GTerm → ℕ
  | .app f args => Nat.pair f (gtListCode args)
def gtListCode : List GTerm → ℕ
  | [] => 0
  | t :: ts => Nat.pair (gtCode t) (gtListCode ts) + 1
end

mutual
def codeGT (n : ℕ) : GTerm :=
  .app n.unpair.1 (codeGTList n.unpair.2)
termination_by 2 * n + 1
decreasing_by
  have := Nat.unpair_right_le n; omega

def codeGTList (m : ℕ) : List GTerm :=
  match m with
  | 0 => []
  | k + 1 => codeGT k.unpair.1 :: codeGTList k.unpair.2
termination_by 2 * m
decreasing_by
  · have := Nat.unpair_left_le k; omega
  · have := Nat.unpair_right_le k; omega
end

theorem codeGT_gtCode_pair :
    (∀ t : GTerm, codeGT (gtCode t) = t) ∧
    (∀ ts : List GTerm, codeGTList (gtListCode ts) = ts) := by
  have h : ∀ n : ℕ,
      (∀ t : GTerm, 2 * gtCode t + 1 ≤ n → codeGT (gtCode t) = t) ∧
      (∀ ts : List GTerm, 2 * gtListCode ts ≤ n → codeGTList (gtListCode ts) = ts) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun t ht => by omega, fun ts hts => ?_⟩
      cases ts with
      | nil => simp [gtListCode, codeGTList]
      | cons _ _ => simp [gtListCode] at hts
    | succ n ih =>
      refine ⟨fun t ht => ?_, fun ts hts => ?_⟩
      · cases t with
        | app f args =>
          rw [gtCode] at ht
          rw [gtCode, codeGT, Nat.unpair_pair]
          congr 1
          have hle : 2 * gtListCode args ≤ n := by
            have := Nat.right_le_pair f (gtListCode args); omega
          exact ih.2 args hle
      · cases ts with
        | nil => simp [gtListCode, codeGTList]
        | cons t ts =>
          rw [gtListCode] at hts
          rw [gtListCode, codeGTList, Nat.unpair_pair]
          have h1 : 2 * gtCode t + 1 ≤ n := by
            have := Nat.left_le_pair (gtCode t) (gtListCode ts); omega
          have h2 : 2 * gtListCode ts ≤ n := by
            have := Nat.right_le_pair (gtCode t) (gtListCode ts); omega
          rw [ih.1 t h1, ih.2 ts h2]
  exact ⟨fun t => (h (2 * gtCode t + 1)).1 t le_rfl, fun ts => (h (2 * gtListCode ts)).2 ts le_rfl⟩

theorem gtCode_codeGT_pair :
    (∀ n : ℕ, gtCode (codeGT n) = n) ∧
    (∀ m : ℕ, gtListCode (codeGTList m) = m) := by
  have h : ∀ N : ℕ,
      (∀ n : ℕ, 2 * n + 1 ≤ N → gtCode (codeGT n) = n) ∧
      (∀ m : ℕ, 2 * m ≤ N → gtListCode (codeGTList m) = m) := by
    intro N
    induction N with
    | zero =>
      refine ⟨fun n hn => by omega, fun m hm => ?_⟩
      have : m = 0 := by omega
      subst this; simp [codeGTList, gtListCode]
    | succ N ih =>
      refine ⟨fun n hn => ?_, fun m hm => ?_⟩
      · rw [codeGT, gtCode]
        have hle : 2 * n.unpair.2 ≤ N := by have := Nat.unpair_right_le n; omega
        rw [ih.2 n.unpair.2 hle, Nat.pair_unpair]
      · cases m with
        | zero => simp [codeGTList, gtListCode]
        | succ k =>
          rw [codeGTList, gtListCode]
          have h1 : 2 * k.unpair.1 + 1 ≤ N := by have := Nat.unpair_left_le k; omega
          have h2 : 2 * k.unpair.2 ≤ N := by have := Nat.unpair_right_le k; omega
          rw [ih.1 k.unpair.1 h1, ih.2 k.unpair.2 h2, Nat.pair_unpair]
  exact ⟨fun n => (h (2 * n + 1)).1 n le_rfl, fun m => (h (2 * m)).2 m le_rfl⟩

def gtEquiv : GTerm ≃ ℕ := ⟨gtCode, codeGT, codeGT_gtCode_pair.1, gtCode_codeGT_pair.1⟩

instance : DecidableEq GTerm := fun a b => decidable_of_iff (gtCode a = gtCode b) gtEquiv.injective.eq_iff

instance : Primcodable GTerm := Primcodable.ofEquiv ℕ gtEquiv

theorem primrec_gtCode : Primrec gtCode := Primrec.of_equiv (e := gtEquiv)
theorem primrec_codeGT : Primrec codeGT := Primrec.of_equiv_symm (e := gtEquiv)

theorem gtCode_encode_eq (t : GTerm) : Encodable.encode t = gtCode t := rfl

/-- Check that `gtListCode` equals Mathlib's `Primcodable.list` encoding of `List GTerm`. -/
theorem gtListCode_eq_encode : ∀ ts : List GTerm, gtListCode ts = Encodable.encode ts
  | [] => rfl
  | t :: ts => by
    show Nat.pair (gtCode t) (gtListCode ts) + 1 = Nat.pair (Encodable.encode t) (Encodable.encode ts) + 1
    rw [gtListCode_eq_encode ts]; rfl

theorem primrec_gtApp : Primrec₂ GTerm.app := by
  have h1 : Primrec fun p : ℕ × List GTerm => GTerm.app p.1 p.2 :=
    (primrec_codeGT.comp (Primrec₂.natPair.comp Primrec.fst (Primrec.encode.comp Primrec.snd))).of_eq fun p => by
      rw [← gtListCode_eq_encode p.2]
      exact codeGT_gtCode_pair.1 (.app p.1 p.2)
  exact h1.to₂

theorem primrec_gtWf (σ : UFSig) : Primrec (GTerm.wf σ) := by
  -- Well-founded recursion on `gtCode t`: every child `u ∈ args` has `gtCode u < gtListCode args`,
  -- also when `f = 0` and `args = [u]`: `gtListCode [u] = Nat.pair (gtCode u) 0 + 1 > gtCode u`.
  -- Hence `gtCode u < gtListCode args ≤ gtCode (.app f args)`.
  have hchild : ∀ (args : List GTerm) (u : GTerm), u ∈ args → gtCode u < gtListCode args := by
    intro args
    induction args with
    | nil => intro _ h; cases h
    | cons hd tl ih =>
      intro u hu
      simp only [gtListCode]
      rcases List.mem_cons.mp hu with rfl | hmem
      · exact Nat.lt_succ_of_le (Nat.left_le_pair _ _)
      · exact lt_of_lt_of_le (ih u hmem) ((Nat.right_le_pair _ _).trans (Nat.le_succ _))
  let step : List Bool → Bool := fun L =>
    let n := L.length
    let f := n.unpair.1
    let args := (Encodable.decode (α := List GTerm) n.unpair.2).getD []
    decide (f < σ.funArities.length) &&
    decide (args.length = σ.funArities.getD f 0) &&
    args.all fun u => L.getD (gtCode u) false
  have hstep : Primrec step := by
    have hf : Primrec fun L : List Bool => L.length.unpair.1 :=
      Primrec.fst.comp (Primrec.unpair.comp Primrec.list_length)
    have hargs : Primrec fun L : List Bool =>
        (Encodable.decode (α := List GTerm) L.length.unpair.2).getD [] :=
      Primrec.option_getD.comp
        ((Primrec.decode (α := List GTerm)).comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.list_length)))
        (Primrec.const ([] : List GTerm))
    have hall : Primrec fun L : List Bool =>
        ((Encodable.decode (α := List GTerm) L.length.unpair.2).getD []).all fun u => L.getD (gtCode u) false := by
      have hbody : Primrec₂ fun (L : List Bool) (p : Bool × GTerm) =>
          p.1 && L.getD (gtCode p.2) false :=
        (Primrec.and.comp (Primrec.fst.comp Primrec.snd)
          ((Primrec.list_getD false).comp Primrec.fst (primrec_gtCode.comp (Primrec.snd.comp Primrec.snd)))).to₂
      refine (Primrec.list_foldl hargs (Primrec.const true) hbody).of_eq fun L => ?_
      have hfold : ∀ (xs : List GTerm) (init : Bool),
          xs.foldl (fun acc u => acc && L.getD (gtCode u) false) init =
            (init && xs.all fun u => L.getD (gtCode u) false) := by
        intro xs; induction xs with
        | nil => intro init; simp
        | cons hd tl ih =>
          intro init
          simp only [List.foldl_cons, List.all_cons, ih, Bool.and_assoc]
      simpa using hfold _ true
    exact Primrec.and.comp
      (Primrec.and.comp
        (Primrec.nat_lt.comp hf (Primrec.const σ.funArities.length)).decide
        (Primrec.eq.comp (Primrec.list_length.comp hargs)
          ((Primrec.list_getD 0).comp (Primrec.const σ.funArities) hf)).decide)
      hall
  have hF : Primrec₂ fun (_ : Unit) (n : ℕ) => (codeGT n).wf σ := by
    refine Primrec.nat_strong_rec (fun _ n => (codeGT n).wf σ)
      (g := fun _ L => some (step L))
      (Primrec.option_some.comp (hstep.comp Primrec.snd)).to₂ ?_
    intro _ n
    congr 1
    have hdec : Encodable.decode (α := List GTerm) n.unpair.2 = some (codeGTList n.unpair.2) := by
      have h1 : Encodable.encode (codeGTList n.unpair.2) = n.unpair.2 :=
        (gtListCode_eq_encode _).symm.trans (gtCode_codeGT_pair.2 n.unpair.2)
      conv_lhs => rw [← h1]
      exact Encodable.encodek (codeGTList n.unpair.2)
    show step ((List.range n).map fun m => (codeGT m).wf σ) = (codeGT n).wf σ
    simp only [step, List.length_map, List.length_range, hdec, Option.getD_some]
    rw [codeGT, GTerm.wf_app]
    congr 1
    have hall_eq : ∀ (xs : List GTerm) (p q : GTerm → Bool),
        (∀ u ∈ xs, p u = q u) → xs.all p = xs.all q := by
      intro xs p q hpq; induction xs with
      | nil => rfl
      | cons hd tl ih =>
        simp only [List.all_cons, hpq hd List.mem_cons_self, ih fun u hu => hpq u (List.mem_cons_of_mem _ hu)]
    refine hall_eq _ _ _ fun u hu => ?_
    have hlt : gtCode u < n := by
      have h1 := hchild (codeGTList n.unpair.2) u hu
      rw [gtCode_codeGT_pair.2] at h1
      exact lt_of_lt_of_le h1 (Nat.unpair_right_le n)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt,
      Option.map_some, Option.getD_some, codeGT_gtCode_pair.1]
  exact (hF.comp (Primrec.const ()) primrec_gtCode).of_eq fun t => by
    show (codeGT (gtCode t)).wf σ = t.wf σ
    rw [codeGT_gtCode_pair.1]

/-- **Computable ground diagram** on `GTerm` over `σ.withConst` satisfying `F`:
total computable ground equality congruence `eqG` and ground relation tables `relG` satisfying
all `σ.withConst`-ground substitutions of every clause `C ∈ F`. -/
def ComputableGroundDiagram (σ : UFSig) (F : List UClause) : Prop :=
  UClausesWf σ F = true ∧
  ∃ (eqG : GTerm → GTerm → Bool) (relG : ℕ → List GTerm → Bool),
    Computable₂ eqG ∧ Computable₂ relG ∧
    (∀ t, t.wf σ.withConst = true → eqG t t = true) ∧
    (∀ t u, t.wf σ.withConst = true → u.wf σ.withConst = true → eqG t u = true → eqG u t = true) ∧
    (∀ t u v, t.wf σ.withConst = true → u.wf σ.withConst = true → v.wf σ.withConst = true →
      eqG t u = true → eqG u v = true → eqG t v = true) ∧
    (∀ f a b, f < σ.withConst.funArities.length →
      a.length = σ.withConst.funArities.getD f 0 → (hba : b.length = a.length) →
      (∀ t ∈ a, t.wf σ.withConst = true) → (∀ t ∈ b, t.wf σ.withConst = true) →
      (∀ i (hi : i < a.length), eqG a[i] (b[i]'(hba ▸ hi)) = true) →
      eqG (.app f a) (.app f b) = true) ∧
    (∀ r a b, r < σ.relArities.length →
      a.length = σ.relArities.getD r 0 → (hba : b.length = a.length) →
      (∀ t ∈ a, t.wf σ.withConst = true) → (∀ t ∈ b, t.wf σ.withConst = true) →
      (∀ i (hi : i < a.length), eqG a[i] (b[i]'(hba ▸ hi)) = true) →
      relG r a = relG r b) ∧
    (∀ C ∈ F, ∀ θ : ℕ → GTerm, (∀ v, (θ v).wf σ.withConst = true) →
      ∃ L ∈ C, match L with
        | .eq true t u => eqG (t.substG θ) (u.substG θ) = true
        | .eq false t u => eqG (t.substG θ) (u.substG θ) = false
        | .rel true r args => relG r (args.map (UTerm.substG θ)) = true
        | .rel false r args => relG r (args.map (UTerm.substG θ)) = false)

/-! ## Bridge 1: `PrimcodableModel σ F ↔ DecidableDomainModel σ F` (finite & infinite cases) -/

private theorem eval_map_hom {α β : Type} (σ : UFSig) (φ : α → β)
    (fn₁ : ℕ → List α → α) (fn₂ : ℕ → List β → β)
    (hfn : ∀ f args, f < σ.funArities.length → args.length = σ.funArities.getD f 0 →
      φ (fn₁ f args) = fn₂ f (args.map φ))
    (ρ : ℕ → α) :
    ∀ {t : UTerm}, t.wf σ = true → φ (t.eval fn₁ ρ) = t.eval fn₂ (fun v => φ (ρ v))
  | .var _, _ => by simp [UTerm.eval]
  | .app f args, hwf => by
    rw [UTerm.wf_app] at hwf
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hwf
    rw [UTerm.eval_app, UTerm.eval_app, hfn f _ hwf.1.1 (by simp [hwf.1.2]), List.map_map]
    congr 1
    refine List.map_congr_left fun u hu => ?_
    exact eval_map_hom σ φ fn₁ fn₂ hfn ρ (hwf.2 u hu)

private theorem idxOf_getElem_of_nodup {α : Type} [DecidableEq α] :
    ∀ {L : List α}, L.Nodup → ∀ (i : ℕ) (hi : i < L.length), L.idxOf L[i] = i
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | a :: tl, hnd, 0, _ => by simp [List.idxOf_cons_self]
  | a :: tl, hnd, i + 1, hi => by
    rw [List.nodup_cons] at hnd
    have hi' : i < tl.length := Nat.lt_of_succ_lt_succ hi
    have hne : a ≠ tl[i] := fun h => hnd.1 (h ▸ List.getElem_mem hi')
    simp only [List.getElem_cons_succ, List.idxOf_cons_ne _ hne]
    exact congrArg Nat.succ (idxOf_getElem_of_nodup hnd.2 i hi')

private theorem idxOf_eq_length_of_not_mem {α : Type} [DecidableEq α] {L : List α} {x : α} (h : x ∉ L) :
    L.idxOf x = L.length := by
  induction L with
  | nil => rfl
  | cons a tl ih =>
    have hne : a ≠ x := fun hax => h (hax ▸ List.mem_cons_self)
    have htl : x ∉ tl := fun hmem => h (List.mem_cons_of_mem _ hmem)
    simp [List.idxOf_cons_ne _ hne, ih htl]

/-- **Bridge 1**: Existence of a `Primcodable` computable model is equivalent to existence of a
classical computable structure on a nonempty decidable subset `dom : ℕ → Bool` of `ℕ`.
The reverse direction handles finite domains (`Fin L.length`) and infinite domains (`ℕ` via
effective monotone enumeration) separately. -/
theorem primcodableModel_iff_decidableDomainModel (σ : UFSig) (F : List UClause) :
    PrimcodableModel σ F ↔ DecidableDomainModel σ F := by
  constructor
  · -- `Primcodable` carrier `α` → decidable canonical-code subset `{n | (decode₂ α n).isSome}` of `ℕ`.
    rintro ⟨α, instP, ⟨a₀⟩, fn, rel, hfn, hrel, hsat, hwf⟩
    let dom : ℕ → Bool := fun n => (Encodable.decode₂ α n).isSome
    let fnN : ℕ → List ℕ → ℕ := fun f args =>
      Encodable.encode (fn f (args.map fun n => (Encodable.decode₂ α n).getD a₀))
    let relN : ℕ → List ℕ → Bool := fun r args =>
      rel r (args.map fun n => (Encodable.decode₂ α n).getD a₀)
    have hdom : Computable dom :=
      (Primrec.option_isSome.comp (Primrec.decode₂ (α := α))).to_comp
    have hdecMap : Primrec fun args : List ℕ =>
        args.map fun n => (Encodable.decode₂ α n).getD a₀ := by
      have hitem : Primrec fun n : ℕ => (Encodable.decode₂ α n).getD a₀ :=
        Primrec.option_getD.comp (Primrec.decode₂ (α := α)) (Primrec.const a₀)
      have hfold : Primrec fun args : List ℕ =>
          args.reverse.foldl (fun acc n => (Encodable.decode₂ α n).getD a₀ :: acc) [] :=
        Primrec.list_foldl (Primrec.list_reverse.comp Primrec.id) (Primrec.const ([] : List α))
          (Primrec.list_cons.comp (hitem.comp (Primrec.snd.comp Primrec.snd))
            (Primrec.fst.comp Primrec.snd)).to₂
      refine hfold.of_eq fun args => ?_
      rw [List.foldl_reverse]
      induction args with
      | nil => rfl
      | cons hd tl ih => simp [ih]
    have hfnN : Computable₂ fnN :=
      (Primrec.encode.to_comp.comp (hfn.comp Computable.fst (hdecMap.to_comp.comp Computable.snd))).to₂
    have hrelN : Computable₂ relN :=
      (hrel.comp Computable.fst (hdecMap.to_comp.comp Computable.snd)).to₂
    refine ⟨dom, fnN, relN, hdom, ⟨Encodable.encode a₀, by simp [dom, Encodable.decode₂_encode]⟩,
      hfnN, hrelN, ?_, ?_, hwf⟩
    · intro f args _ _ _
      simp [dom, fnN, Encodable.decode₂_encode]
    · intro C hC ρ hρ
      let ρ' : ℕ → α := fun v => (Encodable.decode₂ α (ρ v)).getD a₀
      have hdec_enc : ∀ n, dom n = true → Encodable.encode ((Encodable.decode₂ α n).getD a₀) = n := by
        intro n hn
        cases hd : Encodable.decode₂ α n with
        | none => simp [dom, hd] at hn
        | some a => exact Encodable.decode₂_eq_some.mp hd
      have hEval_aux : ∀ (t : UTerm), t.wf σ = true →
          Encodable.encode (t.eval fn ρ') = t.eval fnN ρ := by
        intro t ht
        have h1 := eval_map_hom σ Encodable.encode fn fnN
          (fun f args _ _ => by
            show Encodable.encode (fn f args) =
              Encodable.encode (fn f ((args.map Encodable.encode).map fun n => (Encodable.decode₂ α n).getD a₀))
            rw [List.map_map]
            congr 2
            have hm : args.map ((fun n => (Encodable.decode₂ α n).getD a₀) ∘ Encodable.encode) = args :=
              (List.map_congr_left fun x _ => by simp [Encodable.decode₂_encode]).trans (List.map_id' args)
            exact hm.symm)
          ρ' ht
        have hρ_eq : (fun v => Encodable.encode (ρ' v)) = ρ := funext fun v => hdec_enc (ρ v) (hρ v)
        rwa [hρ_eq] at h1
      have hEval : ∀ {t : UTerm}, t.wf σ = true →
          t.eval fnN ρ = Encodable.encode (t.eval fn ρ') := fun ht => (hEval_aux _ ht).symm
      obtain ⟨L, hLC, hL⟩ := hsat C hC ρ'
      have hLwf : L.wf σ = true := by
        simp only [UClausesWf, List.all_eq_true] at hwf
        exact hwf C hC L hLC
      refine ⟨L, hLC, ?_⟩
      cases L with
      | eq pos a b =>
        simp only [ULit.wf, Bool.and_eq_true] at hLwf
        cases pos with
        | false =>
          simp only [ULit.holds] at hL ⊢
          rw [hEval hLwf.1, hEval hLwf.2]
          exact fun h => hL (Encodable.encode_injective h)
        | true =>
          simp only [ULit.holds] at hL ⊢
          rw [hEval hLwf.1, hEval hLwf.2]
          exact congrArg Encodable.encode hL
      | rel pos r args =>
        simp only [ULit.wf, Bool.and_eq_true, List.all_eq_true] at hLwf
        have hargs : (args.map (UTerm.eval fnN ρ)).map (fun n => (Encodable.decode₂ α n).getD a₀) =
            args.map (UTerm.eval fn ρ') := by
          rw [List.map_map]
          refine List.map_congr_left fun u hu => ?_
          simp only [Function.comp_apply, hEval (hLwf.2 u hu), Encodable.decode₂_encode, Option.getD_some]
        cases pos <;> simpa [ULit.holds, relN, hargs] using hL
  · -- Classical decidable domain `dom : ℕ → Bool` → `Primcodable` carrier (finite vs infinite case).
    rintro ⟨dom, fn, rel, hdom, ⟨d₀, hd₀⟩, hfn, hrel, hclosed, hsat, hwf⟩
    by_cases hfin : ∃ B : ℕ, ∀ n, dom n = true → n < B
    · -- **Finite case**: enumerate the finite nonempty domain in a duplicate-free list `L` and transfer to `Fin L.length`.
      obtain ⟨B, hB⟩ := hfin
      let L : List ℕ := (List.range B).filter fun n => dom n
      have hL_mem : ∀ n, n ∈ L ↔ dom n = true := fun n => by
        simp only [L, List.mem_filter, List.mem_range]
        exact ⟨And.right, fun hn => ⟨hB n hn, hn⟩⟩
      have hL_nodup : L.Nodup := (List.nodup_range (n := B)).filter _
      have hL_ne : 0 < L.length := by
        have hmem : d₀ ∈ L := (hL_mem d₀).mpr hd₀
        exact List.length_pos_of_mem hmem
      let α := Fin L.length
      have hne : Nonempty α := ⟨⟨0, hL_ne⟩⟩
      let toN : α → ℕ := fun i => L[i.1]'i.2
      let ofN : ℕ → α := fun n =>
        let idx := L.idxOf n
        if h : idx < L.length then ⟨idx, h⟩ else ⟨0, hL_ne⟩
      have htoN_dom : ∀ i : α, dom (toN i) = true := fun i =>
        (hL_mem _).mp (List.getElem_mem i.2)
      have htoN_ofN : ∀ n, dom n = true → toN (ofN n) = n := fun n hn => by
        have hmem : n ∈ L := (hL_mem n).mpr hn
        have hlt : L.idxOf n < L.length := List.idxOf_lt_length_iff.mpr hmem
        simp only [ofN, toN, hlt, ↓reduceDIte, List.getElem_idxOf]
      have hofN_toN : ∀ i : α, ofN (toN i) = i := fun i => by
        have hidx : L.idxOf (L[i.1]'i.2) = i.1 := idxOf_getElem_of_nodup hL_nodup i.1 i.2
        ext; simp [ofN, toN, hidx, i.2]
      have htoN_inj : Function.Injective toN := fun i j hij => by
        rw [← hofN_toN i, ← hofN_toN j, hij]
      let fnF : ℕ → List α → α := fun f args => ofN (fn f (args.map toN))
      let relF : ℕ → List α → Bool := fun r args => rel r (args.map toN)
      have htoN_prim : Primrec toN := by
        have hval : Primrec fun i : α => i.1 := by
          have : (fun i : α => i.1) = Encodable.encode := rfl
          rw [this]; exact Primrec.encode
        exact ((Primrec.list_getD 0).comp (Primrec.const L) hval).of_eq fun i => by
          simp [toN, List.getD_eq_getElem?_getD, i.2]
      have hofN_prim : Primrec ofN := by
        have hidx : Primrec fun n : ℕ => L.idxOf n := by
          have hfind : Primrec fun n : ℕ =>
              (List.range L.length).find? fun i => decide (L.getD i 0 = n) := by
            have hstep : Primrec₂ fun (n : ℕ) (p : Option ℕ × ℕ) =>
                Option.casesOn (motive := fun _ => Option ℕ) p.1
                  (if decide (L.getD p.2 0 = n) = true then some p.2 else none) some :=
              (Primrec.option_casesOn (Primrec.fst.comp Primrec.snd)
                (Primrec.ite
                  (Primrec.eq.comp
                    ((Primrec.eq.comp ((Primrec.list_getD 0).comp (Primrec.const L) (Primrec.snd.comp Primrec.snd))
                      Primrec.fst).decide)
                    (Primrec.const true))
                  (Primrec.option_some.comp (Primrec.snd.comp Primrec.snd))
                  (Primrec.const (none : Option ℕ)))
                (Primrec.option_some.comp Primrec.snd).to₂).to₂
            refine (Primrec.list_foldl (Primrec.const (List.range L.length))
              (Primrec.const (none : Option ℕ)) hstep).of_eq fun n => ?_
            have hfold : ∀ (xs : List ℕ) (init : Option ℕ),
                xs.foldl (fun acc i => Option.casesOn acc
                  (if decide (L.getD i 0 = n) = true then some i else none) some) init =
                  match init with
                  | some v => some v
                  | none => xs.find? fun i => decide (L.getD i 0 = n) := by
              intro xs; induction xs with
              | nil => intro init; cases init <;> rfl
              | cons hd tl ih =>
                intro init
                cases init with
                | some v =>
                  simp only [List.foldl_cons]
                  exact ih (some v)
                | none =>
                  simp only [List.foldl_cons, List.find?]
                  cases h : decide (L.getD hd 0 = n) with
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    exact ih none
                  | true =>
                    simp only [↓reduceIte]
                    exact ih (some hd)
            simpa using hfold (List.range L.length) none
          refine (Primrec.option_getD.comp hfind (Primrec.const L.length)).of_eq fun n => ?_
          cases hf : (List.range L.length).find? (fun i => decide (L.getD i 0 = n)) with
          | none =>
            simp only [Option.getD_none]
            have hnot : n ∉ L := by
              intro hmem
              obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
              have hno := List.find?_eq_none.mp hf i (List.mem_range.mpr hi)
              simp [List.getD_eq_getElem?_getD, hi] at hno
            exact (idxOf_eq_length_of_not_mem hnot).symm
          | some i =>
            have hmem : i < L.length := List.mem_range.mp (List.mem_of_find?_eq_some hf)
            have hsat : L[i] = n := by
              have := List.find?_some hf
              simpa [List.getD_eq_getElem?_getD, hmem] using this
            rw [Option.getD_some, ← hsat, idxOf_getElem_of_nodup hL_nodup i hmem]
        have hcode : Primrec fun n : ℕ => if L.idxOf n < L.length then L.idxOf n else 0 :=
          Primrec.ite (Primrec.nat_lt.comp hidx (Primrec.const L.length)) hidx (Primrec.const 0)
        refine (Primrec.option_getD.comp ((Primrec.decode (α := α)).comp hcode)
          (Primrec.const (⟨0, hL_ne⟩ : α))).of_eq fun n => ?_
        by_cases hlt : L.idxOf n < L.length
        · have hdec : Encodable.decode (α := α) (L.idxOf n) = some ⟨L.idxOf n, hlt⟩ :=
            Encodable.encodek (⟨L.idxOf n, hlt⟩ : α)
          simp only [ofN, hlt, ↓reduceIte, ↓reduceDIte, hdec, Option.getD_some]
        · have hdec : Encodable.decode (α := α) 0 = some ⟨0, hL_ne⟩ :=
            Encodable.encodek (⟨0, hL_ne⟩ : α)
          simp only [ofN, hlt, ↓reduceIte, ↓reduceDIte, hdec, Option.getD_some]
      have hmapToN : Primrec fun args : List α => args.map toN := by
        have hfold : Primrec fun args : List α =>
            args.reverse.foldl (fun acc x => toN x :: acc) [] :=
          Primrec.list_foldl (Primrec.list_reverse.comp Primrec.id) (Primrec.const ([] : List ℕ))
            (Primrec.list_cons.comp (htoN_prim.comp (Primrec.snd.comp Primrec.snd))
              (Primrec.fst.comp Primrec.snd)).to₂
        refine hfold.of_eq fun args => ?_
        rw [List.foldl_reverse]
        induction args with
        | nil => rfl
        | cons hd tl ih => simp [ih]
      have hfnF : Computable₂ fnF :=
        (hofN_prim.to_comp.comp (hfn.comp Computable.fst (hmapToN.to_comp.comp Computable.snd))).to₂
      have hrelF : Computable₂ relF :=
        (hrel.comp Computable.fst (hmapToN.to_comp.comp Computable.snd)).to₂
      refine ⟨α, inferInstance, hne, fnF, relF, hfnF, hrelF, ?_, hwf⟩
      intro C hC ρ
      have hEval : ∀ {t : UTerm}, t.wf σ = true →
          toN (t.eval fnF ρ) = t.eval fn (fun v => toN (ρ v)) :=
        eval_map_hom σ toN fnF fn
          (fun f args hf hlen =>
            htoN_ofN _ (hclosed f _ hf (by simp [hlen]) fun a ha => by
              obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha; exact htoN_dom i))
          ρ
      obtain ⟨L, hLC, hL⟩ := hsat C hC (fun v => toN (ρ v)) (fun v => htoN_dom (ρ v))
      have hLwf : L.wf σ = true := by
        simp only [UClausesWf, List.all_eq_true] at hwf
        exact hwf C hC L hLC
      refine ⟨L, hLC, ?_⟩
      cases L with
      | eq pos a b =>
        simp only [ULit.wf, Bool.and_eq_true] at hLwf
        cases pos with
        | false =>
          simp only [ULit.holds] at hL ⊢
          exact fun heq => hL ((hEval hLwf.1).symm.trans ((congrArg toN heq).trans (hEval hLwf.2)))
        | true =>
          simp only [ULit.holds] at hL ⊢
          exact htoN_inj ((hEval hLwf.1).trans (hL.trans (hEval hLwf.2).symm))
      | rel pos r args =>
        simp only [ULit.wf, Bool.and_eq_true, List.all_eq_true] at hLwf
        have hargs : (args.map (UTerm.eval fnF ρ)).map toN = args.map (UTerm.eval fn (fun v => toN (ρ v))) := by
          rw [List.map_map]
          exact List.map_congr_left fun u hu => hEval (hLwf.2 u hu)
        cases pos <;> simpa [ULit.holds, relF, hargs] using hL
    · -- **Infinite case**: `{n | dom n = true}` is unbounded, so its effective monotone enumeration
      -- `enumD : ℕ → ℕ` gives a computable bijection with `ℕ` (`Primcodable`).
      have hinf : ∀ B : ℕ, ∃ n, B ≤ n ∧ dom n = true := fun B => by
        by_contra h
        push Not at h
        exact hfin ⟨B, fun n hn => by
          by_contra hge
          have hle : B ≤ n := Nat.le_of_not_lt hge
          exact h n hle hn⟩
      let nextDom : ℕ → ℕ := fun B => Nat.find (hinf B)
      have hnextDom_spec : ∀ B, B ≤ nextDom B ∧ dom (nextDom B) = true :=
        fun B => Nat.find_spec (hinf B)
      have hnextDom_min : ∀ B m, m < nextDom B → B ≤ m → dom m = false := fun B m hlt hle => by
        have h := Nat.find_min (hinf B) hlt
        cases hdm : dom m with
        | false => rfl
        | true => exact absurd ⟨hle, hdm⟩ h
      have hnextDom_comp : Computable nextDom := by
        have htest : Computable₂ fun B n : ℕ => decide (B ≤ n) && dom n :=
          (Primrec.and.to_comp.comp
            ((Primrec.nat_le.comp Primrec.fst Primrec.snd).decide).to_comp
            (hdom.comp Computable.snd)).to₂
        exact (Partrec.rfind htest.partrec₂).of_eq_tot fun B => Nat.mem_rfind.mpr
          ⟨by simp [(hnextDom_spec B).1, (hnextDom_spec B).2],
           fun {m} hm => by
             by_cases hle : B ≤ m
             · simp [hle, hnextDom_min B m hm hle]
             · simp [hle]⟩
      let enumD : ℕ → ℕ := Nat.rec (nextDom 0) fun _ prev => nextDom (prev + 1)
      have henumD_comp : Computable enumD :=
        Computable.nat_rec Computable.id (Computable.const (nextDom 0))
          (hnextDom_comp.comp (Primrec.succ.to_comp.comp (Computable.snd.comp Computable.snd))).to₂
      have henumD_dom : ∀ k, dom (enumD k) = true := fun k => by
        cases k with
        | zero => exact (hnextDom_spec 0).2
        | succ k => exact (hnextDom_spec (enumD k + 1)).2
      have henumD_strictMono : StrictMono enumD :=
        strictMono_nat_of_lt_succ fun k => Nat.lt_of_succ_le (hnextDom_spec (enumD k + 1)).1
      have hle_enumD : ∀ k, k ≤ enumD k := fun k => by
        induction k with
        | zero => exact Nat.zero_le _
        | succ k ih =>
          have hlt : enumD k < enumD (k + 1) := henumD_strictMono (Nat.lt_succ_self k)
          omega
      have henumD_surj : ∀ n, dom n = true → ∃ k ≤ n, enumD k = n := by
        classical
        intro n
        induction n using Nat.strong_induction_on with
        | _ n ih =>
          intro hn
          have hex : ∃ k : ℕ, n ≤ enumD k := ⟨n, hle_enumD n⟩
          let k := @Nat.find (fun j => n ≤ enumD j) (fun j => Nat.decLe n (enumD j)) hex
          have hle : n ≤ enumD k := @Nat.find_spec (fun j => n ≤ enumD j) (fun j => Nat.decLe n (enumD j)) hex
          have heq : enumD k = n := by
            cases hk : k with
            | zero =>
              have hle0 : n ≤ nextDom 0 := by simpa [hk, enumD] using hle
              by_contra hne
              have hlt : n < nextDom 0 := Nat.lt_of_le_of_ne hle0 (Ne.symm hne)
              have hf := hnextDom_min 0 n hlt (Nat.zero_le n)
              rw [hn] at hf; cases hf
            | succ k' =>
              have hmin : ¬ (n ≤ enumD k') :=
                @Nat.find_min (fun j => n ≤ enumD j) (fun j => Nat.decLe n (enumD j)) hex k' (by omega)
              have hgt : enumD k' + 1 ≤ n := by omega
              have hle1 : n ≤ nextDom (enumD k' + 1) := by simpa [hk, enumD] using hle
              by_contra hne
              have hlt : n < nextDom (enumD k' + 1) := Nat.lt_of_le_of_ne hle1 (Ne.symm hne)
              have hf := hnextDom_min (enumD k' + 1) n hlt hgt
              rw [hn] at hf; cases hf
          exact ⟨k, by have := hle_enumD k; omega, heq⟩
      let invD : ℕ → ℕ := fun n =>
        ((List.range (n + 1)).find? fun k => @decide (enumD k = n) (instDecidableEqNat _ _)).getD 0
      have hinvD_comp : Computable invD := by
        let scan : ℕ → ℕ → Option ℕ := fun n m =>
          Nat.rec (motive := fun _ => Option ℕ) none
            (fun k acc => match acc with
              | some v => some v
              | none => if @decide (enumD k = n) (instDecidableEqNat _ _) = true then some k else none) m
        have hscan : Computable₂ scan := by
          have hite : Computable fun q : (ℕ × ℕ) × (ℕ × Option ℕ) =>
              if @decide (enumD q.2.1 = q.1.1) (instDecidableEqNat _ _) = true then some q.2.1 else none :=
            (Computable.cond
              (Primrec.eq.decide.to_comp.comp
                (henumD_comp.comp (Computable.fst.comp Computable.snd))
                (Computable.fst.comp Computable.fst))
              (Primrec.option_some.to_comp.comp (Computable.fst.comp Computable.snd))
              (Computable.const (none : Option ℕ))).of_eq fun q => by
                by_cases h : enumD q.2.1 = q.1.1 <;> simp [h]
          have hstep1 : Computable fun pq : (ℕ × ℕ) × (ℕ × Option ℕ) =>
              match pq.2.2 with
              | some v => some v
              | none => if @decide (enumD pq.2.1 = pq.1.1) (instDecidableEqNat _ _) = true then some pq.2.1 else none :=
            (Computable.option_casesOn (Computable.snd.comp Computable.snd)
              hite (Primrec.option_some.to_comp.comp Computable.snd).to₂).of_eq fun pq => by
                rcases pq with ⟨p, k, acc⟩; cases acc <;> rfl
          exact Computable.nat_rec Computable.snd (Computable.const (none : Option ℕ)) hstep1.to₂
        have hscan_eq : ∀ n m, scan n m = (List.range m).find? fun k => @decide (enumD k = n) (instDecidableEqNat _ _) := fun n m => by
          induction m with
          | zero => rfl
          | succ m ih =>
            change (match scan n m with
              | some v => some v
              | none => if @decide (enumD m = n) (instDecidableEqNat _ _) = true then some m else none) = _
            rw [ih, List.range_succ, List.find?_append]
            cases (List.range m).find? fun k => @decide (enumD k = n) (instDecidableEqNat _ _) with
            | some v => rfl
            | none =>
              simp only [List.find?_cons, List.find?_nil, Option.none_or]
              by_cases h : enumD m = n <;> simp [h]
        have hfind : Computable fun n : ℕ => (List.range (n + 1)).find? fun k => @decide (enumD k = n) (instDecidableEqNat _ _) :=
          (hscan.comp Computable.id (Primrec.succ.to_comp)).of_eq fun n => hscan_eq n (n + 1)
        exact Primrec.option_getD.to_comp.comp hfind (Computable.const 0)
      have henum_inv : ∀ n, dom n = true → enumD (invD n) = n := fun n hn => by
        obtain ⟨k, hkn, rfl⟩ := henumD_surj n hn
        unfold invD
        cases hf : (List.range (enumD k + 1)).find? (fun j => @decide (enumD j = enumD k) (instDecidableEqNat _ _)) with
        | none =>
          have hno := List.find?_eq_none.mp hf k (List.mem_range.mpr (Nat.lt_succ_of_le hkn))
          simp at hno
        | some j =>
          have hj := List.find?_some hf
          simp only [decide_eq_true_eq] at hj
          simpa using hj
      let fnN : ℕ → List ℕ → ℕ := fun f args => invD (fn f (args.map enumD))
      let relN : ℕ → List ℕ → Bool := fun r args => rel r (args.map enumD)
      have hmapEnum : Computable fun args : List ℕ => args.map enumD := by
        let build : List ℕ → ℕ → List ℕ := fun args m =>
          Nat.rec [] (fun i acc => acc ++ [enumD (args.getD i 0)]) m
        have hbuild : Computable₂ build :=
          Computable.nat_rec Computable.snd (Computable.const ([] : List ℕ))
            (Primrec.list_append.to_comp.comp
              (Computable.snd.comp Computable.snd)
              (Primrec.list_cons.to_comp.comp
                (henumD_comp.comp ((Primrec.list_getD 0).to_comp.comp
                  (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd)))
                (Computable.const ([] : List ℕ)))).to₂
        refine (hbuild.comp Computable.id Primrec.list_length.to_comp).of_eq fun args => ?_
        have htake : ∀ m ≤ args.length, build args m = (args.take m).map enumD := fun m => by
          induction m with
          | zero => intro _; rfl
          | succ m ih =>
            intro hle
            have hlt : m < args.length := by omega
            change build args m ++ [enumD (args.getD m 0)] = _
            rw [ih (by omega), List.take_succ_eq_append_getElem hlt, List.map_append,
              List.map_cons, List.map_nil, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
              Option.getD_some]
        simpa using htake args.length le_rfl
      have hfnN : Computable₂ fnN :=
        (hinvD_comp.comp (hfn.comp Computable.fst (hmapEnum.comp Computable.snd))).to₂
      have hrelN : Computable₂ relN :=
        (hrel.comp Computable.fst (hmapEnum.comp Computable.snd)).to₂
      refine ⟨ℕ, inferInstance, ⟨0⟩, fnN, relN, hfnN, hrelN, ?_, hwf⟩
      intro C hC ρ
      have hEval : ∀ {t : UTerm}, t.wf σ = true →
          enumD (t.eval fnN ρ) = t.eval fn (fun v => enumD (ρ v)) :=
        eval_map_hom σ enumD fnN fn
          (fun f args hf hlen =>
            henum_inv _ (hclosed f _ hf (by simp [hlen]) fun a ha => by
              obtain ⟨k, _, rfl⟩ := List.mem_map.mp ha; exact henumD_dom k))
          ρ
      obtain ⟨L, hLC, hL⟩ := hsat C hC (fun v => enumD (ρ v)) (fun v => henumD_dom (ρ v))
      have hLwf : L.wf σ = true := by
        simp only [UClausesWf, List.all_eq_true] at hwf
        exact hwf C hC L hLC
      refine ⟨L, hLC, ?_⟩
      cases L with
      | eq pos a b =>
        simp only [ULit.wf, Bool.and_eq_true] at hLwf
        cases pos with
        | false =>
          simp only [ULit.holds] at hL ⊢
          exact fun heq => hL ((hEval hLwf.1).symm.trans ((congrArg enumD heq).trans (hEval hLwf.2)))
        | true =>
          simp only [ULit.holds] at hL ⊢
          exact henumD_strictMono.injective ((hEval hLwf.1).trans (hL.trans (hEval hLwf.2).symm))
      | rel pos r args =>
        simp only [ULit.wf, Bool.and_eq_true, List.all_eq_true] at hLwf
        have hargs : (args.map (UTerm.eval fnN ρ)).map enumD =
            args.map (UTerm.eval fn (fun v => enumD (ρ v))) := by
          rw [List.map_map]
          exact List.map_congr_left fun u hu => hEval (hLwf.2 u hu)
        cases pos <;> simpa [ULit.holds, relN, hargs] using hL

/-! ## Bridge 2: `DecidableDomainModel σ F ↔ ComputableGroundDiagram σ F` (term-generated substructure) -/

/-- **Bridge 2 (Conservative fresh constant + term-generated substructure)**:
A finite universal clause theory `F` over `σ` has a classical computable model on a nonempty
decidable domain **if and only if** `GTerm σ.withConst` admits a computable ground equality
congruence and computable ground relation tables satisfying all ground substitutions of `F`. -/
theorem decidableDomainModel_iff_groundDiagram (σ : UFSig) (F : List UClause) :
    DecidableDomainModel σ F ↔ ComputableGroundDiagram σ F := by
  constructor
  · -- Forward: interpret the fresh constant `c₀` by any `d₀` with `dom d₀ = true`, and evaluate `GTerm`.
    rintro ⟨dom, fn, rel, _, ⟨d₀, hd₀⟩, hfn, hrel, hclosed, hsat, hwf⟩
    let fnPlus : ℕ → List ℕ → ℕ := fun f args =>
      if f = σ.freshConst then d₀ else fn f args
    have hfnPlus : Computable₂ fnPlus := by
      have h1 : Computable fun p : ℕ × List ℕ => fnPlus p.1 p.2 :=
        (Computable.cond
          (Primrec.eq.decide.to_comp.comp Computable.fst (Computable.const σ.freshConst))
          (Computable.const d₀)
          hfn).of_eq fun p => by
            by_cases h : p.1 = σ.freshConst <;> simp [fnPlus, h]
      exact h1.to₂
    have hclosedPlus : ∀ f args, f < σ.withConst.funArities.length →
        args.length = σ.withConst.funArities.getD f 0 →
        (∀ a ∈ args, dom a = true) → dom (fnPlus f args) = true := by
      intro f args hf hlen hargs
      by_cases hfc : f = σ.freshConst
      · simp [fnPlus, hfc, hd₀]
      · have hf_lt : f < σ.funArities.length := by
          simp only [UFSig.withConst, UFSig.freshConst, List.length_append, List.length_singleton] at hf hfc
          omega
        simp only [fnPlus, hfc, ↓reduceIte]
        refine hclosed f args hf_lt ?_ hargs
        simp only [UFSig.withConst, List.getD_eq_getElem?_getD] at hlen ⊢
        rwa [List.getElem?_append_left hf_lt] at hlen
    -- Computability of `GTerm.eval fnPlus` via strong recursion on `gtCode`:
    have hevalG_comp : Computable (GTerm.eval fnPlus) := by
      have hchild : ∀ (args : List GTerm) (u : GTerm), u ∈ args → gtCode u < gtListCode args := by
        intro args
        induction args with
        | nil => intro _ h; cases h
        | cons hd tl ih =>
          intro u hu
          simp only [gtListCode]
          rcases List.mem_cons.mp hu with rfl | hmem
          · exact Nat.lt_succ_of_le (Nat.left_le_pair _ _)
          · exact lt_of_lt_of_le (ih u hmem) ((Nat.right_le_pair _ _).trans (Nat.le_succ _))
      -- Compute the table `tab k = (List.range k).map (fun m => (codeGT m).eval fnPlus)`.
      let tabStep : List ℕ → ℕ := fun L =>
        let n := L.length
        let f := n.unpair.1
        let args := (Encodable.decode (α := List GTerm) n.unpair.2).getD []
        fnPlus f (args.map fun u => L.getD (gtCode u) 0)
      have htabStep : Computable tabStep := by
        have hf : Primrec fun L : List ℕ => L.length.unpair.1 :=
          Primrec.fst.comp (Primrec.unpair.comp Primrec.list_length)
        have hargs : Primrec fun L : List ℕ =>
            (Encodable.decode (α := List GTerm) L.length.unpair.2).getD [] :=
          Primrec.option_getD.comp
            ((Primrec.decode (α := List GTerm)).comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.list_length)))
            (Primrec.const ([] : List GTerm))
        have hmap : Primrec fun L : List ℕ =>
            ((Encodable.decode (α := List GTerm) L.length.unpair.2).getD []).map fun u => L.getD (gtCode u) 0 := by
          have hfold : Primrec fun L : List ℕ =>
              ((Encodable.decode (α := List GTerm) L.length.unpair.2).getD []).reverse.foldl
                (fun acc u => L.getD (gtCode u) 0 :: acc) [] :=
            Primrec.list_foldl (Primrec.list_reverse.comp hargs) (Primrec.const ([] : List ℕ))
              (Primrec.list_cons.comp
                ((Primrec.list_getD 0).comp Primrec.fst (primrec_gtCode.comp (Primrec.snd.comp Primrec.snd)))
                (Primrec.fst.comp Primrec.snd)).to₂
          refine hfold.of_eq fun L => ?_
          rw [List.foldl_reverse]
          generalize ((Encodable.decode (α := List GTerm) L.length.unpair.2).getD []) = xs
          induction xs with
          | nil => rfl
          | cons hd tl _ => simp
        exact hfnPlus.comp hf.to_comp hmap.to_comp
      let tab : ℕ → List ℕ := Nat.rec [] fun _ L => L ++ [tabStep L]
      have htab_comp : Computable tab :=
        Computable.nat_rec Computable.id (Computable.const ([] : List ℕ))
          (Primrec.list_append.to_comp.comp (Computable.snd.comp Computable.snd)
            (Primrec.list_cons.to_comp.comp (htabStep.comp (Computable.snd.comp Computable.snd))
              (Computable.const ([] : List ℕ)))).to₂
      have htab_eq : ∀ k, tab k = (List.range k).map fun m => (codeGT m).eval fnPlus := fun k => by
        induction k with
        | zero => rfl
        | succ k ih =>
          change tab k ++ [tabStep (tab k)] = _
          rw [ih, List.range_succ, List.map_append, List.map_cons, List.map_nil]
          congr 2
          have hdec : Encodable.decode (α := List GTerm) k.unpair.2 = some (codeGTList k.unpair.2) := by
            have h1 : Encodable.encode (codeGTList k.unpair.2) = k.unpair.2 :=
              (gtListCode_eq_encode _).symm.trans (gtCode_codeGT_pair.2 k.unpair.2)
            conv_lhs => rw [← h1]
            exact Encodable.encodek (codeGTList k.unpair.2)
          simp only [tabStep, List.length_map, List.length_range, hdec, Option.getD_some]
          rw [codeGT, GTerm.eval_app]
          congr 1
          refine List.map_congr_left fun u hu => ?_
          have hlt : gtCode u < k := by
            have h1 := hchild (codeGTList k.unpair.2) u hu
            rw [gtCode_codeGT_pair.2] at h1
            exact lt_of_lt_of_le h1 (Nat.unpair_right_le k)
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt,
            Option.map_some, Option.getD_some, codeGT_gtCode_pair.1]
      refine ((Primrec.list_getD 0).to_comp.comp
        (htab_comp.comp (Primrec.succ.to_comp.comp primrec_gtCode.to_comp))
        primrec_gtCode.to_comp).of_eq fun t => ?_
      have heq : (tab (gtCode t + 1)).getD (gtCode t) 0 = GTerm.eval fnPlus t :=
        (congrArg (fun L => L.getD (gtCode t) 0) (htab_eq (gtCode t + 1))).trans
          (by simp [List.getD_eq_getElem?_getD, codeGT_gtCode_pair.1])
      exact heq
    have hevalG_dom : ∀ {t : GTerm}, t.wf σ.withConst = true → dom (t.eval fnPlus) = true := by
      have aux : ∀ n (t : GTerm), gtCode t ≤ n → t.wf σ.withConst = true → dom (t.eval fnPlus) = true := by
        intro n
        induction n with
        | zero =>
          intro t hle ht
          cases t with
          | app f args =>
            rw [GTerm.wf_app] at ht
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ht
            rw [GTerm.eval_app]
            refine hclosedPlus f _ ht.1.1 (by simp [ht.1.2]) fun a ha => ?_
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
            cases args with
            | nil => cases hu
            | cons hd tl =>
              have h1 : 0 < gtListCode (hd :: tl) := Nat.succ_pos _
              have h2 : gtListCode (hd :: tl) ≤ gtCode (.app f (hd :: tl)) := Nat.right_le_pair _ _
              omega
        | succ n ih =>
          intro t hle ht
          cases t with
          | app f args =>
            rw [GTerm.wf_app] at ht
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ht
            rw [GTerm.eval_app]
            refine hclosedPlus f _ ht.1.1 (by simp [ht.1.2]) fun a ha => ?_
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
            have hlt : gtCode u < gtCode (.app f args) := by
              have hchild : ∀ (xs : List GTerm) (u : GTerm), u ∈ xs → gtCode u < gtListCode xs := by
                intro xs; induction xs with
                | nil => intro _ h; cases h
                | cons hd tl ihx =>
                  intro v hv; simp only [gtListCode]
                  rcases List.mem_cons.mp hv with rfl | hmem
                  · exact Nat.lt_succ_of_le (Nat.left_le_pair _ _)
                  · exact lt_of_lt_of_le (ihx v hmem) ((Nat.right_le_pair _ _).trans (Nat.le_succ _))
              exact lt_of_lt_of_le (hchild args u hu) (Nat.right_le_pair f _)
            exact ih u (by omega) (ht.2 u hu)
      intro t ht; exact aux (gtCode t) t le_rfl ht
    let eqG : GTerm → GTerm → Bool := fun t u => decide (t.eval fnPlus = u.eval fnPlus)
    let relG : ℕ → List GTerm → Bool := fun r args => rel r (args.map (GTerm.eval fnPlus))
    have heqG : Computable₂ eqG :=
      (Primrec.eq.decide.to_comp.comp
        (hevalG_comp.comp Computable.fst) (hevalG_comp.comp Computable.snd)).to₂
    have hmapEval : Computable fun args : List GTerm => args.map (GTerm.eval fnPlus) := by
      let build : List GTerm → ℕ → List ℕ := fun args m =>
        Nat.rec [] (fun i acc => acc ++ [(args.getD i (c0Term σ)).eval fnPlus]) m
      have hbuild : Computable₂ build :=
        Computable.nat_rec Computable.snd (Computable.const ([] : List ℕ))
          (Primrec.list_append.to_comp.comp (Computable.snd.comp Computable.snd)
            (Primrec.list_cons.to_comp.comp
              (hevalG_comp.comp ((Primrec.list_getD (c0Term σ)).to_comp.comp
                (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd)))
              (Computable.const ([] : List ℕ)))).to₂
      refine (hbuild.comp Computable.id Primrec.list_length.to_comp).of_eq fun args => ?_
      have htake : ∀ m ≤ args.length, build args m = (args.take m).map (GTerm.eval fnPlus) := fun m => by
        induction m with
        | zero => intro _; rfl
        | succ m ih =>
          intro hle
          have hlt : m < args.length := by omega
          change build args m ++ [(args.getD m (c0Term σ)).eval fnPlus] = _
          rw [ih (by omega), List.take_succ_eq_append_getElem hlt, List.map_append,
            List.map_cons, List.map_nil, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
            Option.getD_some]
      simpa using htake args.length le_rfl
    have hrelG : Computable₂ relG := (hrel.comp Computable.fst (hmapEval.comp Computable.snd)).to₂
    refine ⟨hwf, eqG, relG, heqG, hrelG, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t _; simp [eqG]
    · intro t u _ _ h; simp only [eqG, decide_eq_true_eq] at h ⊢; exact h.symm
    · intro t u v _ _ _ h1 h2; simp only [eqG, decide_eq_true_eq] at h1 h2 ⊢; exact h1.trans h2
    · intro f a b _ _ hlen _ _ hall
      simp only [eqG, decide_eq_true_eq, GTerm.eval_app]
      congr 1
      refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => ?_
      simp only [List.getElem_map]
      have hi : i < a.length := by simpa using hi1
      simpa [eqG] using hall i hi
    · intro r a b _ _ hlen _ _ hall
      simp only [relG]
      congr 1
      refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => ?_
      simp only [List.getElem_map]
      have hi : i < a.length := by simpa using hi1
      simpa [eqG] using hall i hi
    · intro C hC θ hθ
      have hEvalSub : ∀ {t : UTerm}, t.wf σ = true →
          (t.substG θ).eval fnPlus = t.eval fn (fun v => (θ v).eval fnPlus) := by
        let rec aux : ∀ (t : UTerm), t.wf σ = true →
            (t.substG θ).eval fnPlus = t.eval fn (fun v => (θ v).eval fnPlus)
          | .var v, _ => by simp [UTerm.substG, UTerm.eval]
          | .app f args, ht => by
            rw [UTerm.wf_app] at ht
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ht
            rw [UTerm.substG_app, GTerm.eval_app, UTerm.eval_app]
            have hne : f ≠ σ.freshConst := by unfold UFSig.freshConst; omega
            simp only [fnPlus, hne, ↓reduceIte]
            congr 1
            rw [List.map_map]
            exact List.map_congr_left fun u hu => aux u (ht.2 u hu)
        exact fun {t} ht => aux t ht
      obtain ⟨L, hLC, hL⟩ := hsat C hC (fun v => (θ v).eval fnPlus) (fun v => hevalG_dom (hθ v))
      have hLwf : L.wf σ = true := by
        simp only [UClausesWf, List.all_eq_true] at hwf
        exact hwf C hC L hLC
      refine ⟨L, hLC, ?_⟩
      cases L with
      | eq pos a b =>
        simp only [ULit.wf, Bool.and_eq_true] at hLwf
        cases pos <;> simp only [ULit.holds] at hL <;>
          simp [eqG, hEvalSub hLwf.1, hEvalSub hLwf.2, hL]
      | rel pos r args =>
        simp only [ULit.wf, Bool.and_eq_true, List.all_eq_true] at hLwf
        have hargs : (args.map (UTerm.substG θ)).map (GTerm.eval fnPlus) =
            args.map (UTerm.eval fn (fun v => (θ v).eval fnPlus)) := by
          rw [List.map_map]
          exact List.map_congr_left fun u hu => hEvalSub (hLwf.2 u hu)
        cases pos <;> simpa [ULit.holds, relG, hargs] using hL
  · -- Backward: **Term-generated substructure** on canonical least-code representatives.
    rintro ⟨hwf, eqG, relG, heqG, hrelG, hrefl, hsymm, htrans, hfcong, hrcong, hsatG⟩
    let wfPlus : ℕ → Bool := fun n => (codeGT n).wf σ.withConst
    have hwfPlus : Primrec wfPlus := (primrec_gtWf σ.withConst).comp primrec_codeGT
    let canonOpt : GTerm → Option ℕ := fun t =>
      (List.range (gtCode t + 1)).find? fun m => wfPlus m && eqG (codeGT m) t
    let canon : GTerm → ℕ := fun t => (canonOpt t).getD 0
    have hcanon_comp : Computable canon := by
      let scan : GTerm → ℕ → Option ℕ := fun t k =>
        Nat.rec none (fun m acc => match acc with
          | some v => some v
          | none => if wfPlus m && eqG (codeGT m) t then some m else none) k
      have hscan : Computable₂ scan := by
        have htest : Computable fun q : (GTerm × ℕ) × (ℕ × Option ℕ) =>
            wfPlus q.2.1 && eqG (codeGT q.2.1) q.1.1 :=
          Primrec.and.to_comp.comp (hwfPlus.to_comp.comp (Computable.fst.comp Computable.snd))
            (heqG.comp (primrec_codeGT.to_comp.comp (Computable.fst.comp Computable.snd))
              (Computable.fst.comp Computable.fst))
        have hite : Computable fun q : (GTerm × ℕ) × (ℕ × Option ℕ) =>
            if wfPlus q.2.1 && eqG (codeGT q.2.1) q.1.1 then some q.2.1 else none :=
          (Computable.cond htest (Primrec.option_some.to_comp.comp (Computable.fst.comp Computable.snd))
            (Computable.const (none : Option ℕ))).of_eq fun q => by
              cases wfPlus q.2.1 && eqG (codeGT q.2.1) q.1.1 <;> rfl
        have hstep1 : Computable fun pq : (GTerm × ℕ) × (ℕ × Option ℕ) =>
            match pq.2.2 with | some v => some v | none => if wfPlus pq.2.1 && eqG (codeGT pq.2.1) pq.1.1 then some pq.2.1 else none :=
          (Computable.option_casesOn (Computable.snd.comp Computable.snd)
            hite (Primrec.option_some.to_comp.comp Computable.snd).to₂).of_eq fun pq => by
              rcases pq with ⟨p, k, acc⟩; cases acc <;> rfl
        exact Computable.nat_rec Computable.snd (Computable.const (none : Option ℕ)) hstep1.to₂
      have hscan_eq : ∀ t k, scan t k = (List.range k).find? fun m => wfPlus m && eqG (codeGT m) t := fun t k => by
        induction k with
        | zero => rfl
        | succ k ih =>
          simp only [scan, List.range_succ, List.find?_append, ih]
          cases (List.range k).find? fun m => wfPlus m && eqG (codeGT m) t with
          | some v => rfl
          | none =>
            simp only [List.find?_cons, List.find?_nil, Option.none_or]
            cases wfPlus k && eqG (codeGT k) t <;> rfl
      have hopt : Computable canonOpt :=
        (hscan.comp Computable.id (Primrec.succ.to_comp.comp primrec_gtCode.to_comp)).of_eq fun t =>
          hscan_eq t (gtCode t + 1)
      exact Primrec.option_getD.to_comp.comp hopt (Computable.const 0)
    let dom : ℕ → Bool := fun n => wfPlus n && decide (canon (codeGT n) = n)
    have hdom_comp : Computable dom :=
      Primrec.and.to_comp.comp hwfPlus.to_comp
        (Primrec.eq.decide.to_comp.comp (hcanon_comp.comp primrec_codeGT.to_comp) Computable.id)
    have hcanon_spec : ∀ {t : GTerm}, t.wf σ.withConst = true →
        wfPlus (canon t) = true ∧ eqG (codeGT (canon t)) t = true ∧
        ∀ m < canon t, wfPlus m = true → eqG (codeGT m) t = false := by
      intro t ht
      unfold canon canonOpt
      cases hf : (List.range (gtCode t + 1)).find? (fun m => wfPlus m && eqG (codeGT m) t) with
      | none =>
        have hno := List.find?_eq_none.mp hf (gtCode t) (List.mem_range.mpr (Nat.lt_succ_self _))
        simp [wfPlus, codeGT_gtCode_pair.1, ht, hrefl t ht] at hno
      | some m =>
        have hsat := List.find?_some hf
        simp only [Bool.and_eq_true] at hsat
        simp only [Option.getD_some]
        refine ⟨hsat.1, hsat.2, fun k hkm hkwf => ?_⟩
        have hlt_t : k < gtCode t + 1 := by
          have hm_le : m < gtCode t + 1 := List.mem_range.mp (List.mem_of_find?_eq_some hf)
          omega
        have hfirst : ∀ (xs : List ℕ) (p : ℕ → Bool) (m k : ℕ),
            xs.find? p = some m → (∀ (i j : ℕ), i < j → ∀ (hi : i < xs.length) (hj : j < xs.length), xs[i]'hi < xs[j]'hj) →
            k ∈ xs → k < m → p k = false := by
          intro xs p m k hfx hmono hk hkm
          induction xs with
          | nil => cases hfx
          | cons hd tl ih =>
            simp only [List.find?] at hfx
            cases hp : p hd with
            | true =>
              rw [hp] at hfx
              cases hfx
              rcases List.mem_cons.mp hk with rfl | hktl
              · omega
              · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hktl
                have hgt := hmono 0 (j + 1) (Nat.succ_pos j) (Nat.succ_pos _) (Nat.succ_lt_succ hj)
                simp at hgt; omega
            | false =>
              rw [hp] at hfx
              rcases List.mem_cons.mp hk with rfl | hktl
              · exact hp
              · exact ih hfx (fun i j hij hi hj =>
                  hmono (i + 1) (j + 1) (Nat.succ_lt_succ hij) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj))
                  hktl
        have hf_k := hfirst (List.range (gtCode t + 1)) (fun j => wfPlus j && eqG (codeGT j) t) m k hf
          (fun i j hij hi hj => by simpa using hij) (List.mem_range.mpr hlt_t) hkm
        simp [hkwf] at hf_k
        exact hf_k
    have hcanon_eq : ∀ {t u : GTerm}, t.wf σ.withConst = true → u.wf σ.withConst = true →
        eqG t u = true → canon t = canon u := by
      intro t u ht hu htu
      have ⟨hw1, he1, hmin1⟩ := hcanon_spec ht
      have ⟨hw2, he2, hmin2⟩ := hcanon_spec hu
      have h12 : eqG (codeGT (canon t)) u = true := htrans _ _ _ hw1 ht hu he1 htu
      have h21 : eqG (codeGT (canon u)) t = true := htrans _ _ _ hw2 hu ht he2 (hsymm _ _ ht hu htu)
      rcases lt_trichotomy (canon t) (canon u) with hlt | heq | hgt
      · have := hmin2 (canon t) hlt hw1; rw [h12] at this; cases this
      · exact heq
      · have := hmin1 (canon u) hgt hw2; rw [h21] at this; cases this
    have hcanon_dom : ∀ {t : GTerm}, t.wf σ.withConst = true → dom (canon t) = true := by
      intro t ht
      have ⟨hw, he, _⟩ := hcanon_spec ht
      simp only [dom, hw, Bool.true_and, decide_eq_true_eq]
      exact hcanon_eq hw ht he
    have hdom_spec : ∀ {n}, dom n = true → wfPlus n = true ∧ canon (codeGT n) = n := fun hn => by
      simp only [dom, Bool.and_eq_true, decide_eq_true_eq] at hn; exact hn
    let fnD : ℕ → List ℕ → ℕ := fun f args => canon (.app f (args.map codeGT))
    let relD : ℕ → List ℕ → Bool := fun r args => relG r (args.map codeGT)
    have hmapCodeGT : Primrec fun args : List ℕ => args.map codeGT := by
      have hfold : Primrec fun args : List ℕ =>
          args.reverse.foldl (fun acc n => codeGT n :: acc) [] :=
        Primrec.list_foldl (Primrec.list_reverse.comp Primrec.id) (Primrec.const ([] : List GTerm))
          (Primrec.list_cons.comp (primrec_codeGT.comp (Primrec.snd.comp Primrec.snd))
            (Primrec.fst.comp Primrec.snd)).to₂
      refine hfold.of_eq fun args => ?_
      rw [List.foldl_reverse]
      induction args with
      | nil => rfl
      | cons hd tl ih => simp [ih]
    have hfnD_comp : Computable₂ fnD :=
      (hcanon_comp.comp (primrec_gtApp.to_comp.comp Computable.fst (hmapCodeGT.to_comp.comp Computable.snd))).to₂
    have hrelD_comp : Computable₂ relD :=
      (hrelG.comp Computable.fst (hmapCodeGT.to_comp.comp Computable.snd)).to₂
    refine ⟨dom, fnD, relD, hdom_comp, ⟨canon (c0Term σ), hcanon_dom (c0Term_wf σ)⟩,
      hfnD_comp, hrelD_comp, ?_, ?_, hwf⟩
    · intro f args hf hlen hargs
      have happ_wf : (GTerm.app f (args.map codeGT)).wf σ.withConst = true := by
        rw [GTerm.wf_app]
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_map, List.all_eq_true, List.mem_map]
        refine ⟨⟨by simp [UFSig.withConst]; omega, ?_⟩, ?_⟩
        · simp only [UFSig.withConst, List.getD_eq_getElem?_getD] at hlen ⊢
          rw [List.getElem?_append_left hf]; exact hlen
        · rintro _ ⟨a, ha, rfl⟩; exact (hdom_spec (hargs a ha)).1
      exact hcanon_dom happ_wf
    · intro C hC ρ hρ
      let θ : ℕ → GTerm := fun v => codeGT (ρ v)
      have hθ_wf : ∀ v, (θ v).wf σ.withConst = true := fun v => (hdom_spec (hρ v)).1
      have hEvalD : ∀ {t : UTerm}, t.wf σ = true → t.eval fnD ρ = canon (t.substG θ) := by
        let rec hEvalD_aux : ∀ (t : UTerm), t.wf σ = true → t.eval fnD ρ = canon (t.substG θ)
          | .var v, _ => by simpa [UTerm.eval, UTerm.substG, θ] using (hdom_spec (hρ v)).2.symm
          | .app f args, ht => by
            rw [UTerm.wf_app] at ht
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ht
            rw [UTerm.eval_app, UTerm.substG_app]
            show canon (.app f ((args.map (UTerm.eval fnD ρ)).map codeGT)) =
              canon (.app f (args.map (UTerm.substG θ)))
            have hfPlus : f < σ.withConst.funArities.length := by
              simp [UFSig.withConst]; omega
            have hlenPlus : args.length = σ.withConst.funArities.getD f 0 := by
              simp only [UFSig.withConst, List.getD_eq_getElem?_getD]
              rw [List.getElem?_append_left ht.1.1]; exact ht.1.2
            have hih : ∀ u (hu : u ∈ args), u.eval fnD ρ = canon (u.substG θ) := fun u hu =>
              hEvalD_aux u (ht.2 u hu)
            have hwf1 : ∀ u ∈ args, (codeGT (u.eval fnD ρ)).wf σ.withConst = true := fun u hu => by
              rw [hih u hu]
              exact (hcanon_spec (UTerm.substG_wf hθ_wf (ht.2 u hu))).1
            have hwf2 : ∀ u ∈ args, (u.substG θ).wf σ.withConst = true := fun u hu =>
              UTerm.substG_wf hθ_wf (ht.2 u hu)
            have hwfL : (GTerm.app f ((args.map (UTerm.eval fnD ρ)).map codeGT)).wf σ.withConst = true := by
              rw [GTerm.wf_app]
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_map, List.all_eq_true, List.mem_map]
              refine ⟨⟨hfPlus, hlenPlus⟩, ?_⟩
              rintro _ ⟨y, ⟨u, hu, rfl⟩, rfl⟩
              exact hwf1 u hu
            have hwfR : (GTerm.app f (args.map (UTerm.substG θ))).wf σ.withConst = true := by
              rw [GTerm.wf_app]
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_map, List.all_eq_true, List.mem_map]
              refine ⟨⟨hfPlus, hlenPlus⟩, ?_⟩
              rintro _ ⟨u, hu, rfl⟩; exact hwf2 u hu
            refine hcanon_eq hwfL hwfR (hfcong f _ _ hfPlus (by simp [hlenPlus]) (by simp)
              (fun x hx => by
                obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
                obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
                exact hwf1 u hu)
              (fun x hx => by obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx; exact hwf2 u hu)
              fun i hi => ?_)
            have hi' : i < args.length := by simpa using hi
            simp only [List.getElem_map]
            rw [hih args[i] (List.getElem_mem hi')]
            exact (hcanon_spec (hwf2 args[i] (List.getElem_mem hi'))).2.1
        termination_by t _ => sizeOf t
        decreasing_by
          have h1 := List.sizeOf_lt_of_mem hu
          simp only [UTerm.app.sizeOf_spec]
          omega
        exact fun {t} ht => hEvalD_aux t ht
      obtain ⟨L, hLC, hL⟩ := hsatG C hC θ hθ_wf
      have hLwf : L.wf σ = true := by
        simp only [UClausesWf, List.all_eq_true] at hwf
        exact hwf C hC L hLC
      refine ⟨L, hLC, ?_⟩
      cases L with
      | eq pos a b =>
        simp only [ULit.wf, Bool.and_eq_true] at hLwf
        have hwa := UTerm.substG_wf hθ_wf hLwf.1
        have hwb := UTerm.substG_wf hθ_wf hLwf.2
        cases pos with
        | false =>
          simp only [ULit.holds]
          rw [hEvalD hLwf.1, hEvalD hLwf.2]
          intro heq
          have h1 := (hcanon_spec hwa).2.1
          have h2 := (hcanon_spec hwb).2.1
          rw [heq] at h1
          have h3 := htrans _ _ _ hwa (hcanon_spec hwb).1 hwb (hsymm _ _ (hcanon_spec hwb).1 hwa h1) h2
          simp only at hL
          rw [h3] at hL; cases hL
        | true =>
          simp only [ULit.holds]
          rw [hEvalD hLwf.1, hEvalD hLwf.2]
          exact hcanon_eq hwa hwb hL
      | rel pos r args =>
        simp only [ULit.wf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hLwf
        have hrel_eq : relD r (args.map (UTerm.eval fnD ρ)) = relG r (args.map (UTerm.substG θ)) := by
          refine hrcong r _ _ hLwf.1.1 (by simp [hLwf.1.2]) (by simp) ?_ ?_ ?_
          · intro x hx
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
            rw [hEvalD (hLwf.2 u hu)]
            exact (hcanon_spec (UTerm.substG_wf hθ_wf (hLwf.2 u hu))).1
          · intro x hx
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
            exact UTerm.substG_wf hθ_wf (hLwf.2 u hu)
          · intro i hi
            have hi' : i < args.length := by simpa using hi
            simp only [List.getElem_map]
            rw [hEvalD (hLwf.2 args[i] (List.getElem_mem hi'))]
            exact (hcanon_spec (UTerm.substG_wf hθ_wf (hLwf.2 args[i] (List.getElem_mem hi')))).2.1
        cases pos <;> simpa [ULit.holds, hrel_eq] using hL

/-! ## Coding of `UTerm`, `ULit`, `UClause` and uniform `Σ⁰₃` upper bound -/

mutual
def utCode : UTerm → ℕ
  | .var v => 2 * v
  | .app f args => 2 * Nat.pair f (utListCode args) + 1
def utListCode : List UTerm → ℕ
  | [] => 0
  | t :: ts => Nat.pair (utCode t) (utListCode ts) + 1
end

mutual
def codeUT (n : ℕ) : UTerm :=
  if h : n % 2 = 0 then .var (n / 2)
  else .app (n / 2).unpair.1 (codeUTList (n / 2).unpair.2)
termination_by 2 * n + 1
decreasing_by
  have := Nat.unpair_right_le (n / 2); omega

def codeUTList (m : ℕ) : List UTerm :=
  match m with
  | 0 => []
  | k + 1 => codeUT k.unpair.1 :: codeUTList k.unpair.2
termination_by 2 * m
decreasing_by
  · have := Nat.unpair_left_le k; omega
  · have := Nat.unpair_right_le k; omega
end

theorem codeUT_utCode_pair :
    (∀ t : UTerm, codeUT (utCode t) = t) ∧
    (∀ ts : List UTerm, codeUTList (utListCode ts) = ts) := by
  have h : ∀ N : ℕ,
      (∀ t : UTerm, 2 * utCode t + 1 ≤ N → codeUT (utCode t) = t) ∧
      (∀ ts : List UTerm, 2 * utListCode ts ≤ N → codeUTList (utListCode ts) = ts) := by
    intro N
    induction N with
    | zero =>
      refine ⟨fun t ht => by omega, fun ts hts => ?_⟩
      cases ts with
      | nil => simp [codeUTList, utListCode]
      | cons _ _ => simp [utListCode] at hts
    | succ N ih =>
      refine ⟨fun t ht => ?_, fun ts hts => ?_⟩
      · cases t with
        | var v =>
          rw [utCode, codeUT]
          have h0 : (2 * v) % 2 = 0 := by omega
          have h1 : (2 * v) / 2 = v := by omega
          simp [h0, h1]
        | app f args =>
          rw [utCode, codeUT]
          have h0 : (2 * Nat.pair f (utListCode args) + 1) % 2 ≠ 0 := by omega
          have h1 : (2 * Nat.pair f (utListCode args) + 1) / 2 = Nat.pair f (utListCode args) := by omega
          simp only [h0, ↓reduceDIte, h1, Nat.unpair_pair]
          congr 1
          have hle : 2 * utListCode args ≤ N := by
            rw [utCode] at ht
            have := Nat.right_le_pair f (utListCode args); omega
          exact ih.2 args hle
      · cases ts with
        | nil => simp [codeUTList, utListCode]
        | cons t ts =>
          rw [utListCode, codeUTList, Nat.unpair_pair]
          have h1 : 2 * utCode t + 1 ≤ N := by
            rw [utListCode] at hts
            have := Nat.left_le_pair (utCode t) (utListCode ts); omega
          have h2 : 2 * utListCode ts ≤ N := by
            rw [utListCode] at hts
            have := Nat.right_le_pair (utCode t) (utListCode ts); omega
          rw [ih.1 t h1, ih.2 ts h2]
  exact ⟨fun t => (h (2 * utCode t + 1)).1 t le_rfl, fun ts => (h (2 * utListCode ts)).2 ts le_rfl⟩

theorem utCode_codeUT_pair :
    (∀ n : ℕ, utCode (codeUT n) = n) ∧
    (∀ m : ℕ, utListCode (codeUTList m) = m) := by
  have h : ∀ N : ℕ,
      (∀ n : ℕ, 2 * n + 1 ≤ N → utCode (codeUT n) = n) ∧
      (∀ m : ℕ, 2 * m ≤ N → utListCode (codeUTList m) = m) := by
    intro N
    induction N with
    | zero =>
      refine ⟨fun n hn => by omega, fun m hm => ?_⟩
      have : m = 0 := by omega
      subst this; simp [codeUTList, utListCode]
    | succ N ih =>
      refine ⟨fun n hn => ?_, fun m hm => ?_⟩
      · rw [codeUT]
        by_cases h0 : n % 2 = 0
        · simp only [h0, ↓reduceDIte, utCode]; omega
        · simp only [h0, ↓reduceDIte, utCode]
          have hle : 2 * (n / 2).unpair.2 ≤ N := by have := Nat.unpair_right_le (n / 2); omega
          rw [ih.2 _ hle, Nat.pair_unpair]; omega
      · cases m with
        | zero => simp [codeUTList, utListCode]
        | succ k =>
          rw [codeUTList, utListCode]
          have h1 : 2 * k.unpair.1 + 1 ≤ N := by have := Nat.unpair_left_le k; omega
          have h2 : 2 * k.unpair.2 ≤ N := by have := Nat.unpair_right_le k; omega
          rw [ih.1 _ h1, ih.2 _ h2, Nat.pair_unpair]
  exact ⟨fun n => (h (2 * n + 1)).1 n le_rfl, fun m => (h (2 * m)).2 m le_rfl⟩

def utEquiv : UTerm ≃ ℕ := ⟨utCode, codeUT, codeUT_utCode_pair.1, utCode_codeUT_pair.1⟩

instance : DecidableEq UTerm := fun a b =>
  decidable_of_iff (utCode a = utCode b) utEquiv.injective.eq_iff

instance : Primcodable UTerm := Primcodable.ofEquiv ℕ utEquiv

theorem primrec_utCode : Primrec utCode := Primrec.of_equiv (e := utEquiv)
theorem primrec_codeUT : Primrec codeUT := Primrec.of_equiv_symm (e := utEquiv)

theorem utListCode_eq_encode : ∀ ts : List UTerm, utListCode ts = Encodable.encode ts
  | [] => rfl
  | t :: ts => by
    show Nat.pair (utCode t) (utListCode ts) + 1 = Nat.pair (Encodable.encode t) (Encodable.encode ts) + 1
    rw [utListCode_eq_encode ts]; rfl

def ulitCode : ULit → ℕ
  | .eq false a b => 4 * Nat.pair (utCode a) (utCode b)
  | .eq true a b => 4 * Nat.pair (utCode a) (utCode b) + 1
  | .rel false r args => 4 * Nat.pair r (utListCode args) + 2
  | .rel true r args => 4 * Nat.pair r (utListCode args) + 3

def codeULit (n : ℕ) : ULit :=
  let q := (n / 4).unpair
  let pos : Bool := decide (n % 2 = 1)
  if (n / 2) % 2 = 0 then .eq pos (codeUT q.1) (codeUT q.2)
  else .rel pos q.1 (codeUTList q.2)

private theorem ulitCode_eq_parts (p : Bool) (a b : UTerm) :
    ulitCode (.eq p a b) / 4 = Nat.pair (utCode a) (utCode b) ∧
    ulitCode (.eq p a b) / 2 % 2 = 0 ∧
    decide (ulitCode (.eq p a b) % 2 = 1) = p := by
  cases p <;> simp only [ulitCode] <;>
    exact ⟨by omega, by omega, by simp [Nat.add_mod, Nat.mul_mod]⟩

private theorem ulitCode_rel_parts (p : Bool) (r : ℕ) (args : List UTerm) :
    ulitCode (.rel p r args) / 4 = Nat.pair r (utListCode args) ∧
    ulitCode (.rel p r args) / 2 % 2 = 1 ∧
    decide (ulitCode (.rel p r args) % 2 = 1) = p := by
  cases p <;> simp only [ulitCode] <;>
    exact ⟨by omega, by omega, by simp [Nat.add_mod, Nat.mul_mod]⟩

theorem codeULit_ulitCode (L : ULit) : codeULit (ulitCode L) = L := by
  cases L with
  | eq p a b =>
    have ⟨h1, h2, h3⟩ := ulitCode_eq_parts p a b
    unfold codeULit
    rw [h1, h2, h3]
    simp [codeUT_utCode_pair.1]
  | rel p r args =>
    have ⟨h1, h2, h3⟩ := ulitCode_rel_parts p r args
    unfold codeULit
    rw [h1, h2, h3]
    simp [codeUT_utCode_pair.2]

theorem ulitCode_codeULit (n : ℕ) : ulitCode (codeULit n) = n := by
  unfold codeULit
  by_cases hkind : (n / 2) % 2 = 0
  · by_cases hpos : n % 2 = 1
    · simp only [hkind, hpos, decide_true, ↓reduceIte, ulitCode, utCode_codeUT_pair.1, Nat.pair_unpair]
      omega
    · simp only [hkind, hpos, decide_false, ↓reduceIte, ulitCode, utCode_codeUT_pair.1, Nat.pair_unpair]
      omega
  · by_cases hpos : n % 2 = 1
    · simp only [hkind, hpos, decide_true, ↓reduceIte, ulitCode, utCode_codeUT_pair.2, Nat.pair_unpair]
      omega
    · simp only [hkind, hpos, decide_false, ↓reduceIte, ulitCode, utCode_codeUT_pair.2, Nat.pair_unpair]
      omega

def ulitEquiv : ULit ≃ ℕ := ⟨ulitCode, codeULit, codeULit_ulitCode, ulitCode_codeULit⟩

instance : DecidableEq ULit := fun a b =>
  decidable_of_iff (ulitCode a = ulitCode b) ulitEquiv.injective.eq_iff

instance : Primcodable ULit := Primcodable.ofEquiv ℕ ulitEquiv

theorem primrec_ulitCode : Primrec ulitCode := Primrec.of_equiv (e := ulitEquiv)

/-! ### Primitive-recursive uniform ground substitution and clause-satisfaction stage -/

/-- Query code for `(eqG, relG)` bundled into one total function `ℕ → ℕ`:
* `0, ⟨gtCode t, gtCode u⟩` → ground equality `eqG t u` (nonzero = `true`, `0` = `false`);
* `1, ⟨r, gtListCode args⟩` → ground relation `relG r args` (nonzero = `true`, `0` = `false`). -/
def qEq (t u : GTerm) : ℕ := Nat.pair 0 (Nat.pair (gtCode t) (gtCode u))
def qRel (r : ℕ) (args : List GTerm) : ℕ := Nat.pair 1 (Nat.pair r (Encodable.encode args))

theorem primrec_qEq : Primrec₂ qEq :=
  (Primrec₂.natPair.comp (Primrec.const 0)
    (Primrec₂.natPair.comp (primrec_gtCode.comp Primrec.fst) (primrec_gtCode.comp Primrec.snd))).to₂

theorem primrec_qRel : Primrec₂ qRel :=
  (Primrec₂.natPair.comp (Primrec.const 1)
    (Primrec₂.natPair.comp Primrec.fst (Primrec.encode.comp Primrec.snd))).to₂

/-- Ground substitution using a finite assignment list `env : List GTerm` (defaulting out-of-range
variables to `c0Term σ`), proved primitive recursive uniformly in `(env, t)`. -/
def substList (σ : UFSig) (env : List GTerm) (t : UTerm) : GTerm :=
  t.substG fun v => env.getD v (c0Term σ)

theorem primrec_substList (σ : UFSig) : Primrec₂ (substList σ) := by
  have hchild : ∀ (args : List UTerm) (u : UTerm), u ∈ args → utCode u < utListCode args := by
    intro args
    induction args with
    | nil => intro _ h; cases h
    | cons hd tl ih =>
      intro u hu
      simp only [utListCode]
      rcases List.mem_cons.mp hu with rfl | hmem
      · exact Nat.lt_succ_of_le (Nat.left_le_pair _ _)
      · exact lt_of_lt_of_le (ih u hmem) ((Nat.right_le_pair _ _).trans (Nat.le_succ _))
  let step : List GTerm → List GTerm → GTerm := fun env L =>
    let n := L.length
    if n % 2 = 0 then env.getD (n / 2) (c0Term σ)
    else
      let f := (n / 2).unpair.1
      let args := (Encodable.decode (α := List UTerm) (n / 2).unpair.2).getD []
      .app f (args.map fun u => L.getD (utCode u) (c0Term σ))
  have hstep : Primrec₂ step := by
    have hn : Primrec fun p : List GTerm × List GTerm => p.2.length := Primrec.list_length.comp Primrec.snd
    have hdiv : Primrec fun p : List GTerm × List GTerm => p.2.length / 2 :=
      Primrec.nat_div.comp hn (Primrec.const 2)
    have hf : Primrec fun p : List GTerm × List GTerm => (p.2.length / 2).unpair.1 :=
      Primrec.fst.comp (Primrec.unpair.comp hdiv)
    have hargs : Primrec fun p : List GTerm × List GTerm =>
        (Encodable.decode (α := List UTerm) (p.2.length / 2).unpair.2).getD [] :=
      Primrec.option_getD.comp
        ((Primrec.decode (α := List UTerm)).comp (Primrec.snd.comp (Primrec.unpair.comp hdiv)))
        (Primrec.const ([] : List UTerm))
    have hmap : Primrec fun p : List GTerm × List GTerm =>
        ((Encodable.decode (α := List UTerm) (p.2.length / 2).unpair.2).getD []).map
          fun u => p.2.getD (utCode u) (c0Term σ) := by
      have hfold : Primrec fun p : List GTerm × List GTerm =>
          ((Encodable.decode (α := List UTerm) (p.2.length / 2).unpair.2).getD []).reverse.foldl
            (fun acc u => p.2.getD (utCode u) (c0Term σ) :: acc) [] :=
        Primrec.list_foldl (Primrec.list_reverse.comp hargs) (Primrec.const ([] : List GTerm))
          (Primrec.list_cons.comp
            ((Primrec.list_getD (c0Term σ)).comp (Primrec.snd.comp Primrec.fst)
              (primrec_utCode.comp (Primrec.snd.comp Primrec.snd)))
            (Primrec.fst.comp Primrec.snd)).to₂
      refine hfold.of_eq fun p => ?_
      rw [List.foldl_reverse]
      generalize ((Encodable.decode (α := List UTerm) (p.2.length / 2).unpair.2).getD []) = xs
      induction xs with
      | nil => rfl
      | cons hd tl _ => simp
    exact (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp hn (Primrec.const 2)) (Primrec.const 0))
      ((Primrec.list_getD (c0Term σ)).comp Primrec.fst hdiv)
      (primrec_gtApp.comp hf hmap)).to₂
  have hF : Primrec₂ fun (env : List GTerm) (n : ℕ) => substList σ env (codeUT n) := by
    refine Primrec.nat_strong_rec (fun env n => substList σ env (codeUT n))
      (g := fun env L => some (step env L))
      (Primrec.option_some.comp (hstep.comp Primrec.fst Primrec.snd)).to₂ ?_
    intro env n
    congr 1
    show step env ((List.range n).map fun m => substList σ env (codeUT m)) = substList σ env (codeUT n)
    simp only [step, List.length_map, List.length_range]
    rw [codeUT]
    by_cases h0 : n % 2 = 0
    · simp [h0, substList, UTerm.substG]
    · simp only [h0, ↓reduceIte, ↓reduceDIte]
      have hdec : Encodable.decode (α := List UTerm) (n / 2).unpair.2 = some (codeUTList (n / 2).unpair.2) := by
        have h1 : Encodable.encode (codeUTList (n / 2).unpair.2) = (n / 2).unpair.2 :=
          (utListCode_eq_encode _).symm.trans (utCode_codeUT_pair.2 _)
        conv_lhs => rw [← h1]
        exact Encodable.encodek (codeUTList (n / 2).unpair.2)
      rw [hdec, Option.getD_some, substList, UTerm.substG_app]
      congr 1
      refine List.map_congr_left fun u hu => ?_
      have hlt : utCode u < n := by
        have h1 := hchild (codeUTList (n / 2).unpair.2) u hu
        rw [utCode_codeUT_pair.2] at h1
        have h2 := Nat.unpair_right_le (n / 2)
        omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt,
        Option.map_some, Option.getD_some, codeUT_utCode_pair.1, substList]
  exact (hF.comp Primrec.fst (primrec_utCode.comp Primrec.snd)).of_eq fun p => by
    show substList σ p.1 (codeUT (utCode p.2)) = substList σ p.1 p.2
    rw [codeUT_utCode_pair.1]

theorem primrec_utWf (σ : UFSig) : Primrec (UTerm.wf σ) := by
  have hchild : ∀ (args : List UTerm) (u : UTerm), u ∈ args → utCode u < utListCode args := by
    intro args
    induction args with
    | nil => intro _ h; cases h
    | cons hd tl ih =>
      intro u hu
      simp only [utListCode]
      rcases List.mem_cons.mp hu with rfl | hmem
      · exact Nat.lt_succ_of_le (Nat.left_le_pair _ _)
      · exact lt_of_lt_of_le (ih u hmem) ((Nat.right_le_pair _ _).trans (Nat.le_succ _))
  let step : List Bool → Bool := fun L =>
    let n := L.length
    if n % 2 = 0 then true
    else
      let f := (n / 2).unpair.1
      let args := (Encodable.decode (α := List UTerm) (n / 2).unpair.2).getD []
      decide (f < σ.funArities.length) &&
      decide (args.length = σ.funArities.getD f 0) &&
      args.all fun u => L.getD (utCode u) false
  have hstep : Primrec step := by
    have hn : Primrec fun L : List Bool => L.length := Primrec.list_length
    have hdiv : Primrec fun L : List Bool => L.length / 2 := Primrec.nat_div.comp hn (Primrec.const 2)
    have hf : Primrec fun L : List Bool => (L.length / 2).unpair.1 := Primrec.fst.comp (Primrec.unpair.comp hdiv)
    have hargs : Primrec fun L : List Bool =>
        (Encodable.decode (α := List UTerm) (L.length / 2).unpair.2).getD [] :=
      Primrec.option_getD.comp
        ((Primrec.decode (α := List UTerm)).comp (Primrec.snd.comp (Primrec.unpair.comp hdiv)))
        (Primrec.const ([] : List UTerm))
    have hall : Primrec fun L : List Bool =>
        ((Encodable.decode (α := List UTerm) (L.length / 2).unpair.2).getD []).all
          fun u => L.getD (utCode u) false := by
      have hbody : Primrec₂ fun (L : List Bool) (p : Bool × UTerm) => p.1 && L.getD (utCode p.2) false :=
        (Primrec.and.comp (Primrec.fst.comp Primrec.snd)
          ((Primrec.list_getD false).comp Primrec.fst (primrec_utCode.comp (Primrec.snd.comp Primrec.snd)))).to₂
      refine (Primrec.list_foldl hargs (Primrec.const true) hbody).of_eq fun L => ?_
      have hfold : ∀ (xs : List UTerm) (init : Bool),
          xs.foldl (fun acc u => acc && L.getD (utCode u) false) init =
            (init && xs.all fun u => L.getD (utCode u) false) := by
        intro xs; induction xs with
        | nil => intro init; simp
        | cons hd tl ih => intro init; simp only [List.foldl_cons, List.all_cons, ih, Bool.and_assoc]
      simpa using hfold _ true
    exact Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp hn (Primrec.const 2)) (Primrec.const 0))
      (Primrec.const true)
      (Primrec.and.comp
        (Primrec.and.comp
          (Primrec.nat_lt.comp hf (Primrec.const σ.funArities.length)).decide
          (Primrec.eq.comp (Primrec.list_length.comp hargs)
            ((Primrec.list_getD 0).comp (Primrec.const σ.funArities) hf)).decide)
        hall)
  have hF : Primrec₂ fun (_ : Unit) (n : ℕ) => (codeUT n).wf σ := by
    refine Primrec.nat_strong_rec (fun _ n => (codeUT n).wf σ)
      (g := fun _ L => some (step L))
      (Primrec.option_some.comp (hstep.comp Primrec.snd)).to₂ ?_
    intro _ n
    congr 1
    show step ((List.range n).map fun m => (codeUT m).wf σ) = (codeUT n).wf σ
    simp only [step, List.length_map, List.length_range]
    rw [codeUT]
    by_cases h0 : n % 2 = 0
    · simp [h0, UTerm.wf]
    · simp only [h0, ↓reduceIte, ↓reduceDIte, UTerm.wf_app]
      have hdec : Encodable.decode (α := List UTerm) (n / 2).unpair.2 = some (codeUTList (n / 2).unpair.2) := by
        have h1 : Encodable.encode (codeUTList (n / 2).unpair.2) = (n / 2).unpair.2 :=
          (utListCode_eq_encode _).symm.trans (utCode_codeUT_pair.2 _)
        conv_lhs => rw [← h1]
        exact Encodable.encodek (codeUTList (n / 2).unpair.2)
      rw [hdec, Option.getD_some]
      congr 1
      have hall_eq : ∀ (xs : List UTerm) (p q : UTerm → Bool), (∀ u ∈ xs, p u = q u) → xs.all p = xs.all q := by
        intro xs p q hpq; induction xs with
        | nil => rfl
        | cons hd tl iht =>
          simp only [List.all_cons, hpq hd List.mem_cons_self, iht (fun u hu => hpq u (List.mem_cons_of_mem _ hu))]
      refine hall_eq _ _ _ fun u hu => ?_
      have hlt : utCode u < n := by
        have h1 := hchild (codeUTList (n / 2).unpair.2) u hu
        rw [utCode_codeUT_pair.2] at h1
        have h2 := Nat.unpair_right_le (n / 2)
        omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt,
        Option.map_some, Option.getD_some, codeUT_utCode_pair.1]
  exact (hF.comp (Primrec.const ()) primrec_utCode).of_eq fun t => by
    show (codeUT (utCode t)).wf σ = t.wf σ
    rw [codeUT_utCode_pair.1]

/-- Bounded query evaluation of candidate code `a` at fuel `k`: returns `some true` iff `evaln k`
returned a nonzero value, `some false` iff `0`, `none` iff not yet halted. -/
def evalBit (k a q : ℕ) : Option Bool :=
  (Nat.Partrec.Code.evaln k (Denumerable.ofNat Nat.Partrec.Code a) q).map fun v => decide (v ≠ 0)

theorem primrec_evalBit : Primrec fun p : (ℕ × ℕ) × ℕ => evalBit p.1.1 p.1.2 p.2 :=
  (Primrec.option_map
    (Nat.Partrec.Code.primrec_evaln.comp
      (((Primrec.fst.comp Primrec.fst).pair
        ((Primrec.ofNat Nat.Partrec.Code).comp (Primrec.snd.comp Primrec.fst))).pair Primrec.snd))
    (Primrec.not.comp (Primrec.eq.comp Primrec.snd (Primrec.const 0)).decide).to₂).of_eq fun p => by
      unfold evalBit
      cases Nat.Partrec.Code.evaln p.1.1 (Denumerable.ofNat Nat.Partrec.Code p.1.2) p.2 <;> simp

/-- Check whether `L` holds under `evalBit k a` and assignment `env` (returns `none` if the
required query has not halted by fuel `k`, `some true/false` otherwise). -/
def checkLit (σ : UFSig) (k a : ℕ) (env : List GTerm) : ULit → Option Bool
  | .eq pos t u => (evalBit k a (qEq (substList σ env t) (substList σ env u))).map fun b => decide (b = pos)
  | .rel pos r args => (evalBit k a (qRel r (args.map (substList σ env)))).map fun b => decide (b = pos)

/-- Check whether all queries in clause `C` halt by fuel `k` and at least one literal holds. -/
def checkClause (σ : UFSig) (k a : ℕ) (env : List GTerm) (C : UClause) : Bool :=
  C.all (fun L => (checkLit σ k a env L).isSome) &&
  C.any (fun L => decide (checkLit σ k a env L = some true))

/-- **Uniform primitive-recursive stage predicate** for `ComputableGroundDiagram σ F`.
`b = Nat.pair tag payload` ranges over all local finite obligations:
* `tag = 0`: query totality `(evalBit c a payload).isSome`
* `tag = 1`: reflexivity `eqG t t = true` (for `wf t`)
* `tag = 2`: symmetry `eqG t u = true → eqG u t = true`
* `tag = 3`: transitivity `eqG t u = true ∧ eqG u v = true → eqG t v = true`
* `tag = 4`: function congruence `f, a, b`
* `tag = 5`: relation congruence `r, a, b`
* `tag ≥ 6`: clause satisfaction for clause `idx = payload.unpair.1 < F.length` and finite
  `wf σ.withConst`-assignment `env` decoded from `payload.unpair.2`. -/
def univModelStage (σ : UFSig) (F : List UClause) (a b c : ℕ) : Bool :=
  if !UClausesWf σ F then false
  else
    let tag := b.unpair.1
    let p := b.unpair.2
    if tag = 0 then
      (evalBit c a p).isSome
    else if tag = 1 then
      let t := codeGT p
      if !t.wf σ.withConst then true
      else decide (evalBit c a (qEq t t) = some true)
    else if tag = 2 then
      let t := codeGT p.unpair.1
      let u := codeGT p.unpair.2
      if !(t.wf σ.withConst && u.wf σ.withConst) then true
      else match evalBit c a (qEq t u), evalBit c a (qEq u t) with
        | some b1, some b2 => !b1 || b2
        | _, _ => false
    else if tag = 3 then
      let t := codeGT p.unpair.1
      let u := codeGT p.unpair.2.unpair.1
      let v := codeGT p.unpair.2.unpair.2
      if !(t.wf σ.withConst && u.wf σ.withConst && v.wf σ.withConst) then true
      else match evalBit c a (qEq t u), evalBit c a (qEq u v), evalBit c a (qEq t v) with
        | some b1, some b2, some b3 => !(b1 && b2) || b3
        | _, _, _ => false
    else if tag = 4 then
      let f := p.unpair.1
      let xs := (Encodable.decode (α := List GTerm) p.unpair.2.unpair.1).getD []
      let ys := (Encodable.decode (α := List GTerm) p.unpair.2.unpair.2).getD []
      if !(decide (f < σ.withConst.funArities.length) &&
           decide (xs.length = σ.withConst.funArities.getD f 0) &&
           decide (ys.length = xs.length) &&
           xs.all (GTerm.wf σ.withConst) && ys.all (GTerm.wf σ.withConst)) then true
      else
        let pairs := xs.zip ys
        pairs.all (fun xy => (evalBit c a (qEq xy.1 xy.2)).isSome) &&
        (evalBit c a (qEq (.app f xs) (.app f ys))).isSome &&
        (!(pairs.all fun xy => decide (evalBit c a (qEq xy.1 xy.2) = some true)) ||
          decide (evalBit c a (qEq (.app f xs) (.app f ys)) = some true))
    else if tag = 5 then
      let r := p.unpair.1
      let xs := (Encodable.decode (α := List GTerm) p.unpair.2.unpair.1).getD []
      let ys := (Encodable.decode (α := List GTerm) p.unpair.2.unpair.2).getD []
      if !(decide (r < σ.relArities.length) &&
           decide (xs.length = σ.relArities.getD r 0) &&
           decide (ys.length = xs.length) &&
           xs.all (GTerm.wf σ.withConst) && ys.all (GTerm.wf σ.withConst)) then true
      else
        let pairs := xs.zip ys
        pairs.all (fun xy => (evalBit c a (qEq xy.1 xy.2)).isSome) &&
        (evalBit c a (qRel r xs)).isSome && (evalBit c a (qRel r ys)).isSome &&
        (!(pairs.all fun xy => decide (evalBit c a (qEq xy.1 xy.2) = some true)) ||
          decide (evalBit c a (qRel r xs) = evalBit c a (qRel r ys)))
    else
      let idx := p.unpair.1
      let env := (Encodable.decode (α := List GTerm) p.unpair.2).getD []
      if !(decide (idx < F.length) && env.all (GTerm.wf σ.withConst)) then true
      else checkClause σ c a env (F.getD idx [])

/-- Primitive-recursive list `all` helper for arbitrary `Primcodable` element type. -/
private theorem primrec_all_gen {α β : Type} [Primcodable α] [Primcodable β]
    {l : α → List β} {p : α → β → Bool} (hl : Primrec l) (hp : Primrec₂ p) :
    Primrec fun a => (l a).all (p a) := by
  refine (Primrec.list_foldl hl (Primrec.const true)
    (Primrec.and.comp (Primrec.fst.comp Primrec.snd)
      (hp.comp Primrec.fst (Primrec.snd.comp Primrec.snd))).to₂).of_eq fun a => ?_
  have hfold : ∀ (xs : List β) (init : Bool),
      xs.foldl (fun acc x => acc && p a x) init = (init && xs.all (p a)) := by
    intro xs; induction xs with
    | nil => intro init; simp
    | cons hd tl ih => intro init; simp [ih, Bool.and_assoc]
  simpa using hfold (l a) true

private theorem primrec_any_gen {α β : Type} [Primcodable α] [Primcodable β]
    {l : α → List β} {p : α → β → Bool} (hl : Primrec l) (hp : Primrec₂ p) :
    Primrec fun a => (l a).any (p a) := by
  refine (Primrec.list_foldl hl (Primrec.const false)
    (Primrec.or.comp (Primrec.fst.comp Primrec.snd)
      (hp.comp Primrec.fst (Primrec.snd.comp Primrec.snd))).to₂).of_eq fun a => ?_
  have hfold : ∀ (xs : List β) (init : Bool),
      xs.foldl (fun acc x => acc || p a x) init = (init || xs.any (p a)) := by
    intro xs; induction xs with
    | nil => intro init; simp
    | cons hd tl ih => intro init; simp [ih, Bool.or_assoc]
  simpa using hfold (l a) false

private theorem primrec_map_gen {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    {l : α → List β} {f : α → β → γ} (hl : Primrec l) (hf : Primrec₂ f) :
    Primrec fun a => (l a).map (f a) := by
  refine (Primrec.list_foldl (Primrec.list_reverse.comp hl) (Primrec.const ([] : List γ))
    (Primrec.list_cons.comp (hf.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
      (Primrec.fst.comp Primrec.snd)).to₂).of_eq fun a => ?_
  rw [List.foldl_reverse]
  induction (l a) with
  | nil => rfl
  | cons hd tl ih => simp [ih]

private theorem primrec_list_zip {α β : Type} [Primcodable α] [Primcodable β] :
    Primrec₂ (List.zip : List α → List β → List (α × β)) := by
  have hbuild : Primrec fun p : List α × List β =>
      (List.range (min p.1.length p.2.length)).filterMap fun i =>
        match p.1[i]?, p.2[i]? with
        | some a, some b => some (a, b)
        | _, _ => none := by
    -- Simpler: use `Nat.rec` on `min len1 len2`.
    have hmin : Primrec fun p : List α × List β => min p.1.length p.2.length :=
      Primrec.ite (Primrec.nat_le.comp (Primrec.list_length.comp Primrec.fst)
        (Primrec.list_length.comp Primrec.snd))
        (Primrec.list_length.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd) |>.of_eq fun p => by
          by_cases h : p.1.length ≤ p.2.length <;> simp [min_def, h]
    have hstep : Primrec₂ fun (p : List α × List β) (acc_i : List (α × β) × ℕ) =>
        match p.1[acc_i.2]?, p.2[acc_i.2]? with
        | some a, some b => acc_i.1 ++ [(a, b)]
        | _, _ => acc_i.1 := by
      have hg1 : Primrec fun q : (List α × List β) × (List (α × β) × ℕ) => q.1.1[q.2.2]? :=
        Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)
      have hg2 : Primrec fun q : (List α × List β) × (List (α × β) × ℕ) => q.1.2[q.2.2]? :=
        Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)
      have hinner : Primrec₂ fun (q : (List α × List β) × (List (α × β) × ℕ)) (a : α) =>
          Option.casesOn (motive := fun _ => List (α × β)) q.1.2[q.2.2]? q.2.1
            (fun b => q.2.1 ++ [(a, b)]) :=
        (Primrec.option_casesOn (hg2.comp Primrec.fst)
          (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.list_append.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
            (Primrec.list_cons.comp ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)
              (Primrec.const ([] : List (α × β))))).to₂).to₂
      have hmain : Primrec fun q : (List α × List β) × (List (α × β) × ℕ) =>
          match q.1.1[q.2.2]?, q.1.2[q.2.2]? with
          | some a, some b => q.2.1 ++ [(a, b)]
          | _, _ => q.2.1 :=
        (Primrec.option_casesOn hg1 (Primrec.fst.comp Primrec.snd) hinner).of_eq fun q => by
          cases q.1.1[q.2.2]? with
          | none => rfl
          | some a => cases q.1.2[q.2.2]? <;> rfl
      exact hmain.to₂
    have hfold : Primrec fun p : List α × List β =>
        (List.range (min p.1.length p.2.length)).foldl
          (fun acc i => match p.1[i]?, p.2[i]? with | some a, some b => acc ++ [(a, b)] | _, _ => acc) [] :=
      Primrec.list_foldl (Primrec.list_range.comp hmin) (Primrec.const ([] : List (α × β))) hstep
    refine hfold.of_eq fun p => ?_
    have haux : ∀ (xs : List ℕ) (acc : List (α × β)),
        xs.foldl (fun acc i => match p.1[i]?, p.2[i]? with | some a, some b => acc ++ [(a, b)] | _, _ => acc) acc =
          acc ++ xs.filterMap fun i => match p.1[i]?, p.2[i]? with | some a, some b => some (a, b) | _, _ => none := by
      intro xs; induction xs with
      | nil => intro acc; simp
      | cons hd tl ih =>
        intro acc
        simp only [List.foldl_cons, List.filterMap_cons]
        cases p.1[hd]? with
        | none => exact ih acc
        | some a =>
          cases p.2[hd]? with
          | none => exact ih acc
          | some b => rw [ih, List.append_assoc]; rfl
    simpa using haux _ []
  have hres : Primrec fun p : List α × List β => p.1.zip p.2 := by
    refine hbuild.of_eq fun p => ?_
    have hzip : ∀ (l1 : List α) (l2 : List β),
        (List.range (min l1.length l2.length)).filterMap
          (fun i => match l1[i]?, l2[i]? with | some a, some b => some (a, b) | _, _ => none) =
        l1.zip l2 := by
      intro l1
      induction l1 with
      | nil => intro l2; simp
      | cons a l1 ih =>
        intro l2
        cases l2 with
        | nil => simp
        | cons b l2 =>
          have hm : min (a :: l1).length (b :: l2).length = min l1.length l2.length + 1 := by
            simp [Nat.succ_min_succ]
          rw [hm, List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
          simpa [Function.comp_def] using ih l2
    exact hzip p.1 p.2
  exact hres.to₂

theorem primrec_uClausesWf (σ : UFSig) : Primrec (UClausesWf σ) := by
  have hlit : Primrec (ULit.wf σ) := by
    have hq : Primrec fun L : ULit => (ulitCode L / 4).unpair :=
      Primrec.unpair.comp (Primrec.nat_div.comp primrec_ulitCode (Primrec.const 4))
    have hargs : Primrec fun L : ULit => (Encodable.decode (α := List UTerm) (ulitCode L / 4).unpair.2).getD [] :=
      Primrec.option_getD.comp ((Primrec.decode (α := List UTerm)).comp (Primrec.snd.comp hq))
        (Primrec.const ([] : List UTerm))
    have heq : Primrec fun L : ULit =>
        (codeUT (ulitCode L / 4).unpair.1).wf σ && (codeUT (ulitCode L / 4).unpair.2).wf σ :=
      Primrec.and.comp
        ((primrec_utWf σ).comp (primrec_codeUT.comp (Primrec.fst.comp hq)))
        ((primrec_utWf σ).comp (primrec_codeUT.comp (Primrec.snd.comp hq)))
    have hrel : Primrec fun L : ULit =>
        decide ((ulitCode L / 4).unpair.1 < σ.relArities.length) &&
        decide (((Encodable.decode (α := List UTerm) (ulitCode L / 4).unpair.2).getD []).length =
          σ.relArities.getD (ulitCode L / 4).unpair.1 0) &&
        ((Encodable.decode (α := List UTerm) (ulitCode L / 4).unpair.2).getD []).all (UTerm.wf σ) :=
      Primrec.and.comp
        (Primrec.and.comp
          (Primrec.nat_lt.comp (Primrec.fst.comp hq) (Primrec.const σ.relArities.length)).decide
          (Primrec.eq.comp (Primrec.list_length.comp hargs)
            ((Primrec.list_getD 0).comp (Primrec.const σ.relArities) (Primrec.fst.comp hq))).decide)
        (primrec_all_gen hargs ((primrec_utWf σ).comp Primrec.snd).to₂)
    have hisEq : PrimrecPred fun L : ULit => (ulitCode L / 2) % 2 = 0 :=
      Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.nat_div.comp primrec_ulitCode (Primrec.const 2)) (Primrec.const 2))
        (Primrec.const 0)
    refine (Primrec.ite hisEq heq hrel).of_eq fun L => ?_
    cases L with
    | eq p a b =>
      have ⟨h1, h2, _⟩ := ulitCode_eq_parts p a b
      simp only [h1, h2, ↓reduceIte, Nat.unpair_pair, ULit.wf, codeUT_utCode_pair.1]
    | rel p r args =>
      have ⟨h1, h2, _⟩ := ulitCode_rel_parts p r args
      simp only [h1, h2, one_ne_zero, ↓reduceIte, Nat.unpair_pair, ULit.wf, utListCode_eq_encode, Encodable.encodek,
        Option.getD_some]
  have hC : Primrec fun C : UClause => C.all (ULit.wf σ) :=
    primrec_all_gen Primrec.id (hlit.comp Primrec.snd).to₂
  exact primrec_all_gen Primrec.id (hC.comp Primrec.snd).to₂

theorem primrec_univModelStage (σ : UFSig) :
    Primrec fun q : (List UClause × ℕ) × (ℕ × ℕ) => univModelStage σ q.1.1 q.1.2 q.2.1 q.2.2 := by
  let Q := (List UClause × ℕ) × (ℕ × ℕ)
  have hF : Primrec fun q : Q => q.1.1 := Primrec.fst.comp Primrec.fst
  have ha : Primrec fun q : Q => q.1.2 := Primrec.snd.comp Primrec.fst
  have hb : Primrec fun q : Q => q.2.1 := Primrec.fst.comp Primrec.snd
  have hc : Primrec fun q : Q => q.2.2 := Primrec.snd.comp Primrec.snd
  have htag : Primrec fun q : Q => q.2.1.unpair.1 := Primrec.fst.comp (Primrec.unpair.comp hb)
  have hp : Primrec fun q : Q => q.2.1.unpair.2 := Primrec.snd.comp (Primrec.unpair.comp hb)
  have hev : ∀ {f : Q → ℕ}, Primrec f → Primrec fun q : Q => evalBit q.2.2 q.1.2 (f q) :=
    fun hf => primrec_evalBit.comp ((hc.pair ha).pair hf)
  have hwfG : Primrec (GTerm.wf σ.withConst) := primrec_gtWf σ.withConst
  -- Branch 0:
  have hb0 : Primrec fun q : Q => (evalBit q.2.2 q.1.2 q.2.1.unpair.2).isSome :=
    Primrec.option_isSome.comp (hev hp)
  -- Branch 1:
  have ht1 : Primrec fun q : Q => codeGT q.2.1.unpair.2 := primrec_codeGT.comp hp
  have hb1 : Primrec fun q : Q =>
      if !(codeGT q.2.1.unpair.2).wf σ.withConst then true
      else decide (evalBit q.2.2 q.1.2 (qEq (codeGT q.2.1.unpair.2) (codeGT q.2.1.unpair.2)) = some true) :=
    Primrec.ite (Primrec.eq.comp (Primrec.not.comp (hwfG.comp ht1)) (Primrec.const true))
      (Primrec.const true)
      (Primrec.eq.comp (hev (primrec_qEq.comp ht1 ht1)) (Primrec.const (some true))).decide
  -- Branch 2:
  have ht2 : Primrec fun q : Q => codeGT q.2.1.unpair.2.unpair.1 :=
    primrec_codeGT.comp (Primrec.fst.comp (Primrec.unpair.comp hp))
  have hu2 : Primrec fun q : Q => codeGT q.2.1.unpair.2.unpair.2 :=
    primrec_codeGT.comp (Primrec.snd.comp (Primrec.unpair.comp hp))
  have hb2_match : Primrec fun q : Q =>
      match evalBit q.2.2 q.1.2 (qEq (codeGT q.2.1.unpair.2.unpair.1) (codeGT q.2.1.unpair.2.unpair.2)),
            evalBit q.2.2 q.1.2 (qEq (codeGT q.2.1.unpair.2.unpair.2) (codeGT q.2.1.unpair.2.unpair.1)) with
      | some b1, some b2 => !b1 || b2
      | _, _ => false := by
    have hinner : Primrec₂ fun (q : Q) (b1 : Bool) =>
        Option.casesOn (motive := fun _ => Bool)
          (evalBit q.2.2 q.1.2 (qEq (codeGT q.2.1.unpair.2.unpair.2) (codeGT q.2.1.unpair.2.unpair.1)))
          false (fun b2 => !b1 || b2) :=
      (Primrec.option_casesOn ((hev (primrec_qEq.comp hu2 ht2)).comp Primrec.fst)
        (Primrec.const false)
        (Primrec.or.comp (Primrec.not.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd).to₂).to₂
    refine (Primrec.option_casesOn (hev (primrec_qEq.comp ht2 hu2)) (Primrec.const false) hinner).of_eq fun q => ?_
    cases evalBit q.2.2 q.1.2 (qEq (codeGT q.2.1.unpair.2.unpair.1) (codeGT q.2.1.unpair.2.unpair.2)) with
    | none => rfl
    | some b1 =>
      cases evalBit q.2.2 q.1.2 (qEq (codeGT q.2.1.unpair.2.unpair.2) (codeGT q.2.1.unpair.2.unpair.1)) <;> rfl
  have hb2 : Primrec fun q : Q =>
      if !((codeGT q.2.1.unpair.2.unpair.1).wf σ.withConst && (codeGT q.2.1.unpair.2.unpair.2).wf σ.withConst) then true
      else match evalBit q.2.2 q.1.2 (qEq (codeGT q.2.1.unpair.2.unpair.1) (codeGT q.2.1.unpair.2.unpair.2)),
                 evalBit q.2.2 q.1.2 (qEq (codeGT q.2.1.unpair.2.unpair.2) (codeGT q.2.1.unpair.2.unpair.1)) with
           | some b1, some b2 => !b1 || b2
           | _, _ => false :=
    Primrec.ite (Primrec.eq.comp (Primrec.not.comp (Primrec.and.comp (hwfG.comp ht2) (hwfG.comp hu2)))
      (Primrec.const true)) (Primrec.const true) hb2_match
  -- Branch 3:
  have hu3 : Primrec fun q : Q => codeGT q.2.1.unpair.2.unpair.2.unpair.1 :=
    primrec_codeGT.comp (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp hp))))
  have hv3 : Primrec fun q : Q => codeGT q.2.1.unpair.2.unpair.2.unpair.2 :=
    primrec_codeGT.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp hp))))
  have hb3_match : Primrec fun q : Q =>
      match evalBit q.2.2 q.1.2 (qEq (codeGT q.2.1.unpair.2.unpair.1) (codeGT q.2.1.unpair.2.unpair.2.unpair.1)),
            evalBit q.2.2 q.1.2 (qEq (codeGT q.2.1.unpair.2.unpair.2.unpair.1) (codeGT q.2.1.unpair.2.unpair.2.unpair.2)),
            evalBit q.2.2 q.1.2 (qEq (codeGT q.2.1.unpair.2.unpair.1) (codeGT q.2.1.unpair.2.unpair.2.unpair.2)) with
      | some b1, some b2, some b3 => !(b1 && b2) || b3
      | _, _, _ => false := by
    have h3 : Primrec₂ fun (qb : (Q × Bool) × Bool) (b3 : Bool) => !(qb.1.2 && qb.2) || b3 :=
      (Primrec.or.comp (Primrec.not.comp (Primrec.and.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp Primrec.fst))) Primrec.snd).to₂
    have h2 : Primrec₂ fun (qb1 : Q × Bool) (b2 : Bool) =>
        Option.casesOn (motive := fun _ => Bool)
          (evalBit qb1.1.2.2 qb1.1.1.2 (qEq (codeGT qb1.1.2.1.unpair.2.unpair.1) (codeGT qb1.1.2.1.unpair.2.unpair.2.unpair.2)))
          false (fun b3 => !(qb1.2 && b2) || b3) :=
      (Primrec.option_casesOn ((hev (primrec_qEq.comp ht2 hv3)).comp (Primrec.fst.comp Primrec.fst))
        (Primrec.const false) h3).to₂
    have h1 : Primrec₂ fun (q : Q) (b1 : Bool) =>
        Option.casesOn (motive := fun _ => Bool)
          (evalBit q.2.2 q.1.2 (qEq (codeGT q.2.1.unpair.2.unpair.2.unpair.1) (codeGT q.2.1.unpair.2.unpair.2.unpair.2)))
          false (fun b2 =>
            Option.casesOn (motive := fun _ => Bool)
              (evalBit q.2.2 q.1.2 (qEq (codeGT q.2.1.unpair.2.unpair.1) (codeGT q.2.1.unpair.2.unpair.2.unpair.2)))
              false (fun b3 => !(b1 && b2) || b3)) :=
      (Primrec.option_casesOn ((hev (primrec_qEq.comp hu3 hv3)).comp Primrec.fst)
        (Primrec.const false) h2).to₂
    refine (Primrec.option_casesOn (hev (primrec_qEq.comp ht2 hu3)) (Primrec.const false) h1).of_eq fun q => ?_
    cases evalBit q.2.2 q.1.2 (qEq (codeGT q.2.1.unpair.2.unpair.1) (codeGT q.2.1.unpair.2.unpair.2.unpair.1)) with
    | none => rfl
    | some b1 =>
      cases evalBit q.2.2 q.1.2 (qEq (codeGT q.2.1.unpair.2.unpair.2.unpair.1) (codeGT q.2.1.unpair.2.unpair.2.unpair.2)) with
      | none => rfl
      | some b2 =>
        cases evalBit q.2.2 q.1.2 (qEq (codeGT q.2.1.unpair.2.unpair.1) (codeGT q.2.1.unpair.2.unpair.2.unpair.2)) <;> rfl
  have hb3 : Primrec fun q : Q =>
      if !((codeGT q.2.1.unpair.2.unpair.1).wf σ.withConst &&
           (codeGT q.2.1.unpair.2.unpair.2.unpair.1).wf σ.withConst &&
           (codeGT q.2.1.unpair.2.unpair.2.unpair.2).wf σ.withConst) then true
      else match evalBit q.2.2 q.1.2 (qEq (codeGT q.2.1.unpair.2.unpair.1) (codeGT q.2.1.unpair.2.unpair.2.unpair.1)),
                 evalBit q.2.2 q.1.2 (qEq (codeGT q.2.1.unpair.2.unpair.2.unpair.1) (codeGT q.2.1.unpair.2.unpair.2.unpair.2)),
                 evalBit q.2.2 q.1.2 (qEq (codeGT q.2.1.unpair.2.unpair.1) (codeGT q.2.1.unpair.2.unpair.2.unpair.2)) with
           | some b1, some b2, some b3 => !(b1 && b2) || b3
           | _, _, _ => false :=
    Primrec.ite (Primrec.eq.comp (Primrec.not.comp
      (Primrec.and.comp (Primrec.and.comp (hwfG.comp ht2) (hwfG.comp hu3)) (hwfG.comp hv3))) (Primrec.const true))
      (Primrec.const true) hb3_match
  -- Shared helpers for Branches 4 & 5:
  have hsym : Primrec fun q : Q => q.2.1.unpair.2.unpair.1 := Primrec.fst.comp (Primrec.unpair.comp hp)
  have hxs : Primrec fun q : Q => (Encodable.decode (α := List GTerm) q.2.1.unpair.2.unpair.2.unpair.1).getD [] :=
    Primrec.option_getD.comp
      ((Primrec.decode (α := List GTerm)).comp (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp hp)))))
      (Primrec.const ([] : List GTerm))
  have hys : Primrec fun q : Q => (Encodable.decode (α := List GTerm) q.2.1.unpair.2.unpair.2.unpair.2).getD [] :=
    Primrec.option_getD.comp
      ((Primrec.decode (α := List GTerm)).comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp hp)))))
      (Primrec.const ([] : List GTerm))
  have hpairs : Primrec fun q : Q =>
      ((Encodable.decode (α := List GTerm) q.2.1.unpair.2.unpair.2.unpair.1).getD []).zip
        ((Encodable.decode (α := List GTerm) q.2.1.unpair.2.unpair.2.unpair.2).getD []) :=
    primrec_list_zip.comp hxs hys
  have hpairsSome : Primrec fun q : Q =>
      (((Encodable.decode (α := List GTerm) q.2.1.unpair.2.unpair.2.unpair.1).getD []).zip
        ((Encodable.decode (α := List GTerm) q.2.1.unpair.2.unpair.2.unpair.2).getD [])).all
          fun xy => (evalBit q.2.2 q.1.2 (qEq xy.1 xy.2)).isSome :=
    primrec_all_gen hpairs
      (Primrec.option_isSome.comp (primrec_evalBit.comp
        (((hc.comp Primrec.fst).pair (ha.comp Primrec.fst)).pair
          (primrec_qEq.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))))).to₂
  have hpairsTrue : Primrec fun q : Q =>
      (((Encodable.decode (α := List GTerm) q.2.1.unpair.2.unpair.2.unpair.1).getD []).zip
        ((Encodable.decode (α := List GTerm) q.2.1.unpair.2.unpair.2.unpair.2).getD [])).all
          fun xy => decide (evalBit q.2.2 q.1.2 (qEq xy.1 xy.2) = some true) :=
    primrec_all_gen hpairs
      ((Primrec.eq.comp (primrec_evalBit.comp
        (((hc.comp Primrec.fst).pair (ha.comp Primrec.fst)).pair
          (primrec_qEq.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))))
        (Primrec.const (some true))).decide).to₂
  -- Branch 4:
  have hb4 : Primrec fun q : Q =>
      let f := q.2.1.unpair.2.unpair.1
      let xs := (Encodable.decode (α := List GTerm) q.2.1.unpair.2.unpair.2.unpair.1).getD []
      let ys := (Encodable.decode (α := List GTerm) q.2.1.unpair.2.unpair.2.unpair.2).getD []
      if !(decide (f < σ.withConst.funArities.length) &&
           decide (xs.length = σ.withConst.funArities.getD f 0) &&
           decide (ys.length = xs.length) &&
           xs.all (GTerm.wf σ.withConst) && ys.all (GTerm.wf σ.withConst)) then true
      else
        let pairs := xs.zip ys
        pairs.all (fun xy => (evalBit q.2.2 q.1.2 (qEq xy.1 xy.2)).isSome) &&
        (evalBit q.2.2 q.1.2 (qEq (.app f xs) (.app f ys))).isSome &&
        (!(pairs.all fun xy => decide (evalBit q.2.2 q.1.2 (qEq xy.1 xy.2) = some true)) ||
          decide (evalBit q.2.2 q.1.2 (qEq (.app f xs) (.app f ys)) = some true)) := by
    have hcond : Primrec fun q : Q =>
        decide (q.2.1.unpair.2.unpair.1 < σ.withConst.funArities.length) &&
        decide (((Encodable.decode (α := List GTerm) q.2.1.unpair.2.unpair.2.unpair.1).getD []).length =
          σ.withConst.funArities.getD q.2.1.unpair.2.unpair.1 0) &&
        decide (((Encodable.decode (α := List GTerm) q.2.1.unpair.2.unpair.2.unpair.2).getD []).length =
          ((Encodable.decode (α := List GTerm) q.2.1.unpair.2.unpair.2.unpair.1).getD []).length) &&
        ((Encodable.decode (α := List GTerm) q.2.1.unpair.2.unpair.2.unpair.1).getD []).all (GTerm.wf σ.withConst) &&
        ((Encodable.decode (α := List GTerm) q.2.1.unpair.2.unpair.2.unpair.2).getD []).all (GTerm.wf σ.withConst) :=
      Primrec.and.comp
        (Primrec.and.comp
          (Primrec.and.comp
            (Primrec.and.comp
              (Primrec.nat_lt.comp hsym (Primrec.const σ.withConst.funArities.length)).decide
              (Primrec.eq.comp (Primrec.list_length.comp hxs)
                ((Primrec.list_getD 0).comp (Primrec.const σ.withConst.funArities) hsym)).decide)
            (Primrec.eq.comp (Primrec.list_length.comp hys) (Primrec.list_length.comp hxs)).decide)
          (primrec_all_gen hxs (hwfG.comp Primrec.snd).to₂))
        (primrec_all_gen hys (hwfG.comp Primrec.snd).to₂)
    have hqApp := hev (primrec_qEq.comp (primrec_gtApp.comp hsym hxs) (primrec_gtApp.comp hsym hys))
    exact Primrec.ite (Primrec.eq.comp (Primrec.not.comp hcond) (Primrec.const true))
      (Primrec.const true)
      (Primrec.and.comp
        (Primrec.and.comp hpairsSome (Primrec.option_isSome.comp hqApp))
        (Primrec.or.comp (Primrec.not.comp hpairsTrue)
          (Primrec.eq.comp hqApp (Primrec.const (some true))).decide))
  -- Branch 5:
  have hb5 : Primrec fun q : Q =>
      let r := q.2.1.unpair.2.unpair.1
      let xs := (Encodable.decode (α := List GTerm) q.2.1.unpair.2.unpair.2.unpair.1).getD []
      let ys := (Encodable.decode (α := List GTerm) q.2.1.unpair.2.unpair.2.unpair.2).getD []
      if !(decide (r < σ.relArities.length) &&
           decide (xs.length = σ.relArities.getD r 0) &&
           decide (ys.length = xs.length) &&
           xs.all (GTerm.wf σ.withConst) && ys.all (GTerm.wf σ.withConst)) then true
      else
        let pairs := xs.zip ys
        pairs.all (fun xy => (evalBit q.2.2 q.1.2 (qEq xy.1 xy.2)).isSome) &&
        (evalBit q.2.2 q.1.2 (qRel r xs)).isSome && (evalBit q.2.2 q.1.2 (qRel r ys)).isSome &&
        (!(pairs.all fun xy => decide (evalBit q.2.2 q.1.2 (qEq xy.1 xy.2) = some true)) ||
          decide (evalBit q.2.2 q.1.2 (qRel r xs) = evalBit q.2.2 q.1.2 (qRel r ys))) := by
    have hcond : Primrec fun q : Q =>
        decide (q.2.1.unpair.2.unpair.1 < σ.relArities.length) &&
        decide (((Encodable.decode (α := List GTerm) q.2.1.unpair.2.unpair.2.unpair.1).getD []).length =
          σ.relArities.getD q.2.1.unpair.2.unpair.1 0) &&
        decide (((Encodable.decode (α := List GTerm) q.2.1.unpair.2.unpair.2.unpair.2).getD []).length =
          ((Encodable.decode (α := List GTerm) q.2.1.unpair.2.unpair.2.unpair.1).getD []).length) &&
        ((Encodable.decode (α := List GTerm) q.2.1.unpair.2.unpair.2.unpair.1).getD []).all (GTerm.wf σ.withConst) &&
        ((Encodable.decode (α := List GTerm) q.2.1.unpair.2.unpair.2.unpair.2).getD []).all (GTerm.wf σ.withConst) :=
      Primrec.and.comp
        (Primrec.and.comp
          (Primrec.and.comp
            (Primrec.and.comp
              (Primrec.nat_lt.comp hsym (Primrec.const σ.relArities.length)).decide
              (Primrec.eq.comp (Primrec.list_length.comp hxs)
                ((Primrec.list_getD 0).comp (Primrec.const σ.relArities) hsym)).decide)
            (Primrec.eq.comp (Primrec.list_length.comp hys) (Primrec.list_length.comp hxs)).decide)
          (primrec_all_gen hxs (hwfG.comp Primrec.snd).to₂))
        (primrec_all_gen hys (hwfG.comp Primrec.snd).to₂)
    have hrx := hev (primrec_qRel.comp hsym hxs)
    have hry := hev (primrec_qRel.comp hsym hys)
    exact Primrec.ite (Primrec.eq.comp (Primrec.not.comp hcond) (Primrec.const true))
      (Primrec.const true)
      (Primrec.and.comp
        (Primrec.and.comp (Primrec.and.comp hpairsSome (Primrec.option_isSome.comp hrx))
          (Primrec.option_isSome.comp hry))
        (Primrec.or.comp (Primrec.not.comp hpairsTrue) (Primrec.eq.comp hrx hry).decide))
  -- Branch ≥ 6 (clause satisfaction):
  have henv : Primrec fun q : Q => (Encodable.decode (α := List GTerm) q.2.1.unpair.2.unpair.2).getD [] :=
    Primrec.option_getD.comp
      ((Primrec.decode (α := List GTerm)).comp (Primrec.snd.comp (Primrec.unpair.comp hp)))
      (Primrec.const ([] : List GTerm))
  have hcheckLit : Primrec₂ fun (q : Q) (L : ULit) =>
      checkLit σ q.2.2 q.1.2 ((Encodable.decode (α := List GTerm) q.2.1.unpair.2.unpair.2).getD []) L := by
    have hLcode : Primrec fun qp : Q × ULit => ulitCode qp.2 := primrec_ulitCode.comp Primrec.snd
    have hLq : Primrec fun qp : Q × ULit => (ulitCode qp.2 / 4).unpair :=
      Primrec.unpair.comp (Primrec.nat_div.comp hLcode (Primrec.const 4))
    have hLpos : Primrec fun qp : Q × ULit => decide (ulitCode qp.2 % 2 = 1) :=
      (Primrec.eq.comp (Primrec.nat_mod.comp hLcode (Primrec.const 2)) (Primrec.const 1)).decide
    have hLargs : Primrec fun qp : Q × ULit =>
        (Encodable.decode (α := List UTerm) (ulitCode qp.2 / 4).unpair.2).getD [] :=
      Primrec.option_getD.comp ((Primrec.decode (α := List UTerm)).comp (Primrec.snd.comp hLq))
        (Primrec.const ([] : List UTerm))
    have heqB : Primrec fun qp : Q × ULit =>
        (evalBit qp.1.2.2 qp.1.1.2
          (qEq (substList σ ((Encodable.decode (α := List GTerm) qp.1.2.1.unpair.2.unpair.2).getD []) (codeUT (ulitCode qp.2 / 4).unpair.1))
               (substList σ ((Encodable.decode (α := List GTerm) qp.1.2.1.unpair.2.unpair.2).getD []) (codeUT (ulitCode qp.2 / 4).unpair.2)))).map
            fun b => decide (b = decide (ulitCode qp.2 % 2 = 1)) :=
      Primrec.option_map
        (primrec_evalBit.comp
          (((hc.comp Primrec.fst).pair (ha.comp Primrec.fst)).pair
            (primrec_qEq.comp
              ((primrec_substList σ).comp (henv.comp Primrec.fst) (primrec_codeUT.comp (Primrec.fst.comp hLq)))
              ((primrec_substList σ).comp (henv.comp Primrec.fst) (primrec_codeUT.comp (Primrec.snd.comp hLq))))))
        (Primrec.eq.comp Primrec.snd (hLpos.comp Primrec.fst)).decide.to₂
    have hmapSub : Primrec fun qp : Q × ULit =>
        ((Encodable.decode (α := List UTerm) (ulitCode qp.2 / 4).unpair.2).getD []).map
          (substList σ ((Encodable.decode (α := List GTerm) qp.1.2.1.unpair.2.unpair.2).getD [])) :=
      primrec_map_gen hLargs ((primrec_substList σ).comp (henv.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd).to₂
    have hrelB : Primrec fun qp : Q × ULit =>
        (evalBit qp.1.2.2 qp.1.1.2 (qRel (ulitCode qp.2 / 4).unpair.1
          (((Encodable.decode (α := List UTerm) (ulitCode qp.2 / 4).unpair.2).getD []).map
            (substList σ ((Encodable.decode (α := List GTerm) qp.1.2.1.unpair.2.unpair.2).getD []))))).map
            fun b => decide (b = decide (ulitCode qp.2 % 2 = 1)) :=
      Primrec.option_map
        (primrec_evalBit.comp
          (((hc.comp Primrec.fst).pair (ha.comp Primrec.fst)).pair
            (primrec_qRel.comp (Primrec.fst.comp hLq) hmapSub)))
        (Primrec.eq.comp Primrec.snd (hLpos.comp Primrec.fst)).decide.to₂
    have hisEq : PrimrecPred fun qp : Q × ULit => (ulitCode qp.2 / 2) % 2 = 0 :=
      Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.nat_div.comp hLcode (Primrec.const 2)) (Primrec.const 2))
        (Primrec.const 0)
    have hres : Primrec fun qp : Q × ULit =>
        checkLit σ qp.1.2.2 qp.1.1.2 ((Encodable.decode (α := List GTerm) qp.1.2.1.unpair.2.unpair.2).getD []) qp.2 := by
      refine (Primrec.ite hisEq heqB hrelB).of_eq fun qp => ?_
      rcases qp with ⟨q, L⟩
      cases L with
      | eq p a b =>
        have ⟨h1, h2, h3⟩ := ulitCode_eq_parts p a b
        dsimp only
        rw [h1, h2, h3]
        simp [checkLit, codeUT_utCode_pair.1]
      | rel p r args =>
        have ⟨h1, h2, h3⟩ := ulitCode_rel_parts p r args
        dsimp only
        rw [h1, h2, h3]
        simp [checkLit, utListCode_eq_encode, Encodable.encodek]
    exact hres.to₂
  have hcl : Primrec fun q : Q => q.1.1.getD q.2.1.unpair.2.unpair.1 [] :=
    (Primrec.list_getD ([] : UClause)).comp hF hsym
  have hb6 : Primrec fun q : Q =>
      let idx := q.2.1.unpair.2.unpair.1
      let env := (Encodable.decode (α := List GTerm) q.2.1.unpair.2.unpair.2).getD []
      if !(decide (idx < q.1.1.length) && env.all (GTerm.wf σ.withConst)) then true
      else checkClause σ q.2.2 q.1.2 env (q.1.1.getD idx []) :=
    Primrec.ite (Primrec.eq.comp (Primrec.not.comp
      (Primrec.and.comp (Primrec.nat_lt.comp hsym (Primrec.list_length.comp hF)).decide
        (primrec_all_gen henv (hwfG.comp Primrec.snd).to₂))) (Primrec.const true))
      (Primrec.const true)
      (Primrec.and.comp
        (primrec_all_gen hcl (Primrec.option_isSome.comp (hcheckLit.comp Primrec.fst Primrec.snd)).to₂)
        (primrec_any_gen hcl
          ((Primrec.eq.comp (hcheckLit.comp Primrec.fst Primrec.snd) (Primrec.const (some true))).decide).to₂))
  -- Combine all branches cleanly.
  exact Primrec.ite (Primrec.eq.comp (Primrec.not.comp ((primrec_uClausesWf σ).comp hF)) (Primrec.const true))
    (Primrec.const false)
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) hb0
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) hb1
        (Primrec.ite (Primrec.eq.comp htag (Primrec.const 2)) hb2
          (Primrec.ite (Primrec.eq.comp htag (Primrec.const 3)) hb3
            (Primrec.ite (Primrec.eq.comp htag (Primrec.const 4)) hb4
              (Primrec.ite (Primrec.eq.comp htag (Primrec.const 5)) hb5 hb6))))))

mutual
/-- Maximum variable index in an open term (plus one). -/
def UTerm.maxVar : UTerm → ℕ
  | .var v => v + 1
  | .app _ args => UTerm.maxVarList args
def UTerm.maxVarList : List UTerm → ℕ
  | [] => 0
  | t :: ts => max t.maxVar (UTerm.maxVarList ts)
end

private theorem UTerm.maxVar_le_list : ∀ {ts : List UTerm} {u : UTerm}, u ∈ ts → u.maxVar ≤ UTerm.maxVarList ts
  | [], _, h => by cases h
  | t :: ts, u, h => by
    simp only [UTerm.maxVarList]
    rcases List.mem_cons.mp h with rfl | hu
    · exact le_max_left _ _
    · exact le_trans (UTerm.maxVar_le_list hu) (le_max_right _ _)

theorem UTerm.substG_congr {θ₁ θ₂ : ℕ → GTerm} :
    ∀ (t : UTerm), (∀ v < t.maxVar, θ₁ v = θ₂ v) → t.substG θ₁ = t.substG θ₂
  | .var v, h => by simpa [UTerm.substG] using h v (by rw [UTerm.maxVar]; exact Nat.lt_succ_self v)
  | .app f args, h => by
    rw [UTerm.substG_app, UTerm.substG_app]
    congr 1
    refine List.map_congr_left fun u hu => UTerm.substG_congr u fun v hv => h v ?_
    have hle : u.maxVar ≤ (UTerm.app f args).maxVar := by
      rw [UTerm.maxVar]; exact UTerm.maxVar_le_list hu
    omega

/-- Maximum variable index in a clause. -/
def UClause.maxVar (C : UClause) : ℕ :=
  C.foldl (fun m L => match L with
    | .eq _ a b => max m (max a.maxVar b.maxVar)
    | .rel _ _ args => args.foldl (fun m' t => max m' t.maxVar) m) 0

private theorem evalBit_mono {k k' a q : ℕ} {b : Bool} (hle : k ≤ k')
    (h : evalBit k a q = some b) : evalBit k' a q = some b := by
  unfold evalBit at h ⊢
  cases he : Nat.Partrec.Code.evaln k (Denumerable.ofNat Nat.Partrec.Code a) q with
  | none => simp [he] at h
  | some v =>
    rw [he, Option.map_some, Option.some.injEq] at h
    have hm : Nat.Partrec.Code.evaln k' (Denumerable.ofNat Nat.Partrec.Code a) q = some v :=
      Option.mem_def.mp (Nat.Partrec.Code.evaln_mono hle (Option.mem_def.mpr he))
    rw [hm, Option.map_some, h]

private theorem evalBit_of_total {code : Nat.Partrec.Code} {g : ℕ → ℕ} (hcode : code.eval = fun q => Part.some (g q)) :
    ∀ qs : List ℕ, ∃ k : ℕ, ∀ q ∈ qs, evalBit k (Encodable.encode code) q = some (decide (g q ≠ 0)) := by
  intro qs
  induction qs with
  | nil => exact ⟨0, fun _ h => by cases h⟩
  | cons q qs ih =>
    obtain ⟨k1, hk1⟩ := ih
    have hmem : g q ∈ Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code (Encodable.encode code)) q := by
      rw [Denumerable.ofNat_encode, hcode]; exact Part.mem_some _
    obtain ⟨k2, hk2⟩ := Nat.Partrec.Code.evaln_complete.mp hmem
    rw [Option.mem_def] at hk2
    refine ⟨max k1 k2, fun q' hq' => ?_⟩
    rcases List.mem_cons.mp hq' with rfl | hmem'
    · exact evalBit_mono (le_max_right k1 k2) (by unfold evalBit; rw [hk2]; rfl)
    · exact evalBit_mono (le_max_left k1 k2) (hk1 q' hmem')

/-- **Main General Upper Bound**: For every fixed finite signature `σ : UFSig`, recognizing
whether a coded finite universal clause theory `F : List UClause` admits a `Primcodable`
computable model (equivalently a classical decidable-domain computable structure, or a computable
ground atomic diagram over `σ.withConst`) is **`Σ⁰₃`** (`Sigma3Pred`). -/
theorem universal_computable_model_is_sigma3 (σ : UFSig) :
    Sigma3Pred (PrimcodableModel σ) := by
  refine ⟨univModelStage σ, primrec_univModelStage σ, fun F => ?_⟩
  rw [primcodableModel_iff_decidableDomainModel, decidableDomainModel_iff_groundDiagram]
  constructor
  · -- Forward: pack computable `(eqG, relG)` into one total `Nat.Partrec.Code`.
    rintro ⟨hwf, eqG, relG, heqG, hrelG, hrefl, hsymm, htrans, hfcong, hrcong, hsatG⟩
    let g : ℕ → ℕ := fun q =>
      if q.unpair.1 = 0 then
        if eqG (codeGT q.unpair.2.unpair.1) (codeGT q.unpair.2.unpair.2) then 1 else 0
      else
        if relG q.unpair.2.unpair.1 ((Encodable.decode (α := List GTerm) q.unpair.2.unpair.2).getD []) then 1 else 0
    have hg : Computable g := by
      have hb0 : Computable fun q : ℕ =>
          if eqG (codeGT q.unpair.2.unpair.1) (codeGT q.unpair.2.unpair.2) then 1 else 0 :=
        (Computable.cond
          (heqG.comp (primrec_codeGT.to_comp.comp (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))).to_comp)
            (primrec_codeGT.to_comp.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))).to_comp))
          (Computable.const 1) (Computable.const 0)).of_eq fun q => by
            cases eqG (codeGT q.unpair.2.unpair.1) (codeGT q.unpair.2.unpair.2) <;> rfl
      have hb1 : Computable fun q : ℕ =>
          if relG q.unpair.2.unpair.1 ((Encodable.decode (α := List GTerm) q.unpair.2.unpair.2).getD []) then 1 else 0 :=
        (Computable.cond
          (hrelG.comp (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))).to_comp
            (Primrec.option_getD.comp
              ((Primrec.decode (α := List GTerm)).comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))))
              (Primrec.const ([] : List GTerm))).to_comp)
          (Computable.const 1) (Computable.const 0)).of_eq fun q => by
            cases relG q.unpair.2.unpair.1 ((Encodable.decode (α := List GTerm) q.unpair.2.unpair.2).getD []) <;> rfl
      exact (Computable.cond
        (Primrec.eq.decide.to_comp.comp (Primrec.fst.comp Primrec.unpair).to_comp (Computable.const 0))
        hb0 hb1).of_eq fun q => by by_cases h : q.unpair.1 = 0 <;> simp [g, h]
    obtain ⟨code, hcode⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hg.partrec)
    have hcode' : code.eval = fun q => Part.some (g q) := hcode
    have hg_eq : ∀ t u, decide (g (qEq t u) ≠ 0) = eqG t u := fun t u => by
      simp only [g, qEq, Nat.unpair_pair, ↓reduceIte, codeGT_gtCode_pair.1]
      cases eqG t u <;> rfl
    have hg_rel : ∀ r args, decide (g (qRel r args) ≠ 0) = relG r args := fun r args => by
      simp only [g, qRel, Nat.unpair_pair, one_ne_zero, ↓reduceIte, Encodable.encodek, Option.getD_some]
      cases relG r args <;> rfl
    refine ⟨Encodable.encode code, fun b => ?_⟩
    let tag := b.unpair.1
    let p := b.unpair.2
    by_cases ht0 : tag = 0
    · obtain ⟨c, hc⟩ := evalBit_of_total hcode' [p]
      refine ⟨c, ?_⟩
      simp only [univModelStage, hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      dsimp only [tag, p] at ht0 ⊢
      simp only [ht0, ↓reduceIte]
      have h1 := hc p List.mem_cons_self
      simp [p, h1]
    · by_cases ht1 : tag = 1
      · let t := codeGT p
        obtain ⟨c, hc⟩ := evalBit_of_total hcode' [qEq t t]
        refine ⟨c, ?_⟩
        simp only [univModelStage, hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        dsimp only [tag, p] at ht1 ⊢
        simp only [ht1, one_ne_zero, ↓reduceIte]
        by_cases htwf : t.wf σ.withConst = true
        · simp [t, p, htwf, hc _ List.mem_cons_self, hg_eq, hrefl t htwf]
        · have htf : t.wf σ.withConst = false := Bool.eq_false_iff.mpr htwf
          simp [t, p, htf]
      · by_cases ht2 : tag = 2
        · let t := codeGT p.unpair.1
          let u := codeGT p.unpair.2
          obtain ⟨c, hc⟩ := evalBit_of_total hcode' [qEq t u, qEq u t]
          refine ⟨c, ?_⟩
          have h20 : (2 : ℕ) ≠ 0 := by decide
          have h21 : (2 : ℕ) ≠ 1 := by decide
          simp only [univModelStage, hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          dsimp only [tag, p] at ht2 ⊢
          simp only [ht2, h20, h21, ↓reduceIte]
          by_cases htwf : (t.wf σ.withConst && u.wf σ.withConst) = true
          · simp only [t, u, p] at htwf
            simp only [htwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have h1 := hc (qEq t u) List.mem_cons_self
            have h2 := hc (qEq u t) (List.mem_cons_of_mem _ List.mem_cons_self)
            rw [hg_eq] at h1 h2
            change (match evalBit c (Encodable.encode code) (qEq t u),
                          evalBit c (Encodable.encode code) (qEq u t) with
                    | some b1, some b2 => !b1 || b2 | _, _ => false) = true
            rw [h1, h2]
            simp only [Bool.and_eq_true] at htwf
            cases heq : eqG t u with
            | false => rfl
            | true => simp [hsymm t u htwf.1 htwf.2 heq]
          · have htf : (t.wf σ.withConst && u.wf σ.withConst) = false := Bool.eq_false_iff.mpr htwf
            simp only [t, u, p] at htf
            simp only [htf, Bool.not_false, ↓reduceIte]
        · by_cases ht3 : tag = 3
          · let t := codeGT p.unpair.1
            let u := codeGT p.unpair.2.unpair.1
            let v := codeGT p.unpair.2.unpair.2
            obtain ⟨c, hc⟩ := evalBit_of_total hcode' [qEq t u, qEq u v, qEq t v]
            refine ⟨c, ?_⟩
            have h30 : (3 : ℕ) ≠ 0 := by decide
            have h31 : (3 : ℕ) ≠ 1 := by decide
            have h32 : (3 : ℕ) ≠ 2 := by decide
            simp only [univModelStage, hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            dsimp only [tag, p] at ht3 ⊢
            simp only [ht3, h30, h31, h32, ↓reduceIte]
            by_cases htwf : (t.wf σ.withConst && u.wf σ.withConst && v.wf σ.withConst) = true
            · simp only [t, u, v, p] at htwf
              simp only [htwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have h1 := hc (qEq t u) List.mem_cons_self
              have h2 := hc (qEq u v) (List.mem_cons_of_mem _ List.mem_cons_self)
              have h3 := hc (qEq t v) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
              rw [hg_eq] at h1 h2 h3
              change (match evalBit c (Encodable.encode code) (qEq t u),
                            evalBit c (Encodable.encode code) (qEq u v),
                            evalBit c (Encodable.encode code) (qEq t v) with
                      | some b1, some b2, some b3 => !(b1 && b2) || b3 | _, _, _ => false) = true
              rw [h1, h2, h3]
              simp only [Bool.and_eq_true] at htwf
              cases h1v : eqG t u with
              | false => rfl
              | true =>
                cases h2v : eqG u v with
                | false => rfl
                | true => simp [htrans t u v htwf.1.1 htwf.1.2 htwf.2 h1v h2v]
            · have htf : (t.wf σ.withConst && u.wf σ.withConst && v.wf σ.withConst) = false :=
                Bool.eq_false_iff.mpr htwf
              simp only [t, u, v, p] at htf
              simp only [htf, Bool.not_false, ↓reduceIte]
          · by_cases ht4 : tag = 4
            · let f := p.unpair.1
              let xs := (Encodable.decode (α := List GTerm) p.unpair.2.unpair.1).getD []
              let ys := (Encodable.decode (α := List GTerm) p.unpair.2.unpair.2).getD []
              let qs := qEq (.app f xs) (.app f ys) :: (xs.zip ys).map fun xy => qEq xy.1 xy.2
              obtain ⟨c, hc⟩ := evalBit_of_total hcode' qs
              refine ⟨c, ?_⟩
              have h40 : (4 : ℕ) ≠ 0 := by decide
              have h41 : (4 : ℕ) ≠ 1 := by decide
              have h42 : (4 : ℕ) ≠ 2 := by decide
              have h43 : (4 : ℕ) ≠ 3 := by decide
              simp only [univModelStage, hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              dsimp only [tag, p] at ht4 ⊢
              simp only [ht4, h40, h41, h42, h43, ↓reduceIte]
              by_cases hcond : (decide (f < σ.withConst.funArities.length) &&
                  decide (xs.length = σ.withConst.funArities.getD f 0) &&
                  decide (ys.length = xs.length) &&
                  xs.all (GTerm.wf σ.withConst) && ys.all (GTerm.wf σ.withConst)) = true
              · have hcond' := hcond
                simp only [f, xs, ys, p] at hcond'
                simp only [hcond', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                change ((xs.zip ys).all (fun xy => (evalBit c (Encodable.encode code) (qEq xy.1 xy.2)).isSome) &&
                  (evalBit c (Encodable.encode code) (qEq (.app f xs) (.app f ys))).isSome &&
                  (!((xs.zip ys).all fun xy => decide (evalBit c (Encodable.encode code) (qEq xy.1 xy.2) = some true)) ||
                    decide (evalBit c (Encodable.encode code) (qEq (.app f xs) (.app f ys)) = some true))) = true
                simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true]
                have hmain := hc (qEq (.app f xs) (.app f ys)) List.mem_cons_self
                rw [hg_eq] at hmain
                have hpairs : ∀ xy ∈ xs.zip ys, evalBit c (Encodable.encode code) (qEq xy.1 xy.2) = some (eqG xy.1 xy.2) :=
                  fun xy hxy => by
                    have := hc (qEq xy.1 xy.2) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨xy, hxy, rfl⟩))
                    rwa [hg_eq] at this
                refine ⟨⟨fun xy hxy => by simp [hpairs xy hxy], by simp [hmain]⟩, ?_⟩
                by_cases hall : (xs.zip ys).all (fun xy => decide (evalBit c (Encodable.encode code) (qEq xy.1 xy.2) = some true)) = true
                · right
                  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcond hall
                  have hcong := hfcong f xs ys hcond.1.1.1.1 hcond.1.1.1.2 hcond.1.1.2
                    hcond.1.2 hcond.2 fun i hi => by
                      have hmem : (xs[i], ys[i]'(by omega)) ∈ xs.zip ys := by
                        rw [List.mem_iff_getElem]
                        exact ⟨i, by simp [hcond.1.1.2, hi], by simp⟩
                      have hsat := hall _ hmem
                      rw [hpairs _ hmem] at hsat
                      simpa using hsat
                  simp [hmain, hcong]
                · left; exact Bool.eq_false_iff.mpr hall |> fun h => by simp [h]
              · have hcf : (decide (f < σ.withConst.funArities.length) &&
                    decide (xs.length = σ.withConst.funArities.getD f 0) &&
                    decide (ys.length = xs.length) &&
                    xs.all (GTerm.wf σ.withConst) && ys.all (GTerm.wf σ.withConst)) = false :=
                  Bool.eq_false_iff.mpr hcond
                simp only [f, xs, ys, p] at hcf
                simp only [hcf, Bool.not_false, ↓reduceIte]
            · by_cases ht5 : tag = 5
              · let r := p.unpair.1
                let xs := (Encodable.decode (α := List GTerm) p.unpair.2.unpair.1).getD []
                let ys := (Encodable.decode (α := List GTerm) p.unpair.2.unpair.2).getD []
                let qs := qRel r xs :: qRel r ys :: (xs.zip ys).map fun xy => qEq xy.1 xy.2
                obtain ⟨c, hc⟩ := evalBit_of_total hcode' qs
                refine ⟨c, ?_⟩
                have h50 : (5 : ℕ) ≠ 0 := by decide
                have h51 : (5 : ℕ) ≠ 1 := by decide
                have h52 : (5 : ℕ) ≠ 2 := by decide
                have h53 : (5 : ℕ) ≠ 3 := by decide
                have h54 : (5 : ℕ) ≠ 4 := by decide
                simp only [univModelStage, hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                dsimp only [tag, p] at ht5 ⊢
                simp only [ht5, h50, h51, h52, h53, h54, ↓reduceIte]
                by_cases hcond : (decide (r < σ.relArities.length) &&
                    decide (xs.length = σ.relArities.getD r 0) &&
                    decide (ys.length = xs.length) &&
                    xs.all (GTerm.wf σ.withConst) && ys.all (GTerm.wf σ.withConst)) = true
                · have hcond' := hcond
                  simp only [r, xs, ys, p] at hcond'
                  simp only [hcond', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  change ((xs.zip ys).all (fun xy => (evalBit c (Encodable.encode code) (qEq xy.1 xy.2)).isSome) &&
                    (evalBit c (Encodable.encode code) (qRel r xs)).isSome &&
                    (evalBit c (Encodable.encode code) (qRel r ys)).isSome &&
                    (!((xs.zip ys).all fun xy => decide (evalBit c (Encodable.encode code) (qEq xy.1 xy.2) = some true)) ||
                      decide (evalBit c (Encodable.encode code) (qRel r xs) = evalBit c (Encodable.encode code) (qRel r ys)))) = true
                  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true]
                  have hrx := hc (qRel r xs) List.mem_cons_self
                  have hry := hc (qRel r ys) (List.mem_cons_of_mem _ List.mem_cons_self)
                  rw [hg_rel] at hrx hry
                  have hpairs : ∀ xy ∈ xs.zip ys, evalBit c (Encodable.encode code) (qEq xy.1 xy.2) = some (eqG xy.1 xy.2) :=
                    fun xy hxy => by
                      have := hc (qEq xy.1 xy.2) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨xy, hxy, rfl⟩)))
                      rwa [hg_eq] at this
                  refine ⟨⟨⟨fun xy hxy => by simp [hpairs xy hxy], by simp [hrx]⟩, by simp [hry]⟩, ?_⟩
                  by_cases hall : (xs.zip ys).all (fun xy => decide (evalBit c (Encodable.encode code) (qEq xy.1 xy.2) = some true)) = true
                  · right
                    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcond hall
                    have hcong := hrcong r xs ys hcond.1.1.1.1 hcond.1.1.1.2 hcond.1.1.2
                      hcond.1.2 hcond.2 fun i hi => by
                        have hmem : (xs[i], ys[i]'(by omega)) ∈ xs.zip ys := by
                          rw [List.mem_iff_getElem]
                          exact ⟨i, by simp [hcond.1.1.2, hi], by simp⟩
                        have hsat := hall _ hmem
                        rw [hpairs _ hmem] at hsat
                        simpa using hsat
                    simp [hrx, hry, hcong]
                  · left; exact Bool.eq_false_iff.mpr hall |> fun h => by simp [h]
                · have hcf : (decide (r < σ.relArities.length) &&
                      decide (xs.length = σ.relArities.getD r 0) &&
                      decide (ys.length = xs.length) &&
                      xs.all (GTerm.wf σ.withConst) && ys.all (GTerm.wf σ.withConst)) = false :=
                    Bool.eq_false_iff.mpr hcond
                  simp only [r, xs, ys, p] at hcf
                  simp only [hcf, Bool.not_false, ↓reduceIte]
              · -- `tag ≥ 6`: clause satisfaction.
                let idx := p.unpair.1
                let env := (Encodable.decode (α := List GTerm) p.unpair.2).getD []
                let C := F.getD idx []
                let litQ : ULit → ℕ := fun L => match L with
                  | .eq _ t u => qEq (substList σ env t) (substList σ env u)
                  | .rel _ r args => qRel r (args.map (substList σ env))
                obtain ⟨c, hc⟩ := evalBit_of_total hcode' (C.map litQ)
                refine ⟨c, ?_⟩
                simp only [univModelStage, hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                dsimp only [tag, p] at ht0 ht1 ht2 ht3 ht4 ht5 ⊢
                simp only [ht0, ht1, ht2, ht3, ht4, ht5, ↓reduceIte]
                by_cases hcond : (decide (idx < F.length) && env.all (GTerm.wf σ.withConst)) = true
                · have hcond' := hcond
                  simp only [idx, env, p] at hcond'
                  simp only [hcond', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  change checkClause σ c (Encodable.encode code) env C = true
                  simp only [checkClause, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
                  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcond
                  have hCmem : C ∈ F := by
                    have hCeq : C = F[idx]'(hcond.1) := by
                      simp [C, List.getD_eq_getElem?_getD, hcond.1]
                    rw [hCeq]
                    exact List.getElem_mem hcond.1
                  have hθwf : ∀ v, (env.getD v (c0Term σ)).wf σ.withConst = true := fun v => by
                    by_cases hv : v < env.length
                    · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv, Option.getD_some]
                      exact hcond.2 _ (List.getElem_mem hv)
                    · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hv),
                        Option.getD_none, c0Term_wf]
                  have hchk : ∀ L ∈ C, checkLit σ c (Encodable.encode code) env L = some (match L with
                      | .eq pos t u => decide (eqG (substList σ env t) (substList σ env u) = pos)
                      | .rel pos r args => decide (relG r (args.map (substList σ env)) = pos)) := fun L hL => by
                    have hq := hc (litQ L) (List.mem_map.mpr ⟨L, hL, rfl⟩)
                    cases L with
                    | eq pos t u =>
                      simp only [litQ, hg_eq] at hq
                      simp only [checkLit, hq]; rfl
                    | rel pos r args =>
                      simp only [litQ, hg_rel] at hq
                      simp only [checkLit, hq]; rfl
                  refine ⟨fun L hL => by simp [hchk L hL], ?_⟩
                  obtain ⟨L, hLC, hL⟩ := hsatG C hCmem (fun v => env.getD v (c0Term σ)) hθwf
                  refine ⟨L, hLC, ?_⟩
                  rw [hchk L hLC]
                  cases L with
                  | eq pos t u =>
                    cases pos with
                    | false => simp only at hL; simp only [Option.some.injEq, decide_eq_true_eq]; exact hL
                    | true => simp only at hL; simp only [Option.some.injEq, decide_eq_true_eq]; exact hL
                  | rel pos r args =>
                    cases pos with
                    | false => simp only at hL; simp only [Option.some.injEq, decide_eq_true_eq]; exact hL
                    | true => simp only at hL; simp only [Option.some.injEq, decide_eq_true_eq]; exact hL
                · have hcf : (decide (idx < F.length) && env.all (GTerm.wf σ.withConst)) = false :=
                    Bool.eq_false_iff.mpr hcond
                  simp only [idx, env, p] at hcf
                  simp only [hcf, Bool.not_false, ↓reduceIte]
  · -- Backward: extract total computable `(eqG, relG)` from `⟨a, ha⟩`.
    rintro ⟨a, ha⟩
    let code := Denumerable.ofNat Nat.Partrec.Code a
    have hwf : UClausesWf σ F = true := by
      obtain ⟨c, hc⟩ := ha (Nat.pair 0 0)
      cases h : UClausesWf σ F with
      | true => rfl
      | false => simp [univModelStage, h] at hc
    -- Totality from `tag = 0`:
    have hdom : ∀ q : ℕ, (code.eval q).Dom := fun q => by
      obtain ⟨c, hc⟩ := ha (Nat.pair 0 q)
      simp only [univModelStage, hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Nat.unpair_pair, evalBit, Option.isSome_map] at hc
      cases he : Nat.Partrec.Code.evaln c (Denumerable.ofNat Nat.Partrec.Code a) q with
      | none => simp [he] at hc
      | some v => exact (Nat.Partrec.Code.evaln_sound he).1
    let ans : ℕ → Bool := fun q => decide ((code.eval q).get (hdom q) ≠ 0)
    have hans_comp : Computable ans := by
      have htot : Computable fun q : ℕ => (code.eval q).get (hdom q) :=
        (Nat.Partrec.Code.eval_part.comp (Computable.const code) Computable.id).of_eq_tot
          fun q => Part.get_mem (hdom q)
      exact (Primrec.not.comp (Primrec.eq.comp Primrec.id (Primrec.const 0)).decide).to_comp.comp htot
    -- Single-program agreement: any bounded `evalBit c a q = some b` forces `b = ans q`.
    have hevalBit_eq : ∀ {c q : ℕ} {b : Bool}, evalBit c a q = some b → b = ans q := by
      intro c q b h
      unfold evalBit at h
      cases he : Nat.Partrec.Code.evaln c (Denumerable.ofNat Nat.Partrec.Code a) q with
      | none => simp [he] at h
      | some v =>
        rw [he, Option.map_some, Option.some.injEq] at h
        have hval : (code.eval q).get (hdom q) = v :=
          Part.mem_unique (Part.get_mem (hdom q)) (Nat.Partrec.Code.evaln_sound he)
        simpa [ans, hval] using h.symm
    let eqG : GTerm → GTerm → Bool := fun t u => ans (qEq t u)
    let relG : ℕ → List GTerm → Bool := fun r args => ans (qRel r args)
    have heqG : Computable₂ eqG := (hans_comp.comp (primrec_qEq.to_comp)).to₂
    have hrelG : Computable₂ relG := (hans_comp.comp (primrec_qRel.to_comp)).to₂
    refine ⟨hwf, eqG, relG, heqG, hrelG, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- Reflexivity (`tag = 1`)
      intro t ht
      obtain ⟨c, hc⟩ := ha (Nat.pair 1 (gtCode t))
      simp only [univModelStage, hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.unpair_pair,
        one_ne_zero, codeGT_gtCode_pair.1, ht, decide_eq_true_eq] at hc
      exact (hevalBit_eq hc).symm
    · -- Symmetry (`tag = 2`)
      intro t u ht hu htu
      obtain ⟨c, hc⟩ := ha (Nat.pair 2 (Nat.pair (gtCode t) (gtCode u)))
      have h20 : (2 : ℕ) ≠ 0 := by decide
      have h21 : (2 : ℕ) ≠ 1 := by decide
      simp only [univModelStage, hwf, Nat.unpair_pair, h20, h21, codeGT_gtCode_pair.1, ht, hu,
        Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
      cases h1 : evalBit c a (qEq t u) with
      | none => simp [h1] at hc
      | some b1 =>
        cases h2 : evalBit c a (qEq u t) with
        | none => simp [h1, h2] at hc
        | some b2 =>
          simp only [h1, h2] at hc
          have hb1 : b1 = true := (hevalBit_eq h1).trans htu
          subst hb1
          simpa using (hevalBit_eq h2).symm.trans hc
    · -- Transitivity (`tag = 3`)
      intro t u v ht hu hv htu huv
      obtain ⟨c, hc⟩ := ha (Nat.pair 3 (Nat.pair (gtCode t) (Nat.pair (gtCode u) (gtCode v))))
      have h30 : (3 : ℕ) ≠ 0 := by decide
      have h31 : (3 : ℕ) ≠ 1 := by decide
      have h32 : (3 : ℕ) ≠ 2 := by decide
      simp only [univModelStage, hwf, Nat.unpair_pair, h30, h31, h32, codeGT_gtCode_pair.1, ht, hu, hv,
        Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
      cases h1 : evalBit c a (qEq t u) with
      | none => simp [h1] at hc
      | some b1 =>
        cases h2 : evalBit c a (qEq u v) with
        | none => simp [h1, h2] at hc
        | some b2 =>
          cases h3 : evalBit c a (qEq t v) with
          | none => simp [h1, h2, h3] at hc
          | some b3 =>
            simp only [h1, h2, h3] at hc
            have hb1 : b1 = true := (hevalBit_eq h1).trans htu
            have hb2 : b2 = true := (hevalBit_eq h2).trans huv
            subst hb1; subst hb2
            simpa using (hevalBit_eq h3).symm.trans hc
    · -- Function congruence (`tag = 4`)
      intro f xs ys hf hlen hxy hxs hys hall
      obtain ⟨c, hc⟩ := ha (Nat.pair 4 (Nat.pair f (Nat.pair (Encodable.encode xs) (Encodable.encode ys))))
      have hcond : (decide (f < σ.withConst.funArities.length) &&
          decide (xs.length = σ.withConst.funArities.getD f 0) &&
          decide (ys.length = xs.length) &&
          xs.all (GTerm.wf σ.withConst) && ys.all (GTerm.wf σ.withConst)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
        exact ⟨⟨⟨⟨hf, hlen⟩, hxy⟩, hxs⟩, hys⟩
      have h40 : (4 : ℕ) ≠ 0 := by decide
      have h41 : (4 : ℕ) ≠ 1 := by decide
      have h42 : (4 : ℕ) ≠ 2 := by decide
      have h43 : (4 : ℕ) ≠ 3 := by decide
      simp only [univModelStage, hwf, Nat.unpair_pair, h40, h41, h42, h43, Encodable.encodek,
        Option.getD_some, hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
        List.all_eq_true, Bool.or_eq_true] at hc
      obtain ⟨⟨hpSome, _⟩, hor⟩ := hc
      have hpTrue : (xs.zip ys).all (fun xy => decide (evalBit c a (qEq xy.1 xy.2) = some true)) = true := by
        simp only [List.all_eq_true, decide_eq_true_eq]
        intro xy hxy_mem
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hxy_mem
        have hi_x : i < xs.length := by
          have hlenz : (xs.zip ys).length = min xs.length ys.length := List.length_zip
          omega
        have hsome := hpSome _ (List.getElem_mem hi)
        simp only [List.getElem_zip] at hsome ⊢
        cases he : evalBit c a (qEq xs[i] ys[i]) with
        | none => simp [he] at hsome
        | some b =>
          have hbe : b = true := (hevalBit_eq he).trans (hall i hi_x)
          rw [hbe]
      rcases hor with hfalse | hok
      · rw [hpTrue] at hfalse; cases hfalse
      · simp only [decide_eq_true_eq] at hok
        exact (hevalBit_eq hok).symm
    · -- Relation congruence (`tag = 5`)
      intro r xs ys hr hlen hxy hxs hys hall
      obtain ⟨c, hc⟩ := ha (Nat.pair 5 (Nat.pair r (Nat.pair (Encodable.encode xs) (Encodable.encode ys))))
      have hcond : (decide (r < σ.relArities.length) &&
          decide (xs.length = σ.relArities.getD r 0) &&
          decide (ys.length = xs.length) &&
          xs.all (GTerm.wf σ.withConst) && ys.all (GTerm.wf σ.withConst)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
        exact ⟨⟨⟨⟨hr, hlen⟩, hxy⟩, hxs⟩, hys⟩
      have h50 : (5 : ℕ) ≠ 0 := by decide
      have h51 : (5 : ℕ) ≠ 1 := by decide
      have h52 : (5 : ℕ) ≠ 2 := by decide
      have h53 : (5 : ℕ) ≠ 3 := by decide
      have h54 : (5 : ℕ) ≠ 4 := by decide
      simp only [univModelStage, hwf, Nat.unpair_pair, h50, h51, h52, h53, h54, Encodable.encodek,
        Option.getD_some, hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
        List.all_eq_true, Bool.or_eq_true] at hc
      obtain ⟨⟨⟨hpSome, hrxSome⟩, hrySome⟩, hor⟩ := hc
      have hpTrue : (xs.zip ys).all (fun xy => decide (evalBit c a (qEq xy.1 xy.2) = some true)) = true := by
        simp only [List.all_eq_true, decide_eq_true_eq]
        intro xy hxy_mem
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hxy_mem
        have hi_x : i < xs.length := by
          have hlenz : (xs.zip ys).length = min xs.length ys.length := List.length_zip
          omega
        have hsome := hpSome _ (List.getElem_mem hi)
        simp only [List.getElem_zip] at hsome ⊢
        cases he : evalBit c a (qEq xs[i] ys[i]) with
        | none => simp [he] at hsome
        | some b =>
          have hbe : b = true := (hevalBit_eq he).trans (hall i hi_x)
          rw [hbe]
      rcases hor with hfalse | hok
      · rw [hpTrue] at hfalse; cases hfalse
      · simp only [decide_eq_true_eq] at hok
        cases h1 : evalBit c a (qRel r xs) with
        | none => simp [h1] at hrxSome
        | some b1 =>
          cases h2 : evalBit c a (qRel r ys) with
          | none => simp [h2] at hrySome
          | some b2 =>
            rw [h1, h2, Option.some.injEq] at hok
            exact (hevalBit_eq h1).symm.trans (hok.trans (hevalBit_eq h2))
    · -- Clause satisfaction (`tag = 6`)
      intro C hC θ hθ
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hC
      let M := F[idx].maxVar
      let env : List GTerm := (List.range M).map θ
      have henv_wf : env.all (GTerm.wf σ.withConst) = true := by
        simp only [env, List.all_eq_true, List.mem_map, List.mem_range]
        rintro _ ⟨v, _, rfl⟩; exact hθ v
      obtain ⟨c, hc⟩ := ha (Nat.pair 6 (Nat.pair idx (Encodable.encode env)))
      have hcond : (decide (idx < F.length) && env.all (GTerm.wf σ.withConst)) = true := by
        simp [hidx, henv_wf]
      have h60 : (6 : ℕ) ≠ 0 := by decide
      have h61 : (6 : ℕ) ≠ 1 := by decide
      have h62 : (6 : ℕ) ≠ 2 := by decide
      have h63 : (6 : ℕ) ≠ 3 := by decide
      have h64 : (6 : ℕ) ≠ 4 := by decide
      have h65 : (6 : ℕ) ≠ 5 := by decide
      simp only [univModelStage, hwf, Nat.unpair_pair, h60, h61, h62, h63, h64, h65, Encodable.encodek,
        Option.getD_some, hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hidx, checkClause, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hc
      obtain ⟨_, L, hLC, hL⟩ := hc
      -- Show `substList σ env t = t.substG θ` for every term `t` in `L` (since all vars `< M`).
      have hagree : ∀ v < M, env.getD v (c0Term σ) = θ v := fun v hv => by
        simp [env, List.getD_eq_getElem?_getD, hv]
      have hLle := by
        have hfold : ∀ (cs : List ULit) (init : ℕ),
            init ≤ cs.foldl (fun m L => match L with
              | .eq _ a b => max m (max a.maxVar b.maxVar)
              | .rel _ _ args => args.foldl (fun m' t => max m' t.maxVar) m) init ∧
            ∀ L' ∈ cs, match L' with
              | .eq _ a b => a.maxVar ≤ cs.foldl (fun m L => match L with
                  | .eq _ a b => max m (max a.maxVar b.maxVar)
                  | .rel _ _ args => args.foldl (fun m' t => max m' t.maxVar) m) init ∧
                b.maxVar ≤ cs.foldl (fun m L => match L with
                  | .eq _ a b => max m (max a.maxVar b.maxVar)
                  | .rel _ _ args => args.foldl (fun m' t => max m' t.maxVar) m) init
              | .rel _ _ args => ∀ t ∈ args, t.maxVar ≤ cs.foldl (fun m L => match L with
                  | .eq _ a b => max m (max a.maxVar b.maxVar)
                  | .rel _ _ args => args.foldl (fun m' t => max m' t.maxVar) m) init := by
          have hargs_fold : ∀ (ts : List UTerm) (init : ℕ),
              init ≤ ts.foldl (fun m' t => max m' t.maxVar) init ∧
              ∀ t ∈ ts, t.maxVar ≤ ts.foldl (fun m' t => max m' t.maxVar) init := by
            intro ts; induction ts with
            | nil => intro init; exact ⟨le_rfl, fun _ h => by cases h⟩
            | cons t ts iht =>
              intro init
              simp only [List.foldl_cons]
              have h1 := iht (max init t.maxVar)
              refine ⟨le_trans (le_max_left _ _) h1.1, fun u hu => ?_⟩
              rcases List.mem_cons.mp hu with rfl | hut
              · exact le_trans (le_max_right _ _) h1.1
              · exact h1.2 u hut
          intro cs; induction cs with
          | nil => intro init; exact ⟨le_rfl, fun _ h => by cases h⟩
          | cons hd tl ih =>
            intro init
            simp only [List.foldl_cons]
            cases hd with
            | eq _ a b =>
              have h1 := ih (max init (max a.maxVar b.maxVar))
              refine ⟨le_trans (le_max_left _ _) h1.1, fun L' hL' => ?_⟩
              rcases List.mem_cons.mp hL' with rfl | htl
              · exact ⟨le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h1.1,
                       le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h1.1⟩
              · exact h1.2 L' htl
            | rel _ _ args =>
              have ha' := hargs_fold args init
              have h1 := ih (args.foldl (fun m' t => max m' t.maxVar) init)
              refine ⟨le_trans ha'.1 h1.1, fun L' hL' => ?_⟩
              rcases List.mem_cons.mp hL' with rfl | htl
              · exact fun t ht => le_trans (ha'.2 t ht) h1.1
              · exact h1.2 L' htl
        exact (hfold F[idx] 0).2 L hLC
      refine ⟨L, hLC, ?_⟩
      cases L with
      | eq pos t u =>
        have ht_eq : substList σ env t = t.substG θ :=
          UTerm.substG_congr t fun v hv => hagree v (lt_of_lt_of_le hv hLle.1)
        have hu_eq : substList σ env u = u.substG θ :=
          UTerm.substG_congr u fun v hv => hagree v (lt_of_lt_of_le hv hLle.2)
        simp only [checkLit, ht_eq, hu_eq, Option.map_eq_some_iff, decide_eq_true_eq] at hL
        obtain ⟨b, hb, rfl⟩ := hL
        have hba := hevalBit_eq hb
        cases b <;> simpa [eqG] using hba.symm
      | rel pos r args =>
        have hargs_eq : args.map (substList σ env) = args.map (UTerm.substG θ) :=
          List.map_congr_left fun t ht =>
            UTerm.substG_congr t fun v hv => hagree v (lt_of_lt_of_le hv (hLle t ht))
        simp only [checkLit, hargs_eq, Option.map_eq_some_iff, decide_eq_true_eq] at hL
        obtain ⟨b, hb, rfl⟩ := hL
        have hba := hevalBit_eq hb
        cases b <;> simpa [relG] using hba.symm

end Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.Universal

#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.Universal.primcodableModel_iff_decidableDomainModel
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.Universal.decidableDomainModel_iff_groundDiagram
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.Universal.universal_computable_model_is_sigma3
