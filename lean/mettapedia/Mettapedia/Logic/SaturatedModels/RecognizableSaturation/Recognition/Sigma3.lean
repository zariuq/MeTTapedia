module

public import Mathlib.Computability.Reduce
public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.Recognition.MachineReflection

/-!
# Arithmetical hierarchy (`Σ⁰₃`) and uniform upper bounds for computable model existence

We formalize:
1. Explicit arithmetical classes `Sigma1Pred`, `Pi1Pred`, `Sigma2Pred`, `Pi2Pred`, `Sigma3Pred`,
   `Pi3Pred`, `Sigma3Hard`, and `Sigma3Complete`, using Mathlib's `Primrec`, `Nat.Partrec.Code`,
   `evaln`, and `ManyOneReducible` (`≤₀`).
2. Closure of `Sigma3Pred` under arbitrary computable many-one reductions (`Sigma3Pred.of_manyOne`),
   and strict hierarchy separation (`Sigma3Hard.not_rePred`, `Sigma3Hard.not_coREPred`,
   `Sigma3Hard.not_sigma2`, `Sigma3Hard.not_pi2`).
3. Uniform `Primcodable` coding of `BPat` and `System` and a uniformly primitive-recursive
   stack-based evaluator for `System.next` (`primrec_evalNext`), yielding the uniform `Σ⁰₃` upper
   bound for `Separable` on all coded rule systems (`separable_is_sigma3`).
4. General finite universal clauses with equality and relations (`UFSig`, `UClause`):
   * exact bridge between classical computable structures on decidable subsets of `ℕ` (separating
     the finite and infinite domain cases), `Primcodable` computable models, and computable ground
     congruences + relation tables on the ground term algebra extended by one conservative constant
     (`universal_computable_model_iff_ground_congruence`);
   * uniform `Σ⁰₃` upper bound on coded finite universal clause lists (`universal_eq_is_sigma3`).
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.EqFree
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine

namespace Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition

/-! ## Explicit arithmetical hierarchy definitions -/

/-- `Σ⁰₁` predicate: `∃ a, R x a = true` with `R` primitive recursive. -/
def Sigma1Pred {α : Type} [Primcodable α] (P : α → Prop) : Prop :=
  ∃ R : α → ℕ → Bool, Primrec₂ R ∧ ∀ x, P x ↔ ∃ a, R x a = true

/-- `Π⁰₁` predicate: `∀ a, R x a = true` with `R` primitive recursive. -/
def Pi1Pred {α : Type} [Primcodable α] (P : α → Prop) : Prop :=
  ∃ R : α → ℕ → Bool, Primrec₂ R ∧ ∀ x, P x ↔ ∀ a, R x a = true

/-- `Σ⁰₂` predicate: `∃ a, ∀ b, R x a b = true` with `R` primitive recursive. -/
def Sigma2Pred {α : Type} [Primcodable α] (P : α → Prop) : Prop :=
  ∃ R : α → ℕ → ℕ → Bool,
    Primrec (fun p : α × ℕ × ℕ => R p.1 p.2.1 p.2.2) ∧
    ∀ x, P x ↔ ∃ a, ∀ b, R x a b = true

/-- `Π⁰₂` predicate: `∀ a, ∃ b, R x a b = true` with `R` primitive recursive. -/
def Pi2Pred {α : Type} [Primcodable α] (P : α → Prop) : Prop :=
  ∃ R : α → ℕ → ℕ → Bool,
    Primrec (fun p : α × ℕ × ℕ => R p.1 p.2.1 p.2.2) ∧
    ∀ x, P x ↔ ∀ a, ∃ b, R x a b = true

/-- `Σ⁰₃` predicate: `∃ a, ∀ b, ∃ c, R x a b c = true` with `R` primitive recursive. -/
def Sigma3Pred {α : Type} [Primcodable α] (P : α → Prop) : Prop :=
  ∃ R : α → ℕ → ℕ → ℕ → Bool,
    Primrec (fun p : (α × ℕ) × (ℕ × ℕ) => R p.1.1 p.1.2 p.2.1 p.2.2) ∧
    ∀ x, P x ↔ ∃ a, ∀ b, ∃ c, R x a b c = true

/-- `Π⁰₃` predicate: `∀ a, ∃ b, ∀ c, R x a b c = true` with `R` primitive recursive. -/
def Pi3Pred {α : Type} [Primcodable α] (P : α → Prop) : Prop :=
  ∃ R : α → ℕ → ℕ → ℕ → Bool,
    Primrec (fun p : (α × ℕ) × (ℕ × ℕ) => R p.1.1 p.1.2 p.2.1 p.2.2) ∧
    ∀ x, P x ↔ ∀ a, ∃ b, ∀ c, R x a b c = true

/-- Many-one hardness for `Σ⁰₃` over `ℕ`. -/
def Sigma3Hard {α : Type} [Primcodable α] (P : α → Prop) : Prop :=
  ∀ Q : ℕ → Prop, Sigma3Pred Q → Q ≤₀ P

/-- Many-one completeness for `Σ⁰₃`. -/
def Sigma3Complete {α : Type} [Primcodable α] (P : α → Prop) : Prop :=
  Sigma3Pred P ∧ Sigma3Hard P

/-! ## Hierarchy inclusions, closure, and strict separations -/

theorem Sigma1Pred.toSigma3 {α : Type} [Primcodable α] {P : α → Prop} (h : Sigma1Pred P) :
    Sigma3Pred P := by
  obtain ⟨R, hR, hiff⟩ := h
  refine ⟨fun x a _ _ => R x a, hR.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst),
    fun x => (hiff x).trans ?_⟩
  exact ⟨fun ⟨a, ha⟩ => ⟨a, fun _ => ⟨0, ha⟩⟩, fun ⟨a, ha⟩ => let ⟨_, hc⟩ := ha 0; ⟨a, hc⟩⟩

theorem Pi1Pred.toSigma3 {α : Type} [Primcodable α] {P : α → Prop} (h : Pi1Pred P) :
    Sigma3Pred P := by
  obtain ⟨R, hR, hiff⟩ := h
  refine ⟨fun x _ b _ => R x b, hR.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd),
    fun x => (hiff x).trans ?_⟩
  exact ⟨fun h => ⟨0, fun b => ⟨0, h b⟩⟩, fun ⟨_, ha⟩ b => let ⟨_, hc⟩ := ha b; hc⟩

theorem Sigma2Pred.toSigma3 {α : Type} [Primcodable α] {P : α → Prop} (h : Sigma2Pred P) :
    Sigma3Pred P := by
  obtain ⟨R, hR, hiff⟩ := h
  refine ⟨fun x a b _ => R x a b,
    hR.comp ((Primrec.fst.comp Primrec.fst).pair
      ((Primrec.snd.comp Primrec.fst).pair (Primrec.fst.comp Primrec.snd))),
    fun x => (hiff x).trans ?_⟩
  exact ⟨fun ⟨a, ha⟩ => ⟨a, fun b => ⟨0, ha b⟩⟩, fun ⟨a, ha⟩ => ⟨a, fun b => let ⟨_, hc⟩ := ha b; hc⟩⟩

theorem Pi2Pred.toSigma3 {α : Type} [Primcodable α] {P : α → Prop} (h : Pi2Pred P) :
    Sigma3Pred P := by
  obtain ⟨R, hR, hiff⟩ := h
  refine ⟨fun x _ b c => R x b c,
    hR.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd),
    fun x => (hiff x).trans ?_⟩
  exact ⟨fun h => ⟨0, h⟩, fun ⟨_, ha⟩ => ha⟩

/-- `Σ⁰₃` is closed downward under arbitrary computable many-one reductions (`≤₀`). -/
theorem Sigma3Pred.of_manyOne {α β : Type} [Primcodable α] [Primcodable β]
    {P : α → Prop} {Q : β → Prop} (hred : P ≤₀ Q) (hQ : Sigma3Pred Q) : Sigma3Pred P := by
  obtain ⟨f, hf, hiff⟩ := hred
  obtain ⟨R, hR, hQiff⟩ := hQ
  -- Express `f` on natural-number codes via a `Nat.Partrec.Code`.
  have hf_nat : Nat.Partrec fun n : ℕ =>
      match Encodable.decode (α := α) n with
      | some x => Part.some (Encodable.encode (f x))
      | none => Part.none := by
    refine Nat.Partrec.of_eq hf.partrec fun n => ?_
    cases Encodable.decode (α := α) n <;> simp
  obtain ⟨cf, hcf⟩ := Nat.Partrec.Code.exists_code.mp hf_nat
  have hcf_eval : ∀ x : α, Encodable.encode (f x) ∈ cf.eval (Encodable.encode x) := fun x => by
    have := congrFun hcf (Encodable.encode x)
    rw [this, Encodable.encodek]
    exact Part.mem_some _
  let R' : α → ℕ → ℕ → ℕ → Bool := fun x a b c =>
    match Nat.Partrec.Code.evaln c.unpair.1 cf (Encodable.encode x) with
    | some y =>
        match Encodable.decode (α := β) y with
        | some z => R z a b c.unpair.2
        | none => false
    | none => false
  have hR' : Primrec fun p : (α × ℕ) × (ℕ × ℕ) => R' p.1.1 p.1.2 p.2.1 p.2.2 := by
    have hev : Primrec fun p : (α × ℕ) × (ℕ × ℕ) =>
        Nat.Partrec.Code.evaln p.2.2.unpair.1 cf (Encodable.encode p.1.1) :=
      Nat.Partrec.Code.primrec_evaln.comp
        (((Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.snd))).pair
          (Primrec.const cf)).pair (Primrec.encode.comp (Primrec.fst.comp Primrec.fst)))
    have hdec : Primrec fun p : (α × ℕ) × (ℕ × ℕ) =>
        (Nat.Partrec.Code.evaln p.2.2.unpair.1 cf (Encodable.encode p.1.1)).bind
          (Encodable.decode (α := β)) :=
      (Primrec.option_casesOn hev (Primrec.const none)
        ((Primrec.decode (α := β)).comp Primrec.snd).to₂).of_eq fun p => by
        cases Nat.Partrec.Code.evaln p.2.2.unpair.1 cf (Encodable.encode p.1.1) <;> rfl
    have hres : Primrec fun p : (α × ℕ) × (ℕ × ℕ) =>
        Option.getD ((Option.map (fun z : β => R z p.1.2 p.2.1 p.2.2.unpair.2))
          ((Nat.Partrec.Code.evaln p.2.2.unpair.1 cf (Encodable.encode p.1.1)).bind
            (Encodable.decode (α := β)))) false := by
      refine Primrec.option_getD.comp (Primrec.option_map hdec ?_) (Primrec.const false)
      exact (hR.comp ((Primrec.snd.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair
        ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
          (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))))).to₂
    refine hres.of_eq fun p => ?_
    simp only [R']
    cases Nat.Partrec.Code.evaln p.2.2.unpair.1 cf (Encodable.encode p.1.1) with
    | none => rfl
    | some y =>
      cases hdec_y : Encodable.decode (α := β) y <;> simp [Option.bind, hdec_y]
  refine ⟨R', hR', fun x => (hiff x).trans ((hQiff (f x)).trans ?_)⟩
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨s, hs⟩ := Nat.Partrec.Code.evaln_complete.mp (hcf_eval x)
    rw [Option.mem_def] at hs
    refine ⟨a, fun b => ?_⟩
    obtain ⟨c, hc⟩ := ha b
    refine ⟨Nat.pair s c, ?_⟩
    simp only [R', Nat.unpair_pair, hs, Encodable.encodek, hc]
  · rintro ⟨a, ha⟩
    refine ⟨a, fun b => ?_⟩
    obtain ⟨c, hc⟩ := ha b
    simp only [R'] at hc
    cases he : Nat.Partrec.Code.evaln c.unpair.1 cf (Encodable.encode x) with
    | none => simp [he] at hc
    | some y =>
      have hy : y = Encodable.encode (f x) :=
        Part.mem_unique (Nat.Partrec.Code.evaln_sound he) (hcf_eval x)
      subst hy
      simp only [he, Encodable.encodek] at hc
      exact ⟨c.unpair.2, hc⟩

/-- `{e | (U e).Dom}` is `Σ⁰₁` (hence `Σ⁰₃`). -/
theorem U_dom_sigma1 : Sigma1Pred fun e => (U e).Dom := by
  let R : ℕ → ℕ → Bool := fun e s =>
    (Nat.Partrec.Code.evaln s (Denumerable.ofNat Nat.Partrec.Code e) e).isSome
  have hR : Primrec₂ R :=
    (Primrec.option_isSome.comp (Nat.Partrec.Code.primrec_evaln.comp
      ((Primrec.snd.pair ((Primrec.ofNat Nat.Partrec.Code).comp Primrec.fst)).pair Primrec.fst))).to₂
  refine ⟨R, hR, fun e => ?_⟩
  constructor
  · intro hdom
    obtain ⟨s, hs⟩ := Nat.Partrec.Code.evaln_complete.mp (Part.get_mem hdom)
    rw [Option.mem_def] at hs
    exact ⟨s, by simp [R, hs]⟩
  · rintro ⟨s, hs⟩
    cases he : Nat.Partrec.Code.evaln s (Denumerable.ofNat Nat.Partrec.Code e) e with
    | none => simp [R, he] at hs
    | some v => exact (Nat.Partrec.Code.evaln_sound he).1

/-- `{e | ¬ (U e).Dom}` is `Π⁰₁` (hence `Σ⁰₃`). -/
theorem not_U_dom_pi1 : Pi1Pred fun e => ¬ (U e).Dom := by
  obtain ⟨R, hR, hiff⟩ := U_dom_sigma1
  refine ⟨fun e s => !R e s, Primrec.not.comp₂ hR, fun e => ?_⟩
  have he := hiff e
  dsimp only at he ⊢
  rw [he]
  simp

/-- The standard `Π⁰₂`-complete totality index set `Tot = {e | ∀ x, (eval (ofNat Code e) x).Dom}`. -/
def TotPred (e : ℕ) : Prop := ∀ x, (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code e) x).Dom

theorem totPred_pi2 : Pi2Pred TotPred := by
  let R : ℕ → ℕ → ℕ → Bool := fun e x s =>
    (Nat.Partrec.Code.evaln s (Denumerable.ofNat Nat.Partrec.Code e) x).isSome
  have hR : Primrec fun p : ℕ × ℕ × ℕ => R p.1 p.2.1 p.2.2 :=
    Primrec.option_isSome.comp (Nat.Partrec.Code.primrec_evaln.comp
      (((Primrec.snd.comp Primrec.snd).pair
        ((Primrec.ofNat Nat.Partrec.Code).comp Primrec.fst)).pair (Primrec.fst.comp Primrec.snd)))
  refine ⟨R, hR, fun e => ?_⟩
  constructor
  · intro htot x
    obtain ⟨s, hs⟩ := Nat.Partrec.Code.evaln_complete.mp (Part.get_mem (htot x))
    rw [Option.mem_def] at hs
    exact ⟨s, by simp [R, hs]⟩
  · intro h x
    obtain ⟨s, hs⟩ := h x
    cases he : Nat.Partrec.Code.evaln s (Denumerable.ofNat Nat.Partrec.Code e) x with
    | none => simp [R, he] at hs
    | some v => exact (Nat.Partrec.Code.evaln_sound he).1

/-- `TotPred` is not `Σ⁰₂` (direct diagonalization of every `Σ⁰₂` predicate). -/
theorem not_sigma2_totPred : ¬ Sigma2Pred TotPred := by
  rintro ⟨R, hR, hiff⟩
  -- For any candidate `e` and input `x = ⟨a, b⟩`, wait until `R e a b = false`.
  -- Actually even simpler: build a total/non-total diagonalizer `g e x` that halts iff
  -- `∀ a ≤ x, ∃ b, R e a b = false`.
  -- If `TotPred e` holds, then `∃ a₀, ∀ b, R e a₀ b = true`, so for `x ≥ a₀`, `g e x` diverges.
  -- If `¬ TotPred e` holds, then `∀ a, ∃ b, R e a b = false`, so for every `x`, `g e x` converges.
  -- Apply Kleene's recursion theorem (`fixed_point₂`) to get `c` with `eval c = g (encode c)`.
  -- Then `TotPred (encode c) ↔ ∀ x, (g (encode c) x).Dom ↔ ¬ TotPred (encode c)` — contradiction.
  let test : ℕ × ℕ × ℕ → Bool := fun p =>
    let e := p.1
    let x := p.2.1
    let s := p.2.2
    (List.range (x + 1)).all fun a => (List.range (s + 1)).any fun b => !R e a b
  have htest : Primrec test := by
    have hinner : Primrec₂ (fun (p : (ℕ × ℕ × ℕ) × ℕ) (b : ℕ) => !R p.1.1 p.2 b) :=
      (Primrec.not.comp (hR.comp ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
        ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)))).to₂
    have hany : Primrec₂ (fun (p : ℕ × ℕ × ℕ) (a : ℕ) => (List.range (p.2.2 + 1)).any fun b => !R p.1 a b) := by
      have hl : Primrec fun q : (ℕ × ℕ × ℕ) × ℕ => List.range (q.1.2.2 + 1) :=
        Primrec.list_range.comp (Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
      have h1 : Primrec fun q : (ℕ × ℕ × ℕ) × ℕ => (List.range (q.1.2.2 + 1)).any fun b => !R q.1.1 q.2 b := by
        refine (Primrec.list_foldl hl (Primrec.const false)
          (Primrec.or.comp (Primrec.fst.comp Primrec.snd)
            (hinner.comp Primrec.fst (Primrec.snd.comp Primrec.snd))).to₂).of_eq fun q => ?_
        have hfold : ∀ (l : List ℕ) (init : Bool),
            l.foldl (fun acc b => acc || !R q.1.1 q.2 b) init = (init || l.any fun b => !R q.1.1 q.2 b) := by
          intro l; induction l with
          | nil => intro init; simp
          | cons hd tl ih => intro init; simp [ih, Bool.or_assoc]
        simpa using hfold (List.range (q.1.2.2 + 1)) false
      exact h1.to₂
    have hall : Primrec fun p : ℕ × ℕ × ℕ => (List.range (p.2.1 + 1)).all fun a =>
        (List.range (p.2.2 + 1)).any fun b => !R p.1 a b := by
      have hl : Primrec fun p : ℕ × ℕ × ℕ => List.range (p.2.1 + 1) :=
        Primrec.list_range.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
      refine (Primrec.list_foldl hl (Primrec.const true)
        (Primrec.and.comp (Primrec.fst.comp Primrec.snd)
          (hany.comp Primrec.fst (Primrec.snd.comp Primrec.snd))).to₂).of_eq fun p => ?_
      have hfold : ∀ (l : List ℕ) (init : Bool),
          l.foldl (fun acc a => acc && (List.range (p.2.2 + 1)).any fun b => !R p.1 a b) init =
            (init && l.all fun a => (List.range (p.2.2 + 1)).any fun b => !R p.1 a b) := by
        intro l; induction l with
        | nil => intro init; simp
        | cons hd tl ih => intro init; simp [ih, Bool.and_assoc]
      simpa using hfold (List.range (p.2.1 + 1)) true
    exact hall
  let F : Nat.Partrec.Code → ℕ → Part ℕ := fun c x =>
    Nat.rfind fun s => Part.some (test (Encodable.encode c, x, s))
  have hF : Partrec₂ F := by
    refine Partrec.rfind ?_
    exact (htest.comp ((Primrec.encode.comp (Primrec.fst.comp Primrec.fst)).pair
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))).to_comp.partrec
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.fixed_point₂ hF
  let e := Encodable.encode c
  have hev : ∀ x, Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code e) x = F c x := fun x => by
    simp [e, Denumerable.ofNat_encode, hc]
  have hdom_iff : ∀ x, (F c x).Dom ↔ ∃ s, test (e, x, s) = true := fun x => by
    have h := @Nat.rfind_dom (fun s => Part.some (test (e, x, s)))
    simpa [F, e] using h
  by_cases htot : TotPred e
  · obtain ⟨a₀, ha₀⟩ := (hiff e).mp htot
    have hdom_a0 : (F c a₀).Dom := by rw [← hev a₀]; exact htot a₀
    obtain ⟨s, hs⟩ := (hdom_iff a₀).mp hdom_a0
    simp only [test, List.all_eq_true, List.mem_range, List.any_eq_true, Bool.not_eq_true'] at hs
    obtain ⟨b, _, hfb⟩ := hs a₀ (Nat.lt_succ_self a₀)
    rw [ha₀ b] at hfb
    cases hfb
  · apply htot
    intro x
    rw [hev x, hdom_iff x]
    have hnot : ∀ a, ∃ b, R e a b = false := by
      have := (not_iff_not.mpr (hiff e)).mp htot
      push Not at this
      intro a
      obtain ⟨b, hb⟩ := this a
      cases hrb : R e a b with
      | false => exact ⟨b, hrb⟩
      | true => exact absurd hrb hb
    -- Bounded max of witnesses `b_a` for `a ≤ x`:
    have hex : ∀ m, ∃ s, ∀ a < m, ∃ b ≤ s, R e a b = false := by
      intro m
      induction m with
      | zero => exact ⟨0, fun _ h => absurd h (Nat.not_lt_zero _)⟩
      | succ m ih =>
        obtain ⟨s, hs⟩ := ih
        obtain ⟨b, hb⟩ := hnot m
        refine ⟨max s b, fun a ha => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt | rfl
        · obtain ⟨b', hb's, hb'⟩ := hs a hlt
          exact ⟨b', hb's.trans (le_max_left _ _), hb'⟩
        · exact ⟨b, le_max_right _ _, hb⟩
    obtain ⟨s, hs⟩ := hex (x + 1)
    refine ⟨s, ?_⟩
    simp only [test, List.all_eq_true, List.mem_range, List.any_eq_true, Bool.not_eq_true']
    intro a ha
    obtain ⟨b, hbs, hb⟩ := hs a ha
    exact ⟨b, Nat.lt_succ_of_le hbs, hb⟩

/-- **Strict hierarchy separation**: any `Σ⁰₃`-hard predicate is neither r.e., nor co-r.e.,
nor `Σ⁰₂`, nor `Π⁰₂`. -/
theorem Sigma3Hard.not_rePred {α : Type} [Primcodable α] {P : α → Prop} (h : Sigma3Hard P) :
    ¬ REPred P := by
  intro hre
  obtain ⟨f, hf, hiff⟩ := h (fun e => ¬ (U e).Dom) not_U_dom_pi1.toSigma3
  have heq : (fun e => ¬ (U e).Dom) = fun e => P (f e) := funext fun e => propext (hiff e)
  exact not_rePred_not_U_dom (heq ▸ hre.comp hf)

theorem Sigma3Hard.not_coREPred {α : Type} [Primcodable α] {P : α → Prop} (h : Sigma3Hard P) :
    ¬ REPred fun x => ¬ P x := by
  intro hcore
  obtain ⟨f, hf, hiff⟩ := h (fun e => (U e).Dom) U_dom_sigma1.toSigma3
  have heq : (fun e => ¬ (U e).Dom) = fun e => ¬ P (f e) :=
    funext fun e => propext (not_iff_not.mpr (hiff e))
  exact not_rePred_not_U_dom (heq ▸ hcore.comp hf)

theorem Sigma3Hard.not_sigma2 {α : Type} [Primcodable α] {P : α → Prop} (h : Sigma3Hard P) :
    ¬ Sigma2Pred P := by
  intro hs2
  obtain ⟨f, hf, hiff⟩ := h TotPred totPred_pi2.toSigma3
  obtain ⟨R, hR, hPiff⟩ := hs2
  have hf_nat : Nat.Partrec fun n : ℕ => Part.some (Encodable.encode (f n)) :=
    Partrec.nat_iff.mp (Primrec.encode.to_comp.comp hf).partrec
  obtain ⟨cf, hcf⟩ := Nat.Partrec.Code.exists_code.mp hf_nat
  have hcf_eval : ∀ e : ℕ, Encodable.encode (f e) ∈ cf.eval e := fun e => by
    have := congrFun hcf e
    rw [this]; exact Part.mem_some _
  let R' : ℕ → ℕ → ℕ → Bool := fun e p b =>
    match Nat.Partrec.Code.evaln p.unpair.1 cf e with
    | some y =>
      match Encodable.decode (α := α) y with
      | some z => R z p.unpair.2 b
      | none => false
    | none => false
  have hR' : Primrec fun q : ℕ × ℕ × ℕ => R' q.1 q.2.1 q.2.2 := by
    have hev : Primrec fun q : ℕ × ℕ × ℕ => Nat.Partrec.Code.evaln q.2.1.unpair.1 cf q.1 :=
      Nat.Partrec.Code.primrec_evaln.comp
        (((Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.snd))).pair
          (Primrec.const cf)).pair Primrec.fst)
    have hdec : Primrec fun q : ℕ × ℕ × ℕ =>
        (Nat.Partrec.Code.evaln q.2.1.unpair.1 cf q.1).bind (Encodable.decode (α := α)) :=
      (Primrec.option_casesOn hev (Primrec.const none)
        ((Primrec.decode (α := α)).comp Primrec.snd).to₂).of_eq fun q => by
        cases Nat.Partrec.Code.evaln q.2.1.unpair.1 cf q.1 <;> rfl
    have hres : Primrec fun q : ℕ × ℕ × ℕ =>
        Option.getD ((Option.map (fun z : α => R z q.2.1.unpair.2 q.2.2))
          ((Nat.Partrec.Code.evaln q.2.1.unpair.1 cf q.1).bind (Encodable.decode (α := α)))) false := by
      refine Primrec.option_getD.comp (Primrec.option_map hdec ?_) (Primrec.const false)
      exact (hR.comp (Primrec.snd.pair
        ((Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))).pair
          (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))).to₂
    refine hres.of_eq fun q => ?_
    simp only [R']
    cases Nat.Partrec.Code.evaln q.2.1.unpair.1 cf q.1 with
    | none => rfl
    | some y => cases hdy : Encodable.decode (α := α) y <;> simp [Option.bind, hdy]
  refine not_sigma2_totPred ⟨R', hR', fun e => (hiff e).trans ((hPiff (f e)).trans ?_)⟩
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨s, hs⟩ := Nat.Partrec.Code.evaln_complete.mp (hcf_eval e)
    rw [Option.mem_def] at hs
    exact ⟨Nat.pair s a, fun b => by simp [R', Nat.unpair_pair, hs, Encodable.encodek, ha b]⟩
  · rintro ⟨p, hp⟩
    have h0 := hp 0
    simp only [R'] at h0
    cases he : Nat.Partrec.Code.evaln p.unpair.1 cf e with
    | none => simp [he] at h0
    | some y =>
      have hy : y = Encodable.encode (f e) :=
        Part.mem_unique (Nat.Partrec.Code.evaln_sound he) (hcf_eval e)
      subst hy
      refine ⟨p.unpair.2, fun b => ?_⟩
      have hb := hp b
      simpa [R', he, Encodable.encodek] using hb

theorem Sigma3Hard.not_pi2 {α : Type} [Primcodable α] {P : α → Prop} (h : Sigma3Hard P) :
    ¬ Pi2Pred P := by
  intro hp2
  have hnotTot : Sigma2Pred fun e => ¬ TotPred e := by
    obtain ⟨R, hR, hiff⟩ := totPred_pi2
    refine ⟨fun e a b => !R e a b, Primrec.not.comp hR, fun e => ?_⟩
    dsimp only
    rw [hiff e]
    simp
  obtain ⟨f, hf, hiff⟩ := h (fun e => ¬ TotPred e) hnotTot.toSigma3
  obtain ⟨R, hR, hPiff⟩ := hp2
  have hnotP : Sigma2Pred fun x => ¬ P x := ⟨fun x a b => !R x a b, Primrec.not.comp hR, fun x => by
    dsimp only; rw [hPiff x]; simp⟩
  have hiff' : ∀ e, TotPred e ↔ ¬ P (f e) := fun e => by
    have := hiff e; tauto
  have hf_nat : Nat.Partrec fun n : ℕ => Part.some (Encodable.encode (f n)) :=
    Partrec.nat_iff.mp (Primrec.encode.to_comp.comp hf).partrec
  obtain ⟨cf, hcf⟩ := Nat.Partrec.Code.exists_code.mp hf_nat
  have hcf_eval : ∀ e : ℕ, Encodable.encode (f e) ∈ cf.eval e := fun e => by
    have := congrFun hcf e; rw [this]; exact Part.mem_some _
  obtain ⟨R2, hR2, hR2iff⟩ := hnotP
  let R' : ℕ → ℕ → ℕ → Bool := fun e p b =>
    match Nat.Partrec.Code.evaln p.unpair.1 cf e with
    | some y =>
      match Encodable.decode (α := α) y with
      | some z => R2 z p.unpair.2 b
      | none => false
    | none => false
  have hR' : Primrec fun q : ℕ × ℕ × ℕ => R' q.1 q.2.1 q.2.2 := by
    have hev : Primrec fun q : ℕ × ℕ × ℕ => Nat.Partrec.Code.evaln q.2.1.unpair.1 cf q.1 :=
      Nat.Partrec.Code.primrec_evaln.comp
        (((Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.snd))).pair
          (Primrec.const cf)).pair Primrec.fst)
    have hdec : Primrec fun q : ℕ × ℕ × ℕ =>
        (Nat.Partrec.Code.evaln q.2.1.unpair.1 cf q.1).bind (Encodable.decode (α := α)) :=
      (Primrec.option_casesOn hev (Primrec.const none)
        ((Primrec.decode (α := α)).comp Primrec.snd).to₂).of_eq fun q => by
        cases Nat.Partrec.Code.evaln q.2.1.unpair.1 cf q.1 <;> rfl
    have hres : Primrec fun q : ℕ × ℕ × ℕ =>
        Option.getD ((Option.map (fun z : α => R2 z q.2.1.unpair.2 q.2.2))
          ((Nat.Partrec.Code.evaln q.2.1.unpair.1 cf q.1).bind (Encodable.decode (α := α)))) false := by
      refine Primrec.option_getD.comp (Primrec.option_map hdec ?_) (Primrec.const false)
      exact (hR2.comp (Primrec.snd.pair
        ((Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))).pair
          (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))).to₂
    refine hres.of_eq fun q => ?_
    simp only [R']
    cases Nat.Partrec.Code.evaln q.2.1.unpair.1 cf q.1 with
    | none => rfl
    | some y => cases hdy : Encodable.decode (α := α) y <;> simp [Option.bind, hdy]
  refine not_sigma2_totPred ⟨R', hR', fun e => (hiff' e).trans ((hR2iff (f e)).trans ?_)⟩
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨s, hs⟩ := Nat.Partrec.Code.evaln_complete.mp (hcf_eval e)
    rw [Option.mem_def] at hs
    exact ⟨Nat.pair s a, fun b => by simp [R', Nat.unpair_pair, hs, Encodable.encodek, ha b]⟩
  · rintro ⟨p, hp⟩
    have h0 := hp 0
    simp only [R'] at h0
    cases he : Nat.Partrec.Code.evaln p.unpair.1 cf e with
    | none => simp [he] at h0
    | some y =>
      have hy : y = Encodable.encode (f e) :=
        Part.mem_unique (Nat.Partrec.Code.evaln_sound he) (hcf_eval e)
      subst hy
      refine ⟨p.unpair.2, fun b => ?_⟩
      have hb := hp b
      simpa [R', he, Encodable.encodek] using hb

/-! ## Uniform `Primcodable` coding of `BPat` and `System`, and uniform `Σ⁰₃` upper bound -/

/-- Bijective Gödel numbering of tree patterns:
`leaf ↦ 0`, `var n ↦ 2 * n + 1`, `pair a b ↦ 2 * (⟨a, b⟩ + 1)`. -/
def patCode : BPat → ℕ
  | .leaf => 0
  | .var n => 2 * n + 1
  | .pair a b => 2 * (Nat.pair (patCode a) (patCode b) + 1)

def codePat (n : ℕ) : BPat :=
  if h0 : n = 0 then .leaf
  else if h1 : n % 2 = 1 then .var (n / 2)
  else
    have hk : n / 2 - 1 < n := by omega
    have _ : (n / 2 - 1).unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le _) hk
    have _ : (n / 2 - 1).unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) hk
    .pair (codePat (n / 2 - 1).unpair.1) (codePat (n / 2 - 1).unpair.2)
termination_by n

theorem codePat_patCode : ∀ p : BPat, codePat (patCode p) = p
  | .leaf => by rw [patCode, codePat]; simp
  | .var n => by
      rw [patCode, codePat]
      have h2 : (2 * n + 1) % 2 = 1 := by omega
      have h3 : (2 * n + 1) / 2 = n := by omega
      simp [h2, h3]
  | .pair a b => by
      rw [patCode, codePat]
      have h1 : 2 * (Nat.pair (patCode a) (patCode b) + 1) ≠ 0 := by omega
      have h2 : (2 * (Nat.pair (patCode a) (patCode b) + 1)) % 2 ≠ 1 := by omega
      have h3 : 2 * (Nat.pair (patCode a) (patCode b) + 1) / 2 - 1 = Nat.pair (patCode a) (patCode b) := by omega
      simp only [h1, ↓reduceDIte, h2, h3, Nat.unpair_pair, codePat_patCode a, codePat_patCode b]

theorem patCode_codePat (n : ℕ) : patCode (codePat n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [codePat]
    by_cases h0 : n = 0
    · subst h0; simp [patCode]
    · by_cases h1 : n % 2 = 1
      · simp only [h0, ↓reduceDIte, h1, patCode]; omega
      · simp only [h0, ↓reduceDIte, h1, patCode]
        have hk : n / 2 - 1 < n := by omega
        have hl : (n / 2 - 1).unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le _) hk
        have hr : (n / 2 - 1).unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) hk
        rw [ih _ hl, ih _ hr, Nat.pair_unpair]
        omega

def patEquiv : BPat ≃ ℕ := ⟨patCode, codePat, codePat_patCode, patCode_codePat⟩

instance : Primcodable BPat := Primcodable.ofEquiv ℕ patEquiv

theorem primrec_patCode : Primrec patCode := Primrec.of_equiv (e := patEquiv)
theorem primrec_codePat : Primrec codePat := Primrec.of_equiv_symm (e := patEquiv)

def sysEquiv : System ≃ List (BPat × BPat) × BTree × BTree where
  toFun S := (S.rules, S.out0, S.out1)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv := fun ⟨_, _, _⟩ => rfl

instance : Primcodable System := Primcodable.ofEquiv _ sysEquiv

/-! ### Stack-machine uniform evaluator for pattern matching, substitution, and `System.next` -/

/-- Pattern node count (upper-bounded by `patCode p + 1`). -/
def patSize : BPat → ℕ
  | .leaf => 1
  | .var _ => 1
  | .pair a b => patSize a + patSize b + 1

theorem patSize_le_code_succ : ∀ p : BPat, patSize p ≤ patCode p + 1
  | .leaf => by simp [patSize, patCode]
  | .var n => by simp [patSize, patCode]
  | .pair a b => by
      have ha := patSize_le_code_succ a
      have hb := patSize_le_code_succ b
      have h1 : patCode a ≤ Nat.pair (patCode a) (patCode b) := Nat.left_le_pair _ _
      have h2 : patCode b ≤ Nat.pair (patCode a) (patCode b) := Nat.right_le_pair _ _
      simp only [patSize, patCode]
      omega

/-- Look up a variable in an association list `List (ℕ × BTree)`. -/
def envLookup (env : List (ℕ × BTree)) (v : ℕ) : Option BTree :=
  (env.find? fun p => p.1 == v).map Prod.snd

private theorem primrec_envLookup : Primrec₂ envLookup := by
  let step : (ℕ × List (ℕ × BTree)) × (ℕ × BTree) × Option BTree → Option BTree :=
    fun q => if q.2.1.1 = q.1.1 then some q.2.1.2 else q.2.2
  have hstep : Primrec step :=
    Primrec.ite
      (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)) (Primrec.fst.comp Primrec.fst))
      (Primrec.option_some.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)
  have hrec : Primrec₂ fun (v : ℕ) (env : List (ℕ × BTree)) =>
      env.foldr (fun kv acc => if kv.1 = v then some kv.2 else acc) none := by
    have hfold : Primrec fun q : ℕ × List (ℕ × BTree) =>
        q.2.reverse.foldl (fun acc kv => if kv.1 = q.1 then some kv.2 else acc) none :=
      Primrec.list_foldl (Primrec.list_reverse.comp Primrec.snd) (Primrec.const none)
        (Primrec.ite
          (Primrec.eq.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.fst.comp Primrec.fst))
          (Primrec.option_some.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
          (Primrec.fst.comp Primrec.snd)).to₂
    have hfoldr : Primrec fun q : ℕ × List (ℕ × BTree) =>
        q.2.foldr (fun kv acc => if kv.1 = q.1 then some kv.2 else acc) none :=
      hfold.of_eq fun q => by rw [List.foldl_reverse]
    exact hfoldr.to₂
  refine (hrec.comp Primrec.snd Primrec.fst).of_eq fun p => ?_
  induction p.1 with
  | nil => rfl
  | cons kv tl ih =>
    simp only [List.foldr_cons, envLookup, List.find?]
    by_cases h : kv.1 = p.2
    · simp [h]
    · have hbeq : (kv.1 == p.2) = false := beq_eq_false_iff_ne.mpr h
      simp only [h, ↓reduceIte, hbeq]
      exact ih

/-- One step of the pattern-matching worklist machine. -/
def matchStep : Option (List (BPat × BTree) × List (ℕ × BTree)) →
    Option (List (BPat × BTree) × List (ℕ × BTree))
  | none => none
  | some ([], env) => some ([], env)
  | some ((p, t) :: rest, env) =>
      match p, t with
      | .leaf, .leaf => some (rest, env)
      | .pair a b, .pair t1 t2 => some ((a, t1) :: (b, t2) :: rest, env)
      | .var v, t =>
          match envLookup env v with
          | none => some (rest, (v, t) :: env)
          | some t' => if t' = t then some (rest, env) else none
      | _, _ => none

/-- Match pattern `p` against tree `x`, returning variable bindings iff `p` matches `x`. -/
def matchPat (p : BPat) (x : BTree) : Option (List (ℕ × BTree)) :=
  match matchStep^[patCode p + 1] (some ([(p, x)], [])) with
  | some ([], env) => some env
  | _ => none

private theorem matchStep_mono_one {stk stk' : List (BPat × BTree)} {env env' : List (ℕ × BTree)}
    (h : matchStep (some (stk, env)) = some (stk', env')) :
    ∀ v t, envLookup env v = some t → envLookup env' v = some t := by
  cases stk with
  | nil => simp only [matchStep, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; exact fun _ _ h => h
  | cons pt rest =>
    rcases pt with ⟨p, u⟩
    cases p with
    | leaf =>
      cases u with
      | pair _ _ => simp [matchStep] at h
      | leaf =>
        simp only [matchStep, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩; exact fun _ _ h => h
    | pair a b =>
      cases u with
      | leaf => simp [matchStep] at h
      | pair t1 t2 =>
        simp only [matchStep, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩; exact fun _ _ h => h
    | var m =>
      simp only [matchStep] at h
      cases hl : envLookup env m with
      | none =>
        simp only [hl, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩
        intro v t hvt
        simp only [envLookup, List.find?]
        by_cases hmv : m = v
        · subst hmv; rw [hl] at hvt; cases hvt
        · have hbeq : (m == v) = false := beq_eq_false_iff_ne.mpr hmv
          simp only [hbeq]; exact hvt
      | some t' =>
        simp only [hl] at h
        by_cases ht : t' = u
        · simp only [ht, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩; exact fun _ _ h => h
        · simp only [ht, ↓reduceIte] at h; cases h

private theorem matchStep_mono :
    ∀ (k : ℕ) {stk stk' : List (BPat × BTree)} {env env' : List (ℕ × BTree)},
      matchStep^[k] (some (stk, env)) = some (stk', env') →
      ∀ v t, envLookup env v = some t → envLookup env' v = some t := by
  intro k
  induction k with
  | zero =>
    intro _ _ _ _ h
    simp only [Function.iterate_zero_apply, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩; exact fun _ _ h => h
  | succ k ih =>
    intro stk stk' env env' h
    rw [Function.iterate_succ_apply] at h
    cases hm : matchStep (some (stk, env)) with
    | none =>
      rw [hm, System.iterate_fixed (show matchStep none = none from rfl)] at h
      cases h
    | some st =>
      rw [hm] at h
      exact fun v t hvt => ih h v t (matchStep_mono_one hm v t hvt)

private theorem matchStep_run (p : BPat) (x : BTree) :
    ∀ (rest : List (BPat × BTree)) (env : List (ℕ × BTree)) (θ : ℕ → BTree),
      (∀ v t, envLookup env v = some t → θ v = t) →
      p.subst θ = x →
        ∃ env', matchStep^[patSize p] (some ((p, x) :: rest, env)) = some (rest, env') ∧
          (∀ v t, envLookup env' v = some t → θ v = t) ∧
          (∀ v, p.occurs v = true → envLookup env' v = some (θ v)) := by
  induction p generalizing x with
  | leaf =>
    intro rest env θ henv hp
    cases x with
    | pair _ _ => cases hp
    | leaf =>
      exact ⟨env, rfl, henv, fun v hv => by simp [BPat.occurs] at hv⟩
  | var m =>
    intro rest env θ henv hp
    simp only [BPat.subst] at hp
    subst hp
    cases hl : envLookup env m with
    | none =>
      refine ⟨(m, θ m) :: env, by simp [patSize, matchStep, hl], ?_, ?_⟩
      · intro v t hvt
        simp only [envLookup, List.find?] at hvt
        by_cases hmv : m = v
        · subst hmv; simp at hvt; exact hvt
        · have hbeq : (m == v) = false := beq_eq_false_iff_ne.mpr hmv
          simp only [hbeq] at hvt
          exact henv v t hvt
      · intro v hv
        simp only [BPat.occurs, beq_iff_eq] at hv
        subst hv
        simp [envLookup, List.find?]
    | some t' =>
      have ht' : θ m = t' := henv m t' hl
      refine ⟨env, by simp [patSize, matchStep, hl, ht'], henv, ?_⟩
      intro v hv
      simp only [BPat.occurs, beq_iff_eq] at hv
      subst hv
      rw [hl, ht']
  | pair a b iha ihb =>
    intro rest env θ henv hp
    cases x with
    | leaf => cases hp
    | pair t1 t2 =>
      simp only [BPat.subst, BTree.pair.injEq] at hp
      obtain ⟨env1, hrun1, henv1, hocc1⟩ := iha t1 ((b, t2) :: rest) env θ henv hp.1
      obtain ⟨env2, hrun2, henv2, hocc2⟩ := ihb t2 rest env1 θ henv1 hp.2
      refine ⟨env2, ?_, henv2, ?_⟩
      · have hsz : patSize (.pair a b) = patSize b + patSize a + 1 := by simp [patSize]; omega
        rw [hsz, Function.iterate_succ_apply, show matchStep (some ((.pair a b, .pair t1 t2) :: rest, env)) =
          some ((a, t1) :: (b, t2) :: rest, env) from rfl,
          Function.iterate_add_apply, hrun1, hrun2]
      · intro v hv
        simp only [BPat.occurs, Bool.or_eq_true] at hv
        rcases hv with ha | hb
        · exact matchStep_mono (patSize b) hrun2 v (θ v) (hocc1 v ha)
        · exact hocc2 v hb

private theorem matchStep_sound_aux :
    ∀ (k : ℕ) (stk : List (BPat × BTree)) (env env' : List (ℕ × BTree)),
      matchStep^[k] (some (stk, env)) = some ([], env') →
      ∀ p t, (p, t) ∈ stk → p.subst (fun v => (envLookup env' v).getD .leaf) = t := by
  intro k
  induction k with
  | zero =>
    intro stk env env' h
    simp only [Function.iterate_zero_apply, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact fun _ _ h => by cases h
  | succ k ih =>
    intro stk env env' h
    rw [Function.iterate_succ_apply] at h
    cases stk with
    | nil => exact fun _ _ hmem => by cases hmem
    | cons pt rest =>
      rcases pt with ⟨p, t⟩
      cases p with
      | leaf =>
        cases t with
        | pair _ _ =>
          simp only [matchStep] at h
          rw [System.iterate_fixed (show matchStep none = none from rfl)] at h; cases h
        | leaf =>
          simp only [matchStep] at h
          have hrest := ih rest env env' h
          intro q u hmem
          rcases List.mem_cons.mp hmem with hq | hq
          · cases hq; rfl
          · exact hrest q u hq
      | var v =>
        simp only [matchStep] at h
        cases hl : envLookup env v with
        | none =>
          simp only [hl] at h
          have hrest := ih rest ((v, t) :: env) env' h
          have hv : envLookup env' v = some t :=
            matchStep_mono k h v t (by simp [envLookup, List.find?])
          intro q u hmem
          rcases List.mem_cons.mp hmem with hq | hq
          · cases hq; simp [BPat.subst, hv]
          · exact hrest q u hq
        | some t' =>
          simp only [hl] at h
          by_cases ht : t' = t
          · subst ht
            simp only [↓reduceIte] at h
            have hrest := ih rest env env' h
            have hv : envLookup env' v = some t' := matchStep_mono k h v t' hl
            intro q u hmem
            rcases List.mem_cons.mp hmem with hq | hq
            · cases hq; simp [BPat.subst, hv]
            · exact hrest q u hq
          · simp only [ht, ↓reduceIte] at h
            rw [System.iterate_fixed (show matchStep none = none from rfl)] at h; cases h
      | pair a b =>
        cases t with
        | leaf =>
          simp only [matchStep] at h
          rw [System.iterate_fixed (show matchStep none = none from rfl)] at h; cases h
        | pair t1 t2 =>
          simp only [matchStep] at h
          have hrest := ih ((a, t1) :: (b, t2) :: rest) env env' h
          intro q u hmem
          rcases List.mem_cons.mp hmem with hq | hq
          · cases hq
            have ha := hrest a t1 List.mem_cons_self
            have hb := hrest b t2 (List.mem_cons_of_mem _ List.mem_cons_self)
            simp [BPat.subst, ha, hb]
          · exact hrest q u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq))

theorem matchPat_spec (p : BPat) (x : BTree) :
    (∀ env, matchPat p x = some env →
      p.subst (fun v => (envLookup env v).getD .leaf) = x ∧
      ∀ v, p.occurs v = true → (envLookup env v).getD .leaf = read p x v) ∧
    (matchPat p x = none → p.subst (read p x) ≠ x) := by
  constructor
  · intro env h
    unfold matchPat at h
    cases hm : matchStep^[patCode p + 1] (some ([(p, x)], [])) with
    | none => simp [hm] at h
    | some st =>
      rcases st with ⟨stk, env0⟩
      cases stk with
      | cons _ _ => simp [hm] at h
      | nil =>
        simp only [hm, Option.some.injEq] at h
        subst env0
        have hsubst := matchStep_sound_aux (patCode p + 1) [(p, x)] [] env hm p x List.mem_cons_self
        refine ⟨hsubst, fun v hv => ?_⟩
        rw [← hsubst, read_subst p _ v hv]
  · intro hnone hmatch
    obtain ⟨env', hrun, _, _⟩ := matchStep_run p x [] [] (read p x) (fun _ _ h => by simp [envLookup] at h) hmatch
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' (patSize_le_code_succ p)
    have hfull : matchStep^[patCode p + 1] (some ([(p, x)], [])) = some ([], env') := by
      rw [hd, Function.iterate_add_apply, hrun,
        System.iterate_fixed (show matchStep (some ([], env')) = some ([], env') from rfl)]
    unfold matchPat at hnone
    rw [hfull] at hnone
    cases hnone

/-- Post-order stack step for uniform pattern substitution (`some p` = eval `p`, `none` = build pair). -/
def substStep (env : List (ℕ × BTree)) :
    List (Option BPat) × List BTree → List (Option BPat) × List BTree
  | ([], vs) => ([], vs)
  | (some .leaf :: cs, vs) => (cs, .leaf :: vs)
  | (some (.var v) :: cs, vs) => (cs, (envLookup env v).getD .leaf :: vs)
  | (some (.pair a b) :: cs, vs) => (some a :: some b :: none :: cs, vs)
  | (none :: cs, v2 :: v1 :: vs) => (cs, .pair v1 v2 :: vs)
  | (none :: cs, vs) => (cs, vs)

/-- Exact step count of `substStep` on a pattern `q`. -/
def substSteps : BPat → ℕ
  | .leaf => 1
  | .var _ => 1
  | .pair a b => substSteps a + substSteps b + 2

private theorem substSteps_le_two_size : ∀ q : BPat, substSteps q ≤ 2 * patSize q
  | .leaf => by simp [substSteps, patSize]
  | .var _ => by simp [substSteps, patSize]
  | .pair a b => by
      have ha := substSteps_le_two_size a
      have hb := substSteps_le_two_size b
      simp only [substSteps, patSize]; omega

/-- Uniform pattern substitution under `env`. -/
def substPat (env : List (ℕ × BTree)) (q : BPat) : BTree :=
  ((substStep env)^[2 * patCode q + 2] ([some q], [])).2.getD 0 .leaf

private theorem substStep_run (env : List (ℕ × BTree)) (q : BPat) :
    ∀ (cs : List (Option BPat)) (vs : List BTree),
      (substStep env)^[substSteps q] (some q :: cs, vs) =
        (cs, q.subst (fun v => (envLookup env v).getD .leaf) :: vs) := by
  induction q with
  | leaf => intro cs vs; rfl
  | var v => intro cs vs; rfl
  | pair a b iha ihb =>
    intro cs vs
    have hsz : substSteps (.pair a b) = 1 + substSteps b + substSteps a + 1 := by
      simp only [substSteps]; omega
    rw [hsz, Function.iterate_succ_apply,
      show substStep env (some (.pair a b) :: cs, vs) = (some a :: some b :: none :: cs, vs) from rfl,
      Function.iterate_add_apply, iha, Function.iterate_add_apply, ihb]
    rfl

theorem substPat_eq (env : List (ℕ × BTree)) (q : BPat) :
    substPat env q = q.subst (fun v => (envLookup env v).getD .leaf) := by
  unfold substPat
  have hle : substSteps q ≤ 2 * patCode q + 2 := by
    have h1 := substSteps_le_two_size q
    have h2 := patSize_le_code_succ q
    omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hle
  rw [hd, Function.iterate_add_apply, substStep_run env q [] [],
    System.iterate_fixed (show substStep env ([], [q.subst _]) = ([], [q.subst _]) from rfl)]
  rfl

/-- Uniform primitive-recursive rule firing (identical to `System.fire`, using `matchPat` and `substPat`). -/
def evalFire (rs : List (BPat × BPat)) (x : BTree) : BTree :=
  rs.foldr (fun r acc =>
    match matchPat r.1 x with
    | some env => substPat env r.2
    | none => acc) x

private theorem matchStep_keys_one {stk stk' : List (BPat × BTree)} {e0 e1 : List (ℕ × BTree)}
    (h : matchStep (some (stk, e0)) = some (stk', e1)) :
    (∀ kv ∈ e1, kv ∈ e0 ∨ ∃ pt ∈ stk, pt.1.occurs kv.1 = true) ∧
    (∀ pt' ∈ stk', ∀ w, pt'.1.occurs w = true → ∃ pt ∈ stk, pt.1.occurs w = true) := by
  cases stk with
  | nil =>
    simp only [matchStep, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨fun _ hm => Or.inl hm, fun _ hm => by cases hm⟩
  | cons pt rest =>
    rcases pt with ⟨p, t⟩
    cases p with
    | leaf =>
      cases t with
      | pair _ _ => simp [matchStep] at h
      | leaf =>
        simp only [matchStep, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨fun _ hm => Or.inl hm, fun q hq w hw => ⟨q, List.mem_cons_of_mem _ hq, hw⟩⟩
    | var m =>
      simp only [matchStep] at h
      cases hl : envLookup e0 m with
      | none =>
        simp only [hl, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨fun kv hkv => ?_, fun q hq w hw => ⟨q, List.mem_cons_of_mem _ hq, hw⟩⟩
        rcases List.mem_cons.mp hkv with rfl | hmem
        · exact Or.inr ⟨(.var m, t), List.mem_cons_self, by simp [BPat.occurs]⟩
        · exact Or.inl hmem
      | some t' =>
        simp only [hl] at h
        by_cases ht : t' = t
        · simp only [ht, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact ⟨fun _ hm => Or.inl hm, fun q hq w hw => ⟨q, List.mem_cons_of_mem _ hq, hw⟩⟩
        · simp only [ht, ↓reduceIte] at h; cases h
    | pair a b =>
      cases t with
      | leaf => simp [matchStep] at h
      | pair t1 t2 =>
        simp only [matchStep, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨fun _ hm => Or.inl hm, fun q hq w hw => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨(.pair a b, .pair t1 t2), List.mem_cons_self, by simp [BPat.occurs, hw]⟩
        · rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨(.pair a b, .pair t1 t2), List.mem_cons_self, by simp [BPat.occurs, hw]⟩
          · exact ⟨q, List.mem_cons_of_mem _ hq, hw⟩

private theorem matchStep_keys :
    ∀ (k : ℕ) {stk stk' : List (BPat × BTree)} {e0 e1 : List (ℕ × BTree)},
      matchStep^[k] (some (stk, e0)) = some (stk', e1) →
      ∀ kv ∈ e1, kv ∈ e0 ∨ ∃ pt ∈ stk, pt.1.occurs kv.1 = true := by
  intro k
  induction k with
  | zero =>
    intro _ _ _ _ h kv hkv
    simp only [Function.iterate_zero_apply, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩; exact Or.inl hkv
  | succ k ih =>
    intro stk stk' e0 e1 h kv hkv
    rw [Function.iterate_succ_apply] at h
    cases hm : matchStep (some (stk, e0)) with
    | none =>
      rw [hm, System.iterate_fixed (show matchStep none = none from rfl)] at h; cases h
    | some st =>
      rw [hm] at h
      have ⟨hk1, hk2⟩ := matchStep_keys_one hm
      rcases ih h kv hkv with hmid | ⟨q, hq, hqw⟩
      · exact hk1 kv hmid
      · exact Or.inr (hk2 q hq kv.1 hqw)

theorem evalFire_eq_fire (rs : List (BPat × BPat)) (x : BTree) :
    evalFire rs x = System.fire rs x := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [evalFire, List.foldr_cons, System.fire]
    cases hm : matchPat r.1 x with
    | none =>
      have hne := (matchPat_spec r.1 x).2 hm
      simp only [hne, ↓reduceIte]
      exact ih
    | some env =>
      have ⟨hsub, hocc⟩ := (matchPat_spec r.1 x).1 env hm
      have hmatch : r.1.subst (read r.1 x) = x :=
        (BPat.subst_congr _ _ r.1 fun v hv => (hocc v hv).symm).trans hsub
      simp only [hmatch, ↓reduceIte, substPat_eq]
      refine BPat.subst_congr _ _ r.2 fun v _ => ?_
      by_cases hv : r.1.occurs v = true
      · exact hocc v hv
      · have hread_aux : ∀ (p : BPat) (y : BTree), p.occurs v = false → read p y v = .leaf := by
          intro p
          induction p with
          | leaf => intro _ _; rfl
          | var m =>
            intro y hocc_m
            have hne : m ≠ v := fun h => by subst h; simp [BPat.occurs] at hocc_m
            have hne' : v ≠ m := fun h => hne h.symm
            simp [read, hne']
          | pair a b iha ihb =>
            intro y hocc_ab
            simp only [BPat.occurs, Bool.or_eq_false_iff] at hocc_ab
            simp only [read, hocc_ab.1, Bool.false_eq_true, ↓reduceIte]
            exact ihb (right y) hocc_ab.2
        have hread : read r.1 x v = .leaf :=
          hread_aux r.1 x (Bool.eq_false_iff.mpr hv)
        have hnot_in : envLookup env v = none := by
          unfold matchPat at hm
          cases hrun : matchStep^[patCode r.1 + 1] (some ([(r.1, x)], [])) with
          | none => simp [hrun] at hm
          | some st =>
            rcases st with ⟨stk, env0⟩
            cases stk with
            | cons _ _ => simp [hrun] at hm
            | nil =>
              simp only [hrun, Option.some.injEq] at hm
              subst env0
              cases hlook : envLookup env v with
              | none => rfl
              | some t =>
                unfold envLookup at hlook
                cases hf : env.find? (fun p => p.1 == v) with
                | none => simp [hf] at hlook
                | some kv =>
                  have hmem := List.mem_of_find?_eq_some hf
                  have hfs := List.find?_some hf
                  have heq : kv.1 = v := beq_iff_eq.mp (by simpa using hfs)
                  rcases matchStep_keys (patCode r.1 + 1) hrun kv hmem with hnil | ⟨pt, hpt, hocc_kv⟩
                  · cases hnil
                  · simp only [List.mem_singleton] at hpt
                    subst hpt
                    rw [heq] at hocc_kv
                    exact absurd hocc_kv hv
        rw [hnot_in, hread]; rfl

private theorem primrec_matchStep : Primrec matchStep := by
  let patCase : BPat → BTree → List (BPat × BTree) → List (ℕ × BTree) →
      Option (List (BPat × BTree) × List (ℕ × BTree)) := fun p t rest env =>
    if patCode p = 0 then
      if treeCode t = 0 then some (rest, env) else none
    else if patCode p % 2 = 1 then
      match envLookup env (patCode p / 2) with
      | none => some (rest, (patCode p / 2, t) :: env)
      | some t' => if t' = t then some (rest, env) else none
    else
      if treeCode t = 0 then none
      else some ((codePat (patCode p / 2 - 1).unpair.1, left t) ::
                 (codePat (patCode p / 2 - 1).unpair.2, right t) :: rest, env)
  have hpatCase : Primrec fun q : (BPat × BTree) × List (BPat × BTree) × List (ℕ × BTree) =>
      patCase q.1.1 q.1.2 q.2.1 q.2.2 := by
    let Q := (BPat × BTree) × List (BPat × BTree) × List (ℕ × BTree)
    have hp : Primrec fun q : Q => patCode q.1.1 := primrec_patCode.comp (Primrec.fst.comp Primrec.fst)
    have ht : Primrec fun q : Q => q.1.2 := Primrec.snd.comp Primrec.fst
    have hrest : Primrec fun q : Q => q.2.1 := Primrec.fst.comp Primrec.snd
    have henv : Primrec fun q : Q => q.2.2 := Primrec.snd.comp Primrec.snd
    have hdiv : Primrec fun q : Q => patCode q.1.1 / 2 := Primrec.nat_div.comp hp (Primrec.const 2)
    have hvarBranch : Primrec fun q : Q =>
        match envLookup q.2.2 (patCode q.1.1 / 2) with
        | none => some (q.2.1, (patCode q.1.1 / 2, q.1.2) :: q.2.2)
        | some t' => if t' = q.1.2 then some (q.2.1, q.2.2) else none := by
      have h1 : Primrec fun q : Q =>
          Option.casesOn (motive := fun _ => Option (List (BPat × BTree) × List (ℕ × BTree)))
            (envLookup q.2.2 (patCode q.1.1 / 2))
            (some (q.2.1, (patCode q.1.1 / 2, q.1.2) :: q.2.2))
            (fun t' => if t' = q.1.2 then some (q.2.1, q.2.2) else none) :=
        Primrec.option_casesOn (primrec_envLookup.comp henv hdiv)
          (Primrec.option_some.comp (hrest.pair (Primrec.list_cons.comp (hdiv.pair ht) henv)))
          (Primrec.ite (Primrec.eq.comp Primrec.snd (ht.comp Primrec.fst))
            (Primrec.option_some.comp ((hrest.comp Primrec.fst).pair (henv.comp Primrec.fst)))
            (Primrec.const (none : Option (List (BPat × BTree) × List (ℕ × BTree))))).to₂
      exact h1.of_eq fun q => by cases envLookup q.2.2 (patCode q.1.1 / 2) <;> rfl
    have hsub1 : Primrec fun q : Q => codePat (patCode q.1.1 / 2 - 1).unpair.1 :=
      primrec_codePat.comp (Primrec.fst.comp (Primrec.unpair.comp (Primrec.nat_sub.comp hdiv (Primrec.const 1))))
    have hsub2 : Primrec fun q : Q => codePat (patCode q.1.1 / 2 - 1).unpair.2 :=
      primrec_codePat.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.nat_sub.comp hdiv (Primrec.const 1))))
    have hpairBranch : Primrec fun q : Q =>
        if treeCode q.1.2 = 0 then none
        else some ((codePat (patCode q.1.1 / 2 - 1).unpair.1, left q.1.2) ::
                   (codePat (patCode q.1.1 / 2 - 1).unpair.2, right q.1.2) :: q.2.1, q.2.2) :=
      Primrec.ite (Primrec.eq.comp (primrec_treeCode.comp ht) (Primrec.const 0)) (Primrec.const none)
        (Primrec.option_some.comp
          ((Primrec.list_cons.comp (hsub1.pair (primrec_left.comp ht))
            (Primrec.list_cons.comp (hsub2.pair (primrec_right.comp ht)) hrest)).pair henv))
    exact Primrec.ite (Primrec.eq.comp hp (Primrec.const 0))
      (Primrec.ite (Primrec.eq.comp (primrec_treeCode.comp ht) (Primrec.const 0))
        (Primrec.option_some.comp (hrest.pair henv)) (Primrec.const none))
      (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp hp (Primrec.const 2)) (Primrec.const 1))
        hvarBranch hpairBranch)
  have hcons : Primrec₂ fun (a : Option (List (BPat × BTree) × List (ℕ × BTree)) ×
        (List (BPat × BTree) × List (ℕ × BTree))) (b : (BPat × BTree) × List (BPat × BTree)) =>
      patCase b.1.1 b.1.2 b.2 a.2.2 :=
    (hpatCase.comp ((Primrec.fst.comp Primrec.snd).pair
      ((Primrec.snd.comp Primrec.snd).pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))).to₂
  have hsome : Primrec₂ fun (_ : Option (List (BPat × BTree) × List (ℕ × BTree)))
      (se : List (BPat × BTree) × List (ℕ × BTree)) =>
      List.casesOn (motive := fun _ => Option (List (BPat × BTree) × List (ℕ × BTree)))
        se.1 (some se) (fun pt rest => patCase pt.1 pt.2 rest se.2) :=
    (Primrec.list_casesOn (Primrec.fst.comp Primrec.snd) (Primrec.option_some.comp Primrec.snd) hcons).to₂
  refine (Primrec.option_casesOn Primrec.id
      (Primrec.const (none : Option (List (BPat × BTree) × List (ℕ × BTree)))) hsome).of_eq fun st => ?_
  · cases st with
    | none => rfl
    | some se =>
      rcases se with ⟨stk, env⟩
      cases stk with
      | nil => rfl
      | cons pt rest =>
        rcases pt with ⟨p, t⟩
        show patCase p t rest env = matchStep (some ((p, t) :: rest, env))
        cases p with
        | leaf =>
          cases t <;> simp [patCase, patCode, treeCode, matchStep]
        | var v =>
          have h2 : (2 * v + 1) % 2 = 1 := by omega
          have h3 : (2 * v + 1) / 2 = v := by omega
          simp [patCase, patCode, h2, h3, matchStep]
        | pair a b =>
          have h1 : 2 * (Nat.pair (patCode a) (patCode b) + 1) ≠ 0 := by omega
          cases t with
          | leaf => simp [patCase, patCode, treeCode, h1, matchStep]
          | pair t1 t2 =>
            simp [patCase, patCode, treeCode, h1, Nat.unpair_pair,
              codePat_patCode, left, right, matchStep]

private theorem primrec_matchPat : Primrec₂ matchPat := by
  have hiter : Primrec fun q : BPat × BTree =>
      matchStep^[patCode q.1 + 1] (some ([(q.1, q.2)], [])) :=
    Primrec.nat_iterate (Primrec.succ.comp (primrec_patCode.comp Primrec.fst))
      (Primrec.option_some.comp
        ((Primrec.list_cons.comp (Primrec.fst.pair Primrec.snd) (Primrec.const [])).pair (Primrec.const [])))
      (primrec_matchStep.comp Primrec.snd).to₂
  have hsome : Primrec₂ fun (_ : BPat × BTree) (se : List (BPat × BTree) × List (ℕ × BTree)) =>
      List.casesOn (motive := fun _ => Option (List (ℕ × BTree)))
        se.1 (some se.2) (fun _ _ => (none : Option (List (ℕ × BTree)))) :=
    (Primrec.list_casesOn (Primrec.fst.comp Primrec.snd)
      (Primrec.option_some.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.const (none : Option (List (ℕ × BTree)))).to₂).to₂
  have hres : Primrec fun q : BPat × BTree => matchPat q.1 q.2 := by
    refine (Primrec.option_casesOn hiter (Primrec.const (none : Option (List (ℕ × BTree)))) hsome).of_eq fun q => ?_
    unfold matchPat
    cases matchStep^[patCode q.1 + 1] (some ([(q.1, q.2)], [])) with
    | none => rfl
    | some st =>
      rcases st with ⟨stk, env⟩
      cases stk <;> rfl
  exact hres.to₂

private theorem primrec_substStep :
    Primrec₂ fun (env : List (ℕ × BTree)) (st : List (Option BPat) × List BTree) => substStep env st := by
  let patCase : List (ℕ × BTree) → BPat → List (Option BPat) → List BTree →
      List (Option BPat) × List BTree := fun env p cs vs =>
    if patCode p = 0 then (cs, .leaf :: vs)
    else if patCode p % 2 = 1 then (cs, (envLookup env (patCode p / 2)).getD .leaf :: vs)
    else (some (codePat (patCode p / 2 - 1).unpair.1) ::
          some (codePat (patCode p / 2 - 1).unpair.2) :: none :: cs, vs)
  have hpatCase : Primrec fun q : List (ℕ × BTree) × BPat × List (Option BPat) × List BTree =>
      patCase q.1 q.2.1 q.2.2.1 q.2.2.2 := by
    let Q := List (ℕ × BTree) × BPat × List (Option BPat) × List BTree
    have henv : Primrec fun q : Q => q.1 := Primrec.fst
    have hp : Primrec fun q : Q => patCode q.2.1 := primrec_patCode.comp (Primrec.fst.comp Primrec.snd)
    have hcs : Primrec fun q : Q => q.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have hvs : Primrec fun q : Q => q.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
    have hdiv : Primrec fun q : Q => patCode q.2.1 / 2 := Primrec.nat_div.comp hp (Primrec.const 2)
    have hsub1 : Primrec fun q : Q => codePat (patCode q.2.1 / 2 - 1).unpair.1 :=
      primrec_codePat.comp (Primrec.fst.comp (Primrec.unpair.comp (Primrec.nat_sub.comp hdiv (Primrec.const 1))))
    have hsub2 : Primrec fun q : Q => codePat (patCode q.2.1 / 2 - 1).unpair.2 :=
      primrec_codePat.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.nat_sub.comp hdiv (Primrec.const 1))))
    exact Primrec.ite (Primrec.eq.comp hp (Primrec.const 0))
      (hcs.pair (Primrec.list_cons.comp (Primrec.const BTree.leaf) hvs))
      (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp hp (Primrec.const 2)) (Primrec.const 1))
        (hcs.pair (Primrec.list_cons.comp
          (Primrec.option_getD.comp (primrec_envLookup.comp henv hdiv) (Primrec.const BTree.leaf)) hvs))
        ((Primrec.list_cons.comp (Primrec.option_some.comp hsub1)
          (Primrec.list_cons.comp (Primrec.option_some.comp hsub2)
            (Primrec.list_cons.comp (Primrec.const (none : Option BPat)) hcs))).pair hvs))
  have hinr : Primrec fun q : List (Option BPat) × List BTree =>
      match q.2 with
      | v2 :: v1 :: vs => (q.1, BTree.pair v1 v2 :: vs)
      | vs => (q.1, vs) := by
    have hcons2 : Primrec₂ fun (a : (List (Option BPat) × List BTree) × (BTree × List BTree))
        (b : BTree × List BTree) => (a.1.1, BTree.pair b.1 a.2.1 :: b.2) :=
      ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
        (Primrec.list_cons.comp
          (primrec_pair.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
          (Primrec.snd.comp Primrec.snd))).to₂
    have hcons1 : Primrec₂ fun (q : List (Option BPat) × List BTree) (b : BTree × List BTree) =>
        List.casesOn (motive := fun _ => List (Option BPat) × List BTree)
          b.2 (q.1, b.1 :: b.2) (fun v1 vs => (q.1, BTree.pair v1 b.1 :: vs)) := by
      have h1 : Primrec fun a : (List (Option BPat) × List BTree) × (BTree × List BTree) =>
          List.casesOn (motive := fun _ => List (Option BPat) × List BTree)
            a.2.2 (a.1.1, a.2.1 :: a.2.2) (fun v1 vs => (a.1.1, BTree.pair v1 a.2.1 :: vs)) :=
        Primrec.list_casesOn (Primrec.snd.comp Primrec.snd)
          ((Primrec.fst.comp Primrec.fst).pair
            (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))
          hcons2
      exact h1.to₂
    refine (Primrec.list_casesOn Primrec.snd (Primrec.fst.pair (Primrec.const [])) hcons1).of_eq fun q => ?_
    cases q.2 with
    | nil => rfl
    | cons v2 t => cases t <;> rfl
  have hmain : Primrec fun q : List (ℕ × BTree) × (List (Option BPat) × List BTree) => substStep q.1 q.2 := by
    have hopt_some : Primrec₂ fun (a : (List (ℕ × BTree) × (List (Option BPat) × List BTree)) ×
          (Option BPat × List (Option BPat))) (p : BPat) =>
        patCase a.1.1 p a.2.2 a.1.2.2 :=
      (hpatCase.comp ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
        (Primrec.snd.pair ((Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).pair
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))))).to₂
    have hcons : Primrec₂ fun (q : List (ℕ × BTree) × (List (Option BPat) × List BTree))
        (b : Option BPat × List (Option BPat)) =>
        Option.casesOn (motive := fun _ => List (Option BPat) × List BTree) b.1
          (match q.2.2 with | v2 :: v1 :: vs => (b.2, BTree.pair v1 v2 :: vs) | vs => (b.2, vs))
          (fun p => patCase q.1 p b.2 q.2.2) :=
      (Primrec.option_casesOn (Primrec.fst.comp Primrec.snd)
        (hinr.comp ((Primrec.snd.comp Primrec.snd).pair
          (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
        hopt_some).to₂
    refine (Primrec.list_casesOn (Primrec.fst.comp Primrec.snd) Primrec.snd hcons).of_eq fun q => ?_
    rcases q with ⟨env, cs, vs⟩
    cases cs with
    | nil => rfl
    | cons c cs' =>
      cases c with
      | none =>
        cases vs with
        | nil => rfl
        | cons v2 t => cases t <;> rfl
      | some p =>
        show patCase env p cs' vs = substStep env (some p :: cs', vs)
        cases p with
        | leaf => simp [patCase, patCode, substStep]
        | var v =>
          have h2 : (2 * v + 1) % 2 = 1 := by omega
          have h3 : (2 * v + 1) / 2 = v := by omega
          simp [patCase, patCode, h2, h3, substStep]
        | pair a b =>
          have h1 : 2 * (Nat.pair (patCode a) (patCode b) + 1) ≠ 0 := by omega
          simp [patCase, patCode, h1, Nat.unpair_pair, codePat_patCode, substStep]
  exact hmain.to₂

private theorem primrec_substPat : Primrec₂ substPat := by
  have hiter : Primrec fun q : List (ℕ × BTree) × BPat =>
      (substStep q.1)^[2 * patCode q.2 + 2] ([some q.2], []) :=
    Primrec.nat_iterate
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (primrec_patCode.comp Primrec.snd))
        (Primrec.const 2))
      ((Primrec.list_cons.comp (Primrec.option_some.comp Primrec.snd) (Primrec.const [])).pair (Primrec.const []))
      (primrec_substStep.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  exact ((Primrec.list_getD BTree.leaf).comp (Primrec.snd.comp hiter) (Primrec.const 0)).to₂

/-- **Uniform primitive recursiveness of `System.next`** across all coded `System`s. -/
theorem primrec_system_next_uniform : Primrec₂ fun (S : System) (x : BTree) => S.next x := by
  have hfire : Primrec₂ evalFire := by
    have hfold : Primrec fun q : List (BPat × BPat) × BTree =>
        q.1.reverse.foldl (fun acc r =>
          match matchPat r.1 q.2 with
          | some env => substPat env r.2
          | none => acc) q.2 := by
      have hstep : Primrec₂ fun (q : List (BPat × BPat) × BTree) (p : BTree × (BPat × BPat)) =>
          match matchPat p.2.1 q.2 with
          | some env => substPat env p.2.2
          | none => p.1 := by
        have h1 : Primrec fun z : (List (BPat × BPat) × BTree) × (BTree × (BPat × BPat)) =>
            match matchPat z.2.2.1 z.1.2 with
            | some env => substPat env z.2.2.2
            | none => z.2.1 :=
          (Primrec.option_casesOn
            (primrec_matchPat.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.snd.comp Primrec.fst))
            (Primrec.fst.comp Primrec.snd)
            (primrec_substPat.comp Primrec.snd
              (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))).to₂).of_eq fun z => by
            cases matchPat z.2.2.1 z.1.2 <;> rfl
        exact h1.to₂
      exact Primrec.list_foldl (Primrec.list_reverse.comp Primrec.fst) Primrec.snd hstep
    have hev : Primrec fun q : List (BPat × BPat) × BTree => evalFire q.1 q.2 :=
      hfold.of_eq fun q => by rw [List.foldl_reverse]; rfl
    exact hev.to₂
  have hrules : Primrec fun S : System => S.rules :=
    Primrec.fst.comp (Primrec.of_equiv (e := sysEquiv))
  exact (hfire.comp (hrules.comp Primrec.fst) Primrec.snd).of_eq fun p =>
    evalFire_eq_fire p.1.rules p.2

/-- **Uniform primitive recursiveness of `n`-step execution `S.next^[n] x`** in `(S, n, x)`. -/
theorem primrec_system_iter_uniform :
    Primrec fun q : System × ℕ × BTree => q.1.next^[q.2.1] q.2.2 :=
  Primrec.nat_iterate (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
    (primrec_system_next_uniform.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂

/-! ## Uniform `Σ⁰₃` Upper Bound for `Separable` on Coded Clocked Systems -/

/-- Primitive-recursive stage witness for `Separable S`:
`a` codes a candidate total evaluator; `b = ⟨treeCode x, n⟩` ranges over trees and run lengths;
`c = ⟨k, v⟩` witnesses bounded evaluation `evaln k (ofNat Code a) (treeCode x) = some v`
consistent with `S.next^[n] x`. -/
def systemSepStage (S : System) (a b c : ℕ) : Bool :=
  let x := codeTree b.unpair.1
  let n := b.unpair.2
  let k := c.unpair.1
  let v := c.unpair.2
  let y := S.next^[n] x
  match Nat.Partrec.Code.evaln k (Denumerable.ofNat Nat.Partrec.Code a) b.unpair.1 with
  | some v' =>
      decide (v' = v) && (decide (y ≠ S.out0) || decide (v ≠ 0)) &&
        (decide (y ≠ S.out1) || decide (v = 0))
  | none => false

theorem primrec_systemSepStage :
    Primrec fun p : (System × ℕ) × (ℕ × ℕ) => systemSepStage p.1.1 p.1.2 p.2.1 p.2.2 := by
  let P := (System × ℕ) × (ℕ × ℕ)
  have hS : Primrec fun p : P => p.1.1 := Primrec.fst.comp Primrec.fst
  have ha : Primrec fun p : P => p.1.2 := Primrec.snd.comp Primrec.fst
  have hxCode : Primrec fun p : P => p.2.1.unpair.1 := Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.snd))
  have hn : Primrec fun p : P => p.2.1.unpair.2 := Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.snd))
  have hk : Primrec fun p : P => p.2.2.unpair.1 := Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.snd))
  have hv : Primrec fun p : P => p.2.2.unpair.2 := Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.snd))
  have hy : Primrec fun p : P => p.1.1.next^[p.2.1.unpair.2] (codeTree p.2.1.unpair.1) :=
    primrec_system_iter_uniform.comp (hS.pair (hn.pair (primrec_codeTree.comp hxCode)))
  have hout0 : Primrec fun p : P => p.1.1.out0 :=
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := sysEquiv)))).comp hS
  have hout1 : Primrec fun p : P => p.1.1.out1 :=
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := sysEquiv)))).comp hS
  have hev : Primrec fun p : P =>
      Nat.Partrec.Code.evaln p.2.2.unpair.1 (Denumerable.ofNat Nat.Partrec.Code p.1.2) p.2.1.unpair.1 :=
    Nat.Partrec.Code.primrec_evaln.comp ((hk.pair ((Primrec.ofNat Nat.Partrec.Code).comp ha)).pair hxCode)
  have hcheck : Primrec₂ fun (p : P) (v' : ℕ) =>
      decide (v' = p.2.2.unpair.2) &&
        (decide (p.1.1.next^[p.2.1.unpair.2] (codeTree p.2.1.unpair.1) ≠ p.1.1.out0) ||
          decide (p.2.2.unpair.2 ≠ 0)) &&
        (decide (p.1.1.next^[p.2.1.unpair.2] (codeTree p.2.1.unpair.1) ≠ p.1.1.out1) ||
          decide (p.2.2.unpair.2 = 0)) :=
    (Primrec.and.comp
      (Primrec.and.comp
        (Primrec.eq.comp Primrec.snd (hv.comp Primrec.fst)).decide
        (Primrec.or.comp
          (Primrec.not.comp (Primrec.eq.comp (hy.comp Primrec.fst) (hout0.comp Primrec.fst)).decide)
          (Primrec.not.comp (Primrec.eq.comp (hv.comp Primrec.fst) (Primrec.const 0)).decide)))
      (Primrec.or.comp
        (Primrec.not.comp (Primrec.eq.comp (hy.comp Primrec.fst) (hout1.comp Primrec.fst)).decide)
        (Primrec.eq.comp (hv.comp Primrec.fst) (Primrec.const 0)).decide)).to₂
  refine (Primrec.option_casesOn hev (Primrec.const false) hcheck).of_eq fun p => ?_
  simp only [systemSepStage]
  cases Nat.Partrec.Code.evaln p.2.2.unpair.1 (Denumerable.ofNat Nat.Partrec.Code p.1.2) p.2.1.unpair.1 <;>
    simp

/-- **Uniform `Σ⁰₃` upper bound for `Separable` across all coded rule systems `System`**
(both implications proved, including totality and single-program value uniqueness across stages `n`). -/
theorem separable_is_sigma3 : Sigma3Pred (fun S : System => Separable S) := by
  refine ⟨systemSepStage, primrec_systemSepStage, fun S => ?_⟩
  constructor
  · rintro ⟨R, hR, hR0, hR1⟩
    obtain ⟨f, hf, hfe⟩ := ComputablePred.computable_iff.mp hR
    let g : ℕ → ℕ := fun m => if f (codeTree m) then 1 else 0
    have hg : Computable g :=
      (Computable.cond (hf.comp primrec_codeTree.to_comp) (Computable.const 1) (Computable.const 0)).of_eq
        fun m => by simp only [g]; cases f (codeTree m) <;> rfl
    obtain ⟨code, hcode⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hg.partrec)
    refine ⟨Encodable.encode code, fun b => ?_⟩
    have hmem : g b.unpair.1 ∈ Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code (Encodable.encode code)) b.unpair.1 := by
      rw [Denumerable.ofNat_encode, hcode]; exact Part.mem_some _
    obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hmem
    rw [Option.mem_def] at hk
    refine ⟨Nat.pair k (g b.unpair.1), ?_⟩
    simp only [systemSepStage, Nat.unpair_pair, hk, decide_true, Bool.true_and, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · by_cases h0 : S.next^[b.unpair.2] (codeTree b.unpair.1) = S.out0
      · right
        have hRx : R (codeTree b.unpair.1) := hR0 _ ⟨b.unpair.2, h0⟩
        have hfx : f (codeTree b.unpair.1) = true := by
          have := congrFun hfe (codeTree b.unpair.1)
          exact of_eq_true (eq_true hRx ▸ this.symm)
        simp [g, hfx]
      · exact Or.inl h0
    · by_cases h1 : S.next^[b.unpair.2] (codeTree b.unpair.1) = S.out1
      · right
        have hRx : ¬ R (codeTree b.unpair.1) := hR1 _ ⟨b.unpair.2, h1⟩
        have hfx : f (codeTree b.unpair.1) = false := by
          cases hfv : f (codeTree b.unpair.1) with
          | false => rfl
          | true =>
            have := congrFun hfe (codeTree b.unpair.1)
            exact absurd (by rw [this]; exact hfv) hRx
        simp [g, hfx]
      · exact Or.inl h1
  · rintro ⟨a, ha⟩
    let code := Denumerable.ofNat Nat.Partrec.Code a
    -- Step 1: Prove totality of `code.eval` on every `m : ℕ` by instantiating `b = ⟨m, 0⟩`.
    have hdom : ∀ m : ℕ, (code.eval m).Dom := fun m => by
      obtain ⟨c, hc⟩ := ha (Nat.pair m 0)
      simp only [systemSepStage, Nat.unpair_pair] at hc
      cases he : Nat.Partrec.Code.evaln c.unpair.1 (Denumerable.ofNat Nat.Partrec.Code a) m with
      | none => rw [he] at hc; cases hc
      | some v' => exact (Nat.Partrec.Code.evaln_sound he).1
    have htot : Computable fun m : ℕ => (code.eval m).get (hdom m) :=
      (Nat.Partrec.Code.eval_part.comp (Computable.const code) Computable.id).of_eq_tot
        fun m => Part.get_mem (hdom m)
    -- Step 2: Single-program value uniqueness across all stages `n`:
    -- any bounded witness `evaln k code (treeCode x) = some v` forces `(code.eval (treeCode x)).get _ = v`.
    let f : BTree → Bool := fun x => decide ((code.eval (treeCode x)).get (hdom (treeCode x)) ≠ 0)
    have hf : Computable f :=
      (Primrec.not.comp (Primrec.eq.comp Primrec.id (Primrec.const 0)).decide).to_comp.comp
        (htot.comp primrec_treeCode.to_comp)
    refine ⟨fun x => f x = true, ComputablePred.computable_iff.mpr ⟨f, hf, rfl⟩, ?_, ?_⟩
    · rintro x ⟨n, hn⟩
      obtain ⟨c, hc⟩ := ha (Nat.pair (treeCode x) n)
      simp only [systemSepStage, Nat.unpair_pair, codeTree_treeCode] at hc
      cases he : Nat.Partrec.Code.evaln c.unpair.1 (Denumerable.ofNat Nat.Partrec.Code a) (treeCode x) with
      | none => rw [he] at hc; cases hc
      | some v' =>
        rw [he] at hc
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨hv_c, h0⟩, _⟩ := hc
        have hv_ne : v' ≠ 0 := hv_c ▸ h0.resolve_left (not_not.mpr hn)
        have hval : (code.eval (treeCode x)).get (hdom (treeCode x)) = v' :=
          Part.mem_unique (Part.get_mem (hdom (treeCode x))) (Nat.Partrec.Code.evaln_sound he)
        simp [f, hval, hv_ne]
    · rintro x ⟨n, hn⟩
      obtain ⟨c, hc⟩ := ha (Nat.pair (treeCode x) n)
      simp only [systemSepStage, Nat.unpair_pair, codeTree_treeCode] at hc
      cases he : Nat.Partrec.Code.evaln c.unpair.1 (Denumerable.ofNat Nat.Partrec.Code a) (treeCode x) with
      | none => rw [he] at hc; cases hc
      | some v' =>
        rw [he] at hc
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨hv_c, _⟩, h1⟩ := hc
        have hv_eq : v' = 0 := hv_c.trans (h1.resolve_left (not_not.mpr hn))
        have hval : (code.eval (treeCode x)).get (hdom (treeCode x)) = v' :=
          Part.mem_unique (Part.get_mem (hdom (treeCode x))) (Nat.Partrec.Code.evaln_sound he)
        simp [f, hval, hv_eq]

end Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition

#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.Sigma3Pred.of_manyOne
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.Sigma3Hard.not_rePred
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.Sigma3Hard.not_coREPred
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.Sigma3Hard.not_sigma2
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.Sigma3Hard.not_pi2
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.primrec_system_next_uniform
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.separable_is_sigma3


