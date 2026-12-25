module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.ConvergentRules.TwoRules

/-!
# Three rules whose finite models satisfy a given equation

For any equation `P ≈ Q` in variables `x₀, …, x_{n-1}`, over the binary symbol, three unary symbols
`f, g, h` and a symbol `d` with `n + 1` arguments:

    g(f(x)) → x
    d(x₀, …, x_{n-1}, f(y)) → P
    d(x₀, …, x_{n-1}, h(y)) → Q

The rules are left-linear and do not overlap, so they are confluent; termination is shown with a
linear weight. In a finite model `f` is onto, so `P` and `Q` are equal (`comparator_finSep_iff`). In
contrast to `ConvergentRules.TwoRules`, `Q` need not be a subterm of `P`; the price is a third rule
and the symbol `d`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.ConvergentRules.ComparatorRules

open Magma Magma.Variables ConvergentRules.NoConvergentPresentation ConvergentRules.TwoRules
open Relation

/-! ## 1. Terms with `m`, `f`, `g`, `h` and `d`, and substitution -/

inductive CTerm (n : ℕ) : Type
  | var : ℕ → CTerm n
  | m : CTerm n → CTerm n → CTerm n
  | f : CTerm n → CTerm n
  | g : CTerm n → CTerm n
  | h : CTerm n → CTerm n
  | d : (Fin n → CTerm n) → CTerm n → CTerm n

def cEmb {n : ℕ} : MagmaTerm → CTerm n
  | .var i => .var i
  | .ap a b => .m (cEmb a) (cEmb b)

theorem cEmb_injective {n : ℕ} : Function.Injective (cEmb (n := n)) := by
  intro a b h
  induction a generalizing b with
  | var i => cases b <;> simp_all [cEmb]
  | ap a1 a2 ih1 ih2 =>
      cases b with
      | var _ => simp [cEmb] at h
      | ap b1 b2 =>
          simp only [cEmb, CTerm.m.injEq] at h
          rw [ih1 h.1, ih2 h.2]

/-- Substitute the `n` dispatcher arguments `args : Fin n → CTerm n` into a pure `MagmaTerm` term
whose variables are `< n` (variables `≥ n` fall back to `.var i`). -/
def substVec {n : ℕ} (args : Fin n → CTerm n) : MagmaTerm → CTerm n
  | .var i => if h : i < n then args ⟨i, h⟩ else .var i
  | .ap a b => .m (substVec args a) (substVec args b)

/-- Root step of the 3-rule comparator `{ g(f(x)) → x, d(x̄, f(y)) → P(x̄), d(x̄, h(y)) → Q(x̄) }`. -/
inductive RootStepC {n : ℕ} (P Q : MagmaTerm) : CTerm n → CTerm n → Prop
  | inv (t : CTerm n) : RootStepC P Q (.g (.f t)) t
  | dF (args : Fin n → CTerm n) (y : CTerm n) : RootStepC P Q (.d args (.f y)) (substVec args P)
  | dH (args : Fin n → CTerm n) (y : CTerm n) : RootStepC P Q (.d args (.h y)) (substVec args Q)

/-- Contextual one-step rewrite (note `dArg` updates exactly one coordinate `i : Fin n`). -/
inductive StepC {n : ℕ} (P Q : MagmaTerm) : CTerm n → CTerm n → Prop
  | root {a b : CTerm n} : RootStepC P Q a b → StepC P Q a b
  | mL {a a' b : CTerm n} : StepC P Q a a' → StepC P Q (.m a b) (.m a' b)
  | mR {a b b' : CTerm n} : StepC P Q b b' → StepC P Q (.m a b) (.m a b')
  | fArg {a a' : CTerm n} : StepC P Q a a' → StepC P Q (.f a) (.f a')
  | gArg {a a' : CTerm n} : StepC P Q a a' → StepC P Q (.g a) (.g a')
  | hArg {a a' : CTerm n} : StepC P Q a a' → StepC P Q (.h a) (.h a')
  | dArg {args : Fin n → CTerm n} (i : Fin n) {t' : CTerm n} {last : CTerm n} :
      StepC P Q (args i) t' → StepC P Q (.d args last) (.d (Function.update args i t') last)
  | dLast {args : Fin n → CTerm n} {last last' : CTerm n} :
      StepC P Q last last' → StepC P Q (.d args last) (.d args last')

abbrev StepCStar {n : ℕ} (P Q : MagmaTerm) : CTerm n → CTerm n → Prop := ReflTransGen (StepC P Q)

theorem stepCStar_mL {n : ℕ} {P Q : MagmaTerm} {a a' b : CTerm n} (h : StepCStar P Q a a') :
    StepCStar P Q (.m a b) (.m a' b) := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hs ih => exact ih.tail (.mL hs)

theorem stepCStar_mR {n : ℕ} {P Q : MagmaTerm} {a b b' : CTerm n} (h : StepCStar P Q b b') :
    StepCStar P Q (.m a b) (.m a b') := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hs ih => exact ih.tail (.mR hs)

theorem stepCStar_fArg {n : ℕ} {P Q : MagmaTerm} {a a' : CTerm n} (h : StepCStar P Q a a') :
    StepCStar P Q (.f a) (.f a') := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hs ih => exact ih.tail (.fArg hs)

theorem stepCStar_gArg {n : ℕ} {P Q : MagmaTerm} {a a' : CTerm n} (h : StepCStar P Q a a') :
    StepCStar P Q (.g a) (.g a') := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hs ih => exact ih.tail (.gArg hs)

theorem stepCStar_hArg {n : ℕ} {P Q : MagmaTerm} {a a' : CTerm n} (h : StepCStar P Q a a') :
    StepCStar P Q (.h a) (.h a') := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hs ih => exact ih.tail (.hArg hs)

theorem stepCStar_dLast {n : ℕ} {P Q : MagmaTerm} {args : Fin n → CTerm n} {l l' : CTerm n}
    (h : StepCStar P Q l l') : StepCStar P Q (.d args l) (.d args l') := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hs ih => exact ih.tail (.dLast hs)

theorem stepCStar_dArg {n : ℕ} {P Q : MagmaTerm} {args : Fin n → CTerm n} (i : Fin n) {t' last : CTerm n}
    (h : StepCStar P Q (args i) t') :
    StepCStar P Q (.d args last) (.d (Function.update args i t') last) := by
  induction h with
  | refl =>
      have : Function.update args i (args i) = args := Function.update_eq_self i args
      rw [this]
  | @tail b c _ hbc ih =>
      have hst : StepC P Q (.d (Function.update args i b) last)
          (.d (Function.update (Function.update args i b) i c) last) := by
        apply StepC.dArg i
        simpa [Function.update] using hbc
      rw [Function.update_idem] at hst
      exact ih.tail hst

theorem stepCStar_substVec {n : ℕ} {P Q : MagmaTerm} {args args' : Fin n → CTerm n}
    (h : ∀ i, StepCStar P Q (args i) (args' i)) :
    ∀ u : MagmaTerm, StepCStar P Q (substVec args u) (substVec args' u)
  | .var i => by
      simp only [substVec]
      split_ifs with hi
      · exact h ⟨i, hi⟩
      · exact ReflTransGen.refl
  | .ap a b =>
      (stepCStar_mL (stepCStar_substVec h a)).trans (stepCStar_mR (stepCStar_substVec h b))

/-! ## 2. Termination, by a linear weight -/

def sumFin {n : ℕ} (f : Fin n → ℕ) : ℕ :=
  (List.finRange n).foldl (fun acc i => acc + f i) 0

theorem sumFin_le_of_mem {n : ℕ} (f : Fin n → ℕ) (i : Fin n) : f i ≤ sumFin f := by
  unfold sumFin
  have hmem : i ∈ List.finRange n := List.mem_finRange i
  have hgen : ∀ (l : List (Fin n)) (init : ℕ), i ∈ l → f i ≤ l.foldl (fun acc j => acc + f j) init := by
    intro l
    induction l with
    | nil => intro _ hi; cases hi
    | cons x xs ih =>
        intro init hi
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp hi with rfl | hxs
        · have hmono : ∀ (ys : List (Fin n)) (a : ℕ), a ≤ ys.foldl (fun acc j => acc + f j) a := by
            intro ys; induction ys with
            | nil => intro a; exact le_refl a
            | cons y ys' ihy => intro a; exact le_trans (Nat.le_add_right a (f y)) (ihy _)
          exact le_trans (Nat.le_add_left (f i) init) (hmono xs (init + f i))
        · exact ih (init + f x) hxs
  exact hgen (List.finRange n) 0 hmem

theorem sumFin_update_lt {n : ℕ} (f : Fin n → ℕ) (i : Fin n) (v : ℕ) (hv : v < f i) :
    sumFin (Function.update f i v) < sumFin f := by
  unfold sumFin
  have hnodup : (List.finRange n).Nodup := List.nodup_finRange n
  have hmem : i ∈ List.finRange n := List.mem_finRange i
  have hgen : ∀ (l : List (Fin n)) (a b : ℕ), l.Nodup →
      (i ∈ l → a ≤ b → l.foldl (fun acc j => acc + Function.update f i v j) a <
                        l.foldl (fun acc j => acc + f j) b) ∧
      (i ∉ l → a < b → l.foldl (fun acc j => acc + Function.update f i v j) a <
                        l.foldl (fun acc j => acc + f j) b) := by
    intro l
    induction l with
    | nil =>
        intro a b _
        exact ⟨fun hi _ => absurd hi List.not_mem_nil, fun _ hab => hab⟩
    | cons x xs ih =>
        intro a b hnd
        rw [List.nodup_cons] at hnd
        constructor
        · intro hi hab
          simp only [List.foldl_cons]
          rcases List.mem_cons.mp hi with rfl | hxs
          · simp only [Function.update_self]
            exact (ih (a + v) (b + f i) hnd.2).2 hnd.1 (by omega)
          · have hne : x ≠ i := fun h => hnd.1 (h ▸ hxs)
            rw [Function.update_of_ne hne]
            exact (ih (a + f x) (b + f x) hnd.2).1 hxs (by omega)
        · intro hni hab
          simp only [List.foldl_cons]
          have hne : x ≠ i := fun h => hni (h ▸ List.mem_cons_self ..)
          have hni' : i ∉ xs := fun h => hni (List.mem_cons_of_mem _ h)
          rw [Function.update_of_ne hne]
          exact (ih (a + f x) (b + f x) hnd.2).2 hni' (by omega)
  exact (hgen (List.finRange n) 0 0 hnodup).1 hmem (le_refl 0)

/-- The weight `cWeight K`: a node `d` multiplies `1 + ∑ w(args i)` by `K`. -/
def cWeight {n : ℕ} (K : ℕ) : CTerm n → ℕ
  | .var _ => 1
  | .m a b => 1 + cWeight K a + cWeight K b
  | .f a => 1 + cWeight K a
  | .g a => 1 + cWeight K a
  | .h a => 1 + cWeight K a
  | .d args last => K * (1 + sumFin (fun i => cWeight K (args i))) + cWeight K last

theorem cWeight_substVec_le {n : ℕ} (K : ℕ) (args : Fin n → CTerm n) :
    ∀ u : MagmaTerm, cWeight K (substVec args u) ≤ termSize u * (1 + sumFin (fun i => cWeight K (args i)))
  | .var i => by
      simp only [substVec, termSize, one_mul]
      split_ifs with hi
      · have := sumFin_le_of_mem (fun j => cWeight K (args j)) ⟨i, hi⟩
        omega
      · simp only [cWeight]; omega
  | .ap a b => by
      have ha := cWeight_substVec_le K args a
      have hb := cWeight_substVec_le K args b
      simp only [substVec, cWeight, termSize]
      have hmul : (1 + termSize a + termSize b) * (1 + sumFin (fun i => cWeight K (args i))) =
          (1 + sumFin (fun i => cWeight K (args i))) +
          termSize a * (1 + sumFin (fun i => cWeight K (args i))) +
          termSize b * (1 + sumFin (fun i => cWeight K (args i))) := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      omega

theorem cWeight_pos {n : ℕ} (K : ℕ) : ∀ t : CTerm n, 1 ≤ cWeight K t
  | .var _ => le_refl 1
  | .m a _ => by have := cWeight_pos K a; simp only [cWeight]; omega
  | .f a => by have := cWeight_pos K a; simp only [cWeight]; omega
  | .g a => by have := cWeight_pos K a; simp only [cWeight]; omega
  | .h a => by have := cWeight_pos K a; simp only [cWeight]; omega
  | .d _ last => by have := cWeight_pos K last; simp only [cWeight]; omega

theorem stepC_cWeight_lt {n : ℕ} {P Q : MagmaTerm} {K : ℕ}
    (hKP : termSize P ≤ K) (hKQ : termSize Q ≤ K) (hKpos : 1 ≤ K) :
    ∀ {a b : CTerm n}, StepC P Q a b → cWeight K b < cWeight K a := by
  intro a b hs
  induction hs with
  | root hr =>
      cases hr with
      | inv t => simp only [cWeight]; omega
      | dF args y =>
          have hle := cWeight_substVec_le K args P
          have h1 : termSize P * (1 + sumFin (fun i => cWeight K (args i))) ≤
              K * (1 + sumFin (fun i => cWeight K (args i))) := Nat.mul_le_mul_right _ hKP
          have hy := cWeight_pos K (.f y)
          simp only [cWeight]
          omega
      | dH args y =>
          have hle := cWeight_substVec_le K args Q
          have h1 : termSize Q * (1 + sumFin (fun i => cWeight K (args i))) ≤
              K * (1 + sumFin (fun i => cWeight K (args i))) := Nat.mul_le_mul_right _ hKQ
          have hy := cWeight_pos K (.h y)
          simp only [cWeight]
          omega
  | mL _ ih => simp only [cWeight]; omega
  | mR _ ih => simp only [cWeight]; omega
  | fArg _ ih => simp only [cWeight]; omega
  | gArg _ ih => simp only [cWeight]; omega
  | hArg _ ih => simp only [cWeight]; omega
  | @dArg args i t' last _ ih =>
      simp only [cWeight]
      have hsum : sumFin (fun j => cWeight K (Function.update args i t' j)) <
          sumFin (fun j => cWeight K (args j)) := by
        have hfn : (fun j => cWeight K (Function.update args i t' j)) =
            Function.update (fun j => cWeight K (args j)) i (cWeight K t') := by
          funext j
          by_cases hj : j = i
          · subst hj; simp [Function.update]
          · simp [Function.update_of_ne hj]
        rw [hfn]
        exact sumFin_update_lt (fun j => cWeight K (args j)) i (cWeight K t') ih
      have hmul : K * (1 + sumFin (fun j => cWeight K (Function.update args i t' j))) <
          K * (1 + sumFin (fun j => cWeight K (args j))) :=
        Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      omega
  | dLast _ ih => simp only [cWeight]; omega

/-- The three rules terminate, for all `P` and `Q`. -/
theorem comparator_terminating {n : ℕ} (P Q : MagmaTerm) :
    WellFounded (fun b a : CTerm n => StepC P Q a b) := by
  let K := max (termSize P) (termSize Q) + 1
  exact Subrelation.wf (fun h => stepC_cWeight_lt (K := K) (by omega) (by omega) (by omega) h)
    (InvImage.wf (cWeight K) Nat.lt_wfRel.wf)

/-! ## 3. Confluence -/

theorem stepC_var_false {n : ℕ} {P Q : MagmaTerm} (k : ℕ) (b : CTerm n) : ¬ StepC P Q (.var k) b := by
  intro h; generalize hw : CTerm.var k = w at h
  cases h with
  | root hr => cases hr <;> cases hw
  | _ => cases hw

theorem stepC_f_iff {n : ℕ} {P Q : MagmaTerm} (x b : CTerm n) :
    StepC P Q (.f x) b ↔ ∃ x', StepC P Q x x' ∧ b = .f x' := by
  constructor
  · intro h; generalize hw : CTerm.f x = w at h
    cases h with
    | root hr => cases hr <;> cases hw
    | fArg h' => cases hw; exact ⟨_, h', rfl⟩
    | _ => cases hw
  · rintro ⟨_, h', rfl⟩; exact .fArg h'

theorem stepC_h_iff {n : ℕ} {P Q : MagmaTerm} (x b : CTerm n) :
    StepC P Q (.h x) b ↔ ∃ x', StepC P Q x x' ∧ b = .h x' := by
  constructor
  · intro h; generalize hw : CTerm.h x = w at h
    cases h with
    | root hr => cases hr <;> cases hw
    | hArg h' => cases hw; exact ⟨_, h', rfl⟩
    | _ => cases hw
  · rintro ⟨_, h', rfl⟩; exact .hArg h'

theorem rootStepC_g_iff {n : ℕ} {P Q : MagmaTerm} (x b : CTerm n) :
    RootStepC P Q (.g x) b ↔ x = .f b := by
  constructor
  · intro h; generalize hw : CTerm.g x = w at h
    cases h with
    | inv _ => cases hw; rfl
    | dF _ _ => cases hw
    | dH _ _ => cases hw
  · rintro rfl; exact .inv b

theorem rootStepC_m_false {n : ℕ} {P Q : MagmaTerm} (x y b : CTerm n) : ¬ RootStepC P Q (.m x y) b := by
  intro h; generalize hw : CTerm.m x y = w at h
  cases h <;> cases hw

theorem rootStepC_d_cases {n : ℕ} {P Q : MagmaTerm} (args : Fin n → CTerm n) (last b : CTerm n)
    (h : RootStepC P Q (.d args last) b) :
    (∃ y, last = .f y ∧ b = substVec args P) ∨ (∃ y, last = .h y ∧ b = substVec args Q) := by
  generalize hw : CTerm.d args last = w at h
  cases h with
  | inv _ => cases hw
  | dF a y => cases hw; exact Or.inl ⟨y, rfl, rfl⟩
  | dH a y => cases hw; exact Or.inr ⟨y, rfl, rfl⟩

theorem comparator_locally_confluent {n : ℕ} (P Q : MagmaTerm) :
    ∀ a b c : CTerm n, StepC P Q a b → StepC P Q a c →
      ∃ d, StepCStar P Q b d ∧ StepCStar P Q c d := by
  intro a
  induction a with
  | var k => intro _ _ h; exact absurd h (stepC_var_false k _)
  | f x ihx =>
      intro b c hb hc
      obtain ⟨b', hb', rfl⟩ := (stepC_f_iff x b).mp hb
      obtain ⟨c', hc', rfl⟩ := (stepC_f_iff x c).mp hc
      obtain ⟨d, h1, h2⟩ := ihx b' c' hb' hc'
      exact ⟨.f d, stepCStar_fArg h1, stepCStar_fArg h2⟩
  | h x ihx =>
      intro b c hb hc
      obtain ⟨b', hb', rfl⟩ := (stepC_h_iff x b).mp hb
      obtain ⟨c', hc', rfl⟩ := (stepC_h_iff x c).mp hc
      obtain ⟨d, h1, h2⟩ := ihx b' c' hb' hc'
      exact ⟨.h d, stepCStar_hArg h1, stepCStar_hArg h2⟩
  | g x ihx =>
      intro b c hb hc
      cases hb with
      | root hr1 =>
          have hx := (rootStepC_g_iff x b).mp hr1
          cases hc with
          | root hr2 =>
              have hx2 := (rootStepC_g_iff x c).mp hr2
              rw [hx] at hx2; cases hx2
              exact ⟨b, ReflTransGen.refl, ReflTransGen.refl⟩
          | gArg hc' =>
              subst hx
              obtain ⟨t', ht', rfl⟩ := (stepC_f_iff b _).mp hc'
              exact ⟨t', ReflTransGen.single ht', ReflTransGen.single (.root (.inv t'))⟩
      | gArg hb' =>
          cases hc with
          | root hr2 =>
              have hx := (rootStepC_g_iff x c).mp hr2
              subst hx
              obtain ⟨t', ht', rfl⟩ := (stepC_f_iff c _).mp hb'
              exact ⟨t', ReflTransGen.single (.root (.inv t')), ReflTransGen.single ht'⟩
          | gArg hc' =>
              obtain ⟨d, h1, h2⟩ := ihx _ _ hb' hc'
              exact ⟨.g d, stepCStar_gArg h1, stepCStar_gArg h2⟩
  | m x y ihx ihy =>
      intro b c hb hc
      cases hb with
      | root hr => exact absurd hr (rootStepC_m_false x y b)
      | mL hb' =>
          cases hc with
          | root hr => exact absurd hr (rootStepC_m_false x y c)
          | mL hc' =>
              obtain ⟨d, h1, h2⟩ := ihx _ _ hb' hc'
              exact ⟨.m d y, stepCStar_mL h1, stepCStar_mL h2⟩
          | mR hc' =>
              rename_i x' y'
              exact ⟨.m x' y', ReflTransGen.single (.mR hc'), ReflTransGen.single (.mL hb')⟩
      | mR hb' =>
          cases hc with
          | root hr => exact absurd hr (rootStepC_m_false x y c)
          | mL hc' =>
              rename_i y' x'
              exact ⟨.m x' y', ReflTransGen.single (.mL hc'), ReflTransGen.single (.mR hb')⟩
          | mR hc' =>
              obtain ⟨d, h1, h2⟩ := ihy _ _ hb' hc'
              exact ⟨.m x d, stepCStar_mR h1, stepCStar_mR h2⟩
  | d args last ihArgs ihLast =>
      intro b c hb hc
      have hroot_dArg : ∀ (r : CTerm n) (hr : RootStepC P Q (.d args last) r) (i : Fin n) (t' : CTerm n)
          (hi : StepC P Q (args i) t'),
          ∃ d, StepCStar P Q r d ∧ StepCStar P Q (.d (Function.update args i t') last) d := by
        intro r hr i t' hi
        have hupd : ∀ j, StepCStar P Q (args j) (Function.update args i t' j) := fun j => by
          by_cases hj : j = i
          · subst hj; simpa [Function.update] using ReflTransGen.single hi
          · rw [Function.update_of_ne hj]
        rcases rootStepC_d_cases args last r hr with ⟨y, rfl, rfl⟩ | ⟨y, rfl, rfl⟩
        · exact ⟨substVec (Function.update args i t') P, stepCStar_substVec hupd P,
            ReflTransGen.single (.root (.dF (Function.update args i t') y))⟩
        · exact ⟨substVec (Function.update args i t') Q, stepCStar_substVec hupd Q,
            ReflTransGen.single (.root (.dH (Function.update args i t') y))⟩
      have hroot_dLast : ∀ (r : CTerm n) (hr : RootStepC P Q (.d args last) r) (last' : CTerm n)
          (hl : StepC P Q last last'),
          ∃ d, StepCStar P Q r d ∧ StepCStar P Q (.d args last') d := by
        intro r hr last' hl
        rcases rootStepC_d_cases args last r hr with ⟨y, rfl, rfl⟩ | ⟨y, rfl, rfl⟩
        · obtain ⟨y', _, rfl⟩ := (stepC_f_iff y last').mp hl
          exact ⟨substVec args P, ReflTransGen.refl, ReflTransGen.single (.root (.dF args y'))⟩
        · obtain ⟨y', _, rfl⟩ := (stepC_h_iff y last').mp hl
          exact ⟨substVec args Q, ReflTransGen.refl, ReflTransGen.single (.root (.dH args y'))⟩
      cases hb with
      | root hr1 =>
          cases hc with
          | root hr2 =>
              rcases rootStepC_d_cases args last b hr1 with ⟨y1, h1, rfl⟩ | ⟨y1, h1, rfl⟩ <;>
              rcases rootStepC_d_cases args last c hr2 with ⟨y2, h2, rfl⟩ | ⟨y2, h2, rfl⟩
              · exact ⟨_, ReflTransGen.refl, ReflTransGen.refl⟩
              · rw [h1] at h2; cases h2
              · rw [h1] at h2; cases h2
              · exact ⟨_, ReflTransGen.refl, ReflTransGen.refl⟩
          | dArg i hi => exact hroot_dArg b hr1 i _ hi
          | dLast hl => exact hroot_dLast b hr1 _ hl
      | dArg i hi =>
          cases hc with
          | root hr2 =>
              obtain ⟨d, h1, h2⟩ := hroot_dArg c hr2 i _ hi
              exact ⟨d, h2, h1⟩
          | dArg j hj =>
              rename_i ti tj
              by_cases hij : i = j
              · subst hij
                obtain ⟨d, h1, h2⟩ := ihArgs i ti tj hi hj
                refine ⟨.d (Function.update args i d) last, ?_, ?_⟩
                · have := stepCStar_dArg (P := P) (Q := Q) (args := Function.update args i ti) (last := last) i (by simpa [Function.update] using h1)
                  rwa [Function.update_idem] at this
                · have := stepCStar_dArg (P := P) (Q := Q) (args := Function.update args i tj) (last := last) i (by simpa [Function.update] using h2)
                  rwa [Function.update_idem] at this
              · refine ⟨.d (Function.update (Function.update args i ti) j tj) last, ?_, ?_⟩
                · apply ReflTransGen.single
                  apply StepC.dArg j
                  rwa [Function.update_of_ne (Ne.symm hij)]
                · rw [Function.update_comm hij]
                  apply ReflTransGen.single
                  apply StepC.dArg i
                  rwa [Function.update_of_ne hij]
          | dLast hl =>
              rename_i ti last'
              exact ⟨.d (Function.update args i ti) last',
                ReflTransGen.single (.dLast hl),
                ReflTransGen.single (.dArg i hi)⟩
      | dLast hl =>
          cases hc with
          | root hr2 =>
              obtain ⟨d, h1, h2⟩ := hroot_dLast c hr2 _ hl
              exact ⟨d, h2, h1⟩
          | dArg i hi =>
              rename_i last' ti
              exact ⟨.d (Function.update args i ti) last',
                ReflTransGen.single (.dArg i hi),
                ReflTransGen.single (.dLast hl)⟩
          | dLast hl2 =>
              obtain ⟨d, h1, h2⟩ := ihLast _ _ hl hl2
              exact ⟨.d args d, stepCStar_dLast h1, stepCStar_dLast h2⟩

/-- The three rules are confluent on all terms. -/
theorem comparator_confluent {n : ℕ} (P Q : MagmaTerm) :
    ∀ a b c : CTerm n, StepCStar P Q a b → StepCStar P Q a c →
      ∃ d, StepCStar P Q b d ∧ StepCStar P Q c d :=
  newman (comparator_terminating P Q) (comparator_locally_confluent P Q)

/-- Every term `cEmb t` in the binary operation alone is in normal form. -/
theorem cEmb_isNF {n : ℕ} (P Q t : MagmaTerm) : ∀ u : CTerm n, ¬ StepC P Q (cEmb t) u := by
  induction t with
  | var k => intro u hs; exact stepC_var_false k u hs
  | ap a b iha ihb =>
      intro u hs
      cases hs with
      | root hr => exact rootStepC_m_false _ _ _ hr
      | mL hL => exact iha _ hL
      | mR hR => exact ihb _ hR

/-! ## 4. Finite separation -/

def CTerm.eval {n : ℕ} {M : Type} (m : M → M → M) (f g h : M → M)
    (d : (Fin n → M) → M → M) (ρ : ℕ → M) : CTerm n → M
  | .var i => ρ i
  | .m a b => m (a.eval m f g h d ρ) (b.eval m f g h d ρ)
  | .f a => f (a.eval m f g h d ρ)
  | .g a => g (a.eval m f g h d ρ)
  | .h a => h (a.eval m f g h d ρ)
  | .d args last => d (fun i => (args i).eval m f g h d ρ) (last.eval m f g h d ρ)

theorem eval_cEmb {n : ℕ} {M : Type} (m : M → M → M) (f g h : M → M)
    (d : (Fin n → M) → M → M) (ρ : ℕ → M) :
    ∀ t : MagmaTerm, (cEmb (n := n) t).eval m f g h d ρ = t.eval m ρ
  | .var _ => rfl
  | .ap a b => by simp [cEmb, CTerm.eval, MagmaTerm.eval, eval_cEmb m f g h d ρ a, eval_cEmb m f g h d ρ b]

def ModelsC {n : ℕ} {M : Type} (m : M → M → M) (f g h : M → M)
    (d : (Fin n → M) → M → M) (P Q : MagmaTerm) : Prop :=
  (∀ x : M, g (f x) = x) ∧
  (∀ (v : Fin n → M) (y : M), d v (f y) = P.eval m (fun i => if hi : i < n then v ⟨i, hi⟩ else y)) ∧
  (∀ (v : Fin n → M) (y : M), d v (h y) = Q.eval m (fun i => if hi : i < n then v ⟨i, hi⟩ else y))

def FinSepC {n : ℕ} (P Q : MagmaTerm) (s t : CTerm n) : Prop :=
  ∃ (M : Type) (_ : Finite M) (m : M → M → M) (f g h : M → M) (d : (Fin n → M) → M → M),
    ModelsC m f g h d P Q ∧ ∃ ρ : ℕ → M, s.eval m f g h d ρ ≠ t.eval m f g h d ρ

/-- For every equation `P = Q` in
`n` variables, finite separation of terms in the binary operation is the same under the three rules as under `P
= Q`. -/
theorem comparator_finSep_iff {n : ℕ} {P Q : MagmaTerm} (hP : varsLt n P) (hQ : varsLt n Q) (s t : MagmaTerm) :
    FinSepC (n := n) P Q (cEmb s) (cEmb t) ↔ FinSepM [(P, Q)] s t := by
  constructor
  · rintro ⟨M, hFin, m, f, g, h, d, ⟨hgf, hdF, hdH⟩, ρ, hne⟩
    rw [eval_cEmb, eval_cEmb] at hne
    refine ⟨M, hFin, m, ?_, ρ, hne⟩
    intro r hr γ
    simp only [List.mem_singleton] at hr; subst hr
    have hfinj : Function.Injective f := fun a b hab => by rw [← hgf a, ← hgf b, hab]
    have hfsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hfinj
    let y₀ : M := γ 0
    obtain ⟨z, hz⟩ := hfsurj (h y₀)
    let v : Fin n → M := fun i => γ i.val
    have h1 := hdF v z
    have h2 := hdH v y₀
    rw [hz] at h1
    have hp1 : P.eval m γ = P.eval m (fun i => if hi : i < n then v ⟨i, hi⟩ else z) :=
      eval_congr_varsLt m P hP (fun i hi => by simp [v, hi])
    have hq1 : Q.eval m γ = Q.eval m (fun i => if hi : i < n then v ⟨i, hi⟩ else y₀) :=
      eval_congr_varsLt m Q hQ (fun i hi => by simp [v, hi])
    rw [hp1, hq1, ← h1, h2]
  · rintro ⟨M, hFin, m, hM, ρ, hne⟩
    let d : (Fin n → M) → M → M := fun v y => P.eval m (fun i => if hi : i < n then v ⟨i, hi⟩ else y)
    refine ⟨M, hFin, m, id, id, id, d, ⟨fun _ => rfl, fun _ _ => rfl, fun v y => ?_⟩, ρ, ?_⟩
    · exact hM (P, Q) (List.mem_singleton.mpr rfl) (fun i => if hi : i < n then v ⟨i, hi⟩ else y)
    · rwa [eval_cEmb, eval_cEmb]

end Mettapedia.UniversalAlgebra.FiniteSeparation.ConvergentRules.ComparatorRules
