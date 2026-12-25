module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.CombLaws.InvolutiveLaw
public import Mettapedia.UniversalAlgebra.FiniteSeparation.Magma.Enumeration
public import Mettapedia.UniversalAlgebra.FiniteSeparation.OneHoleLaws.RotationIncomplete
public import Mettapedia.UniversalAlgebra.FiniteSeparation.Rotation.Completeness
public import Mettapedia.UniversalAlgebra.FiniteSeparation.SingleLaw.Effective

/-!
# What rotation misses cannot be enumerated

* `rotates_re`: the theorems of equational deduction with rotation (`Rotates E`) can be enumerated.
* `missed_not_re`: if finite separation for `E` is not computable, then for every sound calculus
  with enumerable theorems, the equations that hold in all finite models of `E` and that it misses
  cannot be enumerated. So there are infinitely many of them (`missed_infinite`).
* `exists_infinite_dedekindFinite_model`: for such an `E` some equation holds in all finite models
  and fails in an infinite model that is `DedekindFinite`.
* `undecidableLaw_missed_not_re`, `undecidableLaw_missed_infinite`,
  `undecidableLaw_exists_infinite_dedekindFinite_model`: all of this for the single law
  `undecidableLaw`.
* `rotationGap_rotates`: one rotation of a derived equation gives the identity of the finite models
  of `rotationGapLaw` that the law and its own rotations do not give. Its infinite model is not
  `DedekindFinite` (`rotationGapOp_not_dedekindFinite`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.Rotation

open Magma Encodings.BinaryConstantFree Magma.Variables SingleLaw.Undecidable Magma.Coding
open SingleLaw.Effective Magma.Enumeration OneHoleLaws.RotationIncomplete

/-! ## 1. Substitution is primitive recursive -/

/-- The term with code `k`; every number is a code. -/
def ofCode (k : ℕ) : MagmaTerm := (decodeTerm k).getD (.var 0)

theorem ofCode_encode (t : MagmaTerm) : ofCode (encodeTerm t) = t := by simp [ofCode, decodeTerm_encodeTerm]

theorem ofCode_primrec : Primrec ofCode :=
  Primrec.option_getD.comp (Primrec.decode (α := MagmaTerm)) (Primrec.const _)

theorem ofCode_even (n : ℕ) : ofCode (2 * n) = .var n := by simp [ofCode, decodeTerm_even]

theorem ofCode_odd (m : ℕ) :
    ofCode (2 * m + 1) = .ap (ofCode m.unpair.1) (ofCode m.unpair.2) := by
  obtain ⟨a, ha⟩ := decodeTerm_isSome m.unpair.1
  obtain ⟨b, hb⟩ := decodeTerm_isSome m.unpair.2
  simp [ofCode, decodeTerm_odd, ha, hb]

theorem substL_primrec₂ : Primrec₂ substL := by
  let next : List MagmaTerm → List MagmaTerm → Option MagmaTerm := fun σ done =>
    if done.length % 2 = 0 then
      some ((σ[done.length / 2]?).getD (.var (done.length / 2)))
    else
      (done[(done.length / 2).unpair.1]?).bind fun a =>
        (done[(done.length / 2).unpair.2]?).map fun b => .ap a b
  have half : Primrec fun p : List MagmaTerm × List MagmaTerm => p.2.length / 2 :=
    Primrec.nat_div.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 2)
  have hnext : Primrec₂ next := by
    refine Primrec.ite
      (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.list_length.comp Primrec.snd)
        (Primrec.const 2)) (Primrec.const 0)) ?_ ?_
    · exact Primrec.option_some.comp (Primrec.option_getD.comp
        (Primrec.list_getElem?.comp Primrec.fst half) (primrec_term_var.comp half))
    · refine Primrec.option_bind (Primrec.list_getElem?.comp Primrec.snd
        (Primrec.fst.comp (Primrec.unpair.comp half))) ?_
      refine Primrec.option_map (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.snd.comp (Primrec.unpair.comp (half.comp Primrec.fst)))) ?_
      exact primrec_term_ap.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  have coded : Primrec₂ fun (σ : List MagmaTerm) (k : ℕ) => substL σ (ofCode k) := by
    refine Primrec.nat_strong_rec _ hnext fun σ k => ?_
    simp only [next, List.length_map, List.length_range]
    rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
    · simp [ofCode_even, substL]
    · have hhalf : (2 * n + 1) / 2 = n := by omega
      have h1 : n.unpair.1 < 2 * n + 1 := by have := Nat.unpair_left_le n; omega
      have h2 : n.unpair.2 < 2 * n + 1 := by have := Nat.unpair_right_le n; omega
      simp [hhalf, h1, h2, ofCode_odd, substL]
  exact (coded.comp Primrec.fst (Primrec.encode.comp Primrec.snd)).of_eq fun p => by
    change substL p.1 (ofCode (encodeTerm p.2)) = _
    rw [ofCode_encode]

/-! ## 2. Every number codes a derivation or none -/

/-- The conclusion of a rule with data `d` from the conclusions `p` and `q`. -/
def conclusion (E : List (MagmaTerm × MagmaTerm)) (tag d : ℕ) (p q : Option (MagmaTerm × MagmaTerm)) : Option (MagmaTerm × MagmaTerm) :=
  if tag = 0 then E[d]?
  else if tag = 1 then some (ofCode d, ofCode d)
  else if tag = 2 then p.map fun p => (p.2, p.1)
  else if tag = 3 then p.bind fun p => q.bind fun q => if p.2 = q.1 then some (p.1, q.2) else none
  else if tag = 4 then p.bind fun p => q.map fun q => (.ap p.1 q.1, .ap p.2 q.2)
  else if tag = 5 then (Encodable.decode (α := List MagmaTerm) d).bind fun σ =>
    p.map fun p => (substL σ p.1, substL σ p.2)
  else p.bind fun p =>
    if p = (substL [ofCode d.unpair.2] (ofCode d.unpair.1), .var 0) then
      some (substL [ofCode d.unpair.1] (ofCode d.unpair.2), .var 0) else none

theorem conclusion_primrec (E : List (MagmaTerm × MagmaTerm)) :
    Primrec fun x : (ℕ × ℕ) × (Option (MagmaTerm × MagmaTerm) × Option (MagmaTerm × MagmaTerm)) =>
      conclusion E x.1.1 x.1.2 x.2.1 x.2.2 := by
  have tag : Primrec fun x : (ℕ × ℕ) × (Option (MagmaTerm × MagmaTerm) × Option (MagmaTerm × MagmaTerm)) => x.1.1 :=
    Primrec.fst.comp Primrec.fst
  have d : Primrec fun x : (ℕ × ℕ) × (Option (MagmaTerm × MagmaTerm) × Option (MagmaTerm × MagmaTerm)) => x.1.2 :=
    Primrec.snd.comp Primrec.fst
  have p : Primrec fun x : (ℕ × ℕ) × (Option (MagmaTerm × MagmaTerm) × Option (MagmaTerm × MagmaTerm)) => x.2.1 :=
    Primrec.fst.comp Primrec.snd
  have q : Primrec fun x : (ℕ × ℕ) × (Option (MagmaTerm × MagmaTerm) × Option (MagmaTerm × MagmaTerm)) => x.2.2 :=
    Primrec.snd.comp Primrec.snd
  have is (k : ℕ) : PrimrecPred fun x : (ℕ × ℕ) × (Option (MagmaTerm × MagmaTerm) × Option (MagmaTerm × MagmaTerm)) =>
      x.1.1 = k := Primrec.eq.comp tag (Primrec.const k)
  have term : Primrec fun x : (ℕ × ℕ) × (Option (MagmaTerm × MagmaTerm) × Option (MagmaTerm × MagmaTerm)) => ofCode x.1.2 :=
    ofCode_primrec.comp d
  have first : Primrec fun x : (ℕ × ℕ) × (Option (MagmaTerm × MagmaTerm) × Option (MagmaTerm × MagmaTerm)) =>
      ofCode x.1.2.unpair.1 := ofCode_primrec.comp (Primrec.fst.comp (Primrec.unpair.comp d))
  have second : Primrec fun x : (ℕ × ℕ) × (Option (MagmaTerm × MagmaTerm) × Option (MagmaTerm × MagmaTerm)) =>
      ofCode x.1.2.unpair.2 := ofCode_primrec.comp (Primrec.snd.comp (Primrec.unpair.comp d))
  have single {s t : (ℕ × ℕ) × (Option (MagmaTerm × MagmaTerm) × Option (MagmaTerm × MagmaTerm)) → MagmaTerm}
      (hs : Primrec s) (ht : Primrec t) : Primrec fun x => substL [s x] (t x) :=
    substL_primrec₂.comp (Primrec.list_cons.comp hs (Primrec.const [])) ht
  refine Primrec.ite (is 0) (Primrec.list_getElem?.comp (Primrec.const E) d) ?_
  refine Primrec.ite (is 1) (Primrec.option_some.comp (term.pair term)) ?_
  refine Primrec.ite (is 2) (Primrec.option_map p
    ((Primrec.snd.comp Primrec.snd).pair (Primrec.fst.comp Primrec.snd))) ?_
  refine Primrec.ite (is 3) (Primrec.option_bind p (Primrec.option_bind (q.comp Primrec.fst)
    (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.fst.comp Primrec.snd))
      (Primrec.option_some.comp ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
        (Primrec.snd.comp Primrec.snd))) (Primrec.const none)))) ?_
  refine Primrec.ite (is 4) (Primrec.option_bind p (Primrec.option_map (q.comp Primrec.fst)
    ((primrec_term_ap.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.fst.comp Primrec.snd)).pair
      (primrec_term_ap.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.snd.comp Primrec.snd))))) ?_
  refine Primrec.ite (is 5) (Primrec.option_bind (Primrec.decode.comp d)
    (Primrec.option_map (p.comp Primrec.fst)
      ((substL_primrec₂.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
        (substL_primrec₂.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))))) ?_
  exact Primrec.option_bind p (Primrec.ite
    (Primrec.eq.comp Primrec.snd ((single second first).comp Primrec.fst |>.pair (Primrec.const _)))
    (Primrec.option_some.comp ((single first second).comp Primrec.fst |>.pair (Primrec.const _)))
    (Primrec.const none))

/-- The equation that the derivation with code `n` proves. -/
def proved (E : List (MagmaTerm × MagmaTerm)) : ℕ → Option (MagmaTerm × MagmaTerm)
  | 0 => none
  | n + 1 => conclusion E n.unpair.1 n.unpair.2.unpair.1
      (proved E n.unpair.2.unpair.2.unpair.1) (proved E n.unpair.2.unpair.2.unpair.2)
termination_by n => n
decreasing_by
  · exact Nat.lt_succ_of_le (((Nat.unpair_left_le _).trans (Nat.unpair_right_le _)).trans
      (Nat.unpair_right_le _))
  · exact Nat.lt_succ_of_le (((Nat.unpair_right_le _).trans (Nat.unpair_right_le _)).trans
      (Nat.unpair_right_le _))

/-- The code of a derivation. -/
def code (tag d a b : ℕ) : ℕ := Nat.pair tag (Nat.pair d (Nat.pair a b)) + 1

theorem proved_code (E : List (MagmaTerm × MagmaTerm)) (tag d a b : ℕ) :
    proved E (code tag d a b) = conclusion E tag d (proved E a) (proved E b) := by
  rw [code, proved]
  simp

theorem proved_primrec (E : List (MagmaTerm × MagmaTerm)) : Primrec (proved E) := by
  let next : Unit → List (Option (MagmaTerm × MagmaTerm)) → Option (Option (MagmaTerm × MagmaTerm)) := fun _ done =>
    if done.length = 0 then some none
    else (done[(done.length - 1).unpair.2.unpair.2.unpair.1]?).bind fun p =>
      (done[(done.length - 1).unpair.2.unpair.2.unpair.2]?).map fun q =>
        conclusion E (done.length - 1).unpair.1 (done.length - 1).unpair.2.unpair.1 p q
  have pred : Primrec fun x : Unit × List (Option (MagmaTerm × MagmaTerm)) => x.2.length - 1 :=
    Primrec.nat_sub.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 1)
  have rest : Primrec fun x : Unit × List (Option (MagmaTerm × MagmaTerm)) => (x.2.length - 1).unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp pred)
  have parts : Primrec fun x : Unit × List (Option (MagmaTerm × MagmaTerm)) =>
      (x.2.length - 1).unpair.2.unpair.2.unpair :=
    Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp rest))
  have hnext : Primrec₂ next := by
    refine Primrec.ite (Primrec.eq.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 0))
      (Primrec.const _) ?_
    refine Primrec.option_bind (Primrec.list_getElem?.comp Primrec.snd (Primrec.fst.comp parts)) ?_
    refine Primrec.option_map (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst)
      (Primrec.snd.comp (parts.comp Primrec.fst))) ?_
    exact (conclusion_primrec E).comp
      (((Primrec.fst.comp (Primrec.unpair.comp pred)).comp (Primrec.fst.comp Primrec.fst) |>.pair
        ((Primrec.fst.comp (Primrec.unpair.comp rest)).comp (Primrec.fst.comp Primrec.fst))).pair
        ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))
  have : Primrec₂ fun (_ : Unit) (n : ℕ) => proved E n := by
    refine Primrec.nat_strong_rec _ hnext fun _ n => ?_
    simp only [next, List.length_map, List.length_range]
    cases n with
    | zero => simp [proved]
    | succ n =>
      have h1 : n.unpair.2.unpair.2.unpair.1 < n + 1 := Nat.lt_succ_of_le
        (((Nat.unpair_left_le _).trans (Nat.unpair_right_le _)).trans (Nat.unpair_right_le _))
      have h2 : n.unpair.2.unpair.2.unpair.2 < n + 1 := Nat.lt_succ_of_le
        (((Nat.unpair_right_le _).trans (Nat.unpair_right_le _)).trans (Nat.unpair_right_le _))
      rw [proved]
      simp [h1, h2]
  exact this.comp (Primrec.const ()) Primrec.id

theorem occurs_lt_maxVar (t : MagmaTerm) (i : ℕ) (h : t.occurs i = true) : i < maxVar t := by
  induction t with
  | var n => simp [MagmaTerm.occurs] at h; subst h; exact Nat.lt_succ_self _
  | ap a b iha ihb =>
    simp only [MagmaTerm.occurs, Bool.or_eq_true] at h
    rcases h with h | h
    · exact lt_of_lt_of_le (iha h) (le_max_left _ _)
    · exact lt_of_lt_of_le (ihb h) (le_max_right _ _)

theorem substL_singleton (s t : MagmaTerm) : substL [s] t = t.subst (one 0 s) := by
  rw [substL_eq_subst]
  congr 1
  funext n
  cases n with
  | zero => simp [one]
  | succ n => simp [one]

theorem rotates_iff_exists_code (E : List (MagmaTerm × MagmaTerm)) (s t : MagmaTerm) :
    Rotates E s t ↔ ∃ n, proved E n = some (s, t) := by
  constructor
  · intro h
    induction h with
    | @ax r hr =>
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hr
      exact ⟨code 0 i 0 0, by rw [proved_code]; simp [conclusion, hi]⟩
    | refl t => exact ⟨code 1 (encodeTerm t) 0 0, by rw [proved_code]; simp [conclusion, ofCode_encode]⟩
    | symm _ ih =>
      obtain ⟨a, ha⟩ := ih
      exact ⟨code 2 0 a 0, by rw [proved_code, ha]; simp [conclusion]⟩
    | trans _ _ ih ih' =>
      obtain ⟨a, ha⟩ := ih
      obtain ⟨b, hb⟩ := ih'
      exact ⟨code 3 0 a b, by rw [proved_code, ha, hb]; simp [conclusion]⟩
    | cong _ _ ih ih' =>
      obtain ⟨a, ha⟩ := ih
      obtain ⟨b, hb⟩ := ih'
      exact ⟨code 4 0 a b, by rw [proved_code, ha, hb]; simp [conclusion]⟩
    | @subst σ s t _ ih =>
      obtain ⟨a, ha⟩ := ih
      let B := max (maxVar s) (maxVar t)
      let l : List MagmaTerm := List.ofFn fun i : Fin B => σ i
      have hs : substL l s = s.subst σ :=
        substL_ofFn σ B s fun i hi => lt_of_lt_of_le (occurs_lt_maxVar s i hi) (le_max_left _ _)
      have ht : substL l t = t.subst σ :=
        substL_ofFn σ B t fun i hi => lt_of_lt_of_le (occurs_lt_maxVar t i hi) (le_max_right _ _)
      exact ⟨code 5 (Encodable.encode l) a 0, by
        rw [proved_code, ha]; simp [conclusion, Encodable.encodek, hs, ht]⟩
    | rotate F G _ ih =>
      obtain ⟨a, ha⟩ := ih
      exact ⟨code 6 (Nat.pair (encodeTerm F) (encodeTerm G)) a 0, by
        rw [proved_code, ha]; simp [conclusion, ofCode_encode, substL_singleton]⟩
  · rintro ⟨n, hn⟩
    induction n using Nat.strong_induction_on generalizing s t with
    | _ n ih =>
    cases n with
    | zero => simp [proved] at hn
    | succ n =>
      rw [proved] at hn
      have h1 : n.unpair.2.unpair.2.unpair.1 < n + 1 := Nat.lt_succ_of_le
        (((Nat.unpair_left_le _).trans (Nat.unpair_right_le _)).trans (Nat.unpair_right_le _))
      have h2 : n.unpair.2.unpair.2.unpair.2 < n + 1 := Nat.lt_succ_of_le
        (((Nat.unpair_right_le _).trans (Nat.unpair_right_le _)).trans (Nat.unpair_right_le _))
      have first := fun s t => ih _ h1 s t
      have second := fun s t => ih _ h2 s t
      revert hn first second
      generalize proved E n.unpair.2.unpair.2.unpair.1 = p
      generalize proved E n.unpair.2.unpair.2.unpair.2 = q
      generalize n.unpair.1 = tag
      generalize n.unpair.2.unpair.1 = d
      intro hn first second
      unfold conclusion at hn
      split_ifs at hn
      · obtain ⟨_, he⟩ := List.getElem?_eq_some_iff.mp hn
        have : (s, t) ∈ E := by rw [← he]; exact List.getElem_mem _
        exact Rotates.ax this
      · simp only [Option.some.injEq, Prod.mk.injEq] at hn
        rw [← hn.1, ← hn.2]
        exact Rotates.refl _
      · obtain ⟨⟨a, b⟩, rfl, he⟩ := Option.map_eq_some_iff.mp hn
        simp only [Prod.mk.injEq] at he
        rw [← he.1, ← he.2]
        exact Rotates.symm (first _ _ rfl)
      · obtain ⟨⟨a, b⟩, rfl, hq⟩ := Option.bind_eq_some_iff.mp hn
        obtain ⟨⟨a', b'⟩, rfl, he⟩ := Option.bind_eq_some_iff.mp hq
        split_ifs at he with same
        simp only [Option.some.injEq, Prod.mk.injEq] at he same
        subst same
        rw [← he.1, ← he.2]
        exact Rotates.trans (first _ _ rfl) (second _ _ rfl)
      · obtain ⟨⟨a, b⟩, rfl, hq⟩ := Option.bind_eq_some_iff.mp hn
        obtain ⟨⟨a', b'⟩, rfl, he⟩ := Option.map_eq_some_iff.mp hq
        simp only [Prod.mk.injEq] at he
        rw [← he.1, ← he.2]
        exact Rotates.cong (first _ _ rfl) (second _ _ rfl)
      · obtain ⟨σ, _, hp⟩ := Option.bind_eq_some_iff.mp hn
        obtain ⟨⟨a, b⟩, rfl, he⟩ := Option.map_eq_some_iff.mp hp
        simp only [Prod.mk.injEq] at he
        rw [← he.1, ← he.2, substL_eq_subst, substL_eq_subst]
        exact Rotates.subst _ (first _ _ rfl)
      · obtain ⟨r, rfl, he⟩ := Option.bind_eq_some_iff.mp hn
        split_ifs at he with form
        subst form
        simp only [Option.some.injEq, Prod.mk.injEq] at he
        rw [← he.1, ← he.2, substL_singleton]
        exact Rotates.rotate _ _ (by rw [← substL_singleton]; exact first _ _ rfl)

/-- The theorems of the calculus can be enumerated. -/
theorem rotates_re (E : List (MagmaTerm × MagmaTerm)) : REPred fun p : MagmaTerm × MagmaTerm => Rotates E p.1 p.2 :=
  re_of_primrec_witness (fun p n => decide (proved E n = some p))
    (Primrec.eq.comp ((proved_primrec E).comp Primrec.snd)
      (Primrec.option_some.comp Primrec.fst)).decide
    (fun p => by rw [rotates_iff_exists_code]; simp)

/-! ## 3. What a sound calculus misses -/

theorem re_or {α : Type} [Primcodable α] {P Q : α → Prop} (hP : REPred P) (hQ : REPred Q) :
    REPred fun a => P a ∨ Q a := by
  obtain ⟨k, hk, mem⟩ := Partrec.merge hP hQ fun _ _ _ _ _ => Subsingleton.elim _ _
  refine (hk.dom_re).of_eq fun a => ?_
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨x, hx⟩
    rcases (mem a x).mp hx with h | h
    · exact Or.inl (by simpa using h)
    · exact Or.inr (by simpa using h)
  · rintro (h | h)
    · exact ⟨(), (mem a ()).mpr (Or.inl (by simpa using h))⟩
    · exact ⟨(), (mem a ()).mpr (Or.inr (by simpa using h))⟩

/-- Suppose finite separation for `E` is not computable. For every sound calculus with enumerable
theorems, the equations that hold in all finite models of `E` and that it misses cannot be
enumerated. -/
theorem missed_not_re {E : List (MagmaTerm × MagmaTerm)}
    (hard : ¬ ComputablePred fun p : MagmaTerm × MagmaTerm => FinSepM E p.1 p.2)
    {P : MagmaTerm × MagmaTerm → Prop} (enumerable : REPred P) (sound : ∀ p, P p → ¬ FinSepM E p.1 p.2) :
    ¬ REPred fun p : MagmaTerm × MagmaTerm => ¬ FinSepM E p.1 p.2 ∧ ¬ P p := by
  intro missed
  refine hard (ComputablePred.computable_iff_re_compl_re'.mpr ⟨finSepM_allPairs_re E, ?_⟩)
  refine (re_or enumerable missed).of_eq fun p => ?_
  have := sound p
  tauto

theorem re_of_finite {α : Type} [Primcodable α] [DecidableEq α] {P : α → Prop}
    (h : {a | P a}.Finite) : REPred P := by
  obtain ⟨l, hl⟩ : ∃ l : List α, ∀ a, a ∈ l ↔ P a := ⟨h.toFinset.toList, fun a => by simp⟩
  have member : PrimrecPred fun a : α => ∃ b ∈ l, b = a :=
    (Primrec.eq (α := α)).exists_mem_list.comp (Primrec.const l) Primrec.id
  exact member.computablePred.to_re.of_eq fun a => by simp [hl]

/-- Whatever sound rules with enumerable theorems are added, infinitely many are missed. -/
theorem missed_infinite {E : List (MagmaTerm × MagmaTerm)}
    (hard : ¬ ComputablePred fun p : MagmaTerm × MagmaTerm => FinSepM E p.1 p.2)
    {P : MagmaTerm × MagmaTerm → Prop} (enumerable : REPred P) (sound : ∀ p, P p → ¬ FinSepM E p.1 p.2) :
    {p : MagmaTerm × MagmaTerm | ¬ FinSepM E p.1 p.2 ∧ ¬ P p}.Infinite :=
  fun finite => missed_not_re hard enumerable sound (re_of_finite finite)

/-- For such an `E` some equation holds in all finite models and fails in an infinite one whose
unary polynomial functions behave as in a finite one. -/
theorem exists_infinite_dedekindFinite_model {E : List (MagmaTerm × MagmaTerm)}
    (hard : ¬ ComputablePred fun p : MagmaTerm × MagmaTerm => FinSepM E p.1 p.2) :
    ∃ s t : MagmaTerm, ¬ FinSepM E s t ∧ ∃ (M : Type) (op : M → M → M), Infinite M ∧ MModels op E ∧
      DedekindFinite op ∧ ∃ γ : ℕ → M, s.eval op γ ≠ t.eval op γ := by
  obtain ⟨⟨s, t⟩, finite, missed⟩ :=
    (missed_infinite hard (rotates_re E) fun _ => not_finSepM_of_rotates).nonempty
  rw [rotates_iff] at missed
  push Not at missed
  obtain ⟨M, op, models, dedekind, γ, ne⟩ := missed
  refine ⟨s, t, finite, M, op, ?_, models, dedekind, γ, ne⟩
  by_contra fin
  rw [not_infinite_iff_finite] at fin
  exact finite ⟨M, fin, op, models, γ, ne⟩

/-! ## 4. The single law, and a small one -/

/-- The equations of all finite models of `undecidableLaw` that rotation misses cannot be enumerated. -/
theorem undecidableLaw_missed_not_re :
    ¬ REPred fun p : MagmaTerm × MagmaTerm => ¬ FinSepM [undecidableLaw] p.1 p.2 ∧ ¬ Rotates [undecidableLaw] p.1 p.2 :=
  missed_not_re undecidableLaw_query_pairs_not_computable (rotates_re _) fun _ => not_finSepM_of_rotates

theorem undecidableLaw_missed_infinite :
    {p : MagmaTerm × MagmaTerm | ¬ FinSepM [undecidableLaw] p.1 p.2 ∧ ¬ Rotates [undecidableLaw] p.1 p.2}.Infinite :=
  missed_infinite undecidableLaw_query_pairs_not_computable (rotates_re _) fun _ => not_finSepM_of_rotates

theorem undecidableLaw_exists_infinite_dedekindFinite_model :
    ∃ s t : MagmaTerm, ¬ FinSepM [undecidableLaw] s t ∧ ∃ (M : Type) (op : M → M → M), Infinite M ∧
      MModels op [undecidableLaw] ∧ DedekindFinite op ∧ ∃ γ : ℕ → M, s.eval op γ ≠ t.eval op γ :=
  exists_infinite_dedekindFinite_model undecidableLaw_query_pairs_not_computable

/-- For the law `x ≈ (x ⋆ y) ⋆ ((y ⋆ y) ⋆ (y ⋆ y))` put `y := x`. Then `x ⋆ (x ⋆ x)` takes back
`x ⋆ x`, and one rotation gives the identity that holds in all finite models
(`rotationGap_not_finSepM`) and does not follow from the law and its own rotations
(`rotationGap_not_derives`). -/
theorem rotationGap_rotates : Rotates [rotationGapLaw] rotationGapLeft rotationGapRight := by
  have law := Rotates.subst (E := [rotationGapLaw]) (fun _ => .var 0) (Rotates.ax (List.mem_singleton.mpr rfl))
  exact Rotates.rotate (.ap (.var 0) (.ap (.var 0) (.var 0))) (.ap (.var 0) (.var 0)) law.symm

/-- The rule needs its hypothesis: in the model on the natural numbers that refutes this identity,
`y ⋆ y` is the successor of `y`, and `y ⋆ (y ⋆ y)` takes it back on one side only. -/
theorem rotationGapOp_not_dedekindFinite : ¬ DedekindFinite rotationGapOp := fun finite =>
  rotationGapOp_separates (rotationGap_rotates.sound rotationGapOp
    (fun r hr => rotationGapOp_models_all r (List.mem_append_left _ (List.mem_append_left _ hr))) finite _)

end Mettapedia.UniversalAlgebra.FiniteSeparation.Rotation
