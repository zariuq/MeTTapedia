module

public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.UnitRewriting

/-!
# After negative selection the model is computable

The model of `UnitRewriting` is decided by normal forms of ordered rewriting with the unit equations.
These are computed with tables.

* `rootStep` finds an ordered instance at the root of a term: the values of the variables of the
  larger side are subterms of the term (`value_mem_subT`), and the other variables get the least data
  term. It finds one whenever there is one (`rootStep_complete`), and what it finds is one
  (`rootStep_sound`).
* A table lists pairs `(t, n)`; it is valid if for each pair the arguments of `t` are listed, and `n`
  is the listed value of the root step from the term with listed arguments, or that term if there is
  no root step (`entryOK`). In a valid table every `n` is a normal form of its `t` (`valid_normal`),
  and every term can be added to a valid table (`exists_extension`), since rewriting ends.
* Validity is primitive recursive if the order is (`primrec_ans`), so an unbounded search for a valid
  table that lists both terms decides the model (`computable_units`).

Consequence (`no_saturation_negative`): if the comparison is primitive recursive, as for the
Knuth–Bendix orders and the order by size, but also with no bound on smaller terms, a selection that
picks a negative literal in every clause that has one leaves no saturated Horn set whose instances
imply the clocked theory of the universal machine, except with the empty clause.
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.Logic.LP (LPSignature GroundTerm Term)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.EqFree
open _root_.Relation (ReflTransGen)

namespace Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses

/-! ## Subterms -/

/-- The numbers of the subterms of the term with number `n`, itself first. -/
def subN (n : ℕ) : List ℕ :=
  if h : n < 5 then [n]
  else
    have hk : (n - 5) / 5 < n := by omega
    have h1 : (Nat.unpair ((n - 5) / 5)).1 < n := lt_of_le_of_lt (Nat.unpair_left_le _) hk
    have h2 : (Nat.unpair ((n - 5) / 5)).2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) hk
    if (n - 5) % 5 = 0 ∨ (n - 5) % 5 = 2 then
      n :: (subN (Nat.unpair ((n - 5) / 5)).1 ++ subN (Nat.unpair ((n - 5) / 5)).2)
    else n :: subN ((n - 5) / 5)
termination_by n

theorem subN_eq (n : ℕ) : subN n = if n < 5 then [n]
    else if (n - 5) % 5 = 0 ∨ (n - 5) % 5 = 2 then
      n :: (subN (Nat.unpair ((n - 5) / 5)).1 ++ subN (Nat.unpair ((n - 5) / 5)).2)
    else n :: subN ((n - 5) / 5) := by
  rw [subN]
  by_cases h : n < 5 <;> simp [h]

theorem subN_binary {a b r : ℕ} (hr : r = 0 ∨ r = 2) :
    subN (5 + 5 * Nat.pair a b + r) = (5 + 5 * Nat.pair a b + r) :: (subN a ++ subN b) := by
  rw [subN_eq]
  have h1 : ¬ (5 + 5 * Nat.pair a b + r < 5) := by omega
  have h2 : (5 + 5 * Nat.pair a b + r - 5) % 5 = r := by omega
  have h3 : (5 + 5 * Nat.pair a b + r - 5) / 5 = Nat.pair a b := by omega
  simp only [h1, h2, h3, hr, Nat.unpair_pair, ↓reduceIte]

theorem subN_unary {a r : ℕ} (hr : r = 1 ∨ r = 3 ∨ r = 4) :
    subN (5 + 5 * a + r) = (5 + 5 * a + r) :: subN a := by
  rw [subN_eq]
  have h1 : ¬ (5 + 5 * a + r < 5) := by omega
  have h2 : (5 + 5 * a + r - 5) % 5 = r := by omega
  have h3 : (5 + 5 * a + r - 5) / 5 = a := by omega
  have h4 : ¬ (r = 0 ∨ r = 2) := by omega
  simp only [h1, h2, h3, h4, ↓reduceIte]

theorem self_mem_subN (n : ℕ) : n ∈ subN n := by
  rw [subN_eq]
  split_ifs <;> simp

def subStep (L : List (List ℕ)) : List ℕ :=
  if L.length < 5 then [L.length]
  else if (L.length - 5) % 5 = 0 ∨ (L.length - 5) % 5 = 2 then
    L.length :: (L.getD (Nat.unpair ((L.length - 5) / 5)).1 [] ++ L.getD (Nat.unpair ((L.length - 5) / 5)).2 [])
  else L.length :: L.getD ((L.length - 5) / 5) []

theorem primrec_subStep : Primrec subStep := by
  have hn : Primrec fun L : List (List ℕ) => L.length := Primrec.list_length
  have hq : Primrec fun L : List (List ℕ) => (L.length - 5) / 5 :=
    Primrec.nat_div.comp (Primrec.nat_sub.comp hn (Primrec.const 5)) (Primrec.const 5)
  have hk : Primrec fun L : List (List ℕ) => (L.length - 5) % 5 :=
    Primrec.nat_mod.comp (Primrec.nat_sub.comp hn (Primrec.const 5)) (Primrec.const 5)
  have g1 : Primrec fun L : List (List ℕ) => L.getD (Nat.unpair ((L.length - 5) / 5)).1 [] :=
    (Primrec.list_getD []).comp Primrec.id (Primrec.fst.comp (Primrec.unpair.comp hq))
  have g2 : Primrec fun L : List (List ℕ) => L.getD (Nat.unpair ((L.length - 5) / 5)).2 [] :=
    (Primrec.list_getD []).comp Primrec.id (Primrec.snd.comp (Primrec.unpair.comp hq))
  have g3 : Primrec fun L : List (List ℕ) => L.getD ((L.length - 5) / 5) [] :=
    (Primrec.list_getD []).comp Primrec.id hq
  unfold subStep
  refine Primrec.ite (Primrec.nat_lt.comp hn (Primrec.const 5)) (Primrec.list_cons.comp hn (Primrec.const [])) ?_
  exact Primrec.ite (PrimrecPred.or (Primrec.eq.comp hk (Primrec.const 0)) (Primrec.eq.comp hk (Primrec.const 2)))
    (Primrec.list_cons.comp hn (Primrec.list_append.comp g1 g2)) (Primrec.list_cons.comp hn g3)

theorem primrec_subN : Primrec subN := by
  have : Primrec₂ fun (_ : Unit) (n : ℕ) => subN n := by
    refine Primrec.nat_strong_rec (fun _ n => subN n) (g := fun _ L => some (subStep L))
      (Primrec.option_some.comp (primrec_subStep.comp Primrec.snd)).to₂ ?_
    intro _ n
    congr 1
    rw [subN_eq n]
    unfold subStep
    simp only [List.length_map, List.length_range]
    by_cases h : n < 5
    · simp [h]
    · have hk : (n - 5) / 5 < n := by omega
      have h1 : (Nat.unpair ((n - 5) / 5)).1 < n := lt_of_le_of_lt (Nat.unpair_left_le _) hk
      have h2 : (Nat.unpair ((n - 5) / 5)).2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) hk
      simp only [h, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h1,
        List.getElem?_range h2, List.getElem?_range hk, Option.map_some, Option.getD_some]
  exact this.comp (Primrec.const ()) Primrec.id

/-- The subterms of a term. -/
def subT (t : T) : List T := (subN (code t)).map decode

theorem primrec_subT : Primrec subT :=
  Primrec.list_map (primrec_subN.comp primrec_code) (primrec_decode.comp Primrec.snd).to₂

theorem self_mem_subT (t : T) : t ∈ subT t :=
  List.mem_map.mpr ⟨code t, self_mem_subN _, decode_code t⟩

theorem subN_app (f : Fn) (args : Fin (arity f) → T) (i : Fin (arity f)) :
    ∀ c ∈ subN (code (args i)), c ∈ subN (code (GroundTerm.app f args)) := by
  intro c hc
  cases f with
  | p =>
    show c ∈ subN (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 0)
    rw [subN_binary (Or.inl rfl)]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ hc)
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ hc)
  | step =>
    show c ∈ subN (5 + 5 * code (args 0) + 1)
    rw [subN_unary (Or.inl rfl)]
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact List.mem_cons_of_mem _ hc
  | run =>
    show c ∈ subN (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 2)
    rw [subN_binary (Or.inr rfl)]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ hc)
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ hc)
  | s =>
    show c ∈ subN (5 + 5 * code (args 0) + 3)
    rw [subN_unary (Or.inr (Or.inl rfl))]
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact List.mem_cons_of_mem _ hc
  | sep =>
    show c ∈ subN (5 + 5 * code (args 0) + 4)
    rw [subN_unary (Or.inr (Or.inr rfl))]
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact List.mem_cons_of_mem _ hc

theorem mem_subT_of_arg {f : Fn} {args : Fin (arity f) → T} (i : Fin (arity f)) {s : T}
    (h : s ∈ subT (args i)) : s ∈ subT (GroundTerm.app f args) := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
  exact List.mem_map.mpr ⟨c, subN_app f args i c hc, rfl⟩

/-- **The values of the variables are subterms of the instance.** -/
theorem value_mem_subT (θ : ℕ → T) : ∀ (t : Term sig) (x : ℕ), x ∈ termVars t → θ x ∈ subT (termInst θ t)
  | .var y, x, h => by
    simp only [termVars, List.mem_singleton] at h
    subst h
    exact self_mem_subT _
  | .const _, x, h => by simp [termVars] at h
  | .app f args, x, h => by
    obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp h
    show θ x ∈ subT (GroundTerm.app f fun i => termInst θ (args i))
    exact mem_subT_of_arg (f := f) i (value_mem_subT θ (args i) x hi)

/-! ## Substitutions by position -/

theorem θN_data {xs : List ℕ} {vals : List T} (h : ∀ v ∈ vals, Data v) (x : ℕ) : Data (θN xs vals x) := by
  unfold θN
  rw [List.getD_eq_getElem?_getD]
  cases hv : vals[xs.idxOf x]? with
  | none => exact data_L
  | some v => exact h v (List.mem_of_getElem? hv)

theorem θN_left (θ : ℕ → T) (rest : List T) {ys : List ℕ} :
    ∀ {xs : List ℕ} {x : ℕ}, x ∈ xs → θN (xs ++ ys) (xs.map θ ++ rest) x = θ x
  | [], _, hx => absurd hx List.not_mem_nil
  | y :: xs, x, hx => by
    unfold θN
    simp only [List.cons_append, List.map_cons, List.idxOf_cons]
    by_cases e : x = y
    · subst e; simp
    · have e2 : (y == x) = false := by simp [Ne.symm e]
      rw [e2]
      have ih := θN_left θ rest (ys := ys) ((List.mem_cons.mp hx).resolve_left e)
      unfold θN at ih
      simpa using ih

theorem θN_right {ys : List ℕ} (d : T) :
    ∀ {xs : List ℕ} {vals : List T}, vals.length = xs.length → ∀ {x : ℕ}, x ∉ xs → x ∈ ys →
      θN (xs ++ ys) (vals ++ List.replicate ys.length d) x = d
  | [], [], _, x, _, hy => by
    unfold θN
    rw [List.getD_eq_getElem?_getD]
    simp only [List.nil_append]
    rw [List.getElem?_replicate]
    simp [List.idxOf_lt_length_iff.mpr hy]
  | [], _ :: _, h, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _ => by simp at h
  | y :: xs, v :: vals, h, x, hx, hy => by
    simp only [List.length_cons, add_left_inj] at h
    have ne : x ≠ y := fun e => hx (e ▸ List.mem_cons_self)
    have ih := θN_right d h (fun h' => hx (List.mem_cons_of_mem _ h')) hy
    unfold θN at ih ⊢
    simp only [List.cons_append, List.idxOf_cons]
    have e2 : (y == x) = false := by simp [Ne.symm ne]
    rw [e2]
    simpa using ih

/-! ## Tables -/

theorem head?_isSome_of_mem {α : Type} {l : List α} {a : α} (h : a ∈ l) : l.head?.isSome = true := by
  cases l with
  | nil => cases h
  | cons b l => rfl

/-! ## The root step -/

section Root

set_option linter.concreteInstances false

variable [LinearOrder (GroundTerm sig)] [WellFoundedLT (GroundTerm sig)] [GroundSimplification sig]

/- Equality of terms is decided through the order, so the tables live in this section too. -/

/-- The value listed for a term, or the term itself. -/
def lk (tab : List (T × T)) (s : T) : T := (tab.lookup s).getD s

/-- The term with its arguments replaced by their listed values. -/
def withLook (tab : List (T × T)) : T → T
  | .const c => .const c
  | .app f args => .app f fun i => lk tab (args i)

/-- The arguments of a term. -/
def argList : T → List T
  | .const _ => []
  | .app _ args => List.ofFn args

omit [WellFoundedLT (GroundTerm sig)] [GroundSimplification sig] in
theorem mem_of_lookup {tab : List (T × T)} {k v : T} (h : tab.lookup k = some v) : (k, v) ∈ tab := by
  obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.mp h
  simp

omit [WellFoundedLT (GroundTerm sig)] [GroundSimplification sig] in
theorem lookup_append_of_isSome {l₁ l₂ : List (T × T)} {k : T} (h : (l₁.lookup k).isSome = true) :
    (l₁ ++ l₂).lookup k = l₁.lookup k := by
  rw [List.lookup_append]
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp h
  rw [hm]
  rfl

omit [WellFoundedLT (GroundTerm sig)] [GroundSimplification sig] in
theorem withLook_congr {l₁ l₂ : List (T × T)} {t : T} (h : ∀ s ∈ argList t, l₁.lookup s = l₂.lookup s) :
    withLook l₁ t = withLook l₂ t := by
  cases t with
  | const c => rfl
  | app f args =>
    simp only [withLook, lk]
    congr 1
    funext i
    rw [h (args i) (List.mem_ofFn.mpr ⟨i, rfl⟩)]

omit [WellFoundedLT (GroundTerm sig)] in
/-- **Instances grow with the values of their variables.** -/
theorem termInst_le {θ θ' : ℕ → T} :
    ∀ t : Term sig, (∀ x ∈ termVars t, θ x ≤ θ' x) → termInst θ t ≤ termInst θ' t
  | .var x, h => h x (by simp [termVars])
  | .const _, _ => le_rfl
  | .app f args, h => app_mono f fun i =>
      termInst_le (args i) fun x hx => h x (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hx⟩)

/-- The values for the variables of an equation: the listed ones for its larger side, the least data
term for the others. -/
noncomputable def eqθ (e : Term sig × Term sig) (tup : List T) : ℕ → T :=
  θN (termVars e.1 ++ termVars e.2) (tup ++ List.replicate (termVars e.2).length leastData)

/-- An ordered instance of `e` at the root of `u`, with the values `tup` for the larger side. -/
noncomputable def tryEq (e : Term sig × Term sig) (u : T) (tup : List T) : Option T :=
  if (∀ v ∈ tup, Data v) ∧ termInst (eqθ e tup) e.1 = u ∧ termInst (eqθ e tup) e.2 < u then
    some (termInst (eqθ e tup) e.2) else none

/-- **An ordered instance at the root**, if there is one. -/
noncomputable def rootStep (F : List (VClause sig)) (u : T) : Option T :=
  ((unitEqs F).flatMap fun e => (tuplesOf (subT u) (termVars e.1).length).filterMap (tryEq e u)).head?

omit [GroundSimplification sig] in
theorem eqθ_data (e : Term sig × Term sig) {tup : List T} (h : ∀ v ∈ tup, Data v) (x : ℕ) :
    Data (eqθ e tup x) := by
  refine θN_data (fun v hv => ?_) x
  rcases List.mem_append.mp hv with hv | hv
  · exact h v hv
  · rw [List.eq_of_mem_replicate hv]; exact leastData_data

omit [GroundSimplification sig] in
theorem rootStep_sound {F : List (VClause sig)} {u v : T} (h : rootStep F u = some v) : OrdRule F u v := by
  unfold rootStep at h
  obtain ⟨e, he, hv⟩ := List.mem_flatMap.mp (List.mem_of_mem_head? h)
  obtain ⟨tup, -, ht⟩ := List.mem_filterMap.mp hv
  unfold tryEq at ht
  split at ht
  · next hc =>
    cases ht
    exact ⟨e, he, eqθ e tup, eqθ_data e hc.1, hc.2.1.symm, rfl, hc.2.2⟩
  · cases ht

theorem rootStep_complete {F : List (VClause sig)} {u v : T} (h : OrdRule F u v) : (rootStep F u).isSome := by
  obtain ⟨e, he, θ, hθ, rfl, rfl, hlt⟩ := h
  have htup : (termVars e.1).map θ ∈ tuplesOf (subT (termInst θ e.1)) (termVars e.1).length := by
    refine mem_tuplesOf.mpr ⟨by simp, fun w hw => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
    exact value_mem_subT θ e.1 x hx
  have hleft : termInst (eqθ e ((termVars e.1).map θ)) e.1 = termInst θ e.1 :=
    termInst_congr e.1 fun x hx => θN_left θ _ hx
  have hright : termInst (eqθ e ((termVars e.1).map θ)) e.2 ≤ termInst θ e.2 := by
    refine termInst_le e.2 fun x hx => ?_
    by_cases hx1 : x ∈ termVars e.1
    · exact (θN_left θ _ hx1).le
    · unfold eqθ
      rw [θN_right leastData (by simp) hx1 hx]
      exact leastData_le (hθ x)
  have hc : (∀ w ∈ (termVars e.1).map θ, Data w) ∧
      termInst (eqθ e ((termVars e.1).map θ)) e.1 = termInst θ e.1 ∧
      termInst (eqθ e ((termVars e.1).map θ)) e.2 < termInst θ e.1 :=
    ⟨fun w hw => by obtain ⟨x, -, rfl⟩ := List.mem_map.mp hw; exact hθ x, hleft, lt_of_le_of_lt hright hlt⟩
  have htry : tryEq e (termInst θ e.1) ((termVars e.1).map θ) =
      some (termInst (eqθ e ((termVars e.1).map θ)) e.2) := by
    unfold tryEq
    exact ite_eq_left_iff.mpr fun h => absurd hc h
  have hmem : termInst (eqθ e ((termVars e.1).map θ)) e.2 ∈ (unitEqs F).flatMap fun e' =>
      (tuplesOf (subT (termInst θ e.1)) (termVars e'.1).length).filterMap (tryEq e' (termInst θ e.1)) :=
    List.mem_flatMap.mpr ⟨e, he, List.mem_filterMap.mpr ⟨_, htup, htry⟩⟩
  unfold rootStep
  exact head?_isSome_of_mem hmem

/-! ## Tables of normal forms -/

/-- **A correct entry**: the arguments are listed, and the value is the listed value of the root step
from the term with listed arguments, or that term if there is no root step. -/
def entryOK (F : List (VClause sig)) (tab : List (T × T)) (e : T × T) : Prop :=
  (∀ s ∈ argList e.1, (tab.lookup s).isSome = true) ∧
    ((rootStep F (withLook tab e.1) = none ∧ e.2 = withLook tab e.1) ∨
      ((rootStep F (withLook tab e.1)).isSome = true ∧
        tab.lookup ((rootStep F (withLook tab e.1)).getD e.1) = some e.2))

/-- A table all of whose entries are correct. -/
def Valid (F : List (VClause sig)) (tab : List (T × T)) : Prop := ∀ e ∈ tab, entryOK F tab e

omit [WellFoundedLT (GroundTerm sig)] [GroundSimplification sig] in
/-- The term with listed arguments is reached by rewriting, and only its root can be rewritten, if
the listed values of the arguments are normal forms. -/
theorem withLook_spec {F : List (VClause sig)} {tab : List (T × T)} {t : T}
    (hk : ∀ s ∈ argList t, (tab.lookup s).isSome = true)
    (hN : ∀ s ∈ argList t, ∀ m, (s, m) ∈ tab → IsNormal (OrdRule F) s m) :
    ReflTransGen (Rw (OrdRule F)) t (withLook tab t) ∧
      ∀ w, Rw (OrdRule F) (withLook tab t) w → OrdRule F (withLook tab t) w := by
  cases t with
  | const c => exact ⟨.refl, fun w step => rw_const_root step⟩
  | app f args =>
    have hn : ∀ i, IsNormal (OrdRule F) (args i) (lk tab (args i)) := by
      intro i
      have hmem : args i ∈ argList (GroundTerm.app f args) := List.mem_ofFn.mpr ⟨i, rfl⟩
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (hk _ hmem)
      have := hN _ hmem m (mem_of_lookup hm)
      simpa [lk, hm] using this
    exact ⟨steps_args fun i => (hn i).1, fun w step => rw_root_of_args (fun i v => (hn i).2 v) step⟩

/-- **In a valid table every value is a normal form.** -/
theorem valid_normal {F : List (VClause sig)} {tab : List (T × T)} (hv : Valid F tab) :
    ∀ t n, (t, n) ∈ tab → IsNormal (OrdRule F) t n := by
  intro t
  induction t using WellFoundedLT.induction with
  | ind t ih =>
  intro n hmem
  have hok : entryOK F tab (t, n) := hv _ hmem
  obtain ⟨hargs, hroot⟩ := hok
  dsimp only at hargs hroot
  have hsub : ∀ s ∈ argList t, s < t := by
    cases t with
    | const c => simp [argList]
    | app f args =>
      intro s hs
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hs
      exact GroundSimplification.subterm f args i
  have hu := withLook_spec hargs fun s hs m hm => ih s (hsub s hs) m hm
  have hle : withLook tab t ≤ t := steps_le (ordRule_decreasing F) hu.1
  rcases hroot with ⟨hnone, rfl⟩ | ⟨hsome, hlook⟩
  · refine ⟨hu.1, fun w step => ?_⟩
    have := rootStep_complete (hu.2 w step)
    rw [hnone] at this
    cases this
  · obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.mp hsome
    rw [hv', Option.getD_some] at hlook
    have hrule := rootStep_sound hv'
    have hvlt : v < t := lt_of_lt_of_le (ordRule_decreasing F _ _ hrule) hle
    have hvn := ih v hvlt n (mem_of_lookup hlook)
    exact ⟨(hu.1.tail ⟨.hole, _, _, hrule, rfl, rfl⟩).trans hvn.1, hvn.2⟩

omit [GroundSimplification sig] in
theorem entryOK_append {F : List (VClause sig)} {tab extra : List (T × T)} {e : T × T}
    (h : entryOK F tab e) : entryOK F (tab ++ extra) e := by
  obtain ⟨hargs, hroot⟩ := h
  have hsame : withLook (tab ++ extra) e.1 = withLook tab e.1 :=
    withLook_congr fun s hs => lookup_append_of_isSome (hargs s hs)
  refine ⟨fun s hs => by rw [lookup_append_of_isSome (hargs s hs)]; exact hargs s hs, ?_⟩
  rw [hsame]
  rcases hroot with h1 | ⟨h2, h3⟩
  · exact Or.inl h1
  · refine Or.inr ⟨h2, ?_⟩
    rw [lookup_append_of_isSome (by rw [h3]; rfl), h3]

omit [GroundSimplification sig] in
theorem valid_append {F : List (VClause sig)} {tab extra : List (T × T)} (hv : Valid F tab)
    (hextra : ∀ e ∈ extra, entryOK F (tab ++ extra) e) : Valid F (tab ++ extra) := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact entryOK_append (hv e he)
  · exact hextra e he

/-- **Every term can be added to a valid table.** -/
theorem exists_extension (F : List (VClause sig)) : ∀ (t : T) (tab : List (T × T)), Valid F tab →
    ∃ extra, Valid F (tab ++ extra) ∧ ((tab ++ extra).lookup t).isSome = true := by
  intro t
  induction t using WellFoundedLT.induction with
  | ind t ih =>
  intro tab hv
  by_cases hk : (tab.lookup t).isSome = true
  · exact ⟨[], by simpa using hv, by simpa using hk⟩
  have hlist : ∀ ss : List T, (∀ s ∈ ss, s < t) → ∀ tab : List (T × T), Valid F tab →
      ∃ extra, Valid F (tab ++ extra) ∧ ∀ s ∈ ss, ((tab ++ extra).lookup s).isSome = true := by
    intro ss
    induction ss with
    | nil => intro _ tab hv; exact ⟨[], by simpa using hv, by simp⟩
    | cons s ss ihs =>
      intro hlt tab hv
      obtain ⟨e1, hv1, hk1⟩ := ih s (hlt s List.mem_cons_self) tab hv
      obtain ⟨e2, hv2, hk2⟩ := ihs (fun s' hs' => hlt s' (List.mem_cons_of_mem _ hs')) (tab ++ e1) hv1
      refine ⟨e1 ++ e2, by simpa using hv2, fun s' hs' => ?_⟩
      rw [← List.append_assoc]
      rcases List.mem_cons.mp hs' with rfl | hs'
      · rw [lookup_append_of_isSome hk1]; exact hk1
      · exact hk2 s' hs'
  have hsub : ∀ s ∈ argList t, s < t := by
    cases t with
    | const c => simp [argList]
    | app f args =>
      intro s hs
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hs
      exact GroundSimplification.subterm f args i
  obtain ⟨e1, hv1, hk1⟩ := hlist (argList t) hsub tab hv
  have hu := withLook_spec hk1 fun s _ m hm => valid_normal hv1 s m hm
  have hle : withLook (tab ++ e1) t ≤ t := steps_le (ordRule_decreasing F) hu.1
  have hk1' : ∀ (rest : List (T × T)), ∀ s ∈ argList t, ((tab ++ e1 ++ rest).lookup s).isSome = true :=
    fun rest s hs => by rw [lookup_append_of_isSome (hk1 s hs)]; exact hk1 s hs
  have hsame : ∀ (rest : List (T × T)), withLook (tab ++ e1 ++ rest) t = withLook (tab ++ e1) t :=
    fun rest => withLook_congr fun s hs => lookup_append_of_isSome (hk1 s hs)
  by_cases hk' : ((tab ++ e1).lookup t).isSome = true
  · exact ⟨e1, hv1, hk'⟩
  have hnew : ∀ (rest : List (T × T)) (n : T), ((tab ++ e1 ++ rest ++ [(t, n)]).lookup t).isSome = true ∨
      ((tab ++ e1 ++ rest).lookup t).isSome = true := by
    intro rest n
    by_cases h : ((tab ++ e1 ++ rest).lookup t).isSome = true
    · exact Or.inr h
    · left
      rw [List.lookup_append]
      cases hl : (tab ++ e1 ++ rest).lookup t with
      | some x => rw [hl] at h; exact absurd rfl h
      | none => simp
  cases hr : rootStep F (withLook (tab ++ e1) t) with
  | none =>
    refine ⟨e1 ++ [(t, withLook (tab ++ e1) t)], ?_, ?_⟩
    · rw [← List.append_assoc]
      refine valid_append hv1 fun e he => ?_
      rw [List.mem_singleton] at he
      subst he
      refine ⟨hk1' _, Or.inl ⟨?_, ?_⟩⟩
      · rw [hsame]; exact hr
      · rw [hsame]
    · rw [← List.append_assoc]
      rcases hnew [] (withLook (tab ++ e1) t) with h | h
      · simpa using h
      · exact absurd (by simpa using h) hk'
  | some v =>
    have hvt : v < t := lt_of_lt_of_le (ordRule_decreasing F _ _ (rootStep_sound hr)) hle
    obtain ⟨e2, hv2, hk2⟩ := ih v hvt (tab ++ e1) hv1
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hk2
    refine ⟨e1 ++ e2 ++ [(t, n)], ?_, ?_⟩
    · rw [← List.append_assoc, ← List.append_assoc]
      refine valid_append hv2 fun e he => ?_
      rw [List.mem_singleton] at he
      subst he
      refine ⟨?_, Or.inr ⟨?_, ?_⟩⟩
      · intro s hs
        rw [List.append_assoc, List.append_assoc, ← List.append_assoc tab]
        exact hk1' _ s hs
      · rw [List.append_assoc, List.append_assoc, ← List.append_assoc tab, hsame, hr]; rfl
      · rw [List.append_assoc, List.append_assoc, ← List.append_assoc tab, hsame, hr, Option.getD_some,
          ← List.append_assoc, lookup_append_of_isSome hk2, hn]
    · rw [← List.append_assoc, ← List.append_assoc]
      rcases hnew e2 n with h | h
      · exact h
      · rw [lookup_append_of_isSome h]; exact h

/-! ## Primitive recursion -/

/-- `withLook` through numbers. -/
def withLookC (tab : List (T × T)) (t : T) : T :=
  if code t < 5 then t
  else build ((code t - 5) % 5) (lk tab (decode (Nat.unpair ((code t - 5) / 5)).1))
    (lk tab (decode (Nat.unpair ((code t - 5) / 5)).2)) (lk tab (decode ((code t - 5) / 5)))

/-- `argList` through numbers. -/
def argListC (t : T) : List T :=
  if code t < 5 then []
  else if (code t - 5) % 5 = 0 ∨ (code t - 5) % 5 = 2 then
    [decode (Nat.unpair ((code t - 5) / 5)).1, decode (Nat.unpair ((code t - 5) / 5)).2]
  else [decode ((code t - 5) / 5)]

omit [WellFoundedLT (GroundTerm sig)] [GroundSimplification sig] in
theorem withLook_eq (tab : List (T × T)) (t : T) : withLook tab t = withLookC tab t := by
  cases t with
  | const c =>
    simp only [withLookC, show code (GroundTerm.const c : T) < 5 from conIndex_lt c, ↓reduceIte]
    rfl
  | app f args =>
    cases f with
    | p =>
      have hc : code (GroundTerm.app Fn.p args : T) = 5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 0 := rfl
      unfold withLookC
      rw [hc]
      simp only [show ¬ (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 0 < 5) by omega, ↓reduceIte,
        show (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 0 - 5) % 5 = 0 by omega,
        show (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 0 - 5) / 5 =
          Nat.pair (code (args 0)) (code (args 1)) by omega, Nat.unpair_pair, decode_code]
      simp only [build, withLook]
      unfold P
      congr 1; funext i; fin_cases i <;> rfl
    | step =>
      have hc : code (GroundTerm.app Fn.step args : T) = 5 + 5 * code (args 0) + 1 := rfl
      unfold withLookC
      rw [hc]
      simp only [show ¬ (5 + 5 * code (args 0) + 1 < 5) by omega, ↓reduceIte,
        show (5 + 5 * code (args 0) + 1 - 5) % 5 = 1 by omega,
        show (5 + 5 * code (args 0) + 1 - 5) / 5 = code (args 0) by omega, decode_code]
      simp only [build, withLook]
      unfold St
      congr 1; funext i; fin_cases i; rfl
    | run =>
      have hc : code (GroundTerm.app Fn.run args : T) = 5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 2 := rfl
      unfold withLookC
      rw [hc]
      simp only [show ¬ (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 2 < 5) by omega, ↓reduceIte,
        show (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 2 - 5) % 5 = 2 by omega,
        show (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 2 - 5) / 5 =
          Nat.pair (code (args 0)) (code (args 1)) by omega, Nat.unpair_pair, decode_code]
      simp only [build, withLook]
      unfold Rn
      congr 1; funext i; fin_cases i <;> rfl
    | s =>
      have hc : code (GroundTerm.app Fn.s args : T) = 5 + 5 * code (args 0) + 3 := rfl
      unfold withLookC
      rw [hc]
      simp only [show ¬ (5 + 5 * code (args 0) + 3 < 5) by omega, ↓reduceIte,
        show (5 + 5 * code (args 0) + 3 - 5) % 5 = 3 by omega,
        show (5 + 5 * code (args 0) + 3 - 5) / 5 = code (args 0) by omega, decode_code]
      simp only [build, withLook]
      unfold Sc
      congr 1; funext i; fin_cases i; rfl
    | sep =>
      have hc : code (GroundTerm.app Fn.sep args : T) = 5 + 5 * code (args 0) + 4 := rfl
      unfold withLookC
      rw [hc]
      simp only [show ¬ (5 + 5 * code (args 0) + 4 < 5) by omega, ↓reduceIte,
        show (5 + 5 * code (args 0) + 4 - 5) % 5 = 4 by omega,
        show (5 + 5 * code (args 0) + 4 - 5) / 5 = code (args 0) by omega, decode_code]
      simp only [build, withLook]
      unfold Sp
      congr 1; funext i; fin_cases i; rfl

omit [LinearOrder (GroundTerm sig)] [WellFoundedLT (GroundTerm sig)] [GroundSimplification sig] in
theorem argList_eq (t : T) : argList t = argListC t := by
  cases t with
  | const c =>
    simp only [argListC, show code (GroundTerm.const c : T) < 5 from conIndex_lt c, ↓reduceIte]
    rfl
  | app f args =>
    cases f with
    | p =>
      have hc : code (GroundTerm.app Fn.p args : T) = 5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 0 := rfl
      unfold argListC
      rw [hc]
      simp only [show ¬ (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 0 < 5) by omega, ↓reduceIte,
        show (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 0 - 5) % 5 = 0 by omega,
        show (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 0 - 5) / 5 =
          Nat.pair (code (args 0)) (code (args 1)) by omega, Nat.unpair_pair, decode_code, true_or]
      simp [argList, List.ofFn_succ]
    | step =>
      have hc : code (GroundTerm.app Fn.step args : T) = 5 + 5 * code (args 0) + 1 := rfl
      unfold argListC
      rw [hc]
      simp only [show ¬ (5 + 5 * code (args 0) + 1 < 5) by omega, ↓reduceIte,
        show (5 + 5 * code (args 0) + 1 - 5) % 5 = 1 by omega,
        show (5 + 5 * code (args 0) + 1 - 5) / 5 = code (args 0) by omega, decode_code]
      simp [argList, List.ofFn_succ]
    | run =>
      have hc : code (GroundTerm.app Fn.run args : T) = 5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 2 := rfl
      unfold argListC
      rw [hc]
      simp only [show ¬ (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 2 < 5) by omega, ↓reduceIte,
        show (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 2 - 5) % 5 = 2 by omega,
        show (5 + 5 * Nat.pair (code (args 0)) (code (args 1)) + 2 - 5) / 5 =
          Nat.pair (code (args 0)) (code (args 1)) by omega, Nat.unpair_pair, decode_code, or_true]
      simp [argList, List.ofFn_succ]
    | s =>
      have hc : code (GroundTerm.app Fn.s args : T) = 5 + 5 * code (args 0) + 3 := rfl
      unfold argListC
      rw [hc]
      simp only [show ¬ (5 + 5 * code (args 0) + 3 < 5) by omega, ↓reduceIte,
        show (5 + 5 * code (args 0) + 3 - 5) % 5 = 3 by omega,
        show (5 + 5 * code (args 0) + 3 - 5) / 5 = code (args 0) by omega, decode_code]
      simp [argList, List.ofFn_succ]
    | sep =>
      have hc : code (GroundTerm.app Fn.sep args : T) = 5 + 5 * code (args 0) + 4 := rfl
      unfold argListC
      rw [hc]
      simp only [show ¬ (5 + 5 * code (args 0) + 4 < 5) by omega, ↓reduceIte,
        show (5 + 5 * code (args 0) + 4 - 5) % 5 = 4 by omega,
        show (5 + 5 * code (args 0) + 4 - 5) / 5 = code (args 0) by omega, decode_code]
      simp [argList, List.ofFn_succ]

omit [WellFoundedLT (GroundTerm sig)] [GroundSimplification sig] in
theorem primrec_lk : Primrec₂ lk :=
  (Primrec.option_getD.comp (Primrec.listLookup.comp Primrec.snd Primrec.fst) Primrec.snd).to₂

omit [WellFoundedLT (GroundTerm sig)] [GroundSimplification sig] in
theorem primrec_withLook : Primrec₂ withLook := by
  have hc : Primrec fun x : List (T × T) × T => code x.2 := primrec_code.comp Primrec.snd
  have hq : Primrec fun x : List (T × T) × T => (code x.2 - 5) / 5 :=
    Primrec.nat_div.comp (Primrec.nat_sub.comp hc (Primrec.const 5)) (Primrec.const 5)
  have hk : Primrec fun x : List (T × T) × T => (code x.2 - 5) % 5 :=
    Primrec.nat_mod.comp (Primrec.nat_sub.comp hc (Primrec.const 5)) (Primrec.const 5)
  have l1 : Primrec fun x : List (T × T) × T => lk x.1 (decode (Nat.unpair ((code x.2 - 5) / 5)).1) :=
    primrec_lk.comp Primrec.fst (primrec_decode.comp (Primrec.fst.comp (Primrec.unpair.comp hq)))
  have l2 : Primrec fun x : List (T × T) × T => lk x.1 (decode (Nat.unpair ((code x.2 - 5) / 5)).2) :=
    primrec_lk.comp Primrec.fst (primrec_decode.comp (Primrec.snd.comp (Primrec.unpair.comp hq)))
  have l3 : Primrec fun x : List (T × T) × T => lk x.1 (decode ((code x.2 - 5) / 5)) :=
    primrec_lk.comp Primrec.fst (primrec_decode.comp hq)
  have hb : Primrec fun x : List (T × T) × T => build ((code x.2 - 5) % 5)
      (lk x.1 (decode (Nat.unpair ((code x.2 - 5) / 5)).1)) (lk x.1 (decode (Nat.unpair ((code x.2 - 5) / 5)).2))
      (lk x.1 (decode ((code x.2 - 5) / 5))) :=
    primrec_build.comp (Primrec.pair hk (Primrec.pair l1 (Primrec.pair l2 l3)))
  refine (Primrec.ite (Primrec.nat_lt.comp hc (Primrec.const 5)) Primrec.snd hb).of_eq fun x => ?_
  rw [withLook_eq]
  rfl

omit [LinearOrder (GroundTerm sig)] [WellFoundedLT (GroundTerm sig)] [GroundSimplification sig] in
theorem primrec_argList : Primrec argList := by
  have hc : Primrec fun t : T => code t := primrec_code
  have hq : Primrec fun t : T => (code t - 5) / 5 :=
    Primrec.nat_div.comp (Primrec.nat_sub.comp hc (Primrec.const 5)) (Primrec.const 5)
  have hk : Primrec fun t : T => (code t - 5) % 5 :=
    Primrec.nat_mod.comp (Primrec.nat_sub.comp hc (Primrec.const 5)) (Primrec.const 5)
  have d1 : Primrec fun t : T => decode (Nat.unpair ((code t - 5) / 5)).1 :=
    primrec_decode.comp (Primrec.fst.comp (Primrec.unpair.comp hq))
  have d2 : Primrec fun t : T => decode (Nat.unpair ((code t - 5) / 5)).2 :=
    primrec_decode.comp (Primrec.snd.comp (Primrec.unpair.comp hq))
  have d3 : Primrec fun t : T => decode ((code t - 5) / 5) := primrec_decode.comp hq
  refine (Primrec.ite (Primrec.nat_lt.comp hc (Primrec.const 5)) (Primrec.const [])
    (Primrec.ite (PrimrecPred.or (Primrec.eq.comp hk (Primrec.const 0)) (Primrec.eq.comp hk (Primrec.const 2)))
      (Primrec.list_cons.comp d1 (Primrec.list_cons.comp d2 (Primrec.const [])))
      (Primrec.list_cons.comp d3 (Primrec.const [])))).of_eq fun t => ?_
  rw [argList_eq]
  rfl

section Effective

variable (hlt : PrimrecRel fun a b : T => a < b)
include hlt

omit [GroundSimplification sig] in
theorem primrec_tryEq (e : Term sig × Term sig) : Primrec₂ (tryEq e) := by
  have hθ : ∀ t : Term sig, Primrec fun tup : List T => termInst (eqθ e tup) t := fun t =>
    (primrec_termInst (termVars e.1 ++ termVars e.2) t).comp (Primrec.list_append.comp Primrec.id (Primrec.const _))
  have hd : PrimrecPred fun p : T × List T => ∀ v ∈ p.2, Data v :=
    (PrimrecPred.forall_mem_list primrecPred_data).comp Primrec.snd
  have h1 : Primrec fun p : T × List T => termInst (eqθ e p.2) e.1 := (hθ e.1).comp Primrec.snd
  have h2 : Primrec fun p : T × List T => termInst (eqθ e p.2) e.2 := (hθ e.2).comp Primrec.snd
  exact Primrec.ite (PrimrecPred.and hd (PrimrecPred.and (Primrec.eq.comp h1 Primrec.fst) (PrimrecRel.comp hlt h2 Primrec.fst)))
    (Primrec.option_some.comp h2) (Primrec.const none)

omit [GroundSimplification sig] in
theorem primrec_rootStep (F : List (VClause sig)) : Primrec (rootStep F) := by
  unfold rootStep
  refine Primrec.list_head?.comp ?_
  refine primrec_flatMap_const (fun e u => (tuplesOf (subT u) (termVars e.1).length).filterMap (tryEq e u))
    (unitEqs F) fun e _ => ?_
  exact Primrec.listFilterMap ((primrec_tuplesOf _).comp primrec_subT) (primrec_tryEq hlt e)

omit [GroundSimplification sig] in
theorem primrecRel_entryOK (F : List (VClause sig)) : PrimrecRel (entryOK F) := by
  have hw : Primrec fun p : List (T × T) × (T × T) => withLook p.1 p.2.1 :=
    primrec_withLook.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  have hr : Primrec fun p : List (T × T) × (T × T) => rootStep F (withLook p.1 p.2.1) :=
    (primrec_rootStep hlt F).comp hw
  have hR : PrimrecRel fun (s : T) (p : List (T × T) × (T × T)) => (p.1.lookup s).isSome = true :=
    Primrec.eq.comp (Primrec.option_isSome.comp (Primrec.listLookup.comp Primrec.fst (Primrec.fst.comp Primrec.snd)))
      (Primrec.const true)
  have hargs : PrimrecPred fun p : List (T × T) × (T × T) => ∀ s ∈ argList p.2.1, (p.1.lookup s).isSome = true :=
    PrimrecRel.comp (PrimrecRel.forall_mem_list hR) (primrec_argList.comp (Primrec.fst.comp Primrec.snd)) Primrec.id
  have first : PrimrecPred fun p : List (T × T) × (T × T) =>
      rootStep F (withLook p.1 p.2.1) = none ∧ p.2.2 = withLook p.1 p.2.1 :=
    PrimrecPred.and (Primrec.eq.comp hr (Primrec.const none)) (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) hw)
  have second : PrimrecPred fun p : List (T × T) × (T × T) =>
      (rootStep F (withLook p.1 p.2.1)).isSome = true ∧
        p.1.lookup ((rootStep F (withLook p.1 p.2.1)).getD p.2.1) = some p.2.2 :=
    PrimrecPred.and (Primrec.eq.comp (Primrec.option_isSome.comp hr) (Primrec.const true))
      (Primrec.eq.comp (Primrec.listLookup.comp (Primrec.option_getD.comp hr (Primrec.fst.comp Primrec.snd)) Primrec.fst)
        (Primrec.option_some.comp (Primrec.snd.comp Primrec.snd)))
  exact (PrimrecPred.and hargs (PrimrecPred.or first second)).of_eq fun _ => Iff.rfl

omit [GroundSimplification sig] in
theorem primrecPred_valid (F : List (VClause sig)) : PrimrecPred (Valid F) := by
  have hR : PrimrecRel fun (e : T × T) (tab : List (T × T)) => entryOK F tab e :=
    PrimrecRel.comp (primrecRel_entryOK hlt F) Primrec.snd Primrec.fst
  exact (PrimrecRel.comp (PrimrecRel.forall_mem_list hR) Primrec.id Primrec.id).of_eq fun _ => Iff.rfl

end Effective

/-! ## The decision -/

open Classical in
/-- The answer of the table with number `k` to whether `p.1` and `p.2` are equal in the model, if it
is valid and lists both. -/
noncomputable def ans (F : List (VClause sig)) (p : T × T) (k : ℕ) : Option Bool :=
  (Encodable.decode k : Option (List (T × T))).bind fun tab =>
    if Valid F tab ∧ (tab.lookup p.1).isSome = true ∧ (tab.lookup p.2).isSome = true then
      some (decide (tab.lookup p.1 = tab.lookup p.2)) else none

omit [GroundSimplification sig] in
theorem primrec_ans (hlt : PrimrecRel fun a b : T => a < b) (F : List (VClause sig)) : Primrec₂ (ans F) := by
  classical
  have hv : PrimrecPred fun x : ((T × T) × ℕ) × List (T × T) => Valid F x.2 :=
    (primrecPred_valid hlt F).comp Primrec.snd
  have l1 : Primrec fun x : ((T × T) × ℕ) × List (T × T) => x.2.lookup x.1.1.1 :=
    Primrec.listLookup.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
  have l2 : Primrec fun x : ((T × T) × ℕ) × List (T × T) => x.2.lookup x.1.1.2 :=
    Primrec.listLookup.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
  have hc : PrimrecPred fun x : ((T × T) × ℕ) × List (T × T) =>
      Valid F x.2 ∧ (x.2.lookup x.1.1.1).isSome = true ∧ (x.2.lookup x.1.1.2).isSome = true :=
    PrimrecPred.and hv (PrimrecPred.and (Primrec.eq.comp (Primrec.option_isSome.comp l1) (Primrec.const true))
      (Primrec.eq.comp (Primrec.option_isSome.comp l2) (Primrec.const true)))
  have hb : Primrec fun x : ((T × T) × ℕ) × List (T × T) => decide (x.2.lookup x.1.1.1 = x.2.lookup x.1.1.2) :=
    (Primrec.eq.comp l1 l2).decide
  have hg : Primrec₂ fun (y : (T × T) × ℕ) (tab : List (T × T)) =>
      if Valid F tab ∧ (tab.lookup y.1.1).isSome = true ∧ (tab.lookup y.1.2).isSome = true then
        some (decide (tab.lookup y.1.1 = tab.lookup y.1.2)) else none :=
    Primrec.ite hc (Primrec.option_some.comp hb) (Primrec.const none)
  exact Primrec.option_bind (Primrec.decode.comp Primrec.snd) hg

variable {S : Selection T} {F : List (VClause sig)}

/-- **After negative selection the model is computable.** If the comparison is primitive recursive,
a negative literal is selected in every clause that has one, and the data instances of `F` are Horn
clauses, saturated and without the empty clause, then equality in their model is decidable by a
program. -/
theorem computable_units (hlt : PrimrecRel fun a b : T => a < b)
    (horn : ∀ C ∈ instances Data F, (C.filter fun L => L.negative = false).card ≤ 1)
    (picks : ∀ C ∈ instances Data F, (∃ L ∈ C, L.negative = true) → S.sel C ≠ none)
    (saturated : SelSaturated S (instances Data F)) (noEmpty : (0 : Clause T) ∉ instances Data F) :
    ComputablePred fun p : T × T => (candidateModel (dataUnits F)).rel p.1 p.2 := by
  classical
  let g : T × T → Bool := fun p => decide ((candidateModel (dataUnits F)).rel p.1 p.2)
  have key : ∀ p, g p ∈ Nat.rfindOpt (ans F p) := by
    intro p
    obtain ⟨e1, hv1, hk1⟩ := exists_extension F p.1 [] (fun e he => by cases he)
    obtain ⟨e2, hv2, hk2⟩ := exists_extension F p.2 ([] ++ e1) hv1
    have hk1' : (([] ++ e1 ++ e2).lookup p.1).isSome = true := by rw [lookup_append_of_isSome hk1]; exact hk1
    have hdom : (Nat.rfindOpt (ans F p)).Dom := by
      refine Nat.rfindOpt_dom.mpr ⟨Encodable.encode ([] ++ e1 ++ e2),
        decide ((([] ++ e1 ++ e2).lookup p.1) = (([] ++ e1 ++ e2).lookup p.2)), ?_⟩
      show ans F p (Encodable.encode ([] ++ e1 ++ e2)) = _
      unfold ans
      rw [Encodable.encodek, Option.bind_some]
      exact ite_eq_left_iff.mpr fun h => absurd ⟨hv2, hk1', hk2⟩ h
    have hspec : ∀ b ∈ Nat.rfindOpt (ans F p), b = g p := by
      intro b hb
      obtain ⟨k, hk⟩ := Nat.rfindOpt_spec hb
      unfold ans at hk
      cases hd : (Encodable.decode k : Option (List (T × T))) with
      | none => rw [hd] at hk; cases hk
      | some tab =>
        rw [hd, Option.bind_some] at hk
        split at hk
        · next hc =>
          obtain ⟨hv, hs1, hs2⟩ := hc
          obtain ⟨n1, hn1⟩ := Option.isSome_iff_exists.mp hs1
          obtain ⟨n2, hn2⟩ := Option.isSome_iff_exists.mp hs2
          have h1 := valid_normal hv _ _ (mem_of_lookup hn1)
          have h2 := valid_normal hv _ _ (mem_of_lookup hn2)
          have := joins_iff_ordNormal horn picks saturated noEmpty h1 h2
          cases hk
          simp only [g, hn1, hn2, Option.some.injEq]
          rw [candidateModel_rel]
          exact decide_eq_decide.mpr this.symm
        · cases hk
    obtain ⟨b, hb⟩ : ∃ b, b ∈ Nat.rfindOpt (ans F p) := ⟨_, Part.get_mem hdom⟩
    rw [← hspec b hb]
    exact hb
  have hg : Computable g := Partrec.of_eq_tot (Partrec.rfindOpt (primrec_ans hlt F).to_comp) key
  exact ComputablePred.computable_iff.mpr ⟨g, hg, by funext p; simp [g]⟩

/-- **Negative selection does not finish on the universal machine**, for any order of the calculus
with a primitive recursive comparison. If a negative literal is selected in every clause that has one
and the data instances of `F` are Horn clauses that imply the clocked theory of the universal machine,
they are not saturated, or contain the empty clause. -/
theorem no_saturation_negative (hlt : PrimrecRel fun a b : T => a < b)
    (horn : ∀ C ∈ instances Data F, (C.filter fun L => L.negative = false).card ≤ 1)
    (picks : ∀ C ∈ instances Data F, (∃ L ∈ C, L.negative = true) → S.sel C ≠ none)
    (hF : ∀ I : Congruence sig,
      (∀ C ∈ instances Data F, Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.Models I.rel C) →
        Theory machine ⟨true, true, true⟩ (quotient I)) :
    ¬ (SelSaturated S (instances Data F) ∧ (0 : Clause T) ∉ instances Data F) := by
  rintro ⟨saturated, noEmpty⟩
  have theory := hF (candidateModel (dataUnits F)) (horn_negative_selection horn picks saturated noEmpty)
  obtain ⟨q, hq, hno⟩ := machine_no_computable_answers
  apply hno _ ((models_iff _).mpr theory)
  obtain ⟨f, hf, hfe⟩ := ComputablePred.computable_iff.mp (computable_units hlt horn picks saturated noEmpty)
  have hemb : Computable emb := ClockedMachine.computable_treeRec primrec_P.to_comp rfl fun _ _ => rfl
  refine ComputablePred.computable_iff.mpr
    ⟨fun e => f (Sp (emb (q e)), Tt), hf.comp ((primrec_Sp.to_comp.comp (hemb.comp hq.to_comp)).pair
      (Computable.const Tt)), ?_⟩
  funext e
  rw [← congrFun hfe (Sp (emb (q e)), Tt), quotient_term]
  rfl

end Root

end Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses

#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses.valid_normal
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses.exists_extension
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses.computable_units
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses.no_saturation_negative
