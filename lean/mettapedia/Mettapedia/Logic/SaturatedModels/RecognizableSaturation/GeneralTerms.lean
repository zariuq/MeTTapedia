module

public import Mettapedia.Logic.LP.Core
public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.CandidateInstances
public import Mathlib.Computability.Primrec.List
public import Mathlib.Logic.Equiv.List

/-!
# Numbering the ground terms of a finite signature

For a signature whose constants and function symbols are numbered (`FiniteSig`), a ground term is numbered
by parity: `2·c` for the constant `c`, `2·⟨f, ⌜args⌝⟩ + 1` for an application, where `⌜args⌝` numbers the
list of the numbers of the arguments (`code`). Decoding reads a number back (`decodeT`), through a list of
optional arguments, so that no cast of arities is needed. Both directions are inverse
(`decodeT_code`, `code_of_decodeT`). The numbers of terms are recognized by a primitive recursive test
(`valid`, `valid_iff`), so the terms are equivalent to a primitive recursive set of numbers and inherit a
`Primcodable` structure in which `code` is primitive recursive (`primcodable`, `primrec_code`).
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.Logic.LP (LPSignature GroundTerm Term)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition (termInst termVars)

namespace Mettapedia.Logic.SaturatedModels.RecognizableSaturation.GeneralTerms

/-! ## Lists of numbers -/

/-- The list of numbers with number `m`. -/
def listOf (m : ℕ) : List ℕ := (Encodable.decode m : Option (List ℕ)).getD []

theorem listOf_encode (l : List ℕ) : listOf (Encodable.encode l) = l := by
  simp [listOf]

theorem listOf_eq (m : ℕ) : listOf m = Denumerable.ofNat (List ℕ) m := by
  simp [listOf, Denumerable.decode_eq_ofNat]

theorem encode_listOf (m : ℕ) : Encodable.encode (listOf m) = m := by
  rw [listOf_eq, Denumerable.encode_ofNat]

theorem listOf_succ (v : ℕ) : listOf (v + 1) = (Nat.unpair v).1 :: listOf (Nat.unpair v).2 := by
  rw [listOf_eq, listOf_eq, Denumerable.list_ofNat_succ, Denumerable.ofNat_nat]

/-- **Each number in a list is below the list's number.** -/
theorem lt_of_mem_listOf (m : ℕ) : ∀ {c : ℕ}, c ∈ listOf m → c < m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro c h
  cases m with
  | zero => simp [listOf] at h
  | succ v =>
    rw [listOf_succ] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.lt_succ_of_le (Nat.unpair_left_le v)
    · exact lt_of_lt_of_le (ih _ (Nat.lt_succ_of_le (Nat.unpair_right_le v)) h)
        (Nat.le_succ_of_le (Nat.unpair_right_le v))

theorem all_congr_mem {α : Type*} {l : List α} {p q : α → Bool} (h : ∀ c ∈ l, p c = q c) :
    l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.all_cons, h a (by simp), ih fun c hc => h c (by simp [hc])]

theorem primrec_listOf : Primrec listOf :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const [])

/-! ## Recursion on numbers -/

/-- The numbers of the arguments of the term with number `n`. -/
def kidsN (n : ℕ) : List ℕ := if n % 2 = 0 then [] else listOf (Nat.unpair (n / 2)).2

theorem lt_of_mem_kidsN {n c : ℕ} (h : c ∈ kidsN n) : c < n := by
  unfold kidsN at h
  split at h
  · simp at h
  · exact lt_of_lt_of_le (lt_of_mem_listOf _ h) (le_trans (Nat.unpair_right_le _) (Nat.div_le_self _ _))

theorem primrec_kidsN : Primrec kidsN :=
  Primrec.ite (PrimrecPred.comp Primrec.eq (Primrec.pair (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
    (Primrec.const 0))) (Primrec.const []) (primrec_listOf.comp (Primrec.snd.comp (Primrec.unpair.comp
      (Primrec.nat_div.comp Primrec.id (Primrec.const 2)))))

/-- **Recursion on numbers of terms**: the step sees the number and the values at the arguments. -/
def foldN {β : Type*} (g : ℕ → List β → β) (n : ℕ) : β :=
  g n ((kidsN n).attach.map fun c => foldN g c.1)
termination_by n
decreasing_by exact lt_of_mem_kidsN c.2

theorem foldN_eq {β : Type*} (g : ℕ → List β → β) (n : ℕ) : foldN g n = g n ((kidsN n).map (foldN g)) := by
  rw [foldN]
  simp only [List.attach_map_val]

/-- **Recursion on numbers is primitive recursive** when its step is. -/
theorem primrec_foldN {α β : Type*} [Primcodable α] [Primcodable β] [Inhabited β] {g : α → ℕ → List β → β}
    (hg : Primrec fun p : α × ℕ × List β => g p.1 p.2.1 p.2.2) : Primrec₂ fun a n => foldN (g a) n := by
  refine Primrec.nat_strong_rec (fun a n => foldN (g a) n)
    (g := fun a L => some (g a L.length ((kidsN L.length).map fun c => L.getD c default))) ?_ ?_
  · have hl : Primrec fun q : α × List β => q.2.length := Primrec.list_length.comp Primrec.snd
    have hk : Primrec fun q : α × List β => (kidsN q.2.length).map fun c => q.2.getD c default :=
      Primrec.list_map (primrec_kidsN.comp hl) ((Primrec.list_getD default).comp (Primrec.snd.comp Primrec.fst)
        Primrec.snd)
    exact (Primrec.option_some.comp (hg.comp (Primrec.pair Primrec.fst (Primrec.pair hl hk)))).to₂
  · intro a n
    simp only [List.length_map, List.length_range, Option.some.injEq]
    rw [foldN_eq]
    congr 1
    apply List.map_congr_left
    intro c hc
    simp [List.getD_eq_getElem?_getD, lt_of_mem_kidsN hc]

/-! ## Arguments, rebuilding, subterms -/

section Terms

variable {σ : LPSignature}

/-- The arguments of a term. -/
def argList : GroundTerm σ → List (GroundTerm σ)
  | .const _ => []
  | .app _ args => List.ofFn args

/-- The term with its arguments replaced by the entries of a list of the right length; unchanged
otherwise. -/
def replaceArgs : GroundTerm σ → List (GroundTerm σ) → GroundTerm σ
  | .const c, _ => .const c
  | .app f args, l =>
    if h : l.length = σ.functionArity f then .app f fun i => l[i.val]'(by rw [h]; exact i.isLt) else .app f args

theorem replaceArgs_map (g : GroundTerm σ → GroundTerm σ) : ∀ t : GroundTerm σ,
    replaceArgs t ((argList t).map g) = match t with
      | .const c => .const c
      | .app f args => .app f fun i => g (args i)
  | .const _ => rfl
  | .app f args => by
    have hl : ((argList (.app f args)).map g).length = σ.functionArity f := by simp [argList]
    rw [replaceArgs, dite_eq_left hl]
    congr 1
    funext i
    simp [argList]

/-- The subterms of a term, itself first. -/
def subterms : GroundTerm σ → List (GroundTerm σ)
  | .const c => [.const c]
  | .app f args => .app f args :: (List.ofFn fun i => subterms (args i)).flatten

theorem self_mem_subterms (t : GroundTerm σ) : t ∈ subterms t := by
  cases t <;> simp [subterms]

theorem mem_subterms_of_arg {f : σ.functionSymbols} {args : Fin (σ.functionArity f) → GroundTerm σ}
    (i : Fin (σ.functionArity f)) {s : GroundTerm σ} (h : s ∈ subterms (args i)) :
    s ∈ subterms (.app f args) := by
  simp only [subterms, List.mem_cons, List.mem_flatten, List.mem_ofFn]
  exact Or.inr ⟨_, ⟨i, rfl⟩, h⟩

theorem subterms_trans : ∀ {t s u : GroundTerm σ}, s ∈ subterms t → u ∈ subterms s → u ∈ subterms t
  | .const c, s, u, hs, hu => by simp only [subterms, List.mem_singleton] at hs; subst hs; exact hu
  | .app f args, s, u, hs, hu => by
    simp only [subterms, List.mem_cons, List.mem_flatten, List.mem_ofFn] at hs
    rcases hs with rfl | ⟨_, ⟨i, rfl⟩, hs⟩
    · exact hu
    · exact mem_subterms_of_arg i (subterms_trans hs hu)

/-- **The value of a variable is a subterm of every instance the variable occurs in.** -/
theorem value_mem_subterms (θ : σ.vars → GroundTerm σ) {x : σ.vars} :
    ∀ t : Term σ, x ∈ termVars t → θ x ∈ subterms (termInst θ t)
  | .var y, h => by simp only [termVars, List.mem_singleton] at h; subst h; exact self_mem_subterms _
  | .const _, h => by simp [termVars] at h
  | .app f args, h => by
    obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp h
    exact mem_subterms_of_arg (f := f) (args := fun i => termInst θ (args i)) i (value_mem_subterms θ (args i) hi)

/-- Values for a list of variables, `d` for the others. -/
def θL [DecidableEq σ.vars] (xs : List σ.vars) (vals : List (GroundTerm σ)) (d : GroundTerm σ) :
    σ.vars → GroundTerm σ :=
  fun x => vals.getD (xs.idxOf x) d

end Terms

/-! ## Finite signatures -/

/-- **A finite signature**: its constants and its function symbols numbered. -/
structure FiniteSig (σ : LPSignature) where
  nc : ℕ
  nf : ℕ
  econ : σ.constants ≃ Fin nc
  efn : σ.functionSymbols ≃ Fin nf

variable {σ : LPSignature} (S : FiniteSig σ)

namespace FiniteSig

/-- **The number of a term.** -/
def code : GroundTerm σ → ℕ
  | .const c => 2 * (S.econ c).val
  | .app f args => 2 * Nat.pair (S.efn f).val (Encodable.encode (List.ofFn fun i => code (args i))) + 1

/-- The arity of the function symbol with number `i`, `0` for other numbers. -/
def ar (i : ℕ) : ℕ := if h : i < S.nf then σ.functionArity (S.efn.symm ⟨i, h⟩) else 0

/-- A list of options with no `none`, as a list. -/
def allSome {α : Type*} : List (Option α) → Option (List α)
  | [] => some []
  | none :: _ => none
  | some a :: l => (allSome l).map (a :: ·)

theorem allSome_some {α : Type*} : ∀ l : List α, allSome (l.map some) = some l
  | [] => rfl
  | a :: l => by simp [allSome, allSome_some l]

theorem eq_of_allSome {α : Type*} : ∀ {l : List (Option α)} {r : List α}, allSome l = some r →
    l = r.map some
  | [], r, h => by simp [allSome] at h; subst h; rfl
  | none :: l, r, h => by simp [allSome] at h
  | some a :: l, r, h => by
    simp only [allSome, Option.map_eq_some_iff] at h
    obtain ⟨r', h', rfl⟩ := h
    simp [eq_of_allSome h']

theorem allSome_isSome {α : Type*} : ∀ l : List (Option α), (allSome l).isSome = l.all (·.isSome)
  | [] => rfl
  | none :: l => rfl
  | some a :: l => by simp [allSome, allSome_isSome l]

/-- An application from a list of arguments of the right length. -/
def mkApp (g : σ.functionSymbols) (kids : List (GroundTerm σ)) : Option (GroundTerm σ) :=
  if h : kids.length = σ.functionArity g then some (.app g fun j => kids[j.val]'(by rw [h]; exact j.isLt)) else none

theorem mkApp_ofFn (g : σ.functionSymbols) (args : Fin (σ.functionArity g) → GroundTerm σ) :
    mkApp g (List.ofFn args) = some (.app g args) := by
  simp only [mkApp, List.length_ofFn, dite_true]
  congr 2
  funext j
  simp

theorem mkApp_isSome (g : σ.functionSymbols) (kids : List (GroundTerm σ)) :
    (mkApp g kids).isSome = decide (kids.length = σ.functionArity g) := by
  unfold mkApp
  split <;> simp_all

theorem ofFn_getElem_map {α β : Type*} (l : List α) {n : ℕ} (h : l.length = n) (f : α → β) :
    (List.ofFn fun i : Fin n => f (l[i.val]'(by rw [h]; exact i.isLt))) = l.map f := by
  subst h
  apply List.ext_getElem <;> simp

/-- **Reading a number back.** -/
def decodeT : ℕ → Option (GroundTerm σ)
  | n =>
    if n % 2 = 0 then
      if h : n / 2 < S.nc then some (.const (S.econ.symm ⟨n / 2, h⟩)) else none
    else if h : (Nat.unpair (n / 2)).1 < S.nf then
      (allSome ((listOf (Nat.unpair (n / 2)).2).attach.map fun (c : {x // x ∈ listOf (Nat.unpair (n / 2)).2}) =>
        have : c.1 < n := lt_of_lt_of_le (lt_of_mem_listOf _ c.2)
          (le_trans (Nat.unpair_right_le _) (Nat.div_le_self _ _))
        decodeT c.1)).bind (mkApp (S.efn.symm ⟨(Nat.unpair (n / 2)).1, h⟩))
    else none
termination_by n => n

theorem decodeT_eq (n : ℕ) : S.decodeT n =
    if n % 2 = 0 then
      if h : n / 2 < S.nc then some (.const (S.econ.symm ⟨n / 2, h⟩)) else none
    else if h : (Nat.unpair (n / 2)).1 < S.nf then
      (allSome ((listOf (Nat.unpair (n / 2)).2).attach.map fun c => S.decodeT c.1)).bind
        (mkApp (S.efn.symm ⟨(Nat.unpair (n / 2)).1, h⟩))
    else none := by
  rw [decodeT]

theorem decodeT_eq' (n : ℕ) : S.decodeT n =
    if n % 2 = 0 then
      if h : n / 2 < S.nc then some (.const (S.econ.symm ⟨n / 2, h⟩)) else none
    else if h : (Nat.unpair (n / 2)).1 < S.nf then
      (allSome ((listOf (Nat.unpair (n / 2)).2).map S.decodeT)).bind
        (mkApp (S.efn.symm ⟨(Nat.unpair (n / 2)).1, h⟩))
    else none := by
  rw [decodeT_eq]
  simp only [List.attach_map_val]

/-- **Decoding inverts numbering.** -/
theorem decodeT_code : ∀ t : GroundTerm σ, S.decodeT (S.code t) = some t
  | .const c => by
    rw [decodeT_eq']
    have h2 : 2 * (S.econ c).val % 2 = 0 := by omega
    have h3 : 2 * (S.econ c).val / 2 = (S.econ c).val := by omega
    simp only [code, h2, ↓reduceIte, h3, (S.econ c).isLt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
  | .app f args => by
    have hk : (List.ofFn fun i => S.code (args i)).map S.decodeT = (List.ofFn args).map some := by
      rw [List.map_ofFn, List.map_ofFn]
      congr 1
      funext i
      exact decodeT_code (args i)
    rw [decodeT_eq']
    have h2 : (2 * Nat.pair (S.efn f).val (Encodable.encode (List.ofFn fun i => S.code (args i))) + 1) % 2 ≠ 0 := by
      omega
    have h3 : (2 * Nat.pair (S.efn f).val (Encodable.encode (List.ofFn fun i => S.code (args i))) + 1) / 2 =
        Nat.pair (S.efn f).val (Encodable.encode (List.ofFn fun i => S.code (args i))) := by omega
    simp only [code, h2, ↓reduceIte, h3, Nat.unpair_pair, (S.efn f).isLt, ↓reduceDIte, Fin.eta,
      Equiv.symm_apply_apply, listOf_encode, hk, allSome_some, Option.bind_some, mkApp_ofFn]

/-- **Numbering inverts decoding.** -/
theorem code_of_decodeT (n : ℕ) : ∀ {t : GroundTerm σ}, S.decodeT n = some t → S.code t = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro t h
  rw [decodeT_eq'] at h
  split at h
  · next he =>
    split at h
    · next hc =>
      cases h
      simp only [code, Equiv.apply_symm_apply]
      omega
    · cases h
  · next he =>
    split at h
    · next hi =>
      obtain ⟨kids, hk, hm⟩ := Option.bind_eq_some_iff.mp h
      have hmap := eq_of_allSome hk
      have hlen : (listOf (Nat.unpair (n / 2)).2).length = kids.length := by
        simpa using congrArg List.length hmap
      have hkid : ∀ (j : ℕ) (h1 : j < (listOf (Nat.unpair (n / 2)).2).length) (h2 : j < kids.length),
          S.code kids[j] = (listOf (Nat.unpair (n / 2)).2)[j] := by
        intro j h1 h2
        have hget := congrArg (fun l => l[j]?) hmap
        simp only [List.getElem?_map, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at hget
        simp only [Option.map_some, Option.some.injEq] at hget
        exact ih _ (lt_of_lt_of_le (lt_of_mem_listOf _ (List.getElem_mem h1))
          (le_trans (Nat.unpair_right_le _) (Nat.div_le_self _ _))) hget
      have hcodes : kids.map S.code = listOf (Nat.unpair (n / 2)).2 := by
        apply List.ext_getElem
        · simp [hlen]
        · intro j h1 h2
          simp only [List.getElem_map]
          exact hkid j h2 (by simpa using h1)
      unfold mkApp at hm
      split at hm
      · next hl =>
        cases hm
        simp only [code, Equiv.apply_symm_apply]
        rw [ofFn_getElem_map kids hl S.code, hcodes, encode_listOf, Nat.pair_unpair]
        omega
      · cases hm
    · cases h

theorem code_injective : Function.Injective S.code := fun a b h => by
  have := S.decodeT_code a
  rw [h, S.decodeT_code b] at this
  exact (Option.some.inj this).symm

/-! ## The numbers of terms are recognized primitive recursively -/

/-- The arity of the function symbol with number `i`, as a lookup in a fixed list. -/
theorem ar_eq (i : ℕ) : S.ar i = (List.ofFn fun j : Fin S.nf => σ.functionArity (S.efn.symm j)).getD i 0 := by
  unfold ar
  split
  · next h => simp [List.getD_eq_getElem?_getD, h]
  · next h => simp [List.getD_eq_getElem?_getD, show ¬ i < S.nf from h]

theorem primrec_ar : Primrec S.ar :=
  ((Primrec.list_getD 0).comp (Primrec.const _) Primrec.id).of_eq fun i => (S.ar_eq i).symm

/-- One step of the test: `L` holds the answers for the numbers below its length. -/
def validStep (L : List Bool) : Bool :=
  if L.length % 2 = 0 then decide (L.length / 2 < S.nc)
  else decide ((Nat.unpair (L.length / 2)).1 < S.nf) &&
    (decide ((listOf (Nat.unpair (L.length / 2)).2).length = S.ar (Nat.unpair (L.length / 2)).1) &&
      (listOf (Nat.unpair (L.length / 2)).2).all fun c => L.getD c false)

theorem isSome_decodeT (n : ℕ) : (S.decodeT n).isSome =
    S.validStep ((List.range n).map fun m => (S.decodeT m).isSome) := by
  have hget : ∀ c, c < n → ((List.range n).map fun m => (S.decodeT m).isSome).getD c false =
      (S.decodeT c).isSome := fun c hc => by
    simp [List.getD_eq_getElem?_getD, hc]
  unfold validStep
  simp only [List.length_map, List.length_range]
  rw [decodeT_eq']
  split
  · next he =>
    split <;> simp_all
  · next he =>
    split
    · next hi =>
      have hall : ((listOf (Nat.unpair (n / 2)).2).all fun c =>
          ((List.range n).map fun m => (S.decodeT m).isSome).getD c false) =
          ((listOf (Nat.unpair (n / 2)).2).map S.decodeT).all (·.isSome) := by
        rw [List.all_map]
        refine all_congr_mem fun c hc => ?_
        exact hget c (lt_of_lt_of_le (lt_of_mem_listOf _ hc)
          (le_trans (Nat.unpair_right_le _) (Nat.div_le_self _ _)))
      rw [hall, ← allSome_isSome]
      cases hA : allSome ((listOf (Nat.unpair (n / 2)).2).map S.decodeT) with
      | none => simp
      | some kids =>
        have hlen : kids.length = (listOf (Nat.unpair (n / 2)).2).length := by
          simpa using (congrArg List.length (eq_of_allSome hA)).symm
        simp only [Option.bind_some, mkApp_isSome, hlen, Option.isSome_some, Bool.and_true, hi,
          decide_true, Bool.true_and, ar, ↓reduceDIte]
    · next hi => simp [hi]

theorem primrec_validStep : Primrec S.validStep := by
  have hn : Primrec fun L : List Bool => L.length := Primrec.list_length
  have hh : Primrec fun L : List Bool => L.length / 2 := Primrec.nat_div.comp hn (Primrec.const 2)
  have hu : Primrec fun L : List Bool => Nat.unpair (L.length / 2) := Primrec.unpair.comp hh
  have hk : Primrec fun L : List Bool => listOf (Nat.unpair (L.length / 2)).2 :=
    primrec_listOf.comp (Primrec.snd.comp hu)
  refine Primrec.ite (PrimrecPred.comp Primrec.eq (Primrec.pair (Primrec.nat_mod.comp hn (Primrec.const 2))
    (Primrec.const 0))) (PrimrecPred.comp Primrec.nat_lt (Primrec.pair hh (Primrec.const _))).decide ?_
  refine Primrec.and.comp (PrimrecPred.comp Primrec.nat_lt
    (Primrec.pair (Primrec.fst.comp hu) (Primrec.const _))).decide ?_
  refine Primrec.and.comp (PrimrecPred.comp Primrec.eq (Primrec.pair (Primrec.list_length.comp hk)
    (S.primrec_ar.comp (Primrec.fst.comp hu)))).decide ?_
  exact Primrec.list_all hk ((Primrec.list_getD false).comp Primrec.fst Primrec.snd)

/-- **The test for numbers of terms is primitive recursive.** -/
theorem primrec_valid : Primrec fun n => (S.decodeT n).isSome :=
  (Primrec.nat_strong_rec (fun (_ : Unit) n => (S.decodeT n).isSome)
    (g := fun _ L => some (S.validStep L))
    (Primrec.option_some.comp (S.primrec_validStep.comp Primrec.snd)).to₂
    (fun _ n => by rw [S.isSome_decodeT n])).comp (Primrec.const ()) Primrec.id

/-! ## The terms as a primitive recursive set of numbers -/

/-- Terms and the numbers that decode. -/
def equivValid : GroundTerm σ ≃ {n : ℕ // (S.decodeT n).isSome} where
  toFun t := ⟨S.code t, by rw [S.decodeT_code]; rfl⟩
  invFun n := (S.decodeT n.1).get n.2
  left_inv t := Option.get_of_eq_some _ (S.decodeT_code t)
  right_inv n := Subtype.ext (S.code_of_decodeT n.1 (Option.some_get n.2).symm)

theorem primrecPred_valid : PrimrecPred fun n => (S.decodeT n).isSome = true :=
  ⟨inferInstance, S.primrec_valid.of_eq fun n => by simp⟩

/-- **The numbering as a `Primcodable` structure.** -/
@[instance_reducible]
def primcodable : Primcodable (GroundTerm σ) :=
  letI : Primcodable {n : ℕ // (S.decodeT n).isSome} := Primcodable.subtype S.primrecPred_valid
  Primcodable.ofEquiv _ S.equivValid

theorem encode_eq (t : GroundTerm σ) : (letI := S.primcodable; Encodable.encode t) = S.code t := rfl

/-- **Numbering is primitive recursive.** -/
theorem primrec_code : letI := S.primcodable; Primrec S.code := by
  let _ := S.primcodable
  exact Primrec.encode.of_eq fun t => S.encode_eq t

/-- **Decoding is primitive recursive.** -/
theorem primrec_decodeT : letI := S.primcodable; Primrec S.decodeT := by
  let _ := S.primcodable
  refine Primrec.encode_iff.mp ((Primrec.cond S.primrec_valid Primrec.succ (Primrec.const 0)).of_eq fun n => ?_)
  cases h : S.decodeT n with
  | none => simp
  | some t =>
    simp only [Option.isSome_some, Bool.cond_true, Encodable.encode_some, Nat.succ_eq_add_one]
    rw [S.encode_eq, S.code_of_decodeT n h]

theorem encode_list (l : List (GroundTerm σ)) :
    (letI := S.primcodable; Encodable.encode l) = Encodable.encode (l.map S.code) := by
  let _ := S.primcodable
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [Encodable.encode_list_cons, ih, List.map_cons, Encodable.encode_list_cons, S.encode_eq]
    rfl

theorem kidsN_code (t : GroundTerm σ) : kidsN (S.code t) = (argList t).map S.code := by
  cases t with
  | const c =>
    have he : S.code (.const c) % 2 = 0 := by simp only [code]; omega
    unfold kidsN
    rw [ite_eq_left he]
    rfl
  | app f args =>
    have ho : ¬ S.code (.app f args) % 2 = 0 := by simp only [code]; omega
    unfold kidsN
    rw [ite_eq_right ho]
    have h3 : S.code (.app f args) / 2 = Nat.pair (S.efn f).val (Encodable.encode (List.ofFn fun i => S.code (args i))) := by
      simp only [code]; omega
    rw [h3, Nat.unpair_pair, listOf_encode, argList, List.map_ofFn]
    rfl

theorem foldN_code_app {β : Type*} (g : ℕ → List β → β) (f : σ.functionSymbols)
    (args : Fin (σ.functionArity f) → GroundTerm σ) :
    foldN g (S.code (.app f args)) = g (S.code (.app f args)) (List.ofFn fun i => foldN g (S.code (args i))) := by
  rw [foldN_eq, kidsN_code, argList, List.map_ofFn, List.map_ofFn]
  rfl

theorem foldN_code_const {β : Type*} (g : ℕ → List β → β) (c : σ.constants) :
    foldN g (S.code (.const c)) = g (S.code (.const c)) [] := by
  rw [foldN_eq, kidsN_code]
  rfl

/-- **The arguments of a term are primitive recursive.** -/
theorem primrec_argList : letI := S.primcodable; Primrec (argList : GroundTerm σ → List (GroundTerm σ)) := by
  let _ := S.primcodable
  refine Primrec.encode_iff.mp ((Primrec.encode.comp (primrec_kidsN.comp S.primrec_code)).of_eq fun t => ?_)
  rw [S.encode_list, S.kidsN_code]

/-- **An application is primitive recursive in its arguments.** -/
theorem primrec_app {α : Type*} [Primcodable α] (f : σ.functionSymbols)
    {g : Fin (σ.functionArity f) → α → GroundTerm σ} (hg : letI := S.primcodable; ∀ i, Primrec (g i)) :
    letI := S.primcodable; Primrec fun a => (GroundTerm.app f fun i => g i a : GroundTerm σ) := by
  let _ := S.primcodable
  have hl : Primrec fun a => Encodable.encode (List.ofFn fun i => S.code (g i a)) :=
    Primrec.encode.comp (Primrec.list_ofFn fun i => S.primrec_code.comp (hg i))
  refine Primrec.encode_iff.mp ((Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2)
    (Primrec₂.natPair.comp (Primrec.const (S.efn f).val) hl)) (Primrec.const 1)).of_eq fun a => ?_)
  rw [S.encode_eq]
  rfl

/-- **Rebuilding with new arguments is primitive recursive.** -/
theorem primrec_replaceArgs : letI := S.primcodable;
    Primrec₂ (replaceArgs : GroundTerm σ → List (GroundTerm σ) → GroundTerm σ) := by
  let _ := S.primcodable
  have hc : Primrec fun p : GroundTerm σ × List (GroundTerm σ) => S.code p.1 := S.primrec_code.comp Primrec.fst
  have hu : Primrec fun p : GroundTerm σ × List (GroundTerm σ) => Nat.unpair (S.code p.1 / 2) :=
    Primrec.unpair.comp (Primrec.nat_div.comp hc (Primrec.const 2))
  have hnew : Primrec fun p : GroundTerm σ × List (GroundTerm σ) =>
      2 * Nat.pair (Nat.unpair (S.code p.1 / 2)).1 (Encodable.encode p.2) + 1 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec₂.natPair.comp (Primrec.fst.comp hu)
      (Primrec.encode.comp Primrec.snd))) (Primrec.const 1)
  have hlen : PrimrecPred fun p : GroundTerm σ × List (GroundTerm σ) =>
      p.2.length = S.ar (Nat.unpair (S.code p.1 / 2)).1 :=
    PrimrecPred.comp Primrec.eq (Primrec.pair (Primrec.list_length.comp Primrec.snd)
      (S.primrec_ar.comp (Primrec.fst.comp hu)))
  have hev : PrimrecPred fun p : GroundTerm σ × List (GroundTerm σ) => S.code p.1 % 2 = 0 :=
    PrimrecPred.comp Primrec.eq (Primrec.pair (Primrec.nat_mod.comp hc (Primrec.const 2)) (Primrec.const 0))
  refine Primrec.encode_iff.mp ((Primrec.ite hev hc (Primrec.ite hlen hnew hc)).of_eq fun p => ?_)
  obtain ⟨t, l⟩ := p
  cases t with
  | const c =>
    have he : S.code (.const c) % 2 = 0 := by simp only [code]; omega
    rw [ite_eq_left he]
    rfl
  | app f args =>
    have hodd : ¬ S.code (.app f args) % 2 = 0 := by simp only [code]; omega
    have h3 : S.code (.app f args) / 2 =
        Nat.pair (S.efn f).val (Encodable.encode (List.ofFn fun i => S.code (args i))) := by
      simp only [code]; omega
    have har : S.ar (S.efn f).val = σ.functionArity f := by
      simp [ar, (S.efn f).isLt]
    rw [ite_eq_right hodd]
    simp only [h3, Nat.unpair_pair, har]
    by_cases hl : l.length = σ.functionArity f
    · rw [ite_eq_left hl]
      simp only [replaceArgs]
      rw [dite_eq_left hl, S.encode_eq, S.encode_list]
      simp only [code]
      rw [ofFn_getElem_map l hl S.code]
    · rw [ite_eq_right hl]
      simp only [replaceArgs]
      rw [dite_eq_right hl, S.encode_eq]

/-- Numbers of the subterms, by recursion on numbers. -/
def subN : ℕ → List ℕ := foldN fun n L => n :: L.flatten

theorem subN_code : ∀ t : GroundTerm σ, subN (S.code t) = (subterms t).map S.code
  | .const c => by rw [subN, S.foldN_code_const]; rfl
  | .app f args => by
    rw [subN, S.foldN_code_app]
    simp only [subterms, List.map_cons, List.map_flatten, List.map_ofFn]
    congr 2
    congr 1
    funext i
    exact subN_code (args i)

/-- **The subterms of a term are primitive recursive.** -/
theorem primrec_subterms : letI := S.primcodable; Primrec (subterms : GroundTerm σ → List (GroundTerm σ)) := by
  let _ := S.primcodable
  have hsub : Primrec subN := by
    have := primrec_foldN (α := Unit) (β := List ℕ) (g := fun _ n L => n :: L.flatten)
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.list_flatten.comp (Primrec.snd.comp Primrec.snd)))
    exact this.comp (Primrec.const ()) Primrec.id
  refine (Primrec.listFilterMap (hsub.comp S.primrec_code) (S.primrec_decodeT.comp Primrec.snd).to₂).of_eq fun t => ?_
  rw [S.subN_code, List.filterMap_map]
  have : (S.decodeT ∘ S.code) = (some : GroundTerm σ → Option (GroundTerm σ)) := funext S.decodeT_code
  rw [this, List.filterMap_some]

/-- **Instances of a fixed term are primitive recursive in the list of values.** -/
theorem primrec_termInst [DecidableEq σ.vars] (xs : List σ.vars) (d : GroundTerm σ) :
    ∀ t : Term σ, letI := S.primcodable; Primrec fun vals : List (GroundTerm σ) => termInst (θL xs vals d) t
  | .var x => by
    let _ := S.primcodable
    exact (Primrec.list_getD d).comp Primrec.id (Primrec.const (xs.idxOf x))
  | .const c => by
    let _ := S.primcodable
    exact Primrec.const _
  | .app f args => by
    let _ := S.primcodable
    exact S.primrec_app f fun i => primrec_termInst xs d (args i)

end FiniteSig

/-! ## Primitive recursive term operations, as a hypothesis -/

/-- **Term operations that are primitive recursive** for a numbering of the ground terms. -/
class TermPrimrec (σ : LPSignature) [Primcodable (GroundTerm σ)] : Prop where
  primrec_argList : Primrec (argList : GroundTerm σ → List (GroundTerm σ))
  primrec_replaceArgs : Primrec₂ (replaceArgs : GroundTerm σ → List (GroundTerm σ) → GroundTerm σ)
  primrec_subterms : Primrec (subterms : GroundTerm σ → List (GroundTerm σ))
  primrec_termInst : ∀ [DecidableEq σ.vars] (xs : List σ.vars) (d : GroundTerm σ) (t : Term σ),
    Primrec fun vals : List (GroundTerm σ) => termInst (θL xs vals d) t

/-- **The numbering of a finite signature has them.** -/
theorem FiniteSig.termPrimrec {σ : LPSignature} (S : FiniteSig σ) : letI := S.primcodable; TermPrimrec σ := by
  let _ := S.primcodable
  exact ⟨S.primrec_argList, S.primrec_replaceArgs, S.primrec_subterms, fun xs d t => S.primrec_termInst xs d t⟩

end Mettapedia.Logic.SaturatedModels.RecognizableSaturation.GeneralTerms
