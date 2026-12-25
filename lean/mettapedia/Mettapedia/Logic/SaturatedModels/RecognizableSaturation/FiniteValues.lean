module

public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.FiniteTables

/-!
# Models of an exact size, with atoms for values

`encode` in `FiniteTables` guesses the values of all compound subterms of a clause at once, so a
clause with `v` variables and `c` compound subterms gives `n^(v+c)` propositional clauses. `encodeV`
names the values instead. For an assignment `κ` of the variables of a clause, kept as a list of
pairs, the atom `val κ t v` says that the subterm `t` has the value `v`, and `lit κ l` that the
literal `l` holds. The clauses for one assignment are:

* `defining`: a variable `x` has the value `κ x`; `f(t₁..t_k)` has the value `v` if the cell
  `f(b₁..b_k) = v` holds and the arguments have the values `b_i` (`n^(k+1)` clauses);
* `single`: no term has two values;
* `follows`: the atom of a literal implies the literal;
* one of the literals of the clause holds.

The cells and their totality and functionality are those of `encode`.

* `encodeV_iff`: the clauses are satisfiable iff the problem has a model with `n` elements;
  `decodeV_satisfies` reads tables off a satisfying assignment, `codeV_satisfies` gives one for
  tables.
* `no_model_of_lratV`: a proof accepted by Lean's LRAT checker excludes this size.
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.Tools.Formats.SaturatedModels.ClauseText
open Mettapedia.Logic.ASP

namespace Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Reading

/-! ## Literals with decidable equality -/

theorem sameLiteral_refl : ∀ l : Literal, sameLiteral l l = true
  | .eq q a b => by simp [sameLiteral, same_refl]
  | .rel q p args => by simp [sameLiteral, sames_refl]

instance : DecidableEq Literal := fun a b =>
  if h : sameLiteral a b = true then .isTrue (sameLiteral_sound h)
  else .isFalse fun e => h (e ▸ sameLiteral_refl a)

/-! ## Atoms -/

/-- An assignment of variables, as a list of pairs. -/
abbrev Key (n : ℕ) := List (Name × Fin n)

def Key.get {n : ℕ} (κ : Key n) (d : Fin n) (x : Name) : Fin n :=
  ((κ.find? (·.1 == x)).map (·.2)).getD d

def keyOf {n : ℕ} (xs : List Name) (ρ : Name → Fin n) : Key n := xs.map fun x => (x, ρ x)

theorem keyOf_get {n : ℕ} (d : Fin n) (ρ : Name → Fin n) :
    ∀ {xs : List Name} {x : Name}, x ∈ xs → (keyOf xs ρ).get d x = ρ x
  | [], _, h => absurd h List.not_mem_nil
  | y :: ys, x, h => by
      by_cases e : y = x
      · subst e; simp [keyOf, Key.get]
      · have hx : x ∈ ys := (List.mem_cons.mp h).resolve_left (Ne.symm e)
        have ih := keyOf_get d ρ hx
        simpa [keyOf, Key.get, List.find?_cons, e] using ih

inductive VAtom (n : ℕ) where
  | cell (f : Name) (args : List (Fin n)) (v : Fin n)
  | rel (p : Name) (args : List (Fin n))
  | val (κ : Key n) (t : Tm) (v : Fin n)
  | lit (κ : Key n) (l : Literal)
  deriving DecidableEq

def VAtom.ofAtom {n : ℕ} : Atom n → VAtom n
  | .cell f args v => .cell f args v
  | .rel p args => .rel p args

/-! ## The clauses -/

mutual
/-- All subterms, variables included. -/
def subTm : Tm → List Tm
  | .var x => [.var x]
  | .app f args => .app f args :: subTms args
def subTms : List Tm → List Tm
  | [] => []
  | t :: ts => subTm t ++ subTms ts
end

def litTerms : Literal → List Tm
  | .eq _ a b => [a, b]
  | .rel _ _ args => args

def clauseTerms (C : List Literal) : List Tm := (subTms (C.flatMap litTerms)).dedup

section Encoding

variable {n : ℕ}

/-- The arguments do not have these values. -/
def argsFalse (κ : Key n) (args : List Tm) (bs : List (Fin n)) : CNF.Clause (VAtom n) :=
  (args.zip bs).map fun p => ⟨.val κ p.1 p.2, false⟩

/-- The value of a term follows from the cells and the values of its arguments. -/
def defining (κ : Key n) (ρ : Name → Fin n) : Tm → CNF.Formula (VAtom n)
  | .var x => [[⟨.val κ (.var x) (ρ x), true⟩]]
  | .app f args => (tuples n args.length).flatMap fun bs => (List.finRange n).map fun v =>
      ⟨.cell f bs v, false⟩ :: argsFalse κ args bs ++ [⟨.val κ (.app f args) v, true⟩]

/-- No term has two values. -/
def single (κ : Key n) (t : Tm) : CNF.Formula (VAtom n) :=
  (List.finRange n).flatMap fun v => (List.finRange n).filterMap fun w =>
    if v < w then some [⟨.val κ t v, false⟩, ⟨.val κ t w, false⟩] else none

/-- The atom of a literal implies the literal. -/
def follows (κ : Key n) : Literal → CNF.Formula (VAtom n)
  | .eq q a b => (List.finRange n).map fun v =>
      [⟨.lit κ (.eq q a b), false⟩, ⟨.val κ a v, false⟩, ⟨.val κ b v, q⟩]
  | .rel q p args => (tuples n args.length).map fun bs =>
      ⟨.lit κ (.rel q p args), false⟩ :: argsFalse κ args bs ++ [⟨.rel p bs, q⟩]

/-- The clauses of one clause of the problem under one assignment of its variables. -/
def clauseV (C : List Literal) (ρ : Name → Fin n) : CNF.Formula (VAtom n) :=
  (clauseTerms C).flatMap (fun t => defining (keyOf (bodyVars C) ρ) ρ t ++ single (keyOf (bodyVars C) ρ) t) ++
    C.flatMap (follows (keyOf (bodyVars C) ρ)) ++ [C.map fun l => ⟨.lit (keyOf (bodyVars C) ρ) l, true⟩]

def instancesV (d : Fin n) (P : List Entry) : CNF.Formula (VAtom n) :=
  P.flatMap fun e => (assignments d (bodyVars e.body)).flatMap fun ρ => clauseV e.body ρ

def encodeV (d : Fin n) (sig : Signature) (P : List Entry) : CNF.Formula (VAtom n) :=
  CNF.Formula.rename VAtom.ofAtom (totality sig ++ functionality sig) ++ instancesV d P

/-! ## Terms of a clause -/

mutual
theorem subTm_self : ∀ t : Tm, t ∈ subTm t
  | .var x => by simp [subTm]
  | .app f args => by simp [subTm]
end

mutual
theorem subTm_trans : ∀ {t u v : Tm}, u ∈ subTm t → v ∈ subTm u → v ∈ subTm t
  | .var x, u, v, hu, hv => by
      simp only [subTm, List.mem_singleton] at hu
      subst hu; exact hv
  | .app f args, u, v, hu, hv => by
      simp only [subTm, List.mem_cons] at hu
      rcases hu with rfl | hu
      · exact hv
      · exact List.mem_cons_of_mem _ (subTms_trans hu hv)
theorem subTms_trans : ∀ {ts : List Tm} {u v : Tm}, u ∈ subTms ts → v ∈ subTm u → v ∈ subTms ts
  | [], _, _, hu, _ => by simp [subTms] at hu
  | t :: ts, u, v, hu, hv => by
      simp only [subTms, List.mem_append] at hu ⊢
      rcases hu with hu | hu
      · exact Or.inl (subTm_trans hu hv)
      · exact Or.inr (subTms_trans hu hv)
end

theorem mem_subTms_of_mem {t : Tm} : ∀ {ts : List Tm}, t ∈ ts → t ∈ subTms ts
  | [], h => absurd h List.not_mem_nil
  | s :: ss, h => by
      simp only [subTms, List.mem_append]
      rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl (subTm_self _)
      · exact Or.inr (mem_subTms_of_mem h)

theorem args_mem_clauseTerms {C : List Literal} {f : Name} {args : List Tm}
    (h : Tm.app f args ∈ clauseTerms C) {a : Tm} (ha : a ∈ args) : a ∈ clauseTerms C := by
  unfold clauseTerms at h ⊢
  rw [List.mem_dedup] at h ⊢
  exact subTms_trans h (by simp only [subTm]; exact List.mem_cons_of_mem _ (mem_subTms_of_mem ha))

theorem litTerms_mem_clauseTerms {C : List Literal} {l : Literal} (hl : l ∈ C) {t : Tm}
    (ht : t ∈ litTerms l) : t ∈ clauseTerms C := by
  unfold clauseTerms
  rw [List.mem_dedup]
  exact mem_subTms_of_mem (List.mem_flatMap.mpr ⟨l, hl, ht⟩)

mutual
theorem varsTm_of_subTm {x : Name} : ∀ {t : Tm}, Tm.var x ∈ subTm t → x ∈ varsTm t
  | .var y, h => by
      simp only [subTm, List.mem_singleton, Tm.var.injEq] at h
      simp [varsTm, h]
  | .app f args, h => by
      simp only [subTm, List.mem_cons, reduceCtorEq, false_or] at h
      simpa [varsTm] using varsTms_of_subTms h
theorem varsTms_of_subTms {x : Name} : ∀ {ts : List Tm}, Tm.var x ∈ subTms ts → x ∈ varsTms ts
  | [], h => by simp [subTms] at h
  | t :: ts, h => by
      simp only [subTms, List.mem_append] at h
      simp only [varsTms, List.mem_append]
      rcases h with h | h
      · exact Or.inl (varsTm_of_subTm h)
      · exact Or.inr (varsTms_of_subTms h)
end

theorem mem_varsTms_of_mem {x : Name} {t : Tm} : ∀ {ts : List Tm}, t ∈ ts → x ∈ varsTm t → x ∈ varsTms ts
  | [], h, _ => absurd h List.not_mem_nil
  | s :: ss, h, hx => by
      simp only [varsTms, List.mem_append]
      rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl hx
      · exact Or.inr (mem_varsTms_of_mem h hx)

theorem var_mem_bodyVars {C : List Literal} {x : Name} (h : Tm.var x ∈ clauseTerms C) :
    x ∈ bodyVars C := by
  unfold clauseTerms at h
  rw [List.mem_dedup] at h
  have := varsTms_of_subTms h
  unfold bodyVars
  rw [List.mem_dedup, List.mem_flatMap]
  -- the variable comes from one literal
  have key : ∀ {ls : List Literal}, x ∈ varsTms (ls.flatMap litTerms) → ∃ l ∈ ls, x ∈ varsLiteral l := by
    intro ls
    induction ls with
    | nil => simp [varsTms]
    | cons l ls ih =>
      intro hx
      rw [List.flatMap_cons] at hx
      have split : ∀ {as bs : List Tm}, x ∈ varsTms (as ++ bs) → x ∈ varsTms as ∨ x ∈ varsTms bs := by
        intro as bs
        induction as with
        | nil => exact Or.inr
        | cons a as ih' =>
          intro h
          simp only [List.cons_append, varsTms, List.mem_append] at h ⊢
          rcases h with h | h
          · exact Or.inl (Or.inl h)
          · rcases ih' h with h | h
            · exact Or.inl (Or.inr h)
            · exact Or.inr h
      rcases split hx with hx | hx
      · refine ⟨l, List.mem_cons_self, ?_⟩
        cases l with
        | eq q a b => simpa [litTerms, varsTms, varsLiteral] using hx
        | rel q p args => simpa [litTerms, varsLiteral] using hx
      · obtain ⟨l', hl', h'⟩ := ih hx
        exact ⟨l', List.mem_cons_of_mem _ hl', h'⟩
  exact key this

/-! ## Values of the arguments -/

theorem zip_evals (M : Interp) (ρ : Name → M.D) : ∀ {args : List Tm} {a : Tm} {b : M.D},
    (a, b) ∈ args.zip (evals M ρ args) → a ∈ args ∧ b = eval M ρ a
  | [], _, _, h => by simp at h
  | t :: ts, a, b, h => by
      simp only [evals, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | h
      · exact ⟨List.mem_cons_self, rfl⟩
      · obtain ⟨h1, h2⟩ := zip_evals M ρ h
        exact ⟨List.mem_cons_of_mem _ h1, h2⟩

theorem evals_of_zip (M : Interp) (ρ : Name → M.D) : ∀ {args : List Tm} {bs : List M.D},
    bs.length = args.length → (∀ p ∈ args.zip bs, eval M ρ p.1 = p.2) → evals M ρ args = bs
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | t :: ts, b :: bs, hl, h => by
      simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp] at h
      simp only [List.length_cons, add_left_inj] at hl
      simp only [evals, h.1, evals_of_zip M ρ hl h.2]

theorem mem_argsFalse {κ : Key n} {args : List Tm} {bs : List (Fin n)} {l : CNF.Literal (VAtom n)}
    (h : l ∈ argsFalse κ args bs) : ∃ p ∈ args.zip bs, l = ⟨.val κ p.1 p.2, false⟩ := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  exact ⟨p, hp, rfl⟩

/-! ## From a satisfying assignment to tables -/

theorem lit_eval {σ : VAtom n → Bool} {l : CNF.Literal (VAtom n)} : l.eval σ = true ↔ σ l.var = l.sign :=
  CNF.Literal.eval_eq_true

/-- Two values of a term are one. -/
theorem val_unique {σ : VAtom n → Bool} {κ : Key n} {t : Tm} (h : ∀ F ∈ single κ t, F.eval σ = true)
    {v w : Fin n} (hv : σ (.val κ t v) = true) (hw : σ (.val κ t w) = true) : v = w := by
  by_contra hne
  have key : ∀ {a b : Fin n}, a < b → σ (.val κ t a) = true → σ (.val κ t b) = true → False := by
    intro a b hlt ha hb
    obtain ⟨l, hl, hv⟩ := CNF.Clause.eval_eq_true.mp (h [⟨.val κ t a, false⟩, ⟨.val κ t b, false⟩]
      (List.mem_flatMap.mpr ⟨a, List.mem_finRange _, List.mem_filterMap.mpr
        ⟨b, List.mem_finRange _, by simp [hlt]⟩⟩))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> simp [CNF.Literal.eval, ha, hb] at hv
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact key hlt hv hw
  · exact key hlt hw hv

mutual
/-- **Every term of the clause has its actual value.** -/
theorem val_true {σ : VAtom n → Bool} {T : Tables n} {sig : Signature}
    (hag : Agrees (σ ∘ VAtom.ofAtom) T sig) {κ : Key n} {ρ : Name → Fin n} {S : List Tm}
    (hdef : ∀ t ∈ S, ∀ F ∈ defining κ ρ t, F.eval σ = true)
    (hS : ∀ f args, Tm.app f args ∈ S → ∀ a ∈ args, a ∈ S) :
    ∀ t : Tm, t ∈ S → sig.okTm t = true → σ (.val κ t (eval T.interp ρ t)) = true
  | .var x, ht, _ => by
      have := hdef _ ht [⟨.val κ (.var x) (ρ x), true⟩] (by simp [defining])
      simpa [CNF.Clause.eval_eq_true, CNF.Literal.eval, eval] using this
  | .app f args, ht, hok => by
      simp only [Signature.okTm, Bool.and_eq_true, decide_eq_true_eq] at hok
      have hargs := vals_true hag hdef hS args (hS f args ht) hok.2
      let bs := evals T.interp ρ args
      have hlen : bs.length = args.length := evals_length _ _ args
      have hcell : σ (.cell f bs (T.fn f bs)) = true :=
        (hag.cell f args.length hok.1 bs hlen (T.fn f bs)).mpr rfl
      have hF := hdef _ ht (⟨.cell f bs (T.fn f bs), false⟩ :: argsFalse κ args bs ++
        [⟨.val κ (.app f args) (T.fn f bs), true⟩]) (List.mem_flatMap.mpr ⟨bs, mem_tuples.mpr hlen,
          List.mem_map.mpr ⟨T.fn f bs, List.mem_finRange _, rfl⟩⟩)
      obtain ⟨l, hl, hle⟩ := CNF.Clause.eval_eq_true.mp hF
      rw [lit_eval] at hle
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | hl | rfl
      · simp [hcell] at hle
      · obtain ⟨p, hp, rfl⟩ := mem_argsFalse hl
        obtain ⟨ha, hb⟩ := zip_evals T.interp ρ hp
        have := hargs p.1 ha
        rw [← hb] at this
        simp [this] at hle
      · exact hle
theorem vals_true {σ : VAtom n → Bool} {T : Tables n} {sig : Signature}
    (hag : Agrees (σ ∘ VAtom.ofAtom) T sig) {κ : Key n} {ρ : Name → Fin n} {S : List Tm}
    (hdef : ∀ t ∈ S, ∀ F ∈ defining κ ρ t, F.eval σ = true)
    (hS : ∀ f args, Tm.app f args ∈ S → ∀ a ∈ args, a ∈ S) :
    ∀ ts : List Tm, (∀ a ∈ ts, a ∈ S) → sig.okTms ts = true →
      ∀ a ∈ ts, σ (.val κ a (eval T.interp ρ a)) = true
  | [], _, _, _, ha => absurd ha List.not_mem_nil
  | t :: ts, hts, hok, a, ha => by
      simp only [Signature.okTms, Bool.and_eq_true] at hok
      rcases List.mem_cons.mp ha with e | ha
      · rw [e]
        exact val_true hag hdef hS t (hts t List.mem_cons_self) hok.1
      · exact vals_true hag hdef hS ts (fun b hb => hts b (List.mem_cons_of_mem _ hb)) hok.2 a ha
end

/-- **The atom of a literal gives the literal.** -/
theorem holds_of_lit {σ : VAtom n → Bool} {T : Tables n} {sig : Signature}
    (hag : Agrees (σ ∘ VAtom.ofAtom) T sig) {κ : Key n} {ρ : Name → Fin n}
    {S : List Tm} (hdef : ∀ t ∈ S, ∀ F ∈ defining κ ρ t, F.eval σ = true)
    (hS : ∀ f args, Tm.app f args ∈ S → ∀ a ∈ args, a ∈ S)
    (hsingle : ∀ t ∈ S, ∀ F ∈ single κ t, F.eval σ = true) {l : Literal}
    (hfol : ∀ F ∈ follows κ l, F.eval σ = true) (hterms : ∀ t ∈ litTerms l, t ∈ S)
    (hok : sig.okLiteral l = true) (h : σ (.lit κ l) = true) : holds T.interp ρ l := by
  cases l with
  | eq q a b =>
    simp only [Signature.okLiteral, Bool.and_eq_true] at hok
    have ha := val_true hag hdef hS a (hterms a (by simp [litTerms])) hok.1
    have hb := val_true hag hdef hS b (hterms b (by simp [litTerms])) hok.2
    have hF := hfol [⟨.lit κ (.eq q a b), false⟩, ⟨.val κ a (eval T.interp ρ a), false⟩,
      ⟨.val κ b (eval T.interp ρ a), q⟩] (List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩)
    obtain ⟨m, hm, hme⟩ := CNF.Clause.eval_eq_true.mp hF
    rw [lit_eval] at hme
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · simp [h] at hme
    · simp [ha] at hme
    · cases q
      · show eval T.interp ρ a ≠ eval T.interp ρ b
        intro e
        rw [e] at hme
        simp [hb] at hme
      · show eval T.interp ρ a = eval T.interp ρ b
        exact val_unique (hsingle b (hterms b (by simp [litTerms]))) hme hb
  | rel q p args =>
    simp only [Signature.okLiteral, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hargs := vals_true hag hdef hS args (fun t ht => hterms t (by simpa [litTerms] using ht)) hok.2
    let bs := evals T.interp ρ args
    have hlen : bs.length = args.length := evals_length _ _ args
    have hF := hfol (⟨.lit κ (.rel q p args), false⟩ :: argsFalse κ args bs ++ [⟨.rel p bs, q⟩])
      (List.mem_map.mpr ⟨bs, mem_tuples.mpr hlen, rfl⟩)
    obtain ⟨m, hm, hme⟩ := CNF.Clause.eval_eq_true.mp hF
    rw [lit_eval] at hme
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | hm | rfl
    · simp [h] at hme
    · obtain ⟨p', hp, rfl⟩ := mem_argsFalse hm
      obtain ⟨ha, hb⟩ := zip_evals T.interp ρ hp
      have := hargs p'.1 ha
      rw [← hb] at this
      simp [this] at hme
    · have hrel : σ (.rel p bs) = T.rel p bs := hag.rel p args.length hok.1 bs hlen
      have hq : T.rel p bs = q := by simpa [hrel] using hme
      cases q
      · show ¬ T.rel p bs = true
        simp [hq]
      · show T.rel p bs = true
        exact hq

/-- One clause of the problem holds under one assignment. -/
theorem clauseV_holds {σ : VAtom n → Bool} {T : Tables n} {sig : Signature}
    (hag : Agrees (σ ∘ VAtom.ofAtom) T sig) {C : List Literal}
    (hC : ∀ l ∈ C, sig.okLiteral l = true) {ρ : Name → Fin n}
    (h : ∀ F ∈ clauseV C ρ, F.eval σ = true) : ∃ l ∈ C, holds T.interp ρ l := by
  set κ := keyOf (bodyVars C) ρ
  have hdef : ∀ t ∈ clauseTerms C, ∀ F ∈ defining κ ρ t, F.eval σ = true := fun t ht F hF =>
    h F (List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨t, ht, List.mem_append_left _ hF⟩)))
  have hsingle : ∀ t ∈ clauseTerms C, ∀ F ∈ single κ t, F.eval σ = true := fun t ht F hF =>
    h F (List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨t, ht, List.mem_append_right _ hF⟩)))
  have hfol : ∀ l ∈ C, ∀ F ∈ follows κ l, F.eval σ = true := fun l hl F hF =>
    h F (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, hl, hF⟩)))
  have hlast := h (C.map fun l => ⟨.lit κ l, true⟩) (List.mem_append_right _ List.mem_cons_self)
  obtain ⟨m, hm, hme⟩ := CNF.Clause.eval_eq_true.mp hlast
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hm
  rw [lit_eval] at hme
  exact ⟨l, hl, holds_of_lit hag hdef (fun f args h a ha => args_mem_clauseTerms h ha) hsingle
    (hfol l hl) (fun t ht => litTerms_mem_clauseTerms hl ht) (hC l hl) hme⟩

/-! ## From tables to a satisfying assignment -/

/-- The value of a term in tables. -/
def ev (T : Tables n) (ρ : Name → Fin n) (t : Tm) : Fin n := eval T.interp ρ t

/-- The assignment describing given tables. -/
noncomputable def codeV (d : Fin n) (T : Tables n) : VAtom n → Bool
  | .cell f vs v => decide (T.fn f vs = v)
  | .rel p vs => T.rel p vs
  | .val κ t v => decide (ev T (κ.get d) t = v)
  | .lit κ l => by classical exact decide (holds T.interp (κ.get d) l)

theorem codeV_val {d : Fin n} {T : Tables n} {κ : Key n} {t : Tm} {v : Fin n} :
    codeV d T (.val κ t v) = true ↔ ev T (κ.get d) t = v := by
  simp [codeV]

theorem codeV_lit {d : Fin n} {T : Tables n} {κ : Key n} {l : Literal} :
    codeV d T (.lit κ l) = true ↔ holds T.interp (κ.get d) l := by
  simp [codeV]

theorem codeV_ofAtom (d : Fin n) (T : Tables n) : codeV d T ∘ VAtom.ofAtom = code T := by
  funext a
  cases a <;> rfl

theorem clauseV_code (d : Fin n) {T : Tables n} {C : List Literal} (hC : valid T.interp C)
    {ρ : Name → Fin n} : ∀ F ∈ clauseV C ρ, F.eval (codeV d T) = true := by
  set κ := keyOf (bodyVars C) ρ
  have hargs : ∀ {args : List Tm} {bs : List (Fin n)}, bs.length = args.length →
      (∀ m ∈ argsFalse κ args bs, m.eval (codeV d T) = false) → evals T.interp (κ.get d) args = bs := by
    intro args bs hlen hall
    refine evals_of_zip T.interp (κ.get d) hlen fun p hp => ?_
    have h1 := hall ⟨.val κ p.1 p.2, false⟩ (List.mem_map.mpr ⟨p, hp, rfl⟩)
    have h2 : codeV d T (.val κ p.1 p.2) = true := by
      cases h : codeV d T (.val κ p.1 p.2)
      · simp [CNF.Literal.eval, h] at h1
      · rfl
    exact codeV_val.mp h2
  have off : ∀ {a : VAtom n}, codeV d T a = false →
      CNF.Literal.eval (codeV d T) ⟨a, false⟩ = true := fun h => lit_eval.mpr h
  intro F hF
  rw [CNF.Clause.eval_eq_true]
  simp only [clauseV, List.mem_append, List.mem_flatMap, List.mem_singleton] at hF
  rcases hF with ((⟨t, ht, hF | hF⟩ | ⟨l, hl, hF⟩) | rfl)
  · -- a defining clause
    cases t with
    | var x =>
      simp only [defining, List.mem_singleton] at hF
      subst hF
      refine ⟨_, List.mem_singleton_self _, lit_eval.mpr ?_⟩
      show codeV d T (.val κ (.var x) (ρ x)) = true
      rw [codeV_val]
      exact keyOf_get d ρ (var_mem_bodyVars ht)
    | app f args =>
      simp only [defining, List.mem_flatMap, List.mem_map] at hF
      obtain ⟨bs, hbs, v, _, rfl⟩ := hF
      by_cases hc : T.fn f bs = v
      · by_cases hall : ∀ m ∈ argsFalse κ args bs, m.eval (codeV d T) = false
        · refine ⟨⟨.val κ (.app f args) v, true⟩, List.mem_append_right _ (List.mem_singleton_self _),
            lit_eval.mpr ?_⟩
          show codeV d T (.val κ (.app f args) v) = true
          rw [codeV_val]
          show T.fn f (evals T.interp (κ.get d) args) = v
          rw [hargs (mem_tuples.mp hbs) hall, hc]
        · simp only [not_forall, Bool.not_eq_false] at hall
          obtain ⟨m, hm, hme⟩ := hall
          exact ⟨m, List.mem_append_left _ (List.mem_cons_of_mem _ hm), hme⟩
      · refine ⟨⟨.cell f bs v, false⟩, List.mem_append_left _ List.mem_cons_self, off ?_⟩
        simp [codeV, hc]
  · -- no two values
    simp only [single, List.mem_flatMap, List.mem_filterMap] at hF
    obtain ⟨v, _, w, _, hF⟩ := hF
    split at hF
    · next hlt =>
      cases hF
      by_cases e : ev T (κ.get d) t = v
      · refine ⟨⟨.val κ t w, false⟩, List.mem_cons_of_mem _ List.mem_cons_self, off ?_⟩
        cases h : codeV d T (.val κ t w)
        · rfl
        · exact absurd (e.symm.trans (codeV_val.mp h)) hlt.ne
      · refine ⟨⟨.val κ t v, false⟩, List.mem_cons_self, off ?_⟩
        cases h : codeV d T (.val κ t v)
        · rfl
        · exact absurd (codeV_val.mp h) e
    · cases hF
  · -- a literal follows from its atom
    cases l with
    | eq q a b =>
      simp only [follows, List.mem_map] at hF
      obtain ⟨v, _, rfl⟩ := hF
      by_cases h1 : holds T.interp (κ.get d) (.eq q a b)
      · by_cases h2 : ev T (κ.get d) a = v
        · refine ⟨⟨.val κ b v, q⟩, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
            lit_eval.mpr ?_⟩
          show codeV d T (.val κ b v) = q
          cases q
          · have hab : ev T (κ.get d) a ≠ ev T (κ.get d) b := h1
            cases h : codeV d T (.val κ b v)
            · rfl
            · exact absurd (h2.trans (codeV_val.mp h).symm) hab
          · have hab : ev T (κ.get d) a = ev T (κ.get d) b := h1
            exact codeV_val.mpr (hab.symm.trans h2)
        · refine ⟨⟨.val κ a v, false⟩, List.mem_cons_of_mem _ List.mem_cons_self, off ?_⟩
          cases h : codeV d T (.val κ a v)
          · rfl
          · exact absurd (codeV_val.mp h) h2
      · refine ⟨⟨.lit κ (.eq q a b), false⟩, List.mem_cons_self, off ?_⟩
        cases h : codeV d T (.lit κ (.eq q a b))
        · rfl
        · exact absurd (codeV_lit.mp h) h1
    | rel q p args =>
      simp only [follows, List.mem_map] at hF
      obtain ⟨bs, hbs, rfl⟩ := hF
      by_cases h1 : holds T.interp (κ.get d) (.rel q p args)
      · by_cases hall : ∀ m ∈ argsFalse κ args bs, m.eval (codeV d T) = false
        · refine ⟨⟨.rel p bs, q⟩, List.mem_append_right _ (List.mem_singleton_self _), lit_eval.mpr ?_⟩
          show T.rel p bs = q
          have e := hargs (mem_tuples.mp hbs) hall
          cases q
          · have h1' : ¬ T.rel p (evals T.interp (κ.get d) args) = true := h1
            rw [e] at h1'
            simpa using h1'
          · have h1' : T.rel p (evals T.interp (κ.get d) args) = true := h1
            rw [e] at h1'
            exact h1'
        · simp only [not_forall, Bool.not_eq_false] at hall
          obtain ⟨m, hm, hme⟩ := hall
          exact ⟨m, List.mem_append_left _ (List.mem_cons_of_mem _ hm), hme⟩
      · refine ⟨⟨.lit κ (.rel q p args), false⟩, List.mem_append_left _ List.mem_cons_self, off ?_⟩
        cases h : codeV d T (.lit κ (.rel q p args))
        · rfl
        · exact absurd (codeV_lit.mp h) h1
  · -- one literal holds
    obtain ⟨l, hl, hh⟩ := hC (κ.get d)
    exact ⟨⟨.lit κ l, true⟩, List.mem_map.mpr ⟨l, hl, rfl⟩, lit_eval.mpr (codeV_lit.mpr hh)⟩

/-! ## The encoding is exact -/

theorem eval_encodeV_iff (d : Fin n) (sig : Signature) (P : List Entry) (σ : VAtom n → Bool) :
    (encodeV d sig P).eval σ = true ↔
      (totality sig ++ functionality sig).eval (σ ∘ VAtom.ofAtom) = true ∧
        ∀ F ∈ instancesV d P, CNF.Clause.eval σ F = true := by
  have key : (CNF.Formula.rename VAtom.ofAtom (totality (n := n) sig ++ functionality sig)).eval σ =
      (totality sig ++ functionality sig).eval (σ ∘ VAtom.ofAtom) := CNF.Formula.eval_rename _ _ _
  constructor
  · intro h
    rw [CNF.Formula.eval_eq_true] at h
    refine ⟨?_, fun F hF => h F (List.mem_append_right _ hF)⟩
    rw [← key, CNF.Formula.eval_eq_true]
    exact fun c hc => h c (List.mem_append_left _ hc)
  · rintro ⟨h1, h2⟩
    rw [← key, CNF.Formula.eval_eq_true] at h1
    rw [CNF.Formula.eval_eq_true]
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact h1 c hc
    · exact h2 c hc

/-- **From tables to a satisfying assignment.** -/
theorem codeV_satisfies (d : Fin n) {sig : Signature} {P : List Entry} (hok : sig.ok P = true)
    {T : Tables n} (h : T.interp.satisfies P) : (encodeV d sig P).eval (codeV d T) = true := by
  rw [eval_encodeV_iff, codeV_ofAtom]
  obtain ⟨h1, h2, _⟩ := (eval_encode_iff d sig P (code T)).mp (code_satisfies d hok h)
  refine ⟨?_, fun F hF => ?_⟩
  · rw [CNF.Formula.eval_eq_true]
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact h1 c hc
    · exact h2 c hc
  · obtain ⟨e, he, hF⟩ := List.mem_flatMap.mp hF
    obtain ⟨ρ, _, hF⟩ := List.mem_flatMap.mp hF
    exact clauseV_code d (h e he) F hF

/-- **From a satisfying assignment to tables.** -/
theorem decodeV_satisfies (d : Fin n) {sig : Signature} {P : List Entry} (hok : sig.ok P = true)
    {σ : VAtom n → Bool} (h : (encodeV d sig P).eval σ = true) :
    (decode d (σ ∘ VAtom.ofAtom)).interp.satisfies P := by
  rw [eval_encodeV_iff] at h
  obtain ⟨h1, h2⟩ := h
  rw [CNF.Formula.eval_eq_true] at h1
  have hag := decode_agrees d (sig := sig) (fun F hF => h1 F (List.mem_append_left _ hF))
    (fun F hF => h1 F (List.mem_append_right _ hF))
  simp only [Signature.ok, List.all_eq_true] at hok
  intro e he
  rw [valid_iff_assignments _ d]
  intro ρ hρ
  exact clauseV_holds hag (hok e he) fun F hF =>
    h2 F (List.mem_flatMap.mpr ⟨e, he, List.mem_flatMap.mpr ⟨ρ, hρ, hF⟩⟩)

/-- **The encoding is exact**: it is satisfiable iff the problem has a model with `n` elements. -/
theorem encodeV_iff (d : Fin n) {sig : Signature} {P : List Entry} (hok : sig.ok P = true) :
    (∃ σ, (encodeV d sig P).eval σ = true) ↔ ∃ M : Interp, Nonempty (M.D ≃ Fin n) ∧ M.satisfies P := by
  constructor
  · rintro ⟨σ, h⟩
    exact ⟨(decode d (σ ∘ VAtom.ofAtom)).interp, ⟨Equiv.refl _⟩, decodeV_satisfies d hok h⟩
  · rintro ⟨M, ⟨e⟩, h⟩
    exact ⟨_, codeV_satisfies d hok (tablesOf_satisfies e h)⟩

theorem no_model_of_unsatV (d : Fin n) {sig : Signature} {P : List Entry} (hok : sig.ok P = true)
    (h : (encodeV d sig P).Unsat) (M : Interp) (e : M.D ≃ Fin n) : ¬ M.satisfies P := by
  intro hM
  have := h (codeV d (tablesOf M e))
  rw [codeV_satisfies d hok (tablesOf_satisfies e hM)] at this
  exact absurd this (by decide)

end Encoding

/-! ## Numbered clauses -/

section Numbered

variable {n : ℕ}

/-- Every variable of the formula can be recovered from its number. -/
def recoversV (num : VAtom n → ℕ) (back : ℕ → VAtom n) (F : CNF.Formula (VAtom n)) : Bool :=
  F.all fun c => c.all fun l => decide (back (num l.var) = l.var)

theorem unsat_of_numberedV {num : VAtom n → ℕ} {back : ℕ → VAtom n} {F : CNF.Formula (VAtom n)}
    (h : recoversV num back F = true) (unsat : (CNF.Formula.rename num F).Unsat) : F.Unsat := by
  intro τ
  have := unsat fun k => τ (back k)
  rw [CNF.Formula.eval_rename] at this
  rw [← this]
  apply CNF.Formula.eval_congr
  intro c hc l hl
  simp only [recoversV, List.all_eq_true, decide_eq_true_eq] at h
  show τ l.var = τ (back (num l.var))
  rw [h c hc l hl]

/-- **A checked exclusion**: the symbols are in the signature, the numbering loses nothing, and a
proof of unsatisfiability of the numbered clauses is accepted. Then the problem has no model with
`n` elements. -/
theorem no_model_of_lratV (d : Fin n) {sig : Signature} {P : List Entry} (hok : sig.ok P = true)
    {num : VAtom n → ℕ} {back : ℕ → VAtom n} (h : recoversV num back (encodeV d sig P) = true)
    {proof : ByteArray} (accepted : Mettapedia.GSLT.Logic.PropositionalLRAT.checkText
      (CNF.Formula.toLRAT (CNF.Formula.rename num (encodeV d sig P))) proof = true)
    (M : Interp) (e : M.D ≃ Fin n) : ¬ M.satisfies P :=
  no_model_of_unsatV d hok (unsat_of_numberedV h (CNF.Formula.unsat_of_lratText accepted)) M e

end Numbered

end Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Reading

#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Reading.encodeV_iff
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Reading.no_model_of_lratV
