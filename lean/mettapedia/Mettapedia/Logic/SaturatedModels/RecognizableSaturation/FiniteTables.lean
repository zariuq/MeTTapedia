module

public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClauseVariants
public import Mettapedia.Logic.ASP.LRAT
public import Mettapedia.Logic.ASP.WeightRules

/-!
# Models of an exact size as propositional clauses and as stable models

`encode n sig P` is the reference translation of a clause problem into propositional clauses for
models with `n` elements: one variable per table cell `f(v₁..v_k) = v` and per `p(v₁..v_k)`; every
cell row has a value, no row has two; every clause of `P` is instantiated by every assignment of
its variables and every guess of the values of its distinct compound subterms, guarded by the
cells of the guess. One side of a positive equation is not guessed but asserted as a cell.

* `encode_iff`: the propositional clauses are satisfiable iff `P` has a model with `n` elements.
  `decode_satisfies` turns a satisfying assignment into tables; `code_satisfies` turns tables into a
  satisfying assignment. No symmetry breaking and no distinctness of constants is assumed.
* `stable_iff_eval`: with a free choice for every variable and one constraint per clause, the
  stable models are exactly the satisfying assignments. Without the choices this fails:
  `cycle_satisfied_not_stable`.
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.Tools.Formats.SaturatedModels.ClauseText
open Mettapedia.Logic.ASP

namespace Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Reading

/-! ## Tables -/

structure Tables (n : ℕ) where
  fn : Name → List (Fin n) → Fin n
  rel : Name → List (Fin n) → Bool

def Tables.interp {n : ℕ} (T : Tables n) : Interp where
  D := Fin n
  fn := T.fn
  rel p args := T.rel p args = true

inductive Atom (n : ℕ) where
  | cell (f : Name) (args : List (Fin n)) (v : Fin n)
  | rel (p : Name) (args : List (Fin n))
  deriving DecidableEq

/-- Function and predicate symbols with their arities. -/
structure Signature where
  fns : List (Name × ℕ)
  rels : List (Name × ℕ)

mutual
def Signature.okTm (sig : Signature) : Tm → Bool
  | .var _ => true
  | .app f args => decide ((f, args.length) ∈ sig.fns) && Signature.okTms sig args
def Signature.okTms (sig : Signature) : List Tm → Bool
  | [] => true
  | t :: ts => Signature.okTm sig t && Signature.okTms sig ts
end

def Signature.okLiteral (sig : Signature) : Literal → Bool
  | .eq _ a b => sig.okTm a && sig.okTm b
  | .rel _ p args => decide ((p, args.length) ∈ sig.rels) && sig.okTms args

def Signature.ok (sig : Signature) (P : List Entry) : Bool :=
  P.all fun e => e.body.all sig.okLiteral

mutual
def varsTm : Tm → List Name
  | .var x => [x]
  | .app _ args => varsTms args
def varsTms : List Tm → List Name
  | [] => []
  | t :: ts => varsTm t ++ varsTms ts
end

def varsLiteral : Literal → List Name
  | .eq _ a b => varsTm a ++ varsTm b
  | .rel _ _ args => varsTms args

/-! ## Decidable equality of terms -/

mutual
theorem same_refl : ∀ t : Tm, same t t = true
  | .var x => by simp [same]
  | .app f args => by simp only [same, beq_self_eq_true, Bool.true_and]; exact sames_refl args
theorem sames_refl : ∀ ts : List Tm, sames ts ts = true
  | [] => rfl
  | t :: ts => by simp only [sames, same_refl t, Bool.true_and]; exact sames_refl ts
end

instance : DecidableEq Tm := fun a b =>
  if h : same a b = true then .isTrue (same_sound h)
  else .isFalse fun e => h (e ▸ same_refl a)

section Encoding

variable {n : ℕ}

abbrev PLit (n : ℕ) := CNF.Literal (Atom n)

mutual
/-- All compound subterms, the term itself included. -/
def compounds : Tm → List Tm
  | .var _ => []
  | .app f args => .app f args :: compoundss args
def compoundss : List Tm → List Tm
  | [] => []
  | t :: ts => compounds t ++ compoundss ts
end

/-- The compound terms whose values are guessed for a literal. One side of a positive equation is
left out; it becomes a positive cell. -/
def guessed : Literal → List Tm
  | .eq true (.app _ args) b => compoundss args ++ compounds b
  | .eq true (.var _) (.app _ args) => compoundss args
  | .eq true (.var _) (.var _) => []
  | .eq false a b => compounds a ++ compounds b
  | .rel _ _ args => compoundss args

/-- The value of a term under an assignment of the variables and a guess. -/
def value (ρ : Name → Fin n) (γ : Tm → Fin n) : Tm → Fin n
  | .var x => ρ x
  | t => γ t

/-- The guess is wrong for this term. -/
def guard (ρ : Name → Fin n) (γ : Tm → Fin n) : Tm → List (PLit n)
  | .var _ => []
  | .app f args => [⟨.cell f (args.map (value ρ γ)) (γ (.app f args)), false⟩]

/-- A literal under a guess: `none` if it is true, otherwise the remaining propositional literals. -/
def residue (ρ : Name → Fin n) (γ : Tm → Fin n) : Literal → Option (List (PLit n))
  | .eq true (.app f args) b => some [⟨.cell f (args.map (value ρ γ)) (value ρ γ b), true⟩]
  | .eq true (.var x) (.app f args) => some [⟨.cell f (args.map (value ρ γ)) (ρ x), true⟩]
  | .eq true (.var x) (.var y) => if ρ x = ρ y then none else some []
  | .eq false a b => if value ρ γ a = value ρ γ b then some [] else none
  | .rel q p args => some [⟨.rel p (args.map (value ρ γ)), q⟩]

def residues (ρ : Name → Fin n) (γ : Tm → Fin n) : List Literal → Option (List (PLit n))
  | [] => some []
  | l :: ls => match residue ρ γ l, residues ρ γ ls with
      | some F, some G => some (F ++ G)
      | _, _ => none

/-- All total functions that take arbitrary values on the listed keys and `d` elsewhere. -/
def assignments {K : Type} [DecidableEq K] (d : Fin n) : List K → List (K → Fin n)
  | [] => [fun _ => d]
  | x :: xs => (List.finRange n).flatMap fun v => (assignments d xs).map fun ρ => Function.update ρ x v

def bodyTerms (C : List Literal) : List Tm := (C.flatMap guessed).dedup

/-- The propositional clauses for one assignment of the variables. -/
def combine (d : Fin n) (ρ : Name → Fin n) (C : List Literal) : List (CNF.Clause (Atom n)) :=
  (assignments d (bodyTerms C)).filterMap fun γ =>
    (residues ρ γ C).map fun F => (bodyTerms C).flatMap (guard ρ γ) ++ F

def tuples (n : ℕ) : ℕ → List (List (Fin n))
  | 0 => [[]]
  | k + 1 => (List.finRange n).flatMap fun v => (tuples n k).map fun vs => v :: vs

def totality (sig : Signature) : CNF.Formula (Atom n) :=
  sig.fns.flatMap fun s => (tuples n s.2).map fun vs =>
    (List.finRange n).map fun v => ⟨.cell s.1 vs v, true⟩

def functionality (sig : Signature) : CNF.Formula (Atom n) :=
  sig.fns.flatMap fun s => (tuples n s.2).flatMap fun vs =>
    (List.finRange n).flatMap fun v => (List.finRange n).filterMap fun w =>
      if v < w then some [⟨.cell s.1 vs v, false⟩, ⟨.cell s.1 vs w, false⟩] else none

def bodyVars (C : List Literal) : List Name := (C.flatMap varsLiteral).dedup

def instances (d : Fin n) (P : List Entry) : CNF.Formula (Atom n) :=
  P.flatMap fun e => (assignments d (bodyVars e.body)).flatMap fun ρ => combine d ρ e.body

def encode (d : Fin n) (sig : Signature) (P : List Entry) : CNF.Formula (Atom n) :=
  totality sig ++ functionality sig ++ instances d P

/-! ## Assignments that describe tables -/

/-- On the symbols of the signature, `σ` says what the tables say. -/
structure Agrees (σ : Atom n → Bool) (T : Tables n) (sig : Signature) : Prop where
  cell : ∀ f k, (f, k) ∈ sig.fns → ∀ vs, vs.length = k → ∀ v, σ (.cell f vs v) = true ↔ T.fn f vs = v
  rel : ∀ p k, (p, k) ∈ sig.rels → ∀ vs, vs.length = k → σ (.rel p vs) = T.rel p vs

theorem evals_length (M : Interp) (ρ : Name → M.D) : ∀ ts : List Tm, (evals M ρ ts).length = ts.length
  | [] => rfl
  | _ :: ts => congrArg (· + 1) (evals_length M ρ ts)

variable {σ : Atom n → Bool} {T : Tables n} {sig : Signature}

theorem clause_true {C : CNF.Clause (Atom n)} : C.eval σ = true ↔ ∃ l ∈ C, l.eval σ = true :=
  CNF.Clause.eval_eq_true

theorem exists_assignment {K : Type} [DecidableEq K] (d : Fin n) (ρ : K → Fin n) : ∀ xs : List K,
    ∃ ρ' ∈ assignments d xs, ∀ x ∈ xs, ρ' x = ρ x
  | [] => ⟨_, List.mem_singleton.mpr rfl, by simp⟩
  | x :: xs => by
      obtain ⟨ρ', h1, h2⟩ := exists_assignment d ρ xs
      refine ⟨Function.update ρ' x (ρ x), List.mem_flatMap.mpr ⟨_, List.mem_finRange _,
        List.mem_map.mpr ⟨ρ', h1, rfl⟩⟩, fun y hy => ?_⟩
      by_cases e : y = x
      · subst e; exact Function.update_self ..
      · rw [Function.update_of_ne e]
        rcases List.mem_cons.mp hy with hy | hy
        · exact absurd hy e
        · exact h2 y hy

/-- The guess gives the terms in `S` their actual values. -/
def Right (T : Tables n) (ρ : Name → Fin n) (γ : Tm → Fin n) (S : List Tm) : Prop :=
  ∀ t ∈ S, γ t = eval T.interp ρ t

theorem value_right {ρ : Name → Fin n} {γ : Tm → Fin n} {S : List Tm} (h : Right T ρ γ S) {t : Tm}
    (ht : ∀ u ∈ compounds t, u ∈ S) : value ρ γ t = eval T.interp ρ t := by
  cases t with
  | var x => rfl
  | app f args => exact h _ (ht _ (by simp [compounds]))

theorem values_right {ρ : Name → Fin n} {γ : Tm → Fin n} {S : List Tm} (h : Right T ρ γ S) :
    ∀ {ts : List Tm}, (∀ u ∈ compoundss ts, u ∈ S) → ts.map (value ρ γ) = evals T.interp ρ ts
  | [], _ => rfl
  | t :: ts, ht => by
      have h1 := value_right h (t := t) fun u hu => ht u (by simp [compoundss, hu])
      have h2 := values_right h (ts := ts) fun u hu => ht u (by simp [compoundss, hu])
      show value ρ γ t :: ts.map (value ρ γ) = eval T.interp ρ t :: evals T.interp ρ ts
      rw [h1, h2]; rfl

mutual
theorem mem_compounds_trans : ∀ {t u v : Tm}, u ∈ compounds t → v ∈ compounds u → v ∈ compounds t
  | .var _, _, _, h, _ => by simp [compounds] at h
  | .app f args, u, v, h, h' => by
      rcases List.mem_cons.mp (show u ∈ .app f args :: compoundss args from h) with rfl | h
      · exact h'
      · exact List.mem_cons_of_mem _ (mem_compoundss_trans h h')
theorem mem_compoundss_trans : ∀ {ts : List Tm} {u v : Tm}, u ∈ compoundss ts → v ∈ compounds u →
    v ∈ compoundss ts
  | [], _, _, h, _ => by simp [compoundss] at h
  | t :: ts, u, v, h, h' => by
      rcases List.mem_append.mp (show u ∈ compounds t ++ compoundss ts from h) with h | h
      · exact List.mem_append_left _ (mem_compounds_trans h h')
      · exact List.mem_append_right _ (mem_compoundss_trans h h')
end

mutual
theorem ok_of_mem : ∀ {t u : Tm}, sig.okTm t = true → u ∈ compounds t → sig.okTm u = true
  | .var _, _, _, h => by simp [compounds] at h
  | .app f args, u, hok, h => by
      rcases List.mem_cons.mp (show u ∈ .app f args :: compoundss args from h) with rfl | h
      · exact hok
      · simp only [Signature.okTm, Bool.and_eq_true] at hok
        exact oks_of_mem hok.2 h
theorem oks_of_mem : ∀ {ts : List Tm} {u : Tm}, sig.okTms ts = true → u ∈ compoundss ts →
    sig.okTm u = true
  | [], _, _, h => by simp [compoundss] at h
  | t :: ts, u, hok, h => by
      simp only [Signature.okTms, Bool.and_eq_true] at hok
      rcases List.mem_append.mp (show u ∈ compounds t ++ compoundss ts from h) with h | h
      · exact ok_of_mem hok.1 h
      · exact oks_of_mem hok.2 h
end

mutual
theorem mem_compounds_novar {x : Name} : ∀ {t : Tm}, Tm.var x ∉ compounds t
  | .var _ => by simp [compounds]
  | .app f args => by
      simp only [compounds, List.mem_cons, reduceCtorEq, false_or]
      exact mem_compoundss_novar
theorem mem_compoundss_novar {x : Name} : ∀ {ts : List Tm}, Tm.var x ∉ compoundss ts
  | [] => by simp [compoundss]
  | t :: ts => by
      simp only [compoundss, List.mem_append, not_or]
      exact ⟨mem_compounds_novar, mem_compoundss_novar⟩
end

/-- Closed under compound subterms, and over the signature. -/
structure Closed (sig : Signature) (S : List Tm) : Prop where
  ok : ∀ t ∈ S, sig.okTm t = true
  sub : ∀ t ∈ S, ∀ u ∈ compounds t, u ∈ S

theorem guard_of_right (h : Agrees σ T sig) {ρ : Name → Fin n} {γ : Tm → Fin n} {S : List Tm}
    (hS : Closed sig S) (hr : Right T ρ γ S) : ∀ l ∈ S.flatMap (guard ρ γ), l.eval σ = false := by
  intro l hl
  obtain ⟨t, ht, hl⟩ := List.mem_flatMap.mp hl
  cases t with
  | var x => simp [guard] at hl
  | app f args =>
    have hok := hS.ok _ ht
    simp only [Signature.okTm, Bool.and_eq_true, decide_eq_true_eq] at hok
    rw [List.mem_singleton.mp hl]
    have args_eq := values_right hr (ts := args) fun u hu => hS.sub _ ht u (List.mem_cons_of_mem _ hu)
    have : σ (.cell f (args.map (value ρ γ)) (γ (.app f args))) = true := by
      rw [args_eq, hr _ ht]
      exact (h.cell f _ hok.1 _ (evals_length _ _ _) _).mpr rfl
    simp [CNF.Literal.eval, this]

mutual
theorem right_tm (h : Agrees σ T sig) {ρ : Name → Fin n} {γ : Tm → Fin n} {S : List Tm}
    (hS : Closed sig S) (hg : ∀ l ∈ S.flatMap (guard ρ γ), l.eval σ = false) :
    ∀ t : Tm, (∀ u ∈ compounds t, u ∈ S) → value ρ γ t = eval T.interp ρ t
  | .var x, _ => rfl
  | .app f args, ht => by
      have hmem := ht (.app f args) (by simp [compounds])
      have hok := hS.ok _ hmem
      simp only [Signature.okTm, Bool.and_eq_true, decide_eq_true_eq] at hok
      have args_eq := right_tms h hS hg args fun u hu => ht u (List.mem_cons_of_mem _ hu)
      have := hg _ (List.mem_flatMap.mpr ⟨_, hmem, List.mem_singleton.mpr rfl⟩)
      have hs : σ (.cell f (args.map (value ρ γ)) (γ (.app f args))) = true := by
        simpa [CNF.Literal.eval] using this
      have := (h.cell f _ hok.1 _ (by rw [args_eq]; exact evals_length _ _ _) _).mp hs
      rw [args_eq] at this
      exact this.symm
theorem right_tms (h : Agrees σ T sig) {ρ : Name → Fin n} {γ : Tm → Fin n} {S : List Tm}
    (hS : Closed sig S) (hg : ∀ l ∈ S.flatMap (guard ρ γ), l.eval σ = false) :
    ∀ ts : List Tm, (∀ u ∈ compoundss ts, u ∈ S) → ts.map (value ρ γ) = evals T.interp ρ ts
  | [], _ => rfl
  | t :: ts, ht => by
      show value ρ γ t :: ts.map (value ρ γ) = eval T.interp ρ t :: evals T.interp ρ ts
      rw [right_tm h hS hg t fun u hu => ht u (by simp [compoundss, hu]),
        right_tms h hS hg ts fun u hu => ht u (by simp [compoundss, hu])]
      rfl
end

/-- If the guess is right, the residue expresses the literal. -/
theorem residue_spec (h : Agrees σ T sig) {ρ : Name → Fin n} {γ : Tm → Fin n} {S : List Tm}
    (hr : Right T ρ γ S) (l : Literal) (hok : sig.okLiteral l = true)
    (hs : ∀ u ∈ guessed l, u ∈ S) : holds T.interp ρ l ↔
      match residue ρ γ l with
      | none => True
      | some F => ∃ k ∈ F, k.eval σ = true := by
  have cell : ∀ {f : Name} {args : List Tm} {v : Fin n}, sig.okTm (.app f args) = true →
      (∀ u ∈ compoundss args, u ∈ S) → (T.fn f (evals T.interp ρ args) = v ↔
        ∃ k ∈ [(⟨.cell f (args.map (value ρ γ)) v, true⟩ : PLit n)], k.eval σ = true) := by
    intro f args v hok hs
    simp only [Signature.okTm, Bool.and_eq_true, decide_eq_true_eq] at hok
    rw [values_right hr hs]
    simp only [List.mem_singleton, exists_eq_left, CNF.Literal.eval_eq_true]
    exact (h.cell f _ hok.1 _ (evals_length _ _ _) v).symm
  cases l with
  | eq q a b =>
    simp only [Signature.okLiteral, Bool.and_eq_true] at hok
    cases q with
    | true =>
      cases a with
      | app f args =>
        have hb := value_right hr (t := b) fun u hu => hs u (List.mem_append_right _ hu)
        show T.fn f (evals T.interp ρ args) = eval T.interp ρ b ↔ _
        simp only [residue, hb]
        exact cell hok.1 fun u hu => hs u (List.mem_append_left _ hu)
      | var x =>
        cases b with
        | var y =>
          show ρ x = ρ y ↔ _
          by_cases e : ρ x = ρ y <;> simp [residue, e]
        | app f args =>
          show ρ x = T.fn f (evals T.interp ρ args) ↔ _
          simp only [residue]
          rw [eq_comm]
          exact cell hok.2 hs
    | false =>
      have ha := value_right hr (t := a) fun u hu => hs u (List.mem_append_left _ hu)
      have hb := value_right hr (t := b) fun u hu => hs u (List.mem_append_right _ hu)
      have same : value ρ γ a = value ρ γ b ↔ eval T.interp ρ a = eval T.interp ρ b :=
        ⟨fun h => ha.symm.trans (h.trans hb), fun h => ha.trans (Eq.trans h hb.symm)⟩
      show eval T.interp ρ a ≠ eval T.interp ρ b ↔ _
      by_cases e : value ρ γ a = value ρ γ b
      · rw [show residue ρ γ (.eq false a b) = some [] from ite_eq_left e]
        exact ⟨fun hn => absurd (same.mp e) hn, fun ⟨k, hk, _⟩ => absurd hk List.not_mem_nil⟩
      · rw [show residue ρ γ (.eq false a b) = none from ite_eq_right e]
        exact ⟨fun _ => trivial, fun _ he => e (same.mpr he)⟩
  | rel q p args =>
    simp only [Signature.okLiteral, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hq : holds T.interp ρ (.rel q p args) ↔ T.rel p (evals T.interp ρ args) = q := by
      cases q
      · show ¬ T.rel p _ = true ↔ _; simp
      · rfl
    rw [hq]
    have table : σ (.rel p (evals T.interp ρ args)) = T.rel p (evals T.interp ρ args) :=
      h.rel p _ hok.1 _ (evals_length T.interp ρ args)
    simp only [residue, values_right hr hs, List.mem_singleton, exists_eq_left,
      CNF.Literal.eval_eq_true]
    exact ⟨fun e => table.trans e, fun e => table.symm.trans e⟩

theorem residues_spec (h : Agrees σ T sig) {ρ : Name → Fin n} {γ : Tm → Fin n} {S : List Tm}
    (hr : Right T ρ γ S) : ∀ C : List Literal, C.all sig.okLiteral = true →
      (∀ u ∈ C.flatMap guessed, u ∈ S) → ((∃ l ∈ C, holds T.interp ρ l) ↔
        match residues ρ γ C with
        | none => True
        | some F => ∃ k ∈ F, k.eval σ = true)
  | [], _, _ => by simp [residues]
  | l :: ls, hok, hs => by
      simp only [List.all_cons, Bool.and_eq_true] at hok
      have h1 := residue_spec h hr l hok.1 fun u hu => hs u (by simp [hu])
      have h2 := residues_spec h hr ls hok.2 fun u hu => hs u (by
        simp only [List.flatMap_cons, List.mem_append]; exact Or.inr hu)
      rw [List.exists_mem_cons_iff, h1, h2]
      cases e1 : residue ρ γ l <;> cases e2 : residues ρ γ ls <;>
        simp [residues, e1, e2, or_and_right, exists_or]

theorem combine_spec (h : Agrees σ T sig) (d : Fin n) (ρ : Name → Fin n) (C : List Literal)
    (hok : C.all sig.okLiteral = true) : (∃ l ∈ C, holds T.interp ρ l) ↔
      ∀ F ∈ combine d ρ C, CNF.Clause.eval σ F = true := by
  have okl : ∀ l ∈ C, sig.okLiteral l = true := List.all_eq_true.mp hok
  have mem : ∀ u, u ∈ bodyTerms C ↔ u ∈ C.flatMap guessed := fun u => List.mem_dedup
  have closed : Closed sig (bodyTerms C) := by
    constructor
    · intro t ht
      obtain ⟨l, inC, ht⟩ := List.mem_flatMap.mp ((mem t).mp ht)
      have hl := okl l inC
      clear inC
      cases l with
      | eq q a b =>
        simp only [Signature.okLiteral, Bool.and_eq_true] at hl
        cases q with
        | false =>
          rcases List.mem_append.mp ht with ht | ht
          · exact ok_of_mem hl.1 ht
          · exact ok_of_mem hl.2 ht
        | true =>
          cases a with
          | app f args =>
            have ha := hl.1
            simp only [Signature.okTm, Bool.and_eq_true] at ha
            rcases List.mem_append.mp ht with ht | ht
            · exact oks_of_mem ha.2 ht
            · exact ok_of_mem hl.2 ht
          | var x =>
            cases b with
            | var y => simp [guessed] at ht
            | app f args =>
              have hb := hl.2
              simp only [Signature.okTm, Bool.and_eq_true] at hb
              exact oks_of_mem hb.2 ht
      | rel q p args =>
        simp only [Signature.okLiteral, Bool.and_eq_true] at hl
        exact oks_of_mem hl.2 ht
    · intro t ht u hu
      obtain ⟨l, hl, ht⟩ := List.mem_flatMap.mp ((mem t).mp ht)
      refine (mem u).mpr (List.mem_flatMap.mpr ⟨l, hl, ?_⟩)
      cases l with
      | eq q a b =>
        cases q with
        | false =>
          rcases List.mem_append.mp ht with ht | ht
          · exact List.mem_append_left _ (mem_compounds_trans ht hu)
          · exact List.mem_append_right _ (mem_compounds_trans ht hu)
        | true =>
          cases a with
          | app f args =>
            rcases List.mem_append.mp ht with ht | ht
            · exact List.mem_append_left _ (mem_compoundss_trans ht hu)
            · exact List.mem_append_right _ (mem_compounds_trans ht hu)
          | var x =>
            cases b with
            | var y => simp [guessed] at ht
            | app f args => exact mem_compoundss_trans ht hu
      | rel q p args => exact mem_compoundss_trans ht hu
  have inS : ∀ u ∈ C.flatMap guessed, u ∈ bodyTerms C := fun u hu => (mem u).mpr hu
  constructor
  · intro hC F hF
    obtain ⟨γ, _, hF⟩ := List.mem_filterMap.mp hF
    cases hres : residues ρ γ C with
    | none => rw [hres] at hF; cases hF
    | some G =>
      rw [hres] at hF
      simp only [Option.map_some, Option.some.injEq] at hF
      subst hF
      rw [clause_true]
      by_cases hg : ∀ l ∈ (bodyTerms C).flatMap (guard ρ γ), l.eval σ = false
      · have hr : Right T ρ γ (bodyTerms C) := by
          intro t ht
          have := right_tm h closed hg t (closed.sub t ht)
          cases t with
          | var x =>
            obtain ⟨l, hl, hx⟩ := List.mem_flatMap.mp ((mem _).mp ht)
            exact absurd hx (by
              cases l with
              | eq q a b =>
                cases q with
                | false => simp [guessed, mem_compounds_novar]
                | true =>
                  cases a with
                  | app f args => simp [guessed, mem_compounds_novar, mem_compoundss_novar]
                  | var y => cases b <;> simp [guessed, mem_compoundss_novar]
              | rel q p args => simp [guessed, mem_compoundss_novar])
          | app f args => exact this
        have := (residues_spec h hr C hok inS).mp hC
        rw [hres] at this
        obtain ⟨k, hk, ht⟩ := this
        exact ⟨k, List.mem_append_right _ hk, ht⟩
      · push Not at hg
        obtain ⟨l, hl, ht⟩ := hg
        exact ⟨l, List.mem_append_left _ hl, by simpa using ht⟩
  · intro hall
    obtain ⟨γ, hγ, hr⟩ := exists_assignment d (fun t => eval T.interp ρ t) (bodyTerms C)
    rw [residues_spec h hr C hok inS]
    cases hres : residues ρ γ C with
    | none => trivial
    | some G =>
      have := hall _ (List.mem_filterMap.mpr ⟨γ, hγ, by rw [hres]; rfl⟩)
      obtain ⟨k, hk, ht⟩ := clause_true.mp this
      rcases List.mem_append.mp hk with hk | hk
      · rw [guard_of_right h closed hr k hk] at ht; cases ht
      · exact ⟨k, hk, ht⟩

/-! ## All assignments of the variables -/

mutual
theorem eval_congr (M : Interp) {ρ ρ' : Name → M.D} : ∀ t : Tm, (∀ x ∈ varsTm t, ρ x = ρ' x) →
    eval M ρ t = eval M ρ' t
  | .var x, h => by simpa [eval] using h x (by simp [varsTm])
  | .app f args, h => by simp only [eval]; rw [evals_congr M args h]
theorem evals_congr (M : Interp) {ρ ρ' : Name → M.D} : ∀ ts : List Tm,
    (∀ x ∈ varsTms ts, ρ x = ρ' x) → evals M ρ ts = evals M ρ' ts
  | [], _ => rfl
  | t :: ts, h => by
      simp only [evals]
      rw [eval_congr M t fun x hx => h x (by simp [varsTms, hx]),
        evals_congr M ts fun x hx => h x (by simp [varsTms, hx])]
end

theorem holds_congr (M : Interp) {ρ ρ' : Name → M.D} (l : Literal)
    (h : ∀ x ∈ varsLiteral l, ρ x = ρ' x) : holds M ρ l ↔ holds M ρ' l := by
  cases l with
  | eq q a b =>
    have ha := eval_congr M a fun x hx => h x (by simp [varsLiteral, hx])
    have hb := eval_congr M b fun x hx => h x (by simp [varsLiteral, hx])
    cases q <;> simp only [holds, ha, hb]
  | rel q p args =>
    have ha := evals_congr M args h
    cases q <;> simp only [holds, ha]

theorem valid_iff_assignments (T : Tables n) (d : Fin n) (C : List Literal) :
    valid T.interp C ↔ ∀ ρ ∈ assignments d (bodyVars C), ∃ l ∈ C, holds T.interp ρ l := by
  constructor
  · exact fun h ρ _ => h ρ
  · intro h ρ
    obtain ⟨ρ', h1, h2⟩ := exists_assignment d ρ (bodyVars C)
    obtain ⟨l, hl, hh⟩ := h ρ' h1
    refine ⟨l, hl, (holds_congr T.interp l fun x hx => ?_).mp hh⟩
    exact h2 x (List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨l, hl, hx⟩))

theorem instances_spec (h : Agrees σ T sig) (d : Fin n) {P : List Entry} (hok : sig.ok P = true) :
    T.interp.satisfies P ↔ ∀ F ∈ instances d P, CNF.Clause.eval σ F = true := by
  simp only [Signature.ok, List.all_eq_true] at hok
  constructor
  · intro hT F hF
    obtain ⟨e, he, hF⟩ := List.mem_flatMap.mp hF
    obtain ⟨ρ, _, hF⟩ := List.mem_flatMap.mp hF
    exact (combine_spec h d ρ e.body (List.all_eq_true.mpr (hok e he))).mp (hT e he ρ) F hF
  · intro hall e he
    rw [valid_iff_assignments T d]
    intro ρ hρ
    exact (combine_spec h d ρ e.body (List.all_eq_true.mpr (hok e he))).mpr fun F hF =>
      hall F (List.mem_flatMap.mpr ⟨e, he, List.mem_flatMap.mpr ⟨ρ, hρ, hF⟩⟩)

/-! ## Tables to assignments and back -/

theorem mem_tuples : ∀ {k : ℕ} {vs : List (Fin n)}, vs ∈ tuples n k ↔ vs.length = k
  | 0, vs => by simp [tuples]
  | k + 1, vs => by
      cases vs with
      | nil => simp [tuples]
      | cons v vs => simp [tuples, mem_tuples (k := k)]

/-- The assignment describing given tables. -/
def code (T : Tables n) : Atom n → Bool
  | .cell f vs v => decide (T.fn f vs = v)
  | .rel p vs => T.rel p vs

theorem code_agrees (T : Tables n) (sig : Signature) : Agrees (code T) T sig :=
  ⟨fun _ _ _ _ _ _ => by simp [code], fun _ _ _ _ _ => rfl⟩

/-- The tables read off an assignment; rows without a value get `d`. -/
def decode (d : Fin n) (σ : Atom n → Bool) : Tables n where
  fn f vs := ((List.finRange n).find? fun v => σ (.cell f vs v)).getD d
  rel p vs := σ (.rel p vs)

theorem decode_agrees (d : Fin n) {σ : Atom n → Bool} {sig : Signature}
    (ht : ∀ F ∈ totality (n := n) sig, CNF.Clause.eval σ F = true)
    (hf : ∀ F ∈ functionality (n := n) sig, CNF.Clause.eval σ F = true) :
    Agrees σ (decode d σ) sig := by
  refine ⟨fun f k hk vs hvs v => ?_, fun _ _ _ _ _ => rfl⟩
  obtain ⟨l, hl, hv⟩ := clause_true.mp (ht _ (List.mem_flatMap.mpr
    ⟨(f, k), hk, List.mem_map.mpr ⟨vs, mem_tuples.mpr hvs, rfl⟩⟩))
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hl
  have hu : σ (.cell f vs u) = true := by simpa [CNF.Literal.eval] using hv
  have unique : ∀ {a b : Fin n}, σ (.cell f vs a) = true → σ (.cell f vs b) = true → a = b := by
    intro a b ha hb
    by_contra hne
    have key : ∀ {a b : Fin n}, a < b → σ (.cell f vs a) = true → σ (.cell f vs b) = true → False := by
      intro a b hlt ha hb
      obtain ⟨l, hl, hv⟩ := clause_true.mp (hf [⟨.cell f vs a, false⟩, ⟨.cell f vs b, false⟩]
        (List.mem_flatMap.mpr ⟨(f, k), hk, List.mem_flatMap.mpr ⟨vs, mem_tuples.mpr hvs,
          List.mem_flatMap.mpr ⟨a, List.mem_finRange _, List.mem_filterMap.mpr
            ⟨b, List.mem_finRange _, by simp [hlt]⟩⟩⟩⟩))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> simp [CNF.Literal.eval, ha, hb] at hv
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact key hlt ha hb
    · exact key hlt hb ha
  have found : σ (.cell f vs ((decode d σ).fn f vs)) = true := by
    have : ((List.finRange n).find? fun v => σ (.cell f vs v)).isSome = true :=
      List.find?_isSome.mpr ⟨u, List.mem_finRange u, hu⟩
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp this
    show σ (.cell f vs (((List.finRange n).find? fun v => σ (.cell f vs v)).getD d)) = true
    rw [hw]
    exact List.find?_some (p := fun v => σ (.cell f vs v)) hw
  exact ⟨fun hv => unique found hv, fun e => e ▸ found⟩

theorem eval_encode_iff (d : Fin n) (sig : Signature) (P : List Entry) (σ : Atom n → Bool) :
    (encode d sig P).eval σ = true ↔ (∀ F ∈ totality (n := n) sig, CNF.Clause.eval σ F = true) ∧
      (∀ F ∈ functionality (n := n) sig, CNF.Clause.eval σ F = true) ∧
        ∀ F ∈ instances d P, CNF.Clause.eval σ F = true := by
  rw [CNF.Formula.eval_eq_true]
  simp only [encode, List.mem_append, or_imp, forall_and, and_assoc]

/-- **From tables to a satisfying assignment.** An unsatisfiable encoding excludes all models of
this size. -/
theorem code_satisfies (d : Fin n) {sig : Signature} {P : List Entry} (hok : sig.ok P = true)
    {T : Tables n} (h : T.interp.satisfies P) : (encode d sig P).eval (code T) = true := by
  rw [eval_encode_iff]
  refine ⟨fun F hF => ?_, fun F hF => ?_, (instances_spec (code_agrees T sig) d hok).mp h⟩
  · obtain ⟨s, _, hF⟩ := List.mem_flatMap.mp hF
    obtain ⟨vs, _, rfl⟩ := List.mem_map.mp hF
    exact clause_true.mpr ⟨_, List.mem_map.mpr ⟨T.fn s.1 vs, List.mem_finRange _, rfl⟩,
      by simp [CNF.Literal.eval, code]⟩
  · obtain ⟨s, _, hF⟩ := List.mem_flatMap.mp hF
    obtain ⟨vs, _, hF⟩ := List.mem_flatMap.mp hF
    obtain ⟨v, _, hF⟩ := List.mem_flatMap.mp hF
    obtain ⟨w, _, hF⟩ := List.mem_filterMap.mp hF
    split at hF
    · next hlt =>
      cases hF
      rw [clause_true]
      by_cases e : T.fn s.1 vs = v
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
          by simp [CNF.Literal.eval, code, e, hlt.ne]⟩
      · exact ⟨_, List.mem_cons_self, by simp [CNF.Literal.eval, code, e]⟩
    · cases hF

/-- **From a satisfying assignment to tables.** -/
theorem decode_satisfies (d : Fin n) {sig : Signature} {P : List Entry} (hok : sig.ok P = true)
    {σ : Atom n → Bool} (h : (encode d sig P).eval σ = true) :
    (decode d σ).interp.satisfies P := by
  rw [eval_encode_iff] at h
  exact (instances_spec (decode_agrees d h.1 h.2.1) d hok).mpr h.2.2

/-! ## Every model of the size -/

/-- Copy a model along a numbering of its elements. -/
noncomputable def tablesOf (M : Interp) (e : M.D ≃ Fin n) : Tables n where
  fn f vs := e (M.fn f (vs.map e.symm))
  rel p vs := by classical exact decide (M.rel p (vs.map e.symm))

mutual
theorem eval_tablesOf (M : Interp) (e : M.D ≃ Fin n) (ρ : Name → Fin n) : ∀ t : Tm,
    eval (tablesOf M e).interp ρ t = e (eval M (fun x => e.symm (ρ x)) t)
  | .var x => (e.apply_symm_apply (ρ x)).symm
  | .app f args => by
      show e (M.fn f ((evals (tablesOf M e).interp ρ args).map e.symm)) = _
      rw [evals_tablesOf M e ρ args, List.map_map]
      simp [eval]
theorem evals_tablesOf (M : Interp) (e : M.D ≃ Fin n) (ρ : Name → Fin n) : ∀ ts : List Tm,
    evals (tablesOf M e).interp ρ ts = (evals M (fun x => e.symm (ρ x)) ts).map e
  | [] => rfl
  | t :: ts => by
      show eval (tablesOf M e).interp ρ t :: evals (tablesOf M e).interp ρ ts = _
      rw [eval_tablesOf M e ρ t, evals_tablesOf M e ρ ts]; rfl
end

theorem holds_tablesOf (M : Interp) (e : M.D ≃ Fin n) (ρ : Name → Fin n) (l : Literal) :
    holds (tablesOf M e).interp ρ l ↔ holds M (fun x => e.symm (ρ x)) l := by
  cases l with
  | eq q a b =>
    have ha := eval_tablesOf M e ρ a
    have hb := eval_tablesOf M e ρ b
    have key : eval (tablesOf M e).interp ρ a = eval (tablesOf M e).interp ρ b ↔
        eval M (fun x => e.symm (ρ x)) a = eval M (fun x => e.symm (ρ x)) b := by
      rw [ha, hb]; exact e.injective.eq_iff
    cases q
    · exact not_congr key
    · exact key
  | rel q p args =>
    have key : (tablesOf M e).interp.rel p (evals (tablesOf M e).interp ρ args) ↔
        M.rel p (evals M (fun x => e.symm (ρ x)) args) := by
      have table : ∀ vs, (tablesOf M e).rel p vs = true ↔ M.rel p (vs.map e.symm) :=
        fun vs => by simp [tablesOf]
      rw [evals_tablesOf M e ρ args]
      refine (table _).trans ?_
      rw [List.map_map]
      simp
    cases q
    · exact not_congr key
    · exact key

theorem tablesOf_satisfies {M : Interp} (e : M.D ≃ Fin n) {P : List Entry} (h : M.satisfies P) :
    (tablesOf M e).interp.satisfies P := by
  intro E hE ρ
  obtain ⟨l, hl, hh⟩ := h E hE fun x => e.symm (ρ x)
  exact ⟨l, hl, (holds_tablesOf M e ρ l).mpr hh⟩

/-- **The encoding is exact**: it is satisfiable iff the problem has a model with `n` elements. -/
theorem encode_iff (d : Fin n) {sig : Signature} {P : List Entry} (hok : sig.ok P = true) :
    (∃ σ, (encode d sig P).eval σ = true) ↔ ∃ M : Interp, Nonempty (M.D ≃ Fin n) ∧ M.satisfies P := by
  constructor
  · rintro ⟨σ, h⟩
    exact ⟨(decode d σ).interp, ⟨Equiv.refl _⟩, decode_satisfies d hok h⟩
  · rintro ⟨M, ⟨e⟩, h⟩
    exact ⟨_, code_satisfies d hok (tablesOf_satisfies e h)⟩

/-- An unsatisfiable encoding: no model with `n` elements. -/
theorem no_model_of_unsat (d : Fin n) {sig : Signature} {P : List Entry} (hok : sig.ok P = true)
    (h : (encode d sig P).Unsat) (M : Interp) (e : M.D ≃ Fin n) : ¬ M.satisfies P := by
  intro hM
  have := h (code (tablesOf M e))
  rw [code_satisfies d hok (tablesOf_satisfies e hM)] at this
  exact absurd this (by decide)

end Encoding

/-! ## Numbered clauses -/

section Numbered

variable {n : ℕ}

/-- Every variable of the formula can be recovered from its number. -/
def recovers (num : Atom n → ℕ) (back : ℕ → Atom n) (F : CNF.Formula (Atom n)) : Bool :=
  F.all fun c => c.all fun l => decide (back (num l.var) = l.var)

theorem unsat_of_numbered {num : Atom n → ℕ} {back : ℕ → Atom n} {F : CNF.Formula (Atom n)}
    (h : recovers num back F = true) (unsat : (CNF.Formula.rename num F).Unsat) : F.Unsat := by
  intro τ
  have := unsat fun k => τ (back k)
  rw [CNF.Formula.eval_rename] at this
  rw [← this]
  apply CNF.Formula.eval_congr
  intro c hc l hl
  simp only [recovers, List.all_eq_true, decide_eq_true_eq] at h
  show τ l.var = τ (back (num l.var))
  rw [h c hc l hl]

/-- **A checked exclusion**: the symbols are in the signature, the numbering loses nothing, and a
proof of unsatisfiability of the numbered clauses is accepted. Then the problem has no model with
`n` elements. -/
theorem no_model_of_lrat (d : Fin n) {sig : Signature} {P : List Entry} (hok : sig.ok P = true)
    {num : Atom n → ℕ} {back : ℕ → Atom n} (h : recovers num back (encode d sig P) = true)
    {proof : ByteArray} (accepted : Mettapedia.GSLT.Logic.PropositionalLRAT.checkText
      (CNF.Formula.toLRAT (CNF.Formula.rename num (encode d sig P))) proof = true)
    (M : Interp) (e : M.D ≃ Fin n) : ¬ M.satisfies P :=
  no_model_of_unsat d hok (unsat_of_numbered h (CNF.Formula.unsat_of_lratText accepted)) M e

/-- Tables satisfy the problem, by evaluation at every assignment. -/
def checkTables (T : Tables n) (d : Fin n) (P : List Entry) : Bool :=
  P.all fun e => (assignments d (bodyVars e.body)).all fun ρ => e.body.any fun l =>
    match l with
    | .eq q a b => decide ((show Fin n from eval T.interp ρ a) = (show Fin n from eval T.interp ρ b)) == q
    | .rel q p args => T.rel p (evals T.interp ρ args) == q

theorem satisfies_of_checkTables {T : Tables n} (d : Fin n) {P : List Entry}
    (h : checkTables T d P = true) : T.interp.satisfies P := by
  intro e he
  rw [valid_iff_assignments T d]
  intro ρ hρ
  simp only [checkTables, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨l, hl, hh⟩ := h e he ρ hρ
  refine ⟨l, hl, ?_⟩
  cases l with
  | eq q a b =>
    have hh := beq_iff_eq.mp hh
    cases q
    · exact @of_decide_eq_false _ (instDecidableEqFin n _ _) hh
    · exact @of_decide_eq_true _ (instDecidableEqFin n _ _) hh
  | rel q p args =>
    have hh := beq_iff_eq.mp hh
    cases q
    · exact fun e => absurd (hh.symm.trans e) (by decide)
    · exact hh

end Numbered

/-! ## Stable models -/

section Stable

variable {A : Type}

/-- Forbid that every literal of a clause is false. -/
def forbid (c : CNF.Clause A) : WRule A where
  head := .empty
  bound := c.length
  body := c.map fun l => ⟨if l.sign then .neg l.var else .pos l.var, 1⟩

/-- A free choice for every listed atom, and one constraint per clause. -/
def aspProgram (atoms : List A) (F : CNF.Formula A) : WProgram A :=
  ⟨.choice atoms, 0, []⟩ :: F.map forbid

open Classical in
/-- A set of atoms as an assignment. -/
noncomputable def asAssignment (S : Set A) : A → Bool := fun a => decide (a ∈ S)

theorem forbid_holds_iff (c : CNF.Clause A) (S : Set A) :
    (forbid c).BodyHolds S S ↔ CNF.Clause.eval (asAssignment S) c = false := by
  classical
  have weight : ∀ c : CNF.Clause A,
      weightIn ((c.map fun l => (⟨if l.sign then .neg l.var else .pos l.var, 1⟩ : WTerm A))) S S ≤ c.length ∧
      (c.length ≤ weightIn ((c.map fun l => (⟨if l.sign then .neg l.var else .pos l.var, 1⟩ : WTerm A))) S S ↔
        CNF.Clause.eval (asAssignment S) c = false) := by
    intro c
    induction c with
    | nil => simp [weightIn]
    | cons l c ih =>
      obtain ⟨le, eq⟩ := ih
      have hl : (WTerm.value (⟨if l.sign then .neg l.var else .pos l.var, 1⟩ : WTerm A) S S =
          if CNF.Literal.eval (asAssignment S) l = false then 1 else 0) := by
        obtain ⟨a, s⟩ := l
        cases s <;> by_cases ha : a ∈ S <;>
          simp [WTerm.value, WLit.Holds, CNF.Literal.eval, asAssignment, ha]
      rw [List.map_cons, weightIn_cons, hl]
      by_cases hv : CNF.Literal.eval (asAssignment S) l = false
      · simp only [hv, ↓reduceIte, List.length_cons, CNF.Clause.eval, List.any_cons, Bool.false_or]
        constructor
        · omega
        · constructor
          · intro h; exact eq.mp (by omega)
          · intro h; have := eq.mpr h; omega
      · have hv' : CNF.Literal.eval (asAssignment S) l = true := by simpa using hv
        simp only [hv', List.length_cons, CNF.Clause.eval, List.any_cons, Bool.true_or]
        constructor
        · simp; omega
        · simp; omega
  exact (weight c).2

/-- **With free choices, stable models are satisfying assignments.** -/
theorem stable_iff_eval (atoms : List A) (F : CNF.Formula A) (S : Set A) :
    (aspProgram atoms F).Stable S ↔ (∀ a ∈ S, a ∈ atoms) ∧ F.eval (asAssignment S) = true := by
  rw [WProgram.stable_iff]
  have constraints : (∀ ρ ∈ aspProgram atoms F, ρ.head = .empty → ¬ ρ.BodyHolds S S) ↔
      F.eval (asAssignment S) = true := by
    rw [CNF.Formula.eval_eq_true]
    simp only [aspProgram, List.forall_mem_cons, reduceCtorEq, false_implies, true_and, List.mem_map]
    constructor
    · intro h c hc
      have := h _ ⟨c, hc, rfl⟩ rfl
      rw [forbid_holds_iff] at this
      simpa using this
    · rintro h _ ⟨c, hc, rfl⟩ _
      rw [forbid_holds_iff, h c hc]
      decide
  have derived : ∀ I N : Set A, (aspProgram atoms F).step I N = {a | a ∈ atoms ∧ a ∈ N} := by
    intro I N
    ext a
    constructor
    · rintro ⟨ρ, hρ, offers, _⟩
      rcases List.mem_cons.mp hρ with rfl | hρ
      · exact offers
      · obtain ⟨c, _, rfl⟩ := List.mem_map.mp hρ
        exact offers.elim
    · intro h
      exact ⟨_, List.mem_cons_self, h, Nat.zero_le _⟩
  have fixed : S = (aspProgram atoms F).glOp S ↔ ∀ a ∈ S, a ∈ atoms := by
    have e : (aspProgram atoms F).glOp S = {a | a ∈ atoms ∧ a ∈ S} := by
      rw [← WProgram.glOp_fixed, derived]
    rw [e]
    constructor
    · intro h a ha
      rw [h] at ha; exact ha.1
    · intro h
      ext a
      exact ⟨fun ha => ⟨h a ha, ha⟩, fun ha => ha.2⟩
  rw [constraints, fixed]

/-- **Reading clauses as rules is not enough**: `{0, 1}` satisfies `0 ∨ ¬1` and `1 ∨ ¬0`, but it is
not a stable model of the rules `0 ← 1` and `1 ← 0`, which support each other in a circle. -/
theorem cycle_satisfied_not_stable :
    CNF.Formula.eval (fun _ : Fin 2 => true) [[⟨0, true⟩, ⟨1, false⟩], [⟨1, true⟩, ⟨0, false⟩]] = true ∧
      ¬ Program.Stable ([⟨0, [1], []⟩, ⟨1, [0], []⟩] : Program (Fin 2)) Set.univ := by
  refine ⟨rfl, fun h => ?_⟩
  have empty : Program.glOp ([⟨0, [1], []⟩, ⟨1, [0], []⟩] : Program (Fin 2)) Set.univ ⊆ ∅ := by
    apply Program.glOp_subset_of_closedUnder
    simp [Program.ClosedUnder, Rule.Holds]
  have : (0 : Fin 2) ∈ (∅ : Set (Fin 2)) := empty (h ▸ Set.mem_univ 0)
  exact this

end Stable

#print axioms encode_iff
#print axioms no_model_of_unsat
#print axioms no_model_of_lrat
#print axioms satisfies_of_checkTables
#print axioms decode_satisfies
#print axioms stable_iff_eval
#print axioms cycle_satisfied_not_stable

end Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Reading
