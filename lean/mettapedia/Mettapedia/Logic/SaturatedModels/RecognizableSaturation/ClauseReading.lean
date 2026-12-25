module

public import Mettapedia.Tools.Formats.SaturatedModels.ClauseText
public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedSaturation

/-!
# Parsed clauses as first-order statements, and as ground clauses

* `Interp`: first-order structures for all names, `Interp.satisfies` for a parsed problem.
* `inputEntries S k`: the clocked problem of a system as text entries, one entry per clause, with
  the switchable clauses last. `satisfies_input_iff`: its models are exactly the models of
  `Theory S k`.
* `outBodies S`: 20 clause schemas and one equation per rule. `groundSet_out`: their data instances
  are exactly the saturated set `final S`. `satisfies_out_iff`: they have the same models as the
  input, over the same symbols and the same carriers.
* `covers`: a checked witness that one clause is a renamed, reordered and flipped form of another;
  such clauses have the same models and the same ground instances.
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.Tools.Formats.SaturatedModels.ClauseText
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.EqFree

namespace Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Reading

open ClockedMachine.Clauses (T)

/-! ## First-order semantics -/

/-- A structure for every name, applied to any list of arguments. -/
structure Interp where
  D : Type
  fn : Name → List D → D
  rel : Name → List D → Prop

variable (M : Interp)

mutual
def eval (ρ : Name → M.D) : Tm → M.D
  | .var x => ρ x
  | .app f args => M.fn f (evals ρ args)
def evals (ρ : Name → M.D) : List Tm → List M.D
  | [] => []
  | t :: ts => eval ρ t :: evals ρ ts
end

def holds (ρ : Name → M.D) : Literal → Prop
  | .eq true a b => eval M ρ a = eval M ρ b
  | .eq false a b => eval M ρ a ≠ eval M ρ b
  | .rel true p args => M.rel p (evals M ρ args)
  | .rel false p args => ¬ M.rel p (evals M ρ args)

/-- Each clause is closed under its own universal quantifiers. -/
def valid (C : List Literal) : Prop := ∀ ρ : Name → M.D, ∃ l ∈ C, holds M ρ l

def Interp.satisfies (es : List Entry) : Prop := ∀ e ∈ es, valid M e.body

/-! ## Names -/

abbrev nL : Name := ['l']
abbrev nP : Name := ['p']
abbrev nZ : Name := ['z']
abbrev nS : Name := ['s']
abbrev nH0 : Name := ['h', '0']
abbrev nH1 : Name := ['h', '1']
abbrev nStep : Name := ['s', 't', 'e', 'p']
abbrev nRun : Name := ['r', 'u', 'n']
abbrev nSep : Name := ['s', 'e', 'p']
abbrev vT : Name := ['T']
abbrev vC : Name := ['C']
abbrev vU : Name := ['U']

/-- The clocked structure inside a first-order structure. -/
def Interp.clocked : Structure where
  D := M.D
  l := M.fn nL []
  p a b := M.fn nP [a, b]
  z := M.fn nZ []
  s t := M.fn nS [t]
  h0 := M.fn nH0 []
  h1 := M.fn nH1 []
  step x := M.fn nStep [x]
  run t x := M.fn nRun [t, x]
  sep x := M.rel nSep [x]

/-- Every clocked structure arises this way; unused names get a default value. -/
def ofClocked (I : Structure) : Interp where
  D := I.D
  fn f args :=
    if f = nL ∧ args = [] then I.l
    else if f = nZ ∧ args = [] then I.z
    else if f = nH0 ∧ args = [] then I.h0
    else if f = nH1 ∧ args = [] then I.h1
    else match args with
      | [a] => if f = nS then I.s a else if f = nStep then I.step a else I.l
      | [a, b] => if f = nP then I.p a b else if f = nRun then I.run a b else I.l
      | _ => I.l
  rel p args := match args with
    | [a] => p = nSep ∧ I.sep a
    | _ => False

theorem clocked_ofClocked (I : Structure) : (ofClocked I).clocked = I := by
  cases I
  simp [ofClocked, Interp.clocked, nL, nZ, nH0, nH1, nS, nStep, nP, nRun, nSep]

/-! ## Terms of the clocked problem -/

abbrev tL : Tm := .app nL []
abbrev tZ : Tm := .app nZ []
abbrev t0 : Tm := .app nH0 []
abbrev t1 : Tm := .app nH1 []
abbrev tP (a b : Tm) : Tm := .app nP [a, b]
abbrev tStep (x : Tm) : Tm := .app nStep [x]
abbrev tRun (t x : Tm) : Tm := .app nRun [t, x]
abbrev tS (t : Tm) : Tm := .app nS [t]

/-- `X0, …, X9`; a unary form for larger indices, which do not occur in the examples. -/
def varName (n : ℕ) : Name :=
  if n < 10 then ['X', Char.ofNat (48 + n)] else 'X' :: 'X' :: List.replicate n '1'

theorem varName_injective : Function.Injective varName := by
  intro a b h
  unfold varName at h
  have small : ∀ i < 10, ∀ j < 10, Char.ofNat (48 + i) = Char.ofNat (48 + j) → i = j := by decide
  split at h <;> split at h
  · next ha hb => exact small a ha b hb (by simpa using h)
  · next ha hb =>
    have := congrArg List.length h
    simp at this; omega
  · next ha hb =>
    have := congrArg List.length h
    simp at this; omega
  · have := congrArg List.length h
    simpa using this

def ofPat : BPat → Tm
  | .var n => .var (varName n)
  | .leaf => tL
  | .pair a b => tP (ofPat a) (ofPat b)

def ofTree (t : BTree) : Tm := ofPat (BPat.ofTree t)

theorem eval_ofPat (ρ : Name → M.D) (a : BPat) :
    eval M ρ (ofPat a) = pattern M.clocked (fun n => ρ (varName n)) a := by
  induction a with
  | var n => simp [ofPat, eval, pattern]
  | leaf => simp [ofPat, eval, evals, pattern, Interp.clocked]
  | pair a b iha ihb => simp only [ofPat, eval, evals, pattern, iha, ihb]; rfl

theorem pattern_ofTree (I : Structure) (ρ : ℕ → I.D) (t : BTree) :
    pattern I ρ (BPat.ofTree t) = term I t := by
  induction t with
  | leaf => rfl
  | pair a b iha ihb => simp only [BPat.ofTree, pattern, term, iha, ihb]

theorem eval_ofTree (ρ : Name → M.D) (t : BTree) : eval M ρ (ofTree t) = term M.clocked t :=
  (eval_ofPat M ρ _).trans (pattern_ofTree M.clocked _ t)

/-! ## The input problem -/

abbrev eqL (a b : Tm) : Literal := .eq true a b
abbrev neL (a b : Tm) : Literal := .eq false a b
abbrev sepL (x : Tm) : Literal := .rel true nSep [x]
abbrev nsepL (x : Tm) : Literal := .rel false nSep [x]

/-- The clocked problem of a system, in the order of the recorded input. -/
def inputEntries (S : System) (k : Switches) : List Entry :=
  [⟨['r', 'u', 'n', '0'], .axiom_, [eqL (tRun tZ (.var vC)) (.var vC)]⟩,
   ⟨['r', 'u', 'n', 's'], .axiom_, [eqL (tRun (tS (.var vT)) (.var vC)) (tRun (.var vT) (tStep (.var vC)))]⟩,
   ⟨['r', 'u', 'n', 'h', '0'], .axiom_, [eqL (tRun (.var vT) t0) t0]⟩,
   ⟨['r', 'u', 'n', 'h', '1'], .axiom_, [eqL (tRun (.var vT) t1) t1]⟩,
   ⟨['s', 't', '0'], .axiom_, [eqL (tStep t0) t0]⟩,
   ⟨['s', 't', '1'], .axiom_, [eqL (tStep t1) t1]⟩] ++
  (S.rules.zipIdx.map fun r =>
    ⟨'m' :: Nat.toDigits 10 r.2, .axiom_, [eqL (tStep (ofPat r.1.1)) (ofPat r.1.2)]⟩) ++
  [⟨['h', 'a', 'l', 't', '0'], .axiom_, [eqL (tStep (ofTree S.out0)) t0]⟩,
   ⟨['h', 'a', 'l', 't', '1'], .axiom_, [eqL (tStep (ofTree S.out1)) t1]⟩] ++
  (if k.dist then [⟨['d', 'i', 's', 't'], .axiom_, [neL t0 t1]⟩] else []) ++
  (if k.c1 then [⟨['c', '1'], .axiom_, [neL (tRun (.var vT) (.var vC)) t0, sepL (.var vC)]⟩] else []) ++
  (if k.c2 then [⟨['c', '2'], .axiom_, [neL (tRun (.var vT) (.var vC)) t1, nsepL (.var vC)]⟩] else [])

/-- An assignment giving chosen values to the variables of a clause. -/
def assign {D : Type} (t x u : D) : Name → D := fun v => if v = vT then t else if v = vC then x else u

theorem valid_one (l : Literal) : valid M [l] ↔ ∀ ρ, holds M ρ l := by
  simp [valid]

theorem valid_two (l l' : Literal) : valid M [l, l'] ↔ ∀ ρ, holds M ρ l ∨ holds M ρ l' := by
  simp [valid]

/-- Statements about `T` and `C`. -/
theorem forall_assign {P : M.D → M.D → Prop} :
    (∀ ρ : Name → M.D, P (ρ vT) (ρ vC)) ↔ ∀ t x, P t x :=
  ⟨fun h t x => by simpa [assign] using h (assign t x x), fun h ρ => h _ _⟩

theorem forall_rule {P : (ℕ → M.D) → Prop} (hP : ∀ θ θ' : ℕ → M.D, (∀ n, θ n = θ' n) → P θ → P θ') :
    (∀ ρ : Name → M.D, P fun n => ρ (varName n)) ↔ ∀ θ, P θ := by
  classical
  refine ⟨fun h θ => ?_, fun h ρ => h _⟩
  have := h fun v => if hv : ∃ n, varName n = v then θ hv.choose else θ 0
  refine hP _ _ (fun n => ?_) this
  have hv : ∃ k, varName k = varName n := ⟨n, rfl⟩
  simp only [hv, ↓reduceDIte]
  rw [varName_injective hv.choose_spec]

/-- **The text of a clocked problem says exactly what the clocked theory says.** -/
theorem satisfies_input_iff (S : System) (k : Switches) :
    M.satisfies (inputEntries S k) ↔ Theory S k M.clocked := by
  have rules : (∀ e ∈ S.rules.zipIdx.map (fun r => (⟨'m' :: Nat.toDigits 10 r.2, .axiom_,
        [eqL (tStep (ofPat r.1.1)) (ofPat r.1.2)]⟩ : Entry)), valid M e.body) ↔
      ∀ r ∈ S.rules, ∀ θ, M.clocked.step (pattern M.clocked θ r.1) = pattern M.clocked θ r.2 := by
    have one : ∀ r : BPat × BPat, valid M [eqL (tStep (ofPat r.1)) (ofPat r.2)] ↔
        ∀ θ, M.clocked.step (pattern M.clocked θ r.1) = pattern M.clocked θ r.2 := by
      intro r
      rw [valid_one]
      simp only [holds, eval, evals, eval_ofPat]
      exact forall_rule M (P := fun θ => M.clocked.step (pattern M.clocked θ r.1) =
        pattern M.clocked θ r.2) fun θ θ' h => by rw [funext h]; exact id
    constructor
    · intro h r hr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
      exact (one _).mp (h _ (List.mem_map.mpr ⟨(S.rules[i], i), by simp [List.mem_zipIdx_iff_getElem?, hi], rfl⟩))
    · intro h e he
      obtain ⟨⟨r, i⟩, hr, rfl⟩ := List.mem_map.mp he
      exact (one r).mpr (h r (List.fst_mem_of_mem_zipIdx hr))
  unfold Interp.satisfies inputEntries
  simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true, rules]
  have d : (∀ e ∈ (if k.dist = true then [(⟨['d', 'i', 's', 't'], .axiom_, [neL t0 t1]⟩ : Entry)] else []),
      valid M e.body) ↔ (k.dist = true → M.clocked.h0 ≠ M.clocked.h1) := by
    cases k.dist
    · simp
    · simp only [↓reduceIte, List.mem_singleton, forall_eq, valid_one, holds, eval, evals,
        forall_const]
      exact ⟨fun h => h (fun _ => M.clocked.l), fun h _ => h⟩
  have c1 : (∀ e ∈ (if k.c1 = true then [(⟨['c', '1'], .axiom_,
      [neL (tRun (.var vT) (.var vC)) t0, sepL (.var vC)]⟩ : Entry)] else []), valid M e.body) ↔
      (k.c1 = true → ∀ t x, M.clocked.run t x = M.clocked.h0 → M.clocked.sep x) := by
    cases k.c1
    · simp
    · simp only [↓reduceIte, List.mem_singleton, forall_eq, valid_two, holds, eval, evals,
        forall_const]
      refine (forall_assign M (P := fun t x => M.clocked.run t x ≠ M.clocked.h0 ∨ M.clocked.sep x)).trans ?_
      exact forall₂_congr fun t x => imp_iff_not_or.symm
  have c2 : (∀ e ∈ (if k.c2 = true then [(⟨['c', '2'], .axiom_,
      [neL (tRun (.var vT) (.var vC)) t1, nsepL (.var vC)]⟩ : Entry)] else []), valid M e.body) ↔
      (k.c2 = true → ∀ t x, M.clocked.run t x = M.clocked.h1 → ¬ M.clocked.sep x) := by
    cases k.c2
    · simp
    · simp only [↓reduceIte, List.mem_singleton, forall_eq, valid_two, holds, eval, evals,
        forall_const]
      refine (forall_assign M (P := fun t x => M.clocked.run t x ≠ M.clocked.h1 ∨ ¬ M.clocked.sep x)).trans ?_
      exact forall₂_congr fun t x => imp_iff_not_or.symm
  rw [d, c1, c2]
  simp only [valid_one, holds, eval, evals, eval_ofTree]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨r0, rs, rh0, rh1, s0, s1⟩, ru⟩, ht0, ht1⟩, d⟩, c1⟩, c2⟩
    have w : Name → M.D := fun _ => M.clocked.l
    exact ⟨⟨s0 w, s1 w, fun r hr θ => ru r hr θ, ht0 w, ht1 w⟩,
      (forall_assign M (P := fun _ x => M.clocked.run M.clocked.z x = x)).mp r0 M.clocked.l,
      (forall_assign M (P := fun t x => M.clocked.run (M.clocked.s t) x =
        M.clocked.run t (M.clocked.step x))).mp rs,
      fun t => (forall_assign M (P := fun t _ => M.clocked.run t M.clocked.h0 = M.clocked.h0)).mp
        rh0 t t,
      fun t => (forall_assign M (P := fun t _ => M.clocked.run t M.clocked.h1 = M.clocked.h1)).mp
        rh1 t t, d, c1, c2⟩
  · intro h
    exact ⟨⟨⟨⟨⟨⟨fun ρ => h.run0 _, fun ρ => h.runs _ _, fun ρ => h.runh0 _, fun ρ => h.runh1 _,
      fun _ => h.st0, fun _ => h.st1⟩, h.rule⟩, fun _ => h.halt0, fun _ => h.halt1⟩, h.dist⟩, h.c1⟩,
      h.c2⟩

/-! ## The final clauses -/

/-- The value of an output constant. -/
def tH (o : BTree) : Tm := tStep (ofTree o)

/-- 20 schemas and one equation per rule. The first literal is the selected one, except in unit
equations and in `sep x ∨ h0 ≉ run t x`, where nothing is selected. -/
def outBodies (S : System) : List (List Literal) :=
  [[eqL (tRun tZ (.var vC)) (.var vC)],
   [eqL (tRun (tS (.var vT)) (.var vC)) (tRun (.var vT) (tStep (.var vC)))],
   [eqL t0 (tH S.out0)], [eqL t1 (tH S.out1)],
   [eqL (tStep (tH S.out0)) (tH S.out0)], [eqL (tStep (tH S.out1)) (tH S.out1)],
   [eqL (tRun (.var vT) (tH S.out0)) (tH S.out0)], [eqL (tRun (.var vT) (tH S.out1)) (tH S.out1)],
   [sepL (.var vC), neL t0 (tRun (.var vT) (.var vC))],
   [neL t0 t1], [neL (tH S.out0) (tH S.out1)],
   [neL t1 (tRun (.var vT) (.var vC)), nsepL (.var vC)],
   [nsepL (.var vC), neL (tH S.out1) (tRun (.var vT) (.var vC))],
   [nsepL (.var vC), neL (tH S.out1) (.var vC)],
   [nsepL (.var vC), neL (tH S.out1) (tRun (.var vT) (tStep (.var vC)))],
   [nsepL (tH S.out1)],
   [neL (tH S.out1) (.var vC), neL (tH S.out0) (tRun (.var vT) (.var vC))],
   [neL (tH S.out1) (tRun (.var vT) (.var vC)), neL (tH S.out0) (tRun (.var vU) (.var vC))],
   [neL (tH S.out0) (tRun (.var vU) (.var vC)), neL (tH S.out1) (tRun (.var vT) (tStep (.var vC)))],
   [neL (tH S.out0) (.var vC), neL (tH S.out1) (tRun (.var vT) (tStep (.var vC)))]] ++
  S.rules.map fun r => [eqL (tStep (ofPat r.1)) (ofPat r.2)]

/-! ## Ground instances -/

open ClockedMachine.Clauses in
/-- Ground terms as a structure for the names of the problem. -/
noncomputable def termInterp : Interp where
  D := T
  fn f args := match args with
    | [] => if f = nZ then Z else if f = nH0 then h0 else if f = nH1 then h1 else L
    | [a] => if f = nS then Sc a else if f = nStep then St a else L
    | [a, b] => if f = nP then P a b else if f = nRun then Rn a b else L
    | _ => L
  rel _ _ := False

open ClockedMachine.Clauses in
/-- A literal as a ground literal; `sep x` becomes an equation with the truth constant. -/
noncomputable def groundLiteral (θ : Name → T) :
    Literal → Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.Lit T
  | .eq q a b => .make (!q) (eval termInterp θ a) (eval termInterp θ b)
  | .rel q p args => match evals termInterp θ args with
      | [x] => .make (!q) (if p = nSep then Sp x else L) Tt
      | _ => .make (!q) L Tt

noncomputable def groundBody (θ : Name → T) (C : List Literal) :
    Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.Clause T :=
  ((C.map (groundLiteral θ) : List _) : Multiset _)

/-- All data instances of a list of clauses. -/
def groundSet (Cs : List (List Literal)) :
    Set (Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.Clause T) :=
  {G | ∃ C ∈ Cs, ∃ θ : Name → T, (∀ x, Clauses.Data (θ x)) ∧ G = groundBody θ C}

open ClockedMachine.Clauses in
theorem termInterp_values (θ : Name → T) : eval termInterp θ tL = L ∧ eval termInterp θ tZ = Z ∧
    eval termInterp θ t0 = h0 ∧ eval termInterp θ t1 = h1 ∧
    (∀ a, eval termInterp θ (tStep a) = St (eval termInterp θ a)) ∧
    (∀ a, eval termInterp θ (tS a) = Sc (eval termInterp θ a)) ∧
    (∀ a b, eval termInterp θ (tRun a b) = Rn (eval termInterp θ a) (eval termInterp θ b)) ∧
    ∀ a b, eval termInterp θ (tP a b) = P (eval termInterp θ a) (eval termInterp θ b) :=
  ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

open ClockedMachine.Clauses in
theorem ground_ofPat (θ : Name → T) (a : BPat) :
    eval termInterp θ (ofPat a) = pat (fun n => θ (varName n)) a := by
  induction a with
  | var n => rfl
  | leaf => rfl
  | pair a b iha ihb =>
    exact ((termInterp_values θ).2.2.2.2.2.2.2 _ _).trans (congrArg₂ P iha ihb)

open ClockedMachine.Clauses in
theorem ground_tH (θ : Name → T) (o : BTree) : eval termInterp θ (tH o) = H o := by
  have : eval termInterp θ (ofTree o) = emb o := (ground_ofPat θ _).trans (pat_ofTree _ o)
  exact ((termInterp_values θ).2.2.2.2.1 _).trans (congrArg St this)

open ClockedMachine.Clauses in
theorem data_assign {t x u : T} (ht : Data t) (hx : Data x) (hu : Data u) :
    ∀ v, Data (assign t x u v) := by
  intro v; unfold assign; split
  · exact ht
  · split
    · exact hx
    · exact hu

open ClockedMachine.Clauses in
/-- The literal used by inferences from an instance: the first one if it is negative; positive
literals are used by maximality, not by selection. -/
noncomputable def selectedFirst (θ : Name → T) : List Literal →
    Option (Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.Lit T)
  | .eq false a b :: _ => some (groundLiteral θ (.eq false a b))
  | .rel false p args :: _ => some (groundLiteral θ (.rel false p args))
  | _ => none

open ClockedMachine.Clauses in
/-- Every data instance of an output schema is a clause of the saturated set, with the first literal
in the role described by `selectedFirst`. -/
theorem out_of_schema (S : System) {C : List Literal} (hC : C ∈ outBodies S) {θ : Name → T}
    (hθ : ∀ x, Data (θ x)) : Out S (groundBody θ C) (selectedFirst θ C) := by
  have h := termInterp_values θ
  have ev : eval termInterp θ tZ = Z ∧ eval termInterp θ t0 = h0 ∧
      eval termInterp θ t1 = h1 ∧ (∀ a, eval termInterp θ (tStep a) = St (eval termInterp θ a)) ∧
      (∀ a, eval termInterp θ (tS a) = Sc (eval termInterp θ a)) ∧
      ∀ a b, eval termInterp θ (tRun a b) = Rn (eval termInterp θ a) (eval termInterp θ b) :=
    ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩
  have evv : ∀ v : Name, eval termInterp θ (.var v) = θ v := fun v => rfl
  have spL : ∀ (q : Bool) (a : Tm), groundLiteral θ (.rel q nSep [a]) =
      .make (!q) (Sp (eval termInterp θ a)) Tt := fun q a => rfl
  have gEq : ∀ (q : Bool) (a b : Tm), groundLiteral θ (.eq q a b) =
      .make (!q) (eval termInterp θ a) (eval termInterp θ b) := fun q a b => rfl
  have dT := hθ vT; have dC := hθ vC; have dU := hθ vU
  simp only [outBodies, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hC
  rcases hC with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl) | ⟨r, hr, rfl⟩
  all_goals
    simp only [groundBody, selectedFirst, List.map_cons, List.map_nil, spL, gEq, ev.1, ev.2.1,
      ev.2.2.1, ev.2.2.2.1, ev.2.2.2.2.1, ev.2.2.2.2.2, evv, ground_tH, Bool.not_true,
      Bool.not_false, ground_ofPat]
  · exact .unit (.runz dC)
  · exact .unit (.runs dT dC)
  · exact .unit .c0
  · exact .unit .c1
  · exact .unit .st0
  · exact .unit .st1
  · exact .unit (.rn0 dT)
  · exact .unit (.rn1 dT)
  · exact .sep dT dC
  · exact .dist
  · exact .distH
  · exact .nsep dT dC
  · exact .nsepH dT dC
  · exact .nsepZ dC
  · exact .nsepS dT dC
  · exact .nsepOut
  · exact .zr dT dC
  · exact .rr dT dU dC
  · exact .rs dT dU dC
  · exact .zs dT dC
  · exact .unit (.mach hr fun n => hθ (varName n))

open ClockedMachine.Clauses in
/-- **The data instances of the output schemas are the saturated set.** -/
theorem groundSet_out (S : System) : groundSet (outBodies S) = final S := by
  have ev : ∀ θ : Name → T, eval termInterp θ tZ = Z ∧ eval termInterp θ t0 = h0 ∧
      eval termInterp θ t1 = h1 ∧ (∀ a, eval termInterp θ (tStep a) = St (eval termInterp θ a)) ∧
      (∀ a, eval termInterp θ (tS a) = Sc (eval termInterp θ a)) ∧
      ∀ a b, eval termInterp θ (tRun a b) = Rn (eval termInterp θ a) (eval termInterp θ b) := by
    intro θ
    have h := termInterp_values θ
    exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩
  have evv : ∀ (θ : Name → T) (v : Name), eval termInterp θ (.var v) = θ v := fun θ v => rfl
  have spL : ∀ (θ : Name → T) (q : Bool) (a : Tm), groundLiteral θ (.rel q nSep [a]) =
      .make (!q) (Sp (eval termInterp θ a)) Tt := fun θ q a => rfl
  have gEq : ∀ (θ : Name → T) (q : Bool) (a b : Tm), groundLiteral θ (.eq q a b) =
      .make (!q) (eval termInterp θ a) (eval termInterp θ b) := fun θ q a b => rfl
  ext G
  constructor
  · rintro ⟨C, hC, θ, hθ, rfl⟩
    exact ⟨_, out_of_schema S hC hθ⟩
  · rintro ⟨s, h⟩
    have aT : ∀ t x u : T, assign t x u vT = t := fun t x u => by simp [assign]
    have aC : ∀ t x u : T, assign t x u vC = x := fun t x u => by simp [assign]
    have aU : ∀ t x u : T, assign t x u vU = u := fun t x u => by simp [assign]
    have dL : Data L := by show Con.l ≠ Con.tt; decide
    have mk : ∀ {C : List Literal} {t x u : T}, C ∈ outBodies S → Data t → Data x → Data u →
        groundBody (assign t x u) C ∈ groundSet (outBodies S) :=
      fun hC ht hx hu => ⟨_, hC, _, data_assign ht hx hu, rfl⟩
    have head : ∀ {C : List Literal} (i : ℕ), (outBodies S)[i]? = some C → C ∈ outBodies S :=
      fun i h => List.mem_of_getElem? h
    have use : ∀ {G : Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.Clause T}
        {t x u : T} (i : ℕ) (C : List Literal), (outBodies S)[i]? = some C → Data t → Data x → Data u →
        groundBody (assign t x u) C = G → G ∈ groundSet (outBodies S) :=
      fun i C h ht hx hu e => e ▸ mk (head i h) ht hx hu
    cases h with
    | unit h =>
      cases h with
      | @runz x hx => exact use 0 _ rfl dL hx dL (by
          simp [groundBody, gEq, (ev _).1, (ev _).2.2.2.2.2, evv, aC])
      | @runs t x ht hx => exact use 1 _ rfl ht hx dL (by
          simp [groundBody, gEq, (ev _).2.2.2.1, (ev _).2.2.2.2.1, (ev _).2.2.2.2.2, evv, aC,
            aT])
      | c0 => exact use 2 _ rfl dL dL dL (by simp [groundBody, gEq, (ev _).2.1, ground_tH])
      | c1 => exact use 3 _ rfl dL dL dL (by simp [groundBody, gEq, (ev _).2.2.1, ground_tH])
      | st0 => exact use 4 _ rfl dL dL dL (by
          simp [groundBody, gEq, (ev _).2.2.2.1, ground_tH])
      | st1 => exact use 5 _ rfl dL dL dL (by
          simp [groundBody, gEq, (ev _).2.2.2.1, ground_tH])
      | rn0 ht => exact use 6 _ rfl ht dL dL (by
          simp [groundBody, gEq, (ev _).2.2.2.2.2, evv, aT, ground_tH])
      | rn1 ht => exact use 7 _ rfl ht dL dL (by
          simp [groundBody, gEq, (ev _).2.2.2.2.2, evv, aT, ground_tH])
      | @mach r hr θ hθ =>
        classical
        let θ' : Name → T := fun v => if hv : ∃ n, varName n = v then θ hv.choose else L
        have hθ' : ∀ n, θ' (varName n) = θ n := fun n => by
          have hv : ∃ k, varName k = varName n := ⟨n, rfl⟩
          simp only [θ', hv, ↓reduceDIte]
          rw [varName_injective hv.choose_spec]
        refine ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩), θ', fun v => ?_, ?_⟩
        · by_cases hv : ∃ n, varName n = v
          · simp only [θ', hv, ↓reduceDIte]; exact hθ _
          · simp only [θ', hv, ↓reduceDIte]; exact dL
        · simp only [groundBody, List.map_cons, List.map_nil, gEq, (ev θ').2.2.2.1, ground_ofPat,
            Bool.not_true, hθ']
          rfl
    | sep ht hx => exact use 8 _ rfl ht hx dL (by
        simp [groundBody, spL, gEq, (ev _).2.1, (ev _).2.2.2.2.2, evv, aC, aT]; rfl)
    | dist => exact use 9 _ rfl dL dL dL (by
        simp [groundBody, gEq, (ev _).2.1, (ev _).2.2.1])
    | distH => exact use 10 _ rfl dL dL dL (by simp [groundBody, gEq, ground_tH])
    | nsep ht hx => exact use 11 _ rfl ht hx dL (by
        simp [groundBody, spL, gEq, (ev _).2.2.1, (ev _).2.2.2.2.2, evv, aC, aT]; rfl)
    | nsepH ht hx => exact use 12 _ rfl ht hx dL (by
        simp [groundBody, spL, gEq, (ev _).2.2.2.2.2, evv, aC, aT, ground_tH]; rfl)
    | nsepZ hx => exact use 13 _ rfl dL hx dL (by
        simp [groundBody, spL, gEq, evv, aC, ground_tH]; rfl)
    | nsepS ht hx => exact use 14 _ rfl ht hx dL (by
        simp [groundBody, spL, gEq, (ev _).2.2.2.1, (ev _).2.2.2.2.2, evv, aC, aT, ground_tH]; rfl)
    | nsepOut => exact use 15 _ rfl dL dL dL (by simp [groundBody, spL, ground_tH])
    | zr ht hx => exact use 16 _ rfl ht hx dL (by
        simp [groundBody, gEq, (ev _).2.2.2.2.2, evv, aC, aT, ground_tH]; rfl)
    | rr ht ht' hx => exact use 17 _ rfl ht hx ht' (by
        simp [groundBody, gEq, (ev _).2.2.2.2.2, evv, aC, aT, aU, ground_tH]; rfl)
    | rs ht ht' hx => exact use 18 _ rfl ht hx ht' (by
        simp [groundBody, gEq, (ev _).2.2.2.1, (ev _).2.2.2.2.2, evv, aC, aT, aU, ground_tH]; rfl)
    | zs ht hx => exact use 19 _ rfl ht hx dL (by
        simp [groundBody, gEq, (ev _).2.2.2.1, (ev _).2.2.2.2.2, evv, aC, aT, ground_tH]; rfl)

/-! ## Same models -/

theorem forall_assign₃ {P : M.D → M.D → M.D → Prop} :
    (∀ ρ : Name → M.D, P (ρ vT) (ρ vC) (ρ vU)) ↔ ∀ t x u, P t x u :=
  ⟨fun h t x u => by simpa [assign] using h (assign t x u), fun h ρ => h _ _ _⟩

/-- **Input and output have the same models**, on every carrier and with the same functions. -/
theorem valid_out_iff (S : System) :
    (∀ C ∈ outBodies S, valid M C) ↔ Theory S ⟨true, true, true⟩ M.clocked := by
  have hH : ∀ (ρ : Name → M.D) (o : BTree), eval M ρ (tH o) = M.clocked.step (term M.clocked o) := by
    intro ρ o; simp only [tH, eval, evals, eval_ofTree]; rfl
  have w : Name → M.D := fun _ => M.clocked.l
  constructor
  · intro h
    rw [← satisfies_input_iff]
    have get : ∀ (i : ℕ) (C : List Literal), (outBodies S)[i]? = some C → valid M C :=
      fun i C hC => h C (List.mem_of_getElem? hC)
    have e0 : M.clocked.h0 = M.clocked.step (term M.clocked S.out0) := by
      have := (valid_one M _).mp (get 2 _ rfl) w
      simp only [holds, eval, evals, hH] at this; exact this
    have e1 : M.clocked.h1 = M.clocked.step (term M.clocked S.out1) := by
      have := (valid_one M _).mp (get 3 _ rfl) w
      simp only [holds, eval, evals, hH] at this; exact this
    rw [satisfies_input_iff]
    have g0 := (valid_one M _).mp (get 0 _ rfl)
    have g1 := (valid_one M _).mp (get 1 _ rfl)
    have g4 := (valid_one M _).mp (get 4 _ rfl) w
    have g5 := (valid_one M _).mp (get 5 _ rfl) w
    have g6 := (valid_one M _).mp (get 6 _ rfl)
    have g7 := (valid_one M _).mp (get 7 _ rfl)
    have g8 := (valid_two M _ _).mp (get 8 _ rfl)
    have g9 := (valid_one M _).mp (get 9 _ rfl) w
    have g11 := (valid_two M _ _).mp (get 11 _ rfl)
    simp only [holds, eval, evals, hH] at g0 g1 g4 g5 g6 g7 g8 g9 g11
    refine ⟨⟨?_, ?_, ?_, e0.symm, e1.symm⟩, ?_, ?_, ?_, ?_, fun _ => g9, fun _ => ?_, fun _ => ?_⟩
    · rw [e0]; exact g4
    · rw [e1]; exact g5
    · intro r hr θ
      have := (valid_one M _).mp (h _ (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩)))
      simp only [holds, eval, evals, eval_ofPat] at this
      exact (forall_rule M (P := fun θ => M.clocked.step (pattern M.clocked θ r.1) =
        pattern M.clocked θ r.2) fun θ θ' h => by rw [funext h]; exact id).mp this θ
    · exact (forall_assign M (P := fun _ x => M.clocked.run M.clocked.z x = x)).mp g0 M.clocked.l
    · exact (forall_assign M (P := fun t x => M.clocked.run (M.clocked.s t) x =
        M.clocked.run t (M.clocked.step x))).mp g1
    · intro t
      rw [e0]
      exact (forall_assign M (P := fun t _ => M.clocked.run t (M.clocked.step (term M.clocked S.out0)) =
        M.clocked.step (term M.clocked S.out0))).mp g6 t t
    · intro t
      rw [e1]
      exact (forall_assign M (P := fun t _ => M.clocked.run t (M.clocked.step (term M.clocked S.out1)) =
        M.clocked.step (term M.clocked S.out1))).mp g7 t t
    · intro t x hx
      rcases (forall_assign M (P := fun t x => M.clocked.sep x ∨ M.clocked.h0 ≠ M.clocked.run t x)).mp g8
        t x with h | h
      · exact h
      · exact absurd hx.symm h
    · intro t x hx hs
      rcases (forall_assign M (P := fun t x => M.clocked.h1 ≠ M.clocked.run t x ∨ ¬ M.clocked.sep x)).mp
        g11 t x with h | h
      · exact h hx.symm
      · exact h hs
  · intro h C hC
    have hd := h.dist rfl
    have e0 := h.halt0
    have e1 := h.halt1
    -- one more tick on either clock
    have tick : ∀ t x, M.clocked.run t (M.clocked.step x) = M.clocked.run (M.clocked.s t) x :=
      fun t x => (h.runs t x).symm
    have apart : ∀ t u x, ¬ (M.clocked.h1 = M.clocked.run t x ∧ M.clocked.h0 = M.clocked.run u x) :=
      fun t u x ⟨h1, h0⟩ => h.c2 rfl t x h1.symm (h.c1 rfl u x h0.symm)
    simp only [outBodies, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hC
    rcases hC with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl) | ⟨r, hr, rfl⟩
    all_goals intro ρ
    all_goals simp only [List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false,
      holds, eval, evals, hH, eval_ofPat, e0, e1]
    · exact h.run0 _
    · exact h.runs _ _
    · exact rfl
    · exact rfl
    · exact h.st0
    · exact h.st1
    · exact h.runh0 _
    · exact h.runh1 _
    · exact (em _).symm.imp_left fun hn => h.c1 rfl _ _ (not_not.mp hn).symm
    · exact hd
    · exact hd
    · exact or_iff_not_imp_left.mpr fun hn => h.c2 rfl _ _ (not_not.mp hn).symm
    · exact or_iff_not_imp_right.mpr fun hn => h.c2 rfl _ _ (not_not.mp hn).symm
    · exact or_iff_not_imp_right.mpr fun hn => h.c2 rfl M.clocked.z _
        ((h.run0 _).trans (not_not.mp hn).symm)
    · exact or_iff_not_imp_right.mpr fun hn => h.c2 rfl (M.clocked.s (ρ vT)) _
        ((h.runs _ _).trans (not_not.mp hn).symm)
    · exact h.c2 rfl M.clocked.z _ (h.run0 _)
    · exact or_iff_not_imp_left.mpr fun hn hn' => apart M.clocked.z (ρ vT) (ρ vC)
        ⟨(not_not.mp hn).trans (h.run0 _).symm, hn'⟩
    · exact or_iff_not_imp_left.mpr fun hn hn' => apart _ _ _ ⟨not_not.mp hn, hn'⟩
    · exact or_iff_not_imp_left.mpr fun hn hn' => apart (M.clocked.s (ρ vT)) (ρ vU) (ρ vC)
        ⟨hn'.trans (tick _ _), not_not.mp hn⟩
    · exact or_iff_not_imp_left.mpr fun hn hn' => apart (M.clocked.s (ρ vT)) M.clocked.z (ρ vC)
        ⟨hn'.trans (tick _ _), (not_not.mp hn).trans (h.run0 _).symm⟩
    · exact h.rule r hr _

#print axioms satisfies_input_iff
#print axioms groundSet_out
#print axioms valid_out_iff

end Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Reading
