module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge

/-!
# The module's values, and its rows read at values

The Lean kernel module computes on ground terms, so its values are its ground terms (`KVal`: a head
applied to its arguments one at a time), and its decoder `kEval` builds one for every head. Reading
a value as a datum of the specification (a natural, a term, an environment) is not the decoder's
business: the head specification reads each argument at the type the specification gives it.

A head specification `S c vs w` says that `w` is a right answer to the call of the head `c` on the
values `vs`. Made strict (`strictHS`), it also demands an answer. A rule is sound at values
(`ValSound`) when, at every valuation of its variables, the specification of its left side holds of
its right side whenever its premises hold: its calls' specifications and the host's specification
`H` of its queries. For a rule built from heads and variables (`RuleConOnly`), whose premises call
heads (`CallsApp`) and whose variables are bound in order (`RangeRestricted`), soundness at values
gives `RowSound` at every substitution (`rowSound_of_valSound`), given that every host atom is
ground and satisfies `H` (`HostOK`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.KernelModule

open Mettapedia.Logic.LP (Term Atom Subst)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge

/-- A ground term of the module: a head applied to its arguments one at a time. -/
inductive KVal where
  | atom (c : String)
  | app (f a : KVal)
  deriving Inhabited, DecidableEq

namespace KVal

/-- The head `c` applied to the values `vs`. -/
def spine (c : String) (vs : List KVal) : KVal := vs.foldl app (atom c)

@[simp] theorem spine_nil (c : String) : spine c [] = atom c := rfl

end KVal

/-- The module's decoder: every head builds a value. -/
def kEval (c : String) (vs : List KVal) : Option KVal := some (KVal.spine c vs)

/-- A head specification made strict: the call must have an answer, and `S` must hold of it. -/
def strictHS (S : String → List KVal → KVal → Prop) (c : String) (vs : List KVal) :
    Option KVal → Prop
  | some w => S c vs w
  | none => False

@[simp] theorem strictHS_some (S : String → List KVal → KVal → Prop) (c : String) (vs : List KVal)
    (w : KVal) : strictHS S c vs (some w) = S c vs w := rfl

@[simp] theorem strictHS_none (S : String → List KVal → KVal → Prop) (c : String)
    (vs : List KVal) : strictHS S c vs none = False := rfl

theorem sequenceOption_map_some {α : Type} : ∀ l : List α, sequenceOption (l.map some) = some l
  | [] => rfl
  | x :: xs => by simp [sequenceOption_map_some xs]

theorem eq_map_some_of_sequenceOption {α : Type} :
    ∀ {os : List (Option α)} {vs : List α}, sequenceOption os = some vs → os = vs.map some
  | [], vs, h => by
    simp only [sequenceOption_nil, Option.some.injEq] at h
    subst h; rfl
  | none :: _, _, h => by simp at h
  | some x :: xs, vs, h => by
    simp only [sequenceOption_cons_some, Option.map_eq_some_iff] at h
    obtain ⟨ys, hys, rfl⟩ := h
    simp [eq_map_some_of_sequenceOption hys]

section Terms

variable {L : Type}

/-- The arguments of the head `c` at arity `n`, indexed as the signature indexes them. -/
abbrev Args (L : Type) (c : String) (n : ℕ) : Type :=
  Fin ((readingSignature foSignature L).functionArity (Head.con (c, n))) → FTerm L

/-- The value of a term whose variables are valued by `σ`. -/
def tv (σ : ℕ → KVal) : FTerm L → KVal
  | .var x => σ x
  | .app (.con (c, _)) ts => KVal.spine c (List.ofFn fun i => tv σ (ts i))
  | _ => .atom ""

@[simp] theorem tv_var (σ : ℕ → KVal) (x : ℕ) : tv σ (Term.var x : FTerm L) = σ x := rfl

theorem tv_con (σ : ℕ → KVal) {c : String} {n : ℕ} (ts : Args L c n) :
    tv σ (Term.app (Head.con (c, n)) ts : FTerm L) =
      KVal.spine c (List.ofFn fun i => tv σ (ts i)) := rfl

theorem tv_mkApp (σ : ℕ → KVal) (c : String) (args : List (FTerm L)) :
    tv σ (mkApp c args) = KVal.spine c (args.map (tv σ)) := by
  simp only [mkApp, tv]
  congr 1
  apply List.ext_get (by simp [Head.arity])
  intro n h1 h2
  simp only [List.get_eq_getElem, List.getElem_ofFn, List.getElem_map]
  rfl

/-- Only heads and variables occur in the term. -/
def ConOnly : FTerm L → Prop
  | .var _ => True
  | .app (.con _) ts => ∀ i, ConOnly (ts i)
  | _ => False

theorem freeVars_con {c : String} {n : ℕ} (ts : Args L c n) (i) :
    (ts i).freeVars ⊆ (Term.app (Head.con (c, n)) ts : FTerm L).freeVars := by
  intro x hx
  simp only [Term.freeVars, Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨i, hx⟩

theorem evalTerm_con {c : String} {n : ℕ} (ts : Args L c n) :
    evalTerm kEval (Term.app (Head.con (c, n)) ts : FTerm L) =
      (sequenceOption (List.ofFn fun i => evalTerm kEval (ts i))).map (KVal.spine c) := by
  conv_lhs => unfold evalTerm
  split <;> simp_all [kEval]

theorem evalTerm_applyTerm (θ : FSubst L) (σ : ℕ → KVal) :
    ∀ (t : FTerm L), ConOnly t → (∀ x ∈ t.freeVars, evalTerm kEval (θ x) = some (σ x)) →
      evalTerm kEval (θ.applyTerm t) = some (tv σ t)
  | .var x, _, h => by
    simpa [Subst.applyTerm, tv] using h x (by simp [Term.freeVars])
  | .app (.con (c, n)) ts, hc, h => by
    have ih : ∀ i, evalTerm kEval (θ.applyTerm (ts i)) = some (tv σ (ts i)) := fun i =>
      evalTerm_applyTerm θ σ (ts i) (hc i) fun x hx => h x (freeVars_con ts i hx)
    have hl : (List.ofFn fun i => evalTerm kEval (θ.applyTerm (ts i))) =
        (List.ofFn fun i => tv σ (ts i)).map some := by
      rw [List.map_ofFn]
      exact congrArg List.ofFn (funext ih)
    simp only [Subst.applyTerm]
    rw [evalTerm_con, hl, sequenceOption_map_some]
    rfl
  | .app (.rel _) _, hc, _ => hc.elim
  | .app .demand _, hc, _ => hc.elim
  | .app .value _, hc, _ => hc.elim
  | .app (.stage _ _) _, hc, _ => hc.elim
  | .const c, _, _ => nomatch c

theorem getElem_of_sequenceOption {α : Type} {n : ℕ} {f : Fin n → Option α} {vs : List α}
    (h : sequenceOption (List.ofFn f) = some vs) (i : Fin n) : ∃ w, f i = some w := by
  have hl := congrArg (fun l => l[i.1]?) (eq_map_some_of_sequenceOption h)
  simp only [List.getElem?_ofFn, List.getElem?_map, i.2, dite_true] at hl
  cases hv : vs[i.1]? with
  | none => rw [hv] at hl; simp at hl
  | some w => rw [hv] at hl; exact ⟨w, by simpa using hl⟩

theorem evalTerm_vars (θ : FSubst L) :
    ∀ (t : FTerm L) {v : KVal}, evalTerm kEval (θ.applyTerm t) = some v →
      ∀ x ∈ t.freeVars, ∃ w, evalTerm kEval (θ x) = some w
  | .var x, v, h, y, hy => by
    simp only [Term.freeVars, Finset.mem_singleton] at hy
    subst hy
    exact ⟨v, by simpa [Subst.applyTerm] using h⟩
  | .app (.con (c, n)) ts, v, h, y, hy => by
    simp only [Term.freeVars, Finset.mem_biUnion, Finset.mem_univ, true_and] at hy
    obtain ⟨i, hi⟩ := hy
    simp only [Subst.applyTerm] at h
    rw [evalTerm_con, Option.map_eq_some_iff] at h
    obtain ⟨vs, hvs, -⟩ := h
    obtain ⟨w, hw⟩ := getElem_of_sequenceOption hvs i
    exact evalTerm_vars θ (ts i) hw y hi
  | .app (.rel _) _, _, h, _, _ => by simp [Subst.applyTerm, evalTerm] at h
  | .app .demand _, _, h, _, _ => by simp [Subst.applyTerm, evalTerm] at h
  | .app .value _, _, h, _, _ => by simp [Subst.applyTerm, evalTerm] at h
  | .app (.stage _ _) _, _, h, _, _ => by simp [Subst.applyTerm, evalTerm] at h
  | .const c, _, _, _, _ => nomatch c

theorem args_vars {c : String} {n : ℕ} (θ : FSubst L) (ts : Args L c n) {vs : List KVal}
    (h : sequenceOption (List.ofFn fun i => evalTerm kEval (θ.applyTerm (ts i))) = some vs) :
    ∀ x ∈ (Term.app (Head.con (c, n)) ts : FTerm L).freeVars,
      ∃ w, evalTerm kEval (θ x) = some w := by
  intro x hx
  simp only [Term.freeVars, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
  obtain ⟨i, hi⟩ := hx
  obtain ⟨w, hw⟩ := getElem_of_sequenceOption h i
  exact evalTerm_vars θ (ts i) hw x hi

theorem args_eval {c : String} {n : ℕ} (θ : FSubst L) (σ : ℕ → KVal) (ts : Args L c n)
    (hc : ∀ i, ConOnly (ts i))
    (h : ∀ x ∈ (Term.app (Head.con (c, n)) ts : FTerm L).freeVars,
      evalTerm kEval (θ x) = some (σ x)) :
    sequenceOption (List.ofFn fun i => evalTerm kEval (θ.applyTerm (ts i))) =
      some (List.ofFn fun i => tv σ (ts i)) := by
  have hl : (List.ofFn fun i => evalTerm kEval (θ.applyTerm (ts i))) =
      (List.ofFn fun i => tv σ (ts i)).map some := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext fun i =>
      evalTerm_applyTerm θ σ (ts i) (hc i) fun x hx => h x (freeVars_con ts i hx))
  rw [hl, sequenceOption_map_some]

theorem callSound_con_iff {HS : String → List KVal → Option KVal → Prop} {c : String} {n : ℕ}
    (θ : FSubst L) (ts : Args L c n) (w : FTerm L) :
    CallSound kEval HS (θ.applyTerm (Term.app (Head.con (c, n)) ts)) w ↔
      ∀ vs, sequenceOption (List.ofFn fun i => evalTerm kEval (θ.applyTerm (ts i))) = some vs →
        HS c vs (evalTerm kEval w) := by
  simp only [CallSound, Subst.applyTerm, unApp, List.map_ofFn, Function.comp_def]

end Terms

/-! ## Rules at values -/

section Rules

variable {L : Type} (S : String → List KVal → KVal → Prop) (H : String → List KVal → Prop)

/-- The specification of the call `src` holds of the answer `tgt` at the valuation `σ`. -/
def callV (σ : ℕ → KVal) (src tgt : FTerm L) : Prop :=
  match unApp src with
  | some (c, args) => S c (args.map (tv σ)) (tv σ tgt)
  | none => True

/-- A premise holds at the valuation `σ`: a call's specification, or a query's host
specification. -/
def premV (σ : ℕ → KVal) : FPremise L → Prop
  | .call src tgt => callV S σ src tgt
  | .query a => H a.symbol.1 (List.ofFn fun i => tv σ (a.args i))

/-- **Soundness at values**: at every valuation of the variables, the premises give the left side's
specification of the right side. -/
def ValSound (r : FModuleRule L) : Prop :=
  ∀ σ : ℕ → KVal, (∀ p ∈ r.premises, premV S H σ p) → callV S σ r.lhs r.rhs

/-- Every host atom is ground and satisfies the host specification. -/
def HostOK (Rel : Set (FAtom L)) : Prop :=
  ∀ a ∈ Rel, ∃ vs, sequenceOption (List.ofFn fun i => evalTerm kEval (a.args i)) = some vs ∧
    H a.symbol.1 vs

/-- Only heads and variables occur in the rule. -/
def RuleConOnly (r : FModuleRule L) : Prop :=
  ConOnly r.lhs ∧ ConOnly r.rhs ∧
    (∀ src tgt, Premise.call src tgt ∈ r.premises → ConOnly src ∧ ConOnly tgt) ∧
    (∀ a, Premise.query a ∈ r.premises → ∀ i, ConOnly (a.args i))

/-- Every premise that is a call calls a head. -/
def CallsApp (r : FModuleRule L) : Prop :=
  ∀ src tgt, Premise.call src tgt ∈ r.premises → (termHead? src).isSome

variable {S H}

theorem callV_con (σ : ℕ → KVal) {c : String} {n : ℕ} (ts : Args L c n) (tgt : FTerm L) :
    callV S σ (Term.app (Head.con (c, n)) ts) tgt =
      S c (List.ofFn fun i => tv σ (ts i)) (tv σ tgt) := by
  simp only [callV, unApp, List.map_ofFn, Function.comp_def]

theorem eq_con_of_termHead {t : FTerm L} (h : (termHead? t).isSome) :
    ∃ c n, ∃ ts : Args L c n, t = .app (.con (c, n)) ts := by
  match t, h with
  | .app (.con (c, n)) ts, _ => exact ⟨c, n, ts, rfl⟩

theorem atom_vars (θ : FSubst L) (a : FAtom L) {vs : List KVal}
    (h : sequenceOption (List.ofFn fun i => evalTerm kEval ((θ.applyAtom a).args i)) = some vs) :
    ∀ x ∈ a.freeVars, ∃ w, evalTerm kEval (θ x) = some w := by
  intro x hx
  simp only [Atom.freeVars, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
  obtain ⟨i, hi⟩ := hx
  obtain ⟨w, hw⟩ := getElem_of_sequenceOption h i
  exact evalTerm_vars θ (a.args i) hw x hi

theorem atom_eval (θ : FSubst L) (σ : ℕ → KVal) (a : FAtom L) (hc : ∀ i, ConOnly (a.args i))
    (h : ∀ x ∈ a.freeVars, evalTerm kEval (θ x) = some (σ x)) :
    sequenceOption (List.ofFn fun i => evalTerm kEval ((θ.applyAtom a).args i)) =
      some (List.ofFn fun i => tv σ (a.args i)) := by
  have hl : (List.ofFn fun i => evalTerm kEval ((θ.applyAtom a).args i)) =
      (List.ofFn fun i => tv σ (a.args i)).map some := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext fun i =>
      evalTerm_applyTerm θ σ (a.args i) (hc i) fun x hx => h x (by
        simp only [Atom.freeVars, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨i, hx⟩))
  rw [hl, sequenceOption_map_some]

/-- Premises bind their variables in order: every variable bound once the premises have held has an
answer. -/
theorem bound_eval {Rel : Set (FAtom L)} (hRel : HostOK H Rel) (θ : FSubst L) (rhs : FTerm L) :
    ∀ (ps : List (FPremise L)) (B : Finset ℕ), BoundOk B ps rhs →
      (∀ x ∈ B, ∃ w, evalTerm kEval (θ x) = some w) →
      (∀ src tgt, Premise.call src tgt ∈ ps →
        CallSound kEval (strictHS S) (θ.applyTerm src) (θ.applyTerm tgt)) →
      (∀ a, Premise.query a ∈ ps → θ.applyAtom a ∈ Rel) →
      (∀ src tgt, Premise.call src tgt ∈ ps → (termHead? src).isSome ∧ ConOnly src ∧ ConOnly tgt) →
      (∀ x ∈ B ∪ bindsAll ps, ∃ w, evalTerm kEval (θ x) = some w) ∧
        rhs.freeVars ⊆ B ∪ bindsAll ps
  | [], B, hb, hB, _, _, _ => by
    simp only [BoundOk] at hb
    simp only [bindsAll, Finset.union_empty]
    exact ⟨hB, hb⟩
  | .call src tgt :: rest, B, hb, hB, hcalls, hqs, hshape => by
    simp only [BoundOk] at hb
    obtain ⟨hsrcB, hrest⟩ := hb
    obtain ⟨happ, hcsrc, hctgt⟩ := hshape src tgt (List.mem_cons_self ..)
    obtain ⟨c, n, ts, rfl⟩ := eq_con_of_termHead happ
    let σ : ℕ → KVal := fun x => (evalTerm kEval (θ x)).getD default
    have hσ : ∀ x ∈ B, evalTerm kEval (θ x) = some (σ x) := by
      intro x hx
      obtain ⟨w, hw⟩ := hB x hx
      simp [σ, hw]
    have hargs := args_eval θ σ ts hcsrc (fun x hx => hσ x (hsrcB hx))
    have htgt := (callSound_con_iff θ ts _).mp (hcalls _ _ (List.mem_cons_self ..)) _ hargs
    cases hw : evalTerm kEval (θ.applyTerm tgt) with
    | none => rw [hw] at htgt; exact htgt.elim
    | some w =>
      have hT := evalTerm_vars θ tgt hw
      have ih := bound_eval hRel θ rhs rest (B ∪ tgt.freeVars) hrest
        (fun x hx => (Finset.mem_union.mp hx).elim (hB x) (hT x))
        (fun s t h => hcalls s t (List.mem_cons_of_mem _ h))
        (fun a h => hqs a (List.mem_cons_of_mem _ h))
        (fun s t h => hshape s t (List.mem_cons_of_mem _ h))
      simpa [bindsAll, Premise.binds, Finset.union_assoc] using ih
  | .query a :: rest, B, hb, hB, hcalls, hqs, hshape => by
    simp only [BoundOk] at hb
    obtain ⟨vs, hvs, -⟩ := hRel _ (hqs a (List.mem_cons_self ..))
    have hA := atom_vars θ a hvs
    have ih := bound_eval hRel θ rhs rest (B ∪ a.freeVars) hb
      (fun x hx => (Finset.mem_union.mp hx).elim (hB x) (hA x))
      (fun s t h => hcalls s t (List.mem_cons_of_mem _ h))
      (fun a h => hqs a (List.mem_cons_of_mem _ h))
      (fun s t h => hshape s t (List.mem_cons_of_mem _ h))
    simpa [bindsAll, Premise.binds, Finset.union_assoc] using ih

theorem premise_vars_bound (r : FModuleRule L) (hrr : RangeRestricted r) :
    ∀ p : FPremise L, p ∈ r.premises → p.vars ⊆ r.lhs.freeVars ∪ bindsAll r.premises := by
  intro p hp
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hp
  have hbinds : p.binds ⊆ bindsAll r.premises := binds_subset_bindsAll hp
  cases p with
  | call src tgt =>
    have hsrc := hrr.calls pre src tgt post hsplit
    have hpre : bindsAll (ρ := readingSignature foSignature L) pre ⊆ bindsAll r.premises := by
      rw [hsplit, bindsAll_append (ρ := readingSignature foSignature L)]
      exact Finset.subset_union_left
    intro x hx
    simp only [Premise.vars, Finset.mem_union] at hx
    rcases hx with hx | hx
    · have := hsrc hx
      simp only [ModuleRule.bound, Finset.mem_union] at this
      rcases this with h | h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (hpre h)
    · exact Finset.mem_union_right _ (hbinds hx)
  | query a =>
    intro x hx
    exact Finset.mem_union_right _ (hbinds hx)

/-- **Rows at values**: a rule sound at every valuation is `RowSound` at every substitution. -/
theorem rowSound_of_valSound {Rel : Set (FAtom L)} (hRel : HostOK H Rel) {r : FModuleRule L}
    (hcon : RuleConOnly r) (hlhs : (termHead? r.lhs).isSome) (hsrc : CallsApp r)
    (hrr : RangeRestricted r) (hval : ValSound S H r) :
    RowSound kEval (strictHS S) Rel r := by
  intro θ hcalls hqueries
  obtain ⟨hcl, hcr, hcp, hcq⟩ := hcon
  have hbok : BoundOk r.lhs.freeVars r.premises r.rhs :=
    (boundOk_iff r.rhs r.lhs.freeVars r.premises).mpr ⟨hrr.calls, hrr.rhs⟩
  have hpv := premise_vars_bound r hrr
  obtain ⟨h, n, ts, hl⟩ := eq_con_of_termHead hlhs
  rw [hl] at hcl hbok ⊢
  rw [callSound_con_iff]
  intro vs hvs
  obtain ⟨hall, hrhs⟩ := bound_eval hRel θ r.rhs r.premises _ hbok (args_vars θ ts hvs) hcalls
    hqueries (fun s t hm => ⟨hsrc s t hm, hcp s t hm⟩)
  let σ : ℕ → KVal := fun x => (evalTerm kEval (θ x)).getD default
  have hσ : ∀ x ∈ (Term.app (Head.con (h, n)) ts : FTerm L).freeVars ∪ bindsAll r.premises,
      evalTerm kEval (θ x) = some (σ x) := by
    intro x hx
    obtain ⟨w, hw⟩ := hall x hx
    simp [σ, hw]
  -- the premises hold at `σ`
  have hprem : ∀ p ∈ r.premises, premV S H σ p := by
    intro p hp
    have hpv' := hpv p hp
    rw [hl] at hpv'
    cases p with
    | call src tgt =>
      obtain ⟨c, m, us, rfl⟩ := eq_con_of_termHead (hsrc _ _ hp)
      obtain ⟨hcs, hct⟩ := hcp _ _ hp
      have hv : ∀ x ∈ (Term.app (Head.con (c, m)) us : FTerm L).freeVars ∪ tgt.freeVars,
          evalTerm kEval (θ x) = some (σ x) := fun x hx => hσ x (hpv' hx)
      have hargs := args_eval θ σ us hcs (fun x hx => hv x (Finset.mem_union_left _ hx))
      have htgt := evalTerm_applyTerm θ σ tgt hct (fun x hx => hv x (Finset.mem_union_right _ hx))
      have := (callSound_con_iff θ us _).mp (hcalls _ _ hp) _ hargs
      rw [htgt] at this
      simp only [premV]
      rw [callV_con]
      exact this
    | query a =>
      obtain ⟨ws, hws, hH⟩ := hRel _ (hqueries a hp)
      have heval := atom_eval θ σ a (hcq a hp) (fun x hx => hσ x (hpv' hx))
      rw [heval, Option.some.injEq] at hws
      subst hws
      exact hH
  have hc := hval σ hprem
  rw [hl, callV_con] at hc
  have hargs := args_eval θ σ ts hcl (fun x hx => hσ x (Finset.mem_union_left _ hx))
  rw [hargs, Option.some.injEq] at hvs
  subst hvs
  rw [evalTerm_applyTerm θ σ r.rhs hcr (fun x hx => hσ x (hrhs hx))]
  exact hc

end Rules

/-! ## Rules as written -/

section Written

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern RewriteRule)

abbrev WPremise := Mettapedia.OSLF.MeTTaIL.Syntax.Premise

mutual
/-- The value of a pattern whose variables are valued by `σ`. -/
def psub (σ : String → KVal) : Pattern → KVal
  | .fvar x => σ x
  | .apply c ps => KVal.spine c (psubs σ ps)
  | _ => .atom ""

/-- The values of patterns whose variables are valued by `σ`. -/
def psubs (σ : String → KVal) : List Pattern → List KVal
  | [] => []
  | p :: ps => psub σ p :: psubs σ ps
end

variable (S : String → List KVal → KVal → Prop) (H : String → List KVal → Prop)

/-- A premise as written holds at `σ`: a call's specification, or a query's host specification. -/
def premW (σ : String → KVal) : WPremise → Prop
  | .congruence (.apply c ps) tgt => S c (psubs σ ps) (psub σ tgt)
  | .relationQuery rel args => H rel (psubs σ args)
  | _ => True

/-- The premises as written hold at `σ`. -/
def premsW (σ : String → KVal) : List WPremise → Prop
  | [] => True
  | p :: ps => premW S H σ p ∧ premsW σ ps

/-- The left side's specification holds of the right side, as written, at `σ`. -/
def conclW (σ : String → KVal) : Pattern → Pattern → Prop
  | .apply h ps, rhs => S h (psubs σ ps) (psub σ rhs)
  | _, _ => True

/-- **A rule as written is sound at values**: at every valuation of its named variables, its
premises give its left side's specification of its right side. -/
def ValSoundW (r : RewriteRule) : Prop :=
  ∀ σ : String → KVal, premsW S H σ r.premises → conclW S σ r.left r.right

/-- A premise as written that is a call calls a head. -/
def callsAppW : WPremise → Bool
  | .congruence (.apply _ _) _ => true
  | .congruence _ _ => false
  | _ => true

/-- Every rule reads as a module rule whose calls call heads. -/
def rowsShapeB (rows : List RewriteRule) : Bool :=
  rows.all fun r =>
    (rewriteRuleToModuleRule? (L := Fin rows.length) r).isSome && r.premises.all callsAppW

variable {S H} {L : Type}

theorem conOnly_mkApp {c : String} {ts : List (FTerm L)} (h : ∀ t ∈ ts, ConOnly t) :
    ConOnly (mkApp c ts) := fun i => h _ (List.get_mem ts i)

mutual
theorem conOnly_patToTerm (env : List String) :
    ∀ (p : Pattern) (t : FTerm L), patToTerm? env p = some t → ConOnly t
  | .fvar x, t, h => by
    simp only [patToTerm?, Option.some.injEq] at h
    subst h; trivial
  | .apply c ps, t, h => by
    simp only [patToTerm?, Option.map_eq_some_iff] at h
    obtain ⟨ts, hts, rfl⟩ := h
    exact conOnly_mkApp (conOnly_patToTermList env ps ts hts)
  | .bvar _, _, h | .lambda _ _, _, h | .multiLambda _ _ _, _, h | .subst _ _, _, h
  | .collection _ _ _, _, h => by simp [patToTerm?] at h

theorem conOnly_patToTermList (env : List String) :
    ∀ (ps : List Pattern) (ts : List (FTerm L)), patToTermList? env ps = some ts →
      ∀ t ∈ ts, ConOnly t
  | [], ts, h => by
    simp only [patToTermList?, Option.some.injEq] at h
    subst h; simp
  | p :: ps, ts, h => by
    simp only [patToTermList?, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨t, ht, us, hus, rfl⟩ := h
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact conOnly_patToTerm env p u ht
    · exact conOnly_patToTermList env ps us hus u hu
end

mutual
theorem tv_patToTerm (env : List String) (σ' : ℕ → KVal) :
    ∀ (p : Pattern) (t : FTerm L), patToTerm? env p = some t →
      tv σ' t = psub (fun x => σ' (env.idxOf x)) p
  | .fvar x, t, h => by
    simp only [patToTerm?, Option.some.injEq] at h
    subst h; rfl
  | .apply c ps, t, h => by
    simp only [patToTerm?, Option.map_eq_some_iff] at h
    obtain ⟨ts, hts, rfl⟩ := h
    rw [tv_mkApp, tvs_patToTermList env σ' ps ts hts, psub]
  | .bvar _, _, h | .lambda _ _, _, h | .multiLambda _ _ _, _, h | .subst _ _, _, h
  | .collection _ _ _, _, h => by simp [patToTerm?] at h

theorem tvs_patToTermList (env : List String) (σ' : ℕ → KVal) :
    ∀ (ps : List Pattern) (ts : List (FTerm L)), patToTermList? env ps = some ts →
      ts.map (tv σ') = psubs (fun x => σ' (env.idxOf x)) ps
  | [], ts, h => by
    simp only [patToTermList?, Option.some.injEq] at h
    subst h; rfl
  | p :: ps, ts, h => by
    simp only [patToTermList?, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨t, ht, us, hus, rfl⟩ := h
    rw [List.map_cons, tv_patToTerm env σ' p t ht, tvs_patToTermList env σ' ps us hus, psubs]
end

theorem premW_of_premV (env : List String) (σ' : ℕ → KVal) {q : WPremise} {p : FPremise L}
    (hq : premToPrem? env q = some p) (h : premV S H σ' p) :
    premW S H (fun x => σ' (env.idxOf x)) q := by
  cases q with
  | congruence src tgt =>
    simp only [premToPrem?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hq
    obtain ⟨s, hs, t, ht, rfl⟩ := hq
    cases src with
    | apply c ps =>
      simp only [patToTerm?, Option.map_eq_some_iff] at hs
      obtain ⟨ss, hss, rfl⟩ := hs
      simp only [premV, callV, unApp_mkApp] at h
      rw [tvs_patToTermList env σ' ps ss hss, tv_patToTerm env σ' tgt t ht] at h
      exact h
    | fvar _ | bvar _ | lambda _ _ | multiLambda _ _ _ | subst _ _ | collection _ _ _ =>
      simp only [premW]
  | relationQuery rel args =>
    simp only [premToPrem?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hq
    obtain ⟨ts, hts, rfl⟩ := hq
    simp only [premV, mkAtom] at h
    simp only [premW]
    rw [← tvs_patToTermList env σ' args ts hts]
    convert h using 1
    apply List.ext_get (by simp)
    intro n h1 h2
    simp [List.get_eq_getElem]
  | freshness _ | scopedStep _ | forAll _ _ _ => simp [premToPrem?] at hq

theorem premsW_of_premV (env : List String) (σ' : ℕ → KVal) :
    ∀ (qs : List WPremise) (ps : List (FPremise L)), premsToPrems? env qs = some ps →
      (∀ p ∈ ps, premV S H σ' p) → premsW S H (fun x => σ' (env.idxOf x)) qs
  | [], _, _, _ => trivial
  | q :: qs, ps, h, hp => by
    simp only [premsToPrems?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨p, hpq, ps', hps', rfl⟩ := h
    exact ⟨premW_of_premV env σ' hpq (hp p (List.mem_cons_self ..)),
      premsW_of_premV env σ' qs ps' hps' fun p' hp' => hp p' (List.mem_cons_of_mem _ hp')⟩

theorem prems_shape (env : List String) :
    ∀ (qs : List WPremise) (ps : List (FPremise L)), premsToPrems? env qs = some ps →
      qs.all callsAppW = true →
      (∀ src tgt, Premise.call src tgt ∈ ps → (termHead? src).isSome ∧ ConOnly src ∧ ConOnly tgt) ∧
      (∀ a, Premise.query a ∈ ps → ∀ i, ConOnly (a.args i))
  | [], ps, h, _ => by
    simp only [premsToPrems?, Option.some.injEq] at h
    subst h; simp
  | q :: qs, ps, h, hall => by
    simp only [premsToPrems?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨p, hpq, ps', hps', rfl⟩ := h
    simp only [List.all_cons, Bool.and_eq_true] at hall
    obtain ⟨hq, hqs⟩ := hall
    obtain ⟨ihc, ihq⟩ := prems_shape env qs ps' hps' hqs
    refine ⟨fun src tgt hm => ?_, fun a hm => ?_⟩
    · rcases List.mem_cons.mp hm with he | hm
      · cases q with
        | congruence s t =>
          simp only [premToPrem?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at hpq
          obtain ⟨s', hs', t', ht', rfl⟩ := hpq
          cases he
          cases s with
          | apply c ps =>
            simp only [patToTerm?, Option.map_eq_some_iff] at hs'
            obtain ⟨ss, hss, rfl⟩ := hs'
            exact ⟨by simp, conOnly_mkApp (conOnly_patToTermList env ps ss hss),
              conOnly_patToTerm env t _ ht'⟩
          | fvar _ | bvar _ | lambda _ _ | multiLambda _ _ _ | subst _ _ | collection _ _ _ =>
            simp [callsAppW] at hq
        | relationQuery rel args =>
          simp only [premToPrem?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at hpq
          obtain ⟨ts, -, rfl⟩ := hpq
          cases he
        | freshness _ | scopedStep _ | forAll _ _ _ => simp [premToPrem?] at hpq
      · exact ihc src tgt hm
    · rcases List.mem_cons.mp hm with he | hm
      · cases q with
        | relationQuery rel args =>
          simp only [premToPrem?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at hpq
          obtain ⟨ts, hts, rfl⟩ := hpq
          cases he
          intro i
          exact conOnly_patToTermList env args ts hts _ (List.get_mem ts _)
        | congruence s t =>
          simp only [premToPrem?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at hpq
          obtain ⟨s', -, t', -, rfl⟩ := hpq
          cases he
        | freshness _ | scopedStep _ | forAll _ _ _ => simp [premToPrem?] at hpq
      · exact ihq a hm

/-- A rule as written, sound at values, reads as a module rule sound at values, built from heads
and variables, with an application on its left and calls of heads in its premises. -/
theorem written_sound {r : RewriteRule} {mr : FModuleRule L}
    (hr : rewriteRuleToModuleRule? r = some mr) (hcalls : r.premises.all callsAppW = true)
    (hval : ValSoundW S H r) :
    ValSound S H mr ∧ RuleConOnly mr ∧ (termHead? mr.lhs).isSome ∧ CallsApp mr := by
  unfold rewriteRuleToModuleRule? at hr
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard, Option.pure_def] at hr
  obtain ⟨_, -, hr⟩ := hr
  split at hr
  · next h ls hleft =>
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at hr
    obtain ⟨lhs, hlhs, prems, hprems, rhs, hrhs, rfl⟩ := hr
    rw [hleft] at hlhs
    simp only [patToTerm?, Option.map_eq_some_iff] at hlhs
    obtain ⟨lts, hlts, rfl⟩ := hlhs
    obtain ⟨hpc, hpq⟩ := prems_shape (ruleVarEnv r) r.premises prems hprems hcalls
    refine ⟨fun σ' hp => ?_, ⟨conOnly_mkApp (conOnly_patToTermList _ ls lts hlts),
      conOnly_patToTerm _ r.right rhs hrhs, fun s t hm => (hpc s t hm).2, hpq⟩,
      by simp, fun s t hm => (hpc s t hm).1⟩
    have hw := hval _ (premsW_of_premV (ruleVarEnv r) σ' r.premises prems hprems hp)
    rw [hleft] at hw
    simp only [conclW] at hw
    simp only [callV, unApp_mkApp]
    rw [tvs_patToTermList _ σ' ls lts hlts, tv_patToTerm _ σ' r.right rhs hrhs]
    exact hw
  · simp at hr

/-- **The rows are sound**: rows of the right shape, range-restricted, each sound at values as
written, are `RowSound` at every substitution, given a host whose atoms are ground and satisfy
`H`. -/
theorem rowSound_of_written {rows : List RewriteRule} {Rel : Set (FAtom (Fin rows.length))}
    (hRel : HostOK H Rel) (hshape : rowsShapeB rows = true)
    (hrr : allRangeRestrictedBool rows = true) (hval : ∀ r ∈ rows, ValSoundW S H r) :
    ∀ i, RowSound kEval (strictHS S) Rel (rowRule rows i) := by
  intro i
  have hmem := List.get_mem rows i
  have hs := List.all_eq_true.mp hshape _ hmem
  simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hs
  obtain ⟨⟨mr, hmr⟩, hcalls⟩ := hs
  have hrule : rowRule rows i = mr := by
    show (rewriteRuleToModuleRule? (rows.get i)).getD fallbackRule = mr
    rw [hmr]; rfl
  obtain ⟨hv, hcon, hlhs, hcs⟩ := written_sound hmr hcalls (hval _ hmem)
  have hrr' := allRangeRestricted_of_bool hrr i
  rw [hrule] at hrr' ⊢
  exact rowSound_of_valSound hRel hcon hlhs hcs hrr' hv

end Written

end Mettapedia.Languages.Lean.KernelModule
