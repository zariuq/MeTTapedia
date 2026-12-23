module

public import Mettapedia.GSLT.Compilation.Correctness.TelescopeCalls

/-!
# Derivable judgments are the least set closed under the inferences

The inferences of a theory (`Judgments.Meaning.signature`) generate derivations in which hypotheses are used by position
and a premise lives in the variables that its slot binds. This file states once, for every model of the terms, what
derivability means without this apparatus.

* A **set of sequents** (`Sequents`) contains some judgments, each with the number of its variables and its hypotheses.
  It **respects** a signature (`Respects`) when it has the conclusion of every instance whose premises it has.
* **Derivable is what every such set has** (`derivable_iff_forall`), among the sets in which hypotheses hold
  (`Assumes`). Soundness of a theory is the choice of one such set, completeness the use of its closure.
* Two signatures side by side are respected when both are (`respects_sum`).
* The inferences written in a theory are respected when each of them is **obeyed** (`Obeys`, `respects_signature`): for
  every assignment of its formals that reads its conclusion and satisfies its side conditions, the set has the
  conclusion when it has the premises (`Holds`).
* **Inferences given by a relation** (`ofRelation`), for what a theory's environment adds: a list of premises and a
  conclusion, none of which binds a variable. They are respected when the set is closed under the relation
  (`respects_ofRelation`).
* **Judgments that no premise asks for** (`obeys_or`, `obeys_of_conclusion`): inferences that conclude only such
  judgments derive no others.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.TypeTheory.ParametricJudgment
open Mettapedia.TypeTheory.TelescopeJudgment
open Mettapedia.TypeTheory.JudgmentDerivation
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning
open Mettapedia.GSLT.Compilation.Correctness

variable {M : Model} {decls : List Declaration}

/-! ## Hypotheses past new variables -/

/-- Judgments moved past `k` new variables. -/
def past (k : ℕ) (H : List (Judgment M decls)) : List (Judgment M decls) := H.map (actJ M decls (· + k))

@[simp] theorem past_nil (k : ℕ) : past k ([] : List (Judgment M decls)) = [] := rfl

@[simp] theorem past_zero (H : List (Judgment M decls)) : past 0 H = H := by
  have same : actJ M decls (· + 0) = id := funext (actJ_id M decls)
  rw [past, same, List.map_id]

theorem past_past (k m : ℕ) (H : List (Judgment M decls)) : past m (past k H) = past (k + m) H := by
  simp only [past, List.map_map]
  refine congrArg (H.map ·) (funext fun j => ?_)
  rw [Function.comp_apply, ← actJ_comp]
  simp only [Nat.add_assoc]

theorem extAll_eq : ∀ (bs : List TypeExpr) (n : ℕ), contexts.extAll n bs = (n + bs.length : ℕ)
  | [], _ => rfl
  | _ :: bs, n => by
    refine (extAll_eq bs (n + 1)).trans ?_
    rw [List.length_cons, Nat.add_assoc, Nat.add_comm 1]

theorem weakenHyps_eq : ∀ (bs : List TypeExpr) (n : ℕ) (H : List (Judgment M decls)),
    weakenHyps (C := contexts) (Jd := judgments M decls) weakening.wk (Γ := n) bs H = past bs.length H
  | [], _, H => (past_zero H).symm
  | _ :: bs, n, H => by
    exact (weakenHyps_eq bs (n + 1) (past 1 H)).trans
      ((past_past 1 bs.length H).trans (congrArg (past · H) (Nat.add_comm 1 bs.length)))

/-! ## Sets of sequents -/

/-- **A set of sequents**: a number of variables, hypotheses over them and a judgment over them. -/
abbrev Sequents (M : Model) (decls : List Declaration) :=
  ℕ → List (Judgment M decls) → Judgment M decls → Prop

/-- The judgments that have a derivation. -/
def Derivable (σ : TSignature contexts (judgments M decls)) : Sequents M decls := fun n H j =>
  Nonempty (Derivation (σ.signature weakening.wk) (⟨n, H, j⟩ : Sequent (judgments M decls)))

/-- A set of sequents in which hypotheses hold. -/
def Assumes (D : Sequents M decls) : Prop := ∀ n H j, j ∈ H → D n H j

/-- **A set of sequents respects a signature** when it has the conclusion of every instance whose premises it has, each
in the variables that its slot binds, under the hypotheses that the slot assumes and the given ones. -/
def Respects (D : Sequents M decls) (σ : TSignature contexts (judgments M decls)) : Prop :=
  ∀ (n : ℕ) (H : List (Judgment M decls)) (j : Judgment M decls) (o : σ.Op) (i : σ.Inst o (Γ := n) j),
    (∀ s, D (n + (σ.binds o s).length) (List.append (σ.assumes i s) (past (σ.binds o s).length H))
      (σ.premise i s)) → D n H j

theorem mem_of_var {α : Type} : ∀ {L : List α} {a : α}, Var L a → a ∈ L
  | _, _, .here => List.mem_cons_self
  | _, _, .there x => List.mem_cons_of_mem _ (mem_of_var x)

theorem var_of_mem {α : Type} : ∀ {L : List α} {a : α}, a ∈ L → Nonempty (Var L a)
  | [], _, h => nomatch h
  | b :: L, a, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨.here⟩
    · exact (var_of_mem h).map .there

section Least

variable {σ : TSignature contexts (judgments M decls)} {D : Sequents M decls}

/-- The premise of an instance, as derivations have it and as `Respects` states it. -/
theorem premise_iff (D : Sequents M decls) {n : ℕ} {H : List (Judgment M decls)} {j : Judgment M decls} {o : σ.Op}
    (i : σ.Inst o (Γ := n) j) (s : σ.Slot o) :
    D (contexts.extAll n (σ.binds o s)) (List.append (σ.assumes i s)
        (weakenHyps (C := contexts) (Jd := judgments M decls) weakening.wk (Γ := n) (σ.binds o s) H)) (σ.premise i s) ↔
      D (n + (σ.binds o s).length) (List.append (σ.assumes i s) (past (σ.binds o s).length H)) (σ.premise i s) :=
  iff_of_eq (congrArg₂ (fun m F => D m (List.append (σ.assumes i s) F) (σ.premise i s))
    (extAll_eq (σ.binds o s) n) (weakenHyps_eq (σ.binds o s) n H))

/-- A derivable judgment is in every set that respects the signature. -/
theorem sound (assumes : Assumes D) (respects : Respects D σ) : {p : Sequent (judgments M decls)} →
    Derivation (σ.signature weakening.wk) p → D p.vars p.hyps p.concl
  | _, .node (.inl x) _ => assumes _ _ _ (mem_of_var x)
  | _, .node (.inr ⟨o, i⟩) premises =>
    respects _ _ _ o i fun s => (premise_iff D i s).mp (sound assumes respects (premises s))
termination_by structural _ d => d

theorem derivable_assumes : Assumes (Derivable σ) := fun _ _ _ h => (var_of_mem h).map σ.hyp

/-- The derivable judgments respect the signature. -/
theorem derivable_respects : Respects (Derivable σ) σ := fun n H _ o i premises =>
  ⟨.node (.inr ⟨o, i⟩) fun s =>
    ((premise_iff (n := n) (H := H) (Derivable σ) i s).mpr (premises s)).some⟩

/-- **Derivable is what every set has that respects the signature.** -/
theorem derivable_iff_forall {n : ℕ} {H : List (Judgment M decls)} {j : Judgment M decls} :
    Derivable σ n H j ↔ ∀ D : Sequents M decls, Assumes D → Respects D σ → D n H j :=
  ⟨fun ⟨d⟩ _ assumes respects => sound assumes respects d,
    fun h => h _ derivable_assumes derivable_respects⟩

theorem respects_sum {τ : TSignature contexts (judgments M decls)} :
    Respects D (sum σ τ) ↔ Respects D σ ∧ Respects D τ :=
  ⟨fun h => ⟨fun n H j o i p => h n H j (.inl o) i p, fun n H j o i p => h n H j (.inr o) i p⟩,
    fun h n H j o i p => match o, i, p with
      | .inl o, i, p => h.1 n H j o i p
      | .inr o, i, p => h.2 n H j o i p⟩

end Least

/-! ## The inferences written in a theory -/

section Authored

variable {D : Sequents M decls} {rows : List Inference} {r : Inference}

/-- **A premise holds** in a set of sequents, under an assignment of the formals and hypotheses `H`: its call and the
hypotheses that it assumes are read, and the set has the call under these hypotheses and `H`, in the variables that the
premise binds. -/
def Holds (D : Sequents M decls) (n : ℕ) (H : List (Judgment M decls)) (a : Assign M.Val) (l : Leaf) : Prop :=
  ∃ j F, readCall M decls (names l.scope) a l.call = some j ∧
    readFacts M decls l.scope.length a l.facts = some F ∧ D (n + l.scope.length) (F ++ past l.scope.length H) j

/-- **A set of sequents obeys an inference** when, for every assignment of its formals that reads its conclusion and
satisfies its side conditions, it has the conclusion when its premises hold. -/
def Obeys (D : Sequents M decls) (r : Inference) : Prop :=
  ∀ (n : ℕ) (H : List (Judgment M decls)) (a : Assign M.Val) (j : Judgment M decls),
    readCall M decls [] a r.conclusion = some j →
    (∀ c ∈ conditionsList [] r.premises, ∃ v w,
      M.read c.input (names c.scope) a c.left = some v ∧ M.read c.output (names c.scope) a c.right = some w ∧
        M.claim c.claim c.input c.output v w (names c.scope).length) →
    (∀ l ∈ slots r, Holds D n H a l) → D n H j

theorem get_eq {α : Type} {o : Option α} {x : α} (h : o = some x) (hs : o.isSome) : o.get hs = x := by
  subst h
  rfl

/-- What an instance asks at a slot is that the premise there holds. -/
theorem premise_holds {n : ℕ} {H : List (Judgment M decls)} {j : Judgment M decls} (o : Fin rows.length)
    (i : Instance M decls rows[o] j) (s : Fin (slots rows[o]).length) :
    D (n + ((signature M decls rows).binds o s).length)
        (List.append ((signature M decls rows).assumes (o := o) (Γ := n) (j := j) i s)
          (past ((signature M decls rows).binds o s).length H))
        ((signature M decls rows).premise (o := o) (Γ := n) (j := j) i s) ↔
      Holds D n H i.assign (slots rows[o])[s] := by
  have count : ((signature M decls rows).binds o s).length = (slots rows[o])[s].scope.length := by
    show (((slots rows[o])[s].scope.map Prod.snd).reverse).length = _
    simp
  rw [count]
  constructor
  · exact fun h => ⟨_, _, (Option.some_get _).symm, (Option.some_get _).symm, h⟩
  · rintro ⟨j', F, call, facts, h⟩
    have first : (signature M decls rows).premise (o := o) (Γ := n) (j := j) i s = j' := get_eq call _
    have second : (signature M decls rows).assumes (o := o) (Γ := n) (j := j) i s = F := get_eq facts _
    rw [first, second]
    exact h

/-- **The inferences of a theory are respected when each of them is obeyed.** -/
theorem respects_signature : Respects D (signature M decls rows) ↔ ∀ r ∈ rows, Obeys D r := by
  constructor
  · intro h r member n H a j conclusion conditions premises
    obtain ⟨k, bound, rfl⟩ := List.getElem_of_mem member
    let i : Instance M decls rows[(⟨k, bound⟩ : Fin rows.length)] j :=
      { assign := a
        concl := conclusion
        premises := fun l hl => by
          obtain ⟨_, _, call, _⟩ := premises l hl
          exact Option.isSome_iff_exists.mpr ⟨_, call⟩
        facts := fun l hl => by
          obtain ⟨_, _, _, facts, _⟩ := premises l hl
          exact Option.isSome_iff_exists.mpr ⟨_, facts⟩
        conditions := conditions }
    exact h n H j ⟨k, bound⟩ i fun s => (premise_holds _ i s).mpr (premises _ (List.getElem_mem _))
  · intro h n H j o i premises
    refine h _ (List.getElem_mem _) n H i.assign j i.concl i.conditions fun l hl => ?_
    obtain ⟨k, bound, rfl⟩ := List.getElem_of_mem hl
    exact (premise_holds o i ⟨k, bound⟩).mp (premises ⟨k, bound⟩)

end Authored

/-! ## Inferences given by a relation -/

section Relation

variable {R : List (Judgment M decls) → Judgment M decls → Prop}

theorem heq_of_val {α β : Type} {P : α → β → Prop} {b b' : β} (same : b = b') {x : {a // P a b}}
    {y : {a // P a b'}} (values : x.1 = y.1) : HEq x y := by
  subst same
  exact heq_of_eq (Subtype.ext values)

/-- **The inferences of a relation** between premises and a conclusion. An inference with `k` premises has a slot for
each of them; no slot binds a variable or assumes a hypothesis. The relation is stable under renaming. -/
def ofRelation (R : List (Judgment M decls) → Judgment M decls → Prop)
    (moves : ∀ (f : ℕ → ℕ) {ps : List (Judgment M decls)} {j : Judgment M decls},
      R ps j → R (ps.map (actJ M decls f)) (actJ M decls f j)) :
    TSignature contexts (judgments M decls) where
  Op := ℕ
  Slot k := Fin k
  binds _ _ := []
  Inst k _ j := {ps : List (Judgment M decls) // ps.length = k ∧ R ps j}
  premise i s := i.1[s]'(i.2.1.symm ▸ s.2)
  instAct f _ i := ⟨i.1.map (actJ M decls f), (List.length_map _).trans i.2.1, moves f i.2.2⟩
  premise_act f _ i s := List.getElem_map _
  instAct_id {k} {_} {_} i := heq_of_val (P := fun ps j => ps.length = k ∧ R ps j) (actJ_id M decls _) (by
    show i.1.map (actJ M decls fun x => x) = i.1
    rw [show actJ M decls (fun x => x) = id from funext (actJ_id M decls), List.map_id])
  instAct_comp {k} {_} {_} {_} f g {_} i :=
    heq_of_val (P := fun ps j => ps.length = k ∧ R ps j) (actJ_comp M decls f g _) (by
      show i.1.map (actJ M decls fun x => g (f x)) = (i.1.map (actJ M decls f)).map (actJ M decls g)
      rw [List.map_map]
      exact congrArg (i.1.map ·) (funext (actJ_comp M decls f g)))
  assumes _ _ := []
  assumes_act _ _ _ := by intros; rfl

/-- The premises of a relation, in the order in which it lists them. -/
def relationOrder (moves : ∀ (f : ℕ → ℕ) {ps : List (Judgment M decls)} {j : Judgment M decls},
    R ps j → R (ps.map (actJ M decls f)) (actJ M decls f j)) : TelescopeCalls.Order (ofRelation R moves) where
  count k := k
  port k := Equiv.refl (Fin k)

theorem respects_ofRelation {moves : ∀ (f : ℕ → ℕ) {ps : List (Judgment M decls)} {j : Judgment M decls},
    R ps j → R (ps.map (actJ M decls f)) (actJ M decls f j)} {D : Sequents M decls} :
    Respects D (ofRelation R moves) ↔ ∀ n H ps j, R ps j → (∀ p ∈ ps, D n H p) → D n H j := by
  have premise : ∀ (n : ℕ) (H : List (Judgment M decls)) (p : Judgment M decls),
      D (n + ([] : List TypeExpr).length) (List.append [] (past ([] : List TypeExpr).length H)) p ↔ D n H p :=
    fun n H p => iff_of_eq (congrArg (fun F => D n F p) (past_zero H))
  constructor
  · intro h n H ps j related premises
    exact h n H j ps.length ⟨ps, rfl, related⟩ fun s => (premise n H _).mpr (premises _ (List.getElem_mem _))
  · rintro h n H j k ⟨ps, rfl, related⟩ premises
    refine h n H ps j related fun p member => ?_
    obtain ⟨s, bound, rfl⟩ := List.getElem_of_mem member
    exact (premise n H _).mp (premises ⟨s, bound⟩)

end Relation

/-! ## Judgments that no premise asks for -/

section Unused

variable {D : Sequents M decls} {r : Inference} {Q : Judgment M decls → Prop}

theorem readCall_form {scope : List String} {a : Assign M.Val} {c : Call} {j : Judgment M decls}
    (read : readCall M decls scope a c = some j) : declIndex decls c.head = some j.1 := by
  unfold readCall at read
  obtain ⟨d, found, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp read
  exact found

/-- An inference that asks for no judgment of `Q` is obeyed when `Q` is added to a set that obeys it. -/
theorem obeys_or (obeys : Obeys D r)
    (asks : ∀ l ∈ slots r, ∀ a j, readCall M decls (names l.scope) a l.call = some j → ¬ Q j) :
    Obeys (fun n H j => Q j ∨ D n H j) r := fun n H a j conclusion conditions premises =>
  .inr (obeys n H a j conclusion conditions fun l member => by
    obtain ⟨j', F, call, facts, h⟩ := premises l member
    exact ⟨j', F, call, facts, h.resolve_left (asks l member a j' call)⟩)

/-- An inference that concludes a judgment of `Q` is obeyed when `Q` is added. -/
theorem obeys_of_conclusion (concludes : ∀ a j, readCall M decls [] a r.conclusion = some j → Q j) :
    Obeys (fun n H j => Q j ∨ D n H j) r := fun _ _ a j conclusion _ _ => .inl (concludes a j conclusion)

end Unused

end Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource
