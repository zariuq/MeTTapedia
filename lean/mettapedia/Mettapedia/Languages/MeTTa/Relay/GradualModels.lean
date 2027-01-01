module

public import Mettapedia.Languages.MeTTa.Relay.TableRequests
public import Mettapedia.Languages.MeTTa.Relay.RegionVisits

/-!
# Partial information and clause evidence on the same table space

A row occurrence and a local valuation form one obligation. A positive
answer gives a position of a true literal at each obligation. A negative
answer chooses an obligation and defeats every position there. Positions
are kept even when equal literals could be identified by a set observer.

The semantics is for a fixed positive domain size. Function symbols can
have any arity. Only the variables in one clause have to be enumerated.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.GradualModels

open Mettapedia.Logic.LP ClauseModels
open Handler AllResults RetainedAnswers PartialInterpretation TableRequests

variable {σ : TableRequests.Signature} [DecidableEq σ.vars] {n : ℕ}

abbrev Row (σ : TableRequests.Signature) := List (Lit (Test σ))
abbrev Valuation (n : ℕ) (c : Row σ) := ↥(support c) → Fin n
abbrev Position (c : Row σ) := Fin c.length

def request (pos : 0 < n) (c : Row σ) (a : Valuation n c) (i : Position c) :=
  literal (extend pos (support c) a) (c.get i)

/-- The chosen index is computational data. The truth of its
interpretation belongs to the underlying model theory. -/
def Evidence (pos : 0 < n) (cs : Problem σ) (u : Total σ n) :=
  (j : Fin cs.length) → (a : Valuation n (cs.get j)) →
    {i : Position (cs.get j) //
      @TrueAt σ (Fin n) (table u).structureOf (extend pos (support (cs.get j)) a)
        ((cs.get j).get i)}

def Supports (pos : 0 < n) (w : Partial σ n) (c : Row σ) (a : Valuation n c) :=
  {i : Position c // Returns w (request pos c a i) true}

def Affirm (pos : 0 < n) (cs : Problem σ) (w : Partial σ n) :=
  (j : Fin cs.length) → (a : Valuation n (cs.get j)) → Supports pos w (cs.get j) a

structure Against (pos : 0 < n) (cs : Problem σ) (w : Partial σ n) where
  row : Fin cs.length
  args : Valuation n (cs.get row)
  defeat : ∀ i, Returns w (request pos (cs.get row) args i) false

variable {pos : 0 < n} {cs : Problem σ} {w : Partial σ n}

theorem evidence_iff (u : Total σ n) (pos : 0 < n) (cs : Problem σ) :
    Nonempty (Evidence pos cs u) ↔ @Models σ cs (Fin n) (table u).structureOf := by
  constructor
  · rintro ⟨pick⟩
    apply ((localCheck_iff (table u) cs).mp _).2
    rw [localCheck, dite_eq_left pos, List.all_eq_true]
    intro c hc
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hc
    apply decide_eq_true
    intro a
    let i := pick j a
    exact List.any_eq_true.mpr ⟨_,List.get_mem _ i.1,(accepts_iff _ _ _).mpr i.2⟩
  · intro satisfied
    refine ⟨fun j a => Classical.choice ?_⟩
    obtain ⟨l,hl,h⟩ := satisfied _ (List.get_mem cs j) (extend pos (support (cs.get j)) a)
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hl
    exact ⟨i,h⟩

theorem local_iff (u : Total σ n) (pos : 0 < n) (cs : Problem σ) :
    localCheck (table u) cs = true ↔ Nonempty (Evidence pos cs u) := by
  rw [localCheck_iff, evidence_iff, and_iff_right pos]

def Affirm.uniform (proof : Affirm pos cs w) (u : Region w) : Evidence pos cs u.val :=
  fun j a =>
    let held := proof j a
    ⟨held.val,(at_extension u.val _ u.property held.property).mp rfl⟩

def Against.uniform (proof : Against pos cs w) (u : Region w) :
    Evidence pos cs u.val → Empty := fun yes =>
  let pick := yes proof.row proof.args
  Bool.noConfusion ((at_extension u.val _ u.property (proof.defeat pick.val)).mpr pick.property)

theorem disjoint (proof : Affirm pos cs w) (no : Against pos cs w) : False := by
  let i := proof no.row no.args
  exact Bool.noConfusion (i.property.unique (no.defeat i.val))

/-- The selected literal is unchanged on every refinement. -/
def Supports.keep {c : Row σ} {a : Valuation n c} {v : Partial σ n}
    (more : Refines w v) (proof : Supports pos w c a) : Supports pos v c a :=
  ⟨proof.1,proof.2.refine more⟩

def Against.keep {v : Partial σ n} (more : Refines w v) (proof : Against pos cs w) :
    Against pos cs v :=
  ⟨proof.row,proof.args,fun i => (proof.defeat i).refine more⟩

/-- An open request is relevant to an instance without a known
witness. A completely refuted instance takes priority. -/
structure Need (pos : 0 < n) (cs : Problem σ) (w : Partial σ n) where
  undecided : Against pos cs w → False
  row : Fin cs.length
  args : Valuation n (cs.get row)
  unsolved : Supports pos w (cs.get row) args → False
  slot : Position (cs.get row)
  cell : Cell σ n
  resume : Reply cell → Request σ n Bool
  free : w cell = none
  stop : run w (request pos (cs.get row) args slot) = {.wait cell resume}

inductive Inspection (pos : 0 < n) (cs : Problem σ) (w : Partial σ n) where
  | keep (positive : Affirm pos cs w)
  | drop (negative : Against pos cs w)
  | ask (next : Need pos cs w)

theorem progress (pos : 0 < n) (cs : Problem σ) (w : Partial σ n) :
    Nonempty (Inspection pos cs w) := by
  classical
  by_cases rejected : Nonempty (Against pos cs w)
  · exact ⟨.drop rejected.some⟩
  by_cases complete : ∀ j : Fin cs.length, ∀ a : Valuation n (cs.get j),
      Nonempty (Supports pos w (cs.get j) a)
  · exact ⟨.keep (fun j a => (complete j a).some)⟩
  push Not at complete
  obtain ⟨j,a,no⟩ := complete
  by_cases waiting : ∃ i, Blocked w (request pos (cs.get j) a i)
  · obtain ⟨i,q,k,free,stop⟩ := waiting
    exact ⟨.ask ⟨fun h => rejected ⟨h⟩,j,a,no.false,i,q,k,free,stop⟩⟩
  exfalso
  refine rejected ⟨j,a,fun i => ?_⟩
  have probe : Probe (request pos (cs.get j) a i) := literal_probe _ _
  obtain ⟨b,h⟩ := (probe w).resolve_right (fun z => waiting ⟨i,z⟩)
  cases b
  · exact h
  · exact (no.false ⟨i,h⟩).elim


/-- Any strategy choosing among the open literals of unsatisfied
instances may propose the next question. The rule cannot spend a
visit repeating a known cell or silently prune a waiting instance. -/
abbrev Policy (pos : 0 < n) (cs : Problem σ) :=
  (w : Partial σ n) → Inspection pos cs w

theorem policy_exists (pos : 0 < n) (cs : Problem σ) : Nonempty (Policy pos cs) :=
  ⟨fun w => Classical.choice (progress pos cs w)⟩

section Construction
variable [DecidableEq (Cell σ n)]

def explore (chooseNext : Policy pos cs) : (d : ℕ) → (w : Partial σ n) →
    Study (Evidence pos cs) w
  | 0, _ => .pending
  | d+1, w => match chooseNext w with
    | .keep y => .accept y.uniform
    | .drop z => .exclude z.uniform
    | .ask h => .split h.cell h.free fun r => explore chooseNext d (learn w h.cell r)

variable [Fintype (Cell σ n)]

/-- This is a bound along a path. A serial worker can have more
siblings to visit than there are unknown entries. -/
theorem finishes (chooseNext : Policy pos cs) (d : ℕ) (large : (Study.unfixed w).card < d) :
    (explore chooseNext d w).Finished := by
  induction d generalizing w with
  | zero => omega
  | succ d ih =>
    rw [explore]
    cases chooseNext w with
    | keep | drop => intro u ok; simp [Study.observe]
    | ask h =>
      intro u ok
      have smaller := Study.decreases h.free (u h.cell)
      exact ih (by omega) u ((fresh h.free _ _).mpr ⟨rfl,ok⟩)

theorem solving (policy : Policy pos cs) (d : ℕ) (large : (Study.unfixed w).card < d)
    (u : Total σ n) (ok : Extends w u) :
    (explore policy d w).observe u = .yes ↔ @Models σ cs (Fin n) (table u).structureOf :=
  ((explore policy d w).decides u ok (finishes policy d large u ok)).trans
    (evidence_iff _ _ _)

/-- Subtrees that survived a cut do not have to be explored again.
The fresh and resumed strategies can inspect different cells first. -/
theorem resume_fresh (old : Study (Evidence pos cs) w) (a b : Policy pos cs)
    (u : Total σ n) (ok : Extends w u) :
    (old.resumeWith (fun v => explore a ((Study.unfixed v).card+1) v)).observe u =
      (explore b ((Study.unfixed w).card+1) w).observe u :=
  Study.same_decision _ _
    (old.finishes _ (fun _ => finishes _ _ (by omega))) (finishes _ _ (by omega)) u ok Iff.rfl

end Construction


instance repliesFinite (key : Cell σ n) : Fintype (Reply key) := by
  rcases key with k | (a | b)
  · exact inferInstanceAs (Fintype (Fin n))
  · exact inferInstanceAs (Fintype (Fin n))
  · exact inferInstanceAs (Fintype Bool)

instance replyEq (key : Cell σ n) : DecidableEq (Reply key) := by
  rcases key with k | (a | b)
  · exact inferInstanceAs (DecidableEq (Fin n))
  · exact inferInstanceAs (DecidableEq (Fin n))
  · exact inferInstanceAs (DecidableEq Bool)

def available (pos : 0 < n) (key : Cell σ n) : Reply key := by
  rcases key with k | (a | b)
  · exact (⟨0,pos⟩ : Fin n)
  · exact (⟨0,pos⟩ : Fin n)
  · exact false

section Serial
variable [DecidableEq (Cell σ n)] [Fintype (Cell σ n)]

theorem can_finish (policy : Policy pos cs) (s : Study (Evidence pos cs) w) :
    ∃ i t, Study.Visits s i t ∧ t.Finished ∧ i ≤ s.debt := by
  let : ∀ c : Cell σ n, Nonempty (Reply c) := fun c => ⟨available pos c⟩
  apply Study.finishable
  intro v
  refine ⟨explore policy 1 v,?_⟩
  rw [explore]
  cases policy v <;> intro impossible <;> contradiction

/-- Count actual completed inspections across a pause. Exhausting
the upper bound suffices for every policy, including after a handoff. -/
theorem serial_bound {a b c : Study (Evidence pos cs) w} {i j : ℕ}
    (first : Study.Visits a i b) (second : Study.Visits b j c) :
    i + j + c.debt ≤ a.debt ∧ (a.debt ≤ i + j → c.Finished) := by
  let : ∀ k : Cell σ n, Nonempty (Reply k) := fun k => ⟨available pos k⟩
  have limit := (first.join second).bounded
  exact ⟨limit, fun _ => c.zero_iff.mp (by omega)⟩

end Serial

/-- Identify worlds at a settled positive result with ordinary
models. Erasing the choices among true literals loses information. -/
def solutions (pos : 0 < n) (cs : Problem σ) :
    Slice (R := @Reply σ n) (fun _ => none) (fun u => Nonempty (Evidence pos cs u)) ≃
      {T : Tables σ n // @Models σ cs (Fin n) T.structureOf} :=
  table.subtypeEquiv fun u => by
    exact (and_iff_right (extends_nothing u)).trans (evidence_iff u pos cs)

theorem model_count [DecidableEq (Cell σ n)] [Fintype (Cell σ n)]
    (t : Study (Evidence pos cs) (fun _ => none)) (finished : t.Finished) :
    t.count .yes (Nat.card (Tables σ n)) =
      Nat.card {T : Tables σ n // @Models σ cs (Fin n) T.structureOf} := by
  let e : Region (R := @Reply σ n) (fun _ => none) ≃ Total σ n :=
    ⟨Subtype.val, fun u => ⟨u,extends_nothing u⟩, fun _ => rfl, fun _ => rfl⟩
  rw [← Nat.card_congr (solutions pos cs), ← Nat.card_congr (e.trans table)]
  exact t.exact_result finished

omit [DecidableEq σ.vars] in
/-- All input tuples of all symbols, including unused symbols, count
towards the size of the table space. -/
theorem capacity [Fintype σ.constants] [Fintype σ.functionSymbols]
    [Fintype σ.relationSymbols] :
    Nat.card (Tables σ n) =
      n ^ (Fintype.card σ.constants + ∑ f, n ^ σ.functionArity f) *
      2 ^ (∑ r, n ^ σ.relationArity r) := by
  rw [← Nat.card_congr (tablesEquiv σ n), Nat.card_prod, Nat.card_prod,
      Nat.card_fun, Nat.card_pi, Nat.card_pi]
  simp only [Fintype.card_fun, Nat.card_eq_fintype_card, Fintype.card_fin,
    Fintype.card_bool, Finset.prod_pow_eq_pow_sum, pow_add, Nat.mul_assoc]


/-- A negative answer needs only its own occurrence. In particular
one can add new premises without searching the other rows again. -/
def Against.move {ds : Problem σ} (h : Against pos cs w) (j : Fin ds.length)
    (same : cs.get h.row = ds.get j) : Against pos ds w := by
  let args : Valuation n (ds.get j) := same ▸ h.args
  refine ⟨j,args,?_⟩
  have P (c : Row σ) (eq : cs.get h.row = c) :
      ∀ i, Returns w (request pos c (eq ▸ h.args) i) false := by
    subst c
    exact h.defeat
  exact P _ same

/-- Selection in an unchanged clause transports both the assignment
and the chosen literal. A partial mapping suffices for revision. -/
def Affirm.pull {ds : Problem σ} (posProof : Affirm pos cs w)
    (fromOld : Fin ds.length → Fin cs.length)
    (same : ∀ j, cs.get (fromOld j) = ds.get j) : Affirm pos ds w :=
  fun j => (same j) ▸ posProof (fromOld j)

/-- Screen the retained rows by just the additional observations.
The functions computing the witnesses of the two parts remain separate. -/
def Affirm.join {ds : Problem σ} (left : Affirm pos cs w) (right : Affirm pos ds w) :
    Affirm pos (cs ++ ds) w := by
  intro j
  by_cases h : j.val < cs.length
  · have eq : (cs ++ ds).get j = cs.get ⟨j.val,h⟩ := List.getElem_append_left h
    rw [eq]
    exact left _
  · have enough : j.val - cs.length < ds.length := by
      have := j.isLt
      have len : (cs ++ ds).length = cs.length + ds.length := by simp
      omega
    have eq : (cs ++ ds).get j = ds.get ⟨j.val - cs.length,enough⟩ := List.getElem_append_right (by omega)
    rw [eq]
    exact right _

end Mettapedia.Languages.MeTTa.Relay.GradualModels
