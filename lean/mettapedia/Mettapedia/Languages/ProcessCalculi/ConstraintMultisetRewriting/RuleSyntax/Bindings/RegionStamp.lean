module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Step

/-!
# Detecting changes in an observation across frame extensions

An observation projects each visible label to a value or ignores it. A
substitution must preserve this projection for the inexpensive test here.
A free-variable or entailment observer may need further dependencies.

At a legal publication, the observed table changes exactly if some consumed
or produced row is visible. The test scans just those two lists. A version
counter updated by that test lets a suspended computation detect an
intervening edit without asking its question a second time.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.RegionStamp

open Interface (Frames)
open MeTTaCalculus.OccurrenceCommits

universe u v
variable {Obj O Q : Type u} {Tm : Obj → Type u} {Hom : Obj → Obj → Type u} {V : Type v}

structure Observer (X : Frames Tm Hom) (V : Type v) where
  read : ∀ {a : Obj}, Tm a → Option V
  natural : ∀ {a b} (σ : Hom a b) (t : Tm a), read (X.act σ t) = read t

variable {X : Frames Tm Hom} (R : Observer X V) (s : Snapshot Tm O Q)
  (p : Change Tm Hom O Q s.frame)

/-- Each slot is visited at most once in a legal edit. The label of a new
slot is the one the edit supplies. Its old, erased label is irrelevant. -/
def quiet : Bool :=
  p.selection.taken.all (fun o => (R.read (s.label o)).isNone) &&
    p.produce.all (fun t => (R.read t).isNone)

theorem quiet_iff :
    quiet R s p = true ↔
      (∀ o ∈ p.selection.taken, R.read (s.label o) = none) ∧
      (∀ t ∈ p.produce, R.read t = none) := by
  simp [quiet, List.all_eq_true]

variable [DecidableEq O]

def view (o : O) : Option V :=
  if o ∈ s.present then R.read (s.label o) else none

theorem untouched (o : O) (kept : o ∉ p.selection.taken)
    (fresh : o ∉ p.selection.made) :
    view R (publish X s p) o = view R s o := by
  simp only [view, publish, mem_fire, Selection.commit, List.mem_toFinset, kept,
    fresh, Firing.relabel_of_not_mem _ _ _ fresh, R.natural]
  simp

theorem produced (ok : p.Legal s) {o : O} {t : Tm p.target}
    (member : (o,t) ∈ p.selection.made.zip p.produce) :
    view R (publish X s p) o = R.read t ∧ view R s o = none := by
  have made : o ∈ p.selection.made.toFinset := List.mem_toFinset.mpr (List.of_mem_zip member).1
  have live : o ∈ (publish X s p).present := made_subset_fire made
  have absent : o ∉ s.present := Finset.disjoint_left.mp ok.2.2.2.fresh made
  have label : (publish X s p).label o = t :=
    Firing.relabel_zip _ _ _ ok.2.1 ok.2.2.1 (o,t) member
  simp [view,live,absent,label]
  rfl

theorem consumed (ok : p.Legal s) (o : O) (taken : o ∈ p.selection.taken) :
    view R (publish X s p) o = none ∧ view R s o = R.read (s.label o) := by
  have take := List.mem_toFinset.mpr taken
  have live : o ∈ s.present := ok.2.2.2.taken_subset take
  have dead : o ∉ (publish X s p).present :=
    Finset.disjoint_left.mp (disjoint_taken_fire (Change.resources s ok)) take
  simp [view,dead,live]

theorem exact (ok : p.Legal s) :
    quiet R s p = true ↔ view R (publish X s p) = view R s := by
  rw [quiet_iff]
  constructor
  · rintro ⟨leaves,enters⟩
    funext o
    by_cases take : o ∈ p.selection.taken
    · obtain ⟨gone,seen⟩ := consumed R s p ok o take
      rw [gone,seen,leaves o take]
    by_cases make : o ∈ p.selection.made
    · rw [← List.map_fst_zip (l₂ := p.produce) ok.2.2.1.le] at make
      obtain ⟨⟨a,t⟩,member,rfl⟩ := List.mem_map.mp make
      obtain ⟨seen,gone⟩ := produced R s p ok member
      exact seen.trans ((enters t (List.of_mem_zip member).2).trans gone.symm)
    exact untouched R s p o take make
  · intro same
    constructor
    · intro o take
      obtain ⟨gone,seen⟩ := consumed R s p ok o take
      exact seen.symm.trans ((congrFun same o).symm.trans gone)
    · intro t make
      rw [← List.map_snd_zip (l₁ := p.selection.made) ok.2.2.1.ge] at make
      obtain ⟨⟨o,u⟩,member,rfl⟩ := List.mem_map.mp make
      obtain ⟨seen,gone⟩ := produced R s p ok member
      exact seen.symm.trans ((congrFun same o).trans gone)

/-- Every downstream computation on the view may keep its full answer.
This includes an absence test, the selected binding of a query, or a
complete list of rivals. -/
theorem reuse {B : Type*} (continuation : (O → Option V) → B) (ok : p.Legal s)
    (stays : quiet R s p = true) :
    continuation (view R (publish X s p)) = continuation (view R s) :=
  congrArg continuation ((exact R s p ok).mp stays)


/-- Logical version. A write advances it once, irrespective of how
many distinct visible slots this one atomic publication changes. -/
def tick (stamp : ℕ) := if quiet R s p then stamp else stamp + 1

theorem tick_iff (ok : p.Legal s) (stamp : ℕ) :
    tick R s p stamp = stamp ↔ view R (publish X s p) = view R s := by
  rw [← exact R s p ok]
  unfold tick
  split <;> simp_all

/-- A log can cross frames. It remembers the actual committed changes,
including every query. Logical admission may impose further conditions. -/
inductive Edits (X : Frames Tm Hom) : Snapshot Tm O Q → Snapshot Tm O Q → Type u
  | nil (s : Snapshot Tm O Q) : Edits X s s
  | step {s t : Snapshot Tm O Q} (p : Change Tm Hom O Q s.frame) :
      p.Legal s → Edits X (publish X s p) t → Edits X s t

namespace Edits

variable {s t : Snapshot Tm O Q}

def version : {a b : Snapshot Tm O Q} → Edits X a b → ℕ → ℕ
  | _,_,.nil _, n => n
  | a,_,.step c _ tail, n => version tail (tick R a c n)

def Stable : {a b : Snapshot Tm O Q} → Edits X a b → Prop
  | _,_,.nil _ => True
  | a,_,.step c _ tail => view R (publish X a c) = view R a ∧ Stable tail

theorem monotone (h : Edits X s t) (n : ℕ) : n ≤ h.version R n := by
  induction h generalizing n with
  | nil => exact Nat.le_refl _
  | @step a _ c _ _ ih =>
    rw [version]
    exact le_trans (show n ≤ tick R a c n by unfold tick; split <;> omega) (ih _)

theorem clean_iff (h : Edits X s t) (n : ℕ) :
    h.version R n = n ↔ h.Stable R := by
  induction h generalizing n with
  | nil => simp [version,Stable]
  | @step a _ c ok tail ih =>
    rw [version,Stable,← tick_iff R a c ok n]
    constructor
    · intro same
      have lower := tail.monotone R (tick R a c n)
      have eq : tick R a c n = n := by
        have inc : n ≤ tick R a c n := by unfold tick; split <;> omega
        rw [same] at lower
        exact Nat.le_antisymm lower inc
      exact ⟨eq,(ih _).mp (same.trans eq.symm)⟩
    · rintro ⟨e,rest⟩
      rw [e]
      exact (ih _).mpr rest

theorem stable_view (h : Edits X s t) (ok : h.Stable R) : view R t = view R s := by
  induction h with
  | nil => rfl
  | step _ _ _ ih =>
    rw [Stable] at ok
    exact (ih ok.2).trans ok.1

theorem retained (h : Edits X s t) (n : ℕ) (same : h.version R n = n) :
    view R t = view R s :=
  h.stable_view R ((h.clean_iff R n).mp same)

end Edits

/-- The measured work counts label projections up to the first hit.
It does not charge for evaluating the projection or fetching a label. -/
def inspect {A : Type u} (test : A → Bool) : List A → Bool × ℕ
  | [] => (true,0)
  | a :: xs =>
    if test a then
      let rest := inspect test xs
      (rest.1, rest.2 + 1)
    else (false,1)

theorem inspect_spec {A : Type u} (test : A → Bool) (xs : List A) :
    (inspect test xs).1 = xs.all test ∧ (inspect test xs).2 ≤ xs.length := by
  induction xs with
  | nil => simp [inspect]
  | cons a xs ih =>
    by_cases h : test a
    · simp [inspect,h,ih]
    · simp [inspect,h]

def meter : Bool × ℕ :=
  let t := inspect (fun o => (R.read (s.label o)).isNone) p.selection.taken
  if t.1 then
    let m := inspect (fun t => (R.read t).isNone) p.produce
    (m.1,t.2 + m.2)
  else (false,t.2)

omit [DecidableEq O] in
theorem meter_spec : (meter R s p).1 = quiet R s p ∧
    (meter R s p).2 ≤ p.selection.taken.length + p.produce.length := by
  obtain ⟨a,b⟩ := inspect_spec (fun o => (R.read (s.label o)).isNone) p.selection.taken
  obtain ⟨c,d⟩ := inspect_spec (fun t => (R.read t).isNone) p.produce
  unfold meter quiet
  dsimp only
  rw [a]
  split <;> simp_all <;> omega

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.RegionStamp
