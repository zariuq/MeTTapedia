module

public import Mettapedia.Machines.ReadOnlyQuerySupport

/-!
# Width, head and field observations in a shared store

A layout can supply a column immediately or give its address. A consumer
admits certain widths and labels, then asks for an ordered family of
columns. The answer retains repetitions and missing fields. A failed
width check needs no store access. A failed label check cannot force
a suspended argument.

The reference reads the whole row. The compiled query reads the label
when necessary, then reads each required address at most once, even
when a field aliases the label. For a live label predicate this is
optimal on each store among adaptive programs for the same answer.
This counts external observations. It assumes no correlation between
the contents of distinct addresses.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ReadOnlyQuery

variable {K V A : Type*} [DecidableEq K]

/-- Supply a known read to a residual computation. -/
theorem ExactSupport.fill {f : (K → V) → A} {ks : List K} (h : ExactSupport f ks)
    (k : K) (value : V) :
    ExactSupport (fun σ => f (Function.update σ k value)) (ks.filter (· != k)) := by
  intro σ τ
  rw [h]
  constructor
  · intro same j hj
    obtain ⟨hit,ne⟩ := List.mem_filter.mp hj
    simpa [Function.update, bne_iff_ne.mp ne] using same j hit
  · intro same j hj
    by_cases eq : j = k
    · simp [eq]
    · simpa [Function.update,eq] using same j (List.mem_filter.mpr ⟨hj,bne_iff_ne.mpr eq⟩)

/-- The first value chooses the rest of the addresses. -/
def branch (k : K) (f : V → (K → V) → A) (ks : V → List K)
    (initial : K → V) : Program K V A :=
  .read k fun v => ExactSupport.query (f v) (ks v) initial

namespace branch

variable {k : K} {f : V → (K → V) → A} {ks : V → List K}

theorem correct (support : ∀ v, ExactSupport (f v) (ks v)) (initial σ : K → V) :
    (run σ (branch k f ks initial)).answer = f (σ k) σ :=
  (support (σ k)).correct σ initial

theorem reads (initial σ : K → V) :
    (run σ (branch k f ks initial)).reads.map Prod.fst = k :: (ks (σ k)).dedup := by
  simp only [branch,run,ExactSupport.query,gather_reads,samples,List.map_cons,List.map_map]
  exact congrArg (List.cons k) (List.map_id _)

/-- It suffices that the leading read can change the answer at
each input. Distinct outcomes of the test may still coincide. -/
theorem optimal [Nontrivial V] (support : ∀ v, ExactSupport (f v) (ks v))
    (fresh : ∀ v, k ∉ ks v)
    (sensitive : ∀ σ : K → V, ∃ v, f v (Function.update σ k v) ≠ f (σ k) σ)
    (other : Program K V A) (ok : ∀ σ, (run σ other).answer = f (σ k) σ)
    (initial σ : K → V) :
    (run σ (branch k f ks initial)).reads.length ≤ (run σ other).reads.length := by
  have uniq : (k :: (ks (σ k)).dedup).Nodup :=
    List.nodup_cons.mpr ⟨fun hit => fresh _ (List.mem_dedup.mp hit), List.nodup_dedup _⟩
  have sub : k :: (ks (σ k)).dedup ⊆ (run σ other).reads.map Prod.fst := by
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hit
    · obtain ⟨v, changed⟩ := sensitive σ
      apply must_read_changed _ other ok σ _ v
      simpa only [Function.update_self] using changed
    · have mem := List.mem_dedup.mp hit
      have ne : k ≠ j := by rintro rfl; exact fresh _ mem
      obtain ⟨v, diff⟩ := exists_ne (σ j)
      apply must_read_changed _ other ok σ j v
      rw [Function.update_of_ne ne]
      intro same
      exact diff (by simpa using ((support _ _ _).mp same j mem))
  have count := uniq.length_le_of_subset sub
  rw [← reads (initial := initial)] at count
  simpa only [List.length_map] using count

end branch
end Mettapedia.Machines.ReadOnlyQuery

namespace Mettapedia.Machines.Cursor.GuardedProjection

open Mettapedia.Machines.ReadOnlyQuery

inductive Column (K V : Type*) where
  | immediate (v : V)
  | fetch (k : K)

variable {K V : Type*}

def look (σ : K → V) : Column K V → V
  | .immediate v => v
  | .fetch k => σ k

structure Request (V : Type*) where
  width : Nat → Bool
  admits : V → Bool
  fields : List Nat

abbrev Answer (V : Type*) := Option (V × List (Option V))

/-- The order and multiplicity of the requested fields are observable. -/
def observe (r : Request V) (row : List V) : Answer V :=
  if r.width row.length then
    match row with
    | [] => none
    | v :: _ => if r.admits v then some (v,r.fields.map fun i => row[i]?) else none
  else none

def select (r : Request V) (row : List (Column K V)) :=
  r.fields.map fun i => row[i]?

def keys (plan : List (Option (Column K V))) : List K :=
  plan.filterMap fun c => match c with
    | some (.fetch k) => some k
    | _ => none

def project (plan : List (Option (Column K V))) (σ : K → V) :=
  plan.map fun c => c.map (look σ)

theorem precise (plan : List (Option (Column K V))) :
    ExactSupport (project plan) (keys plan) := by
  intro σ τ
  induction plan with
  | nil => simp [keys, project]
  | cons c cs ih =>
    rw [show project (c :: cs) σ = c.map (look σ) :: project cs σ from rfl,
        show project (c :: cs) τ = c.map (look τ) :: project cs τ from rfl, List.cons.injEq, ih]
    match c with
    | none | some (.immediate _) | some (.fetch _) => simp [keys,look]

theorem selected (r : Request V) (row : List (Column K V)) (σ : K → V) :
    project (select r row) σ = r.fields.map fun i => (row.map (look σ))[i]? := by
  simp [project,select, List.map_map,Function.comp_def]

def reply (r : Request V) (plan : List (Option (Column K V))) (v : V) (σ : K → V) : Answer V :=
  if r.admits v then some (v,project plan σ) else none

def readsFor (r : Request V) (plan : List (Option (Column K V))) (v : V) :=
  if r.admits v then keys plan else []

theorem reply_support (r : Request V) (plan : List (Option (Column K V))) (v : V) :
    ExactSupport (reply r plan v) (readsFor r plan v) := by
  intro σ τ
  cases h : r.admits v <;> simp [reply,readsFor,h,precise plan σ τ]

theorem decompose (r : Request V) (c : Column K V) (cs : List (Column K V)) (σ : K → V)
    (allowed : r.width (c :: cs).length = true) :
    observe r ((c :: cs).map (look σ)) = reply r (select r (c :: cs)) (look σ c) σ := by
  rw [reply,selected]
  rw [observe.eq_def, List.length_map, ite_eq_left allowed]
  rfl

variable [DecidableEq K]

def query (r : Request V) (row : List (Column K V)) (initial : K → V) : Program K V (Answer V) :=
  if r.width row.length then
    let plan := select r row
    match row with
    | [] => .pure none
    | .immediate v :: _ => ExactSupport.query (reply r plan v) (readsFor r plan v) initial
    | .fetch k :: _ => branch k
        (fun v σ => reply r plan v (Function.update σ k v))
        (fun v => (readsFor r plan v).filter (· != k)) initial
  else .pure none

theorem correct (r : Request V) (row : List (Column K V)) (initial σ : K → V) :
    (run σ (query r row initial)).answer = observe r (row.map (look σ)) := by
  by_cases allowed : r.width row.length = true
  · rw [query, ite_eq_left allowed]
    cases row with
    | nil => simp [run, observe]
    | cons c cs =>
      rw [decompose r c cs σ allowed]
      cases c with
      | immediate v => exact (reply_support r _ v).correct σ initial
      | fetch k =>
        have ok := branch.correct (k := k)
          (fun v => (reply_support r (select r (.fetch k :: cs)) v).fill k v) initial σ
        simpa only [Function.update_eq_self,look] using ok
  · rw [query, ite_eq_right allowed, observe.eq_def, List.length_map, ite_eq_right allowed]
    rfl

theorem inactive (r : Request V) (row : List (Column K V)) (initial σ : K → V)
    (miss : r.width row.length = false) :
    (run σ (query r row initial)).reads = [] := by
  simp [query,miss,run]

theorem denied (r : Request V) (k : K) (cs : List (Column K V)) (initial σ : K → V)
    (ok : r.width (Column.fetch k :: cs).length = true)
    (miss : r.admits (σ k) = false) :
    (run σ (query r (.fetch k :: cs) initial)).reads = [(k,σ k)] := by
  rw [query, ite_eq_left ok]
  simp [branch,run,ExactSupport.query,readsFor,miss,gather]

theorem sensitive [Nontrivial V] (r : Request V) (plan : List (Option (Column K V)))
    (active : ∃ v, r.admits v = true) (k : K) (σ : K → V) :
    ∃ v, reply r plan v (Function.update (Function.update σ k v) k v) ≠
      reply r plan (σ k) (Function.update σ k (σ k)) := by
  cases h : r.admits (σ k) with
  | false =>
    obtain ⟨v,hv⟩ := active
    exact ⟨v, by simp [reply,h,hv]⟩
  | true =>
    obtain ⟨v,ne⟩ := exists_ne (σ k)
    refine ⟨v,?_⟩
    cases hv : r.admits v <;> simp [reply,h,hv,ne]

theorem optimal [Nontrivial V] (r : Request V) (row : List (Column K V))
    (active : ∀ k cs, row = .fetch k :: cs → r.width row.length = true → ∃ v, r.admits v = true)
    (other : Program K V (Answer V))
    (ok : ∀ σ, (run σ other).answer = observe r (row.map (look σ))) (initial σ : K → V) :
    (run σ (query r row initial)).reads.length ≤ (run σ other).reads.length := by
  by_cases allowed : r.width row.length = true
  · rw [query, ite_eq_left allowed]
    cases row with
    | nil => exact Nat.zero_le _
    | cons c cs =>
      have good := fun δ => (ok δ).trans (decompose _ _ _ δ allowed)
      cases c with
      | immediate v => exact (reply_support r _ v).optimal other good σ initial
      | fetch k =>
        let plan := select r (.fetch k :: cs)
        exact branch.optimal (fun v => (reply_support r plan v).fill k v)
          (by simp) (sensitive r plan (active _ _ rfl allowed) k) other
          (fun δ => by simpa only [Function.update_eq_self,plan,look] using good δ) initial σ
  · rw [query,ite_eq_right allowed]
    exact Nat.zero_le _

/-- A dead test makes the first read redundant exactly when the
layout would have obtained its label from the store. -/
theorem optimal_iff [Nontrivial V] (r : Request V) (row : List (Column K V)) (initial σ : K → V) :
    (∀ other : Program K V (Answer V),
      (∀ δ, (run δ other).answer = observe r (row.map (look δ))) →
      (run σ (query r row initial)).reads.length ≤ (run σ other).reads.length) ↔
      (∀ k cs, row = .fetch k :: cs → r.width row.length = true → ∃ v, r.admits v = true) := by
  constructor
  · intro best k cs eq allowed
    subst row
    by_contra dead
    have deniedAll (v : V) : r.admits v = false :=
      Bool.eq_false_iff.mpr (fun hit => dead ⟨v,hit⟩)
    have shorter := best (.pure none) (fun δ => by
      rw [decompose _ _ _ δ allowed]
      simp [run,reply,deniedAll])
    rw [query,ite_eq_left allowed] at shorter
    simp [branch,run] at shorter
  · intro active other ok
    exact optimal r row active other ok initial σ

/-- Two layouts of the same visible row give the same answer, even
when they use different stores and address types. -/
theorem invariant {J : Type*} [DecidableEq J] (r : Request V)
    (xs : List (Column K V)) (ys : List (Column J V)) (σ init : K → V) (τ start : J → V)
    (same : xs.map (look σ) = ys.map (look τ)) :
    (run σ (query r xs init)).answer = (run τ (query r ys start)).answer := by
  rw [correct,correct,same]

namespace Controls

def binary : Request Nat := ⟨(· == 3), (· == 11), [0,2,1,2,3]⟩

def shared : List (Column Nat Nat) := [.fetch 0, .fetch 1, .fetch 0]

theorem shares_and_preserves_order :
    run (11 + ·) (query binary shared (fun _ => 0)) =
      ⟨some (11,[some 11, some 11, some 12, some 11, none]), [(0,11),(1,12)]⟩ := by
  rfl

theorem no_half_for_short_row :
    run (11 + ·) (query binary [.immediate 11,.fetch 8] (fun _ => 0)) =
      ⟨none,[]⟩ := by
  rfl

theorem an_inactive_predicate_need_not_read :
    let dead := {binary with admits := fun _ => false}
    (∀ σ : Nat → Nat, observe dead (shared.map (look σ)) = none) ∧
      (run (11 + ·) (query dead shared (fun _ => 0))).reads = [(0,11)] := by
  constructor
  · intro σ
    simp [observe, shared]
  · rfl

end Controls

end Mettapedia.Machines.Cursor.GuardedProjection
